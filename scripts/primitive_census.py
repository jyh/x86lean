#!/usr/bin/env python3
"""THE PRIMITIVE CENSUS — which public, reference-carrying scalar primitives
execute ONLY instruction forms this model has differential evidence for.

WHAT THIS ANSWERS.  A task in a benchmark built on this model is a function
whose machine code must be reasoned about one instruction at a time, so a
function is a usable task only if EVERY instruction form it executes is one of
the forms the differential vectors test.  `demand_census.py` answers a
neighbouring question at MNEMONIC granularity over whole binaries; this tool
answers it at FORM granularity over named functions, because a mnemonic can be
covered while the form a function uses is not (the CRC-32 routine had four such
forms when it was first measured: `movl $imm,%r32`, `notl %r32`, a memory
operand with an index and no base, and a positive rip-relative displacement).

HOW.  Both sides go through ONE instrument, so neither is compared against a
restatement of the other:

  THE MODEL SIDE.  The vector table's own AT&T text (`x86lean-diff emit-asm`,
  the same table `claimed_forms.py` gates) is assembled by clang and
  disassembled by objdump.
  THE CANDIDATE SIDE.  Each candidate is compiled (C) or assembled (.S) by the
  same clang for the same target and disassembled by the same objdump.

  An instruction's FORM is its printed mnemonic (width suffix, condition code
  and prefixes included) and the CLASS of each operand: `imm`, a register
  class (`r8 r8h r16 r32 r64 xmm ymm …`), `m` for memory, `rel` for a branch
  target, `*` for an indirect one.  A candidate form is COVERED iff some vector
  has the identical form.

⚠️ ONE DIMENSION IS COLLAPSED, AND THE COLLAPSE IS CHECKED, NOT ASSUMED.  A
memory operand's ADDRESSING MODE (base · base+index·scale · index·scale with no
base · rip-relative · absolute · fs/gs-segment) is NOT part of the form,
because the model computes every effective address in ONE function
(`Ea.offset`, X86/Semantics.lean) that no instruction's semantics sees.  What
the collapse would hide is a mode no vector exercises at all, so every mode a
candidate uses is checked against the set of modes the vectors use, and a mode
outside that set is reported beside the verdict as NOT COVERED.  The strict
count (mode kept in the form) is printed as a second column so a reader who
does not accept the collapse can read the table without it.

⛔ WHAT THIS DOES NOT DECIDE, printed with every table:
  - that a covered function can be PROVED at an acceptable price — coverage is
    a precondition for a task, not a price (`kernel_cost.py` prices);
  - the DECODER: "these bytes are this instruction" is trusted, not proved
    (TRUSTBASE.md, "Decode trust"), so an encoding difference that keeps the form (imm8 vs
    imm32, a REX byte) is not a coverage difference here;
  - a function's CALLS that leave its object: they are listed per candidate,
    and a candidate that calls out is marked, never counted as covered silently;
  - one compiler, one version, one target, one set of flags — printed in the
    output's header.  A different compiler emits different forms.

LANE.  Personal lane, public sources only.  The candidate sources are fetched
at the pinned commits below and never vendored; their code is COUNTED, never
copied, and nothing from them enters this repository.

Usage:  primitive_census.py --src DIR [--fetch] [--out docs/PRIMITIVE-CENSUS.md]
        primitive_census.py --selftest
        primitive_census.py --silicon-join [--work DIR]   (the join alone over this tree; no pinned sources; CI's build job)
"""
import os, re, sys, json, shutil, argparse, datetime, itertools, subprocess, tempfile, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ── the pinned public sources (fetched, never vendored) ─────────────────────
REPOS = {
    "s2n-bignum": ("https://github.com/awslabs/s2n-bignum.git",
                   "4d1356a7470663c752660a59375dc3a9ef548428"),
    "hacl-star":  ("https://github.com/hacl-star/hacl-star.git",
                   "504c2987452f87fe44bce9b9f12e19d6e051761f"),
    "zlib":       ("https://github.com/madler/zlib.git",
                   "767c4c947852e143f582c85f14cf573411df1b35"),
    "xxHash":     ("https://github.com/Cyan4973/xxHash.git",
                   "680bf463fa1ca0461b9a7c2dab7556e1f54cf4cf"),
    "SipHash":    ("https://github.com/veorq/SipHash.git",
                   "32d067603b93b47828700880649198e0bfbbcffa"),
    "smhasher":   ("https://github.com/aappleby/smhasher.git",
                   "07bb4de10a63e8cc2e1724865454eba635742383"),
}

# The reference column says what a task's WITHHELD reference could be built
# from, and it is not uniform: a formally verified implementation exists for
# the HACL*, Vale and s2n-bignum rows; the checksum rows carry a published
# specification and test vectors, and NO machine-checked reference was found.
REF = {
    "s2n":  "s2n-bignum: HOL Light proof of this x86 code, hardware-validated model",
    "hacl": "HACL*: F*-verified C (this compiled object is NOT the verified artifact)",
    "vale": "Vale: F*-verified x64 assembly (this is the verified artifact)",
    "spec": "published spec + test vectors; NO machine-checked reference found",
    "poc":  "x86lean's own CRC-32 routine — the POSITIVE CONTROL",
}

# (id, family, ref, kind, path-in-src, symbols, extra-flags)
#   kind: "S" = assembled as-is · "c"/"cpp" = compiled · "inline" = the text is
#   `path` itself.  `symbols` are the entry points; their in-object callees and
#   tail-jump targets are followed and counted with them.
CRC_POC = """    .intel_syntax noprefix
    .text
    .globl _crc32_ieee
_crc32_ieee:
    mov   eax, 0xFFFFFFFF
    test  rsi, rsi
    je    .Ldone
.Lloop:
    movzx ecx, byte ptr [rdi]
    xor   cl, al
    shr   eax, 8
    xor   eax, dword ptr [rcx*4 + 0x3000]
    inc   rdi
    dec   rsi
    jne   .Lloop
.Ldone:
    not   eax
    ret
"""
S2N = "s2n-bignum/x86/"
HS = "hacl-star/dist/gcc-compatible/"
VALE = "hacl-star/dist/vale/"
CANDIDATES = [
    ("crc32-poc", "checksum", "poc", "inline", CRC_POC, ["crc32_ieee"], []),
    ("zlib-crc32", "checksum", "spec", "c", "zlib/crc32.c", ["crc32_z"], []),
    ("zlib-adler32", "checksum", "spec", "c", "zlib/adler32.c", ["adler32_z"], []),
    ("xxh32", "hash (non-crypto)", "spec", "c", "xxHash/xxhash.c", ["XXH32"], ["-DXXH_VECTOR=0"]),
    ("xxh64", "hash (non-crypto)", "spec", "c", "xxHash/xxhash.c", ["XXH64"], ["-DXXH_VECTOR=0"]),
    ("xxh3-64", "hash (non-crypto)", "spec", "c", "xxHash/xxhash.c", ["XXH3_64bits"], ["-DXXH_VECTOR=0"]),
    ("murmur3-x86-32", "hash (non-crypto)", "spec", "cpp", "smhasher/src/MurmurHash3.cpp", ["__Z18MurmurHash3_x86_32PKvijPv"], []),
    ("murmur3-x64-128", "hash (non-crypto)", "spec", "cpp", "smhasher/src/MurmurHash3.cpp", ["__Z19MurmurHash3_x64_128PKvijPv"], []),
    ("lookup3", "hash (non-crypto)", "spec", "cpp", "smhasher/src/lookup3.cpp", ["__Z7lookup3PKvij"], []),
    ("siphash-2-4", "hash (keyed)", "spec", "c", "SipHash/siphash.c", ["siphash"], []),
    ("halfsiphash", "hash (keyed)", "spec", "c", "SipHash/halfsiphash.c", ["halfsiphash"], []),
    ("hacl-sha256", "hash compression", "hacl", "c", HS + "Hacl_Hash_SHA2.c", ["Hacl_Hash_SHA2_update_256"], []),
    ("hacl-sha512", "hash compression", "hacl", "c", HS + "Hacl_Hash_SHA2.c", ["Hacl_Hash_SHA2_update_512"], []),
    ("hacl-sha1", "hash compression", "hacl", "c", HS + "Hacl_Hash_SHA1.c", ["Hacl_Hash_SHA1_update"], []),
    ("hacl-md5", "hash compression", "hacl", "c", HS + "Hacl_Hash_MD5.c", ["Hacl_Hash_MD5_update"], []),
    ("hacl-sha3", "hash compression", "hacl", "c", HS + "Hacl_Hash_SHA3.c", ["Hacl_Hash_SHA3_update_multi_sha3"], []),
    ("hacl-blake2s", "hash compression", "hacl", "c", HS + "Hacl_Hash_Blake2s.c", ["Hacl_Hash_Blake2s_update_multi"], []),
    ("hacl-blake2b", "hash compression", "hacl", "c", HS + "Hacl_Hash_Blake2b.c", ["Hacl_Hash_Blake2b_update_multi"], []),
    ("hacl-chacha20", "stream cipher", "hacl", "c", HS + "Hacl_Chacha20.c", ["Hacl_Chacha20_chacha20_encrypt"], []),
    ("hacl-salsa20", "stream cipher", "hacl", "c", HS + "Hacl_Salsa20.c", ["Hacl_Salsa20_salsa20_encrypt"], []),
    ("hacl-poly1305", "MAC", "hacl", "c", HS + "Hacl_MAC_Poly1305.c", ["Hacl_MAC_Poly1305_update"], []),
    ("vale-poly1305", "MAC", "vale", "S", VALE + "poly1305-x86_64-darwin.S", ["x64_poly1305"], []),
    ("vale-fadd", "field arithmetic", "vale", "S", VALE + "curve25519-x86_64-darwin.S", ["fadd_e"], []),
    ("vale-fsub", "field arithmetic", "vale", "S", VALE + "curve25519-x86_64-darwin.S", ["fsub_e"], []),
    ("vale-fmul", "field arithmetic", "vale", "S", VALE + "curve25519-x86_64-darwin.S", ["fmul_e"], []),
    ("vale-cswap2", "field arithmetic", "vale", "S", VALE + "curve25519-x86_64-darwin.S", ["cswap2_e"], []),
    ("vale-sha256", "hash compression", "vale", "S", VALE + "sha256-x86_64-darwin.S", ["sha256_update"], []),
    ("vale-aesgcm", "AEAD", "vale", "S", VALE + "aesgcm-x86_64-darwin.S", ["gcm128_encrypt_opt"], []),
]
S2N_PICK = [
    ("generic", ["bignum_add", "bignum_sub", "bignum_cmadd", "bignum_mul", "bignum_sqr",
                 "bignum_montmul", "bignum_mux", "bignum_eq", "bignum_ctz", "bignum_bitsize",
                 "word_clz", "word_popcount", "word_bytereverse", "bignum_shl_small",
                 "bignum_cmul", "bignum_modadd", "bignum_demont", "word_negmodinv"]),
    ("p256", ["bignum_add_p256", "bignum_neg_p256", "bignum_mod_n256_alt",
              "bignum_montmul_p256_alt", "bignum_montmul_p256"]),
    ("curve25519", ["bignum_add_p25519", "bignum_mul_p25519_alt", "bignum_mul_p25519"]),
    ("fastmul", ["bignum_mul_4_8_alt", "bignum_sqr_4_8_alt", "bignum_mul_4_8"]),
]
for sub, names in S2N_PICK:
    for n in names:
        CANDIDATES.append(("s2n-" + n, "bignum limb", "s2n", "S",
                           S2N + sub + "/" + n + ".S", [n], []))

# NOT MEASURED, and said so rather than silently left out of the population.
NOT_MEASURED = [
    ("libjade (Jasmin)", "the repository ships `.jazz` sources and no generated "
     "assembly, and `jasminc` is not on this box; its amd64/ref primitives "
     "(ChaCha20, Poly1305, SHA-256, Keccak, X25519) are the next rows to add"),
]

TARGET = "x86_64-apple-macos13"
CFLAGS = ["-O2", "-fno-stack-protector", "-fcf-protection=none",
          "-fno-asynchronous-unwind-tables", "-fno-jump-tables", "-DNDEBUG", "-w"]
# ⛔ `-fno-jump-tables` IS NOT A PREFERENCE.  On this target clang places a
# switch's jump table INSIDE `__text`, and objdump decodes the table as code:
# the first run of this census reported `lcalll *m`, `enter imm,imm`, `xlatb`
# and `<unknown>` as forms MurmurHash3 and SipHash execute.  They execute none
# of them.  Without tables the switch is a compare chain, which is code the
# function really runs.  And `<unknown>` anywhere still refuses the row.
# `-DNDEBUG` removes `assert`'s call out of the object.  s2n-bignum is built
# with its own `-DNO_IBT` option, which drops the `endbr64` at each entry (a
# hint NOP on every pre-CET processor, its header says).
# The second configuration a C candidate is compiled under, because the first
# lets clang auto-vectorise into SSE and a task author can forbid that.
SCALAR = ["-fno-vectorize", "-fno-slp-vectorize"]

# ── operand classes ─────────────────────────────────────────────────────────
GPR = {}
for i, n in enumerate("ax bx cx dx si di bp sp".split()):
    GPR["r" + n] = "r64"; GPR["e" + n] = "r32"; GPR[n] = "r16"
for n in "al bl cl dl sil dil bpl spl".split():
    GPR[n] = "r8"
for n in "ah bh ch dh".split():
    GPR[n] = "r8h"
for k in range(8, 16):
    GPR[f"r{k}"] = "r64"; GPR[f"r{k}d"] = "r32"
    GPR[f"r{k}w"] = "r16"; GPR[f"r{k}b"] = "r8"
SREG = {"es", "cs", "ss", "ds", "fs", "gs"}
PREFIX = {"lock", "rep", "repe", "repne", "repz", "repnz", "notrack", "data16"}
BRANCHY = re.compile(r'^(j[a-z]+|call[a-z]?|loop[a-z]*|jmp[a-z]?)$')


def split_ops(s):
    out, cur, depth = [], "", 0
    for ch in s:
        depth += (ch == "(") - (ch == ")")
        if ch == "," and depth == 0:
            out.append(cur.strip()); cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def reg_class(r):
    r = r.lstrip("%")
    if r in GPR:
        return GPR[r]
    for pre, cls in (("xmm", "xmm"), ("ymm", "ymm"), ("zmm", "zmm"), ("mm", "mmx"),
                     ("st", "x87"), ("k", "kmask"), ("cr", "creg"), ("dr", "dreg")):
        if r.startswith(pre) and r[len(pre):].strip("()").isdigit():
            return cls
    if r == "st":
        return "x87"
    if r in SREG:
        return "sreg"
    if r == "rip":
        return "rip"
    return "reg?" + r


def mem_mode(o):
    """The addressing mode of a memory operand, from its printed text."""
    seg = ""
    m = re.match(r'^%([a-z]s):(.*)$', o)
    if m:
        seg, o = m.group(1), m.group(2)
    if seg in ("fs", "gs"):
        pre = seg + ":"
    else:
        pre = ""                   # es/ds/cs/ss have no base in 64-bit mode
    if "(" not in o:
        return pre + "abs"
    inner = o[o.index("(") + 1:o.rindex(")")]
    parts = [p.strip() for p in inner.split(",")]
    base = parts[0] if parts else ""
    if base == "%rip":
        return pre + "rip"
    idx = len(parts) > 1 and parts[1] != ""
    if base and idx:
        return pre + "base+index"
    if base:
        return pre + "base"
    return pre + "index"


def form_of(text):
    """(form, modes) for one objdump instruction text, or None for padding.
    `form` is a hashable (mnemonic, operand classes); `modes` the addressing
    modes of its memory operands."""
    text = text.split("#", 1)[0].strip()
    if not text:
        return None
    toks = text.split(None, 1)
    mn, rest = toks[0], (toks[1] if len(toks) > 1 else "")
    pre = []
    while mn in PREFIX and rest:
        pre.append(mn)
        t2 = rest.split(None, 1)
        mn, rest = t2[0], (t2[1] if len(t2) > 1 else "")
    mnem = " ".join(pre + [mn])
    ops, modes = [], []
    branch = bool(BRANCHY.match(mn))
    for o in split_ops(rest):
        o = re.sub(r'\s*<[^>]*>$', '', o).strip()
        ind = o.startswith("*")
        if ind:
            o = o[1:]
        if o.startswith("$"):
            c = "imm"
        elif o.startswith("%") and ":" not in o and "(" not in o:
            c = reg_class(o)
        elif branch and not ind and re.fullmatch(r'(0x)?[0-9a-f]+', o):
            c = "rel"
        else:
            c = "m"
            modes.append(mem_mode(o))
        ops.append(("*" if ind else "") + c)
    return (mnem, tuple(ops)), tuple(modes)


def fmt_form(f):
    mn, ops = f
    return mn + (" " + ",".join(ops) if ops else "")


# ── the one instrument both sides go through ────────────────────────────────
LINE = re.compile(r'^\s*([0-9a-f]+):\s+(.*)$')
LABEL = re.compile(r'^([0-9a-f]+) <(.+)>:$')
RELOC = re.compile(r'^\s*([0-9a-f]+):?\s+X86_64_RELOC_\w+\s+(\S+)')
TARGET_SYM = re.compile(r'<([^>+]+)(\+0x[0-9a-f]+)?>\s*$')


def disassemble(obj):
    q = subprocess.run(["objdump", "-d", "-r", "--no-show-raw-insn", obj],
                       capture_output=True, text=True)
    if q.returncode != 0:
        raise RuntimeError("objdump failed on " + obj + ":\n" + q.stderr)
    funcs, cur = collections.OrderedDict(), None
    for line in q.stdout.splitlines():
        m = LABEL.match(line.strip())
        if m:
            cur = m.group(2)
            funcs[cur] = []
            continue
        if cur is None:
            continue
        r = RELOC.match(line)
        if r:
            if funcs[cur]:
                funcs[cur][-1]["reloc"] = r.group(2)
            continue
        m = LINE.match(line)
        if m and m.group(2).strip():
            funcs[cur].append({"addr": int(m.group(1), 16), "text": m.group(2).strip()})
    return funcs


def strip_us(s):
    return s[1:] if s.startswith("_") else s


ENDS = {"retq", "ret", "jmp", "jmpq", "ud2", "hlt"}


def closure(funcs, entries, fallthrough):
    """The entry functions plus every block in the SAME object they call,
    branch to, or FALL THROUGH into, transitively; and the calls that leave the
    object.

    ⛔ FALL-THROUGH IS NOT OPTIONAL.  On this target a local label such as
    `.Lloop:` is kept as a symbol, so objdump splits one routine into several
    blocks, and the loop body is entered by falling off the end of the block
    before it — no branch names it.  The first version of this walk followed
    branches only and counted the CRC-32 PoC at 5 of its 12 instructions: its
    `xorl 0x3000(,%rcx,4)` was never seen, and the census reported the PoC
    covered while blind to the one addressing mode S1 had to add a vector for.
    A mutant that deleted that vector is what showed it.

    ⚠️ AND IT IS FOR ASSEMBLY ONLY.  In a COMPILED object clang's own labels are
    temporaries (`LBB0_3`) and never reach the symbol table, so every block
    objdump prints IS a function, and falling off one (after a call that does
    not return) walks into an unrelated function: the fall-through walk applied
    to C counted XXH32 at 8,992 instructions."""
    names = {strip_us(k): k for k in funcs}
    order = list(funcs)
    todo = [names[e] if e in names else e for e in entries]
    seen, external = [], collections.Counter()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.append(f)
        body = funcs[f]
        last = body[-1]["text"].split(None, 1)[0] if body else ""
        k = order.index(f)
        if fallthrough and last not in ENDS and k + 1 < len(order):
            todo.append(order[k + 1])
        for ins in body:
            mn = ins["text"].split(None, 1)[0]
            if not BRANCHY.match(mn):
                continue
            tgt = ins.get("reloc")
            if tgt is None:
                m = TARGET_SYM.search(ins["text"])
                tgt = m.group(1) if m else None
            if tgt is None or tgt == f or tgt.startswith("L") or tgt.startswith("ltmp"):
                continue
            if tgt in funcs:
                todo.append(tgt)
            elif strip_us(tgt) in names:
                todo.append(names[strip_us(tgt)])
            elif mn.startswith("call") or ins.get("reloc"):
                external[strip_us(tgt)] += 1
    return seen, external


def clang(args, cwd=None):
    q = subprocess.run(["clang", "-target", TARGET] + args,
                       capture_output=True, text=True, cwd=cwd)
    return q.returncode, q.stdout + q.stderr


# ── the model side ──────────────────────────────────────────────────────────
def model_forms(work):
    asm = os.environ.get("X86LEAN_ASM")
    if not asm:
        asm = os.path.join(work, "vectors.s")
        q = subprocess.run(["lake", "env", ".lake/build/bin/x86lean-diff",
                            "emit-asm", asm], cwd=ROOT, capture_output=True, text=True)
        if q.returncode != 0:
            print("⛔ could not emit the vector table (build x86lean-diff first):\n"
                  + q.stdout + q.stderr)
            sys.exit(2)
    obj = os.path.join(work, "vectors.o")
    rc, out = clang(["-c", asm, "-o", obj])
    if rc != 0:
        print("⛔ the vector table does not assemble:\n" + out)
        sys.exit(2)
    funcs = disassemble(obj)
    forms, strict, modes = collections.defaultdict(list), set(), set()
    nvec = 0
    for vid, ins in funcs.items():
        nvec += 1
        for i in ins:
            r = form_of(i["text"])
            if r is None:
                continue
            forms[r[0]].append(vid)
            strict.add((r[0], r[1]))
            modes.update(r[1])
    return nvec, forms, strict, modes



def vex_forms(work, forms):
    """⭐ D342 (a): {form: [vector id, …]} for the VEX table's differential vectors (`vexVectors`, D341) — the forms
    `emit-asm … all` adds to the main table's. A THIRD population: differentially tested like the main table, but not
    counted in its published figures (199 mnemonics, 1198 vectors), so it is credited in a labelled cell beside the
    silicon one and never in ALL COVERED. ⛔ It refuses if the two emissions overlap in a form."""
    asm = os.path.join(work, "vectors-all.s")
    q = subprocess.run(["lake", "env", ".lake/build/bin/x86lean-diff", "emit-asm", asm, "all"],
                       cwd=ROOT, capture_output=True, text=True)
    if q.returncode != 0:
        print("⛔ could not emit the VEX vectors (build x86lean-diff first):\n" + q.stdout + q.stderr)
        sys.exit(2)
    obj = os.path.join(work, "vectors-all.o")
    rc, out = clang(["-c", asm, "-o", obj])
    if rc != 0:
        print("⛔ the full vector table does not assemble:\n" + out)
        sys.exit(2)
    allf = collections.defaultdict(list)
    for vid, ins in disassemble(obj).items():
        for i in ins:
            r = form_of(i["text"])
            if r is not None:
                allf[r[0]].append(vid)
    vex = {f: v for f, v in allf.items() if f not in forms}
    if not vex or not all(f[0].startswith("v") for f in vex):
        raise SystemExit("⛔ VEX: the full emission adds no form, or adds a non-VEX one: "
                         + ", ".join(fmt_form(f) for f in vex if not f[0].startswith("v")))
    return vex


VEX_LABEL = "VEX table: differentially tested against x86isa (D341), NOT counted in the published 199/1198"


# ── the silicon side (D332): a SEPARATE column, never pooled ────────────────
# ⚖️ THE RULING (the helm, 2026-10-10): count MECHANISMS, not voices.  A form
# `siliconTable` refers to a processor is refereed by `hwprobe/` (rows derived
# from the SDM's rules, run on two vendors' silicon, the model pinned to the
# same rows by `decide`) — a different instrument from the differential, and
# NOT a semantic oracle: a processor agreeing on CHOSEN rows is not a second
# model agreeing on the swept pre-states.  So it gets its own column and its own
# verdict, and the ALL COVERED verdict stays the differential's alone.  A paper
# may cite the two side by side, never summed.
# ⛔ The processor names are the records' (D330 run 38096322511; D334 runs
# 38102866008, 38106227137), and `silicon_forms` refuses if either is absent
# from D334's text — a header naming a referee the record does not is a claim.
# WRONG IF a second EXECUTABLE model of MULX turns up: its forms then move to the
# differential column (with vectors) and this column keeps its rows.
# ⭐ D335 (V1a): a second probe path, the SSE-legacy packed-integer arithmetic (`hwprobe/mk_simda_rows.py`,
# `simda_probe.c`), refereed by a DIFFERENT AMD part (its run drew an EPYC 9V45).  So the referees are named PER
# DECISION, every name must be in its own decision's text, and the label names every pair — a header naming one
# pair over forms another pair refereed would be a claim.
# D342's referees, as its result paragraph records them (each name must be in D342's text; `silicon_forms` refuses
# otherwise).
D342_REFEREES = ("AMD EPYC 7763", "AMD EPYC 9V45", "Intel Core i7-8700B")
SILICON_REFEREES = (
    ("D334", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    ("D335", ("AMD EPYC 9V45", "Intel Core i7-8700B")),
    # D338 (V2): the SHA-NI path. The i7-8700B has no SHA-NI and REFUSES by CPUID, so it is NOT a D338 referee;
    # the Intel reading is an ubuntu-latest draw (runs 38583936507, 38585577976, 38588753153).
    ("D338", ("AMD EPYC 7763", "AMD EPYC 9V45", "Intel Xeon 6973P-C")),
    # D342 (V4): the AES-NI / VPCLMULQDQ / VEX-shuffle path; filled from its hwprobe runs' CPU lines.
    ("D342", D342_REFEREES),
    # D345 (V7): the VEX-silicon path. Both AMD legs are identified by CPUID only (the hosted VM prints no model name),
    # so the AMD referee is named by that signature, as D345's text names it, never by a guessed model.
    ("D345", ("AMD CPUID feda3203", "Intel Core i7-8700B")),
    # D348 (V8b): the second VEX-silicon path. Its AMD leg is NAMED: the workflow's processor step printed
    # `/proc/cpuinfo`'s model name on run 39368903666, as D348's text records.
    ("D348", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    # D350 (V8c): the VEX memory-operand path; its AMD leg named by /proc/cpuinfo on run 39464224033.
    ("D350", ("AMD EPYC 9V74", "Intel Core i7-8700B")),
)
SILICON_DECISION = "D334"
SILICON_DECISIONS = tuple(d for d, _r in SILICON_REFEREES)
SILICON_REFEREE = tuple(sorted({n for _d, rs in SILICON_REFEREES for n in rs}))
SILICON_PAIRS = "; ".join(" + ".join(rs) + " (" + d + ")" for d, rs in SILICON_REFEREES)
SILICON_LABEL = "silicon: " + SILICON_PAIRS + ", hwprobe — NOT a semantic oracle"
# Each probe path: the generator, the probe that refuses to run without the declared bytes, the prefix of its
# functions, and the regex of one of its ROW lines (to count the rows calling each function).
SILICON_PATHS = (
    ("mk_int_rows.py", "int_probe.c", "i_", r'^  \{"[^"]+", (i_\w+), 0x'),
    ("mk_shuf_rows.py", "shuf_probe.c", "s_", r'^  \{"[^"]+", (s_\w+), 0x'),
    ("mk_simda_rows.py", "simda_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), \{'),
    # D373: set B of the same generator and probe (`--set-b`), also `v_*`; its function names (pminsw, pmulhw,
    # pmulhuw, pavgb) are disjoint from set A's. An entry may carry the generator's arguments after its name.
    ("mk_simda_rows.py --set-b", "simda_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), \{'),
    # D338 (V2): the SHA-NI path (SHA256MSG1/MSG2/RNDS2), its functions `h_*`.
    ("mk_sha_rows.py", "sha_probe.c", "h_", r'^  \{"[^"]+", (h_\w+), \{'),
    # D342 (V4): the AES-NI / VPCLMULQDQ / VEX-shuffle path, its functions `e_*`.
    ("mk_aes_rows.py", "aes_probe.c", "e_", r'^  \{"[^"]+", (e_\w+), [13], \{'),
    # D446: set AR, VPCLMULQDQ at VEX.256 (`e_vpclmulqdq256_*`, disjoint from D342's `e_*`), the same probe built with
    # -DCLMUL256; its rows open the same way. Registered WITH the census's regeneration (D433 §10).
    ("mk_aes_rows.py --set-y", "aes_probe.c", "e_", r'^  \{"[^"]+", (e_\w+), [13], \{'),
    # D345 (V7): the VEX-silicon path, its functions `x_*`. ⚠️ The row regex pins the `ULL` payload: an operation line
    # (`{"x_…", x_…_at, 5, {0xc5, …}}`) also reads `x_\w+, N, {` and would be counted as a row.
    ("mk_vexsil_rows.py", "vexsil_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \d+, \{0x[0-9a-f]+ULL'),
    # D348 (V8b): the second VEX-silicon path, its functions also `x_*` (the names do not collide: no V7 function
    # names a V8b mnemonic). Its rows carry no `gpr` field, so the payload follows the function directly.
    ("mk_vexsilb_rows.py", "vexsilb_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D350 (V8c): the VEX memory-operand path, also `x_*` (no name collides with V7's or V8b's); its rows open the same way.
    ("mk_vexsilc_rows.py", "vexsilc_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D361 (V10): the VEX memory forms of the silicon rows, also `x_*`; no name collides with V7's, V8b's or V8c's (checked
    # mechanically when this line was added: the four paths' function sets are disjoint); its rows open the same way.
    ("mk_vexsile_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D371: VEX vmovd/vmovq, also `x_*` (`x_vmov[dq]_{gx,xg,ld,st}`, disjoint from the four paths above); its rows open
    # the same way.
    ("mk_vexsilf_rows.py", "vexsilf_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D374: the VEX twins of eleven modelled kinds, also `x_*` (`x_vp…{128,256}_{r,m}`, disjoint from the paths above);
    # its rows open the same way.
    ("mk_vexsilg_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D375: the lane insert/extract, also `x_*` (`x_v{insert,extract}{i,f}128_{r,m}_i…`, disjoint from the paths above).
    ("mk_vexsilh_rows.py", "vexsilf_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D376: movntdqa and the VEX half-moves, also `x_*` (`x_movntdqa`, `x_vmov{h,l}p{s,d}_{ld,st}`, disjoint from the paths above).
    ("mk_vexsili_rows.py", "vexsilf_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D379: pabs and pmulld, also `x_*` (`x_[v]pabs{b,w,d}[y]_{r,m}`, `x_[v]pmulld[y]_{r,m}`, disjoint from the paths above).
    ("mk_vexsilj_rows.py", "vexsilf_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D384 (wave E): set C's legacy forms (`v_{psubsw,pavgw,pmuldq}_{xx,xm}`, disjoint from sets A and B) and their VEX
    # twins (`x_vp{subsw,avgw,muldq}{128,256}_{r,m}`, disjoint from the paths above).
    ("mk_simda_rows.py --set-c", "simda_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), \{'),
    # D414: set D's legacy forms (`v_{pminub,…,psignd}_{xx,xm}`, disjoint from sets A to C).
    ("mk_simda_rows.py --set-d", "simda_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), \{'),
    # D414: set D's VEX twins (`x_vp{min,max}…{128,256}_{r,m}`, `x_vpsign{b,w,d}…`, disjoint from the paths above).
    ("mk_vexsiln_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    ("mk_vexsilk_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D393 (wave F): the five VEX unpacks (`x_vpunpck{ldq,lqdq,hbw,hdq,hqdq}{128,256}_{r,m}`, disjoint from the paths above).
    ("mk_vexsill_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D394 (wave G): the VEX scalar floating-point forms (`x_v{add,sub,mul,div}s{s,d}_{r,m}`, `x_vmovs{s,d}_{r,l,s}`).
    ("mk_vexsilm_rows.py", "vexsilm_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D415's two paths, registered by D417 step (c), which found them missing: with neither, `silicon_forms` refused on
    # twelve siliconTable mnemonics (pinsrb pinsrw pextrb pextrw and their eight VEX.128 twins) from D415 step (b) on,
    # and nothing noticed, because nothing runs this census on a schedule. Set N (`s_p{insr,extr}{b,w}…`, the shuffle
    # path's `--set-n`) and the VEX.128 vpinsr/vpextr rows (`x_vp{insr,extr}{b,w,d,q}_…`, D371's probe).
    ("mk_shuf_rows.py --set-n", "shuf_probe.c", "s_", r'^  \{"[^"]+", (s_\w+), 0x'),
    ("mk_vexsilo_rows.py", "vexsilf_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D417 step (c): the VEX logical shifts, sets p and q (`x_vps{rl,ll}{w,d,q}{128,256}_{x,m}` and `…_i<imm>`, disjoint
    # from the paths above); its rows open the same way.
    ("mk_vexsilp_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D419: set E, D409's five kinds at xmm (`v_{paddsb,paddusb,paddusw,psubsb,packsswb}_{xx,xm}`, disjoint from sets A-D).
    ("mk_simda_rows.py --set-e", "simda_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), \{'),
    # D420: set F, PHADDW and PHADDD at xmm (`v_phadd{w,d}_{xx,xm}`, disjoint from sets A-E).
    ("mk_simda_rows.py --set-f", "simda_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), \{'),
    # D420: set R, set F's VEX twins (`x_vphadd{w,d}{128,256}_{r,m}`, disjoint from the paths above).
    ("mk_vexsilr_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D421: set S, the non-temporal stores (`x_movnt{dq,ps}`, `x_vmovnt{dq,ps}{128,256}`, disjoint from the paths above).
    ("mk_vexsils_rows.py", "vexsilf_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D423: set U, vpshufb ymm and the VEX 0F 70 group (`x_vpshufb256_{r,m}`, `x_vpshuf{d,hw,lw}{128,256}_i..`).
    ("mk_vexsilu_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D424: set V, vpermq and the VEX blends (`x_vpermq256_{i,m}..`, `x_vpblend{d,w}{128,256}_i..`).
    ("mk_vexsilv_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D425: set W, the VEX broadcasts (`x_vpbroadcast{b,w,q}{128,256}_{r,m}`, `x_vbroadcast{i,f}128_m`).
    ("mk_vexsilw_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D426: set X, vperm2i128 and vperm2f128 (`x_vperm2{i,f}128_{i,m}..`).
    ("mk_vexsilx_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D427: set Y, the extension moves (`x_{v,}pmov{zx,sx}{bw,bd,bq,wd,wq,dq}{128,256}_{r,m}`).
    ("mk_vexsily_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D428: set Z, the cheap remainder (`x_vshufpd*`, `x_vunpck*`, `x_{v,}movs{h,l}dup*`, `x_{v,}lddqu*`, `x_vpalignr256_*`).
    ("mk_vexsilz_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D429: set AA, the VEX variable blends (`x_vpblendvb*`, `x_vblendvp{s,d}*`).
    ("mk_vexsilaa_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D609: set CR, the six blends with a memory second source, the same probe.
    ("mk_vexsilbm_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D430: set AB, part A (`x_vps{r,l}ldq256_*`, `x_vbroadcasts{s,d}*`, `x_pblendw128_*`, `x_vblendps*`).
    ("mk_vexsilab_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D431: set AC, part B (`x_vperm{d,ps}256_*`, `x_vpermilps*`, `x_vpackusdw*`, `x_packusdw128_*`).
    ("mk_vexsilac_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D432: set AD, the VEX MXCSR forms (`x_v{ld,st}mxcsr_{r,d}`). Its rows open `x_fn, 0x…u, {`, and ONLY the `x_v`
    # functions are silicon forms: its legacy `x_{ld,st}mxcsr_*` are main-table forms (the differential), not keyed here.
    ("mk_mxcsr_rows.py", "mxcsr_probe.c", "x_", r'^  \{"[^"]+", (x_v\w+), 0x[0-9a-f]+u, \{'),
    # D433: set AE, the movmsk family (`x_movmskp{s,d}`, `x_vmovmskp{s,d}{128,256}`); all six are silicon forms.
    ("mk_movmsk_rows.py", "movmsk_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D434: set AF, the cheap FP twins (`x_{v,}addsubp{s,d}*`, `x_v{u,}comis{s,d}_{r,m}`, `x_v{add,sub,mul}pd{128,256}_{r,m}`);
    # all 26 are silicon forms (x86isa refuses every one, D434 §1). Registered WITH the census's regeneration, in one commit
    # (D433 §10: step (c) registered set AE without one, and `demand_census --check` read STALE until the model step).
    ("mk_vexfp_rows.py", "vexfp_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D435: set AG, FMA3 (`x_vf{madd,msub,nmadd,nmsub,maddsub,msubadd}{132,213,231}p{s,d}{128,256}_{r,m}` and
    # `x_vf{madd,msub,nmadd,nmsub}{132,213,231}s{s,d}_{r,m}`); all 192 are silicon forms (x86isa refuses every one while
    # the C4 prefix and the VEX 0F38 map are live, D435 §1). Registered WITH the census's regeneration (D433 §10).
    ("mk_fma_rows.py", "fma_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D436: set AH, the compares. ONLY the `x_vcmp…` functions are silicon forms (VCMPPS/PD at all 32 predicates at
    # VEX.128 and VEX.256, VCMPSS/SD at all 32: x86isa refuses every one, D436 §1). Its legacy `x_cmp…` functions are
    # part A's differential forms, silicon controls not keyed here (D432 set AD's rule). Registered WITH the census (D433 §10).
    ("mk_cmp_rows.py", "cmp_probe.c", "x_", r'^  \{"[^"]+", (x_v\w+), \{0x[0-9a-f]+ULL'),
    # D436: set AI, the conversions. Keyed: every VEX function, and the legacy packed int<->float conversions x86isa
    # refuses (cvtdq2ps, cvtps2dq, cvttps2dq, cvtdq2pd, cvttpd2dq; D436 §1). NOT keyed: legacy cvtpd2ps (landed, a
    # differential form, D294) and legacy cvtps2pd (part A's differential form at a register; its memory form, which
    # x86isa gave no reading for, is classed at the model step). Registered WITH the census (D433 §10).
    ("mk_cvt_rows.py", "cvt_probe.c", "x_",
     r'^  \{"[^"]+", (x_(?:v\w+|cvtdq2p[sd]_[rm]|cvtt?ps2dq_[rm]|cvttpd2dq_[rm])), \{0x[0-9a-f]+ULL'),
    # D437: set AK1, the cheap residue's integer half (`x_vzeroall`, `x_mfence`, `x_vmov{hl,lh}ps128_r`,
    # `x_{,v}extractps_{m,r}_<imm8>`, `x_ptest128_r`, `x_vptest{128,256}_r`, `x_vpermpd256_<imm8>`,
    # `x_vps{rav,rlv,llv}d{128,256}_r`); x86isa refuses every one under both CR4 arms (D437 §1). Its probe expects every
    # output, so its rows carry more fields; they open as the paths above do. Registered WITH the census (D433 §10).
    ("mk_resid_rows.py", "resid_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D437: set AK2, the FP half (`x_v{min,max}p{s,d}{128,256}_r`, `x_vminp{s,d}256_m`, `x_vdivp{s,d}{128,256}_r`,
    # `x_haddps_r`, `x_vhaddps{128,256}_r`); x86isa refuses every one (D437 §1). Its probe is set AF's. Registered WITH
    # the census (D433 §10).
    ("mk_resfp_rows.py", "vexfp_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D438: set AM, the string compares (`x_istri{1a,3a,02,12}_{r,m}`, `x_istrm02_r`, `x_estri00_{r,m}`); x86isa refuses
    # every one under both CR4 arms (D438 §1). Its probe is set AF's, in its own frame. Registered WITH the census (D433 §10).
    ("mk_pcmp_rows.py", "vexfp_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D438: set AL, the gathers (`x_vpgatherd{d,q}256_*`, `x_vgather{dpd,qpd,dps}{128,256}_*`); x86isa refuses every one
    # under both CR4 arms (D438 §1). Its own probe (a buffer the indices reach). Registered WITH the census (D433 §10).
    ("mk_gather_rows.py", "gather_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D441: set AN, D440's class (5) (`x_round{sd,ss}*`, `x_roundpd00`, `x_vround*`, `x_{v,}mpsadbw*`, `x_{v,}phminposuw`,
    # `x_{v,}phaddsw*`, `x_vpcmpgtq256`, `x_vpmaxsb256`, `x_pblendvb`, `x_blendvps`, `x_vpermilpd128_*`, `x_xlatb`); x86isa
    # refuses every one under both CR4 arms (D441 §1). Its probe is set AF's, in its own frame. Registered WITH the census.
    ("mk_tail_rows.py", "vexfp_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D422: set T, set E's VEX twins (`x_vp{addsb,addusb,addusw,subsb,acksswb}{128,256}_{r,m}`, disjoint from the paths above).
    ("mk_vexsilt_rows.py", "vexsile_probe.c", "x_", r'^  \{"[^"]+", (x_\w+), \{0x[0-9a-f]+ULL'),
    # D483: set AT, the four EVEX integer moves (`e_{dqa,dqu}{32,64}_{x,y,z}_{r,l,s}_*`, registers 0-15 and 16-31); x86isa
    # refuses every EVEX encoding (D483 P1). Its own probe (six ZMM registers, a buffer). Its row lines carry the function
    # and its `_at` label, so the regex names both.
    ("mk_evexmov_rows.py", "evexmov_probe.c", "e_", r'^  \{"[^"]+", (e_\w+), e_\w+_at, '),
    # D578: set BZ (Z2-5b), the byte and word moves (`n_dqu{8,16}_{x,y,z}_{r,l,s}_*`), through set AT's writers and probe; x86isa refuses
    # every EVEX encoding. Registered LATE (z72): `--silicon-join`, a step of ci.yml's `build` job, was red on every branch from D578 on.
    ("mk_evexmovb_rows.py", "evexmov_probe.c", "n_", r'^  \{"[^"]+", (n_\w+), n_\w+_at, '),
    # D484: set AU, the rest of class B (`b_vp{xor,or,and,andn}{d,q}_*`, `b_v{inserti,extracti,broadcasti}32x4_*`); x86isa
    # refuses every EVEX encoding (D484 P1). Set AT's probe and row format.
    ("mk_evexb_rows.py", "evexmov_probe.c", "b_", r'^  \{"[^"]+", (b_\w+), b_\w+_at, '),
    # D485: set AV, class A's family A1 (`a_<kind>_{x,y,z}_{r,m}_*`, the 56 vbinApply kinds at registers 0-31); x86isa
    # refuses every EVEX encoding (D485 P1). Set AT's probe and row format.
    ("mk_evexa_rows.py", "evexmov_probe.c", "a_", r'^  \{"[^"]+", (a_\w+), a_\w+_at, '),
    # D487: set AW, class A's family A2, the shifts (`s_<mnemonic>_{x,y,z}_{i,im,x,xm,v,dq,dqm}_*`, at registers 0-31);
    # x86isa refuses every EVEX encoding (D487 P1). Set AT's probe and row format (its rows carry a buffer seed after).
    ("mk_evexs_rows.py", "evexmov_probe.c", "s_", r'^  \{"[^"]+", (s_\w+), s_\w+_at, '),
    # D488: set AX, class A's family A3, the moves (`m_{aps,ups,ntdq}_{x,y,z}_{r,l,s}_*`, ntdq store only); x86isa refuses
    # every EVEX encoding (D488 P1). Set AT's generator (imported), probe and row format.
    ("mk_evexmova_rows.py", "evexmov_probe.c", "m_", r'^  \{"[^"]+", (m_\w+), m_\w+_at, '),
    # D489: set AY, class A's family A4, the broadcasts (`c_<mnemonic>_{x,y,z}_{x,m,g}_*`); x86isa refuses every EVEX
    # encoding (D489 P1). Set AT's probe and row format; a GPR function loads RCX before its `_at` label.
    ("mk_evexbc_rows.py", "evexmov_probe.c", "c_", r'^  \{"[^"]+", (c_\w+), c_\w+_at, '),
    # D490: set AZ, class A's family A5, the in-lane imm shuffles, dups, abs and clmul (`h_<mnemonic>_{x,y,z}_{r,m}_*`);
    # x86isa refuses every EVEX encoding (D490 P1). Set AT's probe and row format; its header also requires VPCLMULQDQ.
    ("mk_evexsh_rows.py", "evexmov_probe.c", "h_", r'^  \{"[^"]+", (h_\w+), h_\w+_at, '),
    # D492: set BA, class A's family A6, the cross-lane permutes (`r_<mnemonic>_{i,v}_{y,z}_{r,m}_*`, a prefix no other
    # generator uses); x86isa refuses every EVEX encoding (D492 P1). Set AT's probe and row format.
    ("mk_evexperm_rows.py", "evexmov_probe.c", "r_", r'^  \{"[^"]+", (r_\w+), r_\w+_at, '),
    # D493: set BB, class A's family A7, the widening moves (`t_<mnemonic>_{x,y,z}_{r,m}_*`, a prefix no other generator
    # uses); x86isa refuses every EVEX encoding (D493 P1). Set AT's probe and row format.
    ("mk_evexpmovx_rows.py", "evexmov_probe.c", "t_", r'^  \{"[^"]+", (t_\w+), t_\w+_at, '),
    # D494: set BC, class A's family A8, FP arithmetic, FMA3 and the packed conversions (`u_<mnemonic>_{x,y,z}_{r,m}_*`,
    # a prefix no other generator uses); x86isa refuses every EVEX encoding (D494 P1). Its own probe, set AT's plus MXCSR.
    ("mk_evexfp_rows.py", "evexfp_probe.c", "u_", r'^  \{"[^"]+", (u_\w+), u_\w+_at, '),
    # D522: set BD, class C's family C4, the EVEX.128 moves, inserts and extracts (`y_<mnemonic>_<shape>_*`, a prefix no
    # other generator uses: set AY holds `c_`); x86isa refuses every EVEX encoding (D522 P1). Its own probe, set AT's plus
    # RAX and R9 in and out.
    ("mk_evexc4_rows.py", "evexc4_probe.c", "y_", r'^  \{"[^"]+", (y_\w+), y_\w+_at, '),
    # D525: set BE, class C's family C3, the block moves and block shuffles (`q_<mnemonic>_<y|z>_<shape>_*`, a prefix no
    # other generator uses); x86isa refuses every EVEX encoding (D525 P1). Set AT's probe, its rows header renamed.
    ("mk_evexblk_rows.py", "evexmov_probe.c", "q_", r'^  \{"[^"]+", (q_\w+), q_\w+_at, '),
    # D526: set BF, class C's family C1, the VNNI dot products (`n_<mnemonic>_<x|y|z>_<r|m>_*`, a prefix no other generator
    # uses); x86isa refuses every EVEX encoding (D526 P1). Set AT's probe, its rows header renamed, requiring AVX512_VNNI.
    ("mk_evexvnni_rows.py", "evexmov_probe.c", "n_", r'^  \{"[^"]+", (n_\w+), n_\w+_at, '),
    # D527: set BG, class C's family C2, the full-width variable permutes (`g_<mnemonic>_<x|y|z>_<r|m>_*`, a prefix no
    # other generator uses); x86isa refuses every EVEX encoding (D527 P1). Set AT's probe, requiring AVX512_VBMI.
    ("mk_evexperm2_rows.py", "evexmov_probe.c", "g_", r'^  \{"[^"]+", (g_\w+), g_\w+_at, '),
    # D529: set BH, class C's family C5, the bitwise ternary logic (`j_<mnemonic>_<x|y|z>_<r|m>_*_i<slot>`, a prefix no
    # other generator uses); x86isa refuses every EVEX encoding (D529 P1). Set AT's probe, no ECX bit.
    ("mk_evexternlog_rows.py", "evexmov_probe.c", "j_", r'^  \{"[^"]+", (j_\w+), j_\w+_at, '),
    # D531: set BI, class C's family C6, the VBMI2 concatenating shifts (`o_<mnemonic>_<x|y|z>_<r|m>_*_i<slot>`, a prefix
    # no other generator uses); x86isa refuses every EVEX encoding (D531 P1). Set AT's probe under AVX512_VBMI2.
    ("mk_evexvbmi2_rows.py", "evexmov_probe.c", "o_", r'^  \{"[^"]+", (o_\w+), o_\w+_at, '),
    # D532: set BJ, class C's family C7, the EVEX down-converts (`l_<mnemonic>_<x|y|z>_<r|s>_*`, a prefix no other
    # generator uses); x86isa refuses every EVEX encoding (D532 P1). Set AT's probe, no ECX bit.
    ("mk_evexdown_rows.py", "evexmov_probe.c", "l_", r'^  \{"[^"]+", (l_\w+), l_\w+_at, '),
    # D534: set BK, class C's family C8, the variable word shifts and the immediate rotates (`v_v<mnemonic>_<x|y|z>_*`; the
    # simda sets also use `v_`, with disjoint names, D537 §1); x86isa refuses every EVEX encoding (D534 P1). Set AT's probe,
    # no ECX bit.
    ("mk_evexshrot_rows.py", "evexmov_probe.c", "v_", r'^  \{"[^"]+", (v_\w+), v_\w+_at, '),
    # D536: set BL, class C's family C11a, the quadword multiply and the multishift (`p_v<mnemonic>_<x|y|z>_*`; the original
    # SSE set's probe also uses `p_`, with disjoint names, D537 §1); x86isa refuses every EVEX encoding (D536 P1). Set AT's
    # probe under AVX512_VBMI.
    ("mk_evexqmul_rows.py", "evexmov_probe.c", "p_", r'^  \{"[^"]+", (p_\w+), p_\w+_at, '),
    # D537: set BM, class C's family C11b, the GF(2) affine transform (`f_vgf2p8affineqb_<x|y|z>_*`; no probe source
    # names anything `f_`, measured over every one, D537 §1); x86isa refuses every EVEX encoding (D537 P1). Set AT's
    # probe under GFNI.
    ("mk_evexgf_rows.py", "evexmov_probe.c", "f_", r'^  \{"[^"]+", (f_\w+), f_\w+_at, '),
    # D538: set BN, class C's family C11c, the conflict detection and the leading-zero count (`d_<mnemonic>_<x|y|z>_*`;
    # no probe source names anything `d_`, measured over every one, D538 §1); x86isa refuses every EVEX encoding (D538
    # P1). Set AT's probe under AVX512CD, D538's EBX guard.
    ("mk_evexcd_rows.py", "evexmov_probe.c", "d_", r'^  \{"[^"]+", (d_\w+), d_\w+_at, '),
    # D540: set BO, class C's family C9, the quadword alignment (`w_<mnemonic>_<x|y|z>_*`; no probe source names
    # anything `w_`, measured over every one, D540 §1); x86isa refuses every EVEX encoding (D540 P1). Set AT's probe,
    # set AT's four features (no guard of its own).
    ("mk_evexalign_rows.py", "evexmov_probe.c", "w_", r'^  \{"[^"]+", (w_\w+), w_\w+_at, '),
    # D542: set BP, class C's family C10a, the round-to-scale (`r_vrndscalepd_<x|y|z>_*`; the prefix is the vpermq set's
    # too, name-distinct, read by row 244's gate, D542 §1); x86isa refuses every EVEX encoding (D542 P1). Set BC's probe
    # (the FP frame), set AT's four features.
    ("mk_evexrnd_rows.py", "evexfp_probe.c", "r_", r'^  \{"[^"]+", (r_vrndscalepd\w+), r_\w+_at, '),
    # D584: set CD (Z2-8), the exponent extracts (`g_vgetexp<ps|pd>_<x|y|z>_*`) and `{sae}` alone (`sae_*`, whose functions are
    # the same mnemonics' or set BC's, so the plain ones are read here); x86isa refuses every EVEX encoding. Set BC's probe.
    ("mk_evexsae_rows.py", "evexfp_probe.c", "g_", r'^  \{"[^"]+", (g_vgetexp\w+), g_\w+_at, '),
    # D586: set CF (Z2-10), the mantissas (`g_vgetmant<ps|pd>_<x|y|z>_<imm>_*`); its min and max functions are evexMinMaxTable's, whose
    # `siliconTable` rows are the VEX twins' (set AK2), as class A's sets are not read here. Set BC's probe.
    ("mk_evexmm_rows.py", "evexfp_probe.c", "g_", r'^  \{"[^"]+", (g_vgetmant\w+), g_\w+_at, '),
    # D596: set CN (Z2-14), VREDUCE, VRANGE and VRNDSCALE at a nonzero scale (`rs_<mnemonic>_<x|y|z>_<imm>_*`); x86isa refuses every EVEX
    # encoding. Set CE's probe.
    ("mk_evexrs_rows.py", "evexkf_probe.c", "rs_", r'^  \{"[^"]+", (rs_\w+), 0x'),
    # D597: set CO (Z2-14), VSCALEF (`sd_vscalef<ps|pd>_<x|y|z>_*`); its VDIV functions are evexLaneTable's. Set CE's probe.
    ("mk_evexsd_rows.py", "evexkf_probe.c", "sd_", r'^  \{"[^"]+", (sd_vscalef\w+), 0x'),
)


def silicon_mnemonics():
    """The `mnemonic := "…"` strings of `def siliconTable` (X86/Coverage.lean),
    read from the tree — never a hand list."""
    src = open(os.path.join(ROOT, "X86", "Coverage.lean"), encoding="utf-8").read()
    # the definition runs to the first blank line, and its list closes there
    m = re.search(r'^def siliconTable\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m or not m.group(0).rstrip().endswith("]"):
        raise SystemExit("⛔ silicon: `def siliconTable` not found in X86/Coverage.lean")
    mn = re.findall(r'mnemonic := "([^"]+)"', m.group(0))
    if not mn:
        raise SystemExit("⛔ silicon: `siliconTable` has no rows — refusing, not reading zero")
    return mn


def width_keyed(f):
    """⭐ D491 (row 193): D257's and D436 F6's width key, read from the FORM. objdump prints a REGISTER-source
    `cvtsi2s*`/`vcvtsi2s*` bare and the memory form suffixed, and `siliconTable` spells the suffixed row (`vcvtsi2sdl`), so
    a register form takes `l`/`q` from its source's class. The spellings that carry it are the census's own list
    (`demand_census.WIDTH_KEYED`), imported, so the two tools cannot disagree about which ones do. Fails closed: any other
    source class keeps the printed name."""
    import demand_census as DC
    mn, ops = f
    if mn in DC.WIDTH_KEYED and ops and ops[0] in ("r32", "r64"):
        return mn + ("l" if ops[0] == "r32" else "q")
    return mn


def silicon_key(f, mn):
    """The `siliconTable` mnemonic a form belongs to, or None: its printed mnemonic (width-keyed, D491) if that is a row,
    else its width-erased one (D336)."""
    k = width_keyed(f)
    if k in mn:
        return k
    w = widthless(f)[0]
    return w if w in mn else None


# ⭐ D491 (row 193): `siliconTable` rows whose referee is a processor probe with NO rows-header generator, so no
# SILICON_PATHS entry can parse a form for them. Each names its referee's files; the join PRINTS every exclusion on every
# run, and refuses an exclusion that is stale (the mnemonic now has a probed form, is no longer a row, or its referee's
# files are gone): an exclusion is a claim, and a wrong one would hide the next unprobed row of the same name.
SILICON_UNPARSED = {
    "hlt": (("hwprobe/hlt_probe.c", "hwprobe/hlt_ops.S"), "D444: HLT at CPL 3 is #GP(0), a fault probe"),
    "rdtscp": (("hwprobe/t2_probe.c",), "D637: a draw, so the probe checks the frame and compares no value"),
    "rdseed": (("hwprobe/t2_probe.c",), "D637: a draw, so the probe checks the frame and compares no value"),
    "xgetbv": (("hwprobe/t2_probe.c",), "D637: a draw, so the probe checks the frame and compares no value"),
    "incsspq": (("hwprobe/cet_probe.c", "hwprobe/cet_ops.S"), "D448, set AQ: the CET pair under a declared environment"),
    "rdsspq": (("hwprobe/cet_probe.c", "hwprobe/cet_ops.S"), "D448, set AQ: the CET pair under a declared environment"),
}


def check_silicon_join(got, mn, excl=None, root=None):
    """None when every `siliconTable` mnemonic has a probed form or a live exclusion, else the refusal. `got` is the set
    of mnemonics the probes' forms key to, `mn` the table's. Pure, so the selftest arms it with synthetic sets."""
    excl = SILICON_UNPARSED if excl is None else excl
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) if root is None else root
    stale = sorted(set(excl) & got)
    if stale:
        return "excluded mnemonic(s) now have a probed form, drop the exclusion: " + ", ".join(stale)
    notrow = sorted(set(excl) - set(mn))
    if notrow:
        return "excluded mnemonic(s) are not siliconTable rows: " + ", ".join(notrow)
    gone = sorted(m for m, (files, _why) in excl.items() if not files or not all(os.path.exists(os.path.join(root, p)) for p in files))
    if gone:
        return "excluded mnemonic(s) whose referee files are gone: " + ", ".join(gone)
    missing = sorted(set(mn) - got - set(excl))
    if missing:
        return "siliconTable mnemonic(s) with no probed form: " + ", ".join(missing)
    return None


def silicon_forms(work):
    """{form: [hwprobe function, …]} for every form the processor probe declares
    it executes (the bytes `int_probe.c` and, since D336, `shuf_probe.c` — and, D335, `simda_probe.c`; D338, `sha_probe.c` —
    refuse to run without, read back at each function's `_at` label, for every function at least one row
    calls)
    whose width-erased mnemonic is a `siliconTable` mnemonic.  The bytes go
    through the SAME clang + objdump + `form_of` as both other sides.  ADCX/ADOX
    share the path and are excluded by the filter: the differential referees
    them."""
    # the referee names are checked against the record, whitespace-flattened
    # (DECISIONS.md is hard-wrapped, and a phrase can straddle a line break)
    dec = " ".join(open(os.path.join(ROOT, "docs", "DECISIONS.md"), encoding="utf-8").read().split())
    for dn, refs in SILICON_REFEREES:
        k = dec.find(f"## {dn} ")
        sect = dec[k:dec.find(" ## D", k + 4)] if k >= 0 else ""
        if len(sect) < 1000:
            raise SystemExit(f"⛔ silicon: {dn}'s section not found ({len(sect)} chars)")
        for name in refs:
            if name not in sect:
                raise SystemExit(f"⛔ silicon: the referee `{name}` is not in {dn}'s text")
    mn = set(silicon_mnemonics())
    # D336, D335, D338: FOUR generators declare silicon-run forms (SILICON_PATHS) — the integer path (D330, D334),
    # the shuffle path (D336), the packed-integer path (D335) and the SHA-NI path (D338). Each must yield both its op table and its rows; the
    # forms are pooled ACROSS the probes (all are the silicon instrument), never with the differential.
    nrows, ops = collections.Counter(), []
    for gen, _probe, pre, row_re in SILICON_PATHS:
        q = subprocess.run([sys.executable, os.path.join(ROOT, "hwprobe", gen.split()[0])] + gen.split()[1:],
                           capture_output=True, text=True)
        if q.returncode != 0:
            raise SystemExit(f"⛔ silicon: hwprobe/{gen} failed:\n" + q.stderr)
        nr = collections.Counter(re.findall(row_re, q.stdout, re.M))
        # an operation line: {"fn", fn_at, LEN, [the SSSE3 flag,] {bytes}}
        op = re.findall(r'^  \{"(' + pre + r'\w+)", ' + pre + r'\w+_at, (\d+), (?:\d+, )?\{([^}]*)\}\},$',
                        q.stdout, re.M)
        if not op or not nr:
            raise SystemExit(f"⛔ silicon: no operations/rows parsed from {gen}'s output")
        nrows.update(nr)
        ops += op
    asm = [".text"]
    for fn, n, bs in ops:
        b = [x.strip() for x in bs.split(",")]
        if len(b) != int(n):
            raise SystemExit(f"⛔ silicon: {fn} declares {n} bytes and lists {len(b)}")
        if nrows[fn]:
            asm += [f"_{fn}:", "  .byte " + ", ".join(b)]
    os.makedirs(work, exist_ok=True)
    s = os.path.join(work, "silicon.s")
    open(s, "w", encoding="utf-8").write("\n".join(asm) + "\n")
    obj = os.path.join(work, "silicon.o")
    rc, out = clang(["-c", s, "-o", obj])
    if rc != 0:
        raise SystemExit("⛔ silicon: the declared bytes do not assemble:\n" + out)
    forms = collections.defaultdict(list)
    for fn, ins in disassemble(obj).items():
        if len(ins) != 1:
            raise SystemExit(f"⛔ silicon: {fn}'s declared bytes are {len(ins)} instructions, not one")
        f = form_of(ins[0]["text"])[0]
        # ⚠️ D336: an SSE mnemonic's last letter is part of its NAME, not a width suffix — `pshufb`, `pinsrq` and
        # `pextrq` width-erase to `pshuf`, `pinsr`, `pextr` and would match no row. A form is keyed by its printed
        # mnemonic when that is a siliconTable mnemonic, and by the width-erased one otherwise (`andnq` → `andn`).
        key = silicon_key(f, mn)
        if key is not None:
            forms[f].append(strip_us(fn))
    got = {silicon_key(f, mn) for f in forms}
    why = check_silicon_join(got, mn)
    if why:
        raise SystemExit("⛔ silicon: " + why)
    for m, (files, reason) in sorted(SILICON_UNPARSED.items()):
        print(f"  silicon: {m} EXCLUDED from the join (no rows-header generator; refereed by {' + '.join(files)}; {reason})")
    return dict(forms)


SILICON_COL = "silicon-refereed (" + SILICON_PAIRS + ", hwprobe; NOT a semantic oracle)"


def silcell(r):
    """The per-row silicon cell: the row's not-covered forms the processors referee."""
    if not r.get("silicon") and not r.get("vex"):
        return "—"
    v = ", ".join(f"`{fmt_form(f)}`×{k}" for f, k in sorted(r.get("silicon", {}).items(), key=lambda t: -t[1]))
    if r.get("vex"):
        # D342 (a): the VEX table's forms, in their own labelled part of the cell.
        v += ("; " if v else "") + "VEX table (D341): " + ", ".join(
            f"`{fmt_form(f)}`×{k}" for f, k in sorted(r["vex"].items(), key=lambda t: -t[1]))
    return v + (" · **COVERED WITH SILICON**" if r.get("with_silicon") else "")


def check_disjoint(forms, sil):
    """None when no silicon form is a differential form.  `Tests/Coverage.lean`
    proves `siliconTable`'s mnemonics are in no differential table, so an overlap
    is either a pooling defect on the model side or D332's wrong-if (a second
    executable model): either way the column is no longer what it says."""
    both = sorted(fmt_form(f) for f in sil if f in forms)
    return None if not both else ("silicon form(s) also in the differential set: " + ", ".join(both)
                                  + " — pooled, or a second executable model (D332: move them to the "
                                  "differential column)")


def classify_silicon(rows, sil, vex=None):
    """Mark each row's silicon-refereed not-covered forms, and the separate
    verdict COVERED WITH SILICON.  ⛔ It never touches `all`: that is the
    differential's verdict, and `check_no_pooling` refuses if it moved.
    ⭐ D342 (a): a not-covered form in the VEX table (`vex`, differentially tested but outside the published
    figures) is marked in its own key and counts toward COVERED WITH SILICON beside the silicon forms."""
    vex = vex or {}
    for r in rows:
        if "error" in r:
            continue
        r["silicon"] = {f: k for f, k in r["missing"].items() if f in sil}
        r["vex"] = {f: k for f, k in r["missing"].items() if f in vex and f not in sil}
        r["with_silicon"] = (not r["all"] and not r["external"] and not r["badmodes"]
                             and bool(r["missing"])
                             and len(r["silicon"]) + len(r["vex"]) == len(r["missing"]))
    return rows


def check_no_pooling(snapshot, rows):
    """None when every row's differential verdict equals the snapshot taken
    BEFORE the silicon forms were loaded; else the first difference."""
    for r in rows:
        if "error" in r:
            continue
        if bool(r["all"]) != snapshot.get(r["id"]):
            return (f"{r['id']}: differential verdict {snapshot.get(r['id'])} -> {r['all']} "
                    f"after the silicon classification")
        if r.get("with_silicon") and r["all"]:
            return f"{r['id']}: counted both ALL COVERED and COVERED WITH SILICON"
    return None

# ── the candidate side ──────────────────────────────────────────────────────
def build_candidate(c, src, work, scalar):
    cid, fam, ref, kind, path, syms, extra = c
    obj = os.path.join(work, cid + ("-scalar" if scalar else "") + ".o")
    if kind == "inline":
        s = os.path.join(work, cid + ".s")
        open(s, "w", encoding="utf-8").write(path)
        rc, out = clang(["-c", s, "-o", obj])
    elif kind == "S":
        inc = ["-I", os.path.join(src, "s2n-bignum", "include"), "-DNO_IBT"]
        rc, out = clang(["-c", os.path.join(src, path), "-o", obj] + inc)
    else:
        lang = ["-x", "c++", "-std=c++11"] if kind == "cpp" else ["-std=c11"]
        inc = ["-I", os.path.join(src, os.path.dirname(path))]
        if path.startswith("hacl-star"):
            inc += ["-I", os.path.join(src, "hacl-star/dist/karamel/include"),
                    "-I", os.path.join(src, "hacl-star/dist/karamel/krmllib/dist/minimal")]
        rc, out = clang(lang + CFLAGS + (SCALAR if scalar else []) + extra + inc
                        + ["-c", os.path.join(src, path), "-o", obj])
    if rc != 0:
        return {"error": "build failed: " + out.strip().splitlines()[-1][:200]
                if out.strip() else "build failed"}
    funcs = disassemble(obj)
    missing = [s for s in syms if s not in funcs and "_" + s not in funcs]
    if missing:
        return {"error": "entry symbol(s) not in the object: " + ", ".join(missing)}
    seen, external = closure(funcs, syms, kind in ("S", "inline"))
    # the haystack's size, beside the verdict: code in the object the walk
    # never reached (for a one-routine .S file this must be 0)
    unreached = sum(1 for f in funcs if f not in seen for i in funcs[f]
                    if i["text"].split(None, 1)[0] not in ("int3", "nop", "nopw", "nopl"))
    counts, modes, n, pad = collections.Counter(), collections.Counter(), 0, 0
    for f in seen:
        for i in funcs[f]:
            mn = i["text"].split(None, 1)[0]
            if mn == "int3":            # inter-function padding, never executed
                pad += 1
                continue
            if mn.startswith("<unknown>") or mn.startswith("(bad)"):
                return {"error": f"objdump decoded non-code in `{strip_us(f)}` "
                                 "(data in text?) — refused, not guessed"}
            r = form_of(i["text"])
            if r is None:
                continue
            n += 1
            counts[r[0]] += 1
            for md in r[1]:
                modes[md] += 1
    return {"funcs": [strip_us(f) for f in seen], "external": dict(external),
            "unreached": unreached,
            "n": n, "pad": pad, "forms": counts, "modes": modes}


# ISA-extension tags for the not-covered list, so a reader sees WHY a form is
# out of reach before reading the mnemonic.
EXT = [
    (re.compile(r'^(mulx|adcx|adox|rorx|sarx|shlx|shrx|andn|bextr|blsi|blsr|blsmsk|bzhi|pdep|pext)[lq]?$'), "BMI/ADX"),
    (re.compile(r'^(pinsr|pextr|pshufb|palignr|pmins|pmaxs|pminu|pmaxu|ptest|pblend|pmulld)'), "SSSE3/SSE4"),
    (re.compile(r'^(aes|pclmul)'), "AES-NI/CLMUL"),
    (re.compile(r'^sha(1|256)'), "SHA-NI"),
    (re.compile(r'^v'), "AVX/VEX"),
    (re.compile(r'^lock'), "lock (no memory ordering)"),
]


def ext_tag(form):
    mn, ops = form
    for rx, tag in EXT:
        if rx.match(mn):
            return tag
    if any(o.lstrip("*") in ("ymm", "zmm") for o in ops):
        return "AVX/VEX"
    return ""


WIDTH = re.compile(r'^(.*?)([bwlq])$')


def widthless(form):
    """The form with its width erased: the suffix off the mnemonic, the width
    off each register class.  Two forms that agree here differ ONLY in operand
    width."""
    mn, ops = form
    # a condition code is not a width: `jb`/`jl`, `setb`/`setl` stay apart
    m = None if (BRANCHY.match(mn) or mn.startswith("set")) else WIDTH.match(mn)
    base = m.group(1) if m else mn
    return base, tuple(re.sub(r'^(\*?)r(8h|8|16|32|64)$', r'\1r', o) for o in ops)


def score(res, forms, modes_ok, mnems):
    cov = {f: k for f, k in res["forms"].items() if f in forms}
    miss = {f: k for f, k in res["forms"].items() if f not in forms}
    badmodes = {m: k for m, k in res["modes"].items() if m not in modes_ok}
    wl = {widthless(f) for f in forms}
    res["sibling"] = {f for f in miss if widthless(f) in wl}
    res.update({"covered": cov, "missing": miss, "badmodes": badmodes,
                "all": not miss and not badmodes})
    return res


def needs(r):
    return frozenset(r["missing"]) | frozenset(("mode", m) for m in r["badmodes"])


def ladder(rows):
    """Greedy: at each step add the one form that completes the most rows (ties
    by how many rows need it).  Printed as a ladder so a reader sees the price
    of each next increment, not only one answer."""
    pool = [(r["id"], needs(r)) for r in rows]
    have, steps = frozenset(), []
    while True:
        left = [(i, n - have) for i, n in pool if n - have]
        if not left:
            break
        cand = collections.Counter(f for _, n in left for f in n)
        def gain(f):
            return (sum(1 for _, n in left if n == {f}), cand[f])
        f = max(cand, key=lambda f: (gain(f), str(f)))
        if gain(f)[0] == 0:
            # nothing completes with one form: take the cheapest whole row
            i, n = min(left, key=lambda t: (len(t[1]), t[0]))
            have |= n
            steps.append((sorted(n, key=str), [i]))
            continue
        have |= {f}
        done = [i for i, n in left if not (n - have)]
        steps.append(([f], done))
    return steps


def best_unlock(rows, k):
    """The smallest union of missing forms that fully covers k more rows.
    Exact when the search is small, greedy (and SAID SO) when it is not."""
    need = [(r["id"], needs(r)) for r in rows if not r["all"] and "error" not in r]
    need.sort(key=lambda t: len(t[1]))
    if len(need) <= k:
        u = frozenset().union(*[s for _, s in need]) if need else frozenset()
        return [i for i, _ in need], u, "all incomplete rows"
    from math import comb
    # prune: only the rows whose OWN need is small can be in a cheap answer
    cand = need[:22]
    if comb(len(cand), k) <= 800000:
        best = None
        for combo in itertools.combinations(cand, k):
            u = frozenset().union(*[s for _, s in combo])
            if best is None or len(u) < len(best[1]):
                best = ([i for i, _ in combo], u)
        return best[0], best[1], f"exact over the {len(cand)} rows with the smallest needs"
    chosen, u = [], frozenset()
    pool = list(need)
    while len(chosen) < k:
        pool.sort(key=lambda t: len(t[1] - u))
        i, s = pool.pop(0)
        chosen.append(i); u |= s
    return chosen, u, "GREEDY (not proved minimal)"


# ── report ──────────────────────────────────────────────────────────────────
SSE3 = {"movddup", "movshdup", "movsldup", "haddps", "haddpd", "hsubps", "hsubpd",
        "addsubps", "addsubpd", "lddqu", "fisttp"}


def simd_content(forms):
    """How many VECTORS touch each SIMD/FP class — derived from the vectors."""
    cls = collections.defaultdict(set)
    for f, vids in forms.items():
        mn, ops = f
        o = {x.lstrip("*") for x in ops}
        tags = set()
        if "xmm" in o: tags.add("XMM operand")
        if "ymm" in o: tags.add("YMM operand")
        if "zmm" in o: tags.add("ZMM operand")
        if "x87" in o or mn.startswith("f"): tags.add("x87")
        if "mmx" in o: tags.add("MMX register")
        if mn.startswith("v") and o & {"xmm", "ymm", "zmm"}: tags.add("VEX/EVEX-encoded")
        if ext_tag(f) == "SSSE3/SSE4": tags.add("SSSE3/SSE4")
        if mn in SSE3: tags.add("SSE3")
        for t in tags:
            cls[t].update(vids)
    return {t: len(cls.get(t, ())) for t in ("XMM operand", "SSE3", "SSSE3/SSE4",
            "VEX/EVEX-encoded", "YMM operand", "ZMM operand", "x87", "MMX register")}


def render(meta, nvec, nforms, modes_ok, rows, unlock, strict_ok, all_s2n, simd=None,
           sil=None, s2n_sil=None, vex=None):
    L = []
    sib_all = set().union(*[r["sibling"] for r in rows if "error" not in r])
    w = L.append
    w("# THE PRIMITIVE CENSUS — which public scalar primitives use only tested forms\n")
    w("*Generated by `scripts/primitive_census.py`. Do not edit.* Rebuild: "
      "`python3 scripts/primitive_census.py --src <dir> --fetch --out "
      "docs/PRIMITIVE-CENSUS.md` (needs `x86lean-diff` built, clang and network; the "
      "sources are cloned into `<dir>` at the commits below).\n")
    w(f"<!-- census-model: vectors={nvec} forms={nforms} -->\n")
    w(f"**This page is a census of one day, {datetime.date.today()}, with the {nvec} vectors that the model had then.** Each count, "
      "table and verdict below is of that day, and nothing holds them against the model of today. The model has grown since: "
      "docs/EVIDENCE.md says what each form stands on now.\n")
    w("## What this measures, and what it does not\n")
    w(f"A **form** is a printed mnemonic (width suffix, condition code and prefixes "
      f"included) plus the class of each operand. The model side is the **{nvec}** "
      f"differential vectors, which execute **{nforms}** distinct forms. A candidate "
      f"is **ALL COVERED** when every form its code executes is one of them and every "
      f"addressing mode it uses is one some vector uses.\n")
    w("- **Addressing modes are checked separately, not ignored.** The model computes "
      "every effective address in one function (`Ea.offset`), so the mode is not part "
      "of the form; the modes the vectors exercise are "
      + ", ".join(f"`{m}`" for m in sorted(modes_ok))
      + ", and a candidate mode outside that set is NOT COVERED. The `strict` column "
        "keeps the mode in the form, for a reader who does not accept the collapse.")
    w("- **Coverage is a precondition for a task, not a price.** Nothing here says a "
      "covered function can be proved at an acceptable cost.")
    w("- **No decoder is modelled** (TRUSTBASE.md, \"Decode trust\"): an encoding difference that "
      "keeps the form is not a coverage difference here.")
    w("- **One compiler, one target, one set of flags:** " + meta["toolchain"]
      + ". C candidates are built twice: the default (`-O2`, clang may vectorise into "
        "SSE) and `scalar` (`-O2 -fno-vectorize -fno-slp-vectorize`). A different "
        "compiler emits different forms.")
    w("- **Calls that leave the object** are listed and mark the row; a candidate that "
      "calls out is never counted as covered. Calls and tail jumps inside the object "
      "are followed and counted with the entry.")
    w("- **The reference column is not uniform.** Only the s2n-bignum and Vale rows "
      "measure the verified artifact itself; a HACL* row measures clang's compilation "
      "of verified C; the checksum rows have a specification and test vectors and no "
      "machine-checked reference was found.")
    if sil is not None:
        w(f"- **A second instrument, in its own column (D332).** {len(sil)} forms of "
          f"{len({silicon_key(f, set(silicon_mnemonics())) for f in sil})} mnemonics are in `siliconTable`: x86isa "
          "refuses them, so no differential vector can exist, and they are refereed by "
          f"PROCESSORS instead ({SILICON_LABEL}; rows derived from the SDM's rules, the "
          "model pinned to the same rows by `decide`). That is NOT a semantic oracle — a "
          "processor agreeing on chosen rows is not a second model agreeing on the swept "
          "pre-states — so those forms are credited in a separately labelled column and "
          "verdict, **never in ALL COVERED**. The two counts may be cited side by side, "
          "never summed.")
    if vex is not None:
        w(f"- **A third population, labelled in the same column (D342).** {len(vex)} forms are executed only by the "
          f"VEX table's vectors ({VEX_LABEL}): they ARE differentially tested, but the published figures above "
          "(and ALL COVERED) count the main table alone, so a candidate's VEX-table forms are marked `VEX table` in the "
          "silicon column and count toward COVERED WITH SILICON, never toward ALL COVERED.")
    w("")
    if simd:
        w("## The vectors' SIMD and floating-point content (derived)\n")
        w("How many of that day's vectors touch each class.\n")
        w("| class | vectors |\n|---|---:|")
        for k, v in simd.items():
            w(f"| {k} | {v} |")
        w("")
    w("## The sources (fetched at these commits, never vendored)\n")
    w("| source | commit |\n|---|---|")
    for k, (url, sha) in REPOS.items():
        w(f"| [{k}]({url[:-4]}) | `{sha[:12]}` |")
    for name, why in NOT_MEASURED:
        w(f"| {name} | **NOT MEASURED** — {why} |")
    w("")
    # ⛔ A ROW THAT CALLS OUT IS NEVER COVERED (this file's own rule), and this
    # heading counted it anyway until 2026-09-30: at 1158 vectors it read 41 while
    # stdout and the by-family line read 40, the extra being HACL* Salsa20, whose
    # forms are all covered and which calls `memcpy`.  `run()` now refuses a
    # document whose heading disagrees with the count it prints.
    ok = [r for r in rows if r.get("all") and not r.get("external")]
    w(f"## The verdict: {len(ok)} of {len(rows)} candidates are ALL COVERED\n")
    fam = collections.Counter(r["family"] for r in ok if not r.get("external"))
    w("By family: " + " · ".join(f"{k} **{v}**" for k, v in sorted(fam.items())) + ".\n")
    w("`instrs` counts the instructions the walk reached from the entry (calls and "
      "branches inside the object, and fall-through between an assembly file's "
      "labels); `unreached` is the rest of the object's code — for a one-routine "
      "`.S` file it must be 0, for a compiled file it is the file's other "
      "functions — printed so a short walk cannot pass as a small function. "
      "`strict` counts not-covered forms with the addressing mode kept in the "
      "form. **Same-register operands are not a dimension here** (`xorq %r8,%r8` "
      "is the form `xorq r64,r64`), and neither is which register is used.\n")
    sh = "" if sil is None else (" " + SILICON_COL + " |")
    w("| candidate | family | reference | instrs | unreached | forms | not covered | strict | verdict |" + sh)
    w("|---|---|---|---:|---:|---:|---|---:|---|" + ("" if sil is None else "---|"))
    for r in rows:
        if "error" in r:
            w(f"| `{r['id']}` | {r['family']} | {r['ref']} | — | — | — | **{r['error']}** | — | NOT MEASURED |"
              + ("" if sil is None else " — |"))
            continue
        miss = ", ".join(f"`{fmt_form(f)}`×{k}" + ("†" if f in r["sibling"] else "")
                         + (f" ({ext_tag(f)})" if ext_tag(f) else "")
                         for f, k in sorted(r["missing"].items(), key=lambda t: -t[1]))
        bm = ", ".join(f"mode `{m}`×{k}" for m, k in r["badmodes"].items())
        miss = "; ".join(x for x in (miss, bm) if x) or "—"
        ext = r["external"]
        if ext:
            miss += "; **calls out:** " + ", ".join(f"`{k}`" for k in sorted(ext))
        verdict = "**ALL COVERED**" if r["all"] and not ext else (
            "covered, calls out" if r["all"] else f"{len(r['missing']) + len(r['badmodes'])} missing")
        sc = "" if r.get("scalar_all") is None else (
            " · scalar build: " + ("ALL COVERED" if r["scalar_all"] else
                                   f"{r['scalar_missing']} missing" if r["scalar_missing"]
                                   else "covered, calls out"))
        w(f"| `{r['id']}` | {r['family']} | {r['ref']} | {r['n']} | {r['unreached']} | {len(r['forms'])} "
          f"| {miss} | {r['strict_missing']} | {verdict}{sc} |" + ("" if sil is None else f" {silcell(r)} |"))
    w("")
    if sil is not None:
        ok_d = [r for r in rows if r.get("all") and not r.get("external")]
        ws = [r for r in rows if r.get("with_silicon")]
        w(f"## The silicon column, separately: {len(ws)} more candidates are COVERED WITH SILICON\n")
        w(f"**Referee: {SILICON_LABEL}.** A candidate is COVERED WITH SILICON when it is not "
          "ALL COVERED, does not call out of its object, uses only addressing modes the "
          "vectors use, and every form it lacks is a `siliconTable` form the processor probe "
          "executed (or, D342, a VEX-table form the differential tests outside the published figures). "
          "The verdict above is computed before these forms are loaded and the run "
          "refuses if any differential verdict moves after (D332).\n")
        w(f"**{len(ok_d)} ALL COVERED (differential, x86isa) · {len(ws)} COVERED WITH SILICON "
          "(processors, hwprobe)** — two instruments, two counts, cited side by side and never "
          "added. "
          + ("COVERED WITH SILICON: " + ", ".join(f"`{r['id']}`" for r in ws) + "." if ws else "") + "\n")
        w("The silicon-refereed forms (from `hwprobe/mk_int_rows.py`'s, `hwprobe/mk_shuf_rows.py`'s, `hwprobe/mk_simda_rows.py`'s, `hwprobe/mk_sha_rows.py`'s and `hwprobe/mk_aes_rows.py`'s declared bytes, keyed by "
          "the same disassembler and classifier as both other sides):\n")
        by = collections.defaultdict(list)
        for f in sil:
            by[silicon_key(f, set(silicon_mnemonics()))].append(f)
        for m in sorted(by):
            w(f"- `{m}`: " + ", ".join(f"`{fmt_form(f)}`" for f in sorted(by[m], key=str)))
        w("")
    ids, u, how, alsodone, steps = unlock
    w(f"## The shortest list of new forms that would unlock the next {len(ids)}\n")
    w(f"Search: {how}, over the rows that do not call out of their object. Adding "
      f"these **{len(u)}** forms (or modes) makes {len(alsodone)} more candidates ALL "
      f"COVERED: " + ", ".join(f"`{i}`" for i in alsodone) + ".\n")
    for f in sorted(u, key=lambda f: str(f)):
        if f[0] == "mode":
            w(f"- addressing mode `{f[1]}`")
        else:
            t = ext_tag(f)
            w(f"- `{fmt_form(f)}`" + (f" — {t}" if t else ""))
    w("")
    w("### The ladder: each next form, and what it completes (greedy)\n")
    w("| step | form(s) added | extension | completes | cumulative ALL COVERED |")
    w("|---:|---|---|---|---:|")
    base = sum(1 for r in rows if r.get("all") and not r.get("external"))
    tot = base
    for n, (fs, done) in enumerate(steps, 1):
        tot += len(done)
        names = ", ".join(("mode " + f[1]) if f[0] == "mode" else f"`{fmt_form(f)}`"
                          for f in fs)
        tags = ", ".join(sorted({ext_tag(f) or ("† width sibling" if f in sib_all else "base ISA")
                                 for f in fs if f[0] != "mode"})) or "—"
        w(f"| {n} | {names} | {tags} | " + ", ".join(f"`{i}`" for i in done)
          + f" | {tot} |")
    w("")
    freq = collections.Counter()
    for r in rows:
        if "error" not in r:
            for f in r["missing"]:
                freq[f] += 1
    w("## Every not-covered form, by how many candidates need it\n")
    w("† = the same mnemonic and operand shape IS tested at another width, so the "
      "form needs a vector, not new semantics (S1's five were this kind).\n")
    w("| form | candidates | tested at another width | extension |"
      + ("" if sil is None else " " + SILICON_COL + " |")
      + "\n|---|---:|---|---|" + ("" if sil is None else "---|"))
    sib = set().union(*[r["sibling"] for r in rows if "error" not in r])
    for f, k in freq.most_common():
        w(f"| `{fmt_form(f)}` | {k} | {'† yes' if f in sib else 'no'} | {ext_tag(f) or '—'} |"
          + ("" if sil is None else (" **yes** |" if f in sil else " no |")))
    w("")
    if all_s2n:
        tot, okn, byext = all_s2n
        w(f"## Appendix: every s2n-bignum x86 function\n")
        w(f"Of **{tot}** functions in `s2n-bignum/x86/` (every `.S`, each its own entry), "
          f"**{okn}** are ALL COVERED. The not-covered ones, by the extension of the forms "
          f"they miss (a function can count under more than one):\n")
        w("| missing class | functions |\n|---|---:|")
        for k, v in byext.most_common():
            w(f"| {k} | {v} |")
        w("")
        if s2n_sil is not None:
            w(f"**The silicon column, separately ({SILICON_LABEL}):** {len(s2n_sil)} of the "
              f"{tot - okn} not-covered functions lack only silicon-refereed forms (COVERED WITH "
              "SILICON). That figure is not added to the "
              f"{okn} above." + (" They are: " + ", ".join(f"`{x}`" for x in s2n_sil) + "." if s2n_sil else "") + "\n")
    return "\n".join(L) + "\n"


def fetch(src):
    os.makedirs(src, exist_ok=True)
    for name, (url, sha) in REPOS.items():
        d = os.path.join(src, name)
        if not os.path.isdir(d):
            subprocess.run(["git", "clone", "-q", "--filter=blob:none", url, d], check=True)
        subprocess.run(["git", "-C", d, "checkout", "-q", sha], check=True)


def check_pins(src):
    bad = []
    for name, (url, sha) in REPOS.items():
        q = subprocess.run(["git", "-C", os.path.join(src, name), "rev-parse", "HEAD"],
                           capture_output=True, text=True)
        if q.stdout.strip() != sha:
            bad.append(f"{name}: {q.stdout.strip() or 'absent'} != pinned {sha[:12]}")
    if bad:
        print("⛔ the sources are not at the pinned commits (run with --fetch):\n  "
              + "\n  ".join(bad))
        sys.exit(2)


def run(src, work, out):
    check_pins(src)
    os.makedirs(work, exist_ok=True)
    nvec, forms, strict_ok, modes_ok = model_forms(work)
    mnems = {f[0] for f in forms}
    rows = []
    for c in CANDIDATES:
        res = build_candidate(c, src, work, False)
        res.update({"id": c[0], "family": c[1], "ref": c[2]})
        if "error" not in res:
            score(res, forms, modes_ok, mnems)
            res["strict_missing"] = sum(1 for f in res["forms"] if f not in forms) + len(res["badmodes"])
            res["scalar_all"] = None
            if c[3] in ("c", "cpp"):
                s = build_candidate(c, src, work, True)
                if "error" not in s:
                    score(s, forms, modes_ok, mnems)
                    res["scalar_all"] = s["all"] and not s["external"]
                    res["scalar_missing"] = len(s["missing"]) + len(s["badmodes"])
        rows.append(res)
    # ⛔ THE CONTROLS, CHECKED BEFORE ANYTHING IS WRITTEN.  The PoC must read
    # ALL COVERED (S1 added its five forms); a SHA-NI routine must NOT, and must
    # name a sha256 form — otherwise the instrument, not the model, is speaking.
    byid = {r["id"]: r for r in rows}
    poc, neg = byid["crc32-poc"], byid["vale-sha256"]
    # the PoC's size is DERIVED from its own text, not typed: every line that is
    # neither a directive, a label nor a comment is one instruction
    want = sum(1 for l in CRC_POC.splitlines()
               if l.strip() and not l.strip().startswith((".", "#")) and not l.strip().endswith(":"))
    if "error" in poc or poc["n"] != want:
        print(f"⛔ POSITIVE CONTROL FAILED: the census walked {poc.get('n')} of the PoC's "
              f"{want} instructions — the walk, not the model, is the subject")
        sys.exit(3)
    if "error" in poc or not poc["all"]:
        print("⛔ POSITIVE CONTROL FAILED: the CRC-32 PoC does not read ALL COVERED:",
              poc.get("error") or [fmt_form(f) for f in poc["missing"]], poc.get("badmodes"))
        sys.exit(3)
    if "error" in neg or neg["all"] or not any(f[0].startswith("sha256") for f in neg["missing"]):
        print("⛔ NEGATIVE CONTROL FAILED: the SHA-NI routine is not reported missing sha256rnds2")
        sys.exit(3)
    errs = [r for r in rows if "error" in r]
    # ⛔ D332: the differential verdict is SNAPSHOT before the silicon forms
    # exist in this process, and every guard below compares against it.
    snapshot = {r["id"]: bool(r["all"]) for r in rows if "error" not in r}
    sil = silicon_forms(work)
    vex = vex_forms(work, forms)
    both = sorted(fmt_form(f) for f in vex if f in sil)
    if both:
        print("⛔ D342 NO-POOLING: form(s) in BOTH the VEX table and the silicon column: " + ", ".join(both))
        sys.exit(3)
    why = check_disjoint(forms, sil) or check_no_pooling(snapshot, classify_silicon(rows, sil, vex))
    if why:
        print("⛔ D332 NO-POOLING: " + why)
        sys.exit(3)
    s2n_sil = []
    # the appendix: every s2n-bignum x86 function
    tot, okn, byext = 0, 0, collections.Counter()
    for sub in sorted(os.listdir(os.path.join(src, S2N))):
        d = os.path.join(src, S2N, sub)
        if not os.path.isdir(d):
            continue
        for fn in sorted(os.listdir(d)):
            if not fn.endswith(".S"):
                continue
            nm = fn[:-2]
            r = build_candidate((nm, "", "", "S", S2N + sub + "/" + fn, [nm], []), src, work, False)
            if "error" in r:
                continue
            tot += 1
            score(r, forms, modes_ok, mnems)
            d_all = bool(r["all"])
            classify_silicon([r], sil, vex)
            if bool(r["all"]) != d_all:
                print(f"⛔ D332 NO-POOLING: s2n `{nm}` changed differential verdict")
                sys.exit(3)
            if r["with_silicon"]:
                s2n_sil.append(nm)
            if r["all"] and not r["external"]:
                okn += 1
            else:
                tags = {ext_tag(f) or "base-ISA form untested" for f in r["missing"]}
                if r["badmodes"]:
                    tags.add("addressing mode")
                if r["external"]:
                    tags.add("calls out")
                for t in tags:
                    byext[t] += 1
    # a row that calls out of its object is not unlocked by any form, so it is
    # outside the search (and named in its own row as calling out)
    open_rows = [r for r in rows if "error" not in r and not r["all"]
                 and not r["external"]]
    ids, u, how = best_unlock(open_rows, 10)
    alsodone = [r["id"] for r in open_rows if needs(r) <= u]
    unlock = (ids, u, how, alsodone, ladder(open_rows))
    q = subprocess.run(["clang", "--version"], capture_output=True, text=True)
    meta = {"toolchain": f"`{q.stdout.splitlines()[0]}`, `-target {TARGET}`, "
                         f"`{' '.join(CFLAGS)}`, disassembled by `objdump` (LLVM)"}
    text = render(meta, nvec, len(forms), modes_ok, rows, unlock, strict_ok, (tot, okn, byext),
                  simd_content(forms), sil, s2n_sil, vex)
    ok = [r["id"] for r in rows if r.get("all") and not r.get("external")]
    if sorted(ok) != sorted(i for i, a in snapshot.items() if a and not byid[i]["external"]):
        print("⛔ D332 NO-POOLING: the ALL COVERED list differs from the pre-silicon snapshot")
        sys.exit(3)
    ws = [r["id"] for r in rows if r.get("with_silicon")]
    m = re.search(r"^## The verdict: (\d+) of (\d+) candidates", text, re.M)
    if not m or int(m.group(1)) != len(ok) or int(m.group(2)) != len(rows):
        print(f"⛔ the document's verdict heading ({m.group(0) if m else 'absent'}) "
              f"disagrees with the count this run prints ({len(ok)} of {len(rows)})")
        sys.exit(3)
    if out:
        open(out, "w", encoding="utf-8").write(text)
    print(f"primitive-census: vectors={nvec} forms={len(forms)} modes={sorted(modes_ok)}")
    print(f"primitive-census: {len(ok)} of {len(rows)} ALL COVERED ({len(errs)} not measured): "
          + " ".join(ok))
    print(f"primitive-census: {len(unlock[1])} form(s) unlock {len(unlock[3])} more ({unlock[2]}); "
          f"ladder {len(unlock[4])} steps")
    print(f"primitive-census: s2n-bignum appendix {okn}/{tot} ALL COVERED")
    print(f"primitive-census: SILICON COLUMN (separate, never summed; {SILICON_LABEL}): "
          f"{len(sil)} forms of {len({silicon_key(f, set(silicon_mnemonics())) for f in sil})} siliconTable mnemonics; "
          f"{len(ws)} COVERED WITH SILICON: " + " ".join(ws)
          + f"; s2n appendix {len(s2n_sil)} COVERED WITH SILICON")
    print(f"primitive-census: VEX TABLE (separate, never summed; {VEX_LABEL}): {len(vex)} forms; credited in "
          f"{sum(1 for r in rows if r.get('vex'))} candidate row(s): "
          + " ".join(r["id"] for r in rows if r.get("vex")))
    print("primitive-census: controls OK (CRC-32 PoC covered; SHA-NI routine refused; "
          "differential verdict unmoved by the silicon column)")
    return 0


# ── selftest: the classifier, on shapes, both directions ────────────────────
def selftest():
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    cases = [
        ("movl\t%ecx, %eax", (("movl", ("r32", "r32")), ())),
        ("movl\t$0xffffffff, %eax", (("movl", ("imm", "r32")), ())),
        ("xorl\t0x3000(,%rcx,4), %eax", (("xorl", ("m", "r32")), ("index",))),
        ("movzbl\t(%rdi), %ecx", (("movzbl", ("m", "r32")), ("base",))),
        ("leaq\t0x1234(%rip), %rax      # 0x22f2 <x>", (("leaq", ("m", "r64")), ("rip",))),
        ("movq\t%fs:0x28, %rax", (("movq", ("m", "r64")), ("fs:abs",))),
        ("addq\t(%rbx,%rcx,8), %rax", (("addq", ("m", "r64")), ("base+index",))),
        ("jne\t0x100a <crc+0xa>", (("jne", ("rel",)), ())),
        ("callq\t*%rax", (("callq", ("*r64",)), ())),
        ("jmpq\t*0x8(%rax)", (("jmpq", ("*m",)), ("base",))),
        ("rep\t\tstosq\t%rax, %es:(%rdi)", (("rep stosq", ("r64", "m")), ("base",))),
        ("lock\t\txaddl\t%eax, (%rdi)", (("lock xaddl", ("r32", "m")), ("base",))),
        ("shrl\t$0x8, %eax", (("shrl", ("imm", "r32")), ())),
        ("shrl\t%cl, %eax", (("shrl", ("r8", "r32")), ())),
        ("mulxq\t%rcx, %rax, %rdx", (("mulxq", ("r64", "r64", "r64")), ())),
        ("pxor\t%xmm1, %xmm0", (("pxor", ("xmm", "xmm")), ())),
        ("movb\t%ah, %al", (("movb", ("r8h", "r8")), ())),
        ("retq", (("retq", ()), ())),
    ]
    bad = 0
    for text, want in cases:
        got = form_of(text)
        if got != want:
            print(f"⛔ form_of({text!r}) = {got}, want {want}"); bad += 1
    # the two directions a classifier can fail: a merge and a split
    if form_of("movl\t%ecx, %eax")[0] == form_of("movq\t%rcx, %rax")[0]:
        print("⛔ widths merged"); bad += 1
    if form_of("movq\t(%rbx), %rax")[0] != form_of("movq\t0x10(%rbx,%rcx,4), %rax")[0]:
        print("⛔ addressing modes split the form"); bad += 1
    if form_of("movq\t(%rbx), %rax")[1] == form_of("movq\t0x10(%rbx,%rcx,4), %rax")[1]:
        print("⛔ addressing modes not distinguished in the mode check"); bad += 1
    # unlock: a plant where the answer is known
    rows = [{"id": "a", "all": False, "missing": {("x", ()): 1}, "badmodes": {}},
            {"id": "b", "all": False, "missing": {("x", ()): 1, ("y", ()): 1}, "badmodes": {}},
            {"id": "c", "all": False, "missing": {("z", ()): 1, ("w", ()): 1, ("v", ()): 1}, "badmodes": {}}]
    ids, u, _ = best_unlock(rows, 2)
    if sorted(ids) != ["a", "b"] or len(u) != 2:
        print(f"⛔ best_unlock picked {ids} with {len(u)} forms; want a,b with 2"); bad += 1
    # the ladder: `x` completes a AND is half of b, so it must come first
    st = ladder(rows)
    if not st or st[0][0] != [("x", ())] or st[0][1] != ["a"]:
        print(f"⛔ ladder's first step is {st[:1]}; want x completing a"); bad += 1
    # a width sibling is found, and a condition code is NOT a width
    if widthless(("addl", ("r32", "r32"))) != widthless(("addq", ("r64", "r64"))):
        print("⛔ addl/addq not width siblings"); bad += 1
    if widthless(("jb", ("rel",))) == widthless(("jl", ("rel",))):
        print("⛔ jb/jl read as width siblings"); bad += 1
    # ⭐ D332 NO-POOLING, both directions on one fixture: the honest classifier
    # passes and gives COVERED WITH SILICON to exactly the row that lacks only a
    # silicon form; two plants that POOL must red the guard.
    MX = ("mulxq", ("r64", "r64", "r64"))
    AD = ("addq", ("r64", "r64"))
    dforms, smods = {AD: ["v"]}, {"base"}
    sil = {MX: ["i_mulxq_rr"]}

    def fx():
        mk = lambda i, fs, ext=None, md=None: dict(id=i, forms=fs, modes=md or {}, external=ext or {})
        rs = [mk("only-diff", {AD: 1}), mk("only-sil", {AD: 1, MX: 2}),
              mk("sil-and-other", {MX: 1, ("pshufb", ("xmm", "xmm")): 1}),
              mk("sil-calls-out", {MX: 1}, ext={"memcpy": 1}),
              mk("sil-bad-mode", {MX: 1}, md={"rip": 1})]
        for r in rs:
            score(r, dforms, smods, set())
        return rs
    rs = fx()
    snap = {r["id"]: bool(r["all"]) for r in rs}
    why = check_no_pooling(snap, classify_silicon(rs, sil))
    got = [r["id"] for r in rs if r["with_silicon"]]
    if why or got != ["only-sil"] or [r["id"] for r in rs if r["all"]] != ["only-diff"]:
        print(f"⛔ honest silicon classification: why={why} with_silicon={got}"); bad += 1
    # plant 1: a classifier that marks a silicon-completed row ALL COVERED
    rs = fx()
    for r in classify_silicon(rs, sil):
        if r["with_silicon"]:
            r["all"] = True
    if check_no_pooling(snap, rs) is None:
        print("⛔ PLANT (pooling classifier) not caught by check_no_pooling"); bad += 1
    # plant 2: the realistic defect — the differential re-scored with silicon pooled in
    rs = fx()
    for r in rs:
        score(r, {**dforms, **sil}, smods, set())
    if check_no_pooling(snap, classify_silicon(rs, sil)) is None:
        print("⛔ PLANT (silicon pooled into the scorer) not caught by check_no_pooling"); bad += 1
    # plant 3: a silicon form placed in the differential set
    if check_disjoint(dforms, sil) is not None or check_disjoint({**dforms, **sil}, sil) is None:
        print("⛔ check_disjoint does not separate the two sets"); bad += 1
    # D342 (a): a VEX-table form counts toward COVERED WITH SILICON beside a silicon one, never toward ALL COVERED
    VX = ("vpxor", ("xmm", "xmm", "xmm"))
    vx = {VX: ["vpxor_xxx"]}
    rs = [dict(id=i, forms=fs, modes={}, external={}) for i, fs in
          (("vex-only", {VX: 1}), ("vex-and-sil", {VX: 1, MX: 1}), ("vex-and-other", {VX: 1, ("vpmulld", ("xmm",)): 1}))]
    for r in rs:
        score(r, dforms, smods, set())
    snap = {r["id"]: bool(r["all"]) for r in rs}
    why = check_no_pooling(snap, classify_silicon(rs, sil, vx))
    got = [r["id"] for r in rs if r["with_silicon"]]
    if why or got != ["vex-only", "vex-and-sil"] or any(r["all"] for r in rs):
        print(f"⛔ D342 VEX classification: why={why} with_silicon={got}"); bad += 1
    if [r["id"] for r in classify_silicon(rs, sil) if r["with_silicon"]] != []:
        print("⛔ D342: without the VEX table, a VEX-only row read COVERED WITH SILICON"); bad += 1
    # ⭐ D491 (row 193): the join's width key and its exclusions. Each arm is a case the old join got wrong, or a plant of
    # one refusal; the count printed below is this list's length, never a typed number.
    T = {"vcvtsi2sdl", "vcvtsi2sdq", "hlt", "pshufb"}
    ex = {"hlt": (("hwprobe/hlt_probe.c",), "fixture")}
    d491 = [
        ("a register-source vcvtsi2sd keys to its suffixed row by its source's width",
         silicon_key(("vcvtsi2sd", ("r32", "xmm", "xmm")), T) == "vcvtsi2sdl"
         and silicon_key(("vcvtsi2sd", ("r64", "xmm", "xmm")), T) == "vcvtsi2sdq"),
        ("a memory-source form keeps its printed suffix",
         silicon_key(("vcvtsi2sdl", ("m", "xmm", "xmm")), T) == "vcvtsi2sdl"),
        ("a mnemonic outside the census's WIDTH_KEYED takes no suffix", width_keyed(("pshufb", ("r32", "xmm"))) == "pshufb"),
        ("control: probed forms plus a live exclusion cover the table",
         check_silicon_join({"vcvtsi2sdl", "pshufb"}, {"vcvtsi2sdl", "pshufb", "hlt"}, ex) is None),
        ("an unprobed row with no exclusion refuses",
         "no probed form: hlt" in (check_silicon_join({"pshufb"}, {"pshufb", "hlt"}, {}) or "")),
        ("a stale exclusion (the mnemonic now has a probed form) refuses",
         "now have a probed form" in (check_silicon_join({"hlt", "pshufb"}, {"pshufb", "hlt"}, ex) or "")),
        ("an exclusion of a mnemonic that is not a row refuses",
         "not siliconTable rows" in (check_silicon_join({"pshufb"}, {"pshufb"}, ex) or "")),
        ("an exclusion whose referee files are gone refuses",
         "referee files are gone" in (check_silicon_join({"pshufb"}, {"pshufb", "hlt"},
                                                          {"hlt": (("hwprobe/no_such_probe.c",), "fixture")}) or "")),
        ("an exclusion that names no referee file refuses",
         "referee files are gone" in (check_silicon_join({"pshufb"}, {"pshufb", "hlt"}, {"hlt": ((), "fixture")}) or "")),
        ("the shipped exclusions name files that exist",
         all(os.path.exists(os.path.join(ROOT, p)) for files, _why in SILICON_UNPARSED.values() for p in files)),
    ]
    for name, good in d491:
        if not good:
            print(f"⛔ D491 arm: {name}"); bad += 1
    print("primitive-census selftest:", "FAIL" if bad else f"OK ({len(cases)} shapes + 13 arms + {len(d491)} D491 arms)")
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src")
    ap.add_argument("--work")
    ap.add_argument("--out")
    ap.add_argument("--fetch", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    # Row 188 (D510): the silicon join ALONE, over this tree, with no pinned sources. D491's selftest arms the join's
    # rule on hand-built sets; this runs it on the real `siliconTable` and the real probes (clang + objdump, the same
    # path as the census), so a new row with no probed form refuses in CI instead of waiting for a hand run.
    ap.add_argument("--silicon-join", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    if a.silicon_join:
        work = a.work or tempfile.mkdtemp(prefix="x86lean-primitive-census-silicon-")
        forms = silicon_forms(work)
        print(f"primitive-census silicon join: OK ({len(forms)} probed forms join siliconTable; "
              f"{len(SILICON_UNPARSED)} exclusion(s) printed above)")
        return 0
    if not a.src:
        ap.error("--src DIR is required (the directory the pinned sources are cloned into)")
    if a.fetch:
        fetch(a.src)
    work = a.work or os.path.join(a.src, "_census_work")
    return run(a.src, work, a.out)


if __name__ == "__main__":
    sys.exit(main())
