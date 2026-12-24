#!/usr/bin/env python3
"""form_sweep.py — D599 (row 310): how much of the census's COVERED figure is in a form no differential vector runs?

The census credits a MNEMONIC (docs/DEMAND-CENSUS.md: "an UPPER BOUND on form-level coverage"). The referee is run on FORMS: the 1,835 vectors of Tests/Vectors.lean. This tool
puts the two side by side. For every instruction of the corpus that `demand_census._decide` covers (class (a), the differential one), it reads

  shape    the operand kinds, in AT&T order: `i` an immediate, `m` an address, `r8` `r16` `r32` `r64` (and `h8`, AH to BH), `x` `y` `z` `mm` `k`, `rel` a branch target, `*` an indirect one
  address  what `Ea.offset` computes: the segment, a base, RIP or none, the index's scale, and whether there is a displacement. `%rsp` and `%r12` need a SIB byte and disp8 is not
           disp32, but those are the decoder's facts, not the model's, and they are one kind here

and asks whether some vector OF THAT PRINTED MNEMONIC has the shape, and whether ANY vector has the address. The vectors are read from their BYTES, through the same disassembler.
A form no vector runs is not a form the model lacks: it is one the words "differentially tested" do not reach.

THE TWO HALVES. The corpus half needs the binaries, and is committed (docs/FORM-COVERAGE.md.json). The vector half is in the tree. `--check` needs no corpus: it derives the document
from that JSON and from the vectors as they are now, so a vector added or dropped reds it until the document is written again.

THE OTHER CLASSES (D604). What a processor or a VEX vector referees is credited by mnemonic too, so the same question is asked of it, operand shape by operand shape: is the form run by some
probe or some vector? A probe's form is read from the bytes its generator or its `.S` file declares, and for the MMX probes, whose instruction is inline in C, from its rows' labels.
An address is `Ea.offset`'s, whatever instruction carries it, so the second table answers for every class and is not asked again.

NOT READ, and printed in the document: the kernel's column; the encoding (`83 /7` and `81 /7`
are one shape; which of two encodings a vector has is the assembler's choice); an operand's VALUE (a shift by 0 is the shape a shift by 5 is).

Usage: form_sweep.py --corpus DIR     read the corpus, write the JSON and the document (about a minute)
       form_sweep.py --write          write the document again from the committed JSON (after a vector is added)
       form_sweep.py --check          rc 1 unless the document is what the JSON and the vectors derive
       form_sweep.py --selftest       no corpus
rc 0 done · 1 the document is stale, or a selftest arm is red · 2 refused (nothing read, a total that is not the census's, a file or a tool that cannot be read or run)"""
import collections
import concurrent.futures
import contextlib
import glob
import io
import json
import multiprocessing
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import demand_census as D  # noqa: E402
import portable as P  # noqa: E402

DOC = os.path.join(ROOT, "docs", "FORM-COVERAGE.md")
KERNEL = "vmlinux-kernel"
# The census's classes beside (a), and the published field each belongs to.
CLASSES = {"silicon": "silicon", "silicon-vex": "silicon", "silicon-evex": "silicon_evex", "vex": "vex", "bound": "bound"}
# Probes whose instruction is inline in C: the generators' six MMX sets, whose rows are labelled `<mnemonic>_<rr|rm|mr|rg|gr>_...`, and the two MMX<->XMM moves.
MMX_SETS = ["mk_mmxsil_rows.py"] + ["mk_mmxsil_rows.py --set-" + s for s in "bcdef"]
MMX_LABEL = {"rr": "mm,mm", "rm": "m,mm", "mr": "mm,m", "rg": "mm,r32", "gr": "r32,mm"}
MMX_IMM = {"pshufw", "palignr", "pinsrw", "pextrw"}
MMX_MOVES = {"movq2dq": "mm,x", "movdq2q": "x,mm"}
# The probes whose instruction is inline in C (D691): the row macros' assembly text (`_p` and `nop` are plants), and the two whose operation is a word of one string.
INLINE = ["mmx87_probe.c", "packss_mm_probe.c", "pmaddwd_mm_probe.c", "t0_probe.c", "t1_probe.c", "t2_probe.c", "zall_probe.c"]
INLINE_ROW = re.compile(r'(?m)^(?:ROW|IMG|POP|SIG)\((\w+?),\s+(?:\w+,\s+)?"([^"]+)"')
INLINE_MM = re.compile(r'RUN2\("(\w+)"|%1, %%mm1\\n\\t(p\w+) %%mm1, %%mm0')
PREFIXES = {"lock", "rep", "repe", "repne", "repz", "repnz", "notrack", "data16", "bnd", "addr32", "rex64"}
BRANCH = re.compile(r"^(?:j[a-z]+|call[ql]?|loop\w*|xbegin)$")
NAMED = {**{r: "r64" for r in "rax rbx rcx rdx rsi rdi rbp rsp".split()}, **{r: "r32" for r in "eax ebx ecx edx esi edi ebp esp".split()},
         **{r: "r16" for r in "ax bx cx dx si di bp sp".split()}, **{r: "r8" for r in "al bl cl dl sil dil bpl spl".split()}, **{r: "h8" for r in "ah bh ch dh".split()}}


def reg_kind(name):
    """The kind of a register's name, or None: a name this tool does not know is refused by its caller, never guessed."""
    if name in NAMED:
        return NAMED[name]
    m = re.fullmatch(r"r(?:[89]|1[0-5])([dwb]?)", name)
    if m:
        return {"": "r64", "d": "r32", "w": "r16", "b": "r8"}[m.group(1)]
    m = re.fullmatch(r"([xyz])mm\d+|(mm)[0-7]|(k)[0-7]|(st)(?:\(\d\))?|([cdefgs]s)|([cd]r\d+|db\d)", name)
    if m:
        return next(g if i < 4 else ("sreg", "sys")[i - 4] for i, g in enumerate(m.groups()) if g)
    return None


def operands(text):
    """The operands of one instruction's text: LLVM's annotation and a branch's `<symbol>` are not part of them."""
    text = re.sub(r"<[^>]*>", "", text.split("#", 1)[0])
    out, depth, cur = [], 0, ""
    for ch in text:
        depth += (ch in "({") - (ch in ")}")
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    return out + ([cur.strip()] if cur.strip() else [])


ADDRESS = re.compile(r"^(?:%(\w\w):)?(-?0x[0-9a-f]+|-?\d+)?(?:\(([^)]*)\))?$")


def address_kind(t):
    """`seg:base+index+disp` of an address, as `Ea.offset` sees it."""
    m = ADDRESS.match(t)
    if not m:
        raise ValueError("an address this tool cannot read: %r" % t)
    seg, disp, inner = m.groups()
    part = [x.strip().lstrip("%") for x in (inner or "").split(",")] + ["", ""]
    base, index, scale = part[0], part[1], part[2] or "1"
    b = "none" if not base else "rip" if base == "rip" else "base" if reg_kind(base) == "r64" else "base(%s)" % (reg_kind(base) or base)
    i = "-" if not index or index == "riz" else ("idx" if reg_kind(index) == "r64" else reg_kind(index) or index) + "*" + scale
    return "%s:%s+%s+%s" % (seg if seg in ("fs", "gs") else "-", b, i, "disp" if disp and int(disp, 0) else "0")


def form(mn, text):
    """(shape, address kind or "-") of one instruction."""
    kinds, ad = [], "-"
    for t in operands(text):
        star, t = "*" if t.startswith("*") else "", t.lstrip("*")
        deco = re.sub(r"%k\d", "%k", "".join(re.findall(r"\{[^}]*\}", t)))
        t = re.sub(r"\s*\{[^}]*\}", "", t).strip()
        if t.startswith("$"):
            k = "i"
        elif t.startswith("%") and ":" not in t and reg_kind(t[1:]):
            k = reg_kind(t[1:])
        elif BRANCH.match(mn) and not star and "(" not in t and not t.startswith("%"):
            k = "rel"
        elif t:
            k, ad = "m", address_kind(t)
        else:
            k = ""
        kinds.append(star + k + deco)
    return ",".join(kinds), ad


def instructions(lines):
    """(mnemonic, kind, operand text, is-EVEX) per instruction, by the census's own line rules: its regexes, its `int3` padding rule, its `lock` line."""
    run, lock = 0, False
    for ln in lines:
        ln, evex = D.raw_split(ln)
        m = D.INSN_RE.match(ln)
        if not m:
            continue
        mn, ops = m.group(2), m.group(3)
        if mn == "int3":
            run += 1
            continue
        if run == 1:
            yield "int3", "plain", "", False
        run = 0
        if mn == "lock" and not ops.strip():
            lock = True
            continue
        seg = D.SEGMENT_RE.search(ops) and D.to_roster(mn) != "nop"
        yield mn, "lock" if lock else "vector" if D.VECTOR_RE.search(ops) else "segment" if seg else "plain", ops, evex
        lock = False
    if run == 1:
        yield "int3", "plain", "", False


def unprefixed(mn, ops, kind="plain"):
    """A prefix moved in front: (prefixes and mnemonic, operands). `rep`'s kind objdump prints as the mnemonic; `lock` it prints on a line of its own,
    which `instructions` has joined and says in the kind. A locked form is another form than the unlocked one, and a vector of one runs one (D618)."""
    pre = "lock " if kind == "lock" else ""
    while mn in PREFIXES and ops.strip():
        pre, (mn, *rest) = pre + mn + " ", ops.split(None, 1)
        ops = rest[0] if rest else ""
    return pre + mn, ops


def tool(argv):
    """What clang or objdump prints, or a refusal that names the tool: neither one missing nor one that fails is a stale document (D618)."""
    try:
        r = subprocess.run(argv, capture_output=True, text=True)
    except OSError as e:
        raise SystemExit("⛔ form_sweep REFUSES: %s does not run (%s)" % (argv[0], e.strerror))
    if r.returncode:
        raise SystemExit("⛔ form_sweep REFUSES: %s fails on %s: %s" % (argv[0], os.path.basename(argv[-1]), r.stderr.strip()[:200]))
    return r.stdout


def read_file(job):
    """`read_one`, for a pool: a SystemExit ends the worker and its job is never answered, so the sweep would wait for ever. It travels as an error instead (D618)."""
    try:
        return read_one(job)
    except SystemExit as e:
        raise RuntimeError(str(e.code))


def read_one(job):
    """(column, {(class, mnemonic, shape, address): n} over every credited class, instructions read) of one ELF file."""
    col, path = job
    model, memo, cnt, total = D.model_mnemonics(), {}, collections.Counter(), 0
    with subprocess.Popen(D.OBJDUMP_DISASM + [path], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, bufsize=1 << 20) as pr:
        for mn, kind, ops, evex in instructions(pr.stdout):
            total += 1
            key = (mn, kind, ops, evex)
            got = memo.get(key)
            if got is None:
                _row, cov, cls = D._decide(D.width_key(mn, ops), D.isa_bucket(mn, ops, kind, evex), model)
                name, rest = unprefixed(mn, ops, kind)
                got = ("a" if cov else cls, name, *form(name.split()[-1], rest)) if cov or cls in CLASSES else False
                if len(memo) > 400000:
                    memo.clear()
                memo[key] = got
            if got:
                cnt[got] += 1
        if pr.wait():
            raise SystemExit("⛔ form_sweep: objdump refused %s" % path)
    return col, cnt, total


def vectors(src=None):
    """[(id, bytes)] of every vector, or a refusal: the count parsed must be the count of `bytes :=` fields."""
    if src is None:
        src = open(os.path.join(ROOT, "Tests", "Vectors.lean"), encoding="utf-8").read()
    got = re.findall(r'id := "([^"]+)"\s*,\s*mnemonic := "[^"]+"\s*,\s*asm := "[^"]+"\s*,\s*bytes := "([0-9a-f]+)"', src)
    if not got or len(got) != src.count('bytes := "'):
        raise SystemExit("⛔ form_sweep REFUSES: %d vectors parsed of %d `bytes` fields" % (len(got), src.count('bytes := "')))
    return got


def vector_forms(vecs, sources=None):
    """({mnemonic: {shape}}, {address kind: n}) from the vectors' bytes: clang lays the bytes out, objdump reads them. `sources` as in `probe_forms`, with the vectors' ids."""
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-") as td:
        s, o = os.path.join(td, "v.S"), os.path.join(td, "v.o")
        with open(s, "w", encoding="utf-8") as fh:
            fh.write(".text\n" + "".join("v%d: .byte %s\n" % (n, ",".join("0x" + b[j:j + 2] for j in range(0, len(b), 2))) for n, (_i, b) in enumerate(vecs)))
        tool(["clang", "-target", "x86_64-unknown-linux-gnu", "-o", o, "-c", s])
        text = tool(D.OBJDUMP_DISASM + [o])
    shapes, addrs, read = collections.defaultdict(set), collections.Counter(), 0
    parts = re.split(r"(?m)^[0-9a-f]+ <v(\d+)>:$", text)
    for n, part in zip(parts[1::2], parts[2::2]):
        got = list(instructions(part.splitlines()))
        if not got:
            continue
        mn, kind, ops, evex = got[0]
        name, rest = unprefixed(mn, ops, kind)
        sh, ad = form(name.split()[-1], rest)
        shapes[name].add(sh)
        if sources is not None:
            sources.setdefault((name, sh, bool(evex)), set()).add(vecs[int(n)][0])
        addrs[ad] += ad != "-"
        read += 1
    if read != len(vecs):
        raise SystemExit("⛔ form_sweep REFUSES: %d of %d vectors read back from their bytes" % (read, len(vecs)))
    return shapes, addrs


def probe_texts():
    """[(source, the x86 functions' names and bytes)] of every probed operation a generator declares: `{"fn", fn_at, LEN, {bytes}}`, the line the silicon join reads."""
    import primitive_census as PC
    names = list(dict.fromkeys(["mk_rows.py"] + [g for g, *_rest in PC.SILICON_PATHS] + MMX_SETS + ["mk_tiny_rows.py --cu"] + sorted(os.path.basename(f) for f in glob.glob(os.path.join(ROOT, "hwprobe", "mk_*_rows.py"))
                                                                            if os.path.basename(f) not in {g.split()[0] for g, *_ in PC.SILICON_PATHS})))

    def one(g):
        r = subprocess.run([sys.executable, os.path.join(ROOT, "hwprobe", g.split()[0])] + g.split()[1:], capture_output=True, text=True, stdin=subprocess.DEVNULL)
        return g, r.returncode, r.stdout
    inline = [(f, 0, open(os.path.join(ROOT, "hwprobe", f), encoding="utf-8").read()) for f in INLINE]
    with concurrent.futures.ThreadPoolExecutor(min(6, os.cpu_count() or 1)) as ex:
        return list(ex.map(one, names)) + inline


def evex_name(mn):
    return "{evex} " + mn


def shipped(c):
    """The C text without the branches that only a plant compiles (D699): `#ifdef PLANT...`, `#if defined(PLANT...)`, and the `#else` of `#ifndef PLANT...` and of
    `#if !defined(PLANT...)` (D703). ⛔ Those shapes and no more: another condition that names a plant is refused (line 225), for a guess kept the plant's
    branch and dropped the real one. A condition that names no plant keeps all its branches, and a comment on its line is no part of it."""
    out, stack = [], []                                       # for each open condition: is this branch read, and has the shipped one been met
    for ln in c.split("\n"):
        m = re.match(r"\s*#\s*(ifdef|ifndef|if|elif|else|endif)\b(.*)", ln)
        if not m:
            out += [ln] if all(r for r, _done in stack) else []
        elif m[1] == "endif":
            stack.pop()
        else:
            done = stack.pop()[1] if m[1] in ("elif", "else") else False
            cond = re.sub(r"/\*.*?\*/|//.*", " ", m[2]).strip()
            plant = "PLANT" in cond
            if plant and not re.fullmatch(r"PLANT\w*" if m[1] in ("ifdef", "ifndef") else r"!?\s*defined\s*\(\s*PLANT\w*\s*\)", cond):
                raise SystemExit("⛔ form_sweep REFUSES: a condition on a plant in a shape that is not read, so neither branch is known to ship: " + ln.strip())
            ships = plant and (m[1] == "ifndef" or cond.startswith("!"))
            stack.append((not done and (ships or not plant), done or ships))
    return "\n".join(out)


def probe_forms(texts, asm_files, sources=None, dead=None):
    """({mnemonic: {shape}}, {source: operations read}) of every probe: the generators' declared bytes, the `<name>_at` functions of the `.S` files, the inline probes' row labels.
    An EVEX form stands under `evex_name` of its mnemonic: the model has another rule for it, and a probe of the one encoding says nothing of the other.
    `sources`, if a dict is given, takes {(mnemonic, shape, is-EVEX): {(source, function)}} beside them, for the page that says WHICH probe runs a form (D691).
    ⛔ WHAT IS NO FORM (D699): a function whose first bytes are no instruction, which a processor must refuse (`dead`, if a set is given, takes it): objdump
    says `<unknown>` and goes on inside it, and what it reads there is no instruction of anybody's. And `nop` with no operand: no set probes it, each one is a plant.
    What a set reads of a form can be a part of its rule only (mmx87_probe.c judges the x87 tag word and TOP): evidence_table.py says which (PART)."""
    shapes, read, ops, whose = collections.defaultdict(set), collections.Counter(), [], []

    def add(src, fn, mn, kind, text, evex=False):
        name, rest = unprefixed(mn, text, kind)
        put(src, fn, name, form(name.split()[-1], rest)[0], evex)

    def put(src, fn, name, shape, evex=False):
        if (name, shape) == ("nop", ""):
            return
        shapes[evex_name(name) if evex else name].add(shape)
        if sources is not None:
            sources.setdefault((name, shape, bool(evex)), set()).add((src, fn))
    for g, _rc, out in texts:
        out = shipped(out) if g in INLINE else out
        got = re.findall(r'(?m)^\s*\{"(\w+)", \w+_at, (\d+), (?:\d+, )?\{((?:0x[0-9a-f]{2}(?:, )?)+)\}\},?$', out)
        got += [x for x in re.findall(r'(?m)^\s*\{"\w+", (\w+), \1_at, \d+, (\d+), \{((?:0x[0-9a-f]{2}(?:, )?)+)\}\},?$', out) if "nop" not in x[0]]      # mk_tiny_rows.py's; its NOPs are plants
        for fn, n, bs in got:
            b = [x.strip() for x in bs.split(",")]
            if len(b) != int(n):
                raise SystemExit("⛔ form_sweep REFUSES: %s declares %s bytes for %s and lists %d" % (g, n, fn, len(b)))
            ops.append(".byte " + ",".join(b))
            whose.append((g, fn))
        read[g] += len(got)
        if g in MMX_SETS:
            for mn, k in set(re.findall(r'(?m)^\s*\{"([a-z0-9]+)_(%s)_' % "|".join(MMX_LABEL), out)):
                put(g, "%s_%s" % (mn, k), mn, ("i," if mn in MMX_IMM else "") + MMX_LABEL[k])
                read[g] += 1
        elif g == "mk_mmxmov_rows.py":
            for mn in set(re.findall(r'(?m)^\s*\{"(%s)_' % "|".join(MMX_MOVES), out)):
                put(g, mn, mn, MMX_MOVES[mn])
                read[g] += 1
        elif g == "mmx87_probe.c":                  # `ROW(st_movd_m_p0, P0, "movd %%mm0, %1")`: the first instruction of an asm template, its operands in memory or named
            for fn, text in re.findall(r'(?m)^ROW\((\w+),\s+\w+,\s+"([^"]+)"\)', out):
                ops.append(re.sub(r"%(?=\d)\d", "(%rax)", text.split("\\n")[0].replace("%%", "%")))
                whose.append((g, fn))
                read[g] += 1
        elif g in INLINE:
            for mn in sorted({a or b for a, b in INLINE_MM.findall(out)}):
                put(g, mn, mn, "mm,mm")
                read[g] += 1
            for fn, text in INLINE_ROW.findall(out):
                if not fn.endswith("_p") and text != "nop":
                    ops.append(text)
                    whose.append((g, fn))
                    read[g] += 1
            if not read[g]:
                raise SystemExit("⛔ form_sweep REFUSES: no instruction was read from hwprobe/%s" % g)
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-") as td:
        s = os.path.join(td, "p.S")
        with open(s, "w", encoding="utf-8") as fh:
            fh.write(".text\n" + "".join("p%d: %s\n" % (n, b) for n, b in enumerate(ops)))
        for f in [s] + sorted(asm_files):
            o = os.path.join(td, os.path.basename(f) + ".o")
            tool(["clang", "-target", "x86_64-unknown-linux-gnu", "-o", o, "-c", f])
            text = tool(D.OBJDUMP_DISASM + [o])
            for part in re.split(r"(?m)^(?=[0-9a-f]+ <)", text):
                m = re.match(r"[0-9a-f]+ <(\w+)>:\n", part)
                if m and re.match(r"p_[a-z0-9]+$", m.group(1)) and f != s:        # sse_ops.S, the first set's: no label, and the one instruction with the function's name
                    bare = lambda x: re.sub(r"[lq]$", "", x)
                    own = [x for x in instructions(part.splitlines()[1:]) if bare(x[0]) == bare(m.group(1)[2:])]
                    if len(own) != 1:
                        raise SystemExit("⛔ form_sweep REFUSES: %s of %s holds %d instructions of its name" % (m.group(1), os.path.basename(f), len(own)))
                    add(os.path.basename(f), m.group(1), *own[0])
                    read[os.path.basename(f)] += 1
                elif m and (f == s or m.group(1).endswith("_at")):
                    who = whose[int(m.group(1)[1:])] if f == s else (os.path.basename(f), m.group(1)[:-3])
                    if "<unknown>" in (part.splitlines() + [""])[1]:
                        if dead is not None:
                            dead.add(who)
                        continue
                    got = next(instructions(part.splitlines()[1:]), None)
                    if got:
                        add(*who, *got)
                        read[os.path.basename(f)] += f != s
    return shapes, read


def referee_gaps(rows, shapes, probes):
    """{class: ({(mnemonic, shape): {column: n}} nothing runs, the class's instances)}."""
    out = {}
    for cls, mn, shape, cols in rows:
        d, n = out.setdefault(cls, (collections.defaultdict(collections.Counter), [0]))
        n[0] += sum(cols.values())
        evex = cls == "silicon-evex" and not mn.startswith("k")             # the class holds the opmask instructions too, and their encoding is VEX
        held = (() if evex else shapes.get(mn, ()), () if evex else probes.get(mn, ()), probes.get(evex_name(mn), ()) if evex or cls == "bound" else ())
        if not any(shape in h for h in held):
            d[(mn, shape)].update(cols)
    return {c: (d, n[0]) for c, (d, n) in out.items()}


def gaps(rows, shapes, addrs):
    """The covered instances no vector runs: ({(mnemonic, shape): {column: n}}, {address: {column: n}}, {address: n} run, covered, with an address)."""
    sh, ad, run, cov, mem = collections.defaultdict(collections.Counter), collections.defaultdict(collections.Counter), collections.Counter(), 0, 0
    for mn, shape, addr, cols in rows:
        n = sum(cols.values())
        cov += n
        if shape not in shapes.get(mn, ()):
            sh[(mn, shape)].update(cols)
        if addr != "-" and not mn.startswith("nop"):
            mem += n
            if addrs.get(addr):
                run[addr] += n
            else:
                ad[addr].update(cols)
    return sh, ad, run, cov, mem


def table(d, head):
    out = [head, "|---:|---|---|"]
    for k, c in sorted(d.items(), key=lambda x: (-sum(x[1].values()), x[0])):
        out.append("| %s | %s | %s |" % (format(sum(c.values()), ","), ("`%s` `%s`" % k if k[1] else "`%s` (no operand)" % k[0]) if isinstance(k, tuple) else "`%s`" % k,
                                         ", ".join("%s %s" % (g, format(n, ",")) for g, n in sorted(c.items(), key=lambda x: (-x[1], x[0])))))
    return out


def document(data, shapes, addrs, nvec, probes=None):
    ref = referee_gaps(data.get("referees", []), shapes, probes or {})
    label = {"silicon": "silicon, legacy", "silicon-vex": "silicon, VEX", "silicon-evex": "silicon, EVEX", "vex": "VEX, differential", "bound": "bounded"}
    sh, ad, run, cov, mem = gaps(data["rows"], shapes, addrs)
    a, b = (sum(sum(c.values()) for c in d.values()) for d in (sh, ad))
    f = lambda n: format(n, ",")
    return "\n".join([
        "# What the covered figure's forms are, beside the forms a referee ran", "",
        "*Generated by `scripts/form_sweep.py` (D599). Do not edit.*", "",
        "`docs/DEMAND-CENSUS.md` credits a MNEMONIC. x86isa is run on FORMS: the %s vectors of `Tests/Vectors.lean`. This page counts, over the nine user-space columns, the covered" % f(nvec),
        "instances whose form no vector runs. The model has these forms; what they lack is a differential run. The counts are summed over columns of different classes: they order work,",
        "and the percentages are of this page's own total, never a coverage figure.", "",
        "- **Operand shapes:** %s of %s covered instances (%.2f %%), over %d (mnemonic, shape) pairs." % (f(a), f(cov), 100 * a / cov, len(sh)),
        "- **Addresses:** %s of %s covered instances with an address (%.2f %%), over %d address kinds; the vectors run %d of the corpus's %d." % (
            f(b), f(mem), 100 * b / mem, len(ad), len(run), len(run) + len(ad)), "",
        "An address kind is what the model's `Ea.offset` computes: `segment:base+index*scale+displacement`. `nop`'s operand is no access and is not counted.",
        "NOT READ: the kernel's column; operand values. Of two encodings of one shape, VEX and EVEX are told apart (D691); two opcodes of one encoding are not.", "",
        "## Addresses no vector runs", ""] + table(ad, "| instances | address | columns |") + ["",
        "## Operand shapes no vector of that mnemonic runs", ""] + table(sh, "| instances | form | columns |") + ["",
        "## The other classes: operand shapes no probe and no vector of that mnemonic runs (D604)", "",
        "The census credits these by mnemonic too, under their own names: a processor referees them (the hwprobe sets), or a VEX vector, or the bounded tier's probes. A probe's form is read from",
        "the bytes its generator or its `.S` file declares; or the assembly text of a row that is inline in C; the MMX probes' from their rows' labels. Their addresses are the second table's.", ""]
        + ["- **%s:** %s of %s instances, over %d (mnemonic, shape) pairs." % (label[c], f(sum(sum(x.values()) for x in ref[c][0].values())), f(ref[c][1]), len(ref[c][0])) for c in label if c in ref]
        + [x for c in label if c in ref and ref[c][0] for x in ["", "### " + label[c][0].upper() + label[c][1:], ""] + table(ref[c][0], "| instances | form | columns |")]) + "\n"


def published(c):
    """{published field: instances} of one census column, for the classes beside (a)."""
    return {k: c.get(k, 0) for k in sorted(set(CLASSES.values()))}


def refuse_classes(got, census):
    """Why the other classes are not the census's, or None; `got` is {column: {published field: instances}}."""
    for g in sorted(set(census) | set(got)):
        if g not in census:
            return "%s: a column the census does not have" % g
        have = {k: got.get(g, {}).get(k, 0) for k in published(census[g])}
        if have != published(census[g]):
            return "%s: read %s; the census publishes %s" % (g, have, published(census[g]))
    return None


def refuse_totals(total, cov, census):
    """Why this pass is not the census's, or None: each column's instructions and covered instances must be the published ones."""
    for g in sorted(set(census) | set(total) | set(cov)):
        if g not in census:
            return "%s: a column the census does not have" % g
        want = (census[g]["total"], census[g]["covered"])
        if (total.get(g), cov.get(g)) != want:
            return "%s: read %s instructions, %s covered; the census publishes %s and %s" % ((g, total.get(g), cov.get(g)) + want)
    return None


def sweep(corpus):
    jobs = [(g, f) for g in sorted(os.listdir(corpus)) if os.path.isdir(os.path.join(corpus, g))
            for f in D.elf_targets([os.path.join(d, n) for d, _s, ns in os.walk(os.path.join(corpus, g)) for n in ns])]
    jobs.sort(key=lambda j: -os.path.getsize(j[1]))
    rows, total, cov, other = collections.defaultdict(collections.Counter), collections.Counter(), collections.Counter(), collections.defaultdict(collections.Counter)
    with multiprocessing.Pool(min(3, os.cpu_count() or 1)) as pool:
        try:
            for g, cnt, n in pool.imap_unordered(read_file, jobs):
                total[g] += n
                for key, k in cnt.items():
                    if key[0] == "a":
                        cov[g] += k
                    else:
                        other[g][CLASSES[key[0]]] += k
                    if g != KERNEL:
                        rows[key if key[0] == "a" else key[:3]][g] += k
        except RuntimeError as e:
            raise SystemExit(str(e))
    J = json.load(open(os.path.join(ROOT, "docs", "DEMAND-CENSUS.md.json"), encoding="utf-8"))
    census = {g: c for g, c in J.items() if isinstance(c, dict) and "miss_by_ext" in c}
    why = refuse_totals(total, cov, census) or refuse_classes(other, census)
    if why or not rows:
        print("⛔ form_sweep REFUSES: %s" % (why or "nothing read"))
        return 2
    data = {"rows": [[*k[1:], dict(sorted(c.items()))] for k, c in sorted(rows.items()) if k[0] == "a"],
            "referees": [[*k, dict(sorted(c.items()))] for k, c in sorted(rows.items()) if k[0] != "a"]}
    with open(DOC + ".json", "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=0, sort_keys=True)
        fh.write("\n")
    return write()


def derive(doc=None, vecs=None, probed=None):
    vecs = vecs or vectors()
    with open((doc or DOC) + ".json", encoding="utf-8") as fh:
        data = json.load(fh)
    probes, read = probed or probe_forms(probe_texts(), glob.glob(os.path.join(ROOT, "hwprobe", "*_ops.S")) + [os.path.join(ROOT, "hwprobe", "mxcsr_main.S")])
    if not data["rows"] or not data["referees"] or sum(read.values()) < 1000:
        raise SystemExit("⛔ form_sweep REFUSES: %d probed operations read, %d rows of class (a), %d of the other classes" % (sum(read.values()), len(data["rows"]), len(data["referees"])))
    return document(data, *vector_forms(vecs), len(vecs), probes)


def write():
    text = derive()
    with open(DOC, "w", encoding="utf-8") as fh:
        fh.write(text)
    print("wrote %s\n%s" % (os.path.relpath(DOC, ROOT), "\n".join(ln for ln in text.split("\n") if ln.startswith("- **"))))
    return 0


def check(doc=None, census=None, vecs=None, probed=None):
    """The four arguments are the selftest's: it drives this function, and not a part of it, over planted files (D599 §5)."""
    doc, census = doc or DOC, census or os.path.join(ROOT, "docs", "DEMAND-CENSUS.md.json")
    try:
        have = open(doc, encoding="utf-8").read()
        J = json.load(open(census, encoding="utf-8"))
        data = json.load(open(doc + ".json", encoding="utf-8"))
        rows, referees = data["rows"], data["referees"]
    except (OSError, ValueError, KeyError) as e:
        print("⛔ form_sweep: docs/FORM-COVERAGE.md, its JSON or the census's cannot be read (%s)" % e)
        return 2
    want = derive(doc, vecs, probed)
    cov = collections.Counter()
    for _mn, _sh, _ad, cols in rows:
        cov.update(cols)
    census = {g: c for g, c in J.items() if isinstance(c, dict) and "miss_by_ext" in c and g != KERNEL}
    bad = {g: (cov.get(g, 0), census[g]["covered"] if g in census else "no such column") for g in sorted(set(census) | set(cov)) if g not in census or cov.get(g, 0) != census[g]["covered"]}
    got = collections.defaultdict(collections.Counter)
    for cls, _mn, _sh, cols in referees:
        for g, n in cols.items():
            got[g][CLASSES[cls]] += n
    why = refuse_classes(got, census)
    if why:
        print("⛔ form_sweep: the JSON's other classes are not the census's: %s. The census moved: form_sweep.py --corpus DIR" % why)
        return 1
    if bad:
        print("⛔ form_sweep: the JSON's covered instances are not the census's: %s. The census moved: form_sweep.py --corpus DIR" % bad)
        return 1
    if have != want:
        a, b = have.split("\n"), want.split("\n")
        k = next(k for k in range(max(len(a), len(b))) if k >= len(a) or k >= len(b) or a[k] != b[k])
        print("⛔ form_sweep: docs/FORM-COVERAGE.md is not what its JSON and the vectors derive, first at line %d. Write it again: form_sweep.py --write" % (k + 1))
        return 1
    print("form_sweep: CLEAN — docs/FORM-COVERAGE.md is what its JSON and Tests/Vectors.lean derive, over the census's own covered figures")
    return 0


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and bool(c)
    forms = [(("movw", "%ax, 0x8(%rbx,%rcx,2)"), ("r16,m", "-:base+idx*2+disp")), (("shll", "%cl, %r8d"), ("r8,r32", "-")), (("testb", "$0x1, %ah"), ("i,h8", "-")),
             (("leal", "(,%r9,8), %eax"), ("m,r32", "-:none+idx*8+0")), (("movq", "%fs:0x28, %rax"), ("m,r64", "fs:none+-+disp")), (("jmp", "0x10 <f+0x3>"), ("rel", "-")),
             (("jmpq", "*0x8(%rip)"), ("*m", "-:rip+-+disp")), (("callq", "*%rax"), ("*r64", "-")), (("movq", "0x0(%rsp), %rax"), ("m,r64", "-:base+-+0")),
             (("stosb", "%al, %es:(%rdi)"), ("r8,m", "-:base+-+0")), (("movaps", "(%r12), %xmm1    # xmm1 = mem[0],(%rax)"), ("m,x", "-:base+-+0")),
             (("vpgatherdd", "%ymm3, (%rax,%ymm1,4), %ymm2"), ("y,m,y", "-:base+y*4+0")), (("cmpl", "$0x0, 0x10"), ("i,m", "-:none+-+disp")), (("retq", ""), ("", "-")),
             (("leal", "(%rsi,%riz), %esi"), ("m,r32", "-:base+-+0"))]
    for (mn, text), want in forms:
        got = form(mn, text)
        say(got == want, "%-10s %-34s is %s%s" % (mn, text, got, "" if got == want else "   EXPECTED %s" % (want,)))
    try:
        address_kind("foo(%rax)")
        say(False, "an address this tool cannot read is refused")
    except ValueError:
        say(True, "an address this tool cannot read is refused")
    got = [x[:3] for x in instructions(["  1: 90    \tnop", "  2: cc    \tint3", "  3: cc    \tint3", "  4: f0    \tlock", "  5: 48 01 03    \taddq\t%rax, (%rbx)", "  8: cc    \tint3"])]
    say(got == [("nop", "plain", ""), ("addq", "lock", "%rax, (%rbx)"), ("int3", "plain", "")], "padding is dropped, a lone int3 is read, and `lock` joins the instruction it prefixes (%s)" % got)
    say(unprefixed("rep", "movsq (%rsi), %es:(%rdi)") == ("rep movsq", "(%rsi), %es:(%rdi)") and unprefixed("rep", "") == ("rep", ""), "a printed `rep` goes in front of the mnemonic it prefixes")
    say(unprefixed("addq", "%rax, (%rbx)", "lock") == ("lock addq", "%rax, (%rbx)") and unprefixed("rep", "movsq (%rsi), %es:(%rdi)", "lock")[0] == "lock rep movsq", "and so does `lock`, which is a line of its own (D618)")
    # D618: a locked form is its own, in the vectors and beside the corpus
    sh, _ad = vector_forms(vectors('id := "a", mnemonic := "add", asm := "x", bytes := "f0480103", id := "b", mnemonic := "add", asm := "x", bytes := "4801c3"'))
    say(dict(sh) == {"lock addq": {"r64,m"}, "addq": {"r64,r64"}}, "a locked vector runs the locked form and not the unlocked one (%s)" % dict(sh))
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-") as td:
        s, o = os.path.join(td, "c.S"), os.path.join(td, "c.o")
        with open(s, "w", encoding="utf-8") as fh:
            fh.write(".text\n lock addq %rax, (%rbx)\n addq %rax, (%rbx)\n addq %rax, (%rbx)\n")
        tool(["clang", "-target", "x86_64-unknown-linux-gnu", "-o", o, "-c", s])
        col, cnt, n = read_file(("glibc", o))
        pl = probe_forms([("mk_x_rows.py", 0, '  {"l", l_at, 4, {0xf0, 0x48, 0x01, 0x03}},\n')], [])[0]
    say((col, n) == ("glibc", 3) and dict(cnt) == {("a", "lock addq", "r64,m", "-:base+-+0"): 1, ("a", "addq", "r64,m", "-:base+-+0"): 2}, "the corpus's locked instance is its own row (%s)" % dict(cnt))
    say(dict(pl) == {"lock addq": {"r64,m"}}, "and so is a probe's (%s)" % dict(pl))
    g = gaps([["lock addq", "r64,m", "-:base+-+0", {"glibc": 3}], ["lock addq", "r64,m", "-:base+-+disp", {"glibc": 4}], ["addq", "r64,m", "-:base+-+0", {"glibc": 5}]], {"addq": {"r64,m"}}, {"-:base+-+0": 1, "-:base+-+disp": 1})
    say(dict(g[0]) == {("lock addq", "r64,m"): {"glibc": 7}} and not g[1], "an unlocked vector of the shape does not run the locked instance, and runs its address")
    # the vectors, from their bytes: the Lean text of this one LIES about its operand
    lie = 'id := "a", mnemonic := "mov", asm := "movl %ecx, %eax", bytes := "66890b"'
    sh, ad = vector_forms(vectors(lie))
    say(dict(sh) == {"movw": {"r16,m"}} and dict(ad) == {"-:base+-+0": 1}, "a vector is read from its BYTES, not from its `asm` text (%s)" % dict(sh))
    try:
        vectors(lie + ' bytes := "90"')
        say(False, "a `bytes` field that does not parse refuses the run")
    except SystemExit:
        say(True, "a `bytes` field that does not parse refuses the run")
    rows = [["movw", "r16,m", "-:base+idx*2+0", {"vpx": 5}], ["movw", "r16,m", "-:base+-+0", {"vpx": 2, "x264": 1}], ["shll", "r8,r32", "-", {"vpx": 7}], ["nopw", "m", "-:base+idx*1+0", {"vpx": 9}]]
    g = gaps(rows, {"movw": {"r16,m"}, "nopw": {"m"}, "sarl": {"r8,r32"}}, {"-:base+-+0": 1})
    say(dict(g[0]) == {("shll", "r8,r32"): {"vpx": 7}} and dict(g[1]) == {"-:base+idx*2+0": {"vpx": 5}} and g[2] == {"-:base+-+0": 3} and g[3:] == (24, 8),
        "a shape is asked of its own mnemonic, an address of every vector, and `nop` has no address")
    d1 = document({"rows": rows}, {"movw": {"r16,m"}, "nopw": {"m"}}, {"-:base+-+0": 1}, 2)
    d2 = document({"rows": rows}, {"movw": {"r16,m"}, "nopw": {"m"}, "shll": {"r8,r32"}}, {"-:base+-+0": 1, "-:base+idx*2+0": 1}, 4)
    say("7 of 24 covered" in d1 and "5 of 8 covered" in d1 and "0 of 24 covered" in d2 and "0 of 8 covered" in d2, "two vectors added move both figures of the document, and no row of the corpus's")
    c = {"vpx": {"total": 9, "covered": 8}}
    say(refuse_totals({"vpx": 9}, {"vpx": 8}, c) is None and refuse_totals({"vpx": 9}, {"vpx": 7}, c) and refuse_totals({"vpx": 8}, {"vpx": 8}, c) and refuse_totals({}, {}, c)
        and "a column the census does not have" in str(refuse_totals({"vpx": 9, "more": 1}, {"vpx": 8}, c)) and "a column" in str(refuse_totals({"vpx": 9}, {"vpx": 8, "more": 1}, c)),
        "a pass whose instructions or covered instances are not the census's, or that missed a column, is refused")
    # D604: the other classes
    gen = '  {"pmaxsw_rr_edge0", OP_PMAXSW, 0},\n  {"pmaxsw_rm_edge0", OP_PMAXSW, 1},\n  {"pshufw_rr_i1", OP_PSHUFW, 0},\n  {"pinsrw_gr_e0", OP_PINSRW, 0},\n'
    mov, c87 = '  {"movq2dq_s0", OP_MOVQ2DQ},\n', 'ROW(emms_p0, P0, "emms")\nROW(st_movd_m_p0, P0, "movd %%mm0, %1")\n'
    op = '  {"x_a", x_a_at, 4, {0xc5, 0xf1, 0xfe, 0xc2}},\n'
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-") as td:
        s = os.path.join(td, "t_ops.S")
        with open(s, "w", encoding="utf-8") as fh:
            fh.write(".text\nt_f:\n movq %rdi, %rax\nt_f_at:\n vpaddd (%rax), %ymm1, %ymm2\n ret\n")
        pr, read = probe_forms([("mk_mmxsil_rows.py --set-f", 0, gen), ("mk_x_rows.py", 0, op), ("mk_mmxmov_rows.py", 0, mov), ("mmx87_probe.c", 0, c87)], [s])
        try:
            probe_forms([("mk_x_rows.py", 0, op.replace(" 4,", " 5,"))], [])
            say(False, "a generator that declares another length than it lists refuses the run")
        except SystemExit:
            say(True, "a generator that declares another length than it lists refuses the run")
    say(pr["vpaddd"] == {"x,x,x", "m,y,y"}, "a probe's form is read from its generator's bytes and from its `.S` function, at the `_at` label (%s)" % sorted(pr["vpaddd"]))
    say("movq" not in pr, "what a probe function does before its `_at` label is no evidence")
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-") as td:
        s = os.path.join(td, "u_ops.S")

        def first(op):
            with open(s, "w", encoding="utf-8") as fh:
                fh.write(".text\np_cvtsi2ssq:\n ldmxcsr (%%rdi)\n movq 8(%%rdi), %%xmm0\n %s\n ret\n" % op)
            src = {}
            probe_forms([], [s], src)
            return src
        say(first("cvtsi2ssq %rax, %xmm0") == {("cvtsi2ss", "r64,x", False): {("u_ops.S", "p_cvtsi2ssq")}}, "a function with no label is read at the instruction of its own name, as objdump prints it")
        for op, w in (("mulss %xmm1, %xmm0", "none"), ("cvtsi2ssq %rax, %xmm0\n cvtsi2ssq %rcx, %xmm0", "two")):
            try:
                first(op)
                say(False, "a function that holds %s of its name refuses the run" % w)
            except SystemExit:
                say(True, "a function that holds %s of its name refuses the run" % w)
    e_op = '  {"e", e_at, 6, {0x62, 0xf1, 0x75, 0x08, 0xfe, 0x03}},\n'
    src = {}
    pe, _r = probe_forms([("mk_e_rows.py", 0, e_op)], [], src)
    say(dict(pe) == {"{evex} vpaddd": {"m,x,x"}} and src == {("vpaddd", "m,x,x", True): {("mk_e_rows.py", "e")}}, "an EVEX probe stands under its own name (%s)" % dict(pe))
    ref2 = [["silicon-vex", "vpaddd", "m,x,x", {"x264": 4}], ["silicon-evex", "vpaddd", "m,x,x", {"x264": 6}], ["bound", "vpaddd", "m,x,x", {"x264": 1}]]
    only = lambda probes: sorted(c for c, (d, _n) in referee_gaps(ref2, {}, probes).items() if d)
    say(only(pe) == ["silicon-vex"] and only({"vpaddd": {"m,x,x"}}) == ["silicon-evex"] and only({}) == ["bound", "silicon-evex", "silicon-vex"],
        "a probe of one encoding does not answer for the other; the bounded class takes either")
    say(not referee_gaps([["silicon-evex", "kmovw", "r32,k", {"a": 1}]], {}, {"kmovw": {"r32,k"}})["silicon-evex"][0], "an opmask instruction of the EVEX class is asked of the VEX probes, for so it is encoded")
    t2 = 'ROW(t2_x, ".byte 0x0f, 0x01, 0xd0");\nROW(t2_s, ".byte 0x41, 0x0f, 0xc7, 0xf9");       /* rdseedl */\nSIG(t1_cli, t1_cli_at, "cli");\nSIG(t1_nop, t1_nop_at, "nop");\nROW(t2_x_p, "pause");\n'
    pk = '  if (x) RUN2("packsswb", a, b, r);\n  __asm__ volatile("movq %0, %%mm0\\n\\tmovq %1, %%mm1\\n\\tpmaddwd %%mm1, %%mm0\\n"\n'
    pi, _r = probe_forms([("t2_probe.c", 0, t2), ("packss_mm_probe.c", 0, pk)], [])
    say(dict(pi) == {"xgetbv": {""}, "rdseedl": {"r32"}, "cli": {""}, "packsswb": {"mm,mm"}, "pmaddwd": {"mm,mm"}}, "an instruction inline in C is read from its row's text, and a plant's is not (%s)" % dict((k, sorted(v)) for k, v in pi.items()))
    ti = '  {"subss", ct_subss, ct_subss_at, 1, 4, {0xf3, 0x0f, 0x5c, 0xc1}},\n  {"nop1", ct_nop1, ct_nop1_at, 1, 1, {0x90}},\n'
    src = {}
    probe_forms([("mk_tiny_rows.py", 0, ti)], [], src)
    say(src == {("subss", "x,x", False): {("mk_tiny_rows.py", "ct_subss")}}, "an operation that names its function before its label is read, and its NOP is a plant (%s)" % src)
    # D699 (reader-gemini, line 210): what a probe's file holds and no row of it asks. The bytes are vg_dq_z's of evexvs_ops.S and z_aps_z's of evexkst_ops.S.
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-dead-") as td:
        f, src, dead = os.path.join(td, "x_ops.S"), {}, set()
        open(f, "w", encoding="utf-8").write(".text\nvg_z:\nvg_z_at: .byte 0x62,0xf2,0xfd,0xc3,0x90,0x14,0x53\n nop\n ret\nz_aps:\nz_aps_at: .byte 0x62,0xe1,0x7c,0xcc,0x29,0x0b\n pushfq\n ret\nx_nop:\nx_nop_at: nop\n ret\nv_ok:\nv_ok_at: vaddps %ymm1, %ymm2, %ymm3\n ret\nw_nopl_at: nopl (%rax)\n")
        probe_forms([("mk_y_rows.py", 0, '  {"ud", ud_at, 6, {0x62, 0xe1, 0x7c, 0xcc, 0x29, 0x0b}},\n')], [f], src, dead)
        say(src == {("vaddps", "y,y,y", False): {("x_ops.S", "v_ok")}, ("nopl", "m", False): {("x_ops.S", "w_nopl")}} and dead == {("x_ops.S", "vg_z"), ("x_ops.S", "z_aps"), ("mk_y_rows.py", "ud")},
            "bytes that are no instruction give no form, not even the one that objdump reads inside or after them, and a bare NOP is a plant (%s; %s)" % (src, sorted(dead)))
    kept = lambda cond: shipped("%s\nA\n#else\nB\n#endif" % cond).split()
    say([kept(x) for x in ("#ifdef PLANT_A", "#ifndef PLANT", "#if defined(PLANT)", "#if !defined(PLANT_X)  // the real one", "#ifdef FOO /* not PLANT */", "#if FOO && BAR")] == [["B"], ["A"], ["B"], ["A"], ["A", "B"], ["A", "B"]], "the branch that ships is kept, and a comment is no condition (line 225)")

    def refused(cond):
        try:
            kept(cond)
        except SystemExit as e:
            return "a condition on a plant" in str(e)
        return False
    say(all(map(refused, ("#if defined(FOO) && !defined(PLANT)", "#if !defined(FOO) && defined(PLANT)", "#if PLANT"))), "a condition on a plant in another shape is refused, not guessed (line 225)")
    t0 = 'ROW(t0_int3,   "int3",                         "nop")\nROW(t0_ud1_r,  ".byte 0x0f, 0xb9, 0xc8",       "nop")\n#ifdef PLANT\nROW(t0_pause, "pause", "nop")\n#else\nROW(t0_ud1_mb, ".byte 0x0f, 0xb9, 0x03", "nop")\n#endif\n#if defined(PLANT_X)\nROW(t0_cli, "cli", "nop")\n#elif defined(PLANT_Y)\nROW(t0_sti, "sti", "nop")\n#endif\n#ifndef PLANT\nROW(t0_cpuid, "cpuid", "nop")\n#endif\n#if __GNUC__\nROW(t0_rdtsc, "rdtsc", "nop")\n#endif\n'
    got = {k: sorted(v) for k, v in probe_forms([("t0_probe.c", 0, t0)], [])[0].items()}
    say(got == {"int3": [""], "ud1l": ["m,r32", "r32,r32"], "cpuid": [""], "rdtsc": [""]}, "a row is read whatever stands between its words, and one that only a plant compiles is not (%s)" % got)
    try:
        probe_forms([("t0_probe.c", 0, "int main;")], [])
        say(False, "an inline probe in which nothing is read refuses the run")
    except SystemExit:
        say(True, "an inline probe in which nothing is read refuses the run")
    say(pr["pmaxsw"] == {"mm,mm", "m,mm"} and pr["pshufw"] == {"i,mm,mm"} and pr["pinsrw"] == {"i,r32,mm"} and pr["movq2dq"] == {"mm,x"} and pr["emms"] == {""} and pr["movd"] == {"mm,m"},
        "an inline MMX probe's form is read from its rows' labels (%s)" % dict((k, sorted(v)) for k, v in pr.items() if k[0] in "pme"))
    refs = [["silicon", "pmaxsw", "mm,mm", {"vpx": 3}], ["silicon", "pmaxsw", "x,x", {"vpx": 2}], ["silicon-vex", "vpaddd", "m,y,y", {"x264": 4}], ["vex", "vpaddd", "i,x", {"x264": 1}]]
    g = referee_gaps(refs, {"vpaddd": {"i,x"}, "pminsw": {"x,x"}}, pr)
    say({c: (dict(d), n) for c, (d, n) in g.items()} == {"silicon": ({("pmaxsw", "x,x"): {"vpx": 2}}, 5), "silicon-vex": ({}, 4), "vex": ({}, 1)},
        "a shape is asked of its own mnemonic, class by class, and a probe or a vector answers")
    c = {"vpx": {"silicon": 5, "vex": 1}}
    say(refuse_classes({"vpx": {"silicon": 5, "vex": 1}}, c) is None and refuse_classes({"vpx": {"silicon": 4, "vex": 1}}, c) and refuse_classes({}, c) and refuse_classes({"vpx": {"silicon": 5, "vex": 1, "bound": 1}}, c)
        and "a column" in str(refuse_classes({"vpx": {"silicon": 5, "vex": 1}, "more": {"vex": 1}}, c)),
        "a pass whose other classes are not the census's is refused")
    d3 = document({"rows": rows, "referees": refs}, {"movw": {"r16,m"}, "vpaddd": {"i,x"}}, {"-:base+-+0": 1}, 2, pr)
    say("- **silicon, legacy:** 2 of 5 instances, over 1 " in d3 and "- **VEX, differential:** 0 of 1 instances" in d3 and "| 2 | `pmaxsw` `x,x` | vpx 2 |" in d3, "the document prints each class's gap and its forms")
    # `check` itself, whole, over planted files: kent's read of #283 left it returning 0 always and nothing here was red (D599 §5)
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-check-") as td:
        doc, census = os.path.join(td, "F.md"), os.path.join(td, "C.json")
        one, two = vectors(lie), vectors(lie + ', id := "b", mnemonic := "mov", asm := "movw %ax, (%rbx,%rcx,2)", bytes := "6689044b"')

        probed = (pr, {"planted": 1000})

        def plant(text=None, rows=rows, refs=refs, covered=24, silicon=5, kernel=3):
            for f, t in ((doc + ".json", json.dumps({"rows": rows, "referees": refs})), (census, json.dumps({"vpx": {"total": 99, "covered": covered - 1, "miss_by_ext": {}, "silicon": silicon}, "x264": {"total": 9, "covered": 1, "miss_by_ext": {}, "silicon": 4, "vex": 1},
                                                                                        KERNEL: {"total": 9, "covered": kernel, "miss_by_ext": {}}, "a note": "no column"}))):
                with open(f, "w", encoding="utf-8") as fh:
                    fh.write(t)
            with open(doc, "w", encoding="utf-8") as fh:
                fh.write(derive(doc, one, probed) if text is None else text)

        def read(vecs=one, probed=probed):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = check(doc, census, vecs, probed)
            return rc, out.getvalue()
        plant()
        good, (rc, out) = open(doc, encoding="utf-8").read(), read()
        say(rc == 0 and "CLEAN" in out, "--check: a document its JSON and the vectors derive is CLEAN, and the kernel's column is not asked of it (%d)" % rc)
        rc, out = read(two)
        say(rc == 1 and "first at line" in out, "--check: one vector added reds it (%d)" % rc)
        plant(good.replace("24 covered", "25 covered"))
        rc, out = read()
        say("25 covered" in open(doc, encoding="utf-8").read() and rc == 1 and "first at line 9." in out, "--check: a figure edited in the document reds it, and the line is named (%d)" % rc)
        plant(good + "a line more\n")
        rc, out = read()
        say(rc == 1 and "first at line" in out, "--check: a line added at its end reds it (%d)" % rc)
        plant(covered=25)
        rc, out = read()
        say(rc == 1 and "not the census's" in out and "'vpx': (23, 24)" in out and "x264" not in out, "--check: a census that counts one covered instance more than the JSON reds it, and names the column (%d)" % rc)
        plant(covered=23)
        rc, out = read()
        say(rc == 1 and "'vpx': (23, 22)" in out, "--check: and one that counts one fewer does too (%d)" % rc)
        for what, more in (("the census does not have", "more"), ("of the kernel's, which the page leaves out,", KERNEL)):
            plant(rows=rows + [["movw", "r16,m", "-:base+-+0", {more: 999}]])
            rc, out = read()
            say(rc == 1 and "'%s': (999, 'no such column')" % more in out, "--check: a column %s reds it, though the page was written from it (%d)" % (what, rc))
            plant(refs=refs + [["vex", "vpaddd", "i,x", {more: 999}]])
            rc, out = read()
            say(rc == 1 and "%s: a column the census does not have" % more in out, "--check: and so it does among the other classes (%d)" % rc)
        plant(silicon=6)
        rc, out = read()
        say(rc == 1 and "other classes are not the census's" in out and "vpx" in out, "--check: a census that counts one more instance of another class reds it (%d)" % rc)
        plant()
        rc, out = read(probed=({**pr, "vpaddd": set()}, {"planted": 1000}))
        say(rc == 1 and "first at line" in out, "--check: a probe's form taken away reds it (%d)" % rc)
        for what, kw, pk in (("no row of the other classes", {"refs": [], "text": good}, probed), ("no row of class (a)", {"rows": [], "text": good}, probed), ("fewer than 1,000 probed operations", {}, (pr, {"planted": 999}))):
            plant(**kw)
            try:
                rc = read(probed=pk)[0]
            except SystemExit as e:
                rc = str(e)
            say("REFUSES" in str(rc), "--check: %s refuses the run" % what)
        plant()
        os.remove(census)
        rc, out = read()
        say(rc == 2 and "cannot be read" in out, "--check: a census that cannot be read is a refusal, rc 2 (%d)" % rc)
        # D618: a tool that is missing or that fails is a refusal too, and says so; the run's own rc is 2 for each
        plant()
        fake = os.path.join(td, "bin")
        os.makedirs(fake)

        def ran(argv, path, broken=None):
            if broken:
                with open(os.path.join(fake, broken), "w", encoding="utf-8") as fh:
                    fh.write("#!/bin/sh\necho 'a broken %s' >&2\nexit 1\n" % broken)
                os.chmod(os.path.join(fake, broken), 0o755)
            old, err = os.environ["PATH"], io.StringIO()
            os.environ["PATH"] = path
            try:
                with contextlib.redirect_stderr(err), contextlib.redirect_stdout(err):
                    rc = main(argv) if argv else refused(lambda: check(doc, census, one, probed))
            finally:
                os.environ["PATH"] = old
                if broken:
                    os.remove(os.path.join(fake, broken))
            return rc, err.getvalue()

        def refused(f):
            global run
            keep, run = run, lambda _argv: f()
            try:
                return main([])
            finally:
                run = keep
        rc, out = ran(None, fake)
        say(rc == 2 and "clang does not run" in out and "cannot be read" not in out, "--check: no clang is a refusal that names clang, rc 2 (%s)" % rc)
        rc, out = ran(None, fake + os.pathsep + os.environ["PATH"], "clang")
        say(rc == 2 and "clang fails on v.S: a broken clang" in out, "--check: a clang that fails is one too, rc 2 and not a stale document (%s)" % rc)
        kept, D.OBJDUMP_DISASM[0] = D.OBJDUMP_DISASM[0], os.path.join(fake, "objdump")
        try:
            rc, out = ran(None, fake + os.pathsep + os.environ["PATH"], "objdump")
        finally:
            D.OBJDUMP_DISASM[0] = kept
        say(rc == 2 and "fails on v.o: a broken objdump" in out, "--check: and so is an objdump that fails (%s)" % rc)
        corpus = os.path.join(td, "corpus", "vpx")
        os.makedirs(corpus)
        with open(os.path.join(corpus, "a.o"), "wb") as fh:
            fh.write(b"\x7fELF" + b"\0" * 60)
        try:
            read_file(("vpx", os.path.join(corpus, "a.o")))
            say(False, "a corpus file objdump refuses comes back from a worker as an error, never as an exit")
        except RuntimeError as e:
            say("objdump refused" in str(e), "a corpus file objdump refuses comes back from a worker as an error, never as an exit (%s)" % str(e)[:60])
    print("form_sweep selftest: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main(argv):
    """`run`, and a refusal's text is rc 2 and not Python's 1, which here says the document is stale (D618)."""
    try:
        return run(argv)
    except SystemExit as e:
        if not isinstance(e.code, str):
            raise
        print(e.code, file=sys.stderr)
        return 2


def run(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--check" in argv:
        return check()
    if "--write" in argv:
        return write()
    if "--corpus" in argv and argv.index("--corpus") + 1 < len(argv):
        return sweep(argv[argv.index("--corpus") + 1])
    print(__doc__.split("Usage: ")[1])
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
