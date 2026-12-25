#!/usr/bin/env python3
"""hwprobe/mk_evexternlog_rows.py — D529 set BH (Z3-C5): the bitwise ternary logic VPTERNLOGD and VPTERNLOGQ at EVEX.128,
.256 and .512, at registers 0-15 and 16-31, register and memory sources, refereed by SILICON alone (x86isa implements no
EVEX encoding, D481 §1). The two `EvexOp` arms D529 §4 adds: `ternlog` and `ternlogm`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexternlog_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register. No CPUID bit beyond set AT's four
(AVX512F, DQ, BW, VL) is needed, so the rows header requires none and set AT's line in `legs-ran` covers the set.

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays, BIT BY BIT: for each bit i, index := (DEST[i] << 2) + (SRC1[i] << 1) + SRC2[i],
                and the result's bit i := imm8's bit `index` (SDM Vol. 2C VPTERNLOGD/VPTERNLOGQ); DEST[MAXVL-1:VL] ← 0.
  THE RULE      a second derivation over 512-bit INTEGERS, never a bit loop: the OR over the imm8's set bits m of the
                minterm (DEST or ~DEST by m's bit 2) & (SRC1 or ~SRC1 by bit 1) & (SRC2 or ~SRC2 by bit 0).
WITHOUT A MASK THE ELEMENT WIDTH IS INVISIBLE: neither derivation reads the mnemonic's d/q, and each vpternlogq function
runs the SAME seeds and imm8 as its vpternlogd twin (same length, shape, registers and slot), so silicon is asked the
design's claim directly: the two encodings on identical inputs.
THE TRUTH TABLES (D529 §2): each (mnemonic, length, shape, registers) has three functions, slots i0 and i1 cycling through
the 27 NAMED tables (the 15 the corpus runs, the three projections 0xf0 = DEST, 0xcc = SRC1, 0xaa = SRC2, the eight
single minterms, and 0x00), slot i2 a seeded random table. D547: the destination IS src1 (registers 2, 2, 3) at every
length, appended after each mnemonic's earlier forms so no earlier form's imm8 moves.
No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a 64-byte boundary;
every row is a RUN row. NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), an address but the three offsets.

Usage: mk_evexternlog_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                               --bytes | --selftest]
  --plant        flips bit 256 of one vpternlogd row's expected ZMM18: exactly that row must disagree
  --plant-mem    declares one source byte of one vpternlogq load row CHANGED: exactly that row must disagree (MEMORY), the
                 buffer compare's control for a set whose every memory access is a load
  --plant-op     declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --bytes        prints the BYTES block from clang (one assembly unit per form), for pasting
"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
MNS = ("vpternlogd", "vpternlogq")
CORPUS_TABLES = (0x28, 0x56, 0x78, 0x96, 0xa8, 0xd8, 0xde, 0xe0, 0xe4, 0xea, 0xec, 0xf6, 0xf8, 0xfe, 0xff)  # D529 §1
PROJECTIONS = (0xf0, 0xcc, 0xaa)                     # DEST, SRC1, SRC2: each names one operand's role in the index
MINTERMS = tuple(1 << m for m in range(8))
NAMED = CORPUS_TABLES + PROJECTIONS + MINTERMS + (0x00,)
PLANT_ROW = "j_vpternlogd_z_r_18_17_19_i0_s0"
PLANT_MEM_ROW = "j_vpternlogq_z_m_18_17_i0_a0"


def ops():
    """(function, mnemonic, len, shape, dst, src1, src2, asm, imm, twin-key). Shape r: three registers; m: src2 the len/8
    bytes at RBX. The twin key omits the mnemonic: a d function and its q twin share it, and so their seeds and imm8."""
    out = []
    for mn in MNS:
        k = 0                                        # the slot counter, per mnemonic, so both cycle the NAMED list alike
        for ln in (128, 256, 512):
            r = W[ln][1]
            shapes = [("r", d, a, s) for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3)]] + \
                     [("m", d, a, None) for d, a in [(2, 1), (18, 17)]]
            for sh, d, a, s in shapes:
                k = _forms(out, mn, ln, r, sh, d, a, s, k)
        # ⭐ D547 (kent's LOW 1 on #266): the destination IS src1, register 2, every length. APPENDED after the mnemonic's
        # earlier forms, because the slot counter `k` hands the NAMED imm8s out in order: inserted mid-list they would
        # move every later form's imm8, and those rows' silicon readings (P3) would describe rows that no longer exist.
        for ln in (128, 256, 512):
            k = _forms(out, mn, ln, W[ln][1], "r", 2, 2, 3, k)
    return out


def _forms(out, mn, ln, r, sh, d, a, s, k):
    """The three imm8 slots of one (mnemonic, length, shape, registers): two NAMED in turn, one random by key. Returns the
    slot counter."""
    regs = "%d_%d_%d" % (d, a, s) if sh == "r" else "%d_%d" % (d, a)
    for slot in range(3):
        key = "%d_%s_%s_i%d" % (ln, sh, regs, slot)
        if slot < 2:
            imm = NAMED[k % len(NAMED)]
            k += 1
        else:
            imm = random.Random("imm_" + key).getrandbits(8)
        src2 = "%%%s%d" % (r, s) if sh == "r" else "(%rbx)"
        out.append(("j_%s_%s_%s_%s_i%d" % (mn, W[ln][0], sh, regs, slot), mn, ln, sh, d, a, s,
                    "%s $0x%02x, %s, %%%s%d, %%%s%d" % (mn, imm, src2, r, a, r, d), imm, key))
    return k


OPS = ops()
BYTES = {}
try:
    from evexternlog_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def bit(b, i):
    return (b[i // 8] >> (i % 8)) & 1


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays and one bit at a time. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm, _key = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off
    src1 = bytes(regs[a - 16 if (defect == "alias-v" and a >= 16) else a])
    src2 = bytes(regs[s]) if shape == "r" else bytes(buf[addr:addr + nb]) + bytes(64 - nb)
    dst = bytes(64) if defect == "dest-not-read" else bytes(regs[d])
    if defect == "staged-dst":
        # (g) D547 (kent's LOW 1 on #266): THE EXPANSION THROUGH THE REGISTER FILE. The destination is WRITTEN with an
        # intermediate (DEST XOR SRC1) before src1 is RE-READ: right whenever the destination is not src1, wrong when
        # they are one register (src1 then reads 0 wherever the truth table depends on it).
        regs[d][:] = bytes(x ^ y for x, y in zip(dst, src1))
        src1 = bytes(regs[a])
    out = bytearray(64)
    for i in range(512):
        x, y, z = bit(dst, i), bit(src1, i), bit(src2, i)
        if defect == "rev-order":
            idx = (z << 2) | (y << 1) | x
        elif defect == "swap-da":
            idx = (y << 2) | (x << 1) | z
        else:
            idx = (x << 2) | (y << 1) | z
        if defect == "imm-reversed":
            idx = 7 - idx
        out[i // 8] |= ((imm >> idx) & 1) << (i % 8)
    dd = d - 16 if (defect == "alias-r" and d >= 16) else d
    if defect == "keep-high":
        regs[dd][:nb] = out[:nb]
    else:
        regs[dd][:] = bytes(out[:nb]) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: the eight minterms over 512-bit integers."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm, _key = op
    nb = ln // 8
    M = (1 << 512) - 1
    addr = MID + off
    I = lambda r: int.from_bytes(regs[r], "little")
    D, S1 = I(d), I(a)
    S2 = I(s) if shape == "r" else int.from_bytes(buf[addr:addr + nb], "little")
    lit = lambda on, v: v if on else (~v & M)
    acc = 0
    for m in range(8):
        if (imm >> m) & 1:
            acc |= lit(m & 4, D) & lit(m & 2, S1) & lit(m & 1, S2)
    acc &= (1 << ln) - 1
    out = {r: bytes(v) for r, v in regs.items()}
    out[d] = acc.to_bytes(64, "little")
    return out, bytearray(buf)


WRONG = [
    ("(a) the index's operands reversed (SRC2·4 + SRC1·2 + DEST)", "rev-order"),
    ("(b) DEST and SRC1 swapped in the index (SRC1·4 + DEST·2 + SRC2)", "swap-da"),
    ("(c) the imm8 read from its high bit down (bit 7 - index)", "imm-reversed"),
    ("(d) DEST not read (the destination taken as output only, its bits as 0)", "dest-not-read"),
    ("(e) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
    ("(f1) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(f2) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(g) the destination WRITTEN (DEST XOR SRC1) before src1 is re-read (D547)", "staged-dst"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree. A row's seeds and flags come from its TWIN KEY, so a d row and its q twin read identical inputs."""
    ROWS.clear()
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[3] == "r" else [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            rnd = random.Random("row_%s_%s" % (op[9], tag))
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = step(op, seeds, REF, off)
            other = rule(op, seeds, REF, off)
            if {r: bytes(v) for r, v in want[0].items()} != {r: bytes(v) for r, v in other[0].items()} \
                    or bytes(want[1]) != bytes(other[1]):
                raise SystemExit("⛔ the two derivations disagree on %s_%s" % (op[0], tag))
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, want))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, want in ROWS:
        got = step(op, seeds, REF, off, defect)
        if got[0] != want[0] or got[1] != want[1]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexternlog_ops.S — D529 set BH (Z3-C5): the bitwise ternary logic in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexternlog_rows.py --asm`; its selftest refuses a committed copy that differs, and",
           "   the probe refuses the run unless each function's bytes are the ones the generator declares. */", "",
           A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexternlog_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = bytearray(b"".join(bytes(want[0][r]) for r in REGS))
        if plant and name == PLANT_ROW:
            o[64 * REGS.index(op[4]) + 32] ^= 1
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = 0, 0, bytes(64)
        if plant_mem and name == PLANT_MEM_ROW:
            woff, wlen = MID + off, 1
            wb = bytes([REF[MID + off] ^ 1]) + bytes(63)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(bytes(o)), woff, wlen, A.q(wb)))
    out.append("};")
    out.append("static const struct zop ZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[7]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][7]]))
    return ('"""hwprobe/evexternlog_bytes.py — GENERATED by `mk_evexternlog_rows.py --bytes` (clang, one assembly unit '
            'per form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[7]]) for op in OPS) + "}\n")


def gnu_as():
    """The GNU assembler's argv on this box, or None (macOS's `as` is clang's)."""
    import shutil
    import subprocess
    a = shutil.which("as")
    if not a:
        return None
    v = subprocess.run([a, "--version"], capture_output=True, text=True).stdout
    return [a, "--64"] if v.startswith("GNU assembler") else None


def _gnu_bytes(asms, cmd):
    """{asm: hex} from the GNU assembler, one .s per form (a refusal is NAMED, never shifts a neighbour)."""
    import subprocess
    import tempfile
    import oracle_availability as OA
    out = {}
    with tempfile.TemporaryDirectory(prefix="x86lean-ternlog-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean's `EvexTernKind.mnemonic`."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    m = re.search(r"def EvexTernKind\.mnemonic : EvexTernKind → String\n((?:  \|.*\n)+)", src)
    return set(re.findall(r'=> "([a-z0-9]+)"', m.group(1))) if m else set()


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if got[op[7]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    ga = gnu_as()
    if ga is None:
        print("  ◌ NOT RUN, declared: no GNU assembler on this box; GNU as's reading of every form is taken in CI's build "
              "job and on hwprobe's ubuntu leg")
    else:
        gg = _gnu_bytes(sorted({op[7] for op in OPS}), ga)
        gdiff = sorted(op[0] for op in OPS if gg[op[7]] != BYTES[op[0]])
        say(not gdiff, "GNU as encodes every form's text to the declared bytes (%d of %d differ%s)"
            % (len(gdiff), len(OPS), (": " + ", ".join(gdiff[:4])) if gdiff else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[2]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its function's length (00, 01, 10; %d)" % len(bs))
    say(bs and all(bs[op[0]][-1] == op[8] for op in OPS if op[0] in bs),
        "every encoding's last byte is its function's imm8 (%d)" % len(bs))
    mns = {o[1] for o in OPS}
    model = model_spellings()
    say(mns == set(MNS) == model, "both mnemonics have functions, and they are the model's spellings read from "
        "X86/Syntax.lean (%s)" % sorted(model))
    want = {(mn, ln, sh) for mn in MNS for ln in (128, 256, 512) for sh in "rm"}
    have = {(o[1], o[2], o[3]) for o in OPS}
    say(have == want, "every (mnemonic, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[1], o[2], o[3]), set()).add(all(r is None or r >= 16 for r in o[4:7]))
    say(all(v == {True, False} for v in banks.values()),
        "every (mnemonic, length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    lone = {(o[1], o[2]) for o in OPS if o[3] == "r" and o[5] >= 16 and o[4] < 16 and o[6] < 16} & \
        {(o[1], o[2]) for o in OPS if o[3] == "r" and o[4] >= 16 and o[5] < 16 and o[6] < 16}
    say(lone == {(mn, ln) for mn in MNS for ln in (128, 256, 512)},
        "every (mnemonic, length) has a row with src1 ALONE in 16-31 and one with the destination alone (%d)" % len(lone))
    for mn in MNS:
        ran = {o[8] for o in OPS if o[1] == mn}
        miss = [t for t in NAMED if t not in ran]
        say(not miss, "%s runs all %d named tables (the corpus's 15, three projections, eight minterms, 0x00)%s"
            % (mn, len(NAMED), (": missing %s" % ["0x%02x" % t for t in miss]) if miss else ""))
    build()
    say(True, "every row's two derivations agree (the bit-by-bit textbook, and the eight minterms): %d rows" % len(ROWS))
    # the width claim, asked of the rows: every q row has a d twin with identical inputs and the identical expected state
    byname = {r[0]: r for r in ROWS}
    twins = 0
    for r in ROWS:
        if r[1][1] == "vpternlogq":
            t = byname.get(r[0].replace("vpternlogq", "vpternlogd"))
            twins += bool(t and t[1][8] == r[1][8] and t[3] == r[3] and t[4] == r[4] and t[5] == r[5])
    nq = sum(1 for r in ROWS if r[1][1] == "vpternlogq")
    say(nq and twins == nq, "every vpternlogq row has a vpternlogd twin with the same imm8, seeds, flags and expected state "
        "(%d of %d): silicon is asked d = q on identical inputs" % (twins, nq))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][2] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(wr and len(seen) == len(wr), "every write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    say(all(bytes(r[5][1]) == REF for r in ROWS), "no row writes memory (%d rows; the buffer is compared whole)" % len(ROWS))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    say("ZREQ_ECX7" not in header(), "the rows header requires no CPUID ECX bit (set AT's four EBX features only)")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexternlog_plant.out", PLANT_ROW), ("evexternlog_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (j_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (j_\w+):' evexternlog_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexternlog_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexternlog_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexternlog_ops.S equals `--asm`")
    print("✅ mk_evexternlog_rows selftest" if ok else "⛔ mk_evexternlog_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-40s %s" % (op[0], op[7]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-75s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-mem" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
