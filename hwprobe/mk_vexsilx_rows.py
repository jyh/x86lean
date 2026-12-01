#!/usr/bin/env python3
"""hwprobe/mk_vexsilx_rows.py — D426: VPERM2I128 and VPERM2F128, the rows the x86-64 referee runs, with expectations
DERIVED HERE. D424's `mk_vexsilv_rows.py` (D423's set-U frame, D414's shape) with this pair in place of its three; its
frame, probe, row struct and plants are that file's.

The forms (x86isa's listing has a NIL semantic field for both, and D426 §6 asked each by execution: all refuse), one
function per (form, shape, imm8):
  vperm2i128  VEX.256.66.0F3A.W0 46 /r ib    register and m256 SRC2   (there is no VEX.128 form)
  vperm2f128  VEX.256.66.0F3A.W0 06 /r ib    the same
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilx_rows.h`) and `vexsilx_ops.S` uses its frame: YMM1 =
SRC1 (VEX.vvvv), YMM2 = SRC2 (ModRM.rm) or RBX = &mem[off] (the memory source), YMM3 = DEST; MXCSR, RAX, the six
arithmetic flags and the 64-byte buffer loaded from the row and read back.

THE RULE (SDM Vol. 2C VPERM2I128, VPERM2F128): the four candidates are SRC1[127:0], SRC1[255:128], SRC2[127:0] and
SRC2[255:128], numbered 0-3.
  LOW          DEST[127:0] := candidate imm8[1:0]; := 0 if imm8[3]
  HIGH         DEST[255:128] := candidate imm8[5:4]; := 0 if imm8[7]
  IGNORED      imm8[2] and imm8[6] select nothing and zero nothing.
  MEMORY       SRC2 := the 32 bytes at mem[off], NO alignment check.
  NO-OTHERS    flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, the selectors read out of the imm8 by division,
calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM's VEX rule, not copied from an assembler: C4, R̄X̄B̄ m-mmmm = E3 (map 0F3A), W vvvv̄ L pp
= 75 (W0, vvvv = 1 so vvvv̄ = 1110, L1, pp 01), the opcode (46 or 06), ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX]), the
imm8. `vexsile_probe.c` refuses the run unless the assembled bytes match.

THE ROWS. IMMS put every selector value in both fields, set each zero bit alone and together, and set the ignored bits 2
and 6; two rows per register function. The memory functions take three imm8 values that read SRC2's high half, each at
offsets 0, 0, 3 and 13. YMM1, YMM2, YMM3 and the buffer are random and nonzero, so every candidate is distinct.

Usage: mk_vexsilx_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]
  --plant      flips bit 128 (the HIGH lane) of one row's expectation: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --summary    per-function row counts, not C
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --selftest   the bytes against the SDM rule's derivation and clang, every row's two derivations, the wrong rules'
               reach, the plants
(There is no --plant-hi: neither form has a VEX.128 encoding, so there is no upper half to keep.)
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80

OPC = {"vperm2i128": "46", "vperm2f128": "06"}
IMMS = [0x00, 0x11, 0x22, 0x33, 0x20, 0x31, 0x02, 0x13, 0x08, 0x80, 0x88, 0x46]
IMMS_M = [0x31, 0x23, 0x13]
OFFS = [0, 0, 3, 13]
PLANT_ROW = "vperm2i128_i20_s0"     # --plant: bit 128 of its expectation


def enc(mn, shape, imm):
    return "c4e375" + OPC[mn] + ("da" if shape == "r" else "1b") + "%02x" % imm


OPS = []   # (function, mnemonic, shape, imm, declared bytes)
for _mn in ("vperm2i128", "vperm2f128"):
    for _i in IMMS:
        OPS.append(("x_%s_i%02x" % (_mn, _i), _mn, "r", _i, enc(_mn, "r", _i)))
    for _i in IMMS_M:
        OPS.append(("x_%s_m%02x" % (_mn, _i), _mn, "m", _i, enc(_mn, "m", _i)))


def src2(shape, y2, mem, off):
    return y2 & M256 if shape == "r" else (mem >> (8 * off)) & M256


def lane(c, y1, b):
    return ((y1 if c < 2 else b) >> (128 * (c & 1))) & M128


def rule(mn, shape, imm, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    b = src2(shape, y2, mem, off)
    lo = 0 if imm & 0x08 else lane(imm & 3, y1, b)
    hi = 0 if imm & 0x80 else lane((imm >> 4) & 3, y1, b)
    return lo | (hi << 128)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, shape, imm, y1, y2, y3, mem, off):
    """The same, from byte lists, calling no rule above: four 16-byte candidates, picked and zeroed by imm8 digits."""
    a = le(y1, 32)
    b = le(y2, 32) if shape == "r" else le(mem, 64)[off:off + 32]
    cand = [a[:16], a[16:], b[:16], b[16:]]
    out = []
    for field in (0, 1):
        sel = imm // 16 ** field % 4
        zero = imm // 16 ** field // 8 % 2
        out += [0] * 16 if zero else cand[sel]
    return un(out)


# --reach: the wrong rules D426 §4.3 names. Each must disagree with the rule on at least one row.
def w_low_lane_only(mn, shape, imm, y1, y2, y3, mem, off):          # (a) the high lane not written
    return rule(mn, shape, imm, y1, y2, y3, mem, off) & M128


def w_no_zeroing(mn, shape, imm, y1, y2, y3, mem, off):             # (b) imm8[3] and imm8[7] ignored
    return rule(mn, shape, imm & 0x77, y1, y2, y3, mem, off)


def w_swapped(mn, shape, imm, y1, y2, y3, mem, off):                # (c) SRC1 and SRC2 swapped in the selector
    return rule(mn, shape, imm ^ 0x22, y1, y2, y3, mem, off)


def w_high_reads_low(mn, shape, imm, y1, y2, y3, mem, off):         # (d) the high lane reading imm8[1:0]
    return rule(mn, shape, (imm & 0x8f) | ((imm & 3) << 4), y1, y2, y3, mem, off)


def w_mem16(mn, shape, imm, y1, y2, y3, mem, off):                  # (e) the memory operand read as 16 bytes
    if shape != "m":
        return rule(mn, shape, imm, y1, y2, y3, mem, off)
    lowonly = mem & ~(M128 << (8 * (off + 16))) & ((1 << 512) - 1)
    return rule(mn, shape, imm, y1, y2, y3, lowonly, off)


def w_aligned_read(mn, shape, imm, y1, y2, y3, mem, off):           # (f) the memory operand read from mem[off & ~15]
    return rule(mn, shape, imm, y1, y2, y3, mem, off & ~15)


def w_bit2_zeroes(mn, shape, imm, y1, y2, y3, mem, off):            # (g) imm8[2] / imm8[6] taken as the zero bits
    return rule(mn, shape, (imm & 0x33) | ((imm & 0x44) << 1), y1, y2, y3, mem, off)


WRONG = [("(a) the high lane not written", w_low_lane_only), ("(b) imm8[3] and imm8[7] ignored", w_no_zeroing),
         ("(c) SRC1 and SRC2 swapped in the selector", w_swapped),
         ("(d) the high lane reading imm8[1:0]", w_high_reads_low),
         ("(e) the memory operand read as 16 bytes", w_mem16),
         ("(f) the operand read from the aligned address", w_aligned_read),
         ("(g) imm8[2] / imm8[6] taken as the zero bits", w_bit2_zeroes)]

ROWS = []   # (name, fn, mn, shape, imm, y1, y2, y3, f, rax, mem, off, w3)


def build():
    ROWS.clear()
    for k, (fn, mn, shape, imm, _bs) in enumerate(OPS):
        rng = random.Random(426100 + k)
        offs = OFFS if shape == "m" else [0, 0]
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            mem = rng.getrandbits(512)
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, shape, imm, y1, y2, y3, mem, off)
            tb = textbook(mn, shape, imm, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilx_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, shape, imm, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[10], r[11]) != r[12]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    clang = {   # clang's bytes (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01)
        ("vperm2i128", "r", 0x31): "c4e37546da31", ("vperm2i128", "m", 0x31): "c4e375461b31",
        ("vperm2f128", "r", 0x31): "c4e37506da31", ("vperm2f128", "m", 0x31): "c4e375061b31"}
    for (v, s, imm), want in clang.items():
        say(enc(v, s, imm) == want, "%s %s: the SDM derivation gives clang's %s" % (v, s, want))
    say(len({o[0] for o in OPS}) == len(OPS) == 2 * (len(IMMS) + len(IMMS_M)), "%d distinct functions" % len(OPS))
    say(all(any((i >> (4 * f)) & 3 == v for i in IMMS) for f in (0, 1) for v in range(4))
        and any(i & 0x08 and not i & 0x80 for i in IMMS) and any(i & 0x80 and not i & 0x08 for i in IMMS)
        and any(i & 0x44 for i in IMMS), "IMMS: every selector in both fields, each zero bit alone, an ignored bit")
    build()
    want = 2 * (2 * len(IMMS) + len(OFFS) * len(IMMS_M))
    say(len(ROWS) == want, "%d rows = 2 × (2 × %d + %d × %d)" % (len(ROWS), len(IMMS), len(OFFS), len(IMMS_M)))
    say(all(r[11] == 0 or r[11] % 2 for r in ROWS) and any(r[11] for r in ROWS),
        "every memory row is at offset 0 or an odd offset, and some are odd")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and not r[4] & 0x80 for r in ROWS), "--plant's row %s exists and writes its high lane" % PLANT_ROW)
    a, b = 1 | 2 << 128, 3 | 4 << 128
    say(rule("vperm2i128", "r", 0x31, a, b, 0, 0, 0) == 2 | 4 << 128 and rule("vperm2i128", "r", 0x88, a, b, 0, 0, 0) == 0
        and rule("vperm2i128", "r", 0x46, a, b, 0, 0, 0) == 3 | 1 << 128,
        "the rule: 31H takes SRC1.hi low and SRC2.hi high; 88H zeroes both; 46H ignores bits 2 and 6")
    try:
        committed = open(os.path.join(HERE, "vexsilx_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilx_ops.S equals `--asm`")
    print("✅ mk_vexsilx_rows selftest" if ok else "⛔ mk_vexsilx_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsilx_ops.S — D426: vperm2i128 and vperm2f128 (register and m256), one function per imm8, in D361's frame
   (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them against
   `vexsilx_rows.h`: YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (a register form), RBX = &mem[off] (a memory form), YMM3 = DEST.
   GENERATED by `mk_vexsilx_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the
   run unless each function's bytes are the ones `mk_vexsilx_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, shape, imm, bs in OPS:
        line = "%s $0x%02x, %s, %%ymm1, %%ymm3" % (mn, imm, "%ymm2" if shape == "r" else "(%rbx)")
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, line, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for fn, *_ in OPS:
            print("%-24s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        bad = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-52s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_vexsilx_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, _s, _imm, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _s, _imm, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-2] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
