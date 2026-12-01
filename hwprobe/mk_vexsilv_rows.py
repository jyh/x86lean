#!/usr/bin/env python3
"""hwprobe/mk_vexsilv_rows.py — D424 (D423's part B): VPERMQ, VPBLENDD and VPBLENDW, the rows the x86-64 referee runs, with
expectations DERIVED HERE. D423's `mk_vexsilu_rows.py` (D414's shape) with these three in place of its families; its
frame, probe, row struct and plants are that file's.

The forms (x86isa's listing has a NIL semantic field for every one, and D423 §7 asked each by execution: all refuse),
one function per imm8:
  vpermq    VEX.256.66.0F3A.W1 00 /r ib            register and m256 SRC   (there is no VEX.128 form)
  vpblendd  VEX.{128,256}.66.0F3A.W0 02 /r ib      register SRC2           (D424 fork 2 (A): the memory twins are not taken)
  vpblendw  VEX.{128,256}.66.0F3A.WIG 0E /r ib     register SRC2
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilv_rows.h`) and `vexsilv_ops.S` uses its frame: YMM1 =
SRC1 (VEX.vvvv), YMM2 = SRC2 (ModRM.rm) or RBX = &mem[off] (the memory source), YMM3 = DEST; MXCSR, RAX, the six
arithmetic flags and the 64-byte buffer loaded from the row and read back. VPERMQ has no VEX.vvvv operand (1111b), so
YMM1 is read back unchanged.

THE RULES (SDM Vol. 2C VPERMQ, VPBLENDD; Vol. 2B PBLENDW):
  PERMQ        DEST.q[i] := SRC.q[imm8[2i+1:2i]], i = 0..3 — ACROSS lanes: any output quadword from either lane.
  BLENDD       DEST.d[i] := imm8[i] ? SRC2.d[i] : SRC1.d[i]; i = 0..3 at VEX.128 (imm8[7:4] ignored), 0..7 at VEX.256
               (the high lane reads imm8[7:4]).
  BLENDW       DEST.w[i] := imm8[i mod 8] ? SRC2.w[i] : SRC1.w[i]; at VEX.256 the imm8 is REPEATED in each lane.
  VEX.128      DEST[255:128] := 0
  MEMORY       SRC := the 32 bytes at mem[off], NO alignment check (VEX Exception Type 4)
  NO-OTHERS    flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, the selectors read out of the imm8 by division,
calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM's VEX rule, not copied from an assembler: C4, R̄X̄B̄ m-mmmm = E3 (map 0F3A), then
W vvvv̄ L pp: FD for vpermq (W1, vvvv̄ = 1111, L1, pp 01); 71 / 75 for the blends (W0, vvvv = 1 so vvvv̄ = 1110, L0 / L1,
pp 01). Then the opcode (00, 02, 0E), ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX]), and the imm8. `vexsile_probe.c`
refuses the run unless the assembled bytes match.

THE ROWS. Ten imm8 values per (form, length) register function, two rows each (random sources, the lanes different):
  vpermq    IMM_Q: each 2-bit field at 0, 1, 2 and 3 alone, the reversal, the identity, four mixed.
  blends    IMM_B: 00, FF, and eight whose two nibbles differ (so the lane rules (c) and (d) are asked).
vpermq's memory form: three imm8 values, each at offset 0 twice and at two odd offsets. YMM3, YMM1 and the buffer are
random and nonzero everywhere; at VEX.128 YMM3's upper half is nonzero, so the zeroing is read.

Usage: mk_vexsilv_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
  --plant      flips bit 128 (the HIGH lane) of one VEX.256 row's expectation: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --plant-hi   one VEX.128 row's expectation keeps YMM3's upper half: exactly that row must disagree
  --summary    per-function row counts, not C
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --selftest   the bytes against the SDM rule's derivation and clang, every row's two derivations, the wrong rules'
               reach, the plants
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

OPC = {"vpermq": "00", "vpblendd": "02", "vpblendw": "0e"}
IMM_Q = [0x00, 0x55, 0xaa, 0xff, 0x1b, 0xe4, 0x4e, 0xb1, 0x8d, 0x72]
IMM_B = [0x00, 0xff, 0x0f, 0xf0, 0x5a, 0xa5, 0x3c, 0x96, 0x81, 0x7e]
IMM_QM = [0x1b, 0x4e, 0x8d]
OFFS = [0, 0, 3, 13]
PLANT_ROW = "vpermq256_i1b_s0"      # --plant: bit 128 of its expectation
PLANT_HI = "vpblendd128_i5a_s0"     # --plant-hi: its expectation keeps YMM3's upper half


def enc(mn, L, shape, imm):
    """The SDM's VEX.66.0F3A encoding of each form, with this probe's registers."""
    if mn == "vpermq":
        if L != 256:
            raise SystemExit("mk_vexsilv_rows: vpermq has no VEX.128 form")
        b3 = "fd"
    else:
        b3 = "71" if L == 128 else "75"
    return "c4e3" + b3 + OPC[mn] + ("da" if shape == "r" else "1b") + "%02x" % imm


OPS = []   # (function, mnemonic, L, shape, imm, declared bytes)
for _i in IMM_Q:
    OPS.append(("x_vpermq256_i%02x" % _i, "vpermq", 256, "r", _i, enc("vpermq", 256, "r", _i)))
for _i in IMM_QM:
    OPS.append(("x_vpermq256_m%02x" % _i, "vpermq", 256, "m", _i, enc("vpermq", 256, "m", _i)))
for _mn in ("vpblendd", "vpblendw"):
    for _L in (128, 256):
        for _i in IMM_B:
            OPS.append(("x_%s%d_i%02x" % (_mn, _L, _i), _mn, _L, "r", _i, enc(_mn, _L, "r", _i)))


def permq(v, imm):
    return sum(((v >> (64 * ((imm >> (2 * i)) & 3))) & M64) << (64 * i) for i in range(4))


def blend(mn, L, a, b, imm):
    """VPBLENDD / VPBLENDW on integers: element i from b where its imm8 bit is set, else from a."""
    w = 32 if mn == "vpblendd" else 16
    m = (1 << w) - 1
    out = 0
    for i in range(L // w):
        bit = (imm >> i) & 1 if mn == "vpblendd" else (imm >> (i % 8)) & 1
        out |= ((b if bit else a) >> (w * i) & m) << (w * i)
    return out


def src2(L, shape, y2, mem, off):
    return y2 & (M128 if L == 128 else M256) if shape == "r" else (mem >> (8 * off)) & M256


def rule(mn, L, shape, imm, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    b = src2(L, shape, y2, mem, off)
    if mn == "vpermq":
        return permq(b, imm)
    return blend(mn, L, y1 & (M128 if L == 128 else M256), b, imm)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, imm, y1, y2, y3, mem, off):
    """The same, from byte lists, calling no rule above: the selectors read out of the imm8 by division."""
    a = le(y1, 32)
    b = le(y2, 32) if shape == "r" else le(mem, 64)[off:off + 32]
    if mn == "vpermq":
        out = []
        for i in range(4):
            s = imm // 4 ** i % 4
            out += b[8 * s:8 * s + 8]
        return un(out)
    n = 4 if mn == "vpblendd" else 2
    out = []
    for e in range(L // (8 * n)):
        bit = imm // 2 ** e % 2 if mn == "vpblendd" else imm // 2 ** (e % 8) % 2
        out += (b if bit else a)[n * e:n * e + n]
    return un(out + [0] * (32 - len(out)))


# --reach: the wrong rules D424 §4.3 names. Each must disagree with the rule on at least one row.
def w_keep_upper(mn, L, shape, imm, y1, y2, y3, mem, off):            # (a) VEX.128 keeps YMM3[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r | (y3 >> 128 << 128) if L == 128 else r


def w_low_lane_only(mn, L, shape, imm, y1, y2, y3, mem, off):         # (b) VEX.256 writes the low lane only
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if L == 256 else r


def w_blendd_repeat(mn, L, shape, imm, y1, y2, y3, mem, off):         # (c) VPBLENDD's high lane reading imm8[3:0]
    if mn != "vpblendd" or L != 256:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    lo = blend(mn, 128, y1 & M128, y2 & M128, imm)
    return lo | (blend(mn, 128, y1 >> 128, y2 >> 128, imm) << 128)


def w_blendw_shift(mn, L, shape, imm, y1, y2, y3, mem, off):          # (d) VPBLENDW's high lane reading imm8 >> 4
    if mn != "vpblendw" or L != 256:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    lo = blend(mn, 128, y1 & M128, y2 & M128, imm)
    return lo | (blend(mn, 128, y1 >> 128, y2 >> 128, imm >> 4) << 128)


def w_permq_in_lane(mn, L, shape, imm, y1, y2, y3, mem, off):         # (e) VPERMQ selecting within each lane
    if mn != "vpermq":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    return sum(((b >> (64 * (2 * (i // 2) + ((imm >> (2 * i)) & 1)))) & M64) << (64 * i) for i in range(4))


def w_permq_reversed(mn, L, shape, imm, y1, y2, y3, mem, off):        # (f) VPERMQ's 2-bit fields in reverse order
    if mn != "vpermq":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return permq(src2(L, shape, y2, mem, off), sum(((imm >> (2 * i)) & 3) << (2 * (3 - i)) for i in range(4)))


def w_blend_inverted(mn, L, shape, imm, y1, y2, y3, mem, off):        # (g) the blend's select inverted
    if mn == "vpermq":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return blend(mn, L, y1 & (M128 if L == 128 else M256), src2(L, shape, y2, mem, off), imm ^ 0xff)


def w_aligned_read(mn, L, shape, imm, y1, y2, y3, mem, off):          # (h) the memory operand read from mem[off & ~15]
    return rule(mn, L, shape, imm, y1, y2, y3, mem, off & ~15)


WRONG = [("(a) VEX.128 keeps YMM3[255:128]", w_keep_upper), ("(b) VEX.256 low lane only", w_low_lane_only),
         ("(c) VPBLENDD's high lane reading imm8[3:0]", w_blendd_repeat),
         ("(d) VPBLENDW's high lane reading imm8 >> 4", w_blendw_shift),
         ("(e) VPERMQ selecting within each lane", w_permq_in_lane),
         ("(f) VPERMQ's 2-bit fields reversed", w_permq_reversed),
         ("(g) the blend's select inverted", w_blend_inverted),
         ("(h) the operand read from the aligned address", w_aligned_read)]

ROWS = []   # (name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, w3)


def place(mem, off, value, n):
    mask = ((1 << (8 * n)) - 1) << (8 * off)
    return (mem & ~mask & ((1 << 512) - 1)) | ((value & ((1 << (8 * n)) - 1)) << (8 * off))


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, imm, _bs) in enumerate(OPS):
        rng = random.Random(424100 + k)
        offs = OFFS if shape == "m" else [0, 0]
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            if shape == "m":
                y2 = rng.getrandbits(256) | 1 | (1 << 128)
                mem = place(rng.getrandbits(512), off, rng.getrandbits(256) | 1 | (1 << 128), 32)
            else:
                y2 = rng.getrandbits(256) | 1 | (1 << 128)
                mem = rng.getrandbits(512)
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
            tb = textbook(mn, L, shape, imm, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilv_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12]) != r[13]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    clang = {   # clang's bytes (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01), one imm8 per form
        ("vpermq", 256, "r", 0x1b): "c4e3fd00da1b", ("vpermq", 256, "m", 0x1b): "c4e3fd001b1b",
        ("vpblendd", 128, "r", 0x5a): "c4e37102da5a", ("vpblendd", 256, "r", 0x5a): "c4e37502da5a",
        ("vpblendw", 128, "r", 0x5a): "c4e3710eda5a", ("vpblendw", 256, "r", 0x5a): "c4e3750eda5a"}
    for (v, L, s, imm), want in clang.items():
        say(enc(v, L, s, imm) == want, "%s %d %s: the SDM derivation gives clang's %s" % (v, L, s, want))
    say(len({o[0] for o in OPS}) == len(OPS) == len(IMM_Q) + len(IMM_QM) + 2 * 2 * len(IMM_B),
        "%d distinct functions = %d + %d + 2 × 2 × %d" % (len(OPS), len(IMM_Q), len(IMM_QM), len(IMM_B)))
    say(all(any((i >> (2 * j)) & 3 == v for i in IMM_Q) for j in range(4) for v in range(4)),
        "IMM_Q puts every value 0-3 in every 2-bit field")
    say(sum(1 for i in IMM_B if i >> 4 != i & 15) == 8, "eight of IMM_B's ten have nibbles that differ")
    build()
    want = 2 * len(IMM_Q) + len(OFFS) * len(IMM_QM) + 2 * 2 * 2 * len(IMM_B)
    say(len(ROWS) == want, "%d rows = 2 × %d + %d × %d + 2 × 2 × 2 × %d" % (len(ROWS), len(IMM_Q), len(OFFS),
                                                                          len(IMM_QM), len(IMM_B)))
    say(all(r[12] == 0 or r[12] % 2 for r in ROWS) and any(r[12] for r in ROWS),
        "every memory row is at offset 0 or an odd offset, and some are odd")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 for r in ROWS), "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    x = sum(i << (64 * i) for i in range(4))
    say(permq(x, 0x1b) == sum((3 - i) << (64 * i) for i in range(4)) and permq(x, 0xe4) == x
        and blend("vpblendd", 256, 0, M256, 0x0f) == M128 and blend("vpblendw", 256, 0, M256, 0x0f)
        == sum(0xffff << (16 * i) for i in (0, 1, 2, 3, 8, 9, 10, 11)),
        "the rules: VPERMQ 1BH reverses, E4H is the identity; VPBLENDD 0FH takes the low lane from SRC2; VPBLENDW 0FH takes "
        "words 0-3 of EACH lane")
    try:
        committed = open(os.path.join(HERE, "vexsilv_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilv_ops.S equals `--asm`")
    print("✅ mk_vexsilv_rows selftest" if ok else "⛔ mk_vexsilv_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsilv_ops.S — D424: vpermq (register and m256), vpblendd and vpblendw (VEX.128 and VEX.256, register), one
   function per imm8, in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c`
   runs them against `vexsilv_rows.h`: YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (a register form), RBX = &mem[off] (a memory
   form), YMM3 = DEST. GENERATED by `mk_vexsilv_rows.py --asm`; its selftest refuses a committed copy that differs, and the
   probe refuses the run unless each function's bytes are the ones `mk_vexsilv_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, imm, bs in OPS:
        r = "%xmm" if L == 128 else "%ymm"
        if mn == "vpermq":
            line = "vpermq $0x%02x, %s, %%ymm3" % (imm, "%ymm2" if shape == "r" else "(%rbx)")
        else:
            line = "%s $0x%02x, %s2, %s1, %s3" % (mn, imm, r, r, r)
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
    plant, plant_hi = "--plant" in sys.argv, "--plant-hi" in sys.argv
    print("/* GENERATED by hwprobe/mk_vexsilv_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, L, _s, _imm, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _L, _s, _imm, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-2] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
