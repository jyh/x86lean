#!/usr/bin/env python3
"""hwprobe/mk_vexsilu_rows.py — D423 part A: the AVX2 shuffles whose 128-bit function the model already has, the rows the
x86-64 referee runs, with expectations DERIVED HERE. D422's `mk_vexsilt_rows.py` (D414's shape) with two families in place
of its kinds; its frame, probe, row struct and plants are that file's.

The forms (x86isa's listing has a NIL semantic field for every one, and D423 §7 asked each by execution: all refuse):
  vpshufb   VEX.256.66.0F38.WIG 00 /r            register and m256 SRC2   (VEX.128 is already refereed: sets aes and e)
  vpshufd   VEX.{128,256}.66.0F.WIG 70 /r ib     register SRC, one function per (length, imm8)
  vpshufhw  VEX.{128,256}.F3.0F.WIG 70 /r ib     the same
  vpshuflw  VEX.{128,256}.F2.0F.WIG 70 /r ib     the same
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilu_rows.h`) and `vexsilu_ops.S` uses its frame: YMM1 =
SRC1 (VEX.vvvv), YMM2 = SRC2 (ModRM.rm) or RBX = &mem[off] (the memory source), YMM3 = DEST; MXCSR, RAX, the six
arithmetic flags and the 64-byte buffer loaded from the row and read back. The `0F 70` group has no VEX.vvvv operand
(the field is 1111b), so YMM1 is read back unchanged like every other register the instruction does not name.

THE RULES (SDM Vol. 2B PSHUFB; PSHUFD; PSHUFHW; PSHUFLW):
  SHUFB        per 128-bit lane: byte i := 0 if the control byte i has bit 7 set, else the SAME LANE's data byte
               (control AND 0FH); bits 6:4 ignored. The data is SRC1, the control SRC2. The 128-bit function is NOT
               restated: it is `mk_aes_rows.pshufb`, the rule its VEX.128 rows hold.
  SHUFD        dword j := SRC dword imm8[2j+1:2j], j = 0..3.
  SHUFLW       word j := SRC word imm8[2j+1:2j] for j = 0..3; the high quadword copied.
  SHUFHW       word 4+j := SRC word 4 + imm8[2j+1:2j] for j = 0..3; the low quadword copied.
  VEX.128      DEST[127:0] := F(lane 0); DEST[255:128] := 0
  VEX.256      DEST[127:0] := F(lane 0); DEST[255:128] := F(lane 1), with the SAME imm8 for both lanes
  MEMORY       SRC2 := the 32 bytes at mem[off], NO alignment check (VEX Exception Type 4)
  NO-OTHERS    flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists: the lanes cut as 16-byte lists, the shuffle
indices read out of the imm8 or control byte by byte, the upper half written as 16 zero bytes. It calls no rule above;
every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM's VEX rule, not copied from an assembler.
  vpshufb ymm: C4, R̄X̄B̄ m-mmmm = E2 (map 0F38), W vvvv̄ L pp = 75 (vvvv = 1, YMM1; L = 1; pp = 01), opcode 00, ModRM DA
    (reg 3, rm 2) or 1B (reg 3, [RBX]).
  the 0F 70 group: C5, R̄ vvvv̄ L pp with vvvv̄ = 1111 and pp = 01 (66, vpshufd), 10 (F3, vpshufhw) or 11 (F2, vpshuflw),
    so F9/FA/FB at L = 0 and FD/FE/FF at L = 1; opcode 70, ModRM DA, then the imm8.
`vexsile_probe.c` refuses the run unless the assembled bytes match.

THE ROWS.
  vpshufb   register: 18 rows, each lane a different (data, control) pair from `mk_aes_rows.SHUF_CTL` (identity,
            reversal, all bit 7, alternating bit 7, bits 6:4 set, broadcast 0, broadcast 15, mixed) × two data values,
            plus two random controls; the high lane's pair is the low lane's nine places on. Memory: six of those pairs,
            each at offset 0 and at an odd offset. Every control with bit 4 set reads its own lane, so the
            across-lanes rule (c) is asked.
  the 0F 70 group: IMMS (ten imm8 values: each 2-bit field at 0, 1, 2 and 3 alone, the reversal, the identity, and
            four mixed) per form and length, two random sources each. At VEX.128 YMM3's upper half is nonzero, so the
            zeroing is read; at VEX.256 the two lanes differ, so the lane rule is read.
YMM3, YMM1 and the buffer are random and nonzero everywhere.

Usage: mk_vexsilu_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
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
import mk_aes_rows as A  # noqa: E402  (the 128-bit PSHUFB rule and its controls, V4/D342)

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80

PP = {"vpshufd": "01", "vpshufhw": "10", "vpshuflw": "11"}
IMMS = [0x00, 0x55, 0xaa, 0xff, 0x1b, 0xe4, 0x4e, 0xb1, 0x8d, 0x72]
MEM_IMMS = [0x1b, 0x72]            # D693: the 0F 70 group from memory; two orders in which every element moves
MEM_OFFS = [0, 16, 5]              # 32-aligned; 16-aligned alone, which a VEX.256 load may not ask for; and odd
UNALIGNED = [1, 3, 5, 7, 9, 13]
N_MEM = 6
PLANT_ROW = "vpshufb256_r_p0"       # --plant: bit 128 of its expectation
PLANT_HI = "vpshufd128_i1b_s0"      # --plant-hi: its expectation keeps YMM3's upper half


def enc(mn, L, shape, imm=None):
    """The SDM's VEX encoding of each form, with this probe's registers."""
    if mn == "vpshufb":
        if L != 256:
            raise SystemExit("mk_vexsilu_rows: vpshufb is taken at VEX.256 only (VEX.128 is sets aes and e)")
        return "c4e275" + "00" + ("da" if shape == "r" else "1b")
    b2 = int("1" + "1111" + ("1" if L == 256 else "0") + PP[mn], 2)
    return "c5%02x70%s%02x" % (b2, "1b" if shape == "m" else "da", imm)


OPS = []   # (function, mnemonic, L, shape, imm, declared bytes)
for _s in ("r", "m"):
    OPS.append(("x_vpshufb256_%s" % _s, "vpshufb", 256, _s, None, enc("vpshufb", 256, _s)))
for _mn in ("vpshufd", "vpshufhw", "vpshuflw"):
    for _L in (128, 256):
        for _i in IMMS:
            OPS.append(("x_%s%d_i%02x" % (_mn, _L, _i), _mn, _L, "i", _i, enc(_mn, _L, "i", _i)))
for _mn in ("vpshufd", "vpshufhw", "vpshuflw"):          # D693, after the others: a function's rows are drawn from its place in this list
    for _L in (128, 256):
        for _i in MEM_IMMS:
            OPS.append(("x_%s%d_m_i%02x" % (_mn, _L, _i), _mn, _L, "m", _i, enc(_mn, _L, "m", _i)))


def shuf70(mn, v, imm):
    """The `0F 70` group on one 128-bit lane (SDM Vol. 2B PSHUFD/PSHUFHW/PSHUFLW), on integers."""
    sel = [(imm >> (2 * j)) & 3 for j in range(4)]
    if mn == "vpshufd":
        return sum(((v >> (32 * s)) & 0xffffffff) << (32 * j) for j, s in enumerate(sel))
    if mn == "vpshuflw":
        return sum(((v >> (16 * s)) & 0xffff) << (16 * j) for j, s in enumerate(sel)) | (v & (M64 << 64))
    return (v & M64) | sum(((v >> (16 * (4 + s))) & 0xffff) << (16 * (4 + j)) for j, s in enumerate(sel))


def F(mn, a, b, imm):
    """The 128-bit function: vpshufb reads (data a, control b); the 0F 70 group reads b alone."""
    if mn == "vpshufb":
        return A.pshufb(a & M128, b & M128) & M128
    return shuf70(mn, b & M128, imm)


def src2(L, shape, y2, mem, off):
    return y2 & (M128 if L == 128 else M256) if shape != "m" else (mem >> (8 * off)) & (M128 if L == 128 else M256)


def rule(mn, L, shape, imm, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    b = src2(L, shape, y2, mem, off)
    lo = F(mn, y1, b, imm)
    return lo if L == 128 else lo | (F(mn, y1 >> 128, b >> 128, imm) << 128)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, imm, y1, y2, y3, mem, off):
    """The same, from byte lists, calling no rule above: each lane a 16-byte list, every output byte read out of it."""
    a = le(y1, 32)
    b = le(y2, 32) if shape != "m" else le(mem, 64)[off:off + 32]
    out = []
    for lane in range(L // 128):
        d, c = a[16 * lane:16 * lane + 16], b[16 * lane:16 * lane + 16]
        if mn == "vpshufb":
            out += [0 if c[i] >= 0x80 else d[c[i] % 16] for i in range(16)]
            continue
        fld = [imm // 4 ** j % 4 for j in range(4)]
        if mn == "vpshufd":
            out += [c[4 * fld[i // 4] + i % 4] for i in range(16)]
        elif mn == "vpshuflw":
            out += [c[2 * fld[i // 2] + i % 2] for i in range(8)] + c[8:16]
        else:
            out += c[0:8] + [c[8 + 2 * fld[i // 2] + i % 2] for i in range(8)]
    out += [0] * (32 - len(out))
    return un(out)


# --reach: the wrong rules D423 §4.3 names. Each must disagree with the rule on at least one row.
def w_keep_upper(mn, L, shape, imm, y1, y2, y3, mem, off):            # (a) the legacy rule: YMM3[255:128] kept
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r | (y3 >> 128 << 128) if L == 128 else r


def w_low_lane_only(mn, L, shape, imm, y1, y2, y3, mem, off):         # (b) VEX.256 writes the low lane only
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if L == 256 else r


def w_across_lanes(mn, L, shape, imm, y1, y2, y3, mem, off):          # (c) VPSHUFB ymm indexing 32 bytes by bits 4:0
    if mn != "vpshufb":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    d, c = le(y1, 32), le(src2(L, shape, y2, mem, off), 32)
    return un([0 if c[i] & 0x80 else d[c[i] & 0x1f] for i in range(32)])


def w_swapped(mn, L, shape, imm, y1, y2, y3, mem, off):               # (d) VPSHUFB's data and control swapped
    if mn != "vpshufb":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    b = src2(L, shape, y2, mem, off)
    return F(mn, b, y1, imm) | (F(mn, b >> 128, y1 >> 128, imm) << 128)


def w_high_from_low(mn, L, shape, imm, y1, y2, y3, mem, off):         # (e) the 0F 70 group's high lane = the low result
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return (r & M128) | ((r & M128) << 128) if L == 256 and mn != "vpshufb" else r


def w_lw_hw_low_lane(mn, L, shape, imm, y1, y2, y3, mem, off):        # (f) VPSHUFLW/HW ymm permuting the low lane only
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    if L == 256 and mn in ("vpshuflw", "vpshufhw"):
        return (r & M128) | (src2(L, shape, y2, mem, off) >> 128 << 128)
    return r


def w_aligned_read(mn, L, shape, imm, y1, y2, y3, mem, off):          # (g) the memory operand read from mem[off & ~15]
    return rule(mn, L, shape, imm, y1, y2, y3, mem, off & ~15)


def w_register(mn, L, shape, imm, y1, y2, y3, mem, off):              # (h) D693: a memory form that reads YMM2 all the same
    return rule(mn, L, "i" if shape == "m" and mn != "vpshufb" else shape, imm, y1, y2, y3, mem, off)


def w_low_half_twice(mn, L, shape, imm, y1, y2, y3, mem, off):        # (i) D693: VEX.256 from memory reading its first 16 bytes for both lanes
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return (r & M128) | ((r & M128) << 128) if L == 256 and shape == "m" and mn != "vpshufb" else r


WRONG = [("(a) VEX.128 keeps YMM3[255:128]", w_keep_upper), ("(b) VEX.256 low lane only", w_low_lane_only),
         ("(c) VPSHUFB ymm indexing across lanes", w_across_lanes), ("(d) VPSHUFB data and control swapped", w_swapped),
         ("(e) the 0F 70 high lane takes the low lane's result", w_high_from_low),
         ("(f) VPSHUFLW/HW ymm permuting the low lane only", w_lw_hw_low_lane),
         ("(g) the operand read from the aligned address", w_aligned_read),
         ("(h) the 0F 70 group from memory reading the register", w_register),
         ("(i) the 0F 70 group's ymm from memory reading 16 bytes twice", w_low_half_twice)]

ROWS = []   # (name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, w3)


def place(mem, off, value, n):
    mask = ((1 << (8 * n)) - 1) << (8 * off)
    return (mem & ~mask & ((1 << 512) - 1)) | ((value & ((1 << (8 * n)) - 1)) << (8 * off))


def shufb_pairs(rng):
    """18 (name, data, control) pairs: the eight V4 controls × two data values, and two random controls."""
    datas = (A.of_bytes(range(0x10, 0x20)), rng.getrandbits(128))
    pairs = [("d%dc%d" % (d, c), data, ctl) for d, data in enumerate(datas) for c, ctl in enumerate(A.SHUF_CTL)]
    pairs += [("rnd%d" % i, rng.getrandbits(128), rng.getrandbits(128)) for i in range(2)]
    return pairs


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, imm, _bs) in enumerate(OPS):
        rng = random.Random(423100 + k)
        if mn == "vpshufb":
            pairs = shufb_pairs(rng)
            if shape == "r":
                cases = [("p%d" % i, pairs[i][1] | pairs[(i + 9) % 18][1] << 128,
                          pairs[i][2] | pairs[(i + 9) % 18][2] << 128, 0) for i in range(18)]
            else:
                sel = [(pairs[i][0], pairs[i][1] | pairs[i + 9][1] << 128, pairs[i][2] | pairs[i + 9][2] << 128)
                       for i in range(N_MEM)]
                cases = [(nm + "_" + v, a, b, 0 if v == "a" else UNALIGNED[j]) for j, (nm, a, b) in enumerate(sel)
                         for v in "au"]
        elif shape == "m":
            cases = [("o%d" % o, 0, rng.getrandbits(256) | 1 | (1 << 128), o) for o in MEM_OFFS]
        else:
            cases = [("s%d" % i, 0, rng.getrandbits(256) | 1 | (1 << 128), 0) for i in range(2)]
        for i, (nm, a, b, off) in enumerate(cases):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = a & M256 if mn == "vpshufb" else rng.getrandbits(256) | 1 | (1 << 128)
            if shape == "m":
                y2 = rng.getrandbits(256) | 1 | (1 << 128)
                mem = place(rng.getrandbits(512), off, b, L // 8)
            else:
                y2 = b & M256 if L == 256 or mn == "vpshufb" else (b & M128) | ((rng.getrandbits(128) | 1) << 128)
                mem = rng.getrandbits(512)
            f = ARITH if i % 2 else 0
            name = "%s_%s" % (fn[2:], nm)
            got = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
            tb = textbook(mn, L, shape, imm, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilu_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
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
        ("vpshufb", 256, "r", None): "c4e27500da", ("vpshufb", 256, "m", None): "c4e275001b",
        ("vpshufd", 128, "i", 0x1b): "c5f970da1b", ("vpshufd", 256, "i", 0x1b): "c5fd70da1b",
        ("vpshufhw", 128, "i", 0x1b): "c5fa70da1b", ("vpshufhw", 256, "i", 0x1b): "c5fe70da1b",
        ("vpshuflw", 128, "i", 0x1b): "c5fb70da1b", ("vpshuflw", 256, "i", 0x1b): "c5ff70da1b",
        ("vpshufd", 128, "m", 0x1b): "c5f9701b1b", ("vpshufd", 256, "m", 0x1b): "c5fd701b1b",      # D693, clang's on 2026-12-23
        ("vpshufhw", 128, "m", 0x1b): "c5fa701b1b", ("vpshufhw", 256, "m", 0x1b): "c5fe701b1b",
        ("vpshuflw", 128, "m", 0x1b): "c5fb701b1b", ("vpshuflw", 256, "m", 0x1b): "c5ff701b1b"}
    for (v, L, s, imm), want in clang.items():
        say(enc(v, L, s, imm) == want, "%s %d %s: the SDM derivation gives clang's %s" % (v, L, s, want))
    say(len({o[0] for o in OPS}) == len(OPS) == 2 + 3 * 2 * (len(IMMS) + len(MEM_IMMS)), "%d distinct functions = 2 + 3 × 2 × (%d imm8 + %d from memory)"
        % (len(OPS), len(IMMS), len(MEM_IMMS)))
    say(all(any((i >> (2 * j)) & 3 == v for i in IMMS) for j in range(4) for v in range(4)),
        "IMMS put every value 0-3 in every 2-bit field")
    build()
    say(len(ROWS) == 18 + 2 * N_MEM + 3 * 2 * len(IMMS) * 2 + 3 * 2 * len(MEM_IMMS) * len(MEM_OFFS), "%d rows = 18 + 12 + 3 × 2 × %d × 2 + 3 × 2 × %d × %d" % (
        len(ROWS), len(IMMS), len(MEM_IMMS), len(MEM_OFFS)))
    say(all(r[12] == 0 or r[12] % 2 for r in ROWS if r[2] == "vpshufb") and {r[12] for r in ROWS if r[4] == "m" and r[2] != "vpshufb"} == set(MEM_OFFS) and any(r[12] % 2 for r in ROWS),
        "vpshufb's memory rows are at offset 0 or an odd one, the 0F 70 group's at each of MEM_OFFS")
    say(all(len({r[13] for r in ROWS if r[1] == o[0]}) == sum(r[1] == o[0] for r in ROWS) for o in OPS if o[3] == "m" and o[4] is not None), "no two memory rows of one function want the same value")
    say(any(r[2] == "vpshufb" and any((((r[7] if r[4] == "r" else r[11] >> (8 * r[12])) >> (8 * i)) & 0x90) == 0x10
                                      for i in range(32)) for r in ROWS),
        "some vpshufb control byte has bit 4 set and bit 7 clear, so (c) is asked")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 for r in ROWS), "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    x = A.of_bytes(range(16))
    say(shuf70("vpshufd", x, 0x1b) == A.of_bytes([12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3])
        and shuf70("vpshuflw", x, 0x1b) == A.of_bytes([6, 7, 4, 5, 2, 3, 0, 1] + list(range(8, 16)))
        and shuf70("vpshufhw", x, 0x1b) == A.of_bytes(list(range(8)) + [14, 15, 12, 13, 10, 11, 8, 9])
        and shuf70("vpshufd", x, 0xe4) == x,
        "the 0F 70 rule: 1BH reverses the dwords (d), the low words (lw), the high words (hw); E4H is the identity")
    try:
        committed = open(os.path.join(HERE, "vexsilu_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilu_ops.S equals `--asm`")
    print("✅ mk_vexsilu_rows selftest" if ok else "⛔ mk_vexsilu_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsilu_ops.S — D423 part A: vpshufb at VEX.256, and vpshufd/vpshufhw/vpshuflw at VEX.128 and VEX.256 (one
   function per imm8; D693 adds twelve that read memory), in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c`
   runs them against `vexsilu_rows.h`: YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (a register form), RBX = &mem[off] (a memory
   form), YMM3 = DEST. GENERATED by `mk_vexsilu_rows.py --asm`; its selftest refuses a committed copy that differs, and the
   probe refuses the run unless each function's bytes are the ones `mk_vexsilu_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, imm, bs in OPS:
        r = "%xmm" if L == 128 else "%ymm"
        if mn == "vpshufb":
            line = "%s %s, %s1, %s3" % (mn, r + "2" if shape == "r" else "(%rbx)", r, r)
        else:
            line = "%s $0x%02x, %s, %s3" % (mn, imm, "(%rbx)" if shape == "m" else r + "2", r)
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
    print("/* GENERATED by hwprobe/mk_vexsilu_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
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
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
