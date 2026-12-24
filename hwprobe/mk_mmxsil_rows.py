#!/usr/bin/env python3
"""hwprobe/mk_mmxsil_rows.py — D407: the MMX forms x86isa cannot execute (PMAXSW, PSADBW, PAVGB, PSHUFW at %mm), with
expectations DERIVED HERE from the SDM, one 64-bit rule per mnemonic.

The referee is the processor (`mmxsil_probe.c` on the CI runners). x86isa's inst-listing names no handler for these NP forms,
so it cannot be asked, and the model is not asked either: every expected value below comes from a rule stated in this file
(SDM Vol. 2B, each instruction's Operation section, at the 64-bit MMX operand size), never from x86lean. Lane i of a 64-bit
value is bits (i+1)w-1 : iw. DEST is %mm0, SRC is %mm1 or the m64 at [RBX].

  PMAXSW   word i (4 words) := DEST.w[i] if DEST.w[i] > SRC.w[i] (SIGNED) else SRC.w[i].
  PSADBW   DEST[15:0] := sum over i = 0..7 of |DEST.b[i] - SRC.b[i]| (unsigned bytes); DEST[63:16] := 0.
  PAVGB    byte i (8 bytes) := (DEST.b[i] + SRC.b[i] + 1) >> 1, both unsigned, the sum taken in 9 bits.
  PSHUFW   word i := SRC.w[(imm8 >> 2i) & 3] for i = 0..3; DEST's old value is not read.

SET B (D408, `--set-b`): the five lane-wise MMX forms whose XMM kind the model already has, x86isa again naming no handler.
  PMINSW    word i := DEST.w[i] if DEST.w[i] < SRC.w[i] (SIGNED) else SRC.w[i].
  PAVGW     word i := (DEST.w[i] + SRC.w[i] + 1) >> 1, both unsigned, the sum taken in 17 bits.
  PMULHRSW  word i := bits 16:1 of (((DEST.w[i] * SRC.w[i]) >> 14) + 1), the product SIGNED in 32 bits (SSSE3).
  PMADDUBSW word i := SaturateToSignedWord(DEST.b[2i+1] * SRC.b[2i+1] + DEST.b[2i] * SRC.b[2i]), DEST's bytes UNSIGNED and
            SRC's SIGNED (SSSE3).
  PMULHUW   word i := bits 31:16 of DEST.w[i] * SRC.w[i], both unsigned.
Set B draws its RANDOM rows from `random.Random(408000 + k)` and keeps set A's rows, seeds and C byte for byte.
SET C (D411, `--set-c`): D408 §1 class (iii)'s part A, three forms that reuse an existing function, in three row shapes.
  PABSW     word i := |SRC.w[i]| as an UNSIGNED word (so |8000H| = 8000H); DEST's old value is not read. Shapes rr, rm.
  PMOVMSKB  r32 := the sign bit of SRC.b[i] at bit i, for i = 0..7; bits 31:8 := 0, and a 32-bit write zeroes 63:32.
            Shape `rg`: the GPR is preloaded with DEST's 64 bits and read back whole, so a kept high bit is visible.
  MOVNTQ    m64 := SRC (%mm0). Shape `mr`: the m64 is preloaded with DEST, and the probe reads it back after an SFENCE.
Set C draws its RANDOM rows from `random.Random(411000 + k)` and keeps sets A and B byte for byte.
SET D (D412, `--set-d`): pshufb and palignr at %mm, each its own 64-bit rule (neither is the XMM rule on zero-extended
operands, D412 §1).
  PSHUFB    byte i := 0 if bit 7 of SRC.b[i] is set, else DEST's ORIGINAL byte (SRC.b[i] AND 7).
  PALIGNR   the 128-bit DEST:SRC (DEST high) shifted right by imm8 bytes, low 64 kept; 0 when imm8 >= 16. One imm8 per row:
            0, 3, 8, 13, 16, 0xFF (each class), then random in 0..23; dispatched by a generated switch, as pshufw's is.
Set D draws from `random.Random(412000 + k)` and keeps sets A, B and C byte for byte.
SET E (D414, `--set-e`): D411 §1's part C at %mm, the three MMX forms riding D414's XMM batch.
  PMINUB    byte i := the UNSIGNED minimum of DEST.b[i] and SRC.b[i].
  PMAXUB    byte i := the UNSIGNED maximum.
  PSIGNW    word i := -DEST.w[i] if SRC.w[i] < 0 (signed; two's complement, so 8000H stays 8000H), 0 if SRC.w[i] = 0,
            DEST.w[i] if SRC.w[i] > 0 (SSSE3).
Set E draws from `random.Random(414000 + k)` and keeps sets A to D byte for byte.
SET F (D415, `--set-f`): D411 §1's part D at %mm, the two word moves between an MMX register and a GPR or m16.
  PINSRW    word SEL of DEST (%mm0) := SRC[15:0], SEL = imm8[1:0]; the other words kept. Shapes `gr` (SRC a GPR, its
            bits 63:16 junk the rule must not read) and `rm` (SRC the m16 at [RBX], the low word of the row's SRC).
  PEXTRW    r32 := word SEL of SRC (%mm1), SEL = imm8[1:0], zero-extended; a 32-bit write zeroes 63:32. Shape `rg`:
            the GPR is preloaded with the row's DEST and read back WHOLE, so a merge (bits 63:16 kept) is visible.
  Each row carries its own imm8 (fixed 0, 1, 2, 3, 4, 7, 0xFF, then random bytes), dispatched by a generated switch;
  the values with bit 2 set reach the arm whose select is one bit too wide.
Set F draws from `random.Random(415000 + k)` and keeps sets A to E byte for byte.

THE ROW POPULATION, per mnemonic (the same pairs at both shapes, register `rr` and memory `rm`): 8 EDGE rows (lane i of
DEST and SRC from an edge set, SRC rotated by the row number), 4 UNIFORM rows at the extremes, and 6 RANDOM rows from
`random.Random(407000 + k)`. PSHUFW takes its SRC from the same population and one imm8 per row: four fixed
patterns 0x1B (reverse), 0x00 (broadcast word 0), 0xFF (broadcast word 3), 0xE4 (identity), then random bytes.
CONTROL: PADDW at %mm, a differential form (D404 d1) whose rule here must agree with the processor, or the probe refuses.

Usage: mk_mmxsil_rows.py [--set-b | --set-c | --set-d | --set-e | --set-f] [--plant | --summary | --reach]   writes C rows on stdout.
  --set-b    D408's five (set B) instead of D407's four; the plant then flips bit 63 of one PAVGW expectation
  --set-c    D411's three (set C); the plant then flips bit 63 of one PABSW expectation
  --set-d    D412's two (set D); the plant then flips bit 63 of one PSHUFB expectation
  --set-e    D414's three (set E); the plant then flips bit 63 of one PMINUB expectation
  --set-f    D415's two (set F); the plant then flips bit 63 of one PINSRW expectation
  --plant    flips bit 63 of ONE expectation: exactly that row must disagree (the probe exits 1)
  --summary  prints the per-form row counts, not C
  --reach    prints, per mnemonic, how many rows each named WRONG rule disagrees on (0 would be a vacuous row set)
"""
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
import portable as P  # noqa: E402

M64 = (1 << 64) - 1
MNEMONICS = ["pmaxsw", "psadbw", "pavgb", "pshufw"]
MNEMONICS_B = ["pminsw", "pavgw", "pmulhrsw", "pmaddubsw", "pmulhuw"]
MNEMONICS_C = ["pabsw", "pmovmskb", "movntq"]
MNEMONICS_D = ["pshufb", "palignr"]
MNEMONICS_E = ["pminub", "pmaxub", "psignw"]
MNEMONICS_F = ["pinsrw", "pextrw"]
INSRW_FIXED = [0x00, 0x01, 0x02, 0x03, 0x04, 0x07, 0xFF]
SHAPES_F = {"pinsrw": ("gr", "rm"), "pextrw": ("rg",), "paddw": ("rr", "rm")}
ALIGNR_FIXED = [0x00, 0x03, 0x08, 0x0D, 0x10, 0xFF]
# D411: each set-C form's row shapes (the control keeps rr and rm).
SHAPES_C = {"pabsw": ("rr", "rm"), "pmovmskb": ("rg",), "movntq": ("mr",), "paddw": ("rr", "rm")}
# The OPERAND lane width the row population is drawn at. pmaddubsw multiplies bytes, so its edges are bytes.
WIDTH = {"pmaxsw": 16, "psadbw": 8, "pavgb": 8, "pshufw": 16, "paddw": 16,
         "pminsw": 16, "pavgw": 16, "pmulhrsw": 16, "pmaddubsw": 8, "pmulhuw": 16,
         "pabsw": 16, "pmovmskb": 8, "movntq": 16, "pshufb": 8, "palignr": 8,
         "pminub": 8, "pmaxub": 8, "psignw": 16, "pinsrw": 16, "pextrw": 16}
SEED = {False: 407000, True: 408000, "c": 411000, "d": 412000, "e": 414000, "f": 415000}
PLANT_MN = {False: "pavgb", True: "pavgw", "c": "pabsw", "d": "pshufb", "e": "pminub", "f": "pinsrw"}
EDGES = {
    16: [0x0000, 0x0001, 0xFFFF, 0x7FFF, 0x8000, 0x8001, 0x4000, 0x00FF],
    8: [0x00, 0x01, 0xFF, 0x7F, 0x80, 0x81, 0x40, 0xFE],
}
UNIFORM = {
    16: [(0x8000, 0x8000), (0x7FFF, 0x7FFF), (0x8000, 0x7FFF), (0xFFFF, 0x0001)],
    8: [(0xFF, 0x7F), (0xFF, 0x80), (0x00, 0xFF), (0x7F, 0xFF)],
}
SHUF_FIXED = [0x1B, 0x00, 0xFF, 0xE4]


def lanes(v, w):
    return [(v >> (i * w)) & ((1 << w) - 1) for i in range(64 // w)]


def join(ls, w):
    r = 0
    for i, x in enumerate(ls):
        r |= (x & ((1 << w) - 1)) << (i * w)
    return r


def sx(x, w):
    return x - (1 << w) if x >> (w - 1) & 1 else x


def rule(mn, a, b, imm=0):
    """The SDM rule at 64 bits: DEST a, SRC b (64-bit ints), imm8 for pshufw -> the new DEST."""
    if mn == "pmaxsw":
        return join([p if sx(p, 16) > sx(q, 16) else q for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)
    if mn == "psadbw":
        return sum(abs(p - q) for p, q in zip(lanes(a, 8), lanes(b, 8)))
    if mn == "pavgb":
        return join([(p + q + 1) >> 1 for p, q in zip(lanes(a, 8), lanes(b, 8))], 8)
    if mn == "pshufw":
        s = lanes(b, 16)
        return join([s[(imm >> (2 * i)) & 3] for i in range(4)], 16)
    if mn == "paddw":
        return join([p + q for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)
    if mn == "pminsw":
        return join([p if sx(p, 16) < sx(q, 16) else q for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)
    if mn == "pavgw":
        return join([(p + q + 1) >> 1 for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)
    if mn == "pmulhrsw":
        return join([(((sx(p, 16) * sx(q, 16)) >> 14) + 1) >> 1 for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)
    if mn == "pmaddubsw":
        d, s = lanes(a, 8), lanes(b, 8)
        return join([max(-32768, min(32767, d[2 * i + 1] * sx(s[2 * i + 1], 8) + d[2 * i] * sx(s[2 * i], 8)))
                     for i in range(4)], 16)
    if mn == "pmulhuw":
        return join([(p * q) >> 16 for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)
    if mn == "pabsw":
        return join([abs(sx(q, 16)) for q in lanes(b, 16)], 16)
    if mn == "pmovmskb":
        return sum(((b >> (8 * i + 7)) & 1) << i for i in range(8))
    if mn == "movntq":
        return b
    if mn == "pshufb":
        d = lanes(a, 8)
        return join([0 if c & 0x80 else d[c & 7] for c in lanes(b, 8)], 8)
    if mn == "palignr":
        return 0 if imm >= 16 else (((a << 64) | b) >> (8 * imm)) & M64
    if mn == "pminub":
        return join([min(p, q) for p, q in zip(lanes(a, 8), lanes(b, 8))], 8)
    if mn == "pmaxub":
        return join([max(p, q) for p, q in zip(lanes(a, 8), lanes(b, 8))], 8)
    if mn == "psignw":
        return _psign(a, b, 16)
    if mn == "pinsrw":
        sel = imm & 3
        return (a & ~(0xFFFF << (16 * sel)) & M64) | ((b & 0xFFFF) << (16 * sel))
    if mn == "pextrw":
        return (b >> (16 * (imm & 3))) & 0xFFFF
    raise KeyError(mn)


def _psign(a, b, w, zero_keeps=False, saturate=False):
    out = []
    for d, s in zip(lanes(a, w), lanes(b, w)):
        if sx(s, w) < 0:
            n = -sx(d, w)
            out.append(min(n, (1 << (w - 1)) - 1) if saturate else n)
        elif s == 0:
            out.append(d if zero_keeps else 0)
        else:
            out.append(d)
    return join(out, w)


# The WRONG rules D407 §3 prediction 2 names; --reach shows each disagrees on at least one row of its mnemonic.
WRONG = {
    "pmaxsw": ("UNSIGNED maximum", lambda a, b, i: join([max(p, q) for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
    "pavgb": ("rounding DOWN", lambda a, b, i: join([(p + q) >> 1 for p, q in zip(lanes(a, 8), lanes(b, 8))], 8)),
    "psadbw": ("bits 63:16 kept from DEST", lambda a, b, i: (a & ~0xFFFF & M64) | rule("psadbw", a, b)),
    "pshufw": ("field order reversed", lambda a, b, i: join([lanes(b, 16)[(i >> (2 * (3 - j))) & 3] for j in range(4)], 16)),
}
# D408 §3 prediction 2's wrong rules for set B, (a)-(f).
def _maddubs(a, b, dsigned, ssigned, sat):
    d, s = lanes(a, 8), lanes(b, 8)
    f = (lambda x: sx(x, 8))
    out = []
    for i in range(4):
        v = sum((f(d[j]) if dsigned else d[j]) * (f(s[j]) if ssigned else s[j]) for j in (2 * i, 2 * i + 1))
        out.append(max(-32768, min(32767, v)) if sat else v)
    return join(out, 16)


WRONG_B = [
    ("pminsw", "UNSIGNED minimum", lambda a, b, i: join([min(p, q) for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
    ("pavgw", "rounding DOWN", lambda a, b, i: join([(p + q) >> 1 for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
    ("pmulhrsw", "truncating, (x*y) >> 15", lambda a, b, i: join([(sx(p, 16) * sx(q, 16)) >> 15
                                                               for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
    ("pmaddubsw", "roles swapped (DEST signed, SRC unsigned)", lambda a, b, i: _maddubs(a, b, True, False, True)),
    ("pmaddubsw", "wrapping instead of saturating", lambda a, b, i: _maddubs(a, b, False, True, False)),
    ("pmulhuw", "SIGNED (pmulhw's rule)", lambda a, b, i: join([(sx(p, 16) * sx(q, 16)) >> 16
                                                             for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
]
# D411 §3 prediction 4's wrong rules for set C, (a)-(d); (e), the touch, is read by mmx87_probe, not by these rows.
WRONG_C = [
    ("pabsw", "saturating at 7FFFH (a signed result)", lambda a, b, i: join([min(abs(sx(q, 16)), 0x7FFF)
                                                                            for q in lanes(b, 16)], 16)),
    ("pmovmskb", "each byte's LOW bit", lambda a, b, i: sum(((b >> (8 * j)) & 1) << j for j in range(8))),
    ("pmovmskb", "the GPR's bits 63:8 kept", lambda a, b, i: (a & ~0xFF & M64) | rule("pmovmskb", a, b)),
    ("movntq", "the store dropped (the m64 keeps DEST)", lambda a, b, i: a),
]
# D412 §2 prediction 2's wrong rules for set D, (a)-(e).
def _shufb_xmm(a, b):
    d = lanes(a, 8) + [0] * 8
    return join([0 if c & 0x80 else d[c & 15] for c in lanes(b, 8)], 8)
WRONG_D = [
    ("pshufb", "the XMM rule on zero-extended operands (4-bit index)", lambda a, b, i: _shufb_xmm(a, b)),
    ("pshufb", "bit 7 ignored (no zeroing)", lambda a, b, i: join([lanes(a, 8)[c & 7] for c in lanes(b, 8)], 8)),
    ("palignr", "the XMM rule on zero-extended operands", lambda a, b, i: 0 if i >= 32 else (((a << 128) | b) >> (8 * i)) & M64),
    ("palignr", "SRC high and DEST low", lambda a, b, i: 0 if i >= 16 else (((b << 64) | a) >> (8 * i)) & M64),
    ("palignr", "imm8 taken mod 16 (no zeroing)", lambda a, b, i: (((a << 64) | b) >> (8 * (i % 16))) & M64),
    ("palignr", "zero from imm8 = 15 on (D709)", lambda a, b, i: 0 if i >= 15 else rule("palignr", a, b, i)),
]
# D414 §3 prediction 3's arms that apply at %mm: (a)-(c) for the two min/max forms, (d)-(f) for psignw.
def _mm8(a, b, f):
    return join([f(p, q) for p, q in zip(lanes(a, 8), lanes(b, 8))], 8)
WRONG_E = [
    ("pminub", "(a) SIGNED minimum", lambda a, b, i: _mm8(a, b, lambda p, q: p if sx(p, 8) < sx(q, 8) else q)),
    ("pminub", "(b) the maximum", lambda a, b, i: rule("pmaxub", a, b)),
    ("pminub", "(c) word lanes", lambda a, b, i: join([min(p, q) for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
    ("pmaxub", "(a) SIGNED maximum", lambda a, b, i: _mm8(a, b, lambda p, q: p if sx(p, 8) > sx(q, 8) else q)),
    ("pmaxub", "(b) the minimum", lambda a, b, i: rule("pminub", a, b)),
    ("pmaxub", "(c) word lanes", lambda a, b, i: join([max(p, q) for p, q in zip(lanes(a, 16), lanes(b, 16))], 16)),
    ("psignw", "(d) SRC = 0 keeps DEST", lambda a, b, i: _psign(a, b, 16, zero_keeps=True)),
    ("psignw", "(e) a saturating negation", lambda a, b, i: _psign(a, b, 16, saturate=True)),
    ("psignw", "(f) the roles swapped", lambda a, b, i: _psign(b, a, 16)),
]
# D415 §3 prediction 3's arms that apply at %mm: (a) the select one bit too wide, (b) the GPR merged, (d) the insert
# zeroing the other words. (f), the touch, is read by mmx87_probe, not by these rows.
def _insrw_wide(a, b, i):
    sel = i & 7
    return a if sel >= 4 else rule("pinsrw", a, b, sel)
WRONG_F = [
    ("pinsrw", "(a) SEL = imm8[2:0] (a word >= 4 writes nothing)", _insrw_wide),
    ("pinsrw", "(d) the other words zeroed", lambda a, b, i: rule("pinsrw", 0, b, i)),
    ("pextrw", "(a) SEL = imm8[2:0] (a word >= 4 reads zero)", lambda a, b, i: 0 if (i & 7) >= 4 else rule("pextrw", a, b, i)),
    ("pextrw", "(b) the GPR's bits 63:16 kept", lambda a, b, i: (a & ~0xFFFF & M64) | rule("pextrw", a, b, i)),
]
WRONG_PSHUFW_DWORD = ("pshufd's dword lanes, low 64 kept",
                      lambda a, b, i: join([lanes(b, 32)[(i >> (2 * j)) & 3] if ((i >> (2 * j)) & 3) < 2 else 0
                                            for j in range(2)], 32))


def pairs(mn, k, set_b=False):
    w = WIDTH[mn]
    out = []
    e = EDGES[w]
    n = 64 // w
    for r in range(8):
        a = join([e[(i) % 8] for i in range(n)], w)
        b = join([e[(i + r) % 8] for i in range(n)], w)
        out.append(("edge%d" % r, a, b))
    for j, (x, y) in enumerate(UNIFORM[w]):
        out.append(("uni%d" % j, join([x] * n, w), join([y] * n, w)))
    rnd = random.Random(SEED[set_b] + k)
    for j in range(6):
        out.append(("rnd%d" % j, rnd.getrandbits(64), rnd.getrandbits(64)))
    return out


def rows(set_b=False):
    """(form, mnemonic, shape, dest, src, imm, expected) for every row, the control's last."""
    out = []
    if set_b == "f":
        for k, mn in enumerate(MNEMONICS_F + ["paddw"]):
            rnd_imm = random.Random(415900 + k)
            for idx, (tag, a, b) in enumerate(pairs(mn, k, "f")):
                imm = ((INSRW_FIXED[idx] if idx < len(INSRW_FIXED) else rnd_imm.getrandbits(8))
                       if mn != "paddw" else 0)
                for shape in SHAPES_F[mn]:
                    # rm: the m16 is the low word of SRC; the rule reads only that word, so a and b stand as drawn.
                    out.append((mn + "_" + shape + "_" + tag, mn, shape, a, b, imm, rule(mn, a, b, imm)))
        return out
    if set_b == "e":
        for k, mn in enumerate(MNEMONICS_E + ["paddw"]):
            for tag, a, b in pairs(mn, k, "e"):
                for shape in ("rr", "rm"):
                    out.append((mn + "_" + shape + "_" + tag, mn, shape, a, b, 0, rule(mn, a, b)))
        return out
    if set_b == "d":
        for k, mn in enumerate(MNEMONICS_D + ["paddw"]):
            rnd_imm = random.Random(412900 + k)
            for idx, (tag, a, b) in enumerate(pairs(mn, k, "d")):
                imm = ((ALIGNR_FIXED[idx] if idx < len(ALIGNR_FIXED) else rnd_imm.randrange(0, 24))
                       if mn == "palignr" else 0)
                for shape in ("rr", "rm"):
                    out.append((mn + "_" + shape + "_" + tag, mn, shape, a, b, imm, rule(mn, a, b, imm)))
            if mn == "palignr":     # D709: imm8 = 15, the last count that leaves a byte of DEST (that byte not 0). No older row had it (D708, site 111).
                rnd = random.Random("near_palignr")
                a, b = rnd.getrandbits(56) | rnd.randrange(1, 256) << 56, rnd.getrandbits(64)
                for shape in ("rr", "rm"):
                    out.append((mn + "_" + shape + "_near", mn, shape, a, b, 15, rule(mn, a, b, 15)))
        return out
    if set_b == "c":
        for k, mn in enumerate(MNEMONICS_C + ["paddw"]):
            for tag, a, b in pairs(mn, k, "c"):
                for shape in SHAPES_C[mn]:
                    out.append((mn + "_" + shape + "_" + tag, mn, shape, a, b, 0, rule(mn, a, b)))
        return out
    for k, mn in enumerate((MNEMONICS_B if set_b else MNEMONICS) + ["paddw"]):
        rnd_imm = random.Random(407900 + k)
        for idx, (tag, a, b) in enumerate(pairs(mn, k, set_b)):
            imm = (SHUF_FIXED[idx] if idx < len(SHUF_FIXED) else rnd_imm.getrandbits(8)) if mn == "pshufw" else 0
            for shape in ("rr", "rm"):
                out.append((mn + "_" + shape + "_" + tag, mn, shape, a, b, imm, rule(mn, a, b, imm)))
    return out


def main(argv):
    P.strict_flags(__file__, argv)
    if sum(f in argv for f in ("--set-b", "--set-c", "--set-d", "--set-e", "--set-f")) > 1:
        print("⛔ --set-b, --set-c, --set-d, --set-e and --set-f name different sets; choose one")
        return 2
    set_b = ("f" if "--set-f" in argv else "e" if "--set-e" in argv else "d" if "--set-d" in argv else "c" if "--set-c" in argv
             else "--set-b" in argv)
    mns = (MNEMONICS_F if set_b == "f" else MNEMONICS_E if set_b == "e" else MNEMONICS_D if set_b == "d" else MNEMONICS_C if set_b == "c" else MNEMONICS_B if set_b else MNEMONICS)
    rs = rows(set_b)
    if "--summary" in argv:
        from collections import Counter
        c = Counter((r[1], r[2]) for r in rs)
        for (mn, sh), n in sorted(c.items()):
            print(f"{mn:8s} {sh}  {n}")
        print(f"total {len(rs)} rows ({sum(1 for r in rs if r[1] != 'paddw')} probed + "
              f"{sum(1 for r in rs if r[1] == 'paddw')} control)")
        return 0
    if "--reach" in argv:
        bad = 0
        checks = ([(mn, (name, f)) for mn, name, f in WRONG_F] if set_b == "f"
                  else [(mn, (name, f)) for mn, name, f in WRONG_E] if set_b == "e"
                  else [(mn, (name, f)) for mn, name, f in WRONG_D] if set_b == "d"
                  else [(mn, (name, f)) for mn, name, f in WRONG_C] if set_b == "c"
                  else [(mn, (name, f)) for mn, name, f in WRONG_B] if set_b
                  else [(mn, WRONG[mn]) for mn in MNEMONICS] + [("pshufw", WRONG_PSHUFW_DWORD)])
        missing = [mn for mn in mns if not any(c[0] == mn for c in checks)]
        if missing:
            print("reach: FAIL (no wrong rule for " + " ".join(missing) + ")")
            return 1
        for mn, (name, f) in checks:
            hit = sum(1 for r in rs if r[1] == mn and f(r[3], r[4], r[5]) & M64 != r[6])
            tot = sum(1 for r in rs if r[1] == mn)
            wm, wn = (9, 42) if set_b else (7, 36)
            print(f"  {'✔' if hit else '⛔'} {mn:{wm}s} {name:{wn}s} disagrees on {hit} of {tot} rows")
            bad += hit == 0
        print("reach: " + ("PASS" if not bad else f"FAIL ({bad} vacuous)"))
        return 1 if bad else 0
    plant = "--plant" in argv
    flags = ({"f": " --set-f", "e": " --set-e", "d": " --set-d", "c": " --set-c"}.get(set_b, " --set-b" if set_b else "")) + (" --plant" if plant else "")
    print("/* GENERATED by hwprobe/mk_mmxsil_rows.py%s. Do not edit by hand. */" % flags)
    print("typedef struct { const char *form; int op; int mem; unsigned long long dest, src; int imm; "
          "unsigned long long want; } row_t;")
    print("enum { " + ", ".join("OP_" + m.upper() for m in mns + ["paddw"]) + " };")
    if set_b == "f":
        print("#define MMXSIL_SET_F 1")
    elif set_b == "e":
        print("#define MMXSIL_SET_E 1")
    elif set_b == "d":
        print("#define MMXSIL_SET_D 1")
    elif set_b == "c":
        print("#define MMXSIL_SET_C 1")
    elif set_b:
        print("#define MMXSIL_SET_B 1")
    print("static const row_t ROWS[] = {")
    planted = False
    for form, mn, shape, a, b, imm, want in rs:
        if plant and not planted and mn == PLANT_MN[set_b]:
            want ^= 1 << 63
            planted = True
        print(f'  {{"{form}", OP_{mn.upper()}, {1 if shape in ("rm", "mr") else 0}, 0x{a:016x}ULL, 0x{b:016x}ULL, '
              f'0x{imm:02x}, 0x{want:016x}ULL}},')
    print("};")
    print("#define N_ROWS (sizeof ROWS / sizeof ROWS[0])")
    if set_b == "f":
        # pinsrw's and pextrw's imm8 are assembly-time immediates, dispatched like pshufw's and palignr's.
        ins = sorted({r[5] for r in rs if r[1] == "pinsrw"})
        ext = sorted({r[5] for r in rs if r[1] == "pextrw"})
        print("static int run_pinsrw(int mem, unsigned long long dest, unsigned long long src, int imm, unsigned long long *out) {")
        print("  unsigned long long r = dest;")
        print("  switch (imm) {")
        for i in ins:
            print(f'  case 0x{i:02x}: if (mem) __asm__ volatile("movq %0, %%mm0\\n\\tpinsrw $0x{i:02x}, %1, %%mm0\\n\\tmovq %%mm0, %0\\n\\temms" '
                  f': "+m"(r) : "m"(*(const unsigned short *)&src) : "mm0"); else __asm__ volatile("movq %0, %%mm0\\n\\tpinsrw $0x{i:02x}, %k1, %%mm0\\n\\t'
                  f'movq %%mm0, %0\\n\\temms" : "+m"(r) : "r"(src) : "mm0"); break;')
        print("  default: return 0;")
        print("  }")
        print("  *out = r; return 1;")
        print("}")
        print("static int run_pextrw(unsigned long long g, unsigned long long src, int imm, unsigned long long *out) {")
        print("  unsigned long long r = g;")
        print("  switch (imm) {")
        for i in ext:
            print(f'  case 0x{i:02x}: __asm__ volatile("movq %1, %%mm1\\n\\tpextrw $0x{i:02x}, %%mm1, %k0\\n\\temms" : "+r"(r) : "m"(src) : "mm1"); break;')
        print("  default: return 0;")
        print("  }")
        print("  *out = r; return 1;")
        print("}")
        return 0
    if set_b == "d":
        # palignr's imm8 is an assembly-time immediate too, so it is dispatched like pshufw's (DEST is read: %mm0 = dest).
        imms = sorted({r[5] for r in rs if r[1] == "palignr"})
        print("static int run_palignr(int mem, unsigned long long dest, unsigned long long src, int imm, unsigned long long *out) {")
        print("  unsigned long long r = dest;")
        print("  switch (imm) {")
        for i in imms:
            print(f'  case 0x{i:02x}: if (mem) __asm__ volatile("movq %0, %%mm0\\n\\tpalignr $0x{i:02x}, %1, %%mm0\\n\\tmovq %%mm0, %0\\n\\temms" '
                  f': "+m"(r) : "m"(src) : "mm0"); else __asm__ volatile("movq %0, %%mm0\\n\\tmovq %1, %%mm1\\n\\tpalignr $0x{i:02x}, %%mm1, %%mm0\\n\\t'
                  f'movq %%mm0, %0\\n\\temms" : "+m"(r) : "m"(src) : "mm0", "mm1"); break;')
        print("  default: return 0;")
        print("  }")
        print("  *out = r; return 1;")
        print("}")
        return 0
    if set_b:
        return 0
    # pshufw's imm8 is an assembly-time immediate, so the selectors the rows use are dispatched by a generated switch.
    imms = sorted({r[5] for r in rs if r[1] == "pshufw"})
    print("static int run_pshufw(int mem, unsigned long long src, int imm, unsigned long long *out) {")
    print("  unsigned long long r = 0;")
    print("  switch (imm) {")
    for i in imms:
        print(f'  case 0x{i:02x}: if (mem) __asm__ volatile("pshufw $0x{i:02x}, %1, %%mm0\\n\\tmovq %%mm0, %0\\n\\temms" '
              f': "=m"(r) : "m"(src) : "mm0"); else __asm__ volatile("movq %1, %%mm1\\n\\tpshufw $0x{i:02x}, %%mm1, %%mm0\\n\\t'
              f'movq %%mm0, %0\\n\\temms" : "=m"(r) : "m"(src) : "mm0", "mm1"); break;')
    print("  default: return 0;")
    print("  }")
    print("  *out = r; return 1;")
    print("}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
