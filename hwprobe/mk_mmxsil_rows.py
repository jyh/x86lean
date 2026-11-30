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

THE ROW POPULATION, per mnemonic (the same pairs at both shapes, register `rr` and memory `rm`): 8 EDGE rows (lane i of
DEST and SRC from an edge set, SRC rotated by the row number), 4 UNIFORM rows at the extremes, and 6 RANDOM rows from
`random.Random(407000 + k)`. PSHUFW takes its SRC from the same population and one imm8 per row: four fixed
patterns 0x1B (reverse), 0x00 (broadcast word 0), 0xFF (broadcast word 3), 0xE4 (identity), then random bytes.
CONTROL: PADDW at %mm, a differential form (D404 d1) whose rule here must agree with the processor, or the probe refuses.

Usage: mk_mmxsil_rows.py [--set-b | --set-c] [--plant | --summary | --reach]   writes C rows on stdout.
  --set-b    D408's five (set B) instead of D407's four; the plant then flips bit 63 of one PAVGW expectation
  --set-c    D411's three (set C); the plant then flips bit 63 of one PABSW expectation
  --set-d    D412's two (set D); the plant then flips bit 63 of one PSHUFB expectation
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
ALIGNR_FIXED = [0x00, 0x03, 0x08, 0x0D, 0x10, 0xFF]
# D411: each set-C form's row shapes (the control keeps rr and rm).
SHAPES_C = {"pabsw": ("rr", "rm"), "pmovmskb": ("rg",), "movntq": ("mr",), "paddw": ("rr", "rm")}
# The OPERAND lane width the row population is drawn at. pmaddubsw multiplies bytes, so its edges are bytes.
WIDTH = {"pmaxsw": 16, "psadbw": 8, "pavgb": 8, "pshufw": 16, "paddw": 16,
         "pminsw": 16, "pavgw": 16, "pmulhrsw": 16, "pmaddubsw": 8, "pmulhuw": 16,
         "pabsw": 16, "pmovmskb": 8, "movntq": 16, "pshufb": 8, "palignr": 8}
SEED = {False: 407000, True: 408000, "c": 411000, "d": 412000}
PLANT_MN = {False: "pavgb", True: "pavgw", "c": "pabsw", "d": "pshufb"}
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
    raise KeyError(mn)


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
    if set_b == "d":
        for k, mn in enumerate(MNEMONICS_D + ["paddw"]):
            rnd_imm = random.Random(412900 + k)
            for idx, (tag, a, b) in enumerate(pairs(mn, k, "d")):
                imm = ((ALIGNR_FIXED[idx] if idx < len(ALIGNR_FIXED) else rnd_imm.randrange(0, 24))
                       if mn == "palignr" else 0)
                for shape in ("rr", "rm"):
                    out.append((mn + "_" + shape + "_" + tag, mn, shape, a, b, imm, rule(mn, a, b, imm)))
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
    if sum(f in argv for f in ("--set-b", "--set-c", "--set-d")) > 1:
        print("⛔ --set-b, --set-c and --set-d name different sets; choose one")
        return 2
    set_b = "d" if "--set-d" in argv else "c" if "--set-c" in argv else "--set-b" in argv
    mns = (MNEMONICS_D if set_b == "d" else MNEMONICS_C if set_b == "c" else MNEMONICS_B if set_b else MNEMONICS)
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
        checks = ([(mn, (name, f)) for mn, name, f in WRONG_D] if set_b == "d"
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
    flags = ({"d": " --set-d", "c": " --set-c"}.get(set_b, " --set-b" if set_b else "")) + (" --plant" if plant else "")
    print("/* GENERATED by hwprobe/mk_mmxsil_rows.py%s. Do not edit by hand. */" % flags)
    print("typedef struct { const char *form; int op; int mem; unsigned long long dest, src; int imm; "
          "unsigned long long want; } row_t;")
    print("enum { " + ", ".join("OP_" + m.upper() for m in mns + ["paddw"]) + " };")
    if set_b == "d":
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
