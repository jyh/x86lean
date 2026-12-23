#!/usr/bin/env python3
"""hwprobe/mk_tiny_rows.py -- set CT (row 394, D628): underflow at a TINY result, with MXCSR.UM clear and set.

The question. With the underflow mask clear, a processor signals underflow on tininess alone (SDM 325462-093US Vol. 1 4.9.1.5 and 11.5.2.5): an EXACT
tiny result traps. The model gives UE only to an inexact one (D628), so its step computes. 28 rows, sealed on 2026-12-22 before any was run.

THE RULE. v is the exact result, p the precision, emin the least normal exponent. TINY: v rounded to p bits with an exponent that has no lower bound
is nonzero and below 2^emin ("after rounding"). UM clear: tiny traps (#XM), the destination unwritten. UM set: UE if tiny AND inexact, PE if inexact.
{sae} raises nothing, a masked-off element raises nothing, VREDUCEPS raises no underflow (Vol. 2C lists Invalid and Precision).
TWO DERIVATIONS, and a row where they differ refuses the file: `fractions` rounds rational numbers; `integers` works on bit fields and shifts.

WRONG RULES (PLANTS): each changes one clause; the rows that it must red are computed here and held against the count that the spec sealed.
SET CU (D663) asks the same of a DENORMAL operand beside a zero, or times one: 19 rows with a list of wrong rules of their own (CU, PLANTS_CU). `--cu` prints
its tiny_rows.h; tiny_probe.c is the same. DE is raised by a denormal operand, and it is masked in every row.
THE MODEL'S PINS (D658) are the same 28 answers: `--anchors` prints the block of Tests/AnchorsMxcsr.lean, `--check-anchors` holds the file to it.
Usage: mk_tiny_rows.py [--cu] [--selftest | --table | --anchors | --check-anchors]   (no argument: tiny_rows.h on stdout)"""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
import portable as P  # noqa: E402

FMT = {32: (24, -126, 127), 64: (53, -1022, 1023)}  # width: (p, emin, bias)
UE, PE, UM = 0x10, 0x20, 0x800
ONE32, ONE64 = 0x3F800000, 0x3FF0000000000000
# op: (AT&T text, bytes, width of the result, tier); tier 1 wants FMA3, tier 2 AVX512F and AVX512DQ
OPS = {
    "subss": ("subss %xmm1, %xmm0", "f30f5cc1", 32, 1),
    "addsd": ("addsd %xmm1, %xmm0", "f20f58c1", 64, 1),
    "mulss": ("mulss %xmm1, %xmm0", "f30f59c1", 32, 1),
    "divss": ("divss %xmm1, %xmm0", "f30f5ec1", 32, 1),
    "fma": ("vfmadd213ss %xmm2, %xmm1, %xmm0", "c4e271a9c2", 32, 1),
    "cvtsd2ss": ("cvtsd2ss %xmm1, %xmm0", "f20f5ac1", 32, 1),
    "vscalefss": ("vscalefss %xmm2, %xmm1, %xmm0", "62f275082dc2", 32, 2),
    "vreduceps": ("vreduceps $0, %zmm1, %zmm0", "62f37d4856c100", 32, 2),
    "vaddpd_k": ("vaddpd %zmm2, %zmm1, %zmm0{%k1}", "62f1f54958c2", 64, 2),
    "vmulps_sae": ("vmulps {rn-sae}, %zmm2, %zmm1, %zmm0", "62f1741859c2", 32, 2),
}
# (name, op, register 0 before, register 1, register 2, k1, MXCSR)
ROWS = []
for n, op, a, b, c in [("subss", "subss", 0x00800001, 0x00800000, 0), ("addsd", "addsd", 0x0010000000000000, 0x8010000000000001, 0),
                       ("mulss", "mulss", 0x1A000000, 0x1A800000, 0), ("divss", "divss", 0x00800000, 0x40000000, 0),
                       ("fma_z0", "fma", 0x1A000000, 0x1A800000, 0), ("fma_znz", "fma", ONE32, 0x00800000, 0x80800001),
                       ("cvtsd2ss", "cvtsd2ss", ONE32, 0x36A0000000000000, 0), ("vscalefss", "vscalefss", ONE32, ONE32, 0xC2FE0000)]:
    ROWS += [(f"h1_{n}_um0", op, a, b, c, 0, 0x1780), (f"h1_{n}_um1", op, a, b, c, 0, 0x1F80)]
ROWS += [
    ("h2a_unbounded_tiny_rn_um0", "mulss", 0x3F7FFFFF, 0x00800000, 0, 0, 0x1780),
    ("h2a_unbounded_tiny_rn_um1", "mulss", 0x3F7FFFFF, 0x00800000, 0, 0, 0x1F80),
    ("h2b_before_only_rn_um0", "mulss", 0x20800001, 0x1F7FFFFE, 0, 0, 0x1780),
    ("h2b_before_only_ru_um0", "mulss", 0x20800001, 0x1F7FFFFE, 0, 0, 0x5780),
    ("h2b_before_only_rd_um0", "mulss", 0x20800001, 0x1F7FFFFE, 0, 0, 0x3780),
    ("h2c_cvt_before_rn_um0", "cvtsd2ss", ONE32, 0x380FFFFFFFFFFFFF, 0, 0, 0x1780),
    ("h3_vreduceps_subnormal_um0", "vreduceps", ONE32, 0x00000001, 0, 0, 0x1780),
    ("h4_vaddpd_k_off_um0", "vaddpd_k", ONE64, 0x0010000000000000, 0x8010000000000001, 0, 0x1780),
    ("h4_vaddpd_k_on_um0", "vaddpd_k", ONE64, 0x0010000000000000, 0x8010000000000001, 1, 0x1780),
    ("h4_vmulps_rnsae_um0", "vmulps_sae", ONE32, 0x1A000000, 0x1A800000, 0, 0x1780),
    ("h5_normal_exact_um0", "mulss", 0x00800000, ONE32, 0, 0, 0x1780),
    ("h5_inexact_tiny_um0", "mulss", 0x1AC00000, 0x1A000000, 0, 0, 0x1780),
]
# set CU. d1 to d6: the exits of the model's `faddsub` and `ffma` that hand a denormal through and never round (reader-gemini at 0f69e9b2, MED-1);
# d7 and d8: a denormal through the rounding; g1 to g3: no tiny result, so no trap, with a zero beside a normal and with a denormal operand
CU = []
for n, op, a, b, c in [("d1_subss_den_zero", "subss", 0x00000001, 0, 0), ("d2_subss_zero_den", "subss", 0, 0x00000001, 0),
                       ("d3_addsd_den_zero", "addsd", 0x000FFFFFFFFFFFFF, 0, 0), ("d4_addsd_zero_den", "addsd", 0, 0x8000000000000001, 0),
                       ("d5_fma_zero_a_den", "fma", 0, ONE32, 0x00000001), ("d6_fma_zero_b_den", "fma", ONE32, 0, 0x807FFFFF),
                       ("d7_mulss_den_one", "mulss", 0x00000001, ONE32, 0), ("d8_fma_den_zero_c", "fma", 0x00000003, ONE32, 0)]:
    CU += [(f"{n}_um0", op, a, b, c, 0, 0x1780), (f"{n}_um1", op, a, b, c, 0, 0x1F80)]
CU += [("g1_subss_zero_least_normal_um0", "subss", 0, 0x00800000, 0, 0, 0x1780), ("g2_fma_zero_den_normal_um0", "fma", 0, 0x00000001, 0x00800000, 0, 0x1780),
       ("g3_subss_least_normal_zero_um0", "subss", 0x00800000, 0, 0, 0, 0x1780)]  # the exit x - 0 with a normal x (reader-gemini at d76c8b75, MED-1)
PLANTS_CU = {"zero-operand-computes": 6, "no-exact-tiny-xm": 8, "no-de": 9, "any-denormal-traps": 1, "masked-sets-ue": 8}
DE = 0x02
READS = {"subss": "ab", "addsd": "ab", "mulss": "ab", "divss": "ab", "fma": "abc", "cvtsd2ss": "b", "vscalefss": "bc", "vaddpd_k": "bc"}  # VREDUCEPS lists no Denormal
# plant: how many rows the sealed spec says that it must red
PLANTS = {"no-exact-tiny-xm": 9, "tiny-before-rounding": 3, "tiny-bounded-exp": 2, "masked-sets-ue": 8, "sae-still-faults": 1,
          "mask-still-faults": 1, "reduce-raises-u": 1}


# ---- derivation 1: rational numbers ----
def value(bits, w):
    p, emin, bias = FMT[w]
    e, f = bits >> (p - 1) & (2 * bias + 1), bits & ((1 << (p - 1)) - 1)
    assert e != 2 * bias + 1, "no infinity or NaN here"
    m = F(f, 1 << (p - 1)) + (1 if e else 0)
    return (-1 if bits >> (w - 1) else 1) * m * F(2) ** ((e or 1) - bias)


def near(v, q, rc):
    """v rounded to a multiple of q."""
    n = v / q
    lo = n.numerator // n.denominator
    d = n - lo
    if d == 0: return lo * q
    if rc == 1: return lo * q
    if rc == 2: return (lo + 1) * q
    if rc == 3: return (lo if v > 0 else lo + 1) * q
    return (lo + (d > F(1, 2) or (d == F(1, 2) and lo % 2 == 1))) * q


def exponent(v):
    v, e = abs(v), 0
    while v >= 2: v, e = v / 2, e + 1
    while v < 1: v, e = v * 2, e - 1
    return e


def by_fractions(op, a, b, c, rc):
    """(bits, inexact, tiny before, tiny after with no bound, tiny after with the bound)"""
    w = OPS[op][2]; p, emin, bias = FMT[w]
    x = {"subss": lambda: value(a, 32) - value(b, 32), "addsd": lambda: value(a, 64) + value(b, 64), "mulss": lambda: value(a, 32) * value(b, 32),
         "divss": lambda: value(a, 32) / value(b, 32), "fma": lambda: value(b, 32) * value(a, 32) + value(c, 32), "cvtsd2ss": lambda: value(b, 64),
         "vscalefss": lambda: value(b, 32) * F(2) ** (value(c, 32).numerator // value(c, 32).denominator),
         "vreduceps": lambda: value(b, 32) - near(value(b, 32), F(1), 0), "vaddpd_k": lambda: value(b, 64) + value(c, 64),
         "vmulps_sae": lambda: value(b, 32) * value(c, 32)}[op]()
    assert x != 0
    e = exponent(x)
    free = near(x, F(2) ** (e - p + 1), rc)
    r = near(x, F(2) ** (max(e, emin) - p + 1), rc)
    least = F(2) ** emin
    n = abs(r) / F(2) ** (emin - p + 1)
    if abs(r) < least: assert n.denominator == 1; mag = n.numerator
    else:
        k = exponent(r); f = (abs(r) / F(2) ** k - 1) * (1 << (p - 1)); assert f.denominator == 1; mag = ((k + bias) << (p - 1)) + f.numerator
    return ((x < 0) << (w - 1)) + mag, r != x, abs(x) < least, abs(free) < least, abs(r) < least


# ---- derivation 2: bit fields, shifts and one sticky bit ----
def parts(bits, w):
    p, emin, bias = FMT[w]
    s, e, f = bits >> (w - 1), bits >> (p - 1) & (2 * bias + 1), bits & ((1 << (p - 1)) - 1)
    return s, (f | (1 << (p - 1))) if e else f, (e if e else 1) - bias - (p - 1)


def add(x, y):
    e = min(x[2], y[2])
    m = (-1) ** x[0] * (x[1] << (x[2] - e)) + (-1) ** y[0] * (y[1] << (y[2] - e))
    return int(m < 0), abs(m), e


def mul(x, y): return x[0] ^ y[0], x[1] * y[1], x[2] + y[2]


def cut(s, m, e, lsb, rc, sticky):
    """m * 2^e (and a nonzero rest below, if sticky) as a multiple of 2^lsb: (multiple, inexact)"""
    k = lsb - e
    if k <= 0: assert not sticky; return m << -k, False
    q, rest = m >> k, m & ((1 << k) - 1)
    half = 1 << (k - 1)
    inexact = bool(rest) or sticky
    up = {0: rest > half or (rest == half and (sticky or q & 1)), 1: s and inexact, 2: (not s) and inexact, 3: False}[rc]
    return q + int(bool(up)), inexact


def by_integers(op, a, b, c, rc):
    w = OPS[op][2]; p, emin, bias = FMT[w]; sticky = False
    if op == "subss": x = add(parts(a, 32), parts(b ^ 0x80000000, 32))
    elif op == "addsd": x = add(parts(a, 64), parts(b, 64))
    elif op in ("mulss",): x = mul(parts(a, 32), parts(b, 32))
    elif op == "vmulps_sae": x = mul(parts(b, 32), parts(c, 32))
    elif op == "divss":
        n, d = parts(a, 32), parts(b, 32); q, rest = divmod(n[1] << 64, d[1]); sticky = rest != 0; x = (n[0] ^ d[0], q, n[2] - d[2] - 64)
    elif op == "fma": x = add(mul(parts(b, 32), parts(a, 32)), parts(c, 32))
    elif op == "cvtsd2ss": x = parts(b, 64)
    elif op == "vscalefss":
        s, m, e = parts(c, 32); k = m << e if e >= 0 else -((-m if s else m) >> -e) if s else m >> -e
        x = parts(b, 32); x = (x[0], x[1], x[2] + (-k if s else k))
    elif op == "vreduceps":
        s, m, e = parts(b, 32); q, _ = cut(s, m, e, 0, 0, False); x = add((s, m, e), (1 - s, q, 0))
    elif op == "vaddpd_k": x = add(parts(b, 64), parts(c, 64))
    s, m, e = x; assert m
    lead = m.bit_length() - 1 + e
    q, _ = cut(s, m, e, lead - p + 1, rc, sticky) if lead - p + 1 > e else (0, False)
    after = lead + (q == 1 << p)
    q, inexact = cut(s, m, e, max(lead, emin) - p + 1, rc, sticky)
    field = 0 if lead < emin else lead + bias - 1
    bits = (field << (p - 1)) + q  # a normal's leading 1, and a carry out of the fraction, land in the exponent by themselves
    return (s << (w - 1)) + bits, inexact, lead < emin, after < emin, bits < 1 << (p - 1)


def denormal(row):
    """Does the row's operation read a denormal operand? CVTSD2SS reads a binary64."""
    _, op, a, b, c, _, _ = row
    w = 64 if op == "cvtsd2ss" else OPS[op][2]; p, _, bias = FMT[w]
    return any(x >> (p - 1) & (2 * bias + 1) == 0 and x & ((1 << (p - 1)) - 1) for x in (dict(zip("abc", (a, b, c)))[n] for n in READS.get(op, "")))


# ---- the rule, and one clause of it changed ----
def want(row, derive=by_fractions, plant=None):
    """(trap, register 0's low element after, MXCSR after)"""
    _, op, a, b, c, k, mx = row
    if op == "vaddpd_k" and not k and plant != "mask-still-faults": return 0, a, mx
    rc = 0 if op == "vmulps_sae" else mx >> 13 & 3
    bits, inexact, before, after, bounded = derive(op, a, b, c, rc)
    tiny = before if plant == "tiny-before-rounding" else bounded if plant == "tiny-bounded-exp" else after
    if op == "vmulps_sae" and plant != "sae-still-faults": return 0, bits, mx
    if op == "vreduceps" and plant != "reduce-raises-u": return 0, bits, mx | (PE if inexact else 0)
    den = denormal(row)
    none = lambda x: x & ((1 << (OPS[op][2] - 1)) - 1) == 0  # a zero of either sign
    zero = op != "mulss" and (none(a) or none(b))  # the model's exits: an addend is zero, or an FMA's product is
    if plant == "any-denormal-traps" and den and not mx & UM: return 1, a, mx
    if not mx & UM and tiny and (inexact or plant != "no-exact-tiny-xm") and not (plant == "zero-operand-computes" and zero): return 1, a, mx
    ue = tiny and (inexact or plant == "masked-sets-ue") and bool(mx & UM)
    return 0, bits, mx | (UE if ue else 0) | (PE if inexact else 0) | (DE if den and plant != "no-de" else 0)


def build(rows=None, count=28):
    out = []
    for r in rows or ROWS:
        x, y = want(r), want(r, by_integers)
        if x != y: sys.exit(f"REFUSED {r[0]}: the two derivations differ: {x} {y}")
        out.append((r, x))
    assert len(out) == len({r[0] for r, _ in out}) == count
    return out


def reds(plant, rows):
    return [r[0] for r, w in rows if want(r, plant=plant) != w]


def blind(rows):
    """The rows that a NOP in the instruction's place would pass."""
    return [r[0] for r, w in rows if w == (0, r[2], r[6])]


def selftest():
    rows = build(); bad = 0
    def arm(name, ok):
        nonlocal bad
        bad += not ok; print("ok  " if ok else "FAIL", name)
    for p, n in PLANTS.items(): arm(f"the plant {p} reds {n} rows: {len(reds(p, rows))}", len(reds(p, rows)) == n)
    arm(f"the sealed split: 22 rows for any part with FMA3, 6 for AVX-512", [sum(OPS[r[1]][3] == t for r, _ in rows) for t in (1, 2)] == [22, 6])
    arm("a NOP passes exactly two rows", blind(rows) == ["h4_vaddpd_k_off_um0", "h5_normal_exact_um0"])
    w = dict((r[0], x) for r, x in rows)
    arm("the sealed answers of H2: trap, UE|PE, PE, PE, trap, PE", [w[r[0]] for r, _ in rows if r[0].startswith("h2")] ==
        [(1, 0x3F7FFFFF, 0x1780), (0, 0x00800000, 0x1FB0), (0, 0x00800000, 0x17A0), (0, 0x00800000, 0x57A0), (1, 0x20800001, 0x3780), (0, 0x00800000, 0x17A0)])
    # the two derivations on operands that no row has: both signs, all four roundings, near the least normal number
    import random
    g = random.Random(394); n = differ = 0
    for _ in range(6000):
        op = g.choice(["subss", "addsd", "mulss", "divss", "fma", "cvtsd2ss"]); rc = g.randrange(4)
        small = lambda: g.getrandbits(1) << 31 | g.choice([0, 1, 1, 2]) << 23 | g.getrandbits(23)
        mid = lambda: g.getrandbits(1) << 31 | g.randrange(48, 80) << 23 | g.getrandbits(23)
        a, b, c = {"subss": (small(), small(), 0), "mulss": (mid(), mid(), 0), "divss": (small(), mid() | 1 << 30, 0), "fma": (mid(), mid(), small()),
                   "addsd": (g.getrandbits(1) << 63 | g.randrange(1, 3) << 52 | g.getrandbits(52), g.getrandbits(1) << 63 | g.randrange(1, 3) << 52 | g.getrandbits(52), 0),
                   "cvtsd2ss": (0, g.getrandbits(1) << 63 | g.randrange(870, 900) << 52 | g.getrandbits(52), 0)}[op]
        try: x = by_fractions(op, a, b, c, rc)
        except AssertionError: continue  # an exact zero has no exponent
        n += 1; differ += x != by_integers(op, a, b, c, rc)
    arm(f"the two derivations agree on {n} other operands (at least 5,000)", differ == 0 and n >= 5000)
    # set CU (D663)
    cu = build(CU, 19)
    for p, n in PLANTS_CU.items(): arm(f"CU: the plant {p} reds {n} rows: {len(reds(p, cu))}", len(reds(p, cu)) == n)
    arm("CU: the model of D658 is wrong on the six exits that never round, and on no other", reds("zero-operand-computes", cu) == [r[0] for r, _ in cu if r[0][0] == "d" and r[0][1] in "123456" and r[0].endswith("um0")])
    arm("CU: a NOP passes g3 alone: x - 0 is x, in the register that held x", blind(cu) == ["g3_subss_least_normal_zero_um0"])
    arm("CU: eight rows trap, and the three guards do not", [r[0] for r, x in cu if x[0]] == [r[0] for r, _ in cu if r[0][0] == "d" and r[0].endswith("um0")])
    arm("no row of set CT gains DE by CU's rule", not any(denormal(r) for r, _ in rows))
    print(f"mk_tiny_rows selftest: {'OK' if not bad else 'FAIL'}"); return 1 if bad else 0


def header(cu=False):
    rows = build(CU, 19) if cu else build(); names = list(PLANTS_CU if cu else PLANTS)
    print("/* GENERATED by hwprobe/mk_tiny_rows.py. Do not edit. */")
    for i, (op, (text, code, _, tier)) in enumerate(OPS.items()): print(f'FN{tier}(ct_{op}, "{text}");')
    print('FN1(ct_nop1, "nop");\nFN2(ct_nop2, "nop");')
    print("static const struct op OPS[] = {")
    for op, (text, code, _, tier) in OPS.items():
        print(f'  {{"{op}", ct_{op}, ct_{op}_at, {tier}, {len(code) // 2}, {{{", ".join("0x" + code[i:i+2] for i in range(0, len(code), 2))}}}}},')
    print("};\nstatic const char *const PLANTS[] = {" + ", ".join(f'"{p}"' for p in names) + "};")
    print("static const struct row ROWS[] = {")
    s = lambda w: f"{{{w[0]}, {w[1]:#x}ull, {w[2]:#x}}}"
    for r, w in rows:
        red = sum(1 << i for i, p in enumerate(names) if r[0] in reds(p, rows))
        print(f'  {{"{r[0]}", {list(OPS).index(r[1])}, {r[2]:#x}ull, {r[3]:#x}ull, {r[4]:#x}ull, {r[5]}, {r[6]:#x}, {s(w)}, {int(r[0] in blind(rows))}, {red:#x}, '
              f'{{{", ".join(s(want(r, plant=p)) for p in names)}}}}},')
    print("};")


# the model's form of each op, and its length. VSCALEFSS is not modelled: its row is pinned on the packed form, whose other lanes are 0 * 2^0.
STEP = {
    "subss": (".varith .sub .d .x0 .x1", 4), "addsd": (".varith .add .q .x0 .x1", 4), "mulss": (".varith .mul .d .x0 .x1", 4),
    "divss": (".varith .div .d .x0 .x1", 4), "fma": (".vex (.vexfmas .madd .o213 false .x0 .x1 .x2)", 5), "cvtsd2ss": (".vcvtsd2ss .x0 .x1", 4),
    "vscalefss": (".evex (.pscalef false .l128 (.lo .x0) (.lo .x1) (.lo .x2))", 6), "vreduceps": (".evex (.preduce false .l128 (.lo .x0) (.lo .x1) 0x00)", 7),
    "vaddpd_k": (".evexk .k1 false (.parith .add true .l128 (.lo .x0) (.lo .x1) (.lo .x2))", 6),
    "vmulps_sae": (".evexr 0 (.parith .mul false .l512 (.lo .x0) (.lo .x1) (.lo .x2))", 6),
}
BEGIN = "-- ⟦D658 SET-CT PINS BEGIN — GENERATED by hwprobe/mk_tiny_rows.py --anchors; change the rows there and regenerate⟧"
END = "-- ⟦D658 SET-CT PINS END⟧"
BEGIN_CU = "-- ⟦D663 SET-CU PINS BEGIN — GENERATED by hwprobe/mk_tiny_rows.py --cu --anchors; change the rows there and regenerate⟧"
END_CU = "-- ⟦D663 SET-CU PINS END⟧"


def anchors(cu=False):
    name, n_rows = ("d663_denormal_pins", "19 of hwprobe's set CU") if cu else ("d658_tiny_pins", "28 of hwprobe's set CT")
    out = [BEGIN_CU if cu else BEGIN, "", "set_option maxRecDepth 8000 in", f"theorem {name} :", f"  ([  -- all {n_rows} rows: (the step, its length, MXCSR, XMM0, XMM1, XMM2, K1, does it run, XMM0 after, MXCSR after)"]
    rows = build(CU, 19) if cu else build()
    for i, (r, w) in enumerate(rows):
        op, n = STEP[r[1]]
        out.append(f"    ({op}, {n}, {r[6]:#x}, {r[2]:#x}, {r[3]:#x}, {r[4]:#x}, {r[5]}, {'false' if w[0] else 'true'}, {w[1]:#x}, {w[2]:#x}){',' if i < len(rows) - 1 else ''}  -- {r[0]}")
    out += ["  ] : List (Op × Nat × BitVec 32 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 64 × Bool × BitVec 128 × BitVec 32)).all",
            "    (fun (op, n, mx, a, b, c, k, runs, w, wmx) =>",
            "      let s : Cpu := (({ rip := 0x400000, mxcsr := mx, kmask := { k1 := k }, oracle := Oracle.zero } : Cpu).setXmm .x0 a).setXmm .x1 b |>.setXmm .x2 c",
            "      let t := step ⟨op, n⟩ s",
            "      (match t.ms with | none => runs | some (.byDesign _) => !runs | some _ => false)",
            "        && t.getXmm .x0 == w && t.mxcsr == wmx && t.rip == (if runs then 0x400000 + BitVec.ofNat 64 n else 0x400000)) = true := by decide", "", END_CU if cu else END]
    return "\n".join(out)


def check_anchors():
    p = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "Tests", "AnchorsMxcsr.lean")
    text = open(p, encoding="utf-8").read(); n = 1 if text.count(anchors()) == 1 == text.count(anchors(True)) else 0  # each block once, and neither for the other
    print(f"mk_tiny_rows --check-anchors: {'OK, the block is the generator output, byte for byte' if n == 1 else 'FAIL: the block of Tests/AnchorsMxcsr.lean is not what the rows give'}")
    return 0 if n == 1 else 1


if __name__ == "__main__":
    P.strict_flags(__file__)
    if sys.argv[1:] == ["--selftest"]: sys.exit(selftest())
    if sys.argv[1:] == ["--cu"]: header(True); sys.exit(0)
    if sys.argv[1:] in (["--table"], ["--cu", "--table"]):
        for r, w in build(CU, 19) if "--cu" in sys.argv else build(): print(f"{r[0]:28} {r[1]:11} {'TRAP' if w[0] else format(w[1], 'x'):>17} {w[2]:#06x}")
        sys.exit(0)
    if sys.argv[1:] in (["--anchors"], ["--cu", "--anchors"]): print(anchors("--cu" in sys.argv)); sys.exit(0)
    if sys.argv[1:] == ["--check-anchors"]: sys.exit(check_anchors())
    if sys.argv[1:]: sys.exit(__doc__)
    header()
