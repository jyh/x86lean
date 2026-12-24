#!/usr/bin/env python3
"""hwprobe/mk_evexrs_rows.py — D596 set CN (row 303): VRNDSCALEPS/PD at every scale, VREDUCEPS/PD and VRANGEPS/PD, plain at the three lengths from registers and
memory, with `{sae}`, and with `{sae}` under a write mask, refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1). The probe is set CE's
(`evexkf_probe.c` with -DKF_ZOUT): k0-k7, MXCSR and the six ZMM registers in and out, a fault handler; the writers are set CJ's (`mk_evexkb_rows`).

THE DEMAND (D596): 12 uses, all glibc, zmm, `{sae}`, from a register, unmasked: the immediates in `DEMAND`.

EVERY ELEMENT IS DERIVED TWICE, and `build` refuses a row the two disagree on:
  THE TEXTBOOK  the SDM's Operation over EXACT RATIONALS: 2^M x rounded to an integer, divided back; x minus that, rounded once, PE where THAT rounding is inexact (silicon's answer); VRANGE's table, case by case.
  THE RULE      integers on the bit fields: the mantissa cut at the quantum's place (`cut`); VREDUCE's subtraction by set BC's lane for VSUB, which silicon has read;
                VRANGE by an order on (magnitude, sign).

FOUR ROWS A FUNCTION. a, b, c draw from a pool built for the function's scale: even and odd multiples of the quantum 2^-M, a quarter, a half and three quarters past
them, one unit either side of a half, values below half a quantum, denormals, values too large to change, every special, both signs. Row d has ONE element that can raise a flag or
is special and every other one quiet, because MXCSR's flags are OR-ed over the elements. MXCSR.RC cycles. `{sae}`: rows a and d run with EVERY exception
UNMASKED, row b with the sticky flags PRE-SET.

D718: VRNDSCALEPD at imm8 0x10, from a register and from memory: the least immediate with a scale, where a model that asks `imm8 < 17` for the scale 0 is wrong and nowhere
else. And one near row for each VRNDSCALE: an SNaN whose HIGHEST payload bit is set, the bit under the quiet bit. Both after every older function or row.

NOT READ: MXCSR.DAZ and FTZ (the model refuses, D432); a plain form under a mask (the model halts, named); a broadcast; the scalar forms; VRANGE's imm8[7:4] (reserved).

Usage: mk_evexrs_rows.py [--plant | --plant-op | --asm | --bytes | --summary | --refuse-wrong | --selftest]"""
import os
import random
import sys
from collections import namedtuple
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_cmp_rows as AJ  # noqa: E402  set AJ: the designed pairs
import mk_evexfp_rows as BC  # noqa: E402  set BC: VSUB's lane
import mk_evexkb_rows as CJ  # noqa: E402  the writers, and set CE's frame
import mk_evexkm_rows as CH  # noqa: E402  the select over integers
from evex_later import read_by  # noqa: E402

REGS, MID, REF, L, M64 = CJ.REGS, CJ.MID, CJ.CE.REF, CJ.L, CJ.M64
FMT = {32: (8, 23, 127), 64: (11, 52, 1023)}
MASKED, STICKY, IE, DE, PE = 0x1f80, 0x3f, 1, 2, 0x20
BANKS = ((2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 19))
OFFS = {"a": 0, "b": 72, "c": 62, "d": 0}
DEMAND = {"vrndscalepd": {0x48: 1, 0x58: 3, 0x09: 1}, "vrndscaleps": {0x58: 1, 0x09: 1}, "vreducepd": {0x28: 1, 0x41: 1}, "vreduceps": {0x28: 1, 0x41: 1},
          "vrangeps": {0x02: 1}, "vrangepd": {}}
KIND = {"vrndscale": "rnd", "vreduce": "red", "vrange": "rng"}

# kind rnd, red or rng; fam r or m; d, a, b registers (a only in rng, b None for memory); k the write mask, 0 none
Op = namedtuple("Op", "fn fam kind mn w ln d a b k z imm sae asm")


def ops():
    out, seen = [], set()

    def add(mn, ln, imm, mem=False, sae=False, mask=None):
        i = len(out)
        kind, w = KIND[mn[:-2]], 64 if mn.endswith("pd") else 32
        d, a, b = BANKS[(i + i // 4) % 4]
        c, reg = L[ln]
        k = 0 if mask is None else 1 + (i + i // 7) % 7
        z = int(mask == "z")
        src = "(%rbx)" if mem else "%%%s%d" % (reg, b)
        asm = "%s $%d, %s%s%s, %%%s%d%s%s" % (mn, imm, "{sae}, " if sae else "", src, ", %%%s%d" % (reg, a) if kind == "rng" else "", reg, d,
                                              " {%%k%d}" % k if k else "", " {z}" if z else "")
        fn = "rs_%s_%s_%02x_%s%s%s" % (mn, c, imm, "m" if mem else "r", "_sae" if sae else "", "_" + mask if mask else "")
        if fn not in seen:
            seen.add(fn)
            out.append(Op(fn, "m" if mem else "r", kind, mn, w, ln, d, a if kind == "rng" else None, None if mem else b, k, z, imm, sae, asm))
    for mn in DEMAND:
        if mn.startswith("vrange"):
            plain, sae = list(range(16)), (0x2, 0x5, 0xb, 0xc)
            masked, short, mems = ((0x2, "m"), (0x2, "z"), (0x7, "m")), ((128, 0x6), (256, 0x3)), ((512, 0x2), (256, 0xd), (128, 0x9))
        else:
            plain = [m << 4 | (5 * m + 3) % 16 for m in range(16)] + [0x30 | n for n in range(8)] + list(range(4)) + list(DEMAND[mn])
            sae = tuple(DEMAND[mn]) + (0x34, 0x12)
            first, last = list(DEMAND[mn])[0], list(DEMAND[mn])[-1]
            masked, short, mems = ((first, "m"), (last, "z")), ((128, 0x26), (256, 0x3d)), ((512, 0x15), (256, 0x40), (128, 0x5a))
        for imm in plain:
            add(mn, 512, imm)
        for imm in sae:
            add(mn, 512, imm, sae=True)
        for imm, mz in masked:
            add(mn, 512, imm, sae=True, mask=mz)
        for ln, imm in short:
            add(mn, ln, imm)
        for ln, imm in mems:
            add(mn, ln, imm, mem=True)
    add("vrndscalepd", 512, 0x10)
    add("vrndscalepd", 512, 0x10, mem=True)
    return out


OPS = ops()
PLANT_ROW = next(o.fn for o in OPS if o.mn == "vrndscalepd" and o.imm == 0x58 and o.sae and not o.k) + "_b"        # the demand's commonest form, derived
try:
    from evexrs_bytes import BYTES  # noqa: E402  GENERATED by `--bytes` (clang); the selftest re-assembles every form
except ImportError:
    BYTES = {}


# ── THE FORMATS ──────────────────────────────────────────────────────────────────────────────────────────────────────
def parts(w, v):
    """(sign, exponent field, fraction, magnitude bits)."""
    ew, mw, _b = FMT[w]
    return v >> (w - 1), v >> mw & ((1 << ew) - 1), v & ((1 << mw) - 1), v & ((1 << (w - 1)) - 1)


def is_nan(w, v):
    return parts(w, v)[3] > ((1 << FMT[w][0]) - 1) << FMT[w][1]


def is_inf(w, v):
    return parts(w, v)[3] == ((1 << FMT[w][0]) - 1) << FMT[w][1]


def is_snan(w, v):
    return is_nan(w, v) and not v >> (FMT[w][1] - 1) & 1


def is_den(w, v):
    _s, e, f, _m = parts(w, v)
    return e == 0 and f != 0


def quiet_nan(w, v):
    return v | 1 << (FMT[w][1] - 1)


def value(w, v):
    s, e, f, _m = parts(w, v)
    _ew, mw, bias = FMT[w]
    x = F(f + (1 << mw if e else 0)) * F(2) ** (max(e, 1) - bias - mw)
    return -x if s else x


def rounded(x, how):
    """An exact rational to an integer: 0 nearest even, 1 down, 2 up, 3 toward zero; `away` is ties away from zero."""
    lo = x.numerator // x.denominator
    if x == lo:
        return lo
    if how in (0, "away"):
        r = x - lo
        if r != F(1, 2):
            return lo + (r > F(1, 2))
        return lo + (lo % 2 if how == 0 else x > 0)
    return {1: lo, 2: lo + 1, 3: lo if x > 0 else lo + 1}[how]


def encode(w, x, how):
    """A nonzero rational rounded to the format: (bits, inexact). No value here overflows."""
    ew, mw, bias = FMT[w]
    s, y, e = x < 0, abs(x), 0
    while y >= 2:
        y, e = y / 2, e + 1
    while y < 1:
        y, e = y * 2, e - 1
    e = max(e, 1 - bias)
    unit = F(2) ** (e - mw)
    n = rounded(x / unit, how)
    mag = abs(n) + ((e + bias - 1) << mw)
    assert mag < ((1 << ew) - 1) << mw
    return (int(s) << (w - 1)) | mag, n * unit != x


# ── THE TEXTBOOK AND THE RULE, ONE ELEMENT ───────────────────────────────────────────────────────────────────────────
def tb_scale(kind, w, imm, rc, v, defect=None):
    """VRNDSCALE or VREDUCE by exact rationals: (bits, flags)."""
    top = 1 << (w - 1)
    m, how = imm >> 4, rc if imm & 4 else imm & 3
    if defect == "rs-ignored":
        how = imm & 3
    if defect == "rc-always":
        how = rc
    if defect == "scale-ignored":
        m = 0
    if defect == "scale-off":
        m += 1
    if defect == "scale-at-16" and kind == "rnd" and w == 64 and imm == 16:
        m = 0
    if is_nan(w, v):
        if defect == "snan-kept" or defect == "quiet-bit-low" and kind == "rnd" and v >> (FMT[w][1] - 2) & 1:
            return v, 0
        return quiet_nan(w, v), IE if is_snan(w, v) else 0
    de = DE if defect == "de" and is_den(w, v) else 0
    if is_inf(w, v):
        if kind == "rnd":
            return v, 0
        return (quiet_nan(w, v) | top, IE) if defect == "inf-invalid" else (0, 0)
    x = value(w, v)
    y = x * 2 ** m
    n = rounded(y, "away" if how == 0 and defect == "half-away" else how)
    if defect == "parity" and how == 0 and y.denominator == 2 and 1 < abs(y) < 2:     # a tie one quantum up: the parity of the exponent FIELD
        odd = parts(w, v)[1] % 2 == 1
        n = (2 if odd else 1) * (1 if y > 0 else -1)
    r = F(n, 2 ** m)
    pe = 0 if imm & 8 and defect != "spe-ignored" else PE
    if kind == "rnd" or defect == "red-as-round":
        if r == 0:
            return (0 if defect == "zero-positive" else v & top), (pe if x else 0) | de
        return encode(w, r, 0)[0], (pe if r != x else 0) | de
    d = x - r
    if d == 0:
        return (top if how == 1 and defect != "red-zero" else 0), de
    bits, inexact = encode(w, d, 0 if defect == "red-nearest" else how)
    return bits, (pe if (r != x if defect == "red-pe-round" else inexact) else 0) | de


def cut(w, m, how, v):
    """VRNDSCALE's finite source on its bit fields, the mantissa cut at the quantum's place: (bits, changed)."""
    ew, mw, bias = FMT[w]
    s, e, _f, mag = parts(w, v)
    q = bias - m                                        # the exponent field of the quantum 2^-m
    if mag == 0 or e >= q + mw:
        return v, False
    if e < q:                                           # below one quantum: zero or one
        up = {0: e == q - 1 and mag != (q - 1) << mw, 1: s == 1, 2: s == 0, 3: False}[how]
        return s << (w - 1) | (q << mw if up else 0), True
    k = mw - (e - q)                                    # the bits below the quantum
    rest = mag & ((1 << k) - 1)
    if not rest:
        return v, False
    low = mag - rest
    odd = 1 if k == mw else low >> k & 1                # at exactly one quantum the integer is 1, and bit k is the exponent's
    half = 1 << (k - 1)
    up = {0: rest > half or rest == half and odd, 1: s == 1, 2: s == 0, 3: False}[how]
    return s << (w - 1) | low + (1 << k if up else 0), True


def rule_scale(kind, w, imm, rc, v):
    if is_nan(w, v):
        return quiet_nan(w, v), IE if is_snan(w, v) else 0
    if is_inf(w, v):
        return (v if kind == "rnd" else 0), 0
    how = rc if imm & 4 else imm & 3
    r, changed = cut(w, imm >> 4, how, v)
    if kind == "rnd":
        return r, PE if changed and not imm & 8 else 0
    d, fl = BC.lane("vsubpd" if w == 64 else "vsubps", how, 0, (v, r))      # its PE is VREDUCE's; its DE is not (silicon, D596 §5)
    return d, fl & PE if not imm & 8 else 0


def tb_range(w, imm, a, b, defect=None):
    """VRANGE by the SDM's Operation, in its order."""
    if defect == "swapped":
        a, b = b, a
    top = 1 << (w - 1)
    op, sc = imm & 3, imm >> 2
    if defect == "abs-ignored":
        op &= 1

    def signed(t):
        if defect == "sign-%d" % sc:
            return t
        return (t & ~top) | {0: a & top, 1: t & top, 2: 0, 3: top}[sc]
    for x in (a, b):
        if is_snan(w, x):
            return (signed(quiet_nan(w, x)) if defect == "snan-signed" else quiet_nan(w, x)), IE
    na, nb = is_nan(w, a), is_nan(w, b)
    de = DE if defect != "no-de" and (is_den(w, a) and not nb or is_den(w, b) and not na) else 0
    if na or nb:
        t = a if nb else b
        if defect == "nan-src2":
            t = b
        return (t if defect == "qnan-unsigned" and na and nb else signed(t)), de
    x, y = [(-1) ** (v >> (w - 1)) * (F(2) ** 2000 if is_inf(w, v) else value(w, v & ~top)) for v in (a, b)]
    if x == 0 and y == 0 and a != b and defect != "zero-order":
        return signed(0 if op & 1 else top), de
    if abs(x) == abs(y) and x != y and op & 2 and defect != "tie-src1":
        return signed(a if (x > 0) == bool(op & 1) else b), de
    if op & 2:
        x, y = abs(x), abs(y)
    le = x <= y and not (defect == "lt-one-lower" and not op & 2 and one_apart(w, a, b))
    return signed((b if le else a) if op & 1 else (a if le else b)), de


def one_apart(w, a, b):
    """Is `a` the lesser by one step of the magnitude, the signs the same?"""
    top = 1 << (w - 1)
    return a + 1 == b if not (a | b) & top else b + 1 == a if a & b & top else False


def rule_range(w, imm, a, b):
    """VRANGE by an order on (magnitude, sign), integers alone."""
    top = 1 << (w - 1)
    s = [v for v in (a, b) if is_snan(w, v)]
    if s:
        return quiet_nan(w, s[0]), IE
    nan = [v for v in (a, b) if is_nan(w, v)]
    if nan:
        t, de = a if len(nan) == 2 else next(v for v in (a, b) if not is_nan(w, v)), 0
    else:
        mag = lambda v: v & (top - 1)  # noqa: E731
        key = (lambda v: (mag(v), v < top)) if imm & 2 else (lambda v: (mag(v) if v < top else -mag(v), v < top))
        t = (max if imm & 1 else min)((a, b), key=key)
        de = DE if is_den(w, a) or is_den(w, b) else 0
    return t & (top - 1) | (a & top, t & top, 0, top)[imm >> 2], de


# ── A ROW ────────────────────────────────────────────────────────────────────────────────────────────────────────────
def _bank(r, on):
    return r - 16 if on and r is not None and r >= 16 else r


def sources(op, seeds, mem, defect=None):
    """The elements of SRC1 (or None) and of the source."""
    w, n = op.w, op.ln // op.w
    elems = lambda b: [int.from_bytes(b[:op.ln // 8], "little") >> (w * j) & ((1 << w) - 1) for j in range(n)]  # noqa: E731
    return (None if op.a is None else elems(seeds[_bank(op.a, defect == "alias-src1")])), elems(
        mem if op.b is None else seeds[_bank(op.b, defect == "alias-src")])


def element(op, rc, x, y, defect=None):
    return tb_range(op.w, op.imm, x, y, defect) if op.kind == "rng" else tb_scale(op.kind, op.w, op.imm, rc, y, defect)


SELECTS = ("no-mask", "high-bits", "half-width", "zero-as-merge", "merge-as-zero")


def textbook(op, seeds, m, mem, mx, defect=None):
    """({register: 64 bytes}, MXCSR') or "FAULT"."""
    xs, ys = sources(op, seeds, mem, defect)
    new, fl, n = 0, 0, len(ys)
    for j, y in enumerate(ys):
        r, g = element(op, mx >> 13 & 3, xs and xs[j], y, defect)
        new |= r << (op.w * j)
        fl |= 0 if defect == "flags-low" and j >= n // 2 else g
    d = _bank(op.d, defect == "alias-dst")
    old = int.from_bytes(seeds[d], "little")
    if op.k:
        if defect in SELECTS:
            new = CH.select_int(op.w, op.ln, m, op.z, old, new, defect)
        else:
            new = sum(((new if m >> j & 1 else 0 if op.z else old) >> (op.w * j) & ((1 << op.w) - 1)) << (op.w * j) for j in range(n))
    if defect == "keep-upper":
        new |= old >> op.ln << op.ln
    out = {**seeds, d: new.to_bytes(64, "little")}
    if not op.sae:
        return out, mx | fl
    if defect == "sae-faults" and fl & ~(mx >> 7) & STICKY:
        return "FAULT"
    return out, mx | fl if defect == "sae-flags" else mx


WRONG = [("scale-ignored", "imm8[7:4] ignored"), ("scale-off", "the scale one more"), ("rs-ignored", "the direction always imm8[1:0]"),
         ("rc-always", "the direction always MXCSR.RC"), ("half-away", "ties away from zero"), ("parity", "a tie's parity read off the exponent field"),
         ("spe-ignored", "imm8[3] ignored: PE raised"), ("snan-kept", "an SNaN not quieted, no IE"), ("de", "round or reduce: DE on a denormal"),
         ("zero-positive", "round: a zero result always +0"), ("red-as-round", "reduce: the rounded value itself"),
         ("red-nearest", "reduce: the subtraction rounded to nearest"), ("red-zero", "reduce: an exact zero always +0"),
         ("red-pe-round", "reduce: PE where the ROUNDING is inexact, as VRNDSCALE (D596's prediction, refuted)"), ("inf-invalid", "reduce: an infinity minus itself, invalid"),
         ("abs-ignored", "range: imm8[1] ignored"), ("sign-0", "range: SRC1's sign not taken"), ("sign-2", "range: the sign not cleared"),
         ("sign-3", "range: the sign not set"), ("zero-order", "range: two zeros by SRC1 <= SRC2"), ("tie-src1", "range: equal magnitudes by SRC1 <= SRC2"),
         ("nan-src2", "range: SRC2 on a QNaN, as VMIN"), ("snan-signed", "range: the sign control on a quieted SNaN"),
         ("qnan-unsigned", "range: no sign control on two QNaNs"), ("swapped", "range: the operands swapped"), ("no-de", "range: DE not raised"),
         ("lt-one-lower", "range: a lesser operand one step below taken as no less (D709)"),
         ("flags-low", "the flags of the low half only"), ("sae-flags", "{sae} writing the flags"), ("sae-faults", "{sae} taking an unmasked #XM"),
         ("no-mask", "the write mask ignored"), ("high-bits", "the mask's bits at and above len/w read"), ("half-width", "a mask bit for half an element"),
         ("zero-as-merge", "{z} read as merge"), ("merge-as-zero", "merge read as {z}"), ("alias-src1", "SRC1 in 16-31 read from 0-15"),
         ("alias-src", "the source in 16-31 read from 0-15"), ("alias-dst", "the destination in 16-31 written to 0-15"), ("keep-upper", "bits 511:len kept"),
         ("scale-at-16", "round pd: imm8 0x10 taken as the scale 0 (D718)"), ("quiet-bit-low", "round: a NaN quiet by the bit UNDER it too (D718)")]


# ── THE SOURCES ──────────────────────────────────────────────────────────────────────────────────────────────────────
def specials(w):
    ew, mw, _b = FMT[w]
    s, inf, h = 1 << (w - 1), ((1 << ew) - 1) << mw, 1 << (mw - 1)
    return {"zero": (0, s), "inf": (inf, s | inf), "qnan": (inf | h | 0x123, s | inf | h | 0x45), "snan": (inf | 0x789, s | inf | 0x456),
            "den": (1, s | 1, h | 5, s | h | 5)}


def pool(w, m):
    """The designed sources of scale m, both signs."""
    _ew, mw, bias = FMT[w]
    s, out = 1 << (w - 1), []
    for n in (0, 1, 2, 3, 6):
        for q in range(4):
            x = F(4 * n + q, 4 * 2 ** m)
            if x:
                b = encode(w, x, 0)[0]
                out += [b] + ([b - 1, b + 1] if q == 2 else [])
    out += [(bias - m + mw - 1) << mw | 1, (bias - m + mw) << mw | 1, (bias + 40) << mw | 5, (bias - m + 5) << mw | 0x2b5a5, (bias - 60) << mw | 3]
    return [v | g for v in out for g in (0, s)] + [v for t in specials(w).values() for v in t]


def hot(op, i):
    """Row d's one loud source."""
    w, m, sp = op.w, op.imm >> 4, specials(op.w)
    q = lambda num, den: encode(w, F(num, den * 2 ** m), 0)[0]  # noqa: E731
    tiny = (FMT[w][2] - 60) << FMT[w][1] | 3                     # the subtraction is inexact in a directed rounding
    return (q(5, 4), sp["snan"][0], sp["den"][2], 1 << (w - 1) | tiny, q(-3, 2), sp["snan"][1], sp["inf"][i % 2], tiny, sp["den"][1], q(7, 4), sp["qnan"][1])[i % 11]


def range_pairs(w):
    sp, one = specials(w), FMT[w][2] << FMT[w][1]
    s = 1 << (w - 1)
    (qp, qm), (sn, sm), (z, zm), (inf, infm), d = sp["qnan"], sp["snan"], sp["zero"], sp["inf"], sp["den"]
    return [(z, zm), (zm, z), (one, s | one), (s | one, one), (inf, infm), (infm, inf), (d[2], d[3]), (d[3], d[2]), (qp, s | one), (s | one, qp), (qm, one), (one, qm),
            (qp, qm), (qm, qp), (sn, s | one), (s | one, sm), (sm, one), (qm, sn), (sn, qm), (sm, sn), (d[0], one), (s | one, d[1]), (d[0], qm), (qp, d[3]),
            (one + 1, s | one), (s | one, one + 1), (s | one + 1, one), (one, s | one + 1), (zm, zm), (s | one, s | one + 1), (one + 1, one)]


def quiet(rnd, op):
    """A source (or a pair) that raises nothing and is not special: an integer, whose rounding is itself; two normals."""
    if op.kind == "rng":
        ew, mw, _b = FMT[op.w]
        return tuple(rnd.getrandbits(1) << (op.w - 1) | rnd.randint(1, (1 << ew) - 2) << mw | rnd.getrandbits(mw) for _ in (0, 1))
    return 0, encode(op.w, F(rnd.choice((-1, 1)) * rnd.randint(1, 1 << 20)), 0)[0]


ROWS = []       # set CJ's row, whose want is (registers, k registers, (MXCSR before, after))
PLAIN = {}      # {row: the flags the form raises without {sae}}
# D709: VRANGE by the signed order (imm8[1] = 0) over magnitudes one apart, in both orders and at both signs. The pairs above have them in one order alone, the one
# in which a compare that is one off gives the same answer (D708, sites 611 and 613).
NEAR = [o for o in OPS if o.fn in ("rs_vrangeps_z_05_r", "rs_vrangepd_z_05_r")]
SNAN = [o for o in OPS if o.fn in ("rs_vrndscalepd_z_34_r", "rs_vrndscaleps_z_34_r")]        # D718: an SNaN with its highest payload bit set


def add(name, op, rnd, ps, mx, rc, off):
    """One row over the pairs `ps`, its other bytes from `rnd`; refused when the two derivations disagree."""
    w, n = op.w, op.ln // op.w
    for x, y in ps:
        good = rule_range(w, op.imm, x, y) if op.kind == "rng" else rule_scale(op.kind, w, op.imm, rc, y)
        if element(op, rc, x, y) != good:
            raise SystemExit("⛔ the two derivations disagree on %s at %x, %x: %s %s" % (name, x, y, element(op, rc, x, y), good))
    seeds = {r: bytearray(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
    mem = bytearray(rnd.getrandbits(8) for _ in range(64))
    vx, vy = (sum(p[u] << (w * j) for j, p in enumerate(ps)).to_bytes(op.ln // 8, "little") for u in (0, 1))
    if op.a is not None:
        seeds[op.a][:op.ln // 8] = vx
    (mem if op.b is None else seeds[op.b])[:op.ln // 8] = vy
    seeds = {r: bytes(v) for r, v in seeds.items()}
    kseed = [rnd.getrandbits(64) for _ in range(8)]
    m, full = kseed[op.k], (1 << n) - 1
    while m & full in (0, full) or m >> n in (0, (1 << (64 - n)) - 1):
        m = rnd.getrandbits(64)
    if op.k:
        kseed[op.k] = m
    want = textbook(op, seeds, m, bytes(mem), mx)
    PLAIN[name] = textbook(op._replace(sae=False), seeds, m, bytes(mem), MASKED | rc << 13)[1] & STICKY
    ROWS.append((name, op, off, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0, bytes(mem), (want[0], list(kseed), (mx, want[1]))))


def build():
    ROWS.clear()
    PLAIN.clear()
    count = {}
    for op in OPS:
        w, n = op.w, op.ln // op.w
        i = count[op.mn] = count.get(op.mn, -1) + 1
        src = range_pairs(w) + list(AJ.designed(w)) if op.kind == "rng" else [(0, v) for v in pool(w, op.imm >> 4)]
        order = random.Random("pool_%s" % op.fn).sample(range(len(src)), len(src))
        for t, tag in enumerate("abcd"):
            name = "%s_%s" % (op.fn, tag)
            rnd = random.Random("row_%s" % name)
            if tag == "d":
                ps = [quiet(rnd, op) for _ in range(n)]
                ps[(3 * i + 1) % n] = range_pairs(w)[i % len(range_pairs(w))] if op.kind == "rng" else (0, hot(op, i))
            else:
                ps = [src[order[(t * n + j) % len(src)]] for j in range(n)]
            rc = (i + t) % 4
            mx = ({"a": 0, "b": MASKED | STICKY, "c": MASKED, "d": 0}[tag] if op.sae else MASKED) | rc << 13
            add(name, op, rnd, ps, mx, rc, OFFS[tag])
    for op in NEAR:                                                 # after every older row, from streams of their own
        w, n, name = op.w, op.ln // op.w, op.fn + "_near"
        rnd, (ew, mw, _b), s = random.Random("row_%s" % name), FMT[op.w], 1 << (op.w - 1)
        ps = []
        for j in range(n):
            x = rnd.randint(1, (1 << ew) - 3) << mw | rnd.getrandbits(mw)
            ps.append(((x, x + 1), (s | x + 1, s | x), (x + 1, x), (s | x, s | x + 1))[j % 4])
        add(name, op, rnd, ps, MASKED, 0, 0)
    for op in SNAN:
        (ew, mw, _b), name = FMT[op.w], op.fn + "_near"
        rnd = random.Random("row_%s" % name)
        ps = [(0, (j >> 1 & 1) << (op.w - 1) | ((1 << ew) - 1) << mw | 1 << (mw - 2) | (rnd.getrandbits(mw - 2) if j > 3 else 0)) if j % 2 else quiet(rnd, op) for j in range(op.ln // op.w)]
        add(name, op, rnd, ps, MASKED, 0, 0)


def disagreements(defect):
    return [r[0] for r in ROWS if textbook(r[1], r[3], r[4][r[1].k], r[6], r[7][2][0], defect) != (r[7][0], r[7][2][1])]


def asm():
    return CJ.asm_of("evexrs", "D596 set CN: VRNDSCALE, VREDUCE and VRANGE, plain, {sae}, and {sae} under a write mask", OPS, BYTES)


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms([op.asm for op in OPS])
    bad = [op.fn for op in OPS if not all(c in "0123456789abcdef" for c in got[op.asm])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return ('"""hwprobe/evexrs_bytes.py — GENERATED by `mk_evexrs_rows.py --bytes` (clang, one unit per form). Do not edit."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op.fn, got[op.asm]) for op in OPS) + "}\n")


OPC = {("rnd", 32): 0x08, ("rnd", 64): 0x09, ("red", 32): 0x56, ("red", 64): 0x56, ("rng", 32): 0x50, ("rng", 64): 0x50}


def encoding_ok(op, b):
    """The second origin: the SDM's EVEX.66.0F3A row read off the bytes, with every register field and its bank bits, z, L'L (or, with {sae}, b), aaa and imm8."""
    if b[0] != 0x62 or len(b) != 7:
        return False
    p0, p1, p2, opc, modrm, imm = b[1:]
    inv = lambda v, s: 1 - (v >> s & 1)  # noqa: E731
    reg = modrm >> 3 & 7 | inv(p0, 7) << 3 | inv(p0, 4) << 4
    vvvv = 15 - (p1 >> 3 & 15) | inv(p2, 3) << 4
    rm = modrm & 7 | inv(p0, 5) << 3 | inv(p0, 6) << 4
    return (opc == OPC[op.kind, op.w] and p0 & 7 == 3 and p1 & 7 == 5 and p1 >> 7 == (op.w == 64) and reg == op.d and vvvv == (op.a or 0) and imm == op.imm
            and (modrm >> 6 == 0 and modrm & 7 == 3 if op.b is None else modrm >> 6 == 3 and rm == op.b) and p2 >> 7 == op.z and p2 & 7 == op.k
            and p2 >> 4 & 1 == int(op.sae) and (op.sae or p2 >> 5 & 3 == {128: 0, 256: 1, 512: 2}[op.ln]))


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    say(len({r[0] for r in ROWS}) == len(ROWS) and len({o.fn for o in OPS}) == len(OPS), "%d rows, %d functions, every name its own; every element derived twice, equal" % (
        len(ROWS), len(OPS)))
    say(all({o.imm >> 4 for o in OPS if o.mn == m and not o.sae} == set(range(16)) == {o.imm & 15 for o in OPS if o.mn == m and not o.sae} for m in DEMAND if "range" not in m)
        and all({o.imm for o in OPS if o.mn == m and not o.sae} == set(range(16)) for m in DEMAND if "range" in m),
        "every scale and every imm8[3:0] of the round and reduce mnemonics, and VRANGE's sixteen controls")
    say(all({(m, i) for i in d} <= {(o.mn, o.imm) for o in OPS if o.sae and not o.k and o.ln == 512} for m, d in DEMAND.items()) and sum(sum(d.values()) for d in DEMAND.values()) == 12,
        "every immediate in demand, as it is demanded: {sae}, from a register, at EVEX.512 (12 uses)")
    say(all({(o.ln, o.fam) for o in OPS if o.mn == m} == {(n, f) for n in L for f in "rm"} and {(bool(o.k), o.z) for o in OPS if o.mn == m and o.sae} == {(False, 0), (True, 0), (True, 1)}
            for m in DEMAND), "each mnemonic at the three lengths, from registers and memory; {sae} unmasked, merged and zeroed")
    import demand_census as dc
    say(read_by("mk_evexrs_rows", "evexSaeTable") == set(DEMAND) <= dc.evex_sae_mnemonics(), "the sealed sets leave these six `{sae}` rows to this set (evex_later.py), and the census credits each")
    say(all({getattr(o, x) >= 16 for o in OPS if getattr(o, x) is not None} == {False, True} for x in "dab") and len({o.k for o in OPS}) >= 7, "each operand in both register halves; the write masks vary")
    say(all(r[3][x] == r[7][0][x] for r in ROWS for x in REGS if x != r[1].d) and all(r[4] == r[7][1] for r in ROWS), "no row writes a register but its destination")
    un = [r for r in ROWS if r[1].sae and not r[7][2][0] & MASKED]
    say(all(r[7][2][0] == r[7][2][1] for r in ROWS if r[1].sae) and sum(PLAIN[r[0]] != 0 for r in un) > len(un) // 2, "{sae}: MXCSR never moves, and %d of the %d rows with every "
        "exception unmasked would have raised one" % (sum(PLAIN[r[0]] != 0 for r in un), len(un)))
    for name, what in WRONG:
        d = disagreements(name)
        say(d, "%s (%s) disagrees on %d of %d rows, first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
    say(len(NEAR) == 2 and disagreements("lt-one-lower") == [o.fn + "_near" for o in NEAR], "lt-one-lower is refused by the two near rows and by no other (D709)")
    say(len(SNAN) == 2 and disagreements("quiet-bit-low") == [o.fn + "_near" for o in SNAN], "quiet-bit-low is refused by the two near rows and by no other (D718)")
    got = disagreements("scale-at-16")
    say(got and {n.rsplit("_", 1)[0] for n in got} == {"rs_vrndscalepd_z_10_r", "rs_vrndscalepd_z_10_m"}, "scale-at-16 is refused by rows of both functions at 0x10 and by no other (%s)" % " ".join(got))
    say(PLANT_ROW in {r[0] for r in ROWS}, "the plant row exists")
    got = OA.encode_forms([op.asm for op in OPS])
    say(len(BYTES) == len(OPS) and all(got[op.asm] == BYTES.get(op.fn) for op in OPS), "the declared bytes equal clang's for all %d functions" % len(OPS))
    say(BYTES and all(encoding_ok(op, bytes.fromhex(BYTES[op.fn])) for op in OPS), "EVEX, the opcode, every register field with its bank, z, L'L or b, aaa and the imm8 read off the bytes are the row's")
    try:
        committed = open(os.path.join(HERE, "evexrs_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexrs_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "mk_evexrs_rows.py --refuse-wrong" in yml and "^REFUSED %s:" % OPS[0].fn in yml and "evexrs_build" in yml,
        "hwprobe.yml runs set CN: the plant named, the wrong models refused, the op plant named")
    print("✅ mk_evexrs_rows selftest" if ok else "⛔ mk_evexrs_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--bytes" in argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in argv:
        print(asm())
        return 0
    build()
    if "--summary" in argv:
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what in WRONG:
            d = disagreements(name)
            print("%-14s %-48s refused on %3d of %d rows; first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
            bad += not d
        return 1 if bad else 0
    sys.stdout.write(CJ.header_of("evexrs", "CN", OPS, BYTES, ROWS, PLANT_ROW, "--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
