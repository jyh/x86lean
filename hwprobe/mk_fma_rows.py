#!/usr/bin/env python3
"""hwprobe/mk_fma_rows.py — D435 step (c), set AG: FMA3, the fused multiply-add, the rows the x86-64 referee runs, with
expectations DERIVED HERE (never from x86isa, never from x86lean).

THE FORMS (x86isa refuses every one under both CR4 arms, D435 §1): every combination D435 F2 (A) expresses.
  packed  VFMADD / VFMSUB / VFNMADD / VFNMSUB / VFMADDSUB / VFMSUBADD {132, 213, 231} {PS, PD} at VEX.128 (DEST[255:128]
          ZEROED) and VEX.256, register and memory sources: 6 x 3 x 2 x 2 x 2 = 144 functions
  scalar  VFMADD / VFMSUB / VFNMADD / VFNMSUB {132, 213, 231} {SS, SD} (VEX.LIG; DEST[127:w] KEPT, DEST[255:128]
          ZEROED), register and memory sources: 4 x 3 x 2 x 2 = 48 functions
  All VEX 66 0F38 (C4, m-mmmm 00010), W0 binary32 / W1 binary64; the opcode is the kind's base + 0x00 / 0x10 / 0x20 for
  132 / 213 / 231, and +1 for a scalar form.
THE FRAME is D361's (copied unchanged from `vexsiln_ops.S`): YMM3 = DEST = operand 1, YMM1 = operand 2 (VEX.vvvv),
YMM2 (a register form) or RBX = &mem[off] (a memory form) = operand 3. The probe is `fma_probe.c` (D434's `vexfp_probe.c`
with CPUID.01H:ECX.FMA required and CPUID.80000001H:ECX.FMA4 printed).

THE OPERANDS (SDM Vol. 1 §14.5.1): the digits name the operand positions of x (multiplicand), y (multiplier) and z
(addend): 132 x = op1, y = op3, z = op2 · 213 x = op2, y = op1, z = op3 · 231 x = op2, y = op3, z = op1.
THE RULE (`lane_rule`) is SDM Vol. 1 Table 14-17 row by row in mk_rows.py's idiom: exact Fractions from `ref_mul.value`,
rounded ONCE by `ref_mul.round_to` (the rounding the legacy twins were refereed by on silicon), UE by `mk_rows.tiny_after`.
THE SECOND DERIVATION (`lane_textbook`) is D435 §6 (a)'s kill-check reference: the same table, rounded by D434's
`exact_round` (exact rationals, IEEE 754 §4.3) with its flags from a rounding at an UNBOUNDED exponent, calling nothing in
mk_rows or ref_mul. `build` REFUSES a row on which the two differ in any lane's value or flags.

Usage: mk_fma_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]
  --plant      flips bit 0 of one VEX.256 row's expected YMM3: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --summary    per-function row counts, not C
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --asm        the functions in D361's frame, on stdout
  --selftest   the bytes against clang's, every row's two derivations, the wrong rules' reach, the plant
"""
import os
import random
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_rows as B  # noqa: E402
import ref_mul as R  # noqa: E402
from mk_vexfp_rows import exact_round, decode  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80
IE, DE, ZE, OE, UE, PE = B.IE, B.DE, B.ZE, B.OE, B.UE, B.PE
FMT = {32: B.F32, 64: B.F64}
PLANT_ROW = "vfmadd213pd256_r_s5"

# ── THE FORMS ──────────────────────────────────────────────────────────────────────────────────────────────────────
# kind -> (opcode base at 132, packed only, the (np, nz) of an EVEN lane, of an ODD lane)
KINDS = {
    "madd":    (0x98, False, (0, 0), (0, 0)),
    "msub":    (0x9a, False, (0, 1), (0, 1)),
    "nmadd":   (0x9c, False, (1, 0), (1, 0)),
    "nmsub":   (0x9e, False, (1, 1), (1, 1)),
    "maddsub": (0x96, True,  (0, 1), (0, 0)),   # SDM Vol. 2 VFMADDSUB: even lanes SUBTRACT z, odd lanes ADD it
    "msubadd": (0x97, True,  (0, 0), (0, 1)),   # SDM Vol. 2 VFMSUBADD: even lanes ADD z, odd lanes SUBTRACT it
}
ORDS = {"132": 0x00, "213": 0x10, "231": 0x20}


def xyz(o, op1, op2, op3):
    """SDM Vol. 1 §14.5.1: (multiplicand, multiplier, addend) from the three operand positions, by the digits."""
    return {"132": (op1, op3, op2), "213": (op2, op1, op3), "231": (op2, op3, op1)}[o]


def vex3(W, L, op, shape):
    """C4, R̄X̄B̄ m-mmmm = 111 00010, W vvvv̄ L pp with vvvv = 1 (YMM1) and pp = 01 (66), the opcode, ModRM DA (reg 3,
    rm 2) or 1B (reg 3, [RBX])."""
    b2 = (W << 7) | ((~1 & 0xf) << 3) | (L << 2) | 1
    return "c4e2%02x%02x%s" % (b2, op, "da" if shape == "r" else "1b")


OPS = []   # (function, mnemonic, kind, order, lane bits, encoding, shape, declared bytes)
for _k, (_base, _alt, _e, _o) in KINDS.items():
    for _o3 in ORDS:
        for _w, _W in ((32, 0), (64, 1)):
            _mn = "vf%s%sp%s" % (_k, _o3, "s" if _w == 32 else "d")
            for _L in (0, 1):
                for _s in ("r", "m"):
                    OPS.append(("x_%s%d_%s" % (_mn, 256 if _L else 128, _s), _mn, _k, _o3, _w,
                                "vex256" if _L else "vex128", _s, vex3(_W, _L, _base + ORDS[_o3], _s)))
            if not _alt:
                _ms = "vf%s%ss%s" % (_k, _o3, "s" if _w == 32 else "d")
                for _s in ("r", "m"):
                    OPS.append(("x_%s_%s" % (_ms, _s), _ms, _k, _o3, _w, "scalar", _s,
                                vex3(_W, 0, _base + 1 + ORDS[_o3], _s)))


def width(e):
    return 256 if e == "vex256" else 128


def nlanes(e, w):
    return 1 if e == "scalar" else width(e) // w


def lanes(v, w, n):
    return [(v >> (w * i)) & ((1 << w) - 1) for i in range(n)]


def pack(xs, w):
    return sum(x << (w * i) for i, x in enumerate(xs))


def src3(e, shape, y2, mem, off, w):
    nbits = w if e == "scalar" else width(e)
    return (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nbits) - 1)


# ── THE RULE, per lane (SDM Vol. 1 Table 14-17 in mk_rows.py's idiom) ──────────────────────────────────────────────
def lane_rule(w, rc, np_, nz, x, y, z):
    fmt = FMT[w]
    ew, mw = fmt
    quiet, infE, sbit = 1 << (mw - 1), ((1 << ew) - 1) << mw, 1 << (ew + mw)
    indef = sbit | infE | quiet
    kx, ky, kz = B.kind(fmt, x), B.kind(fmt, y), B.kind(fmt, z)
    snan = IE if "snan" in (kx, ky, kz) else 0
    for k, v in ((kx, x), (ky, y), (kz, z)):              # Q(x), else Q(y), else Q(z); never negated
        if k in ("qnan", "snan"):
            return v | quiet, snan
    if {kx, ky} == {"inf", "zero"}:                         # INF * 0: invalid, whatever finite or infinite z is
        return indef, IE
    de = DE if "den" in (kx, ky, kz) else 0
    sp = (x >> (ew + mw)) ^ (y >> (ew + mw)) ^ np_
    sz = (z >> (ew + mw)) ^ nz
    if "inf" in (kx, ky):
        if kz == "inf" and sp != sz:
            return indef, IE                                # INF - INF: invalid; it outranks DE (§4.9.2)
        return (sbit if sp else 0) | infE, de
    if kz == "inf":
        return (sbit if sz else 0) | infE, de
    prod = R.value(fmt, x) * R.value(fmt, y) * (-1 if np_ else 1)
    add = R.value(fmt, z) * (-1 if nz else 1)
    exact = prod + add
    if exact == 0:
        if kz == "zero" and "zero" in (kx, ky):
            return (sbit if (sp if sp == sz else rc == 1) else 0), de     # Table 14-16
        return (sbit if rc == 1 else 0), de
    bits, path = R.round_to(fmt, R.MODES[rc], exact)
    if path.startswith("overflow"):
        return bits, OE | PE | de
    if path == "exact":
        return bits, de
    return bits, PE | de | (UE if B.tiny_after(fmt, R.MODES[rc], exact) else 0)


# ── THE SECOND DERIVATION, per lane: D435 §6 (a)'s reference, nothing from mk_rows or ref_mul ──────────────────────
def _f(w, x):
    ew, mw = (8, 23) if w == 32 else (11, 52)
    return (x >> (w - 1)) & 1, (x >> mw) & ((1 << ew) - 1), x & ((1 << mw) - 1), ew, mw


def _nan(w, x):
    s, e, m, ew, mw = _f(w, x); return e == (1 << ew) - 1 and m != 0
def _snan(w, x):
    s, e, m, ew, mw = _f(w, x); return _nan(w, x) and not (m >> (mw - 1)) & 1
def _inf(w, x):
    s, e, m, ew, mw = _f(w, x); return e == (1 << ew) - 1 and m == 0
def _zero(w, x):
    s, e, m, ew, mw = _f(w, x); return e == 0 and m == 0
def _den(w, x):
    s, e, m, ew, mw = _f(w, x); return e == 0 and m != 0


def _round_unbounded(v, p, rc):
    neg = v < 0
    mag = -v if neg else v
    k = mag.numerator.bit_length() - mag.denominator.bit_length()
    if Fraction(2) ** k > mag:
        k -= 1
    q = k - (p - 1)
    n = mag / Fraction(2) ** q
    fl = n.numerator // n.denominator
    frac = n - fl
    up = (frac > Fraction(1, 2) or (frac == Fraction(1, 2) and fl % 2 == 1)) if rc == 0 else \
        (False if rc == 3 or frac == 0 else (neg if rc == 1 else not neg))
    r = (fl + (1 if up else 0)) * Fraction(2) ** q
    return -r if neg else r


def lane_textbook(w, rc, np_, nz, x, y, z):
    ew, mw = (8, 23) if w == 32 else (11, 52)
    mask, sb = (1 << w) - 1, 1 << (w - 1)
    infb, q = ((1 << ew) - 1) << mw, 1 << (mw - 1)
    snan = IE if (_snan(w, x) or _snan(w, y) or _snan(w, z)) else 0
    for v in (x, y, z):
        if _nan(w, v):
            return (v | q) & mask, snan
    if (_inf(w, x) and _zero(w, y)) or (_zero(w, x) and _inf(w, y)):
        return sb | infb | q, IE
    de = DE if (_den(w, x) or _den(w, y) or _den(w, z)) else 0
    sp = _f(w, x)[0] ^ _f(w, y)[0] ^ np_
    sz = _f(w, z)[0] ^ nz
    if _inf(w, x) or _inf(w, y):
        if _inf(w, z) and sp != sz:
            return sb | infb | q, IE
        return (sb if sp else 0) | infb, de
    if _inf(w, z):
        return (sb if sz else 0) | infb, de
    Pv = decode(w, x) * decode(w, y)
    Pv = -Pv if np_ else Pv
    Zv = decode(w, z)
    Zv = -Zv if nz else Zv
    v = Pv + Zv
    if v == 0:
        if Pv == 0 and Zv == 0:
            return (sb if (sp if sp == sz else int(rc == 1)) else 0), de
        return (sb if rc == 1 else 0), de
    bias = (1 << (ew - 1)) - 1
    ru = _round_unbounded(v, mw + 1, rc)
    if abs(ru) > (Fraction(2) - Fraction(1, 1 << mw)) * Fraction(2) ** bias:
        fl = OE | PE
    else:
        r = exact_round(w, rc, v)
        fl = 0 if decode(w, r) == v else ((UE | PE) if abs(ru) < Fraction(2) ** (1 - bias) else PE)
    return exact_round(w, rc, v), fl | de


# ── THE FORM (one rule for every lane, the operand permutation written once) ───────────────────────────────────────
def rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off, lane=lane_rule, order=None, kinds=None, nlw=None):
    """(YMM3 after, MXCSR after, the six flags after). The keyword arguments exist for the wrong rules only."""
    rc = (mx >> 13) & 3
    lw = nlw or w
    n = nlanes(e, lw)
    A1, A2, A3 = lanes(y3, lw, n), lanes(y1, lw, n), lanes(src3(e, shape, y2, mem, off, lw if e == "scalar" else w), lw, n)
    _b, _alt, ev, od = (kinds or KINDS)[kind]
    out, fl = [], 0
    for i in range(n):
        np_, nz = ev if i % 2 == 0 else od
        x, y, z = xyz(order or o, A1[i], A2[i], A3[i])
        r, g = lane(lw, rc, np_, nz, x, y, z)
        out.append(r & ((1 << lw) - 1))
        fl |= g
    res = pack(out, lw)
    if e == "scalar":
        res |= y3 & (M128 ^ ((1 << lw) - 1))                 # DEST[127:w] kept; DEST[255:128] zeroed
    return res, mx | fl, f


def textbook_checks(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off):
    """(what, rule, textbook) for every lane's value and flags; the form's whole result is compared as well."""
    got = rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off)
    tb = rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off, lane=lane_textbook)
    rc = (mx >> 13) & 3
    n = nlanes(e, w)
    A1, A2, A3 = lanes(y3, w, n), lanes(y1, w, n), lanes(src3(e, shape, y2, mem, off, w), w, n)
    _b, _alt, ev, od = KINDS[kind]
    checks = [("ymm3", got[0], tb[0]), ("mxcsr", got[1], tb[1])]
    for i in range(n):
        np_, nz = ev if i % 2 == 0 else od
        x, y, z = xyz(o, A1[i], A2[i], A3[i])
        checks.append(("lane %d" % i, lane_rule(w, rc, np_, nz, x, y, z), lane_textbook(w, rc, np_, nz, x, y, z)))
    return checks


# ── WRONG RULES (D435 §4's arms); each must be refused by a row it reaches ──────────────────────────────────────────
def _two_roundings(w, rc, np_, nz, x, y, z):                                            # (a)
    fmt = FMT[w]
    ew, mw = fmt
    p, g1 = B.mul(fmt, B.MODES[rc], x, y)     # ⚠️ mk_rows.mul takes the MODE STRING; arith takes the integer
    if np_ and B.kind(fmt, p) not in ("qnan", "snan"):
        p ^= 1 << (ew + mw)
    r, g2 = B.arith("sub" if nz else "add", fmt, rc, p, z)
    return r, g1 | g2


def _by_position(o):                                                                    # (b)
    def lane(w, rc, np_, nz, x, y, z):
        op1, op2, op3 = {"132": (x, z, y), "213": (y, x, z), "231": (z, x, y)}[o]
        fmt = FMT[w]
        ks = [B.kind(fmt, v) for v in (op1, op2, op3)]
        if any(k in ("qnan", "snan") for k in ks):
            v = [op1, op2, op3][[k in ("qnan", "snan") for k in ks].index(True)]
            return v | (1 << (fmt[1] - 1)), IE if "snan" in ks else 0
        return lane_rule(w, rc, np_, nz, x, y, z)
    return lane


def _ie_on_qnan_invalid(w, rc, np_, nz, x, y, z):                                       # (c)
    r, g = lane_rule(w, rc, np_, nz, x, y, z)
    fmt = FMT[w]
    if {B.kind(fmt, x), B.kind(fmt, y)} == {"inf", "zero"} and B.kind(fmt, z) == "qnan":
        g |= IE
    return r, g


def _negates_nan(w, rc, np_, nz, x, y, z):                                              # (d)
    r, g = lane_rule(w, rc, np_, nz, x, y, z)
    fmt = FMT[w]
    src = next((i for i, v in enumerate((x, y, z)) if B.kind(fmt, v) in ("qnan", "snan")), None)
    if src is not None and ((src < 2 and np_) or (src == 2 and nz)):
        r ^= 1 << (fmt[0] + fmt[1])
    return r, g


def _zero_ignores_rc(w, rc, np_, nz, x, y, z):                                          # (g)
    r, g = lane_rule(w, rc, np_, nz, x, y, z)
    fmt = FMT[w]
    if B.kind(fmt, r) == "zero" and rc == 1 and not ({B.kind(fmt, x), B.kind(fmt, y)} & {"zero"} and B.kind(fmt, z) == "zero"):
        r &= ~(1 << (fmt[0] + fmt[1]))
    return r, g


def _de_beside_ie(w, rc, np_, nz, x, y, z):                                             # (h)
    r, g = lane_rule(w, rc, np_, nz, x, y, z)
    fmt = FMT[w]
    ks = [B.kind(fmt, v) for v in (x, y, z)]
    if g & IE and not any(k in ("qnan", "snan") for k in ks) and "den" in ks:
        g |= DE
    return r, g


def _units(w, np_, nz, x, y, z):
    """(the product's and the addend's signed integer significands, their exponents) of three finite nonzero operands, else None."""
    ew, mw = FMT[w]
    out = []
    for v in (x, y, z):
        e, m = v >> mw & ((1 << ew) - 1), v & ((1 << mw) - 1)
        if e == (1 << ew) - 1 or not (e or m):
            return None
        out.append((-1 if v >> (ew + mw) else 1, m | (1 << mw if e else 0), max(e, 1) - (1 << (ew - 1)) + 1 - mw))
    (sx, mx, ex), (sy, my, ey), (sz, mz, ez) = out
    return sx * sy * (-1 if np_ else 1) * mx * my, ex + ey, sz * (-1 if nz else 1) * mz, ez


def _one_place(w, rc, np_, nz, x, y, z):                                                # (m)
    u = _units(w, np_, nz, x, y, z)
    if u and u[1] == u[3] + 1:                                                         # the addend not shifted under the product: it counts twice
        z += 1 << FMT[w][1]
    return lane_rule(w, rc, np_, nz, x, y, z)


def _minus_one(w, rc, np_, nz, x, y, z):                                                # (n)
    r, g = lane_rule(w, rc, np_, nz, x, y, z)
    u = _units(w, np_, nz, x, y, z)
    if u and abs(u[1] - u[3]) < 3 * FMT[w][1]:
        lo = min(u[1], u[3])
        r ^= (1 << (w - 1)) if (u[0] << (u[1] - lo)) + (u[2] << (u[3] - lo)) == -1 else 0
    return r, g


SWAPPED = dict(KINDS, maddsub=KINDS["msubadd"], msubadd=KINDS["maddsub"])


def w_two(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_two_roundings)
def w_pos(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_by_position(o))
def w_qie(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_ie_on_qnan_invalid)
def w_neg(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_negates_nan)
def w_swap(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, kinds=SWAPPED)
def w_order(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, order="132" if o == "213" else o)
def w_zero(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_zero_ignores_rc)
def w_de(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_de_beside_ie)
def w_place(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_one_place)
def w_minus(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, lane=_minus_one)
def w_pd_ps(kind, o, w, e, shape, *a):
    return rule(kind, o, w, e, shape, *a, nlw=32 if w == 64 else None)


def w_keeps(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off):
    r = rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return ((r[0] | (y3 & (M256 ^ M128))), r[1], r[2]) if e != "vex256" else r


def w_scalar_zeroes(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off):
    r = rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return (r[0] & ((1 << w) - 1), r[1], r[2]) if e == "scalar" else r


def w_lane0(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off):
    r = rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off)
    rc = (mx >> 13) & 3
    _b, _alt, ev, _od = KINDS[kind]
    x, y, z = xyz(o, y3 & ((1 << w) - 1), y1 & ((1 << w) - 1), src3(e, shape, y2, mem, off, w) & ((1 << w) - 1))
    return r[0], mx | lane_rule(w, rc, ev[0], ev[1], x, y, z)[1], r[2]


WRONG = [("(a) two roundings (round(round(x*y) +- z))", w_two),
         ("(b) NaN priority by operand position, not by the digits", w_pos),
         ("(c) IE on 0 * INF + QNaN", w_qie),
         ("(d) the negated forms negate a NaN", w_neg),
         ("(e) maddsub and msubadd swapped", w_swap),
         ("(f) the order digits misread (213 as 132)", w_order),
         ("(g) an exact zero sum ignores RC (+0 under round-down)", w_zero),
         ("(h) DE beside IE on an invalid operation", w_de),
         ("(i) pd and sd read as ps and ss", w_pd_ps),
         ("(j) VEX.128 and scalar forms keep DEST[255:128]", w_keeps),
         ("(k) only lane 0's flags reach MXCSR", w_lane0),
         ("(l) a scalar form zeroes DEST[127:w]", w_scalar_zeroes),
         ("(m) a product one binary place above the addend added as if level with it", w_place),
         ("(n) an exact sum of -1 unit taken as positive", w_minus)]


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def specials(w):
    """Designed lane values: signed zeros and ones, a denormal, the least normal, the largest finite, infinities, QNaNs
    and SNaNs with DISTINCT payloads, 1 - ulp, a small step, and pi."""
    if w == 32:
        return [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x007fffff, 0x00800000, 0x7f7fffff, 0x7f800000,
                0xff800000, 0x7fc00011, 0x7f800022, 0xffc00033, 0x7f800044, 0x3f7fffff, 0x33800000, 0x40490fdb]
    return [0x0000000000000000, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x000fffffffffffff,
            0x0010000000000000, 0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000011,
            0x7ff0000000000022, 0xfff8000000000033, 0x7ff0000000000044, 0x3fefffffffffffff, 0x3ca0000000000000,
            0x400921fb54442d18]


def designed_lanes(w, rng):
    """(x, y, z) cases, each aimed at an arm: NaN priority (b, d), 0*INF + NaN (c), INF - INF and INF * 0 beside a
    denormal (h), an exact zero under every sign pattern (g), double rounding (a), overflow, tininess, both sticky arms."""
    S = specials(w)
    ew, mw = (8, 23) if w == 32 else (11, 52)
    bias = (1 << (ew - 1)) - 1
    one, two = S[2], S[2] + (1 << mw)
    qa, sa, qb, sb2 = S[9], S[10], S[11], S[12]
    den, inf, ninf, zero, nzero = S[4], S[7], S[8], S[0], S[1]
    eps = ((bias - mw) << mw)                               # 2^-mw
    cases = [
        (qa, qb, sa), (one, qa, qb), (qa, one, qb), (one, one, qa), (sa, qa, one), (one, sa, qb), (qa, sb2, one),
        (inf, zero, qa), (zero, ninf, qb), (inf, zero, sa), (inf, den, ninf), (inf, zero, den), (zero, inf, one),
        (one, one, S[3]), (S[3], one, one), (zero, one, zero), (nzero, one, zero), (zero, S[3], nzero),
        (one | 1, one | ((1 << mw) - 1), S[3]),             # 1+ulp times 2-ulp minus 1: the product's low bits survive
        (S[13], two, S[3] | 1),                             # double rounding candidates
        (S[6], two, S[6] | (1 << (w - 1))), (S[6], S[6], one), (S[5], S[13], S[5] | (1 << (w - 1))),
        (S[5], ((bias - 3) << mw) | 0x55, den), (den, S[2], den | (1 << (w - 1))),
        (one, one, eps >> 0), (one | 0x3, one | 0x5, ((bias - 2 * mw - 4) << mw) | 1),   # z far below the product
        (((bias - 2 * mw - 6) << mw) | 0x7, one, one | 0x9),                                   # the product far below z
    ]
    return cases


ROWS = []   # (name, fn, kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off, w3, wmx, wf)


def to_ops(o, x, y, z):
    """The operand positions (op1, op2, op3) that put (x, y, z) where the digits read them."""
    return {"132": (x, z, y), "213": (y, x, z), "231": (z, x, y)}[o]


NEAR = ("x_vfmadd213ss_r", "x_vfmadd213sd_r")


def near(w, rng):
    """D709: two cases (x, y, z) for x*y + z at the limits of the model's one sum that nothing asked (D708, sites 673 and 679): the last place of the product ONE binary place
    above the addend's, drawn until counting the addend twice changes the result; and a sum of exactly -1 unit of the lower last place, so the model's integer sum is -1."""
    ew, mw = FMT[w]
    bias, one = (1 << (ew - 1)) - 1, 1 << mw
    while True:
        x, y = ((bias + rng.randint(-3, 3)) << mw | rng.getrandbits(mw) for _ in range(2))
        z = ((x >> mw) + (y >> mw) - bias - mw - 1) << mw | rng.getrandbits(mw)
        if lane_rule(w, 0, 0, 0, x, y, z) != _one_place(w, 0, 0, 0, x, y, z):
            break
    while True:
        a = one | rng.getrandbits(mw) | 1
        b = one | -pow(a, -1, one) % one                                   # a * b = -1 modulo 2^mw
        q = (a * b + 1) >> mw
        if q < 2 * one:
            break
    ea, eb = (bias + rng.randint(-3, 3) for _ in range(2))
    return [(x, y, z), (ea << mw | a - one, eb << mw | b - one, 1 << (w - 1) | (ea + eb - bias) << mw | q - one)]


def build():
    ROWS.clear()
    for k, (fn, mn, kind, o, w, e, shape, _bs) in enumerate(OPS):
        rng = random.Random(435000 + k)
        D = designed_lanes(w, rng)
        n = nlanes(e, w)
        nrows = 12 if e == "scalar" else 6
        for i in range(nrows):
            if e == "scalar":
                cases = [D[(i * 7 + k) % len(D)]] if i < 10 else [(rng.getrandbits(w), rng.getrandbits(w), rng.getrandbits(w))]
            elif i < 4:
                cases = [D[(i * n + j + k) % len(D)] for j in range(n)]
            elif i == 4:
                cases = [(D[18][0] ^ rng.getrandbits(4), D[18][1] ^ rng.getrandbits(4), D[18][2]) for _j in range(n)]
            else:
                cases = [(rng.getrandbits(w), rng.getrandbits(w), rng.getrandbits(w)) for _j in range(n)]
            ops = [to_ops(o, *c) for c in cases]
            A1, A2, A3 = [t[0] for t in ops], [t[1] for t in ops], [t[2] for t in ops]
            L = w if e == "scalar" else width(e)
            y3 = (rng.getrandbits(256) | (1 << 255)) & ~((1 << L) - 1) | pack(A1, w)
            y1 = (rng.getrandbits(256) & ~((1 << L) - 1)) | pack(A2, w)
            y2 = (rng.getrandbits(256) & ~((1 << L) - 1)) | pack(A3, w)
            mem = rng.getrandbits(512)
            off = 0 if i % 2 == 0 else 5
            if shape == "m":
                mem = (mem & ~(((1 << L) - 1) << (8 * off))) | (pack(A3, w) << (8 * off))
            f = ARITH if i % 2 else rng.getrandbits(12) & ARITH
            mx = MX | ((i % 4) << 13)
            name = "%s_s%d" % (fn[2:], i)
            for what, r, t in textbook_checks(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off):
                if r != t:
                    raise SystemExit("mk_fma_rows: ⛔ row %s %s: the rule gives %s, the textbook %s" % (
                        name, what, r if isinstance(r, tuple) else "%x" % r, t if isinstance(t, tuple) else "%x" % t))
            ROWS.append((name, fn, kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off)
                        + rule(kind, o, w, e, shape, y1, y2, y3, f, mx, mem, off))
    for fn in NEAR:                                                        # after every older row, from streams of their own
        kind, o, w, e, shape = next(t[2:7] for t in OPS if t[0] == fn)
        rng = random.Random("near_" + fn)
        for i, c in enumerate(near(w, rng)):
            y3, y1, y2 = (rng.getrandbits(256) >> w << w | v for v in to_ops(o, *c))
            a = (kind, o, w, e, shape, y1, y2, y3, ARITH if i else 0, MX, rng.getrandbits(512), 0)
            if any(r != t for _what, r, t in textbook_checks(*a)):
                raise SystemExit("mk_fma_rows: ⛔ row %s_near%d: the rule and the textbook disagree" % (fn[2:], i))
            ROWS.append(("%s_near%d" % (fn[2:], i), fn) + a + rule(*a))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(*r[2:14]) != tuple(r[14:17])]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


# clang's bytes for every function's instruction: MEASURED by oracle_availability.encode_forms (`--clang` rewrites it)
CLANG = {   # MEASURED by oracle_availability.encode_forms at generation, written by script, never typed
    'x_vfmadd132ps128_r': 'c4e27198da',
    'x_vfmadd132ps128_m': 'c4e271981b',
    'x_vfmadd132ps256_r': 'c4e27598da',
    'x_vfmadd132ps256_m': 'c4e275981b',
    'x_vfmadd132ss_r': 'c4e27199da',
    'x_vfmadd132ss_m': 'c4e271991b',
    'x_vfmadd132pd128_r': 'c4e2f198da',
    'x_vfmadd132pd128_m': 'c4e2f1981b',
    'x_vfmadd132pd256_r': 'c4e2f598da',
    'x_vfmadd132pd256_m': 'c4e2f5981b',
    'x_vfmadd132sd_r': 'c4e2f199da',
    'x_vfmadd132sd_m': 'c4e2f1991b',
    'x_vfmadd213ps128_r': 'c4e271a8da',
    'x_vfmadd213ps128_m': 'c4e271a81b',
    'x_vfmadd213ps256_r': 'c4e275a8da',
    'x_vfmadd213ps256_m': 'c4e275a81b',
    'x_vfmadd213ss_r': 'c4e271a9da',
    'x_vfmadd213ss_m': 'c4e271a91b',
    'x_vfmadd213pd128_r': 'c4e2f1a8da',
    'x_vfmadd213pd128_m': 'c4e2f1a81b',
    'x_vfmadd213pd256_r': 'c4e2f5a8da',
    'x_vfmadd213pd256_m': 'c4e2f5a81b',
    'x_vfmadd213sd_r': 'c4e2f1a9da',
    'x_vfmadd213sd_m': 'c4e2f1a91b',
    'x_vfmadd231ps128_r': 'c4e271b8da',
    'x_vfmadd231ps128_m': 'c4e271b81b',
    'x_vfmadd231ps256_r': 'c4e275b8da',
    'x_vfmadd231ps256_m': 'c4e275b81b',
    'x_vfmadd231ss_r': 'c4e271b9da',
    'x_vfmadd231ss_m': 'c4e271b91b',
    'x_vfmadd231pd128_r': 'c4e2f1b8da',
    'x_vfmadd231pd128_m': 'c4e2f1b81b',
    'x_vfmadd231pd256_r': 'c4e2f5b8da',
    'x_vfmadd231pd256_m': 'c4e2f5b81b',
    'x_vfmadd231sd_r': 'c4e2f1b9da',
    'x_vfmadd231sd_m': 'c4e2f1b91b',
    'x_vfmsub132ps128_r': 'c4e2719ada',
    'x_vfmsub132ps128_m': 'c4e2719a1b',
    'x_vfmsub132ps256_r': 'c4e2759ada',
    'x_vfmsub132ps256_m': 'c4e2759a1b',
    'x_vfmsub132ss_r': 'c4e2719bda',
    'x_vfmsub132ss_m': 'c4e2719b1b',
    'x_vfmsub132pd128_r': 'c4e2f19ada',
    'x_vfmsub132pd128_m': 'c4e2f19a1b',
    'x_vfmsub132pd256_r': 'c4e2f59ada',
    'x_vfmsub132pd256_m': 'c4e2f59a1b',
    'x_vfmsub132sd_r': 'c4e2f19bda',
    'x_vfmsub132sd_m': 'c4e2f19b1b',
    'x_vfmsub213ps128_r': 'c4e271aada',
    'x_vfmsub213ps128_m': 'c4e271aa1b',
    'x_vfmsub213ps256_r': 'c4e275aada',
    'x_vfmsub213ps256_m': 'c4e275aa1b',
    'x_vfmsub213ss_r': 'c4e271abda',
    'x_vfmsub213ss_m': 'c4e271ab1b',
    'x_vfmsub213pd128_r': 'c4e2f1aada',
    'x_vfmsub213pd128_m': 'c4e2f1aa1b',
    'x_vfmsub213pd256_r': 'c4e2f5aada',
    'x_vfmsub213pd256_m': 'c4e2f5aa1b',
    'x_vfmsub213sd_r': 'c4e2f1abda',
    'x_vfmsub213sd_m': 'c4e2f1ab1b',
    'x_vfmsub231ps128_r': 'c4e271bada',
    'x_vfmsub231ps128_m': 'c4e271ba1b',
    'x_vfmsub231ps256_r': 'c4e275bada',
    'x_vfmsub231ps256_m': 'c4e275ba1b',
    'x_vfmsub231ss_r': 'c4e271bbda',
    'x_vfmsub231ss_m': 'c4e271bb1b',
    'x_vfmsub231pd128_r': 'c4e2f1bada',
    'x_vfmsub231pd128_m': 'c4e2f1ba1b',
    'x_vfmsub231pd256_r': 'c4e2f5bada',
    'x_vfmsub231pd256_m': 'c4e2f5ba1b',
    'x_vfmsub231sd_r': 'c4e2f1bbda',
    'x_vfmsub231sd_m': 'c4e2f1bb1b',
    'x_vfnmadd132ps128_r': 'c4e2719cda',
    'x_vfnmadd132ps128_m': 'c4e2719c1b',
    'x_vfnmadd132ps256_r': 'c4e2759cda',
    'x_vfnmadd132ps256_m': 'c4e2759c1b',
    'x_vfnmadd132ss_r': 'c4e2719dda',
    'x_vfnmadd132ss_m': 'c4e2719d1b',
    'x_vfnmadd132pd128_r': 'c4e2f19cda',
    'x_vfnmadd132pd128_m': 'c4e2f19c1b',
    'x_vfnmadd132pd256_r': 'c4e2f59cda',
    'x_vfnmadd132pd256_m': 'c4e2f59c1b',
    'x_vfnmadd132sd_r': 'c4e2f19dda',
    'x_vfnmadd132sd_m': 'c4e2f19d1b',
    'x_vfnmadd213ps128_r': 'c4e271acda',
    'x_vfnmadd213ps128_m': 'c4e271ac1b',
    'x_vfnmadd213ps256_r': 'c4e275acda',
    'x_vfnmadd213ps256_m': 'c4e275ac1b',
    'x_vfnmadd213ss_r': 'c4e271adda',
    'x_vfnmadd213ss_m': 'c4e271ad1b',
    'x_vfnmadd213pd128_r': 'c4e2f1acda',
    'x_vfnmadd213pd128_m': 'c4e2f1ac1b',
    'x_vfnmadd213pd256_r': 'c4e2f5acda',
    'x_vfnmadd213pd256_m': 'c4e2f5ac1b',
    'x_vfnmadd213sd_r': 'c4e2f1adda',
    'x_vfnmadd213sd_m': 'c4e2f1ad1b',
    'x_vfnmadd231ps128_r': 'c4e271bcda',
    'x_vfnmadd231ps128_m': 'c4e271bc1b',
    'x_vfnmadd231ps256_r': 'c4e275bcda',
    'x_vfnmadd231ps256_m': 'c4e275bc1b',
    'x_vfnmadd231ss_r': 'c4e271bdda',
    'x_vfnmadd231ss_m': 'c4e271bd1b',
    'x_vfnmadd231pd128_r': 'c4e2f1bcda',
    'x_vfnmadd231pd128_m': 'c4e2f1bc1b',
    'x_vfnmadd231pd256_r': 'c4e2f5bcda',
    'x_vfnmadd231pd256_m': 'c4e2f5bc1b',
    'x_vfnmadd231sd_r': 'c4e2f1bdda',
    'x_vfnmadd231sd_m': 'c4e2f1bd1b',
    'x_vfnmsub132ps128_r': 'c4e2719eda',
    'x_vfnmsub132ps128_m': 'c4e2719e1b',
    'x_vfnmsub132ps256_r': 'c4e2759eda',
    'x_vfnmsub132ps256_m': 'c4e2759e1b',
    'x_vfnmsub132ss_r': 'c4e2719fda',
    'x_vfnmsub132ss_m': 'c4e2719f1b',
    'x_vfnmsub132pd128_r': 'c4e2f19eda',
    'x_vfnmsub132pd128_m': 'c4e2f19e1b',
    'x_vfnmsub132pd256_r': 'c4e2f59eda',
    'x_vfnmsub132pd256_m': 'c4e2f59e1b',
    'x_vfnmsub132sd_r': 'c4e2f19fda',
    'x_vfnmsub132sd_m': 'c4e2f19f1b',
    'x_vfnmsub213ps128_r': 'c4e271aeda',
    'x_vfnmsub213ps128_m': 'c4e271ae1b',
    'x_vfnmsub213ps256_r': 'c4e275aeda',
    'x_vfnmsub213ps256_m': 'c4e275ae1b',
    'x_vfnmsub213ss_r': 'c4e271afda',
    'x_vfnmsub213ss_m': 'c4e271af1b',
    'x_vfnmsub213pd128_r': 'c4e2f1aeda',
    'x_vfnmsub213pd128_m': 'c4e2f1ae1b',
    'x_vfnmsub213pd256_r': 'c4e2f5aeda',
    'x_vfnmsub213pd256_m': 'c4e2f5ae1b',
    'x_vfnmsub213sd_r': 'c4e2f1afda',
    'x_vfnmsub213sd_m': 'c4e2f1af1b',
    'x_vfnmsub231ps128_r': 'c4e271beda',
    'x_vfnmsub231ps128_m': 'c4e271be1b',
    'x_vfnmsub231ps256_r': 'c4e275beda',
    'x_vfnmsub231ps256_m': 'c4e275be1b',
    'x_vfnmsub231ss_r': 'c4e271bfda',
    'x_vfnmsub231ss_m': 'c4e271bf1b',
    'x_vfnmsub231pd128_r': 'c4e2f1beda',
    'x_vfnmsub231pd128_m': 'c4e2f1be1b',
    'x_vfnmsub231pd256_r': 'c4e2f5beda',
    'x_vfnmsub231pd256_m': 'c4e2f5be1b',
    'x_vfnmsub231sd_r': 'c4e2f1bfda',
    'x_vfnmsub231sd_m': 'c4e2f1bf1b',
    'x_vfmaddsub132ps128_r': 'c4e27196da',
    'x_vfmaddsub132ps128_m': 'c4e271961b',
    'x_vfmaddsub132ps256_r': 'c4e27596da',
    'x_vfmaddsub132ps256_m': 'c4e275961b',
    'x_vfmaddsub132pd128_r': 'c4e2f196da',
    'x_vfmaddsub132pd128_m': 'c4e2f1961b',
    'x_vfmaddsub132pd256_r': 'c4e2f596da',
    'x_vfmaddsub132pd256_m': 'c4e2f5961b',
    'x_vfmaddsub213ps128_r': 'c4e271a6da',
    'x_vfmaddsub213ps128_m': 'c4e271a61b',
    'x_vfmaddsub213ps256_r': 'c4e275a6da',
    'x_vfmaddsub213ps256_m': 'c4e275a61b',
    'x_vfmaddsub213pd128_r': 'c4e2f1a6da',
    'x_vfmaddsub213pd128_m': 'c4e2f1a61b',
    'x_vfmaddsub213pd256_r': 'c4e2f5a6da',
    'x_vfmaddsub213pd256_m': 'c4e2f5a61b',
    'x_vfmaddsub231ps128_r': 'c4e271b6da',
    'x_vfmaddsub231ps128_m': 'c4e271b61b',
    'x_vfmaddsub231ps256_r': 'c4e275b6da',
    'x_vfmaddsub231ps256_m': 'c4e275b61b',
    'x_vfmaddsub231pd128_r': 'c4e2f1b6da',
    'x_vfmaddsub231pd128_m': 'c4e2f1b61b',
    'x_vfmaddsub231pd256_r': 'c4e2f5b6da',
    'x_vfmaddsub231pd256_m': 'c4e2f5b61b',
    'x_vfmsubadd132ps128_r': 'c4e27197da',
    'x_vfmsubadd132ps128_m': 'c4e271971b',
    'x_vfmsubadd132ps256_r': 'c4e27597da',
    'x_vfmsubadd132ps256_m': 'c4e275971b',
    'x_vfmsubadd132pd128_r': 'c4e2f197da',
    'x_vfmsubadd132pd128_m': 'c4e2f1971b',
    'x_vfmsubadd132pd256_r': 'c4e2f597da',
    'x_vfmsubadd132pd256_m': 'c4e2f5971b',
    'x_vfmsubadd213ps128_r': 'c4e271a7da',
    'x_vfmsubadd213ps128_m': 'c4e271a71b',
    'x_vfmsubadd213ps256_r': 'c4e275a7da',
    'x_vfmsubadd213ps256_m': 'c4e275a71b',
    'x_vfmsubadd213pd128_r': 'c4e2f1a7da',
    'x_vfmsubadd213pd128_m': 'c4e2f1a71b',
    'x_vfmsubadd213pd256_r': 'c4e2f5a7da',
    'x_vfmsubadd213pd256_m': 'c4e2f5a71b',
    'x_vfmsubadd231ps128_r': 'c4e271b7da',
    'x_vfmsubadd231ps128_m': 'c4e271b71b',
    'x_vfmsubadd231ps256_r': 'c4e275b7da',
    'x_vfmsubadd231ps256_m': 'c4e275b71b',
    'x_vfmsubadd231pd128_r': 'c4e2f1b7da',
    'x_vfmsubadd231pd128_m': 'c4e2f1b71b',
    'x_vfmsubadd231pd256_r': 'c4e2f5b7da',
    'x_vfmsubadd231pd256_m': 'c4e2f5b71b',
}


def asm_line(fn, mn, e, shape):
    reg = "%ymm" if e == "vex256" else "%xmm"
    s3 = ("%s2" % reg) if shape == "r" else "(%rbx)"
    return "%s %s, %s1, %s3" % (mn, s3, reg, reg)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    bad = [fn for fn, *_r, bs in OPS if CLANG.get(fn) != bs]
    say(len(CLANG) == len(OPS) == 192 and not bad,
        "the SDM derivation gives clang's bytes for all %d functions%s" % (len(OPS), (": %s" % bad[:5]) if bad else ""))
    build()
    say(len(ROWS) == sum(12 if o[5] == "scalar" else 6 for o in OPS) + 4, "%d rows over %d functions, 4 of them near rows" % (len(ROWS), len(OPS)))
    for what, rl, i in (("(m)", w_place, 0), ("(n)", w_minus, 1)):
        say(disagreements(rl) == ["%s_near%d" % (fn[2:], i) for fn in NEAR], "%s is refused by its two near rows and by no other (D709)" % what)
    nchk = sum(len(textbook_checks(*r[2:14])) for r in ROWS)
    say(nchk > 3000, "the textbook re-derived %d lane results and form results, every one equal to the rule" % nchk)
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    # ⭐ THE FUSED SIGNATURE: x = y = 1 + 2^-30, z = -(1 + 2^-29). x*y = 1 + 2^-29 + 2^-60 exactly, so one rounding
    # returns 2^-60 EXACTLY (no flag), while two roundings round x*y to 1 + 2^-29 first and return +0 with PE.
    r1 = lane_rule(64, 0, 0, 0, 0x3ff0000000400000, 0x3ff0000000400000, 0xbff0000000800000)
    r2 = _two_roundings(64, 0, 0, 0, 0x3ff0000000400000, 0x3ff0000000400000, 0xbff0000000800000)
    say(r1 == (0x3c30000000000000, 0) and r2 == (0, PE),
        "the rule: (1+2^-30)^2 - (1+2^-29) is 2^-60 exactly, where two roundings give +0 with PE: %x %x · %x %x" % (
            r1 + r2))
    say(lane_rule(32, 0, 0, 0, 0x7f800000, 0x00000000, 0x7fc00011) == (0x7fc00011, 0)
        and lane_rule(32, 0, 0, 0, 0x7f800000, 0x00000000, 0x3f800000) == (0xffc00000, IE),
        "the rule: INF * 0 + QNaN is that QNaN with NO IE; INF * 0 + 1 is the indefinite with IE")
    try:
        committed = open(os.path.join(HERE, "fma_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed fma_ops.S equals `--asm`")
    print("✅ mk_fma_rows selftest" if ok else "⛔ mk_fma_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/fma_ops.S — D435 set AG: FMA3 (VFMADD/VFMSUB/VFNMADD/VFNMSUB/VFMADDSUB/VFMSUBADD {132,213,231} {PS,PD} at
   VEX.128 and VEX.256, and VFMADD/VFMSUB/VFNMADD/VFNMSUB {132,213,231} {SS,SD}, register and memory), in D361's frame
   (copied below unchanged from `vexsiln_ops.S`), so `fma_probe.c` runs them against `fma_rows.h`: YMM3 = DEST = operand
   1, YMM1 = operand 2 (VEX.vvvv), YMM2 (a register form) or RBX = &mem[off] (a memory form) = operand 3. GENERATED by
   `mk_fma_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run unless each
   function's bytes are the ones the generator declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, _kind, _o, _w, e, shape, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, asm_line(fn, mn, e, shape), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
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
            print("%-28s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        bad = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-58s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_fma_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _k, _o, _w, _e, _s, y1, y2, y3, f, mx, mem, off, w3, wmx, wf in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0xdeadbeefcafef00dULL, {%s}, %d, {%s}, '
              '0xdeadbeefcafef00dULL, 0x%04x, 0x%03x},' % (
                  name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, mx, q(mem, 8), off, q(w3, 4), wmx, wf & ARITH))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, *_r, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
