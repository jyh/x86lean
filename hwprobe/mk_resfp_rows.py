#!/usr/bin/env python3
"""hwprobe/mk_resfp_rows.py — D437 set AK2: the floating-point half of the cheap residue's part B, the rows the x86-64
referee runs, with expectations DERIVED HERE (never from x86isa, never from x86lean).

THE FORMS (x86isa refuses all of them under both CR4 arms, D437 §1):
  minmax  VMINPS / VMINPD / VMAXPS / VMAXPD (VEX 0F 5D / 5F, pp 00 / 01) at VEX.128 and VEX.256; the m256 source of
          VMINPS and VMINPD (the corpus's memory shapes)
  div     VDIVPS / VDIVPD (VEX 0F 5E) at VEX.128 and VEX.256
  hadd    HADDPS (F2 0F 7C, legacy: DEST is SRC1, DEST[255:128] KEPT) and VHADDPS at VEX.128 and VEX.256
THE FRAME is D361's (`vexsiln_ops.S`'s PRE/POST, copied unchanged): YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 or RBX =
&mem[off], YMM3 = DEST (and, for legacy HADDPS, SRC1). The probe is set AF's (`vexfp_probe.c`), compiled against
`resfp_rows.h`: it expects YMM3, MXCSR and the six flags, and holds YMM1, YMM2, RAX and the buffer unchanged.

THE RULE is `mk_rows.py`'s, the one the LEGACY twins were refereed by on silicon, per lane: `fmin` (MINSD's rule: the
SOURCE when the destination is not strictly less, so on a NaN or a pair of zeros; IE on any NaN, DE), its mirror for MAX,
`arith("div")` and `arith("add")`, LANE-OR. HADDPS pairs ADJACENT lanes of each source, the LOW element first:
DEST[31:0] := SRC1[31:0] + SRC1[63:32], DEST[63:32] := SRC1[95:64] + SRC1[127:96], DEST[95:64] := SRC2[31:0] +
SRC2[63:32], DEST[127:96] := SRC2[95:64] + SRC2[127:96]; VHADDPS.256 the same in each 128-bit half. The first addend
decides which NaN a two-NaN pair returns, and SILICON decided it (D437 §9): this generator first put the HIGH element
first, from an unread recollection of the SDM's pseudo-code, and on hwprobe 46901559054 all nine rows with two NaNs in a
pair disagreed on Intel and AMD alike, each equal to the low-first arm. Rows 6 and 7 of each HADDPS function carry two
different NaNs in every pair; arm (f) is now the high-first rule.
THE SECOND DERIVATION (`textbook`) re-derives every finite lane from exact rationals (`exact_round`, IEEE 754 §4.3,
written here and calling nothing in mk_rows) and MIN/MAX from the decoded values, with the SOURCE returned on a NaN or a
pair of zeros; `build` REFUSES a row on which the two differ.

Usage: mk_resfp_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]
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

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80
IE, DE = B.IE, B.DE
FMT = {32: B.F32, 64: B.F64}
PLANT_ROW = "vminps256_r_s3"


def vex2(L, pp, op, shape):
    """C5, then R̄ vvvv̄ L pp with vvvv = 1 (YMM1), the opcode, ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX])."""
    return "c5%02x%02x%s" % (0x80 | ((~1 & 0xf) << 3) | (L << 2) | pp, op, "da" if shape == "r" else "1b")


OPS = []   # (function, mnemonic, family, lane bits, encoding class, shape, declared bytes)
for _base, _op in (("vmin", 0x5d), ("vmax", 0x5f)):
    for _w, _sfx, _pp in ((32, "ps", 0), (64, "pd", 1)):
        _mn = _base + _sfx
        for _L in (0, 1):
            OPS.append(("x_%s%d_r" % (_mn, 256 if _L else 128), _mn, "minmax", _w, "vex256" if _L else "vex128", "r",
                        vex2(_L, _pp, _op, "r")))
        if _base == "vmin":
            OPS.append(("x_%s256_m" % _mn, _mn, "minmax", _w, "vex256", "m", vex2(1, _pp, _op, "m")))
for _w, _sfx, _pp in ((32, "ps", 0), (64, "pd", 1)):
    for _L in (0, 1):
        OPS.append(("x_vdiv%s%d_r" % (_sfx, 256 if _L else 128), "vdiv" + _sfx, "div", _w, "vex256" if _L else "vex128",
                    "r", vex2(_L, _pp, 0x5e, "r")))
OPS.append(("x_haddps_r", "haddps", "hadd", 32, "legacy", "r", "f20f7cda"))
for _L in (0, 1):
    OPS.append(("x_vhaddps%d_r" % (256 if _L else 128), "vhaddps", "hadd", 32, "vex256" if _L else "vex128", "r",
                vex2(_L, 3, 0x7c, "r")))


def lanes(v, w, n):
    return [(v >> (w * i)) & ((1 << w) - 1) for i in range(n)]


def pack(xs, w):
    return sum((x & ((1 << w) - 1)) << (w * i) for i, x in enumerate(xs))


def width(e):
    return 256 if e == "vex256" else 128


def src2(shape, y2, mem, off, nbits):
    return (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nbits) - 1)


def fmax(fmt, a, b):
    """MAXSD/MAXSS: DEST > SRC ? DEST : SRC, so a NaN or a pair of zeros returns SRC; IE on any NaN, DE (fmin's mirror)."""
    ks = (B.kind(fmt, a), B.kind(fmt, b))
    r = a if B.fcmp(fmt, a, b) == "gt" else b
    return r, (IE if ("snan" in ks or "qnan" in ks) else 0) | B.de_flag(fmt, a, b)


def lane_rule(mn, w, rc, a, b):
    fmt = FMT[w]
    if mn.startswith("vmin"):
        return B.fmin(fmt, a, b)
    if mn.startswith("vmax"):
        return fmax(fmt, a, b)
    if mn.startswith("vdiv"):
        return B.arith("div", fmt, rc, a, b)
    return B.arith("add", fmt, rc, a, b)


def hadd_pairs(A, Bv, swap=False, cross=False):
    """The (first addend, second addend) of each output lane of one 128-bit unit: SRC1's pairs, then SRC2's."""
    if cross:
        A, Bv = Bv, A
    ps = [(A[0], A[1]), (A[2], A[3]), (Bv[0], Bv[1]), (Bv[2], Bv[3])]
    return [(y, x) for x, y in ps] if swap else ps


def rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, laneop=None, hswap=False, hcross=False):
    """(YMM3 after, MXCSR after, the six flags after)."""
    rc = (mx >> 13) & 3
    L = width(e)
    first = y3 if e == "legacy" else y1
    S2 = src2(shape, y2, mem, off, L)
    out, fl = [], 0
    if fam == "hadd":
        for u in range(L // 128):
            A, Bv = lanes(first >> (128 * u), 32, 4), lanes(S2 >> (128 * u), 32, 4)
            for x, y in hadd_pairs(A, Bv, hswap, hcross):
                r, g = lane_rule(mn, 32, rc, x, y)
                out.append(r)
                fl |= g
        res = pack(out, 32) & ((1 << L) - 1)
    else:
        n = L // w
        A, Bv = lanes(first, w, n), lanes(S2, w, n)
        for i in range(n):
            r, g = (laneop or lane_rule)(mn, w, rc, A[i], Bv[i])
            out.append(r)
            fl |= g
        res = pack(out, w)
    if e == "legacy":
        res |= y3 & (M256 ^ M128)
    return res, mx | fl, f


# ── THE SECOND DERIVATION: exact rationals rounded HERE (IEEE 754 §4.3), nothing from mk_rows ──────────────────────
def decode(w, x):
    """The value of a finite lane, None for an infinity or a NaN; and whether it is a NaN."""
    ew, mw = (8, 23) if w == 32 else (11, 52)
    s, e, m = x >> (w - 1), (x >> mw) & ((1 << ew) - 1), x & ((1 << mw) - 1)
    bias = (1 << (ew - 1)) - 1
    if e == (1 << ew) - 1:
        return None
    v = Fraction(m, 1 << (mw + bias - 1)) if e == 0 else Fraction((1 << mw) | m, 1 << mw) * Fraction(2) ** (e - bias)
    return -v if s else v


def is_nan(w, x):
    ew, mw = (8, 23) if w == 32 else (11, 52)
    return (x >> mw) & ((1 << ew) - 1) == (1 << ew) - 1 and x & ((1 << mw) - 1) != 0


def exact_round(w, rc, v):
    """Round the exact non-zero rational v to the format w at mode rc (0 nearest, 1 down, 2 up, 3 zero); the bits."""
    ew, mw = (8, 23) if w == 32 else (11, 52)
    bias = (1 << (ew - 1)) - 1
    neg = v < 0
    mag = -v if neg else v
    k = mag.numerator.bit_length() - mag.denominator.bit_length()
    if Fraction(2) ** k > mag:
        k -= 1
    q = max(k, 1 - bias) - mw
    n = mag / Fraction(2) ** q
    fl, frac = n.numerator // n.denominator, n - n.numerator // n.denominator
    up = (frac > Fraction(1, 2) or (frac == Fraction(1, 2) and fl % 2)) if rc == 0 else \
        (False if rc == 3 or frac == 0 else (neg if rc == 1 else not neg))
    m = fl + (1 if up and frac else 0)
    sg = 1 << (w - 1) if neg else 0
    if m >> (mw + 1):
        m >>= 1
        q += 1
    if m == 0:
        return sg
    e = q + mw + bias if m >> mw else 0
    if e >= (1 << ew) - 1:
        away = rc == 0 or (rc == 2 and not neg) or (rc == 1 and neg)
        return sg | ((((1 << ew) - 1) << mw) if away else ((((1 << ew) - 2) << mw) | ((1 << mw) - 1)))
    return sg | (e << mw) | (m & ((1 << mw) - 1))


def tb_lane(mn, w, rc, a, b):
    """A lane's VALUE by the textbook, or None where it has no say (an infinity operand of div/add, an exact zero)."""
    if mn.startswith(("vmin", "vmax")):
        if is_nan(w, a) or is_nan(w, b):
            return b
        va, vb = decode(w, a), decode(w, b)
        inf = 1 << 4000                                   # an infinity compares beyond every finite value
        va = va if va is not None else (-inf if a >> (w - 1) else inf)
        vb = vb if vb is not None else (-inf if b >> (w - 1) else inf)
        if va == 0 and vb == 0:
            return b
        better = va < vb if mn.startswith("vmin") else va > vb
        return a if better else b
    va, vb = decode(w, a), decode(w, b)
    if va is None or vb is None:
        return None
    if mn.startswith("vdiv"):
        if vb == 0 or va == 0:
            return None
        return exact_round(w, rc, va / vb)
    s = va + vb
    return None if s == 0 else exact_round(w, rc, s)


def textbook(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):
    """Every lane the textbook has a say on: (what, the rule's value, the textbook's value)."""
    rc = (mx >> 13) & 3
    got = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    L = width(e)
    first = y3 if e == "legacy" else y1
    S2 = src2(shape, y2, mem, off, L)
    checks = []
    if fam == "hadd":
        R = lanes(got[0], 32, L // 32)
        for u in range(L // 128):
            A, Bv = lanes(first >> (128 * u), 32, 4), lanes(S2 >> (128 * u), 32, 4)
            # the pairs by POSITION, read from the SDM's table rather than from `hadd_pairs`
            for j, (x, y) in enumerate(((A[0], A[1]), (A[2], A[3]), (Bv[0], Bv[1]), (Bv[2], Bv[3]))):
                t = tb_lane(mn, 32, rc, x, y)
                if t is not None:
                    checks.append(("lane %d" % (4 * u + j), R[4 * u + j], t))
        return checks
    n = L // w
    A, Bv, R = lanes(first, w, n), lanes(S2, w, n), lanes(got[0], w, n)
    for i in range(n):
        t = tb_lane(mn, w, rc, A[i], Bv[i])
        if t is not None:
            checks.append(("lane %d" % i, R[i], t))
    return checks


# ── THE WRONG RULES each row set must refuse ─────────────────────────────────────────────────────────────────────────
def w_dest_on_nan(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):       # (a) min/max returning SRC1 on a NaN/zeros
    if fam != "minmax":
        return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)

    def lop(m, w_, rc, a, b):
        r, g = lane_rule(m, w_, rc, a, b)
        unord = B.fcmp(FMT[w_], a, b) == "unord"
        both0 = B.kind(FMT[w_], a) == "zero" and B.kind(FMT[w_], b) == "zero"
        return (a if (unord or both0) else r), g
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, laneop=lop)


def w_max_as_min(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):        # (b) MAX computed as MIN
    return rule(fam, mn.replace("vmax", "vmin"), w, e, shape, y1, y2, y3, f, mx, mem, off)


def w_pd_as_ps(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):          # (c) a pd form at binary32 lanes
    return rule(fam, mn, 32, e, shape, y1, y2, y3, f, mx, mem, off)


def w_vex_keeps(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):         # (d) VEX.128 keeps DEST[255:128]
    r = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return ((r[0] | (y3 & (M256 ^ M128))), r[1], r[2]) if e == "vex128" else r


def w_lane0_flags(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):       # (e) only lane 0's flags reach MXCSR
    r = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    rc = (mx >> 13) & 3
    first = y3 if e == "legacy" else y1
    S2 = src2(shape, y2, mem, off, width(e))
    if fam == "hadd":
        g = lane_rule(mn, 32, rc, lanes(first, 32, 2)[1], lanes(first, 32, 2)[0])[1]
    else:
        g = lane_rule(mn, w, rc, first & ((1 << w) - 1), S2 & ((1 << w) - 1))[1]
    return r[0], mx | g, r[2]


def w_hadd_swapped(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):      # (f) HADDPS adding high + low
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, hswap=True)


def w_hadd_sources(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):      # (g) HADDPS with SRC1 and SRC2 exchanged
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, hcross=True)


def w_hadd_cross(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):        # (h) VHADDPS.256 pairing across halves
    if fam == "hadd" and e == "vex256":
        return _hadd256_cross(mn, y1, y2, y3, f, mx)
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)


def _hadd256_cross(mn, y1, y2, y3, f, mx):
    """VHADDPS.256 as if one 256-bit unit: SRC1's four pairs, then SRC2's four."""
    rc = (mx >> 13) & 3
    A, Bv = lanes(y1, 32, 8), lanes(y2, 32, 8)
    out, fl = [], 0
    for x, y in [(A[2 * i], A[2 * i + 1]) for i in range(4)] + [(Bv[2 * i], Bv[2 * i + 1]) for i in range(4)]:
        r, g = lane_rule(mn, 32, rc, x, y)
        out.append(r)
        fl |= g
    return pack(out, 32), mx | fl, f


def w_div_reversed(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):      # (i) VDIV with the operands reversed
    if fam != "div":
        return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off,
                laneop=lambda m, w_, rc, a, b: lane_rule(m, w_, rc, b, a))


def w_snan_only(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):         # (j) min/max IE on an SNaN only
    if fam != "minmax":
        return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)

    def lop(m, w_, rc, a, b):
        r, g = lane_rule(m, w_, rc, a, b)
        ks = (B.kind(FMT[w_], a), B.kind(FMT[w_], b))
        return r, (g & ~IE) | (IE if "snan" in ks else 0)
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, laneop=lop)


WRONG = [("(a) min/max returning SRC1 on a NaN or two zeros", w_dest_on_nan), ("(b) MAX computed as MIN", w_max_as_min),
         ("(c) pd read as ps", w_pd_as_ps), ("(d) VEX.128 keeps DEST[255:128]", w_vex_keeps),
         ("(e) only lane 0's flags reach MXCSR", w_lane0_flags), ("(f) HADDPS adding high + low", w_hadd_swapped),
         ("(g) HADDPS with SRC1 and SRC2 exchanged", w_hadd_sources), ("(h) VHADDPS.256 pairing across halves",
                                                                      w_hadd_cross),
         ("(i) VDIV with the operands reversed", w_div_reversed), ("(j) min/max raising IE on an SNaN only", w_snan_only)]


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def specials(w):
    """Signed zeros and ones, a denormal, the largest finite, infinities, a QNaN and an SNaN, an inexact pair, the
    smallest normal and a negative one, pi and -pi (D434's set)."""
    if w == 32:
        return [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x007fffff, 0x7f7fffff, 0x7f800000, 0xff800000,
                0x7fc00000, 0x7f800123, 0x3f7fffff, 0x33800000, 0x00800000, 0x80800001, 0x40490fdb, 0xc0490fdb]
    return [0x0000000000000000, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x000fffffffffffff,
            0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000789,
            0x3fefffffffffffff, 0x3ca0000000000000, 0x0010000000000000, 0x8010000000000001, 0x400921fb54442d18,
            0xc00921fb54442d18]


ROWS = []   # (name, fn, fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, w3, wmx, wf)
QNAN2 = 0xffc0abcd                                    # a second binary32 QNaN, negative, another payload


def build():
    ROWS.clear()
    for k, (fn, mn, fam, w, e, shape, _bs) in enumerate(OPS):
        rng = random.Random(437200 + k)
        sp = specials(w)
        for i in range(8):
            n = width(e) // w
            A = [sp[(i * 3 + j) % len(sp)] if i < 6 else rng.getrandbits(w) for j in range(n)]
            Bv = [sp[(i * 5 + 2 * j + 1) % len(sp)] if i < 6 else rng.getrandbits(w) for j in range(n)]
            if fam == "hadd" and i >= 6:
                # ⭐ arm (f)'s rows, designed: in each SRC1 pair and each SRC2 pair, two DIFFERENT NaNs (a QNaN beside
                # another QNaN in row 6, an SNaN beside a QNaN in row 7), so the result names the FIRST addend.
                lo, hi = (sp[8], QNAN2) if i == 6 else (sp[9], QNAN2)
                A = [lo if j % 2 == 0 else hi for j in range(n)]
                Bv = [hi if j % 2 == 0 else lo for j in range(n)]
            if fam == "div" and i == 6:
                A = [sp[2], sp[0], sp[6], sp[0]] * (n // 4) + [sp[2]] * (n % 4)   # x/0, 0/0, inf/inf patterns
                Bv = [sp[0], sp[0], sp[6], sp[2]] * (n // 4) + [sp[1]] * (n % 4)
                A, Bv = A[:n], Bv[:n]
            y1 = rng.getrandbits(256)
            y3 = rng.getrandbits(256) | (1 << 255)
            first = pack(A, w)
            if e == "legacy":
                y3 = (y3 & (M256 ^ M128)) | first
            else:
                y1 = (y1 & ~((1 << width(e)) - 1)) | first
            y2 = (rng.getrandbits(256) & ~((1 << width(e)) - 1)) | pack(Bv, w)
            mem = rng.getrandbits(512)
            off = 0 if i % 2 == 0 else 5
            if shape == "m":
                mem = (mem & ~(((1 << width(e)) - 1) << (8 * off))) | (pack(Bv, w) << (8 * off))
            f = ARITH if i % 2 else rng.getrandbits(12) & ARITH
            mx = MX | ((i % 4) << 13)
            name = "%s_s%d" % (fn[2:], i)
            got = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
            for what, r, t in textbook(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):
                if r != t:
                    raise SystemExit("mk_resfp_rows: ⛔ row %s %s: the rule gives %x, the textbook %x" % (name, what, r, t))
            ROWS.append((name, fn, fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off) + got)


def disagreements(rl):
    return [r[0] for r in ROWS if rl(*r[2:14]) != tuple(r[14:17])]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def asm_line(fn, mn, fam, w, e, shape):
    reg = "%ymm" if e == "vex256" else "%xmm"
    s2 = ("%s2" % reg) if shape == "r" else "(%rbx)"
    if e == "legacy":
        return "%s %s, %%xmm3" % (mn, s2)
    return "%s %s, %s1, %s3" % (mn, s2, reg, reg)


ASM_HEAD = r"""/* hwprobe/resfp_ops.S — D437 set AK2: VMINPS/VMINPD/VMAXPS/VMAXPD (VEX.128 and VEX.256; VMINPS/VMINPD also m256),
   VDIVPS/VDIVPD (VEX.128 and VEX.256), HADDPS (legacy) and VHADDPS (VEX.128 and VEX.256), in D361's frame (copied below
   unchanged from `vexsiln_ops.S`), so set AF's `vexfp_probe.c` runs them against `resfp_rows.h`: YMM1 = SRC1, YMM2 = SRC2
   or RBX = &mem[off], YMM3 = DEST. GENERATED by `mk_resfp_rows.py --asm`; its selftest refuses a committed copy that
   differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, fam, w, e, shape, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, asm_line(fn, mn, fam, w, e, shape), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    lines = {fn: asm_line(fn, mn, fam, w, e, s) for fn, mn, fam, w, e, s, _bs in OPS}
    got = OA.encode_forms(list(lines.values()))
    bad = [fn for fn, *_r, bs in OPS if got[lines[fn]] != bs]
    say(not bad, "the SDM-derived bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad) if bad else ""))
    build()
    say(len(ROWS) == 8 * len(OPS), "%d rows over %d functions" % (len(ROWS), len(OPS)))
    nchk = sum(len(textbook(*r[2:14])) for r in ROWS)
    say(nchk > 300, "the textbook re-derived %d lane values, every one equal to the rule" % nchk)
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    say(fmax(B.F32, 0x3f800000, 0x40000000)[0] == 0x40000000 and B.fmin(B.F32, 0x3f800000, 0x40000000)[0] == 0x3f800000
        and fmax(B.F32, 0x7fc00000, 0x3f800000) == (0x3f800000, IE),
        "the rule: max(1, 2) = 2, min(1, 2) = 1, max(QNaN, 1) is the SOURCE with IE")
    try:
        committed = open(os.path.join(HERE, "resfp_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed resfp_ops.S equals `--asm`")
    print("✅ mk_resfp_rows selftest" if ok else "⛔ mk_resfp_rows selftest FAILED")
    return 0 if ok else 1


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
        zero = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-56s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            zero += n == 0
        return 1 if zero else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_resfp_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _fam, _mn, _w, _e, _s, y1, y2, y3, f, mx, mem, off, w3, wmx, wf in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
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
