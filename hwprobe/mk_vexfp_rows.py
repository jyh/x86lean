#!/usr/bin/env python3
"""hwprobe/mk_vexfp_rows.py — D434 step (c), set AF: the cheap FP twins, the rows the x86-64 referee runs, with
expectations DERIVED HERE (never from x86isa, never from x86lean).

THE FORMS (x86isa refuses all of them under both CR4 arms, D434 §1):
  addsub     ADDSUBPS / ADDSUBPD (F2 / 66 0F D0 /r), legacy xmm, DEST[255:128] KEPT; VADDSUBPS / VADDSUBPD at VEX.128
             (DEST[255:128] ZEROED) and VEX.256
  VEX COMIS  VCOMISS / VCOMISD / VUCOMISS / VUCOMISD (VEX.LIG 0F 2F / 2E /r), xmm and m32/m64 sources: the six arithmetic
             flags written, MXCSR's IE/DE sticky bits, no vector register written
  VEX pd     VADDPD / VSUBPD / VMULPD (VEX 66 0F 58 / 5C / 59 /r) at VEX.128 and VEX.256, register and memory sources
THE FRAME is D361's (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`): YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (a
register form) or RBX = &mem[off] (a memory form), YMM3 = DEST (and, for the legacy addsub and every COMIS, the first
operand). The probe is `vexfp_probe.c`, D361's probe with ONE field added: the six arithmetic flags' expected value, so
COMIS's flag write is read and every other form's "Flags Affected: None" is read as before.

THE RULE is `mk_rows.py`'s B-series rule, the one the LEGACY twins were refereed by on silicon (B2 add/sub, B1 mul, B5's
LANE-OR packed rule, B-series COMIS): `arith`, `mul`, `comis`, called per lane here.
THE SECOND DERIVATION (`textbook`) re-rounds every finite lane through `exact_round`, an exact-rational rounding written
here from IEEE 754 §4.3 for both formats and calling nothing in mk_rows or ref_mul, and re-derives COMIS from the lane
values; `build` REFUSES a row on which the two differ. NaN and infinity lanes are carried by the rule alone (their
results are rule-defined constants, not rounding).

Usage: mk_vexfp_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]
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

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80
IE, DE, ZE, OE, UE, PE = B.IE, B.DE, B.ZE, B.OE, B.UE, B.PE
FMT = {32: B.F32, 64: B.F64}
PLANT_ROW = "vaddpd256_r_s3"

# ── THE FORMS ──────────────────────────────────────────────────────────────────────────────────────────────────────
# (function, mnemonic, family, lane bits, encoding, shape, declared bytes). VEX bytes: C5, then R̄ vvvv̄ L pp (vvvv = 1
# for the three-operand forms, 1111b for COMIS), the opcode, ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX]).
def vex2(vvvv, L, pp, op, shape):
    b1 = 0x80 | ((~vvvv & 0xf) << 3) | (L << 2) | pp
    return "c5%02x%02x%s" % (b1, op, "da" if shape == "r" else "1b")


OPS = []
for _w, _pp, _leg in ((32, 3, "f2"), (64, 1, "66")):
    _n = "addsubp" + ("s" if _w == 32 else "d")
    OPS.append(("x_%s_r" % _n, _n, "addsub", _w, "legacy", "r", _leg + "0fd0da"))
    for _L in (0, 1):
        OPS.append(("x_v%s%d_r" % (_n, 256 if _L else 128), "v" + _n, "addsub", _w, "vex256" if _L else "vex128", "r",
                    vex2(1, _L, _pp, 0xd0, "r")))
for _n, _op, _w in (("vcomiss", 0x2f, 32), ("vcomisd", 0x2f, 64), ("vucomiss", 0x2e, 32), ("vucomisd", 0x2e, 64)):
    for _s in ("r", "m"):
        OPS.append(("x_%s_%s" % (_n, _s), _n, "comis", _w, "vex128", _s, vex2(0, 0, 1 if _w == 64 else 0, _op, _s)))
for _n, _op in (("vaddpd", 0x58), ("vsubpd", 0x5c), ("vmulpd", 0x59)):
    for _L in (0, 1):
        for _s in ("r", "m"):
            OPS.append(("x_%s%d_%s" % (_n, 256 if _L else 128, _s), _n, "pd", 64, "vex256" if _L else "vex128", _s,
                        vex2(1, _L, 1, _op, _s)))


def op_of(mn):
    return {"vaddpd": "add", "vsubpd": "sub", "vmulpd": "mul"}.get(mn)


# ── THE RULE (mk_rows.py's, per lane) ─────────────────────────────────────────────────────────────────────────────
def lane_op(op, w, rc, a, b):
    if op == "mul":
        return B.mul(FMT[w], B.MODES[rc], a, b)
    return B.arith(op, FMT[w], rc, a, b)


def lanes(v, w, n):
    return [(v >> (w * i)) & ((1 << w) - 1) for i in range(n)]


def pack(xs, w):
    return sum(x << (w * i) for i, x in enumerate(xs))


def width(e):
    return 256 if e == "vex256" else 128


def src2(shape, y2, mem, off, nbits):
    return (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nbits) - 1)


def rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, laneop=None):
    """(YMM3 after, MXCSR after, the six flags after)."""
    rc = (mx >> 13) & 3
    if fam == "comis":
        a = y3 & ((1 << w) - 1)
        b = src2(shape, y2, mem, off, w)
        efl, fl = B.comis(FMT[w], a, b, mn.startswith("vcomis"))
        return y3, mx | fl, efl
    L = width(e)
    n = L // w
    first = y3 if e == "legacy" else y1
    A, Bv = lanes(first, w, n), lanes(src2(shape, y2, mem, off, L), w, n)
    out, fl = [], 0
    for i in range(n):
        op = laneop(i) if laneop else (op_of(mn) or ("sub" if i % 2 == 0 else "add"))
        r, g = lane_op(op, w, rc, A[i], Bv[i])
        out.append(r & ((1 << w) - 1))
        fl |= g
    res = pack(out, w)
    if e == "legacy":
        res |= y3 & (M256 ^ M128)
    return res, mx | fl, f


# ── THE SECOND DERIVATION: exact rationals rounded HERE (IEEE 754 §4.3), nothing from mk_rows or ref_mul ─────────────
def decode(w, x):
    ew, mw = (8, 23) if w == 32 else (11, 52)
    s, e, m = x >> (w - 1), (x >> mw) & ((1 << ew) - 1), x & ((1 << mw) - 1)
    bias = (1 << (ew - 1)) - 1
    if e == (1 << ew) - 1:
        return None                                       # inf or NaN: not a rounding case
    v = Fraction(m, 1 << (mw + bias - 1)) if e == 0 else Fraction((1 << mw) | m, 1 << mw) * Fraction(2) ** (e - bias)
    return -v if s else v


def exact_round(w, rc, v):
    """Round the exact non-zero rational v to the format w at mode rc (0 nearest, 1 down, 2 up, 3 zero); the bits."""
    ew, mw = (8, 23) if w == 32 else (11, 52)
    bias = (1 << (ew - 1)) - 1
    emin = 1 - bias
    neg = v < 0
    mag = -v if neg else v
    k = mag.numerator.bit_length() - mag.denominator.bit_length()
    if Fraction(2) ** k > mag:
        k -= 1
    q = max(k, emin) - mw                                # the grid's exponent
    n = mag / Fraction(2) ** q
    fl, frac = n.numerator // n.denominator, n - n.numerator // n.denominator
    up = (frac > Fraction(1, 2) or (frac == Fraction(1, 2) and fl % 2)) if rc == 0 else \
        (False if rc == 3 or frac == 0 else (neg if rc == 1 else not neg))
    m = fl + (1 if up and frac else 0)
    sg = 1 << (w - 1) if neg else 0
    if m >> (mw + 1):                                     # rounding carried into the next binade
        m >>= 1
        q += 1
    if m == 0:
        return sg
    e = q + mw + bias if m >> mw else 0
    if e >= (1 << ew) - 1:                                # overflow: infinity or the largest finite, by mode
        away = rc == 0 or (rc == 2 and not neg) or (rc == 1 and neg)
        return sg | ((((1 << ew) - 1) << mw) if away else ((((1 << ew) - 2) << mw) | ((1 << mw) - 1)))
    return sg | (e << mw) | (m & ((1 << mw) - 1))


def tb_lane(op, w, rc, a, b):
    """A lane's VALUE by the textbook, or None where the textbook has no say (a NaN, an infinity, an exact zero)."""
    va, vb = decode(w, a), decode(w, b)
    if va is None or vb is None:
        return None
    v = va * vb if op == "mul" else va + vb if op == "add" else va - vb
    return None if v == 0 else exact_round(w, rc, v)


def textbook(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):
    """Every finite non-zero lane re-rounded by `exact_round`; COMIS re-derived from the lane values. Returns a list of
    (what, rule's value, textbook's value) for every place the textbook has a say."""
    rc = (mx >> 13) & 3
    got = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    checks = []
    if fam == "comis":
        va, vb = decode(w, y3 & ((1 << w) - 1)), decode(w, src2(shape, y2, mem, off, w))
        if va is not None and vb is not None:
            want = 0x01 if va < vb else 0x00 if va > vb else 0x40
            checks.append(("flags", got[2], want))
        return checks
    L = width(e)
    n = L // w
    first = y3 if e == "legacy" else y1
    A, Bv = lanes(first, w, n), lanes(src2(shape, y2, mem, off, L), w, n)
    R = lanes(got[0], w, n)
    for i in range(n):
        op = op_of(mn) or ("sub" if i % 2 == 0 else "add")
        t = tb_lane(op, w, rc, A[i], Bv[i])
        if t is not None:
            checks.append(("lane %d" % i, R[i], t))
    return checks


# ── WRONG RULES (D434 §4's arms); each must be refused by a row it reaches ──────────────────────────────────────────
def w_swapped(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):          # (a) addsub: add on even lanes
    if fam != "addsub":
        return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, lambda i: "add" if i % 2 == 0 else "sub")


def w_pd_as_ps(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):        # (b) a pd form computed at binary32 lanes
    return rule(fam, mn, 32 if fam == "pd" else w, e, shape, y1, y2, y3, f, mx, mem, off)


def w_vex_keeps(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):        # (c) VEX.128 keeps DEST[255:128]
    r = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return ((r[0] | (y3 & (M256 ^ M128))), r[1], r[2]) if e == "vex128" and fam != "comis" else r


def w_comis_no_qnan_ie(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):  # (d) COMIS: no IE on a QNaN
    if mn.startswith("vcomis"):
        mn = "vu" + mn[1:]
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)


def w_ucomis_qnan_ie(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):    # (e) UCOMIS: IE on a QNaN
    if mn.startswith("vucomis"):
        mn = "v" + mn[2:]
    return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)


def w_comis_keeps(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):       # (f) COMIS leaves OF, SF and AF
    r = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    return (r[0], r[1], r[2] | (f & 0x890)) if fam == "comis" else r


def w_lane0_flags(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):       # (g) only lane 0's flags reach MXCSR
    if fam == "comis":
        return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    r = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    rc = (mx >> 13) & 3
    first = y3 if e == "legacy" else y1
    op = op_of(mn) or "sub"
    _v, g = lane_op(op, w, rc, first & ((1 << w) - 1), src2(shape, y2, mem, off, w))
    return r[0], mx | g, r[2]


def w_both_ops(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):          # (h) addsub's flags from BOTH ops per lane
    if fam != "addsub":
        return rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    r = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
    ra = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, lambda i: "add")
    rs = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, lambda i: "sub")
    return r[0], r[1] | ra[1] | rs[1], r[2]


WRONG = [("(a) addsub with the lanes swapped (add on even)", w_swapped), ("(b) pd read as ps", w_pd_as_ps),
         ("(c) VEX.128 keeps DEST[255:128]", w_vex_keeps), ("(d) COMIS raises no IE on a QNaN", w_comis_no_qnan_ie),
         ("(e) UCOMIS raises IE on a QNaN", w_ucomis_qnan_ie), ("(f) COMIS leaves OF, SF and AF", w_comis_keeps),
         ("(g) only lane 0's flags reach MXCSR", w_lane0_flags),
         ("(h) addsub's flags from both operations on every lane", w_both_ops)]


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def specials(w):
    """Designed lane values: signed zeros and ones, a denormal, the largest finite, infinities, a QNaN and an SNaN, an
    inexact pair (1 and the smallest step below), values whose sum or product overflows, and one that goes tiny."""
    if w == 32:
        return [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x007fffff, 0x7f7fffff, 0x7f800000, 0xff800000,
                0x7fc00000, 0x7f800123, 0x3f7fffff, 0x33800000, 0x00800000, 0x80800001, 0x40490fdb, 0xc0490fdb]
    return [0x0000000000000000, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x000fffffffffffff,
            0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000789,
            0x3fefffffffffffff, 0x3ca0000000000000, 0x0010000000000000, 0x8010000000000001, 0x400921fb54442d18,
            0xc00921fb54442d18]


ROWS = []   # (name, fn, fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off, w3, wmx, wf)


def build():
    ROWS.clear()
    for k, (fn, mn, fam, w, e, shape, _bs) in enumerate(OPS):
        rng = random.Random(434100 + k)
        sp = specials(w)
        nrows = 10 if fam == "comis" else 8
        for i in range(nrows):
            n = width(e) // w
            if fam == "comis":
                pairs = [(sp[2], sp[3]), (sp[3], sp[2]), (sp[2], sp[2]), (sp[0], sp[1]), (sp[8], sp[2]), (sp[2], sp[8]),
                         (sp[9], sp[2]), (sp[4], sp[2]), (sp[6], sp[7]), (rng.getrandbits(w), rng.getrandbits(w))]
                a, b = pairs[i]
                y3 = (rng.getrandbits(256) & ~((1 << w) - 1)) | a
                y2 = (rng.getrandbits(256) & ~((1 << w) - 1)) | b
                mem = rng.getrandbits(512)
                off = 0 if i % 2 == 0 else 3
                if shape == "m":
                    mem = (mem & ~(((1 << w) - 1) << (8 * off))) | (b << (8 * off))
            else:
                A = [sp[(i * 3 + j) % len(sp)] if i < 6 else rng.getrandbits(w) for j in range(n)]
                Bv = [sp[(i * 5 + 2 * j + 1) % len(sp)] if i < 6 else rng.getrandbits(w) for j in range(n)]
                if fam == "addsub" and i == 6:
                    # ⭐ arm (h)'s row, designed: an EVEN lane subtracts (+inf) - (-inf) = +inf, no flag, where adding
                    # them would be inf + -inf = IE; an ODD lane adds (+inf) + (+inf), where subtracting would be IE. So
                    # only a rule that takes flags from the UNSELECTED operation raises IE here.
                    A = [sp[6]] * n
                    Bv = [sp[7] if j % 2 == 0 else sp[6] for j in range(n)]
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
            if fam == "comis":
                y1 = rng.getrandbits(256)
            f = ARITH if i % 2 else rng.getrandbits(12) & ARITH
            mx = MX | ((i % 4) << 13)
            name = "%s_s%d" % (fn[2:], i)
            got = rule(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off)
            for what, r, t in textbook(fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off):
                if r != t:
                    raise SystemExit("mk_vexfp_rows: ⛔ row %s %s: the rule gives %x, the textbook %x" % (name, what, r, t))
            ROWS.append((name, fn, fam, mn, w, e, shape, y1, y2, y3, f, mx, mem, off) + got)


def disagreements(rl):
    return [r[0] for r in ROWS if rl(*r[2:14]) != tuple(r[14:17])]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


# clang's bytes for every function's instruction (`clang -target x86_64-unknown-linux-gnu`, objdump -d, 2026-12-02)
CLANG = {   # MEASURED by oracle_availability.encode_forms at generation, written by script, never typed
    "x_addsubps_r": "f20fd0da", "x_vaddsubps128_r": "c5f3d0da", "x_vaddsubps256_r": "c5f7d0da",
    "x_addsubpd_r": "660fd0da", "x_vaddsubpd128_r": "c5f1d0da", "x_vaddsubpd256_r": "c5f5d0da",
    "x_vcomiss_r": "c5f82fda", "x_vcomiss_m": "c5f82f1b", "x_vcomisd_r": "c5f92fda",
    "x_vcomisd_m": "c5f92f1b", "x_vucomiss_r": "c5f82eda", "x_vucomiss_m": "c5f82e1b",
    "x_vucomisd_r": "c5f92eda", "x_vucomisd_m": "c5f92e1b", "x_vaddpd128_r": "c5f158da",
    "x_vaddpd128_m": "c5f1581b", "x_vaddpd256_r": "c5f558da", "x_vaddpd256_m": "c5f5581b",
    "x_vsubpd128_r": "c5f15cda", "x_vsubpd128_m": "c5f15c1b", "x_vsubpd256_r": "c5f55cda",
    "x_vsubpd256_m": "c5f55c1b", "x_vmulpd128_r": "c5f159da", "x_vmulpd128_m": "c5f1591b",
    "x_vmulpd256_r": "c5f559da", "x_vmulpd256_m": "c5f5591b",
}


def asm_line(fn, mn, fam, w, e, shape):
    reg = "%ymm" if e == "vex256" else "%xmm"
    s2 = ("%s2" % reg) if shape == "r" else "(%rbx)"
    if fam == "comis":
        return "%s %s, %%xmm3" % (mn, "%xmm2" if shape == "r" else "(%rbx)")
    if e == "legacy":
        return "%s %s, %%xmm3" % (mn, s2)
    return "%s %s, %s1, %s3" % (mn, s2, reg, reg)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    bad = [fn for fn, *_r, bs in OPS if CLANG.get(fn) != bs]
    say(len(CLANG) == len(OPS) == 26 and not bad,
        "the SDM derivation gives clang's bytes for all %d functions%s" % (len(OPS), (": %s" % bad) if bad else ""))
    build()
    say(len(ROWS) == sum(10 if o[2] == "comis" else 8 for o in OPS), "%d rows over %d functions" % (len(ROWS), len(OPS)))
    nchk = sum(len(textbook(*r[2:14])) for r in ROWS)
    say(nchk > 200, "the textbook re-derived %d lane values and COMIS results, every one equal to the rule" % nchk)
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    one, two = B.F64, 0x4000000000000000
    say(rule("addsub", "vaddsubpd", 64, "vex128", "r", 0x3ff0000000000000 | 0x3ff0000000000000 << 64, two | two << 64,
             0, 0, MX, 0, 0)[0] == (0xbff0000000000000 | 0x4008000000000000 << 64) and one == (11, 52),
        "the rule: ADDSUBPD [1, 1] and [2, 2] is [1-2, 1+2] = [-1, 3], subtract in lane 0")
    say(rule("comis", "vucomisd", 64, "vex128", "r", 0, 0x7ff8000000000000, 0x3ff0000000000000, ARITH, MX, 0, 0)
        == (0x3ff0000000000000, MX, 0x45)
        and rule("comis", "vcomisd", 64, "vex128", "r", 0, 0x7ff8000000000000, 0x3ff0000000000000, ARITH, MX, 0, 0)
        == (0x3ff0000000000000, MX | IE, 0x45),
        "the rule: a QNaN is unordered (ZF PF CF), IE for VCOMISD and not for VUCOMISD, OF SF AF cleared")
    try:
        committed = open(os.path.join(HERE, "vexfp_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexfp_ops.S equals `--asm`")
    print("✅ mk_vexfp_rows selftest" if ok else "⛔ mk_vexfp_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexfp_ops.S — D434 set AF: ADDSUBPS/PD (legacy, VEX.128, VEX.256), VCOMISS/SD and VUCOMISS/SD (register and
   memory), VADDPD/VSUBPD/VMULPD (VEX.128 and VEX.256, register and memory), in D361's frame (copied below unchanged from
   `vexsiln_ops.S`), so `vexfp_probe.c` runs them against `vexfp_rows.h`: YMM1 = SRC1, YMM2 = SRC2 (a register form) or
   RBX = &mem[off] (a memory form), YMM3 = DEST. GENERATED by `mk_vexfp_rows.py --asm`; its selftest refuses a committed
   copy that differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, fam, w, e, shape, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, asm_line(fn, mn, fam, w, e, shape), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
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
            print("%-56s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_vexfp_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _fam, _mn, _w, _e, _s, y1, y2, y3, f, mx, mem, off, w3, wmx, wf in ROWS:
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
