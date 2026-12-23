#!/usr/bin/env python3
"""hwprobe/mk_cmp_rows.py — D436 step (c), set AH: the floating-point COMPARES, the rows the x86-64 referee runs, with
expectations DERIVED HERE (never from x86isa, never from x86lean).

THE FORMS (D436 F8 (A): every combination D436 F2 (A) expresses):
  VEX packed  VCMPPS / VCMPPD at all 32 predicates (imm8 4:0), VEX.128 (DEST[255:128] ZEROED) and VEX.256, register and
              memory sources: 32 x 2 x 2 x 2 = 256 functions
  VEX scalar  VCMPSS / VCMPSD at all 32 predicates (VEX.LIG; DEST[w-1:0] the result, DEST[127:w] FROM SRC1, DEST[255:128]
              ZEROED), register and memory: 32 x 2 x 2 = 128 functions
  legacy      CMPPS / CMPPD / CMPSS / CMPSD at predicates 0-7 (imm8 2:0), register and memory (DEST is SRC1; a packed
              form writes 127:0 and KEEPS 255:128, a scalar form writes w-1:0 and KEEPS the rest): 8 x 4 x 2 = 64
              functions, silicon controls of part A's rule (x86isa executes these; D436 §1)
  VEX 0F C2 /r ib (C5: R̄ vvvv̄ L pp, pp 00 ps · 01 pd · 10 ss · 11 sd); legacy [66|F3|F2] 0F C2 /r ib.
THE FRAME is D361's (copied unchanged from `vexsiln_ops.S`): YMM3 = DEST, YMM1 = SRC1 (VEX.vvvv), YMM2 (a register form)
or RBX = &mem[off] (a memory form) = SRC2. At the legacy encoding YMM3 is DEST and SRC1, and YMM1 is not read. The probe is
`cmp_probe.c` (D434's `vexfp_probe.c`, its rows file renamed).

THE RULE (`holds_rule`, `signals_rule`) is D436 §2's bit structure: bits 1:0 choose {eq} · {lt} · {lt, eq} · {unordered},
bit 2 complements it, bit 3 toggles the unordered column; the predicate SIGNALS on a QNaN when bits 1:0 are 1 or 2, and
bit 4 toggles that. THE SECOND DERIVATION (`table`) reads SDM Vol. 2A Table 3-1 through LLVM's OWN SPELLING of each
predicate (`WORD`, measured from objdump by `--measure`, never typed): the base word names the ordered relation, and a
suffix (`_oq`, `_us`, `_s`, …) the unordered result and the signalling; an unsuffixed word takes Table 3-1's default
(`DEFAULT`, the one typed part). The lane ORDER is derived twice too: by the bit fields (`order_bits`) and by the IEEE
comparison of the unpacked values (`order_ieee`, Python's floats on this box). `build` REFUSES a row on which the two
derivations differ in any lane's result or flags.

THE FLAGS (D436 §2; SDM §4.9.2): IE when an operand is an SNaN, or a QNaN and the predicate signals; DE when an operand is
a denormal and NO operand is a NaN; LANE-OR. No rounding, so no PE, OE or UE. Every exception is masked.

Usage: mk_cmp_rows.py [--plant | --plant-op | --summary | --reach | --asm | --measure | --selftest]
  --plant      flips bit 0 of one VEX.256 row's expected YMM3: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --summary    per-function row counts, not C
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --asm        the functions in D361's frame, on stdout
  --measure    re-measures WORD (objdump's spelling of `vcmpps $p`) and CLANG (clang's bytes per function), prints both
  --selftest   the bytes against clang's, the two derivations on every row, the reach per predicate, the arms, the plant
"""
import os
import random
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80
IE, DE = 1, 2
PLANT_ROW = "vcmplt_oqpd256_m_s1"
OUTCOMES = ("gt", "lt", "eq", "un")

# ── THE PREDICATE WORDS: objdump's spelling of `vcmpps $p, %ymm1, %ymm2, %ymm0`, p = 0-31 ────────────────────────────
WORD = {   # MEASURED by `--measure` (clang + objdump), written by script, never typed
    0: 'eq', 1: 'lt', 2: 'le', 3: 'unord', 4: 'neq', 5: 'nlt', 6: 'nle', 7: 'ord',
    8: 'eq_uq', 9: 'nge', 10: 'ngt', 11: 'false', 12: 'neq_oq', 13: 'ge', 14: 'gt', 15: 'true',
    16: 'eq_os', 17: 'lt_oq', 18: 'le_oq', 19: 'unord_s', 20: 'neq_us', 21: 'nlt_uq', 22: 'nle_uq', 23: 'ord_s',
    24: 'eq_us', 25: 'nge_uq', 26: 'ngt_uq', 27: 'false_os', 28: 'neq_os', 29: 'ge_oq', 30: 'gt_oq', 31: 'true_us',
}

# Table 3-1's result on an ORDERED pair, by the word's English base, and its default (unordered result, signalling) for
# an UNSUFFIXED word. The second derivation's only typed part; the first derivation never reads it.
ORDERED = {"eq": {"eq"}, "lt": {"lt"}, "le": {"lt", "eq"}, "neq": {"lt", "gt"}, "nlt": {"gt", "eq"}, "nle": {"gt"},
           "nge": {"lt"}, "ngt": {"lt", "eq"}, "ge": {"gt", "eq"}, "gt": {"gt"}, "true": {"lt", "eq", "gt"},
           "false": set(), "unord": set(), "ord": {"lt", "eq", "gt"}}
DEFAULT = {"eq": "oq", "lt": "os", "le": "os", "unord": "uq", "neq": "uq", "nlt": "us", "nle": "us", "ord": "oq",
           "nge": "us", "ngt": "us", "false": "oq", "ge": "os", "gt": "os", "true": "uq"}


def holds_rule(p, r):
    """D436 §2's structure: does predicate `p` hold for the outcome `r`?"""
    base = [{"eq"}, {"lt"}, {"lt", "eq"}, {"un"}][p & 3]
    t = set(base)
    if p >> 2 & 1:
        t = set(OUTCOMES) - t
    if p >> 3 & 1:
        t ^= {"un"}
    return r in t


def signals_rule(p):
    return ((p & 3) in (1, 2)) != bool(p >> 4 & 1)


def table(p):
    """The second derivation: (the outcomes where `p` holds, whether it signals), from LLVM's word and Table 3-1."""
    base, _, suf = WORD[p].partition("_")
    if base in ("unord", "ord") and suf in ("", "s"):
        suf = DEFAULT[base][0] + (suf or DEFAULT[base][1])
    elif not suf:
        suf = DEFAULT[base]
    t = set(ORDERED[base]) | ({"un"} if suf[0] == "u" else set())
    return t, suf[1] == "s"


# ── THE FORMS ──────────────────────────────────────────────────────────────────────────────────────────────────────
def vex2(pp, L, shape, p):
    """C5, R̄ vvvv̄ L pp with R̄ = 1 and vvvv = 1 (YMM1), 0F C2, ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX]), imm8 p."""
    return "c5%02xc2%s%02x" % (0x80 | ((~1 & 0xf) << 3) | (L << 2) | pp, "da" if shape == "r" else "1b", p)


def legacy(pre, shape, p):
    return "%s0fc2%s%02x" % (pre, "da" if shape == "r" else "1b", p)


OPS = []   # (function, mnemonic, predicate, lane bits, encoding, shape, declared bytes)
for _p in range(32):
    for _w, _pp in ((32, 0), (64, 1)):
        _mn = "vcmp%sp%s" % (WORD[_p], "s" if _w == 32 else "d")
        for _L in (0, 1):
            for _s in ("r", "m"):
                OPS.append(("x_%s%d_%s" % (_mn, 256 if _L else 128, _s), _mn, _p, _w, "vex256" if _L else "vex128",
                            _s, vex2(_pp, _L, _s, _p)))
    for _w, _pp in ((32, 2), (64, 3)):
        _mn = "vcmp%ss%s" % (WORD[_p], "s" if _w == 32 else "d")
        for _s in ("r", "m"):
            OPS.append(("x_%s_%s" % (_mn, _s), _mn, _p, _w, "vexs", _s, vex2(_pp, 0, _s, _p)))
for _p in range(8):
    for _w, _sc, _pre in ((32, False, ""), (64, False, "66"), (32, True, "f3"), (64, True, "f2")):
        _mn = "cmp%s%s%s" % (WORD[_p], "s" if _sc else "p", "s" if _w == 32 else "d")
        for _s in ("r", "m"):
            OPS.append(("x_%s_%s" % (_mn, _s), _mn, _p, _w, "legs" if _sc else "leg", _s, legacy(_pre, _s, _p)))


def width(e):
    return 256 if e == "vex256" else 128


def scalar(e):
    return e in ("vexs", "legs")


def nlanes(e, w):
    return 1 if scalar(e) else width(e) // w


def lanes(v, w, n):
    return [(v >> (w * i)) & ((1 << w) - 1) for i in range(n)]


def pack(xs, w):
    return sum(x << (w * i) for i, x in enumerate(xs))


# ── ONE LANE, DERIVED TWICE ────────────────────────────────────────────────────────────────────────────────────────
def fmt(w):
    return (8, 23) if w == 32 else (11, 52)


def isnan(w, x):
    ew, mw = fmt(w)
    return (x >> mw) & ((1 << ew) - 1) == (1 << ew) - 1 and x & ((1 << mw) - 1) != 0


def issnan(w, x):
    return isnan(w, x) and not (x >> (fmt(w)[1] - 1)) & 1


def isden(w, x):
    ew, mw = fmt(w)
    return (x >> mw) & ((1 << ew) - 1) == 0 and x & ((1 << mw) - 1) != 0


def order_bits(w, a, b):
    """The order from the fields: NaN unordered; ±0 equal; a sign difference decides; equal signs compare the magnitude,
    reversed for two negatives."""
    if isnan(w, a) or isnan(w, b):
        return "un"
    sb = 1 << (w - 1)
    ma, mb = a & (sb - 1), b & (sb - 1)
    if ma == 0 and mb == 0:
        return "eq"
    na, nb = bool(a & sb), bool(b & sb)
    if na != nb:
        return "lt" if na else "gt"
    if ma == mb:
        return "eq"
    return "lt" if (ma < mb) != na else "gt"


def order_ieee(w, a, b):
    """The order from the values: Python's IEEE comparison of the unpacked floats (binary32 widens exactly)."""
    fa = struct.unpack("<f" if w == 32 else "<d", struct.pack("<I" if w == 32 else "<Q", a))[0]
    fb = struct.unpack("<f" if w == 32 else "<d", struct.pack("<I" if w == 32 else "<Q", b))[0]
    if fa != fa or fb != fb:
        return "un"
    return "lt" if fa < fb else "gt" if fa > fb else "eq"


def flags_of(w, sig, a, b):
    if isnan(w, a) or isnan(w, b):
        return IE if (issnan(w, a) or issnan(w, b) or sig) else 0
    return DE if (isden(w, a) or isden(w, b)) else 0


def lane_rule(p, w, a, b):
    return ((1 << w) - 1 if holds_rule(p, order_bits(w, a, b)) else 0), flags_of(w, signals_rule(p), a, b)


def lane_table(p, w, a, b):
    t, sig = table(p)
    return ((1 << w) - 1 if order_ieee(w, a, b) in t else 0), flags_of(w, sig, a, b)


# ── THE FORM ───────────────────────────────────────────────────────────────────────────────────────────────────────
def operands(e, shape, w, y1, y2, y3, mem, off):
    """(SRC1, SRC2) as the bits the form reads: SRC1 is YMM1 at VEX and YMM3 at the legacy encoding."""
    n = nlanes(e, w)
    nbits = w * n
    s1 = (y3 if e in ("leg", "legs") else y1) & ((1 << nbits) - 1)
    s2 = (y2 if shape == "r" else mem >> (8 * off)) & ((1 << nbits) - 1)
    return s1, s2


def rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off, lane=lane_rule, lw=None, keep=None, flagsof=None):
    lw = lw or w
    n = nlanes(e, lw)
    s1, s2 = operands(e, shape, lw, y1, y2, y3, mem, off)
    res = [lane(p, lw, a, b) for a, b in zip(lanes(s1, lw, n), lanes(s2, lw, n))]
    r = pack([v for v, _ in res], lw)
    fl = 0
    for i, (_v, x) in enumerate(res):
        if flagsof is None or i in flagsof:
            fl |= x
    lo = (1 << lw) - 1
    k = keep or e
    if k == "leg":
        w3 = (y3 & ~M128 & M256) | r
    elif k == "legs":
        w3 = (y3 & ~lo & M256) | r
    elif k == "vex128":
        w3 = r
    elif k == "vex256":
        w3 = r
    elif k == "vexs":
        w3 = (y1 & M128 & ~lo) | r
    else:
        w3 = k(y1, y3, r, lo)
    return w3 & M256, mx | fl, f


def table_rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off):
    return rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off, lane=lane_table)


# ── THE WRONG RULES (D436 §4's arms), each a rule `build` must refuse on at least one row ────────────────────────────
def _lane_with(holds=holds_rule, sig=signals_rule, order=order_bits, flags=flags_of):
    def lane(p, w, a, b):
        return ((1 << w) - 1 if holds(p, order(w, a, b)) else 0), flags(w, sig(p), a, b)
    return lane


def _zero_bits(w, a, b):
    sb = 1 << (w - 1)
    if not isnan(w, a) and not isnan(w, b) and a & (sb - 1) == 0 and b & (sb - 1) == 0 and a != b:
        return "lt" if a & sb else "gt"
    return order_bits(w, a, b)


def _magnitude(w, a, b):
    sb = 1 << (w - 1)
    if not isnan(w, a) and not isnan(w, b) and a & sb and b & sb and (a & (sb - 1)) != (b & (sb - 1)):
        return "lt" if (a & (sb - 1)) < (b & (sb - 1)) else "gt"
    return order_bits(w, a, b)


def _one_apart_equal(w, a, b):                          # D689: a magnitude is smaller only by more than one
    sb = 1 << (w - 1)
    r, ma, mb = order_bits(w, a, b), a & (sb - 1), b & (sb - 1)
    if r in ("lt", "gt") and not (a ^ b) & sb:
        return "lt" if (ma < mb - 1) != bool(a & sb) else "gt"
    return r


def _de_beside_qnan(w, sig, a, b):
    fl = flags_of(w, sig, a, b)
    return fl | (DE if fl == 0 and (isden(w, a) or isden(w, b)) else 0)


def _arm(**k):
    lane = _lane_with(**{x: v for x, v in k.items() if x in ("holds", "sig", "order", "flags")})
    return lambda p, w, e, shape, *a: rule(p, w, e, shape, *a, lane=lane,
                                           **{x: v for x, v in k.items() if x in ("lw", "keep", "flagsof")})


def _scalar_from_dest(p, w, e, shape, y1, y2, y3, f, mx, mem, off):
    k = (lambda y1_, y3_, r, lo: (y3_ & M128 & ~lo) | r) if e == "vexs" else None
    return rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off, keep=k)


def _vex128_keeps(p, w, e, shape, y1, y2, y3, f, mx, mem, off):
    k = (lambda y1_, y3_, r, lo: (y3_ & ~M128 & M256) | r) if e == "vex128" else None
    return rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off, keep=k)


def _legs_zeroes(p, w, e, shape, y1, y2, y3, f, mx, mem, off):
    k = (lambda y1_, y3_, r, lo: (y3_ & ~M128 & M256) | r) if e == "legs" else None
    return rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off, keep=k)


def _pd_as_ps(p, w, e, shape, *a):
    return rule(p, w, e, shape, *a, lw=32 if (w == 64 and not scalar(e)) else None)


WRONG = [("(a) imm8 bit 4 ignored (16-31 signal as 0-15)", _arm(sig=lambda p: signals_rule(p & 15))),
         ("(b) imm8 bit 3 ignored (8-15 read as 0-7)", _arm(holds=lambda p, r: holds_rule(p & ~8, r))),
         ("(c) signalling read from bit 0 alone", _arm(sig=lambda p: bool(p & 1))),
         ("(d) unordered false at every predicate", _arm(holds=lambda p, r: r != "un" and holds_rule(p, r))),
         ("(e) +0 and -0 unequal (bit equality)", _arm(order=_zero_bits)),
         ("(f) two negatives compared by magnitude", _arm(order=_magnitude)),
         ("(g) DE beside a QNaN", _arm(flags=_de_beside_qnan)),
         ("(h) the VEX scalar's 127:w from DEST, not SRC1", _scalar_from_dest),
         ("(i) VEX.128 keeping YMM 255:128", _vex128_keeps),
         ("(j) the legacy scalar zeroing 127:w", _legs_zeroes),
         ("(k) only lane 0's flags reach MXCSR", _arm(flagsof={0})),
         ("(l) pd read as ps", _pd_as_ps),
         ("(m) a magnitude one below read as above", _arm(order=_one_apart_equal))]


# ── THE ROWS ───────────────────────────────────────────────────────────────────────────────────────────────────────
def fbits(w, x):
    return struct.unpack("<I" if w == 32 else "<Q", struct.pack("<f" if w == 32 else "<d", x))[0]


def designed(w):
    """D436 §4's designed lane pairs: every outcome, ±0, two negatives, each NaN kind in each operand, denormals beside a
    normal and beside a QNaN, the infinities, and the extremes."""
    ew, mw = fmt(w)
    sb = 1 << (w - 1)
    q = (((1 << ew) - 1) << mw) | (1 << (mw - 1)) | 0x123
    s = (((1 << ew) - 1) << mw) | 0x567
    inf = ((1 << ew) - 1) << mw
    big = (((1 << ew) - 2) << mw) | ((1 << mw) - 1)
    d1, d2 = 1, (1 << mw) - 1
    one, two, three_h = fbits(w, 1.0), fbits(w, 2.0), fbits(w, 1.5)
    return [(one, two), (two, one), (three_h, three_h), (0, sb), (sb, 0), (sb | one, sb | two), (sb | two, sb | one),
            (sb | one, one), (q, one), (one, q), (s, one), (one, s), (q, s), (d1, one), (one, sb | d1), (d2, q),
            (d2, d2), (inf, big), (sb | inf, inf), (inf, inf), (sb | q, sb | d2), (d1, d2), (sb, d1), (big, sb | big)]


ROWS = []   # (name, fn, p, w, e, shape, y1, y2, y3, f, mx, mem, off, w3, wmx, wf)


def near():
    """D689: VEX.256 register rows of LT, LE, GE and GT whose floats stand ONE UNIT IN THE LAST PLACE apart, which no drawn or designed
    pair of finite numbers does (infinity stands beside the greatest finite one in 251 pairs, always as SRC1): both orders, both signs, across the two edges of an exponent, and beside zero. (op, the lanes' pairs)."""
    for i, (p, w) in enumerate((p, w) for w in (32, 64) for p in (1, 2, 13, 14)):
        op = next(o for o in OPS if o[2] == p and o[3] == w and o[4] == "vex256" and o[5] == "r")
        sb, (_ew, mw), x = 1 << (w - 1), fmt(w), fbits(w, 1.5) + 0x1234
        one, norm = fbits(w, 1.0), 1 << mw                                 # norm: the smallest normal, one above the greatest denormal
        D = [(x, x + 1), (x + 1, x), (sb | x, sb | x + 1), (sb | x + 1, sb | x), (norm, norm - 1), (one - 1, one), (0, 1), (sb, sb | 1)]
        k = 4 * (i % 2)
        yield op, (D[k:] + D[:k])[:nlanes("vex256", w)]


def build():
    ROWS.clear()
    for k, (fn, _mn, p, w, e, shape, _bs) in enumerate(OPS):
        rng = random.Random(436000 + k)
        D = designed(w)
        n = nlanes(e, w)
        nrows = 8 if scalar(e) else 5
        for i in range(nrows):
            if i < nrows - 1:
                cases = [D[(i * n + j + 5 * k) % len(D)] for j in range(n)]
            else:
                cases = [(rng.getrandbits(w), rng.getrandbits(w)) for _j in range(n)]
            A, B = pack([c[0] for c in cases], w), pack([c[1] for c in cases], w)
            L = w * n
            y3 = rng.getrandbits(256) | (1 << 255)
            y1 = rng.getrandbits(256) | (1 << 254)
            y2 = rng.getrandbits(256)
            if e in ("leg", "legs"):
                y3 = (y3 & ~((1 << L) - 1)) | A
            else:
                y1 = (y1 & ~((1 << L) - 1)) | A
            y2 = (y2 & ~((1 << L) - 1)) | B
            mem = rng.getrandbits(512)
            off = (0 if i % 2 == 0 else 16) if e == "leg" else (0 if i % 2 == 0 else 5)
            if shape == "m":
                mem = (mem & ~(((1 << L) - 1) << (8 * off))) | (B << (8 * off))
            f = ARITH if i % 2 else rng.getrandbits(12) & ARITH
            mx = MX | ((i % 4) << 13)
            name = "%s_s%d" % (fn[2:], i)
            r = rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off)
            t = table_rule(p, w, e, shape, y1, y2, y3, f, mx, mem, off)
            if r != t:
                raise SystemExit("mk_cmp_rows: ⛔ row %s: the rule gives %s, the table %s" % (
                    name, tuple("%x" % v for v in r), tuple("%x" % v for v in t)))
            ROWS.append((name, fn, p, w, e, shape, y1, y2, y3, f, mx, mem, off) + r)
    for (fn, _mn, p, w, e, shape, _bs), cases in near():
        rng = random.Random("near_" + fn)
        a = (pack([c[0] for c in cases], w), pack([c[1] for c in cases], w), rng.getrandbits(256), 0, MX, rng.getrandbits(512), 0)
        r = rule(p, w, e, shape, *a)
        if r != table_rule(p, w, e, shape, *a):
            raise SystemExit("mk_cmp_rows: ⛔ row %s_near: the rule and the table disagree" % fn)
        ROWS.append((fn[2:] + "_near", fn, p, w, e, shape) + a + r)


def disagreements(rl):
    return [r[0] for r in ROWS if rl(*r[2:13]) != tuple(r[13:16])]


def reach_by_predicate():
    """Per predicate: the outcomes its rows' lanes reach, and whether a lane holds a QNaN beside no SNaN (the lane whose
    IE is the signalling bit's alone)."""
    out = {p: set() for p in range(32)}
    for _n, _fn, p, w, e, shape, y1, y2, y3, f, mx, mem, off, *_x in ROWS:
        nl = nlanes(e, w)
        s1, s2 = operands(e, shape, w, y1, y2, y3, mem, off)
        for a, b in zip(lanes(s1, w, nl), lanes(s2, w, nl)):
            out[p].add(order_bits(w, a, b))
            if (isnan(w, a) or isnan(w, b)) and not (issnan(w, a) or issnan(w, b)):
                out[p].add("qnan-only")
    return out


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


# clang's bytes for every function's instruction: MEASURED by `--measure` (oracle_availability.encode_forms)
CLANG = {   # MEASURED by oracle_availability.encode_forms at generation, written by script, never typed
    'x_vcmpeqps128_r': 'c5f0c2da00',
    'x_vcmpeqps128_m': 'c5f0c21b00',
    'x_vcmpeqps256_r': 'c5f4c2da00',
    'x_vcmpeqps256_m': 'c5f4c21b00',
    'x_vcmpeqpd128_r': 'c5f1c2da00',
    'x_vcmpeqpd128_m': 'c5f1c21b00',
    'x_vcmpeqpd256_r': 'c5f5c2da00',
    'x_vcmpeqpd256_m': 'c5f5c21b00',
    'x_vcmpeqss_r': 'c5f2c2da00',
    'x_vcmpeqss_m': 'c5f2c21b00',
    'x_vcmpeqsd_r': 'c5f3c2da00',
    'x_vcmpeqsd_m': 'c5f3c21b00',
    'x_vcmpltps128_r': 'c5f0c2da01',
    'x_vcmpltps128_m': 'c5f0c21b01',
    'x_vcmpltps256_r': 'c5f4c2da01',
    'x_vcmpltps256_m': 'c5f4c21b01',
    'x_vcmpltpd128_r': 'c5f1c2da01',
    'x_vcmpltpd128_m': 'c5f1c21b01',
    'x_vcmpltpd256_r': 'c5f5c2da01',
    'x_vcmpltpd256_m': 'c5f5c21b01',
    'x_vcmpltss_r': 'c5f2c2da01',
    'x_vcmpltss_m': 'c5f2c21b01',
    'x_vcmpltsd_r': 'c5f3c2da01',
    'x_vcmpltsd_m': 'c5f3c21b01',
    'x_vcmpleps128_r': 'c5f0c2da02',
    'x_vcmpleps128_m': 'c5f0c21b02',
    'x_vcmpleps256_r': 'c5f4c2da02',
    'x_vcmpleps256_m': 'c5f4c21b02',
    'x_vcmplepd128_r': 'c5f1c2da02',
    'x_vcmplepd128_m': 'c5f1c21b02',
    'x_vcmplepd256_r': 'c5f5c2da02',
    'x_vcmplepd256_m': 'c5f5c21b02',
    'x_vcmpless_r': 'c5f2c2da02',
    'x_vcmpless_m': 'c5f2c21b02',
    'x_vcmplesd_r': 'c5f3c2da02',
    'x_vcmplesd_m': 'c5f3c21b02',
    'x_vcmpunordps128_r': 'c5f0c2da03',
    'x_vcmpunordps128_m': 'c5f0c21b03',
    'x_vcmpunordps256_r': 'c5f4c2da03',
    'x_vcmpunordps256_m': 'c5f4c21b03',
    'x_vcmpunordpd128_r': 'c5f1c2da03',
    'x_vcmpunordpd128_m': 'c5f1c21b03',
    'x_vcmpunordpd256_r': 'c5f5c2da03',
    'x_vcmpunordpd256_m': 'c5f5c21b03',
    'x_vcmpunordss_r': 'c5f2c2da03',
    'x_vcmpunordss_m': 'c5f2c21b03',
    'x_vcmpunordsd_r': 'c5f3c2da03',
    'x_vcmpunordsd_m': 'c5f3c21b03',
    'x_vcmpneqps128_r': 'c5f0c2da04',
    'x_vcmpneqps128_m': 'c5f0c21b04',
    'x_vcmpneqps256_r': 'c5f4c2da04',
    'x_vcmpneqps256_m': 'c5f4c21b04',
    'x_vcmpneqpd128_r': 'c5f1c2da04',
    'x_vcmpneqpd128_m': 'c5f1c21b04',
    'x_vcmpneqpd256_r': 'c5f5c2da04',
    'x_vcmpneqpd256_m': 'c5f5c21b04',
    'x_vcmpneqss_r': 'c5f2c2da04',
    'x_vcmpneqss_m': 'c5f2c21b04',
    'x_vcmpneqsd_r': 'c5f3c2da04',
    'x_vcmpneqsd_m': 'c5f3c21b04',
    'x_vcmpnltps128_r': 'c5f0c2da05',
    'x_vcmpnltps128_m': 'c5f0c21b05',
    'x_vcmpnltps256_r': 'c5f4c2da05',
    'x_vcmpnltps256_m': 'c5f4c21b05',
    'x_vcmpnltpd128_r': 'c5f1c2da05',
    'x_vcmpnltpd128_m': 'c5f1c21b05',
    'x_vcmpnltpd256_r': 'c5f5c2da05',
    'x_vcmpnltpd256_m': 'c5f5c21b05',
    'x_vcmpnltss_r': 'c5f2c2da05',
    'x_vcmpnltss_m': 'c5f2c21b05',
    'x_vcmpnltsd_r': 'c5f3c2da05',
    'x_vcmpnltsd_m': 'c5f3c21b05',
    'x_vcmpnleps128_r': 'c5f0c2da06',
    'x_vcmpnleps128_m': 'c5f0c21b06',
    'x_vcmpnleps256_r': 'c5f4c2da06',
    'x_vcmpnleps256_m': 'c5f4c21b06',
    'x_vcmpnlepd128_r': 'c5f1c2da06',
    'x_vcmpnlepd128_m': 'c5f1c21b06',
    'x_vcmpnlepd256_r': 'c5f5c2da06',
    'x_vcmpnlepd256_m': 'c5f5c21b06',
    'x_vcmpnless_r': 'c5f2c2da06',
    'x_vcmpnless_m': 'c5f2c21b06',
    'x_vcmpnlesd_r': 'c5f3c2da06',
    'x_vcmpnlesd_m': 'c5f3c21b06',
    'x_vcmpordps128_r': 'c5f0c2da07',
    'x_vcmpordps128_m': 'c5f0c21b07',
    'x_vcmpordps256_r': 'c5f4c2da07',
    'x_vcmpordps256_m': 'c5f4c21b07',
    'x_vcmpordpd128_r': 'c5f1c2da07',
    'x_vcmpordpd128_m': 'c5f1c21b07',
    'x_vcmpordpd256_r': 'c5f5c2da07',
    'x_vcmpordpd256_m': 'c5f5c21b07',
    'x_vcmpordss_r': 'c5f2c2da07',
    'x_vcmpordss_m': 'c5f2c21b07',
    'x_vcmpordsd_r': 'c5f3c2da07',
    'x_vcmpordsd_m': 'c5f3c21b07',
    'x_vcmpeq_uqps128_r': 'c5f0c2da08',
    'x_vcmpeq_uqps128_m': 'c5f0c21b08',
    'x_vcmpeq_uqps256_r': 'c5f4c2da08',
    'x_vcmpeq_uqps256_m': 'c5f4c21b08',
    'x_vcmpeq_uqpd128_r': 'c5f1c2da08',
    'x_vcmpeq_uqpd128_m': 'c5f1c21b08',
    'x_vcmpeq_uqpd256_r': 'c5f5c2da08',
    'x_vcmpeq_uqpd256_m': 'c5f5c21b08',
    'x_vcmpeq_uqss_r': 'c5f2c2da08',
    'x_vcmpeq_uqss_m': 'c5f2c21b08',
    'x_vcmpeq_uqsd_r': 'c5f3c2da08',
    'x_vcmpeq_uqsd_m': 'c5f3c21b08',
    'x_vcmpngeps128_r': 'c5f0c2da09',
    'x_vcmpngeps128_m': 'c5f0c21b09',
    'x_vcmpngeps256_r': 'c5f4c2da09',
    'x_vcmpngeps256_m': 'c5f4c21b09',
    'x_vcmpngepd128_r': 'c5f1c2da09',
    'x_vcmpngepd128_m': 'c5f1c21b09',
    'x_vcmpngepd256_r': 'c5f5c2da09',
    'x_vcmpngepd256_m': 'c5f5c21b09',
    'x_vcmpngess_r': 'c5f2c2da09',
    'x_vcmpngess_m': 'c5f2c21b09',
    'x_vcmpngesd_r': 'c5f3c2da09',
    'x_vcmpngesd_m': 'c5f3c21b09',
    'x_vcmpngtps128_r': 'c5f0c2da0a',
    'x_vcmpngtps128_m': 'c5f0c21b0a',
    'x_vcmpngtps256_r': 'c5f4c2da0a',
    'x_vcmpngtps256_m': 'c5f4c21b0a',
    'x_vcmpngtpd128_r': 'c5f1c2da0a',
    'x_vcmpngtpd128_m': 'c5f1c21b0a',
    'x_vcmpngtpd256_r': 'c5f5c2da0a',
    'x_vcmpngtpd256_m': 'c5f5c21b0a',
    'x_vcmpngtss_r': 'c5f2c2da0a',
    'x_vcmpngtss_m': 'c5f2c21b0a',
    'x_vcmpngtsd_r': 'c5f3c2da0a',
    'x_vcmpngtsd_m': 'c5f3c21b0a',
    'x_vcmpfalseps128_r': 'c5f0c2da0b',
    'x_vcmpfalseps128_m': 'c5f0c21b0b',
    'x_vcmpfalseps256_r': 'c5f4c2da0b',
    'x_vcmpfalseps256_m': 'c5f4c21b0b',
    'x_vcmpfalsepd128_r': 'c5f1c2da0b',
    'x_vcmpfalsepd128_m': 'c5f1c21b0b',
    'x_vcmpfalsepd256_r': 'c5f5c2da0b',
    'x_vcmpfalsepd256_m': 'c5f5c21b0b',
    'x_vcmpfalsess_r': 'c5f2c2da0b',
    'x_vcmpfalsess_m': 'c5f2c21b0b',
    'x_vcmpfalsesd_r': 'c5f3c2da0b',
    'x_vcmpfalsesd_m': 'c5f3c21b0b',
    'x_vcmpneq_oqps128_r': 'c5f0c2da0c',
    'x_vcmpneq_oqps128_m': 'c5f0c21b0c',
    'x_vcmpneq_oqps256_r': 'c5f4c2da0c',
    'x_vcmpneq_oqps256_m': 'c5f4c21b0c',
    'x_vcmpneq_oqpd128_r': 'c5f1c2da0c',
    'x_vcmpneq_oqpd128_m': 'c5f1c21b0c',
    'x_vcmpneq_oqpd256_r': 'c5f5c2da0c',
    'x_vcmpneq_oqpd256_m': 'c5f5c21b0c',
    'x_vcmpneq_oqss_r': 'c5f2c2da0c',
    'x_vcmpneq_oqss_m': 'c5f2c21b0c',
    'x_vcmpneq_oqsd_r': 'c5f3c2da0c',
    'x_vcmpneq_oqsd_m': 'c5f3c21b0c',
    'x_vcmpgeps128_r': 'c5f0c2da0d',
    'x_vcmpgeps128_m': 'c5f0c21b0d',
    'x_vcmpgeps256_r': 'c5f4c2da0d',
    'x_vcmpgeps256_m': 'c5f4c21b0d',
    'x_vcmpgepd128_r': 'c5f1c2da0d',
    'x_vcmpgepd128_m': 'c5f1c21b0d',
    'x_vcmpgepd256_r': 'c5f5c2da0d',
    'x_vcmpgepd256_m': 'c5f5c21b0d',
    'x_vcmpgess_r': 'c5f2c2da0d',
    'x_vcmpgess_m': 'c5f2c21b0d',
    'x_vcmpgesd_r': 'c5f3c2da0d',
    'x_vcmpgesd_m': 'c5f3c21b0d',
    'x_vcmpgtps128_r': 'c5f0c2da0e',
    'x_vcmpgtps128_m': 'c5f0c21b0e',
    'x_vcmpgtps256_r': 'c5f4c2da0e',
    'x_vcmpgtps256_m': 'c5f4c21b0e',
    'x_vcmpgtpd128_r': 'c5f1c2da0e',
    'x_vcmpgtpd128_m': 'c5f1c21b0e',
    'x_vcmpgtpd256_r': 'c5f5c2da0e',
    'x_vcmpgtpd256_m': 'c5f5c21b0e',
    'x_vcmpgtss_r': 'c5f2c2da0e',
    'x_vcmpgtss_m': 'c5f2c21b0e',
    'x_vcmpgtsd_r': 'c5f3c2da0e',
    'x_vcmpgtsd_m': 'c5f3c21b0e',
    'x_vcmptrueps128_r': 'c5f0c2da0f',
    'x_vcmptrueps128_m': 'c5f0c21b0f',
    'x_vcmptrueps256_r': 'c5f4c2da0f',
    'x_vcmptrueps256_m': 'c5f4c21b0f',
    'x_vcmptruepd128_r': 'c5f1c2da0f',
    'x_vcmptruepd128_m': 'c5f1c21b0f',
    'x_vcmptruepd256_r': 'c5f5c2da0f',
    'x_vcmptruepd256_m': 'c5f5c21b0f',
    'x_vcmptruess_r': 'c5f2c2da0f',
    'x_vcmptruess_m': 'c5f2c21b0f',
    'x_vcmptruesd_r': 'c5f3c2da0f',
    'x_vcmptruesd_m': 'c5f3c21b0f',
    'x_vcmpeq_osps128_r': 'c5f0c2da10',
    'x_vcmpeq_osps128_m': 'c5f0c21b10',
    'x_vcmpeq_osps256_r': 'c5f4c2da10',
    'x_vcmpeq_osps256_m': 'c5f4c21b10',
    'x_vcmpeq_ospd128_r': 'c5f1c2da10',
    'x_vcmpeq_ospd128_m': 'c5f1c21b10',
    'x_vcmpeq_ospd256_r': 'c5f5c2da10',
    'x_vcmpeq_ospd256_m': 'c5f5c21b10',
    'x_vcmpeq_osss_r': 'c5f2c2da10',
    'x_vcmpeq_osss_m': 'c5f2c21b10',
    'x_vcmpeq_ossd_r': 'c5f3c2da10',
    'x_vcmpeq_ossd_m': 'c5f3c21b10',
    'x_vcmplt_oqps128_r': 'c5f0c2da11',
    'x_vcmplt_oqps128_m': 'c5f0c21b11',
    'x_vcmplt_oqps256_r': 'c5f4c2da11',
    'x_vcmplt_oqps256_m': 'c5f4c21b11',
    'x_vcmplt_oqpd128_r': 'c5f1c2da11',
    'x_vcmplt_oqpd128_m': 'c5f1c21b11',
    'x_vcmplt_oqpd256_r': 'c5f5c2da11',
    'x_vcmplt_oqpd256_m': 'c5f5c21b11',
    'x_vcmplt_oqss_r': 'c5f2c2da11',
    'x_vcmplt_oqss_m': 'c5f2c21b11',
    'x_vcmplt_oqsd_r': 'c5f3c2da11',
    'x_vcmplt_oqsd_m': 'c5f3c21b11',
    'x_vcmple_oqps128_r': 'c5f0c2da12',
    'x_vcmple_oqps128_m': 'c5f0c21b12',
    'x_vcmple_oqps256_r': 'c5f4c2da12',
    'x_vcmple_oqps256_m': 'c5f4c21b12',
    'x_vcmple_oqpd128_r': 'c5f1c2da12',
    'x_vcmple_oqpd128_m': 'c5f1c21b12',
    'x_vcmple_oqpd256_r': 'c5f5c2da12',
    'x_vcmple_oqpd256_m': 'c5f5c21b12',
    'x_vcmple_oqss_r': 'c5f2c2da12',
    'x_vcmple_oqss_m': 'c5f2c21b12',
    'x_vcmple_oqsd_r': 'c5f3c2da12',
    'x_vcmple_oqsd_m': 'c5f3c21b12',
    'x_vcmpunord_sps128_r': 'c5f0c2da13',
    'x_vcmpunord_sps128_m': 'c5f0c21b13',
    'x_vcmpunord_sps256_r': 'c5f4c2da13',
    'x_vcmpunord_sps256_m': 'c5f4c21b13',
    'x_vcmpunord_spd128_r': 'c5f1c2da13',
    'x_vcmpunord_spd128_m': 'c5f1c21b13',
    'x_vcmpunord_spd256_r': 'c5f5c2da13',
    'x_vcmpunord_spd256_m': 'c5f5c21b13',
    'x_vcmpunord_sss_r': 'c5f2c2da13',
    'x_vcmpunord_sss_m': 'c5f2c21b13',
    'x_vcmpunord_ssd_r': 'c5f3c2da13',
    'x_vcmpunord_ssd_m': 'c5f3c21b13',
    'x_vcmpneq_usps128_r': 'c5f0c2da14',
    'x_vcmpneq_usps128_m': 'c5f0c21b14',
    'x_vcmpneq_usps256_r': 'c5f4c2da14',
    'x_vcmpneq_usps256_m': 'c5f4c21b14',
    'x_vcmpneq_uspd128_r': 'c5f1c2da14',
    'x_vcmpneq_uspd128_m': 'c5f1c21b14',
    'x_vcmpneq_uspd256_r': 'c5f5c2da14',
    'x_vcmpneq_uspd256_m': 'c5f5c21b14',
    'x_vcmpneq_usss_r': 'c5f2c2da14',
    'x_vcmpneq_usss_m': 'c5f2c21b14',
    'x_vcmpneq_ussd_r': 'c5f3c2da14',
    'x_vcmpneq_ussd_m': 'c5f3c21b14',
    'x_vcmpnlt_uqps128_r': 'c5f0c2da15',
    'x_vcmpnlt_uqps128_m': 'c5f0c21b15',
    'x_vcmpnlt_uqps256_r': 'c5f4c2da15',
    'x_vcmpnlt_uqps256_m': 'c5f4c21b15',
    'x_vcmpnlt_uqpd128_r': 'c5f1c2da15',
    'x_vcmpnlt_uqpd128_m': 'c5f1c21b15',
    'x_vcmpnlt_uqpd256_r': 'c5f5c2da15',
    'x_vcmpnlt_uqpd256_m': 'c5f5c21b15',
    'x_vcmpnlt_uqss_r': 'c5f2c2da15',
    'x_vcmpnlt_uqss_m': 'c5f2c21b15',
    'x_vcmpnlt_uqsd_r': 'c5f3c2da15',
    'x_vcmpnlt_uqsd_m': 'c5f3c21b15',
    'x_vcmpnle_uqps128_r': 'c5f0c2da16',
    'x_vcmpnle_uqps128_m': 'c5f0c21b16',
    'x_vcmpnle_uqps256_r': 'c5f4c2da16',
    'x_vcmpnle_uqps256_m': 'c5f4c21b16',
    'x_vcmpnle_uqpd128_r': 'c5f1c2da16',
    'x_vcmpnle_uqpd128_m': 'c5f1c21b16',
    'x_vcmpnle_uqpd256_r': 'c5f5c2da16',
    'x_vcmpnle_uqpd256_m': 'c5f5c21b16',
    'x_vcmpnle_uqss_r': 'c5f2c2da16',
    'x_vcmpnle_uqss_m': 'c5f2c21b16',
    'x_vcmpnle_uqsd_r': 'c5f3c2da16',
    'x_vcmpnle_uqsd_m': 'c5f3c21b16',
    'x_vcmpord_sps128_r': 'c5f0c2da17',
    'x_vcmpord_sps128_m': 'c5f0c21b17',
    'x_vcmpord_sps256_r': 'c5f4c2da17',
    'x_vcmpord_sps256_m': 'c5f4c21b17',
    'x_vcmpord_spd128_r': 'c5f1c2da17',
    'x_vcmpord_spd128_m': 'c5f1c21b17',
    'x_vcmpord_spd256_r': 'c5f5c2da17',
    'x_vcmpord_spd256_m': 'c5f5c21b17',
    'x_vcmpord_sss_r': 'c5f2c2da17',
    'x_vcmpord_sss_m': 'c5f2c21b17',
    'x_vcmpord_ssd_r': 'c5f3c2da17',
    'x_vcmpord_ssd_m': 'c5f3c21b17',
    'x_vcmpeq_usps128_r': 'c5f0c2da18',
    'x_vcmpeq_usps128_m': 'c5f0c21b18',
    'x_vcmpeq_usps256_r': 'c5f4c2da18',
    'x_vcmpeq_usps256_m': 'c5f4c21b18',
    'x_vcmpeq_uspd128_r': 'c5f1c2da18',
    'x_vcmpeq_uspd128_m': 'c5f1c21b18',
    'x_vcmpeq_uspd256_r': 'c5f5c2da18',
    'x_vcmpeq_uspd256_m': 'c5f5c21b18',
    'x_vcmpeq_usss_r': 'c5f2c2da18',
    'x_vcmpeq_usss_m': 'c5f2c21b18',
    'x_vcmpeq_ussd_r': 'c5f3c2da18',
    'x_vcmpeq_ussd_m': 'c5f3c21b18',
    'x_vcmpnge_uqps128_r': 'c5f0c2da19',
    'x_vcmpnge_uqps128_m': 'c5f0c21b19',
    'x_vcmpnge_uqps256_r': 'c5f4c2da19',
    'x_vcmpnge_uqps256_m': 'c5f4c21b19',
    'x_vcmpnge_uqpd128_r': 'c5f1c2da19',
    'x_vcmpnge_uqpd128_m': 'c5f1c21b19',
    'x_vcmpnge_uqpd256_r': 'c5f5c2da19',
    'x_vcmpnge_uqpd256_m': 'c5f5c21b19',
    'x_vcmpnge_uqss_r': 'c5f2c2da19',
    'x_vcmpnge_uqss_m': 'c5f2c21b19',
    'x_vcmpnge_uqsd_r': 'c5f3c2da19',
    'x_vcmpnge_uqsd_m': 'c5f3c21b19',
    'x_vcmpngt_uqps128_r': 'c5f0c2da1a',
    'x_vcmpngt_uqps128_m': 'c5f0c21b1a',
    'x_vcmpngt_uqps256_r': 'c5f4c2da1a',
    'x_vcmpngt_uqps256_m': 'c5f4c21b1a',
    'x_vcmpngt_uqpd128_r': 'c5f1c2da1a',
    'x_vcmpngt_uqpd128_m': 'c5f1c21b1a',
    'x_vcmpngt_uqpd256_r': 'c5f5c2da1a',
    'x_vcmpngt_uqpd256_m': 'c5f5c21b1a',
    'x_vcmpngt_uqss_r': 'c5f2c2da1a',
    'x_vcmpngt_uqss_m': 'c5f2c21b1a',
    'x_vcmpngt_uqsd_r': 'c5f3c2da1a',
    'x_vcmpngt_uqsd_m': 'c5f3c21b1a',
    'x_vcmpfalse_osps128_r': 'c5f0c2da1b',
    'x_vcmpfalse_osps128_m': 'c5f0c21b1b',
    'x_vcmpfalse_osps256_r': 'c5f4c2da1b',
    'x_vcmpfalse_osps256_m': 'c5f4c21b1b',
    'x_vcmpfalse_ospd128_r': 'c5f1c2da1b',
    'x_vcmpfalse_ospd128_m': 'c5f1c21b1b',
    'x_vcmpfalse_ospd256_r': 'c5f5c2da1b',
    'x_vcmpfalse_ospd256_m': 'c5f5c21b1b',
    'x_vcmpfalse_osss_r': 'c5f2c2da1b',
    'x_vcmpfalse_osss_m': 'c5f2c21b1b',
    'x_vcmpfalse_ossd_r': 'c5f3c2da1b',
    'x_vcmpfalse_ossd_m': 'c5f3c21b1b',
    'x_vcmpneq_osps128_r': 'c5f0c2da1c',
    'x_vcmpneq_osps128_m': 'c5f0c21b1c',
    'x_vcmpneq_osps256_r': 'c5f4c2da1c',
    'x_vcmpneq_osps256_m': 'c5f4c21b1c',
    'x_vcmpneq_ospd128_r': 'c5f1c2da1c',
    'x_vcmpneq_ospd128_m': 'c5f1c21b1c',
    'x_vcmpneq_ospd256_r': 'c5f5c2da1c',
    'x_vcmpneq_ospd256_m': 'c5f5c21b1c',
    'x_vcmpneq_osss_r': 'c5f2c2da1c',
    'x_vcmpneq_osss_m': 'c5f2c21b1c',
    'x_vcmpneq_ossd_r': 'c5f3c2da1c',
    'x_vcmpneq_ossd_m': 'c5f3c21b1c',
    'x_vcmpge_oqps128_r': 'c5f0c2da1d',
    'x_vcmpge_oqps128_m': 'c5f0c21b1d',
    'x_vcmpge_oqps256_r': 'c5f4c2da1d',
    'x_vcmpge_oqps256_m': 'c5f4c21b1d',
    'x_vcmpge_oqpd128_r': 'c5f1c2da1d',
    'x_vcmpge_oqpd128_m': 'c5f1c21b1d',
    'x_vcmpge_oqpd256_r': 'c5f5c2da1d',
    'x_vcmpge_oqpd256_m': 'c5f5c21b1d',
    'x_vcmpge_oqss_r': 'c5f2c2da1d',
    'x_vcmpge_oqss_m': 'c5f2c21b1d',
    'x_vcmpge_oqsd_r': 'c5f3c2da1d',
    'x_vcmpge_oqsd_m': 'c5f3c21b1d',
    'x_vcmpgt_oqps128_r': 'c5f0c2da1e',
    'x_vcmpgt_oqps128_m': 'c5f0c21b1e',
    'x_vcmpgt_oqps256_r': 'c5f4c2da1e',
    'x_vcmpgt_oqps256_m': 'c5f4c21b1e',
    'x_vcmpgt_oqpd128_r': 'c5f1c2da1e',
    'x_vcmpgt_oqpd128_m': 'c5f1c21b1e',
    'x_vcmpgt_oqpd256_r': 'c5f5c2da1e',
    'x_vcmpgt_oqpd256_m': 'c5f5c21b1e',
    'x_vcmpgt_oqss_r': 'c5f2c2da1e',
    'x_vcmpgt_oqss_m': 'c5f2c21b1e',
    'x_vcmpgt_oqsd_r': 'c5f3c2da1e',
    'x_vcmpgt_oqsd_m': 'c5f3c21b1e',
    'x_vcmptrue_usps128_r': 'c5f0c2da1f',
    'x_vcmptrue_usps128_m': 'c5f0c21b1f',
    'x_vcmptrue_usps256_r': 'c5f4c2da1f',
    'x_vcmptrue_usps256_m': 'c5f4c21b1f',
    'x_vcmptrue_uspd128_r': 'c5f1c2da1f',
    'x_vcmptrue_uspd128_m': 'c5f1c21b1f',
    'x_vcmptrue_uspd256_r': 'c5f5c2da1f',
    'x_vcmptrue_uspd256_m': 'c5f5c21b1f',
    'x_vcmptrue_usss_r': 'c5f2c2da1f',
    'x_vcmptrue_usss_m': 'c5f2c21b1f',
    'x_vcmptrue_ussd_r': 'c5f3c2da1f',
    'x_vcmptrue_ussd_m': 'c5f3c21b1f',
    'x_cmpeqps_r': '0fc2da00',
    'x_cmpeqps_m': '0fc21b00',
    'x_cmpeqpd_r': '660fc2da00',
    'x_cmpeqpd_m': '660fc21b00',
    'x_cmpeqss_r': 'f30fc2da00',
    'x_cmpeqss_m': 'f30fc21b00',
    'x_cmpeqsd_r': 'f20fc2da00',
    'x_cmpeqsd_m': 'f20fc21b00',
    'x_cmpltps_r': '0fc2da01',
    'x_cmpltps_m': '0fc21b01',
    'x_cmpltpd_r': '660fc2da01',
    'x_cmpltpd_m': '660fc21b01',
    'x_cmpltss_r': 'f30fc2da01',
    'x_cmpltss_m': 'f30fc21b01',
    'x_cmpltsd_r': 'f20fc2da01',
    'x_cmpltsd_m': 'f20fc21b01',
    'x_cmpleps_r': '0fc2da02',
    'x_cmpleps_m': '0fc21b02',
    'x_cmplepd_r': '660fc2da02',
    'x_cmplepd_m': '660fc21b02',
    'x_cmpless_r': 'f30fc2da02',
    'x_cmpless_m': 'f30fc21b02',
    'x_cmplesd_r': 'f20fc2da02',
    'x_cmplesd_m': 'f20fc21b02',
    'x_cmpunordps_r': '0fc2da03',
    'x_cmpunordps_m': '0fc21b03',
    'x_cmpunordpd_r': '660fc2da03',
    'x_cmpunordpd_m': '660fc21b03',
    'x_cmpunordss_r': 'f30fc2da03',
    'x_cmpunordss_m': 'f30fc21b03',
    'x_cmpunordsd_r': 'f20fc2da03',
    'x_cmpunordsd_m': 'f20fc21b03',
    'x_cmpneqps_r': '0fc2da04',
    'x_cmpneqps_m': '0fc21b04',
    'x_cmpneqpd_r': '660fc2da04',
    'x_cmpneqpd_m': '660fc21b04',
    'x_cmpneqss_r': 'f30fc2da04',
    'x_cmpneqss_m': 'f30fc21b04',
    'x_cmpneqsd_r': 'f20fc2da04',
    'x_cmpneqsd_m': 'f20fc21b04',
    'x_cmpnltps_r': '0fc2da05',
    'x_cmpnltps_m': '0fc21b05',
    'x_cmpnltpd_r': '660fc2da05',
    'x_cmpnltpd_m': '660fc21b05',
    'x_cmpnltss_r': 'f30fc2da05',
    'x_cmpnltss_m': 'f30fc21b05',
    'x_cmpnltsd_r': 'f20fc2da05',
    'x_cmpnltsd_m': 'f20fc21b05',
    'x_cmpnleps_r': '0fc2da06',
    'x_cmpnleps_m': '0fc21b06',
    'x_cmpnlepd_r': '660fc2da06',
    'x_cmpnlepd_m': '660fc21b06',
    'x_cmpnless_r': 'f30fc2da06',
    'x_cmpnless_m': 'f30fc21b06',
    'x_cmpnlesd_r': 'f20fc2da06',
    'x_cmpnlesd_m': 'f20fc21b06',
    'x_cmpordps_r': '0fc2da07',
    'x_cmpordps_m': '0fc21b07',
    'x_cmpordpd_r': '660fc2da07',
    'x_cmpordpd_m': '660fc21b07',
    'x_cmpordss_r': 'f30fc2da07',
    'x_cmpordss_m': 'f30fc21b07',
    'x_cmpordsd_r': 'f20fc2da07',
    'x_cmpordsd_m': 'f20fc21b07',
}


def asm_line(mn, e, shape):
    reg = "%ymm" if e == "vex256" else "%xmm"
    s2 = ("%s2" % reg) if shape == "r" else "(%rbx)"
    if e in ("leg", "legs"):
        return "%s %s, %%xmm3" % (mn, s2)
    return "%s %s, %s1, %s3" % (mn, s2, reg, reg)


def measure():
    """WORD from objdump's disassembly of `vcmpps $p`, and CLANG from encode_forms of every function's line."""
    import oracle_availability as OA
    words = {}
    with tempfile.TemporaryDirectory(prefix="x86lean-cmpword-") as td:
        src, obj = os.path.join(td, "w.s"), os.path.join(td, "w.o")
        open(src, "w", encoding="utf-8").write("    .text\n" + "".join("    vcmpps $%d, %%ymm1, %%ymm2, %%ymm0\n" % p for p in range(32)))
        subprocess.run(["clang", "-target", "x86_64-unknown-linux-gnu", "-c", src, "-o", obj], check=True)
        dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", obj], capture_output=True, text=True).stdout
        got = [ln.split()[1] for ln in dis.splitlines() if "vcmp" in ln]
    for p, mn in enumerate(got):
        words[p] = mn[len("vcmp"):-len("ps")]
    print("WORD = %r" % words)
    enc = OA.encode_forms([asm_line(mn, e, s) for _f, mn, _p, _w, e, s, _b in OPS])
    print("CLANG = {")
    for fn, mn, _p, _w, e, s, _b in OPS:
        print("    %r: %r," % (fn, enc[asm_line(mn, e, s)]))
    print("}")
    return 0


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    bad = [fn for fn, *_r, bs in OPS if CLANG.get(fn) != bs]
    say(len(CLANG) == len(OPS) == 448 and not bad,
        "the SDM derivation gives clang's bytes for all %d functions (so WORD[p] spells predicate p to the assembler)%s"
        % (len(OPS), (": %s" % bad[:5]) if bad else ""))
    tb = [p for p in range(32) for r in OUTCOMES if holds_rule(p, r) != (r in table(p)[0])]
    ts = [p for p in range(32) if signals_rule(p) != table(p)[1]]
    say(not tb and not ts, "the bit structure and Table 3-1 read through LLVM's words agree at all 32 predicates "
        "(relation %s, signalling %s)" % (tb or "0 off", ts or "0 off"))
    leg = [p for p in range(8) for r in OUTCOMES if holds_rule(p, r) != {
        0: r == "eq", 1: r == "lt", 2: r in ("lt", "eq"), 3: r == "un", 4: r != "eq", 5: r != "lt",
        6: r in ("gt", "un"), 7: r != "un"}[p]]
    say(not leg and [signals_rule(p) for p in range(8)] == [False, True, True, False, False, True, True, False],
        "predicates 0-7 equal x86isa's source (cmp-spec.lisp: unordered true at UNORD NEQ NLT NLE; QNaN signals at LT LE "
        "NLT NLE)")
    build()
    say(len(ROWS) == len({r[0] for r in ROWS}) == sum(8 if scalar(o[4]) else 5 for o in OPS) + 8, "%d rows over %d functions, 8 of them near rows, names distinct" % (len(ROWS), len(OPS)))
    say(sorted(disagreements(_arm(order=_one_apart_equal))) == sorted(r[0] for r in ROWS[-8:]), "(m) is refused by each of the 8 near rows and by no other")
    rp = reach_by_predicate()
    miss = {p: sorted(set(OUTCOMES + ("qnan-only",)) - s) for p, s in rp.items() if set(OUTCOMES + ("qnan-only",)) - s}
    say(not miss, "every predicate's rows reach gt, lt, eq, unordered and a QNaN-only lane%s" % (
        (": missing %s" % miss) if miss else ""))
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    try:
        committed = open(os.path.join(HERE, "cmp_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed cmp_ops.S equals `--asm`")
    print("✅ mk_cmp_rows selftest" if ok else "⛔ mk_cmp_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/cmp_ops.S — D436 set AH: VCMPPS/VCMPPD at all 32 predicates at VEX.128 and VEX.256, VCMPSS/VCMPSD at all
   32, and CMPPS/CMPPD/CMPSS/CMPSD at predicates 0-7, register and memory, in D361's frame (copied below unchanged from
   `vexsiln_ops.S`), so `cmp_probe.c` runs them against `cmp_rows.h`: YMM3 = DEST, YMM1 = SRC1 (VEX.vvvv), YMM2 (a
   register form) or RBX = &mem[off] (a memory form) = SRC2; at the legacy encoding YMM3 is DEST and SRC1. GENERATED by
   `mk_cmp_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run unless each
   function's bytes are the ones the generator declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, _p, _w, e, shape, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, asm_line(mn, e, shape), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    if "--measure" in sys.argv:
        return measure()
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
    print("/* GENERATED by hwprobe/mk_cmp_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _p, _w, _e, _s, y1, y2, y3, f, mx, mem, off, w3, wmx, wf in ROWS:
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
