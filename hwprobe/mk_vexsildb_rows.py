#!/usr/bin/env python3
"""hwprobe/mk_vexsildb_rows.py — set DB, first half (row 605): rows at the edge of a comparison and of a saturating sum, for each VEX and
legacy form of PMIN, PMAX (bytes, words, doublewords) and of the eight saturating adds and subtracts whose older rows let a wrong rule of
the list below through, in D361's frame (`vexsile_probe.c`, YMM1 = SRC1, YMM2 or [RBX] = SRC2, YMM3 = DEST; at legacy the first source is
DEST). No new form. The second half, EVEX, is a generator of its own and takes the operands, the wrong rules and the first derivation from here.

WHY. The older rows of a doubleword PMIN or PMAX, at legacy and at VEX, hold one pair of elements that differ in bit 0 alone, or two, and in each
the first source is the smaller: a comparison that ignores the low 15 bits and answers a tie with one fixed source passed every row.

THE OPERANDS of a PMIN or PMAX. A pair of elements is DECIDED at a bit when the two agree above it and differ in it; below it the smaller
one has ones and the larger one zeros, so a comparison that does not read the bit answers the opposite, and at bit 0, where nothing is below, it
sees a tie. One pair tells one bit. Each lane of 16 bytes of a FIRST row holds bit 0 with the first source smaller and with it larger, the top
bit, and two values whose difference overflows; a lane of words or bytes has room for more, for words the bits of `WALK`, others in each lane. A
lane of doublewords has not, so such a form has a SECOND row: in each lane bit 15, the top bit of the low half, and three bits of `WALK`. THE
OPERANDS of a saturating sum are chosen by the exact result (`sum_lanes`): each limit, one past it, the farthest past it, zero, and values in
range; for a signed subtract the upper limit is -1 less the least value, whose negation does not fit, and one element takes from the largest.

THE WRONG RULES are `faults_of`; each lane must refuse each of them by itself, in the rows of its form together. One is not on that list, because a form has too few elements
for it: "the comparison does not read bit q", for each q. `--bits` prints which q the rows of a form, the older ones too, tell.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by `rule` below, from the SDM's Operation sections, and by set AV's own
textbook (PMAXUD, which that has not, as the complement of PMINUD of the complements).

Usage: mk_vexsildb_rows.py [--plant | --plant-op | --plant-hi | --asm | --summary | --refuse-wrong | --open | --bits | --anchors | --check | --selftest]"""
import functools
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexa_rows as AV  # noqa: E402  set AV's textbook, KIND
import mk_evexky_rows as CY  # noqa: E402  els, out, block_check
import mk_vexsilcz_rows as CZ  # noqa: E402  the frame's writers

M128 = (1 << 128) - 1
MX = 0x1f80
OPC = {"pminub": ("", "da"), "pmaxub": ("", "de"), "pminsw": ("", "ea"), "pmaxsw": ("", "ee"), "pminuw": ("38", "3a"), "pmaxuw": ("38", "3e"),
       "pminsd": ("38", "39"), "pmaxsd": ("38", "3d"), "pminud": ("38", "3b"), "pmaxud": ("38", "3f"),
       "paddsb": ("", "ec"), "paddsw": ("", "ed"), "paddusb": ("", "dc"), "paddusw": ("", "dd"),
       "psubsb": ("", "e8"), "psubsw": ("", "e9"), "psubusb": ("", "d8"), "psubusw": ("", "d9")}   # (the map after 0F, the opcode)
WALK = {16: (8, 7, 4, 11, 2, 5, 3, 13, 6, 9, 10, 1), 32: (16, 8, 24, 12, 4, 20, 28, 2, 7, 23, 10, 18)}   # 3 a lane; a lane of doublewords has bit 15 too
SECOND = ("low-16-signed",)           # the wrong rules that a form's second row answers, in each lane
ROWS = []


def kind(mn):
    """(minmax or sum, the operation, signed, the element's width) of a mnemonic without its v."""
    m = re.fullmatch(r"p(min|max)([su])([bwd])", mn)
    if m:
        return "minmax", m.group(1), m.group(2) == "s", {"b": 8, "w": 16, "d": 32}[m.group(3)]
    m = re.fullmatch(r"p(add|sub)(us|s)([bw])", mn)
    return "sum", m.group(1), m.group(2) == "s", {"b": 8, "w": 16}[m.group(3)]


def rows_of(mn):
    return 2 if mn[-1] == "d" else 1


# ── THE WRONG RULES ──────────────────────────────────────────────────────────────────────────────────────────────────
def signed(v, w):
    return v - (1 << w) if v >> (w - 1) else v


def minmax_faults(op, sg, w):
    """{name: f(x, y) -> the element}, x and y without sign. A comparison that sees no difference answers with the first or the second source."""
    def pick(less, tie):
        """the smaller or larger by less(x, y); `tie` is the source given when neither is less"""
        def f(x, y):
            if less(x, y):
                return x if op == "min" else y
            if less(y, x):
                return y if op == "min" else x
            return (x, y)[tie]
        return f

    def key(v):
        return signed(v, w) if sg else v

    def other(v):
        return v if sg else signed(v, w)
    res = {"min-for-max": lambda x, y: x if (key(x) >= key(y)) == (op == "min") else y,
           "first-source": lambda x, y: x, "second-source": lambda x, y: y,
           "other-sign": pick(lambda x, y: other(x) < other(y), 0),
           "sign-of-the-difference": pick(lambda x, y: signed((x - y) % (1 << w), w) < 0, 0),
           "halves-apart": lambda x, y: sum(pick(lambda p, q: (signed(p, w // 2) < signed(q, w // 2)) if sg and i else p < q, 0)(
               x >> w // 2 * i & (1 << w // 2) - 1, y >> w // 2 * i & (1 << w // 2) - 1) << w // 2 * i for i in (0, 1))}
    for tie, nm in enumerate(("first", "second")):
        for k in range(1, w):
            res["low-%d-ignored/%s" % (k, nm)] = pick(lambda x, y, k=k: key(x >> k << k) < key(y >> k << k), tie)
        res["top-bit-ignored/%s" % nm] = pick(lambda x, y: x % (1 << w - 1) < y % (1 << w - 1), tie)
    if w == 32:                                                    # a comparison of two halves, the low one read with a sign too
        res["low-16-signed"] = pick(lambda x, y: (key(x) >> 16, signed(x & 0xffff, 16)) < (key(y) >> 16, signed(y & 0xffff, 16)), 0)
    return res


def sum_faults(op, sg, w):
    """{name: f(x, y) -> the element}; the wrong rules of the exact result are f(v)."""
    lo, hi = (-(1 << w - 1), (1 << w - 1) - 1) if sg else (0, (1 << w) - 1)
    half, g = 1 << w - 1, 1 if op == "add" else -1

    def c(v):
        return max(lo, min(hi, v))

    def key(v):
        return signed(v, w) if sg else v
    far = (2 * hi if op == "add" else hi - lo), (2 * lo if op == "add" else lo - hi)
    val = {"wraps": lambda v: v, "always-saturates": lambda v: hi if v > 0 else lo if v < 0 else 0, "zero-for-the-limit": lambda v: v if lo <= v <= hi else 0,
           "at-top-wrong": lambda v: c(v) ^ (v == hi), "zero-wrong": lambda v: c(v) ^ (v == 0), "limit-one-lower": lambda v: max(lo, min(hi - 1, v)),
           "limit-one-higher": lambda v: max(lo + 1, min(hi, v)), "in-range-wrong": lambda v: c(v) ^ (0 < v < hi)}
    if sg or op == "add":                                          # the exact result can pass the top
        val.update({"one-over-wraps": lambda v: v if v == hi + 1 else c(v), "over-by-half-wraps": lambda v: v if hi < v <= hi + half // 2 else c(v),
                    "farthest-over-wraps": lambda v: v if v == far[0] else c(v), "top-limit-alone": lambda v: min(v, hi)})
    if sg or op == "sub":                                          # and the bottom
        val.update({"one-under-wraps": lambda v: v if v == lo - 1 else c(v), "under-by-half-wraps": lambda v: v if lo - half // 2 <= v < lo else c(v),
                    "farthest-under-wraps": lambda v: v if v == far[1] else c(v), "low-limit-alone": lambda v: max(v, lo)})
    if sg:
        val.update({"at-bottom-wrong": lambda v: c(v) ^ (v == lo), "negative-in-range-wrong": lambda v: c(v) ^ (lo < v < 0), "wrong-end": lambda v: lo if v > hi else hi if v < lo else v})
        del val["zero-wrong"]                                      # zero is no limit of a signed sum: a value in range like another
    else:
        val["top-bit-in-range-wrong"] = lambda v: c(v) ^ (half <= v < hi)
    if not sg and op == "sub":                                     # what is the right rule under another name for an unsigned subtract
        del val["zero-for-the-limit"], val["low-limit-alone"]
    if not sg and op == "add":
        del val["top-limit-alone"]
    res = {k: (lambda x, y, f=f: f(key(x) + g * key(y))) for k, f in val.items()}
    o_lo, o_hi = (0, (1 << w) - 1) if sg else (-half, half - 1)
    res["other-sign"] = lambda x, y: max(o_lo, min(o_hi, (x + g * y) if sg else signed(x, w) + g * signed(y, w)))
    res["other-operation"] = lambda x, y: c(key(x) - g * key(y))
    res["first-source"], res["second-source"] = (lambda x, y: x), (lambda x, y: y)
    if op == "sub":
        res["sources-exchanged"] = lambda x, y: c(key(y) - key(x))
        if sg:                                                     # a subtract done as an addition that saturates on the way
            res["sat-of-the-negation"] = lambda x, y: c(key(x) + c(-key(y)))
            res["sat-of-x-plus-one"] = lambda x, y: c(c(key(x) + 1) - key(y) - 1)
    return res


@functools.lru_cache(maxsize=None)
def faults_of(mn):
    k, op, sg, w = kind(mn)
    return minmax_faults(op, sg, w) if k == "minmax" else sum_faults(op, sg, w)


def rule(mn, a, b, fault=None):
    """The destination's bytes below the vector length, `a` the first source (SDM Vol. 2B: PMINSB and its kin, PADDSB, PADDUSB, PSUBSB, PSUBUSB)."""
    k, op, sg, w = kind(mn)
    if fault:
        f = faults_of(mn)[fault]
        return CY.out([f(x, y) for x, y in zip(CY.els(a, w), CY.els(b, w))], w)
    x, y = CY.els(a, w, sg), CY.els(b, w, sg)
    if k == "minmax":
        return CY.out([p if (p < q if op == "min" else p > q) else q for p, q in zip(x, y)], w)
    lo, hi = (-(1 << w - 1), (1 << w - 1) - 1) if sg else (0, (1 << w) - 1)
    return CY.out([lo if v < lo else hi if v > hi else v for v in ((p + q if op == "add" else p - q) for p, q in zip(x, y))], w)


def textbook(mn, a, b):
    """The same by set AV's textbook, lane by lane."""
    def inv(v):
        return bytes(255 - x for x in v)
    if mn == "pmaxud":
        return inv(textbook("pminud", inv(a), inv(b)))
    return b"".join(AV.KIND["v" + mn](a[i:i + 16], b[i:i + 16]) for i in range(0, len(a), 16))


# ── THE OPERANDS ─────────────────────────────────────────────────────────────────────────────────────────────────────
def decided(rnd, w, q, sg):
    """(the smaller, the larger), without sign, decided at bit q: equal above it, ones below it in the smaller and zeros in the larger."""
    if sg and q == w - 1:                                          # the sign: the negative one is the smaller, and larger below the sign
        return 3 << w - 2 | rnd.getrandbits(w - 2), rnd.getrandbits(w - 2)
    up = rnd.getrandbits(w - 1 - q) << q + 1 if q < w - 1 else 0
    return up | (1 << q) - 1, up | 1 << q


def far_apart(rnd, w, sg):
    """(the smaller, the larger) whose difference does not fit a signed element."""
    e = rnd.getrandbits(w - 3)
    s, l = e, (3 << w - 2) + rnd.getrandbits(w - 3)
    return ((1 << w - 1) + s, (1 << w - 2) + (l & (1 << w - 3) - 1)) if sg else (s, l)


def minmax_lanes(mn, k, rnd):
    """(first, second) of row k: four lanes of 16 bytes, each a list of elements."""
    _k, _op, sg, w = kind(mn)
    res = []
    for lane in range(4):
        core = [(decided(rnd, w, 0, sg), 0), (decided(rnd, w, 0, sg), 1), (decided(rnd, w, w - 1, sg), rnd.getrandbits(1)), (far_apart(rnd, w, sg), rnd.getrandbits(1))]
        if w == 8:
            core = [(decided(rnd, w, q, sg), t) for q in range(7) for t in (0, 1)] + core[2:]
        elif w == 16:
            core += [(decided(rnd, w, WALK[16][0], sg), lane & 1)] + [(decided(rnd, w, q, sg), i & 1) for i, q in enumerate((WALK[16][1:] * 2)[3 * lane:3 * lane + 3])]
        elif k:
            core = [(decided(rnd, w, q, sg), (i + lane) & 1) for i, q in enumerate((15,) + WALK[32][3 * lane:3 * lane + 3])]
        rnd.shuffle(core)
        res.append([(l, s) if t else (s, l) for (s, l), t in core])
    return res


def sum_lanes(mn, _k, rnd):
    """The same for a saturating sum: each element from its exact result, or from (that, the first source)."""
    _k2, op, sg, w = kind(mn)
    lo, hi = (-(1 << w - 1), (1 << w - 1) - 1) if sg else (0, (1 << w) - 1)
    half = 1 << w - 1
    if sg:
        want = [hi, hi + 1, lo, lo - 1, 2 * hi, 2 * lo, None, None] if op == "add" else [(hi, -1), hi + 1, lo, lo - 1, hi - lo, lo - hi, (None, hi), None]
    elif op == "add":
        want = [hi, hi + 1, 2 * hi, 0, half + half // 2 + 3, hi + half // 4, None, None]
    else:
        want = [hi, -1, -hi, 0, half + half // 2 + 3, -(half // 4), None, None]
    res = []
    for _lane in range(4):
        vals = want + ([None, None, hi - 1, lo + 1, None, None, None, None] if w == 8 else [])   # no more limits than the list asks for: their results are alike
        pairs = []
        for i, v in enumerate(vals):
            v, at = v if isinstance(v, tuple) else (v, None)
            if v is None:                                          # a value in range, away from the limits, of either sign
                v = rnd.randint(lo + 3, -2) if sg and i & 1 else rnd.randint(2, hi - 3)
            x_lo, x_hi = (max(lo, v - hi), min(hi, v - lo)) if op == "add" else (max(lo, v + lo), min(hi, v + hi))
            x = rnd.randint(x_lo, x_hi) if at is None else at
            y = v - x if op == "add" else x - v
            if not (x and y) and x_lo + 2 < x_hi:                  # a zero source only where the result leaves no other
                x = rnd.randint(x_lo + 1, x_hi - 1)
                y = v - x if op == "add" else x - v
            pairs.append((x % (1 << w), y % (1 << w)))
        rnd.shuffle(pairs)
        res.append(pairs)
    return res


def arrange(rnd, pairs, res, lane, alike):
    """`pairs` in an order such that no two places of `alike` (places that the older rows do not tell apart) have the same result in `res`:
    two elements of one lane (`lane` elements each) change places as long as that leaves fewer such pairs. The lanes keep their elements."""
    pairs, res = list(pairs), list(res)
    near = {}
    for p, q in alike:
        near.setdefault(p, []).append(q)
        near.setdefault(q, []).append(p)

    def clash(p):
        return sum(res[p] == res[q] for q in near.get(p, ()))
    for _step in range(4000):
        bad = [p for p in near if clash(p)]
        if not bad:
            break
        p = rnd.choice(bad)
        q = p - p % lane + rnd.randrange(lane)
        before = clash(p) + clash(q)
        for v in (pairs, res):
            v[p], v[q] = v[q], v[p]
        if clash(p) + clash(q) > before:
            for v in (pairs, res):
                v[p], v[q] = v[q], v[p]
    return pairs


def sources(mn, k, name, nb, old, lanes_of=None, w=None, rule_of=None, open_of=None, places_of=None, strict=True):
    """(first, second) of row k, `nb` bytes each: of the row's own draws the first that will do. A first row refuses the list in each lane, but
    for `SECOND`, and, beside the older rows `old`, tells each two places apart; a second row (doublewords) refuses `SECOND`. The second half's
    generator gives its own operands and rules, and where it is not `strict` a first row may leave places alike: a further row is there for them."""
    w = w or kind(mn)[3]
    lanes_of = lanes_of or (minmax_lanes if kind(mn)[0] == "minmax" else sum_lanes)
    rule_of, open_of, places_of = rule_of or rule, open_of or let_through, places_of or places
    alike = places_of(mn, old) if old else []
    for t in range(60):
        rnd = random.Random("set DB %s %d" % (name, t))
        pairs = [p for lane in lanes_of(mn, k, rnd) for p in lane][:8 * nb // w]
        a, b = (CY.out([p[i] for p in pairs], w) for i in (0, 1))
        if not k:
            res = CY.els(rule_of(mn, a, b), w)
            if any(res[p] == res[q] for p, q in alike):
                pairs = arrange(rnd, pairs, res, 128 // w, alike)
                a, b = (CY.out([p[i] for p in pairs], w) for i in (0, 1))
        left = [f for _i, f in open_of(mn, [(a, b)])[1] if (f in SECOND) == bool(k)]
        if not left and (k or not (places_of(mn, old + [(a, b)]) and (strict or t < 8))):
            return a, b
    raise SystemExit("⛔ mk_vexsildb_rows: no draw of %s will do: it lets through %s, places alike %s" % (name, open_of(mn, [(a, b)])[1][:6], places_of(mn, old + [(a, b)])[:6]))


def let_through(mn, pairs, whole=False):
    """(how many questions, [(lane, wrong rule)] that no pair of operands refuses), each lane of 16 bytes by itself, or the `whole` result."""
    nb = len(pairs[0][0]) if pairs else 16
    lanes = [slice(0, nb)] if whole else [slice(i, i + 16) for i in range(0, nb, 16)]
    rs = [rule(mn, a, b) for a, b in pairs]
    n, res = 0, []
    for f in faults_of(mn):
        ws = [rule(mn, a, b, f) for a, b in pairs]
        n += len(lanes)
        res += [(i, f) for i, s in enumerate(lanes) if all(x[s] == r[s] for x, r in zip(ws, rs))]
    return n, res


def places(mn, pairs):
    """the pairs of places of the vector whose results are equal in every row, so that an exchange of the two would pass"""
    z, rs = kind(mn)[3] // 8, [rule(mn, a, b) for a, b in pairs]
    at = range(0, len(pairs[0][0]), z)
    return [(p // z, q // z) for p in at for q in at if p < q and all(r[p:p + z] == r[q:q + z] for r in rs)]


def bits_told(mn, pairs):
    """the bits q of a PMIN's or PMAX's comparison such that some row refuses a comparison that does not read q, whichever source a tie gives"""
    k, op, sg, w = kind(mn)
    if k != "minmax":
        return None
    told = set()
    for q in range(w):
        for tie in (0, 1):
            def f(x, y):
                p, r = x & ~(1 << q), y & ~(1 << q)
                p, r = (signed(p, w), signed(r, w)) if sg else (p, r)
                return (x, y)[tie] if p == r else x if (p < r) == (op == "min") else y
            if all(CY.out([f(x, y) for x, y in zip(CY.els(a, w), CY.els(b, w))], w) == rule(mn, a, b) for a, b in pairs):
                break
        else:
            told.add(q)
    return told


# ── THE FORMS, and what their older rows leave open ──────────────────────────────────────────────────────────────────
def older_rows():
    """((legacy, mnemonic, length, shape), the first source's bytes, the second's) of each older silicon row of these instructions."""
    import mk_simda_rows as SA
    import mk_vexsilg_rows as VG
    import mk_vexsilk_rows as VK
    import mk_vexsiln_rows as VN
    import mk_vexsilt_rows as VT
    res = []

    def add(leg, mn, ln, sh, a, b):
        if mn in OPC:
            res.append(((leg, mn, ln, sh), (a & (1 << ln) - 1).to_bytes(ln // 8, "little"), (b & (1 << ln) - 1).to_bytes(ln // 8, "little")))
    for m in (VG, VK, VN, VT):
        m.build()
        for r in m.ROWS:
            add(False, r[2], r[3], r[4], r[5], m.src2(r[3], r[4], r[6], r[10], r[11]))
    for st in SA.SETS if hasattr(SA, "SETS") else "abcdef":
        SA.select(st)
        SA.build()
        for r in SA.ROWS:
            add(True, r[2], 128, "r" if r[1].endswith("_xx") else "m", r[3], r[4])
    return res


def older_by_form():
    by = {}
    for key, a, b in older_rows():
        by.setdefault(key, []).append((a, b))
    return by


OLDER = {}


def older():
    if not OLDER:
        OLDER.update(older_by_form())
    return OLDER


FORMS = [(leg, mn, ln, sh) for leg in (False, True) for mn in OPC for ln in ((128,) if leg else (128, 256)) for sh in "rm"]   # the model's


def gap(form):
    """(the wrong rules that no older row of the form refuses, the pairs of places that none tells apart)"""
    v = older()[form]
    return [f for _i, f in let_through(form[1], v, True)[1]], places(form[1], v)


def enc(leg, mn, ln, sh):
    """66 0F [38] op at legacy; VEX.66.0F as C5 and VEX.66.0F38.W0 as C4 E2, vvvv̄ = 1110, L in bit 2; ModRM reg 3 with rm 2 or [RBX]."""
    mp, opc = OPC[mn]
    rm = "da" if sh == "r" else "1b"
    if leg:
        return "660f" + mp + opc + rm
    lo = 0x71 | (4 if ln == 256 else 0)
    return ("c4e2%02x" % lo if mp else "c5%02x" % (0x80 | lo)) + opc + rm


def ops():
    """(function, legacy, mnemonic without its v, length, shape, bytes, asm text) of each form with a gap."""
    res = []
    for leg, mn, ln, sh in FORMS:
        if any(gap((leg, mn, ln, sh))):
            v, r = "" if leg else "v", "%xmm" if ln == 128 else "%ymm"
            b = "(%rbx)" if sh == "m" else r + "2"
            asm = "%s %s, %%xmm3" % (mn, b) if leg else "v%s %s, %s1, %s3" % (mn, b, r, r)
            res.append(("db_%s%s%d_%s" % (v, mn, ln, sh), leg, mn, ln, sh, enc(leg, mn, ln, sh), asm))
    return res


OPS = []
PLANT_ROW = "vpminsd256_r_db0"        # --plant: bit 128 of its expectation
PLANT_HI = "vpminsd128_r_db0"         # --plant-hi: its expectation keeps YMM3's upper half


def want(leg, mn, ln, a, b, y3, fault=None):
    """YMM3 after the instruction, by derivation 1; `fault` is a wrong rule of the list or of set CZ's FRAME."""
    keep = leg
    if fault in ("upper-half-kept", "upper-half-zeroed"):
        keep, fault = fault == "upper-half-kept", None
    lo = CZ.num(rule(mn, a, b, fault))
    return lo | (y3 >> 128 << 128) if keep and ln == 128 else lo


def build():
    """(name, function, op, y1, y2, y3, flags, RAX, the buffer, the offset, YMM3 after, the first source's bytes, the second's)."""
    if not OPS:
        OPS.extend(ops())
    ROWS.clear()
    for op, k in ((op, k) for op in OPS for k in range(rows_of(op[2]))):
        fn, leg, mn, ln, sh = op[:5]
        name = "%s_db%d" % (fn[3:], k)
        rnd = random.Random("set DB x_" + name)
        y1, y2, y3 = (rnd.getrandbits(256) | 1 | 1 << 128 for _ in range(3))
        rax, mem = rnd.getrandbits(64) | 1 << 63, rnd.getrandbits(512)
        nb = ln // 8
        a, b = sources(mn, k, name, nb, older()[(leg, mn, ln, sh)])
        if leg:
            y3 = (y3 >> 128 << 128) | CZ.num(a)
        else:
            y1 = CZ.num(a) | (y1 >> 8 * nb << 8 * nb)
        off = 0
        if sh == "m":
            off = CZ.OFF["legacy" if leg else "vex"]
            mem = (mem & ~(((1 << 8 * nb) - 1) << 8 * off)) | CZ.num(b) << 8 * off
        else:
            y2 = CZ.num(b) | (y2 >> 8 * nb << 8 * nb)
        w3 = want(leg, mn, ln, a, b, y3)
        if w3 != CZ.num(textbook(mn, a, b) + (y3.to_bytes(32, "little")[16:] if leg else b"")):
            raise SystemExit("⛔ mk_vexsildb_rows: the two derivations disagree on %s" % name)
        ROWS.append((name, fn, op, y1, y2, y3, 0x8d5 if len(ROWS) % 2 else 0, rax, mem, off, w3, a, b))


def refuse_wrong(without=None, only=None):
    """(questions asked, those that no row of the form answers): the list, in each lane of 16 bytes by itself; two places alike, the older rows
    beside these; and the wrong rules of the frame. `without` one row, of the form `only`."""
    n, bad = 0, []
    for op in (OPS if only is None else [only]):
        fn, leg, mn, ln, sh = op[:5]
        rows = [r for r in ROWS if r[2] is op and r[0] != without]
        pairs = [r[11:13] for r in rows]
        k, left = let_through(mn, pairs) if pairs else (0, [(0, "no row")])
        z = ln // kind(mn)[3]
        same = places(mn, pairs + older()[(leg, mn, ln, sh)])
        ask = [(f, [want(leg, mn, ln, r[11], r[12], r[5], f) for r in rows]) for f in (CZ.FRAME["legacy" if leg else "vex"] if ln == 128 else ())]
        off = CZ.OFF["legacy" if leg else "vex"]
        for o in sorted({off & ~15, off & ~31} - {off}) if sh == "m" else ():   # the operand read from the start of its line of 16 or of 32 bytes
            ask.append(("read at %d" % o, [want(leg, mn, ln, r[11], (r[8] >> 8 * o & (1 << ln) - 1).to_bytes(ln // 8, "little"), r[5]) for r in rows]))
        n += k + z * (z - 1) // 2 + len(ask)
        bad += [(fn,) + x for x in left] + [(fn, "places %d %d" % p) for p in same] + [(fn, f) for f, got in ask if got == [r[10] for r in rows]]
    return n, bad


def bits():
    """{function: (width, the bits that the older rows tell, those that these add)} for each PMIN and PMAX."""
    res = {}
    for op in OPS:
        if kind(op[2])[0] == "minmax":
            old = older()[op[1:5]]
            was = bits_told(op[2], old)
            res[op[0]] = (kind(op[2])[3], was, bits_told(op[2], old + [r[11:13] for r in ROWS if r[2] is op]) - was)
    return res


ASM_HEAD = r"""/* hwprobe/vexsildb_ops.S — set DB, first half: PMIN, PMAX and the saturating adds and subtracts at VEX.128, VEX.256 and legacy, one
   function per form of the model whose older rows let a wrong rule through, in D361's frame (`vexsile_ops.S`, copied below unchanged from
   `vexsiln_ops.S`), so `vexsile_probe.c` runs them against `vexsildb_rows.h`. GENERATED by `mk_vexsildb_rows.py --asm`; its selftest refuses
   a committed copy that differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    res = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, _leg, _mn, _ln, _sh, bs, text in OPS:
        res.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (fn, fn, text, bytes.fromhex(bs).hex(" ")))
    return "".join(res)


def header(plant=False, plant_op=False, plant_hi=False):
    q = CZ.q
    res = ["/* GENERATED by hwprobe/mk_vexsildb_rows.py%s. Do not edit. */" % (" --plant" * plant + " --plant-op" * plant_op + " --plant-hi" * plant_hi)]
    for op in OPS:
        res += ["void %s(struct xio *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    res.append("static const struct xrow XROWS[] = {")
    for name, fn, _op, y1, y2, y3, f, rax, mem, off, w3, _a, _b in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        res.append('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    res += ["};", "static const struct xop XOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(op[5])
        if plant_op and i == 0:
            bb[-2] ^= 0x01
        res.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(res + ["};"]) + "\n"


# ── THE PINS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-DB PINS, FIRST HALF, BEGIN — GENERATED by hwprobe/mk_vexsildb_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DB PINS, FIRST HALF, END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKt.lean")


def anchors_block():
    import mk_evexa_anchors as AA
    vk = AA.vbin_kinds()                                          # {mnemonic with its v: the model's kind}, read from X86/Syntax.lean
    ty = " × ".join(["BitVec 256"] * 3 + ["BitVec 64", "BitVec 64", "List (Nat × BitVec 64)", "BitVec 64", "BitVec 256"])
    lines = [BEGIN]
    for name, _fn, op, y1, y2, y3, f, rax, mem, off, w3, _a, _b in ROWS:
        n, nb = len(op[5]) // 2, op[3] // 8
        span = range(off // 8, (off + nb - 1) // 8 + 1) if op[4] == "m" else ()   # the operand's qwords: all that the form reads
        qs = "[%s]" % ", ".join("(%d, 0x%016x)" % (j, mem >> 64 * j & CZ.M64) for j in span)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem db_%s_pin :" % name, "  ([  -- %s · %s" % (name, op[6]),
                  "    (0x%064x, 0x%064x, 0x%064x, 0x%03x, 0x%016x, %s, 0x%02x, 0x%064x)" % (y1, y2, y3, f, rax, qs, off, w3),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (y1, y2, y3, f, rax, mem, off, w3) =>",
                  "      let s := czPre y1 y2 y3 f rax mem off",
                  "      czAgrees (step ⟨%s, %d⟩ s) s %d w3) = true := by decide" % (CZ.lean_term(op, vk), n, n)]
    return lines + ["", END]


def anchors_check():
    return CY.block_check(ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    say(len({op[0] for op in OPS}) == len(OPS) and len({r[0] for r in ROWS}) == len(ROWS) == sum(rows_of(op[2]) for op in OPS),
        "%d functions and %d rows, every name its own" % (len(OPS), len(ROWS)))
    say(set(older()) == set(FORMS), "every one of the model's %d forms has older rows, and no other form is in them" % len(FORMS))
    wrong = [k for k, v in older().items() if any(rule(k[1], a, b) != textbook(k[1], a, b) for a, b in v)]
    say(not wrong, "the two derivations agree on all %d older rows too (%s)" % (sum(map(len, older().values())), wrong or "no difference"))
    was = {k: gap(k) for k in FORMS}
    say({k for k, g in was.items() if any(g)} == {op[1:5] for op in OPS}, "the forms with rows are the forms with a gap: %d let a wrong rule through (%d pairs), %d more have two places that no older row tells apart" % (
        sum(1 for g in was.values() if g[0]), sum(len(g[0]) for g in was.values()), sum(1 for g in was.values() if g[1] and not g[0])))
    n, bad = refuse_wrong()
    say(not bad, "the rows of each form refuse each wrong rule of its list, in each lane by itself, and those of its frame (%d asked, not refused: %s)" % (n, bad[:8] or "none"))
    t = bits()
    idle = [r[0] for r in ROWS if r[0].endswith("_db1") and not bits_told(r[2][2], [r[11:13]]) - bits_told(r[2][2], older()[r[2][1:5]] + [x[11:13] for x in ROWS if x[2] is r[2] and x is not r])]
    idle += [r[0] for r in ROWS if not refuse_wrong(r[0], r[2])[1]]
    say(not idle, "no row is idle: without it a wrong rule passes in some lane, and each second row tells a bit that no other row tells (idle: %s)" % (idle or "none"))
    say(all(0 in was_ | new for _w, was_, new in t.values()), "bit 0 of each comparison is told; of all bits, by form, are not told: %s" % (
        ", ".join("%s %d of %d" % (fn[3:], w - len(a | b), w) for fn, (w, a, b) in t.items())))
    say(all(r[10] != r[5] and r[10] & M128 for r in ROWS), "an instruction that does nothing passes in no row")
    say(all((r[10] >> 128 == r[5] >> 128) if r[2][1] else (r[2][3] == 256) == bool(r[10] >> 128) for r in ROWS),
        "YMM3's upper half: kept at legacy, zero at VEX.128, a result at VEX.256")
    say(all(r[9] % 16 == 0 if r[2][1] else r[9] % 2 for r in ROWS if r[2][4] == "m") and all(r[9] + r[2][3] // 8 <= 64 for r in ROWS),
        "a legacy memory operand is aligned and a VEX one is not, each within the buffer")
    got = OA.encode_forms([op[6] for op in OPS])
    diffs = [(op[0], op[5], got.get(op[6])) for op in OPS if got.get(op[6]) != op[5]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw, who in (("plant", PLANT_ROW), ("plant_op", OPS[0][0]), ("plant_hi", PLANT_HI)):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and '"%s"' % who in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), who))
    sp = os.path.join(HERE, "vexsildb_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm(), "the committed vexsildb_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_vexsildb_rows selftest" if ok else "⛔ mk_vexsildb_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    build()
    if "--asm" in argv:
        sys.stdout.write(asm())
        return 0
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_vexsildb_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s plant-hi %s" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0][0], PLANT_HI))
        return 0
    if "--open" in argv:
        for k in FORMS:
            left, same = gap(k)
            print("%s%s %d %s: %d older rows; no row refuses %d of %d: %s; places alike: %d" % (
                "" if k[0] else "v", k[1], k[2], k[3], len(older()[k]), len(left), len(faults_of(k[1])), " ".join(left) or "none", len(same)))
        return 0
    if "--bits" in argv:
        for fn, (w, was, new) in bits().items():
            print("%s: older rows tell %s; these add %s; not told: %s" % (fn[3:], sorted(was), sorted(new), sorted(set(range(w)) - was - new) or "none"))
        return 0
    if "--refuse-wrong" in argv:
        n, bad = refuse_wrong()
        print("refuse-wrong: %d questions of a form and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv, "--plant-hi" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
