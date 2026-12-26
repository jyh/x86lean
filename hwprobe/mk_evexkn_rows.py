#!/usr/bin/env python3
"""hwprobe/mk_evexkn_rows.py — set DA, first half (row 604): sharper rows for EVEX forms that are in the model, in set CE's frame
(`evexkf_probe.c` built with `-DKF_ZOUT -DKF_ECX7`). No new form. Refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1).

WHY. Wrong rules were put to every older row of these forms (rows 601 and 602, and a second reader), and some passed:

  vpalignr            no row has a count of 0 or one over 33, and four of the six forms have none of 15, 16, 31 and 32
  vpclmulqdq          imm8 bits 1 to 3 and 5 to 7 are 0 in every row, and the SDM says that they count for nothing
  nine byte compares  some bit of the byte is told apart by no lane; VPTESTNMB at zmm has no lane where both bytes are zero
  vblendmpd, memory   its one mask is 0FH, and a rule that reads the bit of a neighbouring element gives the same eight bits

THE ROWS: for VPALIGNR one for each count of `COUNTS`; for VPCLMULQDQ imm8 = EEH (both selectors 0, every other bit 1) and FFH (all 1); one for
each compare, whose lanes hold, in each 16, for each bit a pair that this bit alone decides; one blend. EVERY ROW IS DERIVED TWICE and
`build()` refuses a disagreement: by the rules below, and by the older set's own textbook (AZ, BX, BY, CQ).

THE LIST IS ASKED, NOT TRUSTED: the selftest puts every wrong rule of `let_through` to the older rows of each form and to the new ones. A
rule of two bytes is asked in each 16 lanes alone, a rule of the places in each half and quarter alone (`bit_faults`). Each form must have
had a gap, the new rows with the older ones must leave none, and without any one new row a wrong rule must pass. The older rows are those of
every `*_ops.S` file that has the form (`evexk_forms.holders`), and the selftest refuses a file that `older_rows` does not read.
NOT ASKED: a result bit stuck at 0 or at 1, which one row can not refuse for both.
STILL OPEN, the same gap in forms that are not here: 34 other byte compares and tests of sets BX, CQ and CW have a bit of the byte that no
lane tells apart, eight other masked blends of set BY have the mask 0FH alone, and more of them leave a rule in one half or quarter. The two
tests at 256 bits that the corpus uses most are here.

THE NAME begins with `evexk`: `mk_evexkw_rows.py` (set BW-W) scans every other `*_ops.S` file here.

Usage: mk_evexkn_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --open | --anchors | --check | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  set CJ: the frame's assembly and header writers
import mk_evexky_rows as CY  # noqa: E402  set CY: the forms' record, the older rows, VPALIGNR's and VPCLMULQDQ's rules
import mk_evexsh_rows as AZ  # noqa: E402
import mk_kcmp_rows as BX  # noqa: E402
import mk_ksel_rows as BY  # noqa: E402
import mk_evexkd_rows as CQ  # noqa: E402
from evexk_forms import holders, shape_of  # noqa: E402

M64 = (1 << 64) - 1
COUNTS = {      # the counts that a form's older rows leave open
    (128, "r"): (0x00, 0x05, 0x1A, 0x50, 0x90, 0xF5),
    (512, "r"): (0x00, 0x0F, 0x50, 0x90, 0xF5),
    **{f: (0x00, 0x0F, 0x10, 0x1F, 0x20, 0x50, 0x90, 0xF5) for f in ((128, "m"), (256, "r"), (256, "m"), (512, "m"))},
}
SELECT = (0xEE, 0xFF)
COMPARES = ("c_n_vpcmpeqb_y", "c_n_vpcmpgtb_x", "c_n_vpcmpgtb_y", "c_i_vpcmpneqb_z", "c_i_vpcmpnequb_z", "c_n_vptestmb_z", "c_n_vptestnmb_z")
TESTS = ("vptestnmb", "vptestmb")     # at 256 bits, whose older rows are set CQ's: 116 and 78 times in the corpus
BLEND = "s_vblendmpd_z_19_18_m_k1"
MASKS = {2: 0b10, 4: 0b1000, 8: 0x4E, 16: 0x6E98, 32: 0x3D83_5715, 64: 0xF9B3_1D7D_8529_112E}      # {elements: their mask bits}, each refusing what one mask of that length can
ROWS = []


# ── THE FORMS ────────────────────────────────────────────────────────────────────────────────────────────────────────
def ops():
    res = []
    for mn, plan in (("vpalignr", COUNTS), ("vpclmulqdq", {f: SELECT for f in CY.ALL})):
        for (ln, sh), imms in plan.items():
            src, t, d, a, b = CY.older(mn, ln, sh)
            for i in imms:
                res.append(CY.Op("kn_%s_i%02x" % (t[0], i), src, mn, ln, sh, d, a, b, i, re.sub(r"\$0x[0-9a-f]+,", "$0x%x," % i, t[-1]), t, "", 0))
    for stem in COMPARES:
        t = [o for o in BX.OPS if o[0].startswith(stem + "_") and not o[9] and o[8] is not None]
        if len(t) != 1:
            raise SystemExit("⛔ mk_evexkn_rows: set BX has %d register forms %s without a mask" % (len(t), stem))
        t = t[0]
        res.append(CY.Op("kn_" + t[0], "BX", BX.mnemonic(*t[1:5]), t[5], "r", t[6], t[7], t[8], None, t[-1], t, t[1], 0))
    for mn in TESTS:
        t = [o for o in CQ.OPS if (o.mn, o.ln, o.k, o.bc) == (mn, 256, 0, False) and o.b is not None]
        if len(t) != 1:
            raise SystemExit("⛔ mk_evexkn_rows: set CQ has %d register forms %s ymm without a mask" % (len(t), mn))
        t = t[0]
        res.append(CY.Op("kn_" + t.fn, "CQ", mn, 256, "r", t.d, t.a, t.b, None, t.asm, t, t.fam, 0))
    t = next(o for o in BY.OPS if o[0] == BLEND)
    res.append(CY.Op("kn_" + BLEND, "BY", "vblendmpd", 512, "m", 19, 18, None, None, t[-1], t, "", 1))
    return res


# ── THE RULES, AND THE WRONG ONES: {name: the result} ────────────────────────────────────────────────────────────────
def align_counts(c):
    """{name: the count that a wrong rule reads for `c`}; 32 stands for every count that gives zero."""
    res = {"mod-%d" % m: c % m for m in (16, 32, 64, 128)}
    res.update({"%d-as-%d" % (p, q): q if c == p else c for p, q in ((0, 1), (0, 16), (0, 32), (15, 14), (15, 16), (16, 15), (16, 17), (31, 30), (31, 32), (32, 31))})
    res.update({"bit-%d-ignored" % q: c & ~(1 << q) for q in range(8)})
    res.update({"past-32-wraps": c % 32 if c > 32 else c, "past-16-zero": 32 if c > 16 else c, "from-16-zero": 32 if c >= 16 else c,
                "past-16-is-16": min(c, 16), "negative-is-0": 0 if c >= 128 else c, "from-240-again": c - 240 if c >= 240 else c,
                "1-to-14-as-0": 0 if 0 < c < 15 else c, "17-to-30-as-16": 16 if 16 < c < 31 else c})
    return res


def selectors(i):
    """{name: the imm8, of 00H, 01H, 10H and 11H, whose meaning a wrong rule gives to `i`, or None: the result is zero}."""
    p, q = i & 1, i >> 4 & 1
    res = {"selectors-exchanged": p << 4 | q, "low-digit-not-zero": (i & 15 != 0) | q << 4, "high-digit-not-zero": p | (i >> 4 != 0) << 4,
           "zero-if-another-bit": None if i & 0xEE else i, "these-four-alone": i if i in (0x00, 0x01, 0x10, 0x11) else 0}
    for k in (1, 2, 3, 5, 6, 7):
        x, at = i >> k & 1, 0 if k < 4 else 4
        for nm, v in (("or", i >> at & 1 | x), ("xor", (i >> at & 1) ^ x), ("alone", x), ("clears", i >> at & 1 & (1 - x))):
            res["bit-%d-%s" % (k, nm)] = (q << 4 | v) if at == 0 else (v << 4 | p)
    return res


def s8(x):
    return x - 256 if x > 127 else x


PRED = {"vpcmpeqb": lambda x, y: x == y, "vpcmpneqb": lambda x, y: x != y, "vpcmpnequb": lambda x, y: x != y, "vpcmpgtb": lambda x, y: s8(x) > s8(y),
        "vptestmb": lambda x, y: x & y != 0, "vptestnmb": lambda x, y: x & y == 0}


def byte_faults(mn):
    """{name: a wrong predicate of two bytes}."""
    f = PRED[mn]
    res = {"bit-%d-not-compared" % q: (lambda x, y, q=q: f(x & ~(1 << q), y & ~(1 << q))) for q in range(8)}
    for nm, g in (("equal", lambda x, y: x == y != 0), ("both-zero", lambda x, y: x == y == 0), ("first-zero", lambda x, y: x == 0 != y), ("second-zero", lambda x, y: y == 0 != x)):
        res[nm + "-wrong"] = lambda x, y, g=g: f(x, y) != g(x, y)
    res.update({"negated": lambda x, y: not f(x, y), "first-twice": lambda x, y: f(x, x), "second-twice": lambda x, y: f(y, y)})
    if mn == "vpcmpgtb":
        res.update({"unsigned": lambda x, y: x > y, "sources-exchanged": lambda x, y: f(y, x), "or-equal": lambda x, y: s8(x) >= s8(y),
                    "by-a-subtraction": lambda x, y: (y - x) & 128 != 0, "minus-one-as-zero": lambda x, y: f(x % 255, y % 255)})
    if mn.startswith("vptest"):
        neg = mn == "vptestnmb"
        res.update({"or-for-and": lambda x, y: (x | y != 0) != neg, "both-not-zero": lambda x, y: (x != 0 != y) != neg, "disjoint-wrong": lambda x, y: f(x, y) != (x & y == 0 and x != 0 != y)})
    return res


def places(n):
    """{name: j -> the element whose bit a wrong rule reads for element j of n}."""
    res = {"turned": lambda j: n - 1 - j}
    for q in (1, 2, 4, 8, 16, 32):
        if q < n:
            res["mod-%d" % q] = lambda j, q=q: j % q
            res["exchanged-by-%d" % q] = lambda j, q=q: j ^ q
            res["plus-%d" % q] = lambda j, q=q: (j + q) % n
    for q in (2, 4, 8):
        res["halved" if q == 2 else "by-%d" % q] = lambda j, q=q: j // q
        res["bit-%d-of-the-place-alone" % (q // 2)] = lambda j, q=q: j & q // 2
    return res


def whole_faults(bits):
    """{name: the bits that a wrong rule of the places gives}, `bits` the right ones."""
    n = len(bits)
    res = {nm: [bits[g(j)] for j in range(n)] for nm, g in places(n).items()}
    res.update({"turned-and-inverted": [1 - b for b in bits[::-1]], "top-half-zero": bits[:n // 2] + [0] * (n - n // 2), "low-half-ones": [1] * (n // 2) + bits[n // 2:],
                "low-half-zero": [0] * (n // 2) + bits[n // 2:], "top-half-ones": bits[:n // 2] + [1] * (n - n // 2)})
    return res


def bit_faults(bits):
    """`whole_faults`, and each rule again in one half alone and in one quarter alone, for a part of four elements or more. A rule that gives each
    element of its part the element's own bit, whatever the mask, is the right one there and is left out."""
    n = len(bits)
    told, wrong = whole_faults(list(range(2, n + 2))), whole_faults(bits)       # no two of 2, 3 ... are equal, and none is 0, 1 or one less another
    res = {}
    for d in (1, 2, 4):
        for a in range(0, n, n // d) if d == 1 or n // d >= 4 else ():
            b = a + n // d
            res.update({nm if d == 1 else "%s-in-%d-to-%d" % (nm, a, b - 1): bits[:a] + v[a:b] + bits[b:] for nm, v in wrong.items() if told[nm][a:b] != list(range(a + 2, b + 2))})
    return res


def mask(n):
    """a write mask for n elements: `MASKS`, and above them bits that count for nothing."""
    return 0x9CA6_93E1_8F78_D2A6 >> n << n | MASKS[n]


def lane_faults(mn, a, b):
    """{name: the bits that a wrong rule of two bytes gives in one 16 lanes alone}, on whole sources."""
    right = [int(PRED[mn](x, y)) for x, y in zip(a, b)]
    all_ = {nm: [int(bool(g(x, y))) for x, y in zip(a, b)] for nm, g in byte_faults(mn).items()}
    if mn == "vpcmpgtb":        # a comparison of wider elements read at each byte: the bytes below it lend or decide
        for w in (2, 4, 8):
            low = [(int.from_bytes(a[j // w * w:j], "little"), int.from_bytes(b[j // w * w:j], "little")) for j in range(len(a))]
            all_["lends-in-%d" % w] = [int(s8(x) - s8(y) - (p < q) > 0) for x, y, (p, q) in zip(a, b, low)]
            all_["decided-in-%d" % w] = [int((s8(x), p) > (s8(y), q)) for x, y, (p, q) in zip(a, b, low)]
    return {"%s-in-%d-to-%d" % (nm, i, i + 15): right[:i] + v[i:i + 16] + right[i + 16:] for nm, v in all_.items() for i in range(0, len(a), 16)}


def number(bits):
    return sum(b << j for j, b in enumerate(bits))


def answers(op, a, b, imm, ks, dst):
    """(the right result, {wrong rule: its result}) on the operands `a` and `b`; `ks` the k seeds and `dst` the destination's old bytes, for the blend."""
    if op.mn == "vpalignr":
        f = lambda c: CY.rule(op.mn, min(c, 32), a, b)  # noqa: E731
        return f(imm), {nm: f(c) for nm, c in align_counts(imm).items()}
    if op.mn == "vpclmulqdq":
        f = lambda i: bytes(len(b)) if i is None else CY.rule(op.mn, i, a, b)  # noqa: E731
        return f(imm & 0x11), {nm: f(i) for nm, i in selectors(imm).items()}
    if op.src in ("BX", "CQ"):
        bits = [int(PRED[op.mn](x, y)) for x, y in zip(a, b)]
        res = {nm: number(v) for nm, v in lane_faults(op.mn, a, b).items()}
        res.update({"places-" + nm: number(v) for nm, v in bit_faults(bits).items()})
        return number(bits), res
    el = lambda v: [v[i:i + 8] for i in range(0, len(v), 8)]  # noqa: E731
    pick = lambda bits, on=b, off=a: b"".join(x if t else y for t, x, y in zip(bits, el(on), el(off)))  # noqa: E731
    bits = [ks[op.k] >> j & 1 for j in range(8)]
    res = {"mask-" + nm: pick(v) for nm, v in bit_faults(bits).items()}
    res.update({"k%d-read" % q: pick([ks[q] >> j & 1 for j in range(8)]) for q in range(8) if q != op.k})
    res.update({"sources-exchanged": pick(bits, a, b), "merges-the-old": pick(bits, b, dst), "zeroes": pick(bits, b, bytes(64)), "mask-ignored": b})
    return pick(bits), res


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def byte_lanes(mn, n, rnd):
    """two sources of `n` bytes: in each 16 lanes a pair for each bit that this bit alone decides, and eight special pairs; each 16 shuffled."""
    res = []
    for _ in range(0, n, 16):
        out = []
        for q in range(8):
            v, w = rnd.randrange(1, 255), rnd.randrange(1, 255)
            if mn.startswith("vptest"):
                out.append((v & ~w | 1 << q, w | 1 << q) if v & ~w & 255 else (1 << q, 255))
            else:
                out.append((v | 1 << q, v & ~(1 << q)) if q < 7 or mn != "vpcmpgtb" else (v & 127, v | 128))
        v, w = rnd.randrange(1, 255), rnd.randrange(1, 255)
        out += [(0, 0), (v, v), (0, 255 if mn == "vpcmpgtb" else w), (v, 0), (0x5A, 0xA5), (0x80, 0x7F), (0x7F, 0x80), (w & 0xFE, w | 1)]
        rnd.shuffle(out)
        res += out
    return bytes(x for x, _ in res), bytes(y for _, y in res)


def sealed(op, seeds, ks, mem):
    """the older set's own textbook: the destination register whole (a vector's 64 bytes, or a k register's number)."""
    if op.src == "BX":
        return BX.textbook(op.old, seeds, ks)
    if op.src == "CQ":
        return CQ.textbook(op.old, seeds, ks, mem, 0)
    if op.src == "BY":
        if mem != bytes(BY.REF[BY.MID:BY.MID + 64]):
            raise SystemExit("⛔ mk_evexkn_rows: set BY's textbook reads its own memory, and this row has another")
        return bytes(BY.textbook(op.old, seeds, ks))
    return CY.sealed(op, seeds, mem)


def build():
    """set CJ's row shape: (name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after))."""
    ROWS.clear()
    for op in OPS:
        nb = op.ln // 8
        for turn in range(5000):        # a compare's shuffled lanes are drawn again until the result's places are told apart
            rnd = random.Random("set DA %s %d" % (op.fn, turn))
            seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in CY.REGS}
            ks = [rnd.getrandbits(64) for _ in range(8)]
            mem = bytes(rnd.getrandbits(8) for _ in range(64))
            if op.src in ("BX", "CQ"):
                for r, v in zip((op.a, op.b), byte_lanes(op.mn, nb, rnd)):
                    seeds[r] = v + seeds[r][nb:]
            elif op.src == "BY":
                ks[op.k], mem = mask(8), bytes(BY.REF[BY.MID:BY.MID + 64])
            right, wrong = answers(op, *operands(op, seeds, mem), op.imm, ks, seeds.get(op.d))
            if op.src in ("AV", "AZ") or right not in wrong.values():
                break
        else:
            raise SystemExit("⛔ mk_evexkn_rows: no draw of %s refuses every wrong rule" % op.fn)
        want = right if op.src in ("BX", "CQ") else right + bytes(64 - nb)
        if want != sealed(op, seeds, ks, mem):
            raise SystemExit("⛔ mk_evexkn_rows: the two derivations disagree on %s" % op.fn)
        after = (seeds, [want if i == op.d else v for i, v in enumerate(ks)]) if op.src in ("BX", "CQ") else ({**seeds, op.d: want}, ks)
        ROWS.append((op.fn + "_0", op, 0, seeds, ks, 0 if len(ROWS) % 2 else 0x8D5, mem, after))


def operands(op, seeds, mem):
    nb = op.ln // 8
    return seeds[op.a][:nb], (mem if op.sh == "m" else seeds[op.b])[:nb]


def form(op):
    return op.mn, op.ln, op.sh


def let_through(rows):
    """{form: the wrong rules that no row of `rows` refuses}; a row is (op, first source, second, imm8, k seeds, the destination's old bytes)."""
    left = {}
    for op, *x in rows:
        right, wrong = answers(op, *x)
        same = {nm for nm, v in wrong.items() if v == right}
        left[form(op)] = left.get(form(op), same) & same
    return left


def new_rows(without=None):
    return [(r[1], *operands(r[1], r[3], r[6]), r[1].imm, r[4], r[3].get(r[1].d)) for r in ROWS if r[0] != without]


def older_rows():
    """every row that the older sets have for these forms (`READ`): AZ and CY for the two with an imm8, BX, BY and CQ for the others."""
    one = {form(op): op for op in OPS}
    CY.build()
    res = [(one[mn, ln, sh], a, b, imm, None, None) for mn, ln, sh, imm, a, b in CY.older_rows() if mn in ("vpalignr", "vpclmulqdq")]
    res += [(one[form(r[1])], *operands(r[1], r[3], r[6]), r[1].imm, None, None) for r in CY.ROWS if r[1].mn in ("vpalignr", "vpclmulqdq")]
    old = {op.old[0]: op for op in OPS if op.src in ("BX", "BY")}
    for m in (BX, BY):
        m.build()
        for r in m.ROWS:
            op = old.get(r[1][0])
            if op:
                res.append((op, *operands(op, r[2], bytes(m.REF[m.MID:m.MID + 64])), None, r[3], r[2].get(op.d)))
    CQ.build()
    old = {op.old.fn: op for op in OPS if op.src == "CQ"}
    return res + [(old[r[1].fn], *operands(old[r[1].fn], r[3], r[6]), None, None, None) for r in CQ.ROWS if r[1].fn in old]


OPS = ops()
READ = {"evexsh_ops.S", "evexky_ops.S", "kcmp_ops.S", "ksel_ops.S", "evexkd_ops.S"}      # the files whose rows `older_rows` reads
UNMASKED_ONLY = {"evexkv_ops.S", "evexkw_ops.S", "evexkp_ops.S"}      # sets of pairs: their unmasked run is held against nothing
BYTES = {op.fn: {"AZ": AZ, "BX": BX, "BY": BY, "CQ": CQ}[op.src].BYTES[op.old[0]] if op.imm is None else AZ.BYTES[op.old[0]][:-2] + "%02x" % op.imm for op in OPS}
PLANT_ROW = OPS[0].fn + "_0"


def asm():
    t = CJ.asm_of("evexkn", "set DA, first half: sharper rows for EVEX forms that are in the model", OPS, BYTES)
    if t.count("built with -DKF_ZOUT)") != 1:
        raise SystemExit("⛔ mk_evexkn_rows: set CJ's writer no longer names its switch once")
    return t.replace("built with -DKF_ZOUT)", "built with -DKF_ZOUT -DKF_ECX7)")


def header(plant=False, plant_op=False):
    """set CJ's header, with the CPUID bits that each row needs at its end, as set CY has it."""
    need = {r[0]: CY.NEEDS.get(r[1].mn, 0) for r in ROWS}
    lines, told = CJ.header_of("evexkn", "DA", OPS, BYTES, ROWS, PLANT_ROW, plant, plant_op).split("\n"), []
    if lines[1:4:2] != ["#if defined KF_ECX7 || !defined KF_ZOUT", "#endif"]:
        raise SystemExit("⛔ mk_evexkn_rows: set CJ's header does not begin with the guard that this one replaces")
    lines[1:3] = ["#if !defined KF_ECX7 || !defined KF_ZOUT", '#error "set DA rows expect registers and name CPUID bits: -DKF_ZOUT -DKF_ECX7"']
    for i in range(lines.index("static const struct kfrow KFROWS[] = {") + 1, lines.index("static const struct kzop KZOPS[] = {") - 1):
        m = re.fullmatch(r'(  \{"(\w+)", .*), (-?\d+)\},', lines[i])
        told.append(m.group(2))
        lines[i] = "%s, %s, 0x%08xu}," % (m.group(1), m.group(3), need[m.group(2)])
    if told != list(need):
        raise SystemExit("⛔ mk_evexkn_rows: the header's rows are not ROWS")
    return "\n".join(lines)


# ── THE PINS, in set CY's shape; a compare's destination is a k register ─────────────────────────────────────────────
BEGIN = "-- ⟦SET-DA PINS BEGIN — GENERATED by hwprobe/mk_evexkn_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DA PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKn.lean")


def anchors_block():
    import mk_evexa_anchors as AA
    lines = [BEGIN]
    for name, op, _off, seeds, ks, f, mem, want in ROWS:
        n, k = len(BYTES[op.fn]) // 2, op.src in ("BX", "CQ")
        old = op.old if op.src != "CQ" else (op.old.fn, op.old.fam, op.old.pred, op.old.u, 8, 256, op.d, op.a, op.b, 0, "")
        term = ".kcmp .k0 (%s)" % BX.kcmp_term(old) if k else ".ksel .k%d false (%s)" % (op.k, BY.ksel_term(op.old)) if op.src == "BY" else CY.lean_term(op, {}, {})
        agrees = "kbAgreesK (step ⟨%s, %d⟩ s) s %d (fun k => { k with k%d := w }) 0 mi" % (term, n, n, op.d) if k else \
            "kbAgreesZ (step ⟨%s, %d⟩ s) s %d (%s) 0 w" % (term, n, n, AA.ZREG[op.d])
        ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512", "BitVec 64" if k else "BitVec 512"])
        lines += ["", "set_option maxRecDepth 8000 in", "theorem %s_pin :" % name, "  ([  -- %s · %s · x86isa refuses it" % (name, op.asm),
                  "    (%s, 0x%03x, %s, %s, %s)" % (", ".join(AA.hx(seeds[r]) for r in CY.REGS), f, ", ".join("0x%016x" % v for v in ks), AA.hx(mem),
                                                    "0x%016x" % want[1][op.d] if k else AA.hx(want[0][op.d])),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s := kbPre z1 z2 z3 z17 z18 z19 f 0 { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                  "      %s) = true := by decide" % agrees]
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
    say(len({op.fn for op in OPS}) == len(OPS) == len(ROWS), "%d functions, one row each, every name its own" % len(OPS))
    older = older_rows()
    was, now = let_through(older), let_through(older + new_rows())
    say(set(was) == {form(op) for op in OPS} and all(was.values()), "each of the %d forms has older rows, and a wrong rule that none of them refuses (%d pairs; no gap: %s)" % (
        len(was), sum(map(len, was.values())), [f for f in was if not was[f]] or "none"))
    say(not any(now.values()), "with the new rows none passes (%s)" % ({f: sorted(v) for f, v in now.items() if v} or "none"))
    say(not [n for n in MASKS if n >= 8 for b in [[MASKS[n] >> j & 1 for j in range(n)]] for v in bit_faults(b).values() if v == b], "each mask for 8 elements or more refuses every rule of the places by itself")
    idle = [r[0] for r in ROWS if not any(let_through(older + new_rows(r[0])).values())]
    say(not idle, "no row is idle: without any one of them a wrong rule passes (idle: %s)" % (idle or "none"))
    held = {f: set(v) - {"evexkn_ops.S"} for f, v in holders({shape_of(op.asm) for op in OPS}).items()}
    say(all(v & READ for v in held.values()) and not set().union(*held.values()) - READ - UNMASKED_ONLY, "every probe file with a row of these forms is read, but for the sets of pairs, which hold no result (%s)" % (
        sorted(set().union(*held.values()))))
    say(all((r[7][1] != r[4]) if r[1].src in ("BX", "CQ") else r[7][0][r[1].d] != r[3][r[1].d] for r in ROWS), "an instruction that does nothing passes in no row")
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    sp = os.path.join(HERE, "evexkn_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexkn_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexkn_rows selftest" if ok else "⛔ mk_evexkn_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--asm" in argv:
        print(asm())
        return 0
    build()
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_evexkn_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0].fn))
        return 0
    if "--open" in argv:
        for f, left in let_through(older_rows()).items():
            print("%s %d %s: no older row refuses %d: %s" % (*f, len(left), " ".join(sorted(left))))
        return 0
    if "--refuse-wrong" in argv:
        left = let_through(older_rows() + new_rows())
        bad = {f: sorted(v) for f, v in left.items() if v}
        print("refuse-wrong: %d forms, wrong rules that no row refuses: %s" % (len(left), bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
