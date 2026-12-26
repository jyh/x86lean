#!/usr/bin/env python3
"""hwprobe/mk_evexkl_rows.py — set DC (row 606): sharper rows for the EVEX compares and tests into a mask register that the corpus uses, in set
CE's frame (`evexkf_probe.c` built with `-DKF_ZOUT`). No new form. Refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1).

WHY. Of the used forms, 80 have some bit of the element that no older row tells, and in 36 of them a rule that reads one half of each element
gives the wanted mask in every row. In one more, VPCMPNEQW at zmm by register, elements 24 to 31 could give the answers of the places 8 below.
`--open` prints each form's.

A PAIR IS DECIDED AT A BIT when a comparison that does not read this bit answers the opposite. Equality: the two differ in that bit alone. A
test: they have that bit in common alone. An order: they agree above it, differ in it, and below it the smaller one has ones and the larger
one zeros; at bit 0 a comparison that does not read it sees a tie, so there the pair is the one that a tie answers wrong.

THE ROWS: one for a form of bytes or words; a second one for doublewords and quadwords where a bit is still untold, and for words where another
rule is still open. Bit 0, the top bit and the two bits beside the middle come
first, then the bits that no older row of the form tells; one pair or more is equal, or for a test has no common bit. Under a write mask these pairs
stand where the mask is 1 (where that is one place alone, it has a deciding pair), and the second row has the first one's mask inverted. With {1toN} the memory's one value is fixed and the
first source goes round it. A row is drawn again, up to 100 times, until beside the older rows no wrong rule but single
bits is left; where one is, words get a second row too. What is left is one bit at a time by this list: most of the bits left could also be
ignored together.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by set CX's `sdm_textbook` and by the older set's own. The rule of this file,
which the wrong rules are made from, is held against both, and against the wanted mask of every older row.

THE OLDER ROWS are those of every `*_ops.S` file that has one of the forms; the selftest refuses a function there of which no row was loaded.

THE NAME begins with `evexk`: `mk_evexkw_rows.py` (set BW-W) scans every other `*_ops.S` file here.

Usage: mk_evexkl_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --open | --bits | --anchors | --check | --selftest]"""
import os
import random
import re
import sys
from collections import namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  set CJ: the frame's assembly and header writers, and the {1toN} forms
import mk_evexkd_rows as CQ  # noqa: E402
import mk_evexkg_rows as CS  # noqa: E402
import mk_evexkn_rows as KN  # noqa: E402  set DA: the wrong rules of the places, and the masks
import mk_evexkr_rows as KR  # noqa: E402
import mk_evexks_rows as CX  # noqa: E402  set CX: the first derivation, and the way to each older set's own
import mk_evexky_rows as CY  # noqa: E402
import mk_kcmp_rows as BX  # noqa: E402
from evexk_forms import shape_of  # noqa: E402

M64, MEM = (1 << 64) - 1, CX.MEM
# the forms that the corpus of 12-25 uses and whose older rows leave a rule open, by operands
USED = """
y,y,k vptestnmd vpcmpltub vptestmd vpcmpeqd vpcmpneqb vptestmw vpcmpneqd vpcmpnleub vpcmpltuw vpcmpgtw
m,y,k vpcmpeqb vpcmpeqd vpcmpneqd vpcmpnequb vpcmpneqb vpcmpnleuw vpcmpgtw
z,z,k vptestmd vpcmpgtw vpcmpeqb vptestnmd vpcmpeqd vpcmpneqd vpcmplew vpcmpnlew vpcmpltw vptestmq vpcmpgtd vpcmpled vpcmpleud vpcmpgtq vpcmpneqw
m,z,k vpcmpeqb vpcmpeqd vptestmd vpcmpneqd vpcmpnltd vpcmpltd vpcmpled vpcmpgtd vpcmpneqb vpcmpneqw vpcmpnltq
z,z,k{%k} vptestmb vpcmplew vptestmd vpcmpneqb vpcmpneqd vpcmpltud
x,x,k vpcmpltub vptestmb vptestmd vpcmpnltuw vptestmw vpcmpnleub
y,y,k{%k} vptestmb vpcmpeqb vptestnmb vpcmpgtb vptestnmd vptestmd vpcmpneqb vpcmpneqd
m,y,k{%k} vpcmpeqb vpcmpeqd vpcmpneqb vpcmpneqd vpcmpnequb
x,x,k{%k} vpcmpeqb vpcmpeqd
m,x,k vpcmpeqb
m,x,k{%k} vpcmpeqb vpcmpeqd vpcmpgtb
m{1to8},y,k vptestmd
m{1to16},z,k vpcmpnleud vpcmpnled vptestmd
m,z,k{%k} vpcmpnltd vpcmpgtd vpcmpltd
"""
FORMS = [(mn, ln.split(" ")[0]) for ln in USED.strip().split("\n") for mn in ln.split(" ")[1:]]
SETS = ("ptestm", "ptestnm", "pcmp", "named")
Op = namedtuple("Op", CX.Op._fields + ("fam",))
OPS, ROWS, BYTES = [], [], {}


def form_of(text):
    """(mnemonic, operands) of a text, a predicate in an immediate spelled in the mnemonic, as objdump does; but objdump prints the immediate
    0 like VPCMPEQB, W, D and Q, which are opcodes of their own, so that one has `$0` behind the name here."""
    mn, sh = shape_of(text)
    m = re.fullmatch(r"vpcmp(u?)([bwdq])", mn)
    if m and sh.startswith("i,"):
        p = int(re.search(r"\$(\w+)", text).group(1), 0) & 7
        return "vpcmp%s%s%s%s" % (BX.PRED[p], m.group(1), m.group(2), "$0" if p == 0 and not m.group(1) else ""), sh[2:]
    return mn, sh


def pred_of(op):
    """eq, neq, lt, le, nlt, nle, gt, testm or testnm"""
    return op.fam[1:] if op.fam.startswith("ptest") else op.pred if op.fam == "named" else BX.PRED[op.pred]


# ── THE RULE, AND THE WRONG ONES ─────────────────────────────────────────────────────────────────────────────────────
def holds(p, signed, w, x, y):
    if p in ("testm", "testnm"):
        return (x & y != 0) == (p == "testm")
    if signed:
        x, y = x ^ 1 << w - 1, y ^ 1 << w - 1
    return {"eq": x == y, "neq": x != y, "lt": x < y, "le": x <= y, "nlt": x >= y, "nle": x > y, "gt": x > y}[p]


def wrong_pairs(op):
    """{name: a wrong predicate of two elements}"""
    p, w, sg = pred_of(op), op.w, not op.u
    f, h = (lambda x, y: holds(p, sg, w, x, y)), op.w // 2
    res = {"bit-%d-not-compared" % q: (lambda x, y, q=q: f(x & ~(1 << q), y & ~(1 << q))) for q in range(w)}
    res.update({"low-half-alone": lambda x, y: f(x & (1 << h) - 1, y & (1 << h) - 1), "high-half-alone": lambda x, y: f(x >> h << h, y >> h << h),
                "negated": lambda x, y: not f(x, y), "first-twice": lambda x, y: f(x, x)})
    if p in ("testm", "testnm"):
        res.update({"second-twice": lambda x, y: f(y, y), "or-for-and": lambda x, y: (x | y != 0) == (p == "testm")})
    elif p not in ("eq", "neq"):
        other = {"lt": "le", "le": "lt", "nlt": "nle", "nle": "nlt", "gt": "nlt"}[p]
        res.update({"other-sign": lambda x, y: holds(p, not sg, w, x, y), "sources-exchanged": lambda x, y: f(y, x), "other-at-a-tie": lambda x, y: holds(other, sg, w, x, y)})
    return res


def answers(op, xs, ys, m, old):
    """(the right mask, {wrong rule: its mask}); `m` the write mask or None, `old` the destination's old bits"""
    n = len(xs)
    raw = [int(holds(pred_of(op), not op.u, op.w, x, y)) for x, y in zip(xs, ys)]
    on = [1] * n if m is None else [m >> j & 1 for j in range(n)]
    under = lambda bits, by=on: KN.number([b & k for b, k in zip(bits, by)])  # noqa: E731
    res = {nm: under([int(f(x, y)) for x, y in zip(xs, ys)]) for nm, f in wrong_pairs(op).items()}
    res.update({"places-" + nm: KN.number(v) for nm, v in KN.bit_faults([b & k for b, k in zip(raw, on)]).items()})
    right = under(raw)
    if n < 64:
        res["bits-above-kept"] = right | old >> n << n
    if m is not None:
        res.update({"mask-" + nm: under(raw, v) for nm, v in KN.bit_faults(on).items()})
        res.update({"mask-ignored": KN.number(raw), "mask-inverted": under(raw, [1 - k for k in on]), "masked-off-kept": right | old & ~m & (1 << n) - 1})
    return right, res


def let_through(op, rows):
    """the wrong rules that no row refuses, in the list's order"""
    left = None
    for r in rows:
        right, wrong = answers(op, *r)
        left = [nm for nm in (wrong if left is None else left) if wrong[nm] == right]
    return left or []


def is_bit(nm):
    return nm.startswith("bit-") and nm.endswith("-not-compared")


def bits_left(op, rows):
    return {int(nm.split("-")[1]) for nm in let_through(op, rows) if is_bit(nm)}


def edges(w):
    return (0, w - 1, w // 2 - 1, w // 2)


# ── THE FORMS AND THEIR OLDER ROWS ───────────────────────────────────────────────────────────────────────────────────
def els(v, w, n):
    return CX.unpack(v, w, n)


ONE, OLDER, LOADED = {}, {}, {}


def load():
    """ONE: {form: its Op}, the first of sets BX, CQ and CJ that has it; OLDER: {form: [the arguments of `answers`]}; LOADED: {form: {file: the
    functions that a row of it was loaded from}}. Every loaded row's wanted mask must be the rule's."""
    if OLDER:
        return
    for t in BX.OPS:
        fn, fam, pred, u, w, ln, d, a, b, k, text = t
        if fam in SETS:
            ONE.setdefault(form_of(text), Op("kl_" + fn[2:], "BX", fam, BX.mnemonic(fam, pred, u, w), w, ln, d, a, MEM if b is None else b, k, 0, False, False, pred, u, text, t, fam))
    for src, M in (("CQ", CQ), ("CJ", CJ)):
        for t in M.OPS:
            if t.fam in SETS:
                bc = src == "CJ" or t.bc
                ONE.setdefault(form_of(t.asm), Op("kl_" + t.fn[3:], src, t.fam, t.mn, t.w, t.ln, t.d, t.a, MEM if bc or t.b is None else t.b, t.k, 0, bc, False, t.pred, t.u, t.asm, t, t.fam))

    def add(file, fn, text, first, second, ks, d, k, want, bc=False):
        f = form_of(text)
        if "vpcmpfalse" in f[0] or "vpcmptrue" in f[0]:
            return
        op = ONE[f]
        n = op.ln // op.w
        row = (els(first, op.w, n), els(second, op.w, 1) * n if bc else els(second, op.w, n), ks[k] if k else None, ks[d])
        if answers(op, *row)[0] != want:
            raise SystemExit("⛔ mk_evexkl_rows: the rule here and the wanted mask of %s's %s differ" % (file, fn))
        OLDER.setdefault(f, []).append(row)
        LOADED.setdefault(f, {}).setdefault(file, set()).add(fn)
    for M in (BX, CQ, CJ, CX, CS, KR, KN):
        M.build()
    ref = bytes(BX.REF[BX.MID:BX.MID + 64])
    for r in BX.ROWS:
        fn, fam, _p, _u, _w, _l, d, a, b, k, text = r[1]
        if fam in SETS:
            add("kcmp_ops.S", fn, text, r[2][a], ref if b is None else r[2][b], r[3], d, k, r[5][d])
    for file, M in (("evexkd_ops.S", CQ), ("evexkb_ops.S", CJ), ("evexks_ops.S", CX), ("evexkg_ops.S", CS), ("evexkr_ops.S", KR), ("evexkn_ops.S", KN)):
        for r in M.ROWS:
            op, seeds, ks, mem, want = r[1], r[3], r[4], r[6], r[7]
            if not re.match(r"vpcmp|vptest", op.asm):
                continue
            bc, b = "{1to" in op.asm, getattr(op, "b", None)
            add(file, op.fn, op.asm, seeds[op.a], mem if "(%rbx)" in op.asm else seeds[b], ks, op.d, op.k, want[1][op.d], bc)


def in_the_files():
    """{form: {the *_ops.S file: how many functions of it}} over every such file here but this set's"""
    res = {}
    for name in sorted(n for n in os.listdir(HERE) if n.endswith("_ops.S") and n != "evexkl_ops.S"):
        for line in open(os.path.join(HERE, name), encoding="utf-8"):
            m = re.match(r"\s+(?:\{evex\}\s*)?(vpcmp\w+|vptest\w+)\s+(.*?)\s*/\* 62 ", line)
            f = m and form_of("%s %s" % m.groups())
            if m and "vpcmpfalse" not in f[0] and "vpcmptrue" not in f[0]:
                res.setdefault(f, {}).setdefault(name, 0)
                res[f][name] += 1
    return res


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def pair(op, q, rnd, v=None):
    """(first, second) decided at bit q; q None: equal, or for a test no common bit. `v`: the one value of {1toN}, the second source."""
    p, w, full = pred_of(op), op.w, (1 << op.w) - 1
    test, eq = p.startswith("test"), p in ("eq", "neq")
    if v is not None:
        if test:
            return (0 if q is None else 1 << q), v
        if not eq and not op.u and q == w - 1:
            return 0 if v >> q else full, v         # the other sign, and below it the other order
        return (v if q is None else v ^ (1 << q if eq else (2 << q) - 1)), v
    x = rnd.getrandbits(w)
    if test:
        y = ~x & rnd.getrandbits(w) & full
        return (x, y) if q is None else (x | 1 << q, y | 1 << q)
    if q is None or eq:
        return x, x if q is None else x ^ 1 << q
    hi, low = x >> q + 1 << q + 1, (1 << q) - 1
    small, large = (hi | 1 << q | low, hi) if q == w - 1 and not op.u else (hi | low, hi | 1 << q)       # with a sign, the one with the top bit is the smaller
    first_small = p in ("lt", "nlt") if q == 0 else rnd.random() < .5
    return (small, large) if first_small else (large, small)


def value_of(op):
    """the one value of {1toN}: ones for a test; for an order alternating bits, bit 0 set where the first source must be the smaller there"""
    p = pred_of(op)
    return (1 << op.w) - 1 if p.startswith("test") else int(("5" if p in ("lt", "nlt") else "A") * (op.w // 4), 16)


def draw(op, k, turn, bits):
    """(seeds, k seeds, the 64 bytes at RBX) of row k"""
    n, w = op.ln // op.w, op.w
    rnd = random.Random("set DC %s %d %d" % (op.fn, k, turn))
    seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in CX.REGS}
    ks, mem = [rnd.getrandbits(64) for _ in range(8)], bytes(rnd.getrandbits(8) for _ in range(64))
    if op.k:
        ks[op.k] = KN.mask(n) ^ (M64 if k else 0)
    on = [j for j in range(n) if not op.k or ks[op.k] >> j & 1]
    v = value_of(op) if op.bc else None
    at = bits[:max(1, len(on) - 1)] + [None]
    at = (at + [rnd.choice([None, rnd.randrange(w)]) for _ in range(n)])[:len(on)]
    rnd.shuffle(at)
    ps = [pair(op, rnd.choice([None, rnd.randrange(w)]), rnd, v) for _ in range(n)]
    for j, q in zip(on, at):
        ps[j] = pair(op, q, rnd, v)
    seeds[op.a] = CX.put_lanes([x for x, _ in ps], w, op.ln, seeds[op.a])
    if op.bc:
        mem = v.to_bytes(w // 8, "little") + mem[w // 8:]
    elif op.b == MEM:
        mem = CX.put_lanes([y for _, y in ps], w, op.ln, mem)
    else:
        seeds[op.b] = CX.put_lanes([y for _, y in ps], w, op.ln, seeds[op.b])
    return seeds, ks, mem


def asked(op, seeds, ks, mem):
    """a row as the arguments of `answers`"""
    n = op.ln // op.w
    second = els(mem, op.w, 1) * n if op.bc else els(mem if op.b == MEM else seeds[op.b], op.w, n)
    return els(seeds[op.a], op.w, n), second, ks[op.k] if op.k else None, ks[op.d]


def build():
    """set CJ's row shape: (name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after))."""
    load()
    if not OPS:
        OPS.extend(ONE[f] for f in FORMS)
        BYTES.update({op.fn: {"BX": BX, "CQ": CQ, "CJ": CJ}[op.src].BYTES[op.old[0]] for op in OPS})
    ROWS.clear()
    for f, op in zip(FORMS, OPS):
        had, k = let_through(op, OLDER[f]), 0       # the rules that are still open
        while k == 0 or k == 1 and had and (op.w >= 32 or not all(map(is_bit, had))):
            left, best = {int(r.split("-")[1]) for r in had if is_bit(r)}, None
            bits = [q for q in edges(op.w) if q in left] + sorted(left - set(edges(op.w)))
            for turn in range(100):
                got = draw(op, k, turn, bits)
                want, wrong = answers(op, *asked(op, *got))
                rules = [r for r in had if wrong[r] == want]
                few = (sum(not is_bit(r) for r in rules), len(rules))
                if best is None or few < best[0]:
                    best = (few, got, rules, want)
                if not few[0]:
                    break
            _few, (seeds, ks, mem), had, want = best
            if not want == CX.sdm_textbook(op, seeds, ks, mem)[1][op.d] == CX.sealed_textbook(op, seeds, ks, mem)[0]:
                raise SystemExit("⛔ mk_evexkl_rows: the derivations disagree on %s_%d" % (op.fn, k))
            ROWS.append(("%s_%d" % (op.fn, k), op, 0, seeds, ks, 0 if len(ROWS) % 2 else 0x8D5, mem, (seeds, [want if i == op.d else x for i, x in enumerate(ks)])))
            k += 1


def rows_of(op, without=None):
    return [asked(op, r[3], r[4], r[6]) for r in ROWS if r[1] is op and r[0] != without]


def left_after(op, without=None):
    return let_through(op, OLDER[form_of(op.asm)] + rows_of(op, without))


def bad_of(op, left):
    """what may not be left: every rule but a single bit, and of these the four at the edges of the halves"""
    return [r for r in left if not is_bit(r) or int(r.split("-")[1]) in edges(op.w)]


def asm():
    return CJ.asm_of("evexkl", "set DC: compares and tests into a mask register, with pairs decided at one bit", OPS, BYTES)


def header(plant=False, plant_op=False):
    return CJ.header_of("evexkl", "DC", OPS, BYTES, ROWS, ROWS[0][0], plant, plant_op)


# ── THE PINS, in set DA's shape ──────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-DC PINS BEGIN — GENERATED by hwprobe/mk_evexkl_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DC PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKl.lean")


def anchors_block():
    import mk_evexa_anchors as AA
    ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512", "BitVec 64"])
    lines = [BEGIN]
    for name, op, _off, seeds, ks, f, mem, want in ROWS:
        n = len(BYTES[op.fn]) // 2
        lines += ["", "set_option maxRecDepth 8000 in", "theorem %s_pin :" % name, "  ([  -- %s · %s · x86isa refuses it" % (name, op.asm),
                  "    (%s, 0x%03x, %s, %s, 0x%016x)" % (", ".join(AA.hx(seeds[r]) for r in CX.REGS), f, ", ".join("0x%016x" % v for v in ks), AA.hx(mem), want[1][op.d]),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s := kbPre z1 z2 z3 z17 z18 z19 f 0 { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                  "      kbAgreesK (step ⟨%s, %d⟩ s) s %d (fun k => { k with k%d := w }) 0 mi) = true := by decide" % (CX.lean_term(op, None, (None,) * 3), n, n, op.d)]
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
    say(len({op.fn for op in OPS}) == len(OPS) == len(set(FORMS)) and len({r[0] for r in ROWS}) == len(ROWS) and {r[1].fn for r in ROWS} == {op.fn for op in OPS},
        "%d functions and %d rows, every name its own" % (len(OPS), len(ROWS)))
    files = in_the_files()
    lost = [(f, files[f], got) for f in files for got in [{x: len(v) for x, v in LOADED.get(f, {}).items()}] if files[f] != got]
    say(not lost and set(LOADED) == set(files), "of each function of a compare or a test in a probe file a row was loaded, %d functions of %d forms in %s, %d rows, each wanted mask the rule's (not loaded: %s)" % (
        sum(sum(v.values()) for v in files.values()), len(files), sorted(set().union(*files.values())), sum(map(len, OLDER.values())), lost[:3] or "none"))
    was = {op.fn: let_through(op, OLDER[f]) for f, op in zip(FORMS, OPS)}
    say(all(was.values()), "each form had a gap: %d rules in all; in %d one half of the element, or either, need not be read (without one: %s)" % (
        sum(map(len, was.values())), sum(any(r.endswith("-half-alone") for r in v) for v in was.values()), [k for k, v in was.items() if not v] or "none"))
    now = {op.fn: left_after(op) for op in OPS}
    bad = {op.fn: bad_of(op, now[op.fn]) for op in OPS if bad_of(op, now[op.fn])}
    say(not bad, "with the new rows no rule is left but single bits, and none of these is bit 0, the top bit or a bit beside the middle (%s)" % (bad or "none"))
    print("  · bits that no row tells, by form: %s" % (", ".join("%s %d of %d" % (op.fn[3:], len(now[op.fn]), op.w) for op in OPS if now[op.fn]) or "none"))
    idle = [r[0] for r in ROWS if set(left_after(r[1], r[0])) <= set(now[r[1].fn])]
    say(not idle, "no row is idle: without any one of them a wrong rule more passes (idle: %s)" % (idle or "none"))
    say(all(r[7][1] != r[4] for r in ROWS), "an instruction that does nothing passes in no row")
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    sp = os.path.join(HERE, "evexkl_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexkl_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexkl_rows selftest" if ok else "⛔ mk_evexkl_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    build()
    if "--asm" in argv:
        print(asm())
        return 0
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_evexkl_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), ROWS[0][0], OPS[0].fn))
        return 0
    if "--open" in argv:
        for f in sorted(OLDER):
            left = let_through(ONE[f], OLDER[f])
            if left:
                print("%s %s: %d older rows; none refuses %d: %s" % (*f, len(OLDER[f]), len(left), " ".join(left)))
        return 0
    if "--bits" in argv:
        for f, op in zip(FORMS, OPS):
            was, now = bits_left(op, OLDER[f]), {int(r.split("-")[1]) for r in left_after(op) if is_bit(r)}
            print("%s %s: these rows tell %s; not told: %s" % (*f, sorted(was - now), sorted(now) or "none"))
        return 0
    if "--refuse-wrong" in argv:
        bad = {op.fn: bad_of(op, left_after(op)) for op in OPS if bad_of(op, left_after(op))}
        print("refuse-wrong: %d forms, rules left but single bits away from the edges: %s" % (len(OPS), bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
