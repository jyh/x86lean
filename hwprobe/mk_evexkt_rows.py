#!/usr/bin/env python3
"""hwprobe/mk_evexkt_rows.py — set DB, second half (row 605): rows at the edge of a comparison, of a saturating sum, of a carry and of a
rounded average, for each unmasked EVEX form of VPMIN and VPMAX (bytes, words, doublewords), of the eight saturating adds and subtracts, of
VPADD and VPSUB and of VPAVG whose older rows let a wrong rule of the list through, in set CE's frame (`evexkf_probe.c` built with
`-DKF_ZOUT`). No new form. Refereed by SILICON alone. Not here: the masked forms and those with {1toN}.

WHY. At EVEX a comparison that ignores the lowest bit passed every older row in 53 of the 60 forms of VPMIN and VPMAX, and a sum that wraps
one past a limit did in 43 of the 48 saturating forms. `--open` prints each form's.

THE OPERANDS, THE WRONG RULES AND THE FIRST DERIVATION of the comparisons and the saturating sums are the first half's
(`mk_vexsildb_rows.py`, which says how a pair is decided at a bit and why a form of doublewords has two rows). VPADD, VPSUB and VPAVG are
here (`KINDS`): in each lane a carry or a borrow that runs through the element, a sum that leaves it, and for an average an exact half.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by `rule`, from the SDM's Operation sections, and by set AV's own textbook.
THE OLDER ROWS are those of every `*_ops.S` file that has the form (`evexk_forms.holders`); the selftest refuses a function there of which
`older` loaded no row, but for the sets of pairs, which hold no result.

Usage: mk_evexkt_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --open | --bits | --anchors | --check | --selftest]"""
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
import mk_evexa_rows as AV  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  set CJ: the frame's assembly and header writers
import mk_evexkg_rows as CS  # noqa: E402
import mk_evexks_rows as CX  # noqa: E402
import mk_evexky_rows as CY  # noqa: E402  the forms' record and set AV's textbook
import mk_evexmd_rows as MD  # noqa: E402  VPMAXUD
import mk_vexsildb_rows as DB  # noqa: E402  the first half
from evexk_forms import holders, shape_of  # noqa: E402

PLAIN = {"v" + n + c: (n[1:], w) for n in ("padd", "psub") for c, w in (("b", 8), ("w", 16), ("d", 32), ("q", 64))}
AVG = {"vpavgb": 8, "vpavgw": 16}
MNS = ["v" + m for m in DB.OPC] + list(PLAIN) + list(AVG)
PAIRS = {"evexkv_ops.S", "evexkw_ops.S", "evexkp_ops.S", "evexlo_ops.S"}   # sets of pairs: a run is held against another run, not a result
ROWS = []


# ── THE WRONG RULES of the plain sums and the averages, on whole lanes (a carry can leave its element) ───────────────
def lanewise(w, f):
    """{16 bytes, 16 bytes -> 16 bytes} from a rule of two elements without sign"""
    return lambda a, b: CY.out([f(x, y) for x, y in zip(CY.els(a, w), CY.els(b, w))], w)


def plain_faults(op, w):
    g, top = 1 if op == "add" else -1, (1 << w) - 1
    lo, hi = -(1 << w - 1), (1 << w - 1) - 1
    res = {"carry-lost-at-%d" % c: lanewise(w, lambda x, y, c=c: ((x + g * y) & (1 << c) - 1) | (((x >> c) + g * (y >> c)) << c)) for c in range(1, w)}
    for w2 in (16, 32, 64, 128):
        if w2 > w:
            res["elements-of-%d" % w2] = lanewise(w2, lambda x, y: x + g * y)
    res["saturates-signed"] = lanewise(w, lambda x, y: max(lo, min(hi, DB.signed(x, w) + g * DB.signed(y, w))))
    res["saturates-unsigned"] = lanewise(w, lambda x, y: max(0, min(top, x + g * y)))
    res["other-operation"] = lanewise(w, lambda x, y: x - g * y)
    res["first-source"], res["second-source"] = lanewise(w, lambda x, y: x), lanewise(w, lambda x, y: y)
    if op == "sub":
        res["sources-exchanged"] = lanewise(w, lambda x, y: y - x)
    return res


def avg_faults(w):
    return {k: lanewise(w, f) for k, f in {
        "truncates": lambda x, y: x + y >> 1, "half-even": lambda x, y: (x + y + 1 >> 1) & ~1 if x + y & 1 else x + y >> 1,
        "half-odd": lambda x, y: (x + y >> 1) | 1 if x + y & 1 else x + y >> 1, "carry-lost": lambda x, y: (x + y + 1 & (1 << w) - 1) >> 1,
        "one-always-added": lambda x, y: (x + y >> 1) + 1, "signed": lambda x, y: DB.signed(x, w) + DB.signed(y, w) + 1 >> 1,
        "first-source": lambda x, y: x, "second-source": lambda x, y: y}.items()}


@functools.lru_cache(maxsize=None)
def faults_of(mn):
    return plain_faults(*PLAIN[mn]) if mn in PLAIN else avg_faults(AVG[mn]) if mn in AVG else DB.faults_of(mn[1:])


def width(mn):
    return PLAIN[mn][1] if mn in PLAIN else AVG[mn] if mn in AVG else DB.kind(mn[1:])[3]


def rule(mn, a, b, fault=None):
    """The destination's bytes below the vector length (SDM Vol. 2B: PADDB and its kin, PSUBB, PAVGB; the first half's for the others)."""
    if mn not in PLAIN and mn not in AVG:
        return DB.rule(mn[1:], a, b, fault)
    if fault:
        f = faults_of(mn)[fault]
        return b"".join(f(a[i:i + 16], b[i:i + 16]) for i in range(0, len(a), 16))
    x, y, w = CY.els(a, width(mn)), CY.els(b, width(mn)), width(mn)
    if mn in AVG:
        return CY.out([(p + q + 1) >> 1 for p, q in zip(x, y)], w)
    return CY.out([p + q if PLAIN[mn][0] == "add" else p - q for p, q in zip(x, y)], w)


def let_through(mn, pairs, whole=False):
    """the first half's, for every instruction here"""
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
    """the pairs of places of the vector whose results are equal in every row"""
    z, rs = width(mn) // 8, [rule(mn, a, b) for a, b in pairs]
    at = range(0, len(pairs[0][0]), z)
    return [(p // z, q // z) for p in at for q in at if p < q and all(r[p:p + z] == r[q:q + z] for r in rs)]


# ── THE OPERANDS ─────────────────────────────────────────────────────────────────────────────────────────────────────
def own_lanes(mn, _k, rnd):
    """four lanes of pairs for a plain sum or an average"""
    w = width(mn)
    res = []
    for _lane in range(4):
        pairs = []
        for i in range(128 // w):
            x, y = rnd.getrandbits(w), rnd.getrandbits(w)
            if mn in AVG:                                          # the first four: an exact half over an even and an odd number, a carry, two values whose signs differ
                if i < 2:
                    h = 2 * rnd.randrange(1 << w - 3) + i          # x + y = 2h + 1
                    x = rnd.randint(1, 2 * h)
                    y = 2 * h + 1 - x
                elif i == 2:
                    x, y = x | 1 << w - 1, y | 1 << w - 1
                elif i == 3:
                    x, y = x & (1 << w - 1) - 1, y | 1 << w - 1
            else:
                add = PLAIN[mn][0] == "add"
                top = rnd.getrandbits(2) << w - 2
                if i % 2 == 0:                                     # a carry, or a borrow, out of bit 0 that runs to the top two bits, and past them
                    low = rnd.getrandbits(1)
                    x, y = ((3 << w - 2) | (1 << w - 2) - 1, 1 + 2 * low) if add else (low, 1 + 2 * low + (rnd.getrandbits(w // 2 - 2) << 2))
                else:                                              # one that stays below the sign
                    x, y = (top >> 1 | (1 << w - 2) - 1, 1) if add else ((1 << w - 2) + (top >> 1), 1)
            pairs.append((x, y))
        rnd.shuffle(pairs)
        res.append(pairs)
    return res


def range_lanes(mn, _k, rnd):
    """four lanes of pairs whose exact result is in range and no limit: a row that tells places apart"""
    w = width(mn)
    op, sg = (DB.kind(mn[1:])[1:3] if mn[1:] in DB.OPC else (PLAIN[mn][0], False) if mn in PLAIN else ("avg", False))
    lo, hi = (-(1 << w - 1), (1 << w - 1) - 1) if sg else (0, (1 << w) - 1)

    def one():
        while True:
            x, y = rnd.randint(lo, hi), rnd.randint(lo, hi)
            if op == "avg" or lo < (x + y if op == "add" else x - y) < hi:
                return x % (1 << w), y % (1 << w)
    return [[one() for _ in range(128 // w)] for _lane in range(4)]


def sources(mn, k, name, nb, old):
    """(first, second) of row k: the first half's choice, over this half's rules. `old` holds the form's older rows and its rows before this one."""
    mine = (width(mn), rule, let_through, places)
    if mn[1:] in DB.OPC and DB.kind(mn[1:])[0] == "minmax":
        return DB.sources(mn[1:], k, name, nb, old)
    if k:                                                          # there for the places alone
        return DB.sources(mn, 0, name, nb, old, range_lanes, width(mn), rule, lambda _m, _p: (0, []), places)
    return DB.sources(mn, 0, name, nb, old, own_lanes if mn[1:] not in DB.OPC else lambda m, i, rnd: DB.sum_lanes(m[1:], i, rnd), *mine, strict=False)


# ── THE FORMS, and what their older rows leave open ──────────────────────────────────────────────────────────────────
OLDER = {}
LOADED = {}                           # {(mnemonic, length, shape): {file: the functions of which `older` has a row}}


def older():
    """{(mnemonic, length, shape): [(first source, second source)]} over the older sets that hold results, unmasked and without {1toN}."""
    if OLDER:
        return OLDER
    res = {(mn, ln, sh): [] for mn in MNS for ln, sh in CY.ALL}

    def add(file, fn, mn, ln, sh, a, b):
        if (mn, ln, sh) in res:
            res[mn, ln, sh].append((bytes(a[:ln // 8]), bytes(b[:ln // 8])))
            LOADED.setdefault((mn, ln, sh), {}).setdefault(file, set()).add(fn)
    AV.build()
    for r in AV.ROWS:
        fn, mn, ln, sh, _d, a, b, _t = r[1]
        add("evexa_ops.S", fn, mn, ln, sh, r[3][a], r[3][b] if sh == "r" else AV.REF[CY.MID + r[2]:])
    CX.build()
    for r in CX.ROWS:
        op = r[1]
        if not op.k and not op.bc and op.mn in MNS:
            add("evexks_ops.S", op.fn, op.mn, op.ln, "m" if op.b == CX.MEM else "r", r[3][op.a], r[6] if op.b == CX.MEM else r[3][op.b])
    CY.build()
    for r in CY.ROWS:
        op = r[1]
        add("evexky_ops.S", op.fn, op.mn, op.ln, op.sh, *(CY_operands(r) if op.mn in MNS else (b"", b"")))
    CS.build()
    for r in CS.ROWS:
        op = r[1]
        if op.mn in MNS and not op.k:
            if op.fam != "r":
                raise SystemExit("⛔ mk_evexkt_rows: set CS has a row of %s that is not read: %s" % (op.mn, op.asm))
            add("evexkg_ops.S", op.fn, op.mn, op.ln, "r", r[3][op.a], r[3][op.b])
    MD.build()
    for r in MD.ROWS:
        op = r[1]
        if not op.k and op.fam in ("r", "m"):
            add("evexmd_ops.S", op.fn, op.mn, op.ln, op.fam, r[3][op.a], MD.src2(op, r[3], r[6], r[2]))
    OLDER.update(res)
    return OLDER


def CY_operands(r):
    op = r[1]
    return r[3][op.a], r[6] if op.sh == "m" else r[3][op.b]


def gap(form):
    """(the wrong rules that no older row of the form refuses, the pairs of places that none tells apart)"""
    v = older()[form]
    return [f for _i, f in let_through(form[0], v, True)[1]], places(form[0], v)


def two_for_bits(mn):
    return mn[1:] in DB.OPC and DB.rows_of(mn[1:]) == 2


def ops():
    """set CY's record of each form with a gap; VPMAXUD's function is its own set's."""
    res = []
    for mn in MNS:
        for ln, sh in CY.ALL:
            if not any(gap((mn, ln, sh))):
                continue
            if mn == "vpmaxud":
                t = next(o for o in MD.OPS if (o.ln, o.fam, o.k, o.z) == (ln, sh, 0, 0))
                res.append(CY.Op("kt_" + t.fn, "MD", mn, ln, sh, t.d, t.a, t.b if sh == "r" else None, None, t.asm, t, "", 0))
            else:
                src, t, d, a, b = CY.older(mn, ln, sh)
                res.append(CY.Op("kt_" + t[0], src, mn, ln, sh, d, a, b, None, t[-1], t, "", 0))
    return res


def sealed(op, seeds, mem):
    """The destination by the older textbook: set AV's, or for VPMAXUD the first half's complement of PMINUD's."""
    if op.src != "MD":
        return CY.sealed(op, seeds, mem)
    nb = op.ln // 8
    return DB.textbook("pmaxud", seeds[op.a][:nb], (mem if op.sh == "m" else seeds[op.b])[:nb]) + bytes(64 - nb)


OPS, BYTES = [], {}


def build():
    """set CJ's row shape: (name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after))."""
    if not OPS:
        OPS.extend(ops())
        BYTES.update({op.fn: (MD.BYTES[op.old.fn] if op.src == "MD" else AV.BYTES[op.old[0]]) for op in OPS})
    ROWS.clear()
    todo, had = [(op, 0) for op in OPS], {}
    while todo:
        op, k = todo.pop(0)
        name, nb = "%s_%d" % (op.fn, k), op.ln // 8
        rnd = random.Random("set DB " + name)
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in CY.REGS}
        ks = [rnd.getrandbits(64) for _ in range(8)]
        rest = older()[op.mn, op.ln, op.sh] + had.setdefault(op.fn, [])
        a, b = sources(op.mn, k, name, nb, rest)
        had[op.fn].append((a, b))
        if not k and (two_for_bits(op.mn) or places(op.mn, rest + [(a, b)])):   # doublewords: for the bits; another: for the places left alike
            todo.insert(0, (op, 1))
        seeds[op.a] = a + seeds[op.a][nb:]
        mem = bytes(rnd.getrandbits(8) for _ in range(64))
        if op.sh == "m":
            mem = b + mem[nb:]
        else:
            seeds[op.b] = b + seeds[op.b][nb:]
        z = rule(op.mn, a, b) + bytes(64 - nb)
        if z != sealed(op, seeds, mem):
            raise SystemExit("⛔ mk_evexkt_rows: the two derivations disagree on %s" % name)
        ROWS.append((name, op, 0, seeds, ks, 0 if len(ROWS) % 2 else 0x8d5, mem, ({**seeds, op.d: z}, ks)))


def operands_of(r):
    """a row's two sources, below its vector length"""
    op, nb = r[1], r[1].ln // 8
    return r[3][op.a][:nb], (r[6] if op.sh == "m" else r[3][op.b])[:nb]


def refuse_wrong(without=None, only=None):
    """(questions asked, those that no row of the form answers): the list, in each lane by itself, and two places alike, the older rows beside
    these; `without` one row, of the form `only`."""
    n, bad = 0, []
    for op in (OPS if only is None else [only]):
        pairs = [operands_of(r) for r in ROWS if r[1] is op and r[0] != without]
        k, left = let_through(op.mn, pairs) if pairs else (0, [(0, "no row")])
        z = op.ln // width(op.mn)
        n += k + z * (z - 1) // 2
        bad += [(op.fn,) + x for x in left] + [(op.fn, "places %d %d" % p) for p in places(op.mn, pairs + older()[op.mn, op.ln, op.sh])]
    return n, bad


def bits():
    """{function: (width, the bits that the older rows tell, those that these add)} for each VPMIN and VPMAX."""
    res = {}
    for op in OPS:
        if op.mn[1:] in DB.OPC and DB.kind(op.mn[1:])[0] == "minmax":
            old = older()[op.mn, op.ln, op.sh]
            was = DB.bits_told(op.mn[1:], old)
            res[op.fn] = (width(op.mn), was, DB.bits_told(op.mn[1:], old + [operands_of(r) for r in ROWS if r[1] is op]) - was)
    return res


def asm():
    return CJ.asm_of("evexkt", "set DB, second half: VPMIN, VPMAX, the sums and the averages at their edges, each unmasked EVEX form with a gap", OPS, BYTES)


def plant_row():
    return OPS[0].fn + "_0"


def header(plant=False, plant_op=False):
    return CJ.header_of("evexkt", "DB", OPS, BYTES, ROWS, plant_row(), plant, plant_op)


# ── THE PINS, in set CY's shape; the first half's block stands in the same module ───────────────────────────────────
BEGIN = "-- ⟦SET-DB PINS, SECOND HALF, BEGIN — GENERATED by hwprobe/mk_evexkt_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DB PINS, SECOND HALF, END⟧"


def anchors_block():
    import mk_evexa_anchors as AA
    vk, ty = AA.vbin_kinds(), " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512"] * 2)
    lines = [BEGIN]
    for name, op, _off, seeds, ks, f, mem, want in ROWS:
        n = len(BYTES[op.fn]) // 2
        lines += ["", "set_option maxRecDepth 8000 in", "theorem %s_pin :" % name, "  ([  -- %s · %s · x86isa refuses it" % (name, op.asm),
                  "    (%s, 0x%03x, %s, %s, %s)" % (", ".join(AA.hx(seeds[r]) for r in CY.REGS), f, ", ".join("0x%016x" % v for v in ks), AA.hx(mem),
                                                    AA.hx(want[0][op.d])),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s := kbPre z1 z2 z3 z17 z18 z19 f 0 { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                  "      kbAgreesZ (step ⟨%s, %d⟩ s) s %d (%s) 0 w) = true := by decide" % (CY.lean_term(op._replace(src="AV") if op.src == "MD" else op, vk, {}), n, n, AA.ZREG[op.d])]
    return lines + ["", END]


def anchors_check():
    return CY.block_check(DB.ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    say(len({op.fn for op in OPS}) == len(OPS) and len({r[0] for r in ROWS}) == len(ROWS) and {r[1].fn for r in ROWS} == {op.fn for op in OPS},
        "%d functions and %d rows, every name its own; two rows for the bits in %d forms, for the places in %d" % (
            len(OPS), len(ROWS), sum(two_for_bits(op.mn) for op in OPS), sum(r[0].endswith("_1") and not two_for_bits(r[1].mn) for r in ROWS)))
    was = {k: gap(k) for k in older()}
    say(all(older().values()) and {k for k, g in was.items() if any(g)} == {(op.mn, op.ln, op.sh) for op in OPS},
        "each of the %d forms has older rows (%d in all); the forms with rows here are those with a gap: %d let a wrong rule through (%d pairs), %d more have two places that no older row tells apart" % (
            len(was), sum(map(len, older().values())), sum(1 for g in was.values() if g[0]), sum(len(g[0]) for g in was.values()), sum(1 for g in was.values() if g[1] and not g[0])))
    shape = {(mn, ln, sh): (mn, ",".join((sh if sh == "m" else r, r, r))) for mn in MNS for ln, sh in CY.ALL for r in ({512: "z", 256: "y", 128: "x"}[ln],)}
    held = holders(set(shape.values()))
    there = {k: {f: n for f, n in held[s].items() if f not in PAIRS | {"evexkt_ops.S"}} for k, s in shape.items()}
    lost = [(k, there[k], got) for k in shape for got in [{f: len(v) for f, v in LOADED.get(k, {}).items()}] if there[k] != got]
    say(not lost, "of each function of these forms in a probe file a row was loaded, %d functions of %s, but for the sets of pairs, which hold no result (not loaded: %s)" % (
        sum(sum(v.values()) for v in there.values()), sorted(set().union(*there.values())), lost[:3] or "none"))
    say(all(shape_of(re.sub(r"^\{evex\} ", "", op.asm))[0] == op.mn for op in OPS), "each function's text is its form's")
    n, bad = refuse_wrong()
    say(not bad, "the rows of each form refuse each wrong rule of its list, in each lane by itself (%d asked, not refused: %s)" % (n, bad[:8] or "none"))
    t = bits()
    alone = {r[0]: (r[1], operands_of(r)) for r in ROWS}
    idle = [x for x, (op, _p) in alone.items() if not refuse_wrong(x, op)[1]]
    for x, (op, pr) in alone.items():
        if x.endswith("_1") and two_for_bits(op.mn):
            rest = older()[op.mn, op.ln, op.sh] + [p for y, (o, p) in alone.items() if o is op and y != x]
            if not DB.bits_told(op.mn[1:], [pr]) - DB.bits_told(op.mn[1:], rest):
                idle.append(x)
    say(not idle, "no row is idle: without it a wrong rule passes in some lane or two places are alike, and a second row of doublewords tells a bit that no other row tells (idle: %s)" % (idle or "none"))
    say(all(0 in a | b for _w, a, b in t.values()), "bit 0 of each comparison is told; of all bits, by form, are not told: %s" % (
        ", ".join("%s %d of %d" % (fn[3:], w - len(a | b), w) for fn, (w, a, b) in t.items())))
    say(all(r[7][0][r[1].d] != r[3][r[1].d] and any(r[7][0][r[1].d]) for r in ROWS), "an instruction that does nothing passes in no row")
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    sp = os.path.join(HERE, "evexkt_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexkt_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexkt_rows selftest" if ok else "⛔ mk_evexkt_rows selftest FAILED")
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
        print("mk_evexkt_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), plant_row(), OPS[0].fn))
        return 0
    if "--open" in argv:
        for k in older():
            left, same = gap(k)
            print("%s %d %s: %d older rows; no row refuses %d of %d: %s; places alike: %d" % (*k, len(older()[k]), len(left), len(faults_of(k[0])), " ".join(left) or "none", len(same)))
        return 0
    if "--bits" in argv:
        for fn, (w, was, new) in bits().items():
            print("%s: older rows tell %s; these add %s; not told: %s" % (fn[3:], sorted(was), sorted(new), sorted(set(range(w)) - was - new) or "none"))
        return 0
    if "--refuse-wrong" in argv:
        n, bad = refuse_wrong()
        print("refuse-wrong: %d questions of a form, a lane and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
