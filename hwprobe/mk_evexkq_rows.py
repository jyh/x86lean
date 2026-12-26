#!/usr/bin/env python3
"""hwprobe/mk_evexkq_rows.py — set CZ, first half (row 603): sharper rows for each credited EVEX form of VPACKSSWB, VPACKUSWB,
VPACKSSDW, VPACKUSDW and VPMULHRSW, in set CE's frame (`evexkf_probe.c` built with `-DKF_ZOUT`). No new form. Refereed by SILICON alone.
The second half, VEX and legacy, is a generator of its own. Not here: the masked forms, and VPACKSSDW and VPACKUSDW with {1toN}.

WHY. A reader put wrong rules to every older row. At EVEX no doubleword of a pack stayed in range, no word was one past a limit, and
no product had 3FFFH in its low 15 bits, so a pack that always saturates passed, and so did a rounding constant one too high.

THE OPERANDS are lanes of 16 bytes (`LANES`): two rows for a pack, three for VPACKSSDW, one for VPMULHRSW. A wider form takes them turned
by 0, 1, 2 and 3 places, so that the lanes differ. THE WRONG RULES (`faults_of`): each wrong rule of a pack's values is put to both
sources, to the first alone and to the second alone, for a value that stands in one source says nothing of the other; and each two
places of a pack's lane must give two results in some row, or their order is not asked. `--refuse-wrong` asks the rows of each form
together, and each lane of 16 bytes by itself.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by `rule` below, from the SDM's Operation sections, and by set AV's
own textbook. THE LIST IS ASKED OF THE OLDER ROWS TOO: the selftest requires that each form had a wrong rule that no row refused.

THE NAME begins with `evexk`: `mk_evexkw_rows.py` (set BW-W) scans every other `*_ops.S` file here.

Usage: mk_evexkq_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --open | --anchors | --check | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexa_rows as AV  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  set CJ: the frame's assembly and header writers
import mk_evexky_rows as CY  # noqa: E402  set CY: the forms' record, the older rows, and set AV's textbook

LANES = {  # for each row (the first source's lane, the second's), as elements of the source's width
    "vpacksswb": (
        ((0x007F, 0x0080, 0xFF80, 0xFF7F, 0x0000, 0x0045, 0xFFD3, 0x7FFF), (0xFF45, 0x00C5, 0x0001, 0x8000, 0xFFFF, 0x0100, 0xFF00, 0x007E)),
        ((0x0011, 0xFFEE, 0x0022, 0xFFDD, 0x8000, 0x0033, 0xFFCC, 0x005A), (0x0080, 0x007F, 0x7FFF, 0xFF7F, 0x0066, 0xFF80, 0x0000, 0xFF99))),
    "vpackuswb": (
        ((0x00FF, 0x0100, 0xFFFF, 0x0000, 0x0080, 0x0045, 0x7FFF, 0x8000), (0x0145, 0xFF45, 0x00C3, 0x0001, 0x00FE, 0x0200, 0xFF80, 0x007F)),
        ((0x0011, 0x0092, 0x0023, 0x00A4, 0x0035, 0x00B6, 0x0047, 0x00C8), (0x00FF, 0x0100, 0x8000, 0x0058, 0x00D9, 0x0000, 0xFFFF, 0x006A))),
    "vpackssdw": (
        ((0x00007FFF, 0x00008000, 0xFFFF8000, 0xFFFF7FFF), (0x00000000, 0x00001234, 0xFFFFEDCB, 0x80000000)),
        ((0x80000000, 0x00000000, 0xFFFFDCBA, 0x00002345), (0x00007FFF, 0xFFFF8000, 0x00008000, 0xFFFF7FFF)),
        ((0x00005A5A, 0x7FFFFFFF, 0xFFFFA5A5, 0x00010000), (0xFFFF9999, 0x00006666, 0x7FFFFFFF, 0xFFFF0000))),
    "vpackusdw": (
        ((0x0000FFFF, 0x00010000, 0xFFFFFFFF, 0x00000000), (0x0000C123, 0x00000045, 0x80000000, 0x7FFFFFFF)),
        ((0x00009ABC, 0x00001234, 0x80000000, 0x0000E678), (0x00000000, 0xFFFFFFFF, 0x00010000, 0x0000FFFF))),
    "vpmulhrsw": (
        ((0x0001, 0xFFFF, 0x0001, 0x0003, 0x4000, 0x8000, 0x8000, 0x0000), (0x3FFF, 0x4001, 0x4000, 0x4000, 0xFFFD, 0x8001, 0x8000, 0x1234)),),
}
ROWS = []


def limits(mn):
    """(the source's width, the result's, the least value, the greatest) of a pack."""
    w = 32 if mn.endswith("dw") else 16
    h = w // 2
    return (w, h) + ((-(1 << (h - 1)), (1 << (h - 1)) - 1) if mn[5] == "s" else (0, (1 << h) - 1))


def pack_faults(h, lo, hi):
    """{name: the wrong result for one source element, read with its sign}."""
    def c(v):
        return max(lo, min(hi, v))

    def low(v):
        """what a subtraction of the source's width leaves of v"""
        return (v + (1 << 2 * h - 1)) % (1 << 2 * h) - (1 << 2 * h - 1)
    half, signed = 1 << (h - 1), lo < 0
    res = {
        "wraps": lambda v: v,
        "always-saturates": lambda v: hi if v > 0 else lo if v < 0 else 0,
        "one-over-wraps": lambda v: v if v == hi + 1 else c(v),
        "one-under-wraps": lambda v: v if v == lo - 1 else c(v),
        "over-by-half-wraps": lambda v: v if hi < v <= hi + half else c(v),
        "under-by-half-wraps": lambda v: v if lo - half <= v < lo else c(v),
        "top-end-alone": lambda v: min(v, hi),
        "low-end-alone": lambda v: max(v, lo),
        "other-sign": lambda v: max(0, min((1 << h) - 1, v)) if signed else max(-half, min(half - 1, v)),
        "source-unsigned": lambda v: c(v % (1 << 2 * h)),
        "limit-one-lower": lambda v: max(lo, min(hi - 1, v)),
        "limit-one-higher": lambda v: max(lo + 1, min(hi, v)),
        "at-top-wrong": lambda v: c(v) ^ (v == hi),
        "at-bottom-wrong": lambda v: c(v) ^ (v == lo),
        "zero-wrong": lambda v: c(v) ^ (v == 0),
        "positive-in-range-wrong": lambda v: c(v) ^ (0 < v < hi),
        "top-compare-overflows": lambda v: hi if low(v - hi) > 0 else max(lo, v),
    }
    if signed:
        res["bottom-compare-overflows"] = lambda v: lo if low(v - lo) < 0 else min(hi, v)
        res["negative-in-range-wrong"] = lambda v: c(v) ^ (lo < v < 0)
    else:
        res["top-bit-in-range-wrong"] = lambda v: c(v) ^ (half <= v < hi)
    return res


def tie(p):
    return p % 0x8000 == 0x4000


def near(p):
    return (p + 0x4000) >> 15


MUL_FAULTS = {   # {name: the wrong result for one product}
    "truncates": lambda p: p >> 15,
    "constant-one-higher": lambda p: (p + 0x4001) >> 15,
    "constant-one-lower": lambda p: (p + 0x3FFF) >> 15,
    "constant-one-higher-if-positive": lambda p: (p + 0x4000 + (p > 0)) >> 15,
    "constant-one-higher-if-negative": lambda p: (p + 0x4000 + (p < 0)) >> 15,
    "half-even": lambda p: near(p) & ~1 if tie(p) else near(p),
    "half-odd": lambda p: (near(p) - 1) | 1 if tie(p) else near(p),
    "half-away": lambda p: near(p) - (tie(p) and p < 0),
    "half-toward-zero": lambda p: near(p) - (tie(p) and p > 0),
    "half-down": lambda p: near(p) - tie(p),
    "saturates": lambda p: min(near(p), 0x7FFF),
    "zero-wrong": lambda p: near(p) ^ (p == 0),
    "at-7fff-wrong": lambda p: near(p) ^ (near(p) == 0x7FFF),
    "low-bit-lost": lambda p: (p >> 16) << 1,
}
SIDES = ("", "/first", "/second")   # a wrong rule of a pack's values: in both sources, in the first alone, in the second alone
PLACE = ("sources-swapped", "interleaved", "first-twice", "second-twice")   # of a pack: which element stands where


def faults_of(mn):
    if mn == "vpmulhrsw":
        return tuple(MUL_FAULTS) + ("first-unsigned", "second-unsigned")
    return tuple(f + side for f in pack_faults(*limits(mn)[1:]) for side in SIDES) + PLACE


def rule(mn, a, b, fault=None):
    """The destination's bytes below the vector length (SDM Vol. 2B: PACKSSWB/PACKSSDW, PACKUSDW, PACKUSWB, PMULHRSW), `a` the first source."""
    if mn == "vpmulhrsw":
        x, y = CY.els(a, 16, fault != "first-unsigned"), CY.els(b, 16, fault != "second-unsigned")
        f = MUL_FAULTS.get(fault, lambda p: ((p >> 14) + 1) >> 1)
        return CY.out([f(p * q) for p, q in zip(x, y)], 16)
    w, h, lo, hi = limits(mn)
    name, _, side = (fault or "").partition("/")

    def right(v):
        return lo if v < lo else hi if v > hi else v
    bad = pack_faults(h, lo, hi).get(name, right)
    f, g = right if side == "second" else bad, right if side == "first" else bad
    res = b""
    for i in range(0, len(a), 16):
        x, y = [f(v) for v in CY.els(a[i:i + 16], w, True)], [g(v) for v in CY.els(b[i:i + 16], w, True)]
        x, y = {"sources-swapped": (y, x), "first-twice": (x, x), "second-twice": (y, y)}.get(fault, (x, y))
        res += CY.out([v for p in zip(x, y) for v in p] if fault == "interleaved" else x + y, h)
    return res


def ops():
    res = []
    for mn in LANES:
        for ln, sh in CY.ALL:
            src, t, d, a, b = CY.older(mn, ln, sh)
            if src != "AV":
                raise SystemExit("⛔ mk_evexkq_rows: %s is not set AV's" % mn)
            res.append(CY.Op("kq_" + t[0], src, mn, ln, sh, d, a, b, None, t[-1], t, "", 0))
    return res


def sources(mn, k):
    """(first, second) of row `k`, 64 bytes each: the lane of `mn`, turned by the lane's number."""
    w = 16 if mn == "vpmulhrsw" else limits(mn)[0]
    return tuple(b"".join(CY.out(v[i:] + v[:i], w) for i in range(4)) for v in LANES[mn][k])


def let_through(mn, pairs, whole=False):
    """(how many questions, [(lane, wrong rule)] that no pair of operands refuses), each lane of 16 bytes by itself, or the `whole` result.
    "places i j": two places of a pack's lane whose results are equal in every row, so that an exchange of the two would pass."""
    nb = len(pairs[0][0]) if pairs else 16
    lanes = [slice(0, nb)] if whole else [slice(i, i + 16) for i in range(0, nb, 16)]
    rs = [rule(mn, a, b) for a, b in pairs]
    n, res = 0, []
    for f in faults_of(mn):
        ws = [rule(mn, a, b, f) for a, b in pairs]
        n += len(lanes)
        res += [(i, f) for i, s in enumerate(lanes) if all(w[s] == r[s] for w, r in zip(ws, rs))]
    if mn != "vpmulhrsw" and not whole:
        z = limits(mn)[1] // 8
        at = range(0, 16, z)
        for i, s in enumerate(lanes):
            n += len(at) * (len(at) - 1) // 2
            res += [(i, "places %d %d" % (p // z, q // z)) for p in at for q in at if p < q and all(r[s][p:p + z] == r[s][q:q + z] for r in rs)]
    return n, res


def build():
    """set CJ's row shape: (name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after))."""
    ROWS.clear()
    for op, k in ((op, k) for op in OPS for k in range(len(LANES[op.mn]))):
        name = "%s_%d" % (op.fn, k)
        rnd = random.Random("set CZ " + name)
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in CY.REGS}
        ks = [rnd.getrandbits(64) for _ in range(8)]
        seeds[op.a], b = sources(op.mn, k)
        mem = b if op.sh == "m" else bytes(rnd.getrandbits(8) for _ in range(64))
        if op.sh == "r":
            seeds[op.b] = b
        nb = op.ln // 8
        z = rule(op.mn, seeds[op.a][:nb], b[:nb]) + bytes(64 - nb)
        if z != CY.sealed(op, seeds, mem):
            raise SystemExit("⛔ mk_evexkq_rows: the two derivations disagree on %s" % name)
        ROWS.append((name, op, 0, seeds, ks, 0 if len(ROWS) % 2 else 0x8d5, mem, ({**seeds, op.d: z}, ks)))


def operands_of(r):
    """a row's two sources, below its vector length."""
    op, nb = r[1], r[1].ln // 8
    return r[3][op.a][:nb], (r[6] if op.sh == "m" else r[3][op.b])[:nb]


def refuse_wrong(without=None):
    """(questions asked, those that no row of the form answers), a question being a form, a lane and a wrong rule; `without` one row."""
    n, bad = 0, []
    for op in OPS:
        k, left = let_through(op.mn, [operands_of(r) for r in ROWS if r[1] is op and r[0] != without])
        n, bad = n + k, bad + [(op.fn,) + x for x in left]
    return n, bad


def open_pairs():
    """{(mnemonic, length, shape): (its older rows, the wrong rules that none of them refuses)}, over sets AV, CX and CY."""
    CY.build()
    by = {(op.mn, op.ln, op.sh): [] for op in OPS}
    for mn, ln, sh, _imm, a, b in CY.older_rows():
        if mn in LANES:
            by[mn, ln, sh].append((a, b))
    for r in CY.ROWS:
        if r[1].mn in LANES:
            by[r[1].mn, r[1].ln, r[1].sh].append(operands_of(r))
    return {k: (len(v), [f for _i, f in let_through(k[0], v, True)[1]]) for k, v in by.items()}


OPS = ops()
BYTES = {op.fn: AV.BYTES[op.old[0]] for op in OPS}
PLANT_ROW = OPS[0].fn + "_0"


def asm():
    return CJ.asm_of("evexkq", "set CZ, first half: sharper rows for each credited EVEX form of four packs and VPMULHRSW", OPS, BYTES)


def header(plant=False, plant_op=False):
    return CJ.header_of("evexkq", "CZ", OPS, BYTES, ROWS, PLANT_ROW, plant, plant_op)


# ── THE PINS, in set CY's shape; the second half's block stands in the same module ───────────────────────────────────
BEGIN = "-- ⟦SET-CZ PINS, FIRST HALF, BEGIN — GENERATED by hwprobe/mk_evexkq_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-CZ PINS, FIRST HALF, END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKq.lean")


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
                  "      kbAgreesZ (step ⟨%s, %d⟩ s) s %d (%s) 0 w) = true := by decide" % (CY.lean_term(op, vk, {}), n, n, AA.ZREG[op.d])]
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
    say(len({op.fn for op in OPS}) == len(OPS) == len(LANES) * len(CY.ALL) and len({r[0] for r in ROWS}) == len(ROWS) == sum(len(LANES[op.mn]) for op in OPS),
        "%d functions and %d rows, every name its own" % (len(OPS), len(ROWS)))
    n, bad = refuse_wrong()
    say(not bad, "the rows of each form refuse each wrong rule of its instruction, in each lane by itself (%d asked, not refused: %s)" % (n, bad or "none"))
    idle = [r[0] for r in ROWS if not refuse_wrong(r[0])[1]]
    say(not idle, "no row is idle: without any one of them a wrong rule passes (idle: %s)" % (idle or "none"))
    was = open_pairs()
    say(len(was) == len(OPS) and all(left for _n, left in was.values()), "each of the %d forms had a wrong rule that none of its older rows refused (%d pairs in all)" % (
        len(was), sum(len(left) for _n, left in was.values())))
    say(all(r[7][0][r[1].d] != r[3][r[1].d] and any(r[7][0][r[1].d]) for r in ROWS), "an instruction that does nothing passes in no row")
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    sp = os.path.join(HERE, "evexkq_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexkq_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexkq_rows selftest" if ok else "⛔ mk_evexkq_rows selftest FAILED")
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
        print("mk_evexkq_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0].fn))
        return 0
    if "--open" in argv:
        for (mn, ln, sh), (n, left) in open_pairs().items():
            print("%s %d %s: %d older rows; no row refuses %d of %d: %s" % (mn, ln, sh, n, len(left), len(faults_of(mn)), " ".join(sorted(left))))
        return 0
    if "--refuse-wrong" in argv:
        n, bad = refuse_wrong()
        print("refuse-wrong: %d questions of a form, a lane and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
