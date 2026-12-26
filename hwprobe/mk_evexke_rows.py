#!/usr/bin/env python3
"""hwprobe/mk_evexke_rows.py — set DE (row 613): sharper rows for 19 EVEX forms that the corpus uses and whose older rows let a wrong rule
through: VPSHUFB, VPSADBW, VPMULHW, VPMULLW, VPMULLD, four blends under a mask and VPMOVM2D, in set CE's frame (`evexkf_probe.c` built with
`-DKF_ZOUT`). No new form. Refereed by SILICON alone.

WHY. Row 610 asked the forms that rest on one row which wrong rule that row lets through, and then the other used forms of the same instructions.
VPSHUFB's older rows hold random controls, so at xmm and ymm some of the 16 places are never asked for; no sum of VPSADBW's reaches 1024; the masks
of the blends repeat within a quarter. The model has one function for each instruction at every length: these rows are for a processor, or an entry
of the decoder, that is wrong for one form alone.

A WRONG RULE is asked of each lane of 16 bytes by itself (VPSADBW: of each sum), over the form's old and new rows together.

THE ROWS. VPSHUFB, two: in each lane the two together copy each of the 16 places once and zero it once, over bytes no two of which are alike and none
is 0. VPSADBW, one: a sum of 2040, one of 1024, the others above 1024. The multiplies: as many as the list needs, drawn with the most negative number,
0 and small numbers among the operands. The blends and VPMOVM2D, two: set DA's mask for that many elements (`mk_evexkn_rows.mask`) and its inverse.

NOT ASKED: the forms under a mask or with {1toN} of the first five instructions that the corpus uses (vpmulld m{1to16},z,z 60 times, vpshufb z,z,z{%k}
19 and y,y,y{%k} 1), and vpblendmd m{1to4},x,x{%k} (1).

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by `derived` here, and by the older set's own textbook (AV; BY for the blends and VPMOVM2D).

Usage: mk_evexke_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --open | --anchors | --check | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexa_rows as AV  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  the frame's assembly and header writers
import mk_evexkn_rows as KN  # noqa: E402  the masks, and the wrong rules of their places
import mk_evexkx_rows as DD  # noqa: E402  the record of a function
import mk_evexky_rows as CY  # noqa: E402
import mk_ksel_rows as BY  # noqa: E402
from mk_evexmov_rows import MID, REF  # noqa: E402
from evexk_forms import holders, shape_of  # noqa: E402

M64 = (1 << 64) - 1
# the forms, with their instances, as docs/EVIDENCE.tsv has them at c68394ee
USED = {tuple(x.split(" ")[1:]): int(x.split(" ")[0]) for x in """
608 vpshufb z,z,z|60 vpshufb y,y,y|32 vpshufb x,x,x|9 vpshufb m,x,x|3 vpshufb m,y,y|56 vpsadbw y,y,y|8 vpsadbw m,z,z|4 vpsadbw m,y,y
22 vpmulhw y,y,y|4 vpmulhw x,x,x|12 vpmullw x,x,x|6 vpmullw m,x,x|10 vpmulld m,y,y
35 vpblendmw z,z,z{%k}|6 vpblendmd z,z,z{%k}|6 vblendmps z,z,z{%k}|2 vblendmps m,z,z{%k}|1 vpblendmb y,y,y{%k}|16 vpmovm2d k,z""".strip().replace("\n", "|").split("|")}
PAIRS = {"evexkv_ops.S", "evexkw_ops.S", "evexkp_ops.S", "evexlo_ops.S"}   # a run is held against another run, not a result
WIDTH = {"vpshufb": 8, "vpsadbw": 64, "vpmulhw": 16, "vpmullw": 16, "vpmulld": 32}
ROWS, OPS, BYTES, OLDER = [], [], {}, {}


# ── THE RULES, RIGHT AND WRONG ───────────────────────────────────────────────────────────────────────────────────────
def els(b, w):
    return [int.from_bytes(b[i:i + w // 8], "little") for i in range(0, len(b), w // 8)]


def out(v, w):
    return b"".join((x % (1 << w)).to_bytes(w // 8, "little") for x in v)


def signed(v, w):
    return v - (1 << w) if v >> (w - 1) else v


def shuffled(a, b, place=lambda c: c & 15, zero=lambda c: c >> 7):
    """VPSHUFB: each control byte takes a byte of its own lane of the first source, or zero"""
    return bytes(0 if zero(c) else a[i // 16 * 16 + place(c)] for i, c in enumerate(b))


def sad(a, b, f=lambda x, y: abs(x - y), g=lambda s: s, skip=None):
    return out([g(sum(f(a[q + i], b[q + i]) for i in range(8) if i != skip)) for q in range(0, len(a), 8)], 64)


def product(mn, x, y):
    w = WIDTH[mn]
    p = signed(x, w) * signed(y, w)
    return (p >> w if mn == "vpmulhw" else p) % (1 << w)


def right(mn, a, b):
    if mn == "vpshufb":
        return shuffled(a, b)
    if mn == "vpsadbw":
        return sad(a, b)
    return out([product(mn, x, y) for x, y in zip(els(a, WIDTH[mn]), els(b, WIDTH[mn]))], WIDTH[mn])


def wrong(mn):
    """{name: the wrong rule, of the two sources}"""
    r = {}
    if mn == "vpshufb":
        for p in range(16):
            r["place-%d-zero" % p] = lambda a, b, p=p: shuffled(a, b, zero=lambda c: c >> 7 or c & 15 == p)
            for t in range(16):
                if t != p:
                    r["place-%d-as-%d" % (p, t)] = lambda a, b, p=p, t=t: shuffled(a, b, lambda c: t if c & 15 == p else c & 15)
        for p in range(16):
            r["place-%d-not-zeroed" % p] = lambda a, b, p=p: shuffled(a, b, zero=lambda c: c >> 7 and c & 15 != p)
        for i in (4, 5, 6):
            r["zero-by-bit-%d" % i] = lambda a, b, i=i: shuffled(a, b, zero=lambda c: c >> 7 or c >> i & 1)
        r["never-zero"] = lambda a, b: shuffled(a, b, zero=lambda c: 0)
        r["three-bits"] = lambda a, b: shuffled(a, b, lambda c: c & 7)
        r["exchanged"] = lambda a, b: shuffled(b, a)
        return r
    if mn == "vpsadbw":
        for k in (8, 9, 10):
            r["sum-in-%d-bits" % k] = lambda a, b, k=k: sad(a, b, g=lambda s: s % (1 << k))
            r["sum-saturates-at-%d-bits" % k] = lambda a, b, k=k: sad(a, b, g=lambda s: min(s, (1 << k) - 1))
        for i in range(8):
            r["bit-%d-ignored" % i] = lambda a, b, i=i: sad(a, b, lambda x, y: abs((x & ~(1 << i)) - (y & ~(1 << i))))
            r["byte-%d-left-out" % i] = lambda a, b, i=i: sad(a, b, skip=i)
        r["signed-bytes"] = lambda a, b: sad(a, b, lambda x, y: abs(signed(x, 8) - signed(y, 8)))
        r["difference-in-8-bits"] = lambda a, b: sad(a, b, lambda x, y: abs(signed((x - y) % 256, 8)))
        r["complement-for-negative"] = lambda a, b: sad(a, b, lambda x, y: x - y if x >= y else y - x - 1)
        r["not-below-zero"] = lambda a, b: sad(a, b, lambda x, y: max(0, x - y))
        r["not-above-zero"] = lambda a, b: sad(a, b, lambda x, y: max(0, y - x))
        r["absolute-last"] = lambda a, b: sad(a, b, lambda x, y: x - y, abs)
        return r
    w, h = WIDTH[mn], WIDTH[mn] // 2

    def by(f):
        return lambda a, b: out([f(x, y) for x, y in zip(els(a, w), els(b, w))], w)
    for i in range(w):
        for s in (0, 1):
            for nm, g in (("ignored", lambda v, i=i: v & ~(1 << i)), ("held-at-1", lambda v, i=i: v | 1 << i)):
                r["bit-%d-of-%d-%s" % (i, s + 1, nm)] = by(lambda x, y, s=s, g=g: product(mn, g(x), y) if s == 0 else product(mn, x, g(y)))
    low = 1 << w - 1
    r["most-negative-1-one-short"] = by(lambda x, y: product(mn, x + (x == low), y))
    r["most-negative-2-one-short"] = by(lambda x, y: product(mn, x, y + (y == low)))
    if mn == "vpmulhw":
        r["complement-for-negative"] = by(lambda x, y: (lambda p: ~(p >> w) if (x ^ y) >> w - 1 else p >> w)(abs(signed(x, w) * signed(y, w))))
        r["unsigned"] = by(lambda x, y: x * y >> w)
        r["first-alone-signed"] = by(lambda x, y: signed(x, w) * y >> w)
        r["second-alone-signed"] = by(lambda x, y: x * signed(y, w) >> w)
        r["rounded"] = by(lambda x, y: signed(x, w) * signed(y, w) + (1 << w - 1) >> w)
        r["toward-zero"] = by(lambda x, y: (lambda p: p >> w if p >= 0 else -(-p >> w))(signed(x, w) * signed(y, w)))
        r["low-half"] = by(lambda x, y: x * y)
    else:
        lo = (1 << h) - 1
        r["high-half"] = by(lambda x, y: signed(x, w) * signed(y, w) >> w)
        r["saturates"] = by(lambda x, y: max(-(1 << w - 1), min((1 << w - 1) - 1, signed(x, w) * signed(y, w))))
        r["low-halves-alone"] = by(lambda x, y: (x & lo) * (y & lo))
        r["one-cross-product"] = by(lambda x, y: (x & lo) * (y & lo) + ((x >> h) * (y & lo) << h))
        r["the-other-cross-product"] = by(lambda x, y: (x & lo) * (y & lo) + ((y >> h) * (x & lo) << h))
    return r


def is_mask(mn):
    return mn not in WIDTH


def values_open(mn, pairs, only=None):
    """the wrong rules, each in one part of the result alone (a lane of 16 bytes, a sum of VPSADBW), that every one of the rows lets through"""
    rules, size, left = wrong(mn), 8 if mn == "vpsadbw" else 16, only
    for a, b in pairs:
        z, now = right(mn, a, b), []
        parts = range(0, len(a), size)
        for n in rules if left is None else dict.fromkeys(x[0] for x in left):
            v = rules[n](a, b)
            now += [(n, q) for q in parts if v[q:q + size] == z[q:q + size]]
        left = now if left is None else [x for x in left if x in set(now)]
    return left


def places_open(masks):
    """the wrong rules of a mask's places, and each place held at 0 or at 1, that every one of the masks (each a list of bits) lets through"""
    res = None
    for bits in masks:
        got = {n for n, v in KN.bit_faults(bits).items() if v == bits} | {"place-%d-held-at-%d" % (j, x) for j, x in enumerate(bits)}
        res = got if res is None else res & got
    return sorted(res)


def bits_of(m, n):
    return [m >> j & 1 for j in range(n)]


# ── THE OLDER ROWS ───────────────────────────────────────────────────────────────────────────────────────────────────
def older():
    """{form: [(file, function, the bytes, what the row asks: the two sources, or the mask's bits, the older record)]}"""
    if OLDER:
        return OLDER
    res = {f: [] for f in USED}
    AV.build()
    for r in AV.ROWS:
        o = r[1]
        f, nb = shape_of(o[7]), o[2] // 8
        if f in res:
            res[f].append(("evexa_ops.S", o[0], AV.BYTES[o[0]], (r[3][o[5]][:nb], r[3][o[6]][:nb] if o[3] == "r" else bytes(REF[MID + r[2]:][:nb])), o, bytes(r[5][0][o[4]][:nb])))
    BY.build()
    for r in BY.ROWS:
        o = r[1]
        f = shape_of(o[11])
        if f in res:
            res[f].append(("ksel_ops.S", o[0], BY.BYTES[o[0]], bits_of(r[3][o[9] or o[8]], o[4] // o[3]), o, None))
    OLDER.update(res)
    return OLDER


def passing(form, new=()):
    asks = [x[3] for x in older()[form]] + list(new)
    return places_open(asks) if is_mask(form[0]) else values_open(form[0], asks)


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def ops():
    for form in USED:
        _file, fn, code, _ask, o, _w = older()[form][0]
        if is_mask(form[0]):
            _fn, fam, mn, _w1, ln, d, a, b, ks, wm, z, text = o
            sh, k = "m" if fam == "blend" and b is None else "r", wm or ks
        else:
            _fn, mn, ln, sh, d, a, b, text = o
            fam, k, z = "bin", 0, 0
            b = b if sh == "r" else None
        OPS.append(DD.Op("ke_" + fn.split("_", 1)[1], "BY" if is_mask(mn) else "AV", mn, ln, sh, d, a, b, k, z, False, text, fam))
        BYTES[OPS[-1].fn] = code


def pair_with_sum(s, rnd):
    """eight pairs of bytes whose distances have the sum s, either one the larger"""
    d = [s // 8 + (i < s % 8) for i in range(8)]
    for _ in range(40):
        i, j = rnd.sample(range(8), 2)
        t = rnd.randint(0, min(d[i], 255 - d[j]))
        d[i], d[j] = d[i] - t, d[j] + t
    p = [(lo, lo + x) if rnd.getrandbits(1) else (lo + x, lo) for x in d for lo in [rnd.randint(0, 255 - x)]]
    return bytes(x for x, _ in p), bytes(y for _, y in p)


def shuffles(nb, rnd):
    """the two rows of a VPSHUFB: in each lane one order of the 16 places, bit 7 set at eight of them in the first row and at the others in the second"""
    a, b, two = b"", b"", b""
    for _ in range(0, nb, 16):
        order, zero = rnd.sample(range(16), 16), set(rnd.sample(range(16), 8))
        a += bytes(rnd.sample(range(1, 256), 16))
        b += bytes(c | rnd.getrandbits(3) << 4 | (c in zero) << 7 for c in order)
        two += bytes(c | rnd.getrandbits(3) << 4 | (c not in zero) << 7 for c in order[::-1])
    return [(a, b), (a[::-1], two)]


def operands(op, rnd):
    nb = op.ln // 8
    if op.mn == "vpsadbw":
        sums = [2040, 1024] + [rnd.randint(1025, 2039) for _ in range(nb // 8 - 2)]
        rnd.shuffle(sums)
        p = [pair_with_sum(s, rnd) for s in sums]
        return b"".join(x for x, _ in p), b"".join(y for _, y in p)
    w = WIDTH[op.mn]
    a, b = els(rnd.randbytes(nb), w), els(rnd.randbytes(nb), w)
    low, n = 1 << w - 1, 128 // w
    for q in range(0, len(a), n):                       # in each lane some elements at the edge
        for j, e in zip(rnd.sample(range(n), n // 4 + 1), rnd.sample([(low, low), (low, 2), (2, low), (0, low | 5), (low | 5, 0), (low, 1), (1, low)], n // 4 + 1)):
            a[q + j], b[q + j] = e
    return out(a, w), out(b, w)


def chosen(op):
    """what the rows of one form ask: pairs of sources; for a mask, the k register"""
    form, res = shape_of(op.asm), []
    if op.src == "BY":
        m = KN.mask(op.ln // next(x for x in BY.OPS if x[11] == op.asm)[3])
        return [m, m ^ M64]
    if op.mn == "vpshufb":
        return next(p for turn in range(500) for p in [shuffles(op.ln // 8, random.Random("set DE %s %d" % (op.fn, turn)))] if not passing(form, p))
    left = passing(form)
    while left and len(res) < 6:                        # each row the best of 60 draws for what is still open
        got = [operands(op, random.Random("set DE %s %d %d" % (op.fn, len(res), turn))) for turn in range(60)]
        n, i = min((len(values_open(op.mn, [p], left)), i) for i, p in enumerate(got))
        res.append(got[i])
        left = values_open(op.mn, [got[i]], left)
    return res


def sealed(op, seeds, ks, mem):
    """the destination by the older set's own textbook, which has another reading of the manual than `right`"""
    nb = op.ln // 8
    if op.src == "AV":
        a, b = seeds[op.a][:nb], mem[:nb] if op.b is None else seeds[op.b][:nb]
        return b"".join(AV.KIND[op.mn](a[i:i + 16], b[i:i + 16]) for i in range(0, nb, 16)) + bytes(64 - nb)
    o = next(x for x in BY.OPS if x[11] == op.asm)
    if op.b is None and op.fam == "blend":                                   # its textbook reads the older frame's memory: the operand is given as a register
        o, seeds = o[:7] + (99,) + o[8:], {**seeds, 99: mem}
    return bytes(BY.textbook(o, seeds, ks))


def derived(op, seeds, ks, mem):
    """the destination by the rules here"""
    nb = op.ln // 8
    if op.src == "AV":
        z = right(op.mn, seeds[op.a][:nb], mem[:nb] if op.b is None else seeds[op.b][:nb])
    else:
        w = next(x for x in BY.OPS if x[11] == op.asm)[3]
        n = op.ln // w
        on = bits_of(ks[op.k], n)
        a, b = ([0] * n, [M64 >> 64 - w] * n) if op.fam == "pmovm2" else (els(seeds[op.a][:nb], w), els(mem[:nb] if op.b is None else seeds[op.b][:nb], w))
        z = out([y if m else x for x, y, m in zip(a, b, on)], w)
    return z + bytes(64 - nb)


def ask_of(r):
    """what a row here asks, read back from what the header is written from"""
    op, nb = r[1], r[1].ln // 8
    if op.src == "AV":
        return r[3][op.a][:nb], r[6][:nb] if op.b is None else r[3][op.b][:nb]
    return bits_of(r[4][op.k], op.ln // next(x for x in BY.OPS if x[11] == op.asm)[3])


def build():
    """set CJ's row shape: (name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after))."""
    if not OPS:
        ops()
    ROWS.clear()
    for op in OPS:
        got, nb = chosen(op), op.ln // 8
        for i, ask in enumerate(got):
            rnd = random.Random("set DE %s %d frame" % (op.fn, i))
            seeds = {r: rnd.randbytes(64) for r in CY.REGS}
            ks, mem = [rnd.getrandbits(64) for _ in range(8)], rnd.randbytes(64)
            if op.src == "BY":
                ks[op.k] = ask
            else:
                seeds[op.a] = ask[0] + seeds[op.a][nb:]
                if op.b is None:
                    mem = ask[1] + mem[nb:]
                else:
                    seeds[op.b] = ask[1] + seeds[op.b][nb:]
            z = derived(op, seeds, ks, mem)
            if z != sealed(op, seeds, ks, mem):
                raise SystemExit("⛔ mk_evexke_rows: the two derivations disagree on %s" % op.fn)
            ROWS.append(("%s_%d" % (op.fn, i), op, 0, seeds, ks, 0 if len(ROWS) % 2 else 0x8d5, mem, ({**seeds, op.d: z}, ks)))
        if passing(shape_of(op.asm), [ask_of(r) for r in ROWS if r[1] is op]):
            raise SystemExit("⛔ mk_evexke_rows: %s: a wrong rule is left: %s" % (op.fn, passing(shape_of(op.asm), [ask_of(r) for r in ROWS if r[1] is op])[:8]))


def refuse_wrong(rows=None):
    """(questions asked, those that no row of the form, old or new, answers)"""
    n, bad = 0, []
    for op in OPS:
        form, new = shape_of(op.asm), [ask_of(r) for r in (ROWS if rows is None else rows) if r[1] is op]
        w = 0 if not new else new[0] and (len(KN.bit_faults(new[0])) + 2 * len(new[0]) if is_mask(op.mn) else len(wrong(op.mn)) * (op.ln // (64 if op.mn == "vpsadbw" else 128)))
        n += w
        bad += [(op.fn, f) for f in passing(form, new)]
    return n, bad


def asm():
    return CJ.asm_of("evexke", "set DE: one more row for each EVEX form of VPSHUFB, VPSADBW, the multiplies, the blends and VPMOVM2D that let a wrong rule through", OPS, BYTES)


def header(plant=False, plant_op=False):
    return CJ.header_of("evexke", "DE", OPS, BYTES, ROWS, ROWS[0][0], plant, plant_op)


# ── THE PINS, in set CY's shape ──────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-DE PINS BEGIN — GENERATED by hwprobe/mk_evexke_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DE PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKe.lean")


def lean_term(op, vk):
    if op.src == "AV":
        return CY.lean_term(op, vk, {})
    return ".ksel .k%d %s (%s)" % (op.k if op.fam == "blend" else 0, "true" if op.z else "false", BY.ksel_term(next(x for x in BY.OPS if x[11] == op.asm)))


def anchors_block():
    import mk_evexa_anchors as AA
    vk, ty = AA.vbin_kinds(), " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512"] * 2)
    lines = [BEGIN]
    for name, op, _off, seeds, ks, f, mem, want in ROWS:
        n = len(BYTES[op.fn]) // 2
        lines += ["", "set_option maxRecDepth 8000 in", "theorem %s_pin :" % name, "  ([  -- %s · %s · x86isa refuses it" % (name, op.asm),
                  "    (%s, 0x%03x, %s, %s, %s)" % (", ".join(AA.hx(seeds[r]) for r in CY.REGS), f, ", ".join("0x%016x" % v for v in ks), AA.hx(mem), AA.hx(want[0][op.d])),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s := kbPre z1 z2 z3 z17 z18 z19 f 0 { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                  "      kbAgreesZ (step ⟨%s, %d⟩ s) s %d (%s) 0 w) = true := by decide" % (lean_term(op, vk), n, n, AA.ZREG[op.d])]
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
    say(len({op.fn for op in OPS}) == len(OPS) == len(USED) and len({r[0] for r in ROWS}) == len(ROWS) and {r[1].fn for r in ROWS} == {op.fn for op in OPS},
        "%d functions and %d rows, every name its own" % (len(OPS), len(ROWS)))
    off = [op.fn for op in OPS if ((op.mn, op.ln, op.sh, op.d, op.a, op.b, op.k, op.z) != DD.parsed(op.asm)[:8] if op.fam != "pmovm2" else op.asm != "vpmovm2d %%k%d, %%zmm%d" % (op.k, op.d))]
    say(not off, "the registers that a row is made from are those of its instruction's text (not so: %s)" % (off or "none"))
    held = {f: {k: n for k, n in v.items() if k != "evexke_ops.S" and k not in PAIRS} for f, v in holders(set(USED)).items()}
    mine = {f: {k: len({x[1] for x in v if x[0] == k}) for k in {x[0] for x in v}} for f, v in older().items()}
    lost = [(f, held[f], mine[f]) for f in USED if not is_mask(f[0]) and held[f] != mine[f] or is_mask(f[0]) and {k: n for k, n in held[f].items()} != mine[f]]
    say(not lost, "of each function of these forms in a probe file a row was loaded, the sets of pairs left out: %d rows (not loaded: %s)" % (sum(map(len, older().values())), lost[:3] or "none"))
    res = [(f, x) for f, v in older().items() for x in v if x[5] is not None]
    say(all(right(f[0], *x[3]) == x[5] for f, x in res) and {f for f, _x in res} == {f for f in USED if not is_mask(f[0])}
        and len(res) == sum(r[1][0] in {x[1] for _f, x in res} for r in AV.ROWS), "each of the %d older rows of the first five instructions holds the result of the rule here" % len(res))
    gaps = {f: passing(f) for f in USED}
    say(all(gaps.values()), "without its row here each form lets a wrong rule through: %s" % ", ".join("%s %s %d" % (*f, len(g)) for f, g in gaps.items()))
    n, bad = refuse_wrong()
    say(not bad, "with it none does (%d asked, left: %s)" % (n, bad[:6] or "none"))
    lanes = [op.fn for op in OPS if op.mn == "vpshufb" for p in [[ask_of(r) for r in ROWS if r[1] is op]] for i in range(0, op.ln // 8, 16)
             if sorted((c & 15, c >> 7) for _a, b in p for c in b[i:i + 16]) != [(c, z) for c in range(16) for z in (0, 1)] or any(len(set(a[i:i + 16]) - {0}) < 16 for a, _b in p)]
    say(not lanes, "in each lane the rows of a VPSHUFB copy each of the 16 places once and zero it once, over 16 different bytes, none 0 (not so: %s)" % (lanes or "none"))
    sums = {r[1].fn: els(right("vpsadbw", *ask_of(r)), 64) for r in ROWS if r[1].mn == "vpsadbw"}
    say(sums and all({2040, 1024} <= set(v) and min(v) >= 1024 for v in sums.values()), "each VPSADBW has the sums 2040 and 1024 and none below")
    more = [r for r in ROWS if sum(x[1] is r[1] for x in ROWS) > 1]
    idle = [r[0] for r in more if not passing(shape_of(r[1].asm), [ask_of(x) for x in ROWS if x[1] is r[1] and x is not r])]
    say(more and not idle, "in a form with more than one row each is needed (%d rows asked; idle: %s)" % (len(more), idle or "none"))
    alike = [r[0] for r in ROWS if r[1].fam == "blend" for w in [next(x for x in BY.OPS if x[11] == r[1].asm)[3]] for nb in [r[1].ln // 8]
             if any(x == y for x, y in zip(els(r[3][r[1].a][:nb], w), els(r[6][:nb] if r[1].b is None else r[3][r[1].b][:nb], w)))]
    say(not alike, "no blend has an element that is the same in both sources (%s)" % (alike or "none"))
    still = [r[0] for r in ROWS for w in [WIDTH.get(r[1].mn, 32) if r[1].mn not in ("vpshufb", "vpblendmb") else 32] if any(x == y for x, y in zip(els(r[7][0][r[1].d], w), els(r[3][r[1].d], w)))]
    say(not still, "no element of the destination, or of its upper part, held the result before (not so: %s)" % (still or "none"))
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs[:3] or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    sp = os.path.join(HERE, "evexke_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexke_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexke_rows selftest" if ok else "⛔ mk_evexke_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--open" in argv:
        for f, n in USED.items():
            print("%d %s %s: %d older rows; passing: %s" % (n, *f, len(older()[f]), " ".join(x if isinstance(x, str) else "%s@byte-%d" % x for x in passing(f)) or "none"))
        return 0
    build()
    if "--asm" in argv:
        print(asm())
        return 0
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_evexke_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), ROWS[0][0], OPS[0].fn))
        return 0
    if "--refuse-wrong" in argv:
        n, bad = refuse_wrong()
        print("refuse-wrong: %d questions of a form and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
