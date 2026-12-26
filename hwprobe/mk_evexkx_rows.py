#!/usr/bin/env python3
"""hwprobe/mk_evexkx_rows.py — set DD (row 608): sharper rows for the MASKED and {1toN} EVEX forms of VPMIN, VPMAX, the sums and the averages
that the corpus uses and whose older rows let a wrong rule through, in set CE's frame (`evexkf_probe.c` built with `-DKF_ZOUT`). No new form.
Refereed by SILICON alone.

WHY. Set DB asked its list of wrong rules of the unmasked forms and left these out. Of the 37 forms that the corpus uses (`USED`) some let a
wrong VALUE through and some a wrong PLACE of the mask; `--open` prints each form's. The model has one function and one select for all of them,
so a wrong model is refused elsewhere already: these rows are for a processor, or an entry of the decoder, that is wrong for one form alone.

A WRONG RULE PASSES A FORM if in every row of the form it gives the right value in each element that the mask enables. AN OLDER ROW OF A PAIR
(`PAIRS`) holds no result: the masked run is held against the same processor's unmasked run, and it refuses a rule wrong in the masked form.

THE OPERANDS are set DB's (`mk_vexsildb_rows.minmax_lanes`, `sum_lanes`, `mk_evexkt_rows.own_lanes`), drawn until the ENABLED elements of the
form's own rows together refuse the whole list. VPMIN and VPMAX of doublewords have two rows, under a mask the second's inverted. With {1toN} the second
source is one value, so a row decides bit 0 in one order alone: the second row's value has the other bit 0, and the first source goes round it,
decided at each bit that no older row tells. Under a mask not every bit of a word or a doubleword is reached: `--bits` prints those left.

THE MASK is set DA's for that many elements (`mk_evexkn_rows.mask`), each refusing what one mask of that length can.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by `mk_evexkt_rows.rule` and `dest` here, and by set AV's textbook and set BW-L's select.

Usage: mk_evexkx_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --open | --bits | --anchors | --check | --selftest]"""
from collections import namedtuple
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
import mk_evexbcst_rows as BR  # noqa: E402
import mk_evexk_rows as BWL  # noqa: E402  set BW-L: masked rows with a result, and the select
import mk_evexkb_rows as CJ  # noqa: E402  the frame's assembly and header writers
import mk_evexkm_rows as CH  # noqa: E402
import mk_evexkn_rows as KN  # noqa: E402  the masks, and the wrong rules of their places
import mk_evexkp_rows as DA  # noqa: E402  pairs
import mk_evexks_rows as CX  # noqa: E402
import mk_evexkt_rows as KT  # noqa: E402  the rules of a value, right and wrong
import mk_evexkv_rows as CP  # noqa: E402  pairs
import mk_evexkw_rows as BWW  # noqa: E402  pairs
import mk_evexky_rows as CY  # noqa: E402
import mk_evexmd_rows as MD  # noqa: E402  VPMAXUD
import mk_vexsildb_rows as DB  # noqa: E402
from mk_evexmov_rows import MID, REF  # noqa: E402
from evexk_forms import holders, shape_of  # noqa: E402

M64 = (1 << 64) - 1
# the masked and {1toN} forms of set DB's instructions that the corpus uses, with their instances, as docs/EVIDENCE.tsv has them at 49dc8661
USED = {tuple(x.split(" ")[1:]): int(x.split(" ")[0]) for x in """
68 vpaddb y,y,y{%k}|56 vpsubb z,z,z{%k}|45 vpaddd m{1to16},z,z|24 vpaddb x,x,x{%k}|20 vpsubw z,z,z{%k}|16 vpmaxsw z,z,z{%k}{z}|9 vpsubd m{1to16},z,z
8 vpaddsb z,z,z{%k}|8 vpaddsb z,z,z{%k}{z}|8 vpmaxuw z,z,z{%k}|8 vpsubd z,z,z{%k}|8 vpsubsb z,z,z{%k}|8 vpsubsb z,z,z{%k}{z}|5 vpminud m{1to16},z,z
4 vpaddd m,z,z{%k}|4 vpaddd z,z,z{%k}|4 vpaddw z,z,z{%k}|4 vpminub z,z,z{%k}{z}|4 vpsubusw z,z,z{%k}|3 vpminub y,y,y{%k}{z}|3 vpsubw x,x,x{%k}
2 vpaddb y,y,y{%k}{z}|2 vpaddd m{1to8},y,y|2 vpaddw x,x,x{%k}|2 vpaddw z,z,z{%k}{z}|2 vpavgw y,y,y{%k}|2 vpavgw z,z,z{%k}{z}|2 vpmaxub y,y,y{%k}
2 vpmaxud m{1to16},z,z|2 vpminud z,z,z{%k}{z}|1 vpaddd m{1to16},z,z{%k}|1 vpaddq m{1to8},z,z|1 vpaddw x,x,x{%k}{z}|1 vpaddw y,y,y{%k}{z}
1 vpminsd m{1to16},z,z|1 vpminud y,y,y{%k}{z}|1 vpsubd m,z,z{%k}""".strip().replace("\n", "|").split("|")}
LEN = {"x": 128, "y": 256, "z": 512}
TEXT = re.compile(r"(?:\{evex\} )?(v\w+) (?:\(%rbx\)(\{1to(\d+)\})?|(?:0x)?[0-9a-f]+\(%rbx\)(\{1to\d+\})?|%([xyz])mm(\d+)), %([xyz])mm(\d+), %([xyz])mm(\d+)(?: \{%k(\d)\})?(?: ?(\{z\}))?")
Op = namedtuple("Op", "fn src mn ln sh d a b k z bc asm fam")       # sh r or m; b None from memory; k the write mask, 0 none; bc a broadcast
Row = namedtuple("Row", "a b on z old want")                        # an older row: its sources, the enabled elements, its destination before and after (None: a pair)
PAIRS = {"BW-W", "CP", "DA"}
ROWS, OPS, BYTES = [], [], {}
OLDER, LOADED = {}, {}      # {form: [(set, text, bytes, Row)]}, {form: {file: the functions of which a row was loaded}}


# ── EVERY ROW THE OLDER SETS HAVE FOR THESE FORMS ────────────────────────────────────────────────────────────────────
def parsed(asm):
    """(mnemonic, length, sh, d, a, b, k, z, broadcast) of one instruction's text"""
    m = TEXT.fullmatch(asm)
    if not m:
        raise SystemExit("⛔ mk_evexkx_rows: a text that is not read: %s" % asm)
    mn, bc, n, bc2, _l, b, _l2, a, ln, d, k, z = m.groups()
    ln = LEN[ln]
    if bc and int(n) != ln // KT.width(mn):
        raise SystemExit("⛔ mk_evexkx_rows: %s broadcasts to another count than its length has" % asm)
    return mn, ln, "m" if b is None else "r", int(d), int(a), None if b is None else int(b), int(k or 0), int(bool(z)), bool(bc or bc2)


def sources_of(mn, ln, a, b, bc, seeds, mem):
    """the two sources below the vector length, the second of `mem` where b is None"""
    nb, eb = ln // 8, KT.width(mn) // 8
    return bytes(seeds[a][:nb]), bytes(seeds[b][:nb]) if b is not None else bytes(mem[:eb]) * (nb // eb) if bc else bytes(mem[:nb])


def enabled(ln, mn, k, ks):
    n = ln // KT.width(mn)
    return [ks[k] >> j & 1 for j in range(n)] if k else [1] * n


def older():
    if OLDER:
        return OLDER
    res = {f: [] for f in USED}

    def add(st, fn, asm, code, seeds, ks, mem, want):
        if asm.replace("{evex} ", "").split(" ")[0] not in KT.MNS or shape_of(asm.replace("{evex} ", "")) not in res:
            return
        form = shape_of(asm.replace("{evex} ", ""))
        mn, ln, _sh, d, a, b, k, z, bc = parsed(asm)
        x, y = sources_of(mn, ln, a, b, bc, seeds, mem)
        res[form].append((st, asm, code, Row(x, y, enabled(ln, mn, k, ks), z, bytes(seeds[d]), None if want is None else bytes(want[d]))))
        LOADED.setdefault(form, {}).setdefault({"BW-L": "evexk", "BW-W": "evexkw", "CP": "evexkv", "DA": "evexkp", "BR": "evexbcst", "CX": "evexks", "CH": "evexkm", "CM": "evexmd"}[st] + "_ops.S", set()).add(fn)

    def at(off):
        return REF[MID + off:MID + off + 64]
    for m in (BWL, BWW, CP, DA, BR, CX, CH, MD):
        m.build()
    for _name, op, seeds, ks, _f, want in BWL.ROWS:
        add("BW-L", op[0], op[-1], BWL.BYTES[op[0]], seeds, ks, None, want[0])
    for st, m, code in (("BW-W", BWW, lambda op: BWW.BYTES[op[0]]), ("CP", CP, lambda op: CP.MASKED[op[0]]), ("DA", DA, lambda op: DA.MASKED[op[0]])):
        for op, seeds, ks, _f in m.ROWS:
            add(st, op[0], op[10], code(op), seeds, ks, at(0), None)
    for _name, op, off, seeds, _f, want in BR.ROWS:
        add("BR", op[0], op[-1], BR.BYTES[op[0]], seeds, None, at(off), want[0])
    for r in CX.ROWS:
        add("CX", r[1].fn, r[1].asm, CX.BYTES[r[1].fn], r[3], r[4], r[6], r[7][0])
    for _name, op, off, seeds, ks, _f, _mx, _pl, _fl, want in CH.ROWS:
        add("CH", op.fn, op.asm, None, seeds, ks, at(off), want[0])
    for r in MD.ROWS:
        add("CM", r[1].fn, r[1].asm, MD.BYTES[r[1].fn], r[3], r[4], r[6], r[7][0])
    OLDER.update(res)
    return OLDER


# ── THE QUESTIONS: what a set of rows of one form lets through ───────────────────────────────────────────────────────
def els(v, w):
    return [v[i:i + w // 8] for i in range(0, len(v), w // 8)]


def dest(mn, row, on=None):
    """The destination's 64 bytes: the rule in each enabled element; in another zero, or what stood there; zero above the length."""
    w = KT.width(mn)
    new, old = els(KT.rule(mn, row.a, row.b), w), els(row.old, w)
    return b"".join(v if o else bytes(w // 8) if row.z else old[j] for j, (v, o) in enumerate(zip(new, row.on if on is None else on))) + bytes(64 - len(row.a))


def values_open(mn, rows, names=None):
    """the wrong rules of a value (all, or `names`) that no row refuses in an enabled element"""
    w, left = KT.width(mn), []
    right = [els(KT.rule(mn, r.a, r.b), w) for r in rows]
    for f in KT.faults_of(mn) if names is None else names:
        if not any(o and x != y for r, v in zip(rows, right) for o, x, y in zip(r.on, v, els(KT.rule(mn, r.a, r.b, f), w))):
            left.append(f)
    return left


def places_open(mn, rows):
    """the wrong rules of the mask's places that leave the destination as it is in every row"""
    left = None
    for r in rows:
        right = dest(mn, r)
        same = {nm for nm, bits in KN.bit_faults(list(r.on)).items() if dest(mn, r, bits) == right}
        left = same if left is None else left & same
    return sorted(left or ())


def open_by_select(mn, rows):
    """(`values_open`, `places_open`) a second way: the whole destination by set BW-L's select, with the wrong value or under the wrong mask"""
    w, wrong, bad = KT.width(mn), {}, {}
    for r in rows:
        def sel(new, bits):
            return bytes(BWL.select(r.old, new + bytes(64 - len(new)), sum(b << j for j, b in enumerate(bits)), 8 * len(r.a), w, r.z))
        new = KT.rule(mn, r.a, r.b)
        right = sel(new, r.on)
        for f in KT.faults_of(mn):
            wrong[f] = wrong.get(f, False) or sel(KT.rule(mn, r.a, r.b, f), r.on) != right
        for f, bits in KN.bit_faults(list(r.on)).items():
            bad[f] = bad.get(f, False) or sel(new, bits) != right
    return [f for f, seen in wrong.items() if not seen], sorted(f for f, seen in bad.items() if not seen)


def is_masked(form):
    return "{%k}" in form[1]


def gap(form):
    rows = [x[3] for x in older()[form]]
    return values_open(form[0], rows), places_open(form[0], rows) if is_masked(form) else []


def told(mn, rows):
    """set DB's `bits_told` over the enabled elements alone; None for a sum or an average"""
    if mn[1:] not in DB.OPC or DB.kind(mn[1:])[0] != "minmax":
        return None
    w = KT.width(mn)
    pairs = [(x, y) for r in rows for o, x, y in zip(r.on, els(r.a, w), els(r.b, w)) if o]
    return DB.bits_told(mn[1:], [(b"".join(x for x, _y in pairs), b"".join(y for _x, y in pairs))]) if pairs else set()


# ── THE FORMS WITH ROWS HERE: each used form with a gap, by the first older function that has it ─────────────────────
def two_rows(mn):
    return mn[1:] in DB.OPC and DB.rows_of(mn[1:]) == 2


def ops():
    for form in USED:
        if not any(gap(form)):
            continue
        st, asm, code, _r = older()[form][0]
        mn, ln, sh, d, a, b, k, z, bc = parsed(asm)
        fn = "kx_" + "_".join([mn, {128: "x", 256: "y", 512: "z"}[ln], "b" if bc else sh, str(d), str(a)] + ([str(b)] if b is not None else []) + (["k%d" % k, "z" if z else "m"] if k else []))
        OPS.append(Op(fn, st, mn, ln, sh, d, a, b, k, z, bc, asm, ""))
        BYTES[fn] = code


# ── THE OPERANDS ─────────────────────────────────────────────────────────────────────────────────────────────────────
def round_value(op, k, first, rnd, want):
    """(first source, second) for a comparison with {1toN}: one value whose bit 0 is `first` in row 0 and the other in row 1; the first source is
    decided against it at a bit of `want` an element (at bit 0 in both rows), wrong for whoever does not read that bit; the others lie more than half the range away."""
    w, n = KT.width(op.mn), op.ln // KT.width(op.mn)
    sg = DB.kind(op.mn[1:])[2]
    v = rnd.getrandbits(w) & ~1 | (first ^ k)
    bits = [0] + [w - 1] * (not k and w - 1 not in want) + want[k::2]      # the top bit always: two that lie far apart do not ask it
    xs = []
    for q in bits[:n - 1]:
        low = (1 << q) - 1
        xs.append((v ^ 1 << q) & ~low | (low if (v >> q & 1) != (sg and q == w - 1) else 0))    # the smaller has ones below the bit, the larger zeros; at a sign the negative one is the smaller
    while len(xs) < n:
        flip, half = sg << w - 1, 1 << w - 1                           # in the order without sign
        at = v ^ flip
        xs.append((at + half + rnd.randint(1, half - 1 - at) if at < half else at - half - rnd.randint(1, at - half)) ^ flip)
    rnd.shuffle(xs)
    return CY.out(xs, w), v.to_bytes(w // 8, "little") * n


def lanes(op, k, rnd):
    """(first source, second) of row k by set DB's builders"""
    mn, w = op.mn, KT.width(op.mn)
    if mn[1:] not in DB.OPC:
        got = KT.own_lanes(mn, k, rnd)
    elif DB.kind(mn[1:])[0] == "minmax":
        got = DB.minmax_lanes(mn[1:], k, rnd)
    else:
        got = DB.sum_lanes(mn[1:], k, rnd)
    pairs = [p for lane in got for p in lane][:op.ln // w]
    return tuple(CY.out([p[i] for p in pairs], w) for i in (0, 1))


@functools.lru_cache(maxsize=None)
def wanted_bits(op):
    """for a comparison with {1toN}: the bits above 0 that no older row of the form tells"""
    was = told(op.mn, [x[3] for x in older()[shape_of(op.asm)]])
    return [q for q in range(1, KT.width(op.mn)) if q not in was]


def drawn(op, turn):
    """the rows of one form at one draw: [(seeds, k seeds, the 64 bytes at RBX, Row)]"""
    res, nb, w = [], op.ln // 8, KT.width(op.mn)
    for k in range(2 if two_rows(op.mn) else 1):
        rnd = random.Random("set DD %s_%d %d" % (op.fn, k, turn))
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in CY.REGS}
        ks = [rnd.getrandbits(64) for _ in range(8)]
        mem = bytes(rnd.getrandbits(8) for _ in range(64))
        if op.k:
            ks[op.k] = KN.mask(op.ln // w) ^ (M64 if k else 0)
        if op.bc:
            a, b = round_value(op, k, turn & 1, rnd, wanted_bits(op))
            mem = b[:w // 8] + mem[w // 8:]
        else:
            a, b = lanes(op, k, rnd)
            if op.b is None:
                mem = b + mem[nb:]
            else:
                seeds[op.b] = b + seeds[op.b][nb:]
        seeds[op.a] = a + seeds[op.a][nb:]
        res.append((seeds, ks, mem, Row(a, b, enabled(op.ln, op.mn, op.k, ks), op.z, seeds[op.d], None)))
    return res


def sealed(op, seeds, ks, mem):
    """The destination by the older textbooks: set AV's lane by lane (VPMAXUD: the first half's complement of PMINUD's), and set BW-L's select."""
    a, b = sources_of(op.mn, op.ln, op.a, op.b, op.bc, seeds, mem)
    new = DB.textbook("pmaxud", a, b) if op.mn == "vpmaxud" else b"".join(AV.KIND[op.mn](a[i:i + 16], b[i:i + 16]) for i in range(0, len(a), 16))
    new += bytes(64 - len(new))
    return bytes(BWL.select(seeds[op.d], new, ks[op.k], op.ln, KT.width(op.mn), op.z)) if op.k else new


def build():
    """set CJ's row shape: (name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after))."""
    if not OPS:
        ops()
    ROWS.clear()
    for op in OPS:
        for turn in range(500):
            got = drawn(op, turn)
            rows = [x[3] for x in got]
            if not values_open(op.mn, rows) and not (op.k and places_open(op.mn, rows)) and not (op.bc and set([0] + wanted_bits(op)) - told(op.mn, rows)):
                break
        else:
            raise SystemExit("⛔ mk_evexkx_rows: no draw of %s refuses every wrong rule: values %s, places %s" % (op.fn, values_open(op.mn, rows)[:6], places_open(op.mn, rows)[:6] if op.k else "-"))
        for k, (seeds, ks, mem, row) in enumerate(got):
            z = dest(op.mn, row)
            if z != sealed(op, seeds, ks, mem):
                raise SystemExit("⛔ mk_evexkx_rows: the two derivations disagree on %s_%d" % (op.fn, k))
            ROWS.append(("%s_%d" % (op.fn, k), op, 0, seeds, ks, 0 if len(ROWS) % 2 else 0x8d5, mem, ({**seeds, op.d: z}, ks)))


def row_of(r):
    """a row here in an older row's shape, read back from what the header is written from"""
    op = r[1]
    return Row(*sources_of(op.mn, op.ln, op.a, op.b, op.bc, r[3], r[6]), enabled(op.ln, op.mn, op.k, r[4]), op.z, r[3][op.d], r[7][0][op.d])


def refuse_wrong(without=None, only=None):
    """(questions asked, those that no row HERE of the form answers): the wrong rules of a value, and those of the mask's places; `without` one row, of the form `only`."""
    n, bad = 0, []
    for op in (OPS if only is None else [only]):
        rows = [row_of(r) for r in ROWS if r[1] is op and r[0] != without]
        n += len(KT.faults_of(op.mn)) + (len(KN.bit_faults([0] * (op.ln // KT.width(op.mn)))) if op.k else 0)
        bad += [(op.fn, f) for f in (values_open(op.mn, rows) + (places_open(op.mn, rows) if op.k else []) if rows else ["no row"])]
    return n, bad


def bits():
    """{function: (width, the bits that the older rows tell, those that these tell)} for each VPMIN and VPMAX here"""
    return {op.fn: (KT.width(op.mn), was, told(op.mn, [row_of(r) for r in ROWS if r[1] is op])) for op in OPS for was in [told(op.mn, [x[3] for x in older()[shape_of(op.asm)]])] if was is not None}


def asm():
    return CJ.asm_of("evexkx", "set DD: the masked and {1toN} EVEX forms of VPMIN, VPMAX, the sums and the averages that the corpus uses, each with a gap", OPS, BYTES)


def header(plant=False, plant_op=False):
    return CJ.header_of("evexkx", "DD", OPS, BYTES, ROWS, OPS[0].fn + "_0", plant, plant_op)


# ── THE PINS, in set CY's shape ──────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-DD PINS BEGIN — GENERATED by hwprobe/mk_evexkx_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DD PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKx.lean")


def lean_term(op, vk):
    import mk_evexa_anchors as AA
    v = "(.bin%s .%s %s (%s) (%s) %s)" % ("m" if op.b is None else "", vk[op.mn], AA.LEN[op.ln], AA.ZREG[op.d], AA.ZREG[op.a], "{ base := some .rbx }" if op.b is None else "(%s)" % AA.ZREG[op.b])
    return ".evexb " + v if op.bc else ".evexk .k%d %s %s" % (op.k, "true" if op.z else "false", v)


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
    say(len({op.fn for op in OPS}) == len(OPS) and len({r[0] for r in ROWS}) == len(ROWS) and {r[1].fn for r in ROWS} == {op.fn for op in OPS},
        "%d functions and %d rows, every name its own; two rows in %d forms" % (len(OPS), len(ROWS), sum(two_rows(op.mn) for op in OPS)))
    held = {f: {k: n for k, n in v.items() if k != "evexkx_ops.S"} for f, v in holders(set(USED)).items()}
    lost = [(f, held[f], got) for f in USED for got in [{k: len(v) for k, v in LOADED.get(f, {}).items()}] if held[f] != got]
    say(not lost, "of each function of the %d used forms in a probe file a row was loaded: %d functions, %d rows (not loaded: %s)" % (
        len(USED), sum(sum(v.values()) for v in held.values()), sum(map(len, older().values())), lost[:3] or "none"))
    res = [(f, x[3]) for f, v in older().items() for x in v if x[3].want is not None]
    say(all(dest(f[0], r) == r.want for f, r in res) and {x[0] for v in older().values() for x in v if x[3].want is None} == PAIRS,
        "each of the %d older rows that hold a result holds the rule's under the select; the others are the three sets of pairs" % len(res))
    was = {f: gap(f) for f in USED}
    second = {f: open_by_select(f[0], [x[3] for x in older()[f]]) for f in USED}
    say(all(list(g) == [second[f][0], second[f][1] if is_masked(f) else []] for f, g in was.items()) and {shape_of(op.asm) for op in OPS} == {f for f, g in was.items() if any(g)},
        "what the older rows let through is the same when the whole destination is asked by set BW-L's select, and the forms with rows here are those with a gap: %d let a wrong value through, %d a wrong place, %d either; %d have none" % (
            sum(1 for g in was.values() if g[0]), sum(1 for g in was.values() if g[1]), len(OPS), len(USED) - len(OPS)))
    n, bad = refuse_wrong()
    say(not bad, "the rows here alone refuse each wrong rule of each form's lists (%d asked, not refused: %s)" % (n, bad[:8] or "none"))
    blind, alike = [], 0                                                     # the two questions can answer "it passes": a rule is asked of the elements where it is right alone
    for r in ROWS:
        op, row = r[1], row_of(r)
        w, right = KT.width(op.mn), els(KT.rule(op.mn, row.a, row.b), KT.width(op.mn))
        for f in KT.faults_of(op.mn):
            same = [int(x == y) for x, y in zip(right, els(KT.rule(op.mn, row.a, row.b, f), w))]
            alike += all(same)
            if values_open(op.mn, [row._replace(on=same)], [f]) != [f] or not all(same) and values_open(op.mn, [row._replace(on=[1 - x for x in same])], [f]):
                blind.append((r[0], f))
        if op.k and len(places_open(op.mn, [row._replace(old=b"".join(right) + row.old[len(row.a):], z=0)])) != len(KN.bit_faults(row.on)):
            blind.append((r[0], "places"))
    say(not blind, "a wrong value passes where only its right elements are enabled, and is refused where only its wrong ones are (%d pairs of a row and a rule have none); each wrong place passes under a merge over a destination that held the result (not so: %s)" % (alike, blind[:4] or "none"))
    pairs = [r for r in ROWS if sum(x[1] is r[1] for x in ROWS) > 1]
    idle = [r[0] for r in pairs if not refuse_wrong(r[0], r[1])[1]]
    say(not idle, "in a form with more than one row each is needed: without it a wrong rule passes (%d rows asked; a form's only row is asked above; idle: %s)" % (len(pairs), idle or "none"))
    t = bits()
    say(all(0 in b for _w, _a, b in t.values()) and all(len(t[op.fn][1] | t[op.fn][2]) == 32 for op in OPS if op.bc),
        "bit 0 of each comparison is told here, and with {1toN} every bit by some row; the bits that no row tells, by form: %s" % (
        ", ".join("%s %d of %d" % (fn[3:], w - len(a | b), w) for fn, (w, a, b) in t.items())))
    say(all(r[7][0][r[1].d] != r[3][r[1].d] and any(r[7][0][r[1].d]) for r in ROWS), "an instruction that does nothing passes in no row")
    say(all(len(set(v)) == len(v) for op in OPS for v in [[x for x in (op.d, op.a, op.b) if x is not None]]) and all((op.k > 0) != op.bc for op in OPS), "no function names a vector register twice, and each has either a mask or {1toN}")
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    sp = os.path.join(HERE, "evexkx_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexkx_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexkx_rows selftest" if ok else "⛔ mk_evexkx_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--open" in argv:
        for f, n in USED.items():
            v, p = gap(f)
            print("%d %s %s: %d older rows; values that pass: %s; places: %s" % (n, *f, len(older()[f]), " ".join(v) or "none", " ".join(p) or "none"))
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
        print("mk_evexkx_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), OPS[0].fn + "_0", OPS[0].fn))
        return 0
    if "--bits" in argv:
        for fn, (w, was, new) in bits().items():
            print("%s: older rows tell %s; these tell %s; not told: %s" % (fn[3:], sorted(was), sorted(new), sorted(set(range(w)) - was - new) or "none"))
        return 0
    if "--refuse-wrong" in argv:
        n, bad = refuse_wrong()
        print("refuse-wrong: %d questions of a form and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
