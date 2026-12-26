#!/usr/bin/env python3
"""hwprobe/mk_vexsildf_rows.py — set DF (row 614): sharper rows for 16 VEX and legacy forms whose older rows let a wrong rule through: VPSHUFB and
VPMULLD at VEX.128, VEX.256 and legacy, VPMULHW and VPMULLW at VEX.256, in D361's frame (`vexsile_probe.c`, YMM1 = SRC1, YMM2 or [RBX] = SRC2,
YMM3 = DEST; at legacy the first source is DEST). No new form.

WHY. Set DE (`mk_evexke_rows.py`) asked the EVEX forms of VPSHUFB, VPSADBW and the three multiplies. Here its list of wrong rules, and more of them
for VPSHUFB (ten) and each multiply (eight; `more`: those a reader of this set named, and their neighbours), are put to the 30 VEX and legacy forms, each
lane of 16 bytes by itself (VPSADBW: each sum), and 16 let one through. The first seven doublewords of VPMULLD's sources are the same in every older VEX row, and at legacy the second source is;
no VEX.128 or legacy form of VPSHUFB zeroes each of the 16 places, nor does either lane at VEX.256; and the high lane of VPMULHW and VPMULLW never has the
most negative number in the second source. No wrong model was open: the older VEX and legacy rows of a multiply refuse the whole list together, and those of
VPSHUFB all but two rules (a control byte that should zero place 1, or place 11, and does not), which set AV's EVEX rows refuse. So these rows are for a
processor, or an entry of the decoder, that is wrong for one form alone.

THE ROWS, as many as a form needs beside its older ones, each needed. The multiplies: half of each lane's elements at an edge (the most negative number, the
largest, 0, 1, 2), the others drawn. VPSHUFB: each lane names each of the 16 places once and zeroes eight, bits 6 to 4 of the control taking each of their
values among those; where more than eight places are open, two rows, and the second zeroes what the first copies.

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by set DE's `right` (SDM Vol. 2B) and by set AV's own textbook. THE BYTES are written
from the SDM's prefix rule and asked of clang. The wrong rules of the FRAME are set CZ's: the upper half of YMM3, and the address of the operand.

Usage: mk_vexsildf_rows.py [--plant | --plant-op | --plant-hi | --asm | --summary | --refuse-wrong | --open | --anchors | --check | --selftest]"""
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
import mk_evexke_rows as DE  # noqa: E402  the wrong rules, derivation 1, the draws
import mk_evexky_rows as CY  # noqa: E402  block_check
import mk_vexsilcz_rows as CZ  # noqa: E402  the frame's writers

M128, MX = (1 << 128) - 1, 0x1f80
OPC = {"pshufb": ("38", "00"), "pmulld": ("38", "40"), "pmulhw": ("", "e5"), "pmullw": ("", "d5"), "psadbw": ("", "f6")}   # (the map after 0F, the opcode)
FORMS = [(leg, mn, ln, sh) for leg in (False, True) for mn in OPC for ln in ((128,) if leg else (128, 256)) for sh in "rm"]   # the model's
ROWS, OPS, OLDER, RULES = [], [], {}, {}
DRAWS = 200
PLANT_ROW = "vpshufb256_r_df0"        # --plant: bit 128 of its expectation
PLANT_HI = "vpshufb128_r_df0"         # --plant-hi: its expectation keeps YMM3's upper half


# ── THE OLDER ROWS ───────────────────────────────────────────────────────────────────────────────────────────────────
def older():
    """{(legacy, mnemonic without its v, length, shape): [(the first source's bytes, the second's, the result's)]}, every older silicon row"""
    if OLDER:
        return OLDER
    import mk_aes_rows as A
    import mk_shuf_rows as H
    import mk_simda_rows as SA
    import mk_vexsile_rows as VE
    import mk_vexsilg_rows as VG
    import mk_vexsilj_rows as VJ
    import mk_vexsilu_rows as VU
    res = {f: [] for f in FORMS}

    def add(leg, mn, ln, sh, *vals):
        res[(leg, mn, ln, sh)].append(tuple(((v if isinstance(v, int) else CZ.num(v)) & (1 << ln) - 1).to_bytes(ln // 8, "little") for v in vals))
    for m in (VJ, H, A, VE, VU, VG):
        m.build()
    for r in VJ.ROWS:
        if r[2] == "mulld":
            add(r[3] == "L", "pmulld", 256 if r[3] == "Y" else 128, r[4], *VJ.operands(r[2], r[3], r[4], r[5], r[6], r[7], r[10], r[11]), r[12])
    shape = {o[0]: o[3][1] for o in H.OPS if o[2] == "pshufb"}
    for r in H.ROWS:
        if r[1] in shape:
            add(True, "pshufb", 128, shape[r[1]], r[2], r[3], r[6])
    for r in A.ROWS:
        if r[2] == "vpshufb":
            add(False, "pshufb", 128, "r", r[4], r[5], r[9])
    for r in VE.ROWS:
        if r[2] == "vpshufb_m":
            add(False, "pshufb", 128, "m", r[4], r[11] >> 8 * r[12], r[13])
    for r in VU.ROWS:
        if r[2] == "vpshufb":
            add(False, "pshufb", 256, r[4], r[6], r[7] if r[4] == "r" else r[11] >> 8 * r[12], r[13])
    for r in VG.ROWS:
        if r[2] in OPC:
            add(False, r[2], r[3], r[4], r[5], VG.src2(r[3], r[4], r[6], r[10], r[11]), r[12])
    for st in "abcdef":
        SA.select(st)
        SA.build()
        for r in SA.ROWS:
            if r[2] in OPC:
                add(True, r[2], 128, "r" if r[1].endswith("_xx") else "m", r[3], r[4], r[6])
    OLDER.update(res)
    return OLDER


def more(mn):
    """{name: the wrong rule, of the two sources}: those that a reader of this set named outside set DE's list, and their neighbours"""
    if mn == "pshufb":
        r = {"bit-7-ignored-where-bits-6-to-4-are-%d" % k: lambda a, b, k=k: DE.shuffled(a, b, zero=lambda c: c >> 7 and c >> 4 & 7 != k) for k in range(8)}
        for v in (0x80, 0xff):
            r["control-%02X-not-zeroed" % v] = lambda a, b, v=v: DE.shuffled(a, b, zero=lambda c: c >> 7 and c != v)
        return r
    if mn == "psadbw":
        return {}
    w, v = DE.WIDTH["v" + mn], "v" + mn
    low, top, ones = 1 << w - 1, (1 << w - 1) - 1, (1 << w) - 1

    def s(x):
        return DE.signed(x, w)

    def by(f):
        return lambda a, b: DE.out([f(x, y) for x, y in zip(DE.els(a, w), DE.els(b, w))], w)
    r = {"1-as-magnitude": by(lambda x, y: DE.product(v, abs(s(x)) & ones, y)), "2-as-magnitude": by(lambda x, y: DE.product(v, x, abs(s(y)) & ones)),
         "both-as-magnitudes": by(lambda x, y: DE.product(v, abs(s(x)) & ones, abs(s(y)) & ones)),
         "most-negative-squared-wrong": by(lambda x, y: DE.product(v, x, y) ^ (x == y == low)),
         "largest-1-one-short": by(lambda x, y: DE.product(v, x - (x == top), y)), "largest-2-one-short": by(lambda x, y: DE.product(v, x, y - (y == top)))}
    if mn == "pmulhw":
        r["complement-where-1-alone-is-negative"] = by(lambda x, y: ~(abs(s(x) * s(y)) >> w) if x > top >= y else DE.product(v, x, y))
        r["complement-where-2-alone-is-negative"] = by(lambda x, y: ~(abs(s(x) * s(y)) >> w) if y > top >= x else DE.product(v, x, y))
    else:
        r["saturates-below"] = by(lambda x, y: max(-low, s(x) * s(y)))
        r["saturates-above"] = by(lambda x, y: min(top, s(x) * s(y)))
    return r


def rules(mn):
    """set DE's list and `more`, each instruction's once"""
    if mn not in RULES:
        RULES[mn] = {**DE.wrong("v" + mn), **more(mn)}
    return RULES[mn]


def still_open(mn, pairs, left=None):
    """of `left` (first: every rule in every part), what each of the pairs of sources lets through: [(the wrong rule, the part's first byte)]"""
    size = 8 if mn == "psadbw" else 16
    if left is None:
        left = [(n, q) for n in rules(mn) for q in range(0, len(pairs[0][0]), size)]
    for a, b in pairs:
        z = DE.right("v" + mn, a, b)
        v = {n: rules(mn)[n](a, b) for n in dict.fromkeys(x[0] for x in left)}
        left = [(n, q) for n, q in left if v[n][q:q + size] == z[q:q + size]]
    return left


def passing(form, new=()):
    """[(the wrong rule, the lane's first byte)] that no row of the form refuses, the `new` pairs of sources beside the older rows"""
    return still_open(form[1], [r[:2] for r in older()[form]] + list(new))


# ── THE FORMS AND THEIR ROWS ─────────────────────────────────────────────────────────────────────────────────────────
def enc(leg, mn, ln, sh):
    """66 0F [38] op at legacy; VEX.66.0F as C5 and VEX.66.0F38.W0 as C4 E2, vvvv̄ = 1110, L in bit 2; ModRM reg 3 with rm 2 or [RBX]."""
    mp, opc = OPC[mn]
    rm = "da" if sh == "r" else "1b"
    if leg:
        return "660f" + mp + opc + rm
    lo = 0x71 | (4 if ln == 256 else 0)
    return ("c4e2%02x" % lo if mp else "c5%02x" % (0x80 | lo)) + opc + rm


def op_of(leg, mn, ln, sh):
    """(function, legacy, mnemonic without its v, length, shape, bytes, asm text) of a form"""
    v, r = "" if leg else "v", "%xmm" if ln == 128 else "%ymm"
    b = "(%rbx)" if sh == "m" else r + "2"
    return "df_%s%s%d_%s" % (v, mn, ln, sh), leg, mn, ln, sh, enc(leg, mn, ln, sh), "%s %s, %%xmm3" % (mn, b) if leg else "v%s %s, %s1, %s3" % (mn, b, r, r)


def shuffle(zeros, rnd):
    """one VPSHUFB: in each lane one order of the 16 places over 16 different bytes, bit 7 set at the eight places of `zeros[lane]`; bits 6 to 4 take each
    of their eight values once at those and once at the eight others; a zeroed place 15 stands as FF and a zeroed place 0 as 80"""
    a, b = b"", b""
    for zero in zeros:
        bits = {}
        for part in (zero, set(range(16)) - zero):
            fixed = {p: v for p, v in ((0, 0), (15, 7)) if p in part and part is zero}
            free = [v for v in range(8) if v not in fixed.values()]
            bits.update(fixed)
            bits.update(zip([p for p in sorted(part) if p not in fixed], rnd.sample(free, len(free))))
        a += bytes(rnd.sample(range(1, 256), 16))
        b += bytes(p | bits[p] << 4 | (p in zero) << 7 for p in rnd.sample(range(16), 16))
    return a, b


def product_row(mn, ln, rnd):
    """the two sources of a multiply: in each lane half of the elements at an edge, the others drawn"""
    w = DE.WIDTH["v" + mn]
    low, top, n = 1 << w - 1, (1 << w - 1) - 1, 128 // w
    a, b = DE.els(rnd.randbytes(ln // 8), w), DE.els(rnd.randbytes(ln // 8), w)
    edge = [(low, low), (low, 2), (2, low), (low, 1), (1, low), (0, low | 5), (low | 5, 0), (top, None), (None, top)]
    for q in range(0, len(a), n):
        for j, (x, y) in zip(rnd.sample(range(n), n // 2), rnd.sample(edge, n // 2)):
            a[q + j], b[q + j] = a[q + j] | 1 if x is None else x, b[q + j] | 1 if y is None else y
    return DE.out(a, w), DE.out(b, w)


def chosen(op):
    """the pairs of sources of a form's rows"""
    fn, _leg, mn, ln, _sh = op[:5]
    form, left, res = op[1:5], passing(op[1:5]), []
    if mn == "pshufb":
        need = [{int(n.split("-")[1]) for n, q in left if q == at and n.endswith("-not-zeroed") and n.startswith("place")} | {15} for at in range(0, ln // 8, 16)]
        for turn in range(500):
            rnd = random.Random("set DF %s %d" % (fn, turn))
            if max(map(len, need)) > 8:                     # two rows: what the first zeroes the second copies
                zeros = [set(rnd.sample(range(16), 8)) for _ in need]
                pairs = [shuffle(zeros, rnd), shuffle([set(range(16)) - z for z in zeros], rnd)]
            else:
                pairs = [shuffle([z | set(rnd.sample(sorted(set(range(16)) - z), 8 - len(z))) for z in need], rnd)]
            if not still_open(mn, pairs, left):
                return pairs
        raise SystemExit("⛔ mk_vexsildf_rows: no draw of %s will do" % fn)
    while left and len(res) < 6:                        # each row the best of DRAWS for what is still open
        got = [product_row(mn, ln, random.Random("set DF %s %d %d" % (fn, len(res), turn))) for turn in range(DRAWS)]
        n, i = min((len(still_open(mn, [p], left)), i) for i, p in enumerate(got))
        res.append(got[i])
        left = still_open(mn, [got[i]], left)
    return res


def textbook(mn, a, b):
    """set AV's textbook, lane by lane"""
    return b"".join(AV.KIND["v" + mn](a[i:i + 16], b[i:i + 16]) for i in range(0, len(a), 16))


def want(op, a, b, y3, fault=None):
    """YMM3 after the instruction, by derivation 1; `fault` is one of set CZ's FRAME."""
    lo, keep = CZ.num(DE.right("v" + op[2], a, b)), op[1]
    if fault:
        keep = fault == "upper-half-kept"
    return lo | (y3 >> 128 << 128) if keep and op[3] == 128 else lo


def build():
    """(name, function, op, y1, y2, y3, flags, RAX, the buffer, the offset, YMM3 after, the first source's bytes, the second's)."""
    if not OPS:
        OPS.extend(op_of(*f) for f in FORMS if passing(f))
    ROWS.clear()
    for op in OPS:
        fn, leg, mn, ln, sh = op[:5]
        nb, off = ln // 8, CZ.OFF["legacy" if leg else "vex"] if sh == "m" else 0
        for k, (a, b) in enumerate(chosen(op)):
            name = "%s_df%d" % (fn[3:], k)
            rnd = random.Random("set DF x_" + name)
            y1, y2, y3 = (rnd.getrandbits(256) | 1 | 1 << 128 for _ in range(3))
            rax, mem = rnd.getrandbits(64) | 1 << 63, rnd.getrandbits(512)
            if leg:
                y3 = (y3 >> 128 << 128) | CZ.num(a)
            else:
                y1 = CZ.num(a) | (y1 >> 8 * nb << 8 * nb)
            if sh == "m":
                mem = (mem & ~(((1 << 8 * nb) - 1) << 8 * off)) | CZ.num(b) << 8 * off
            else:
                y2 = CZ.num(b) | (y2 >> 8 * nb << 8 * nb)
            w3 = want(op, a, b, y3)
            if w3 != CZ.num(textbook(mn, a, b) + (y3.to_bytes(32, "little")[16:] if leg else b"")):
                raise SystemExit("⛔ mk_vexsildf_rows: the two derivations disagree on %s" % name)
            ROWS.append((name, fn, op, y1, y2, y3, 0x8d5 if len(ROWS) % 2 else 0, rax, mem, off, w3, a, b))


def refuse_wrong():
    """(questions asked, those that no row of the form answers, the frame's questions): the list, in each lane by itself, over old and new rows; and the
    wrong rules of the frame, over the new rows alone."""
    n, bad, framed = 0, [], []
    for op in OPS:
        leg, mn, ln, sh = op[1:5]
        rows, frame = [r for r in ROWS if r[2] is op], "legacy" if leg else "vex"
        ask = [(f, [want(op, r[11], r[12], r[5], f) for r in rows]) for f in (CZ.FRAME[frame] if ln == 128 else ())]
        off = CZ.OFF[frame]
        for o in sorted({off & ~15, off & ~31} - {off}) if sh == "m" else ():   # the operand read from the start of its line of 16 or of 32 bytes
            ask.append(("read at %d" % o, [want(op, r[11], (r[8] >> 8 * o & (1 << ln) - 1).to_bytes(ln // 8, "little"), r[5]) for r in rows]))
        n += len(rules(mn)) * (ln // (64 if mn == "psadbw" else 128)) + len(ask)
        framed += [(op[0], f) for f, _ in ask]
        bad += [(op[0],) + x for x in passing(op[1:5], [r[11:13] for r in rows])] + [(op[0], f) for f, got in ask if got == [r[10] for r in rows]]
    return n, bad, framed


# ── WHAT IS WRITTEN ──────────────────────────────────────────────────────────────────────────────────────────────────
ASM_HEAD = r"""/* hwprobe/vexsildf_ops.S — set DF: VPSHUFB and VPMULLD at VEX.128, VEX.256 and legacy, VPMULHW and VPMULLW at VEX.256, one function per form
   of the model whose older rows let a wrong rule through, in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so
   `vexsile_probe.c` runs them against `vexsildf_rows.h`. GENERATED by `mk_vexsildf_rows.py --asm`; its selftest refuses a committed copy
   that differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */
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
    res = ["/* GENERATED by hwprobe/mk_vexsildf_rows.py%s. Do not edit. */" % (" --plant" * plant + " --plant-op" * plant_op + " --plant-hi" * plant_hi)]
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


BEGIN = "-- ⟦SET-DF PINS BEGIN — GENERATED by hwprobe/mk_vexsildf_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-DF PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsVexSilDf.lean")


def lean_term(op, vk):
    """set CZ's writer; the model has PSHUFB at legacy under a constructor of its own, and halts on `.vbin .shufb`"""
    if op[1] and op[2] == "pshufb":
        return ".vshufbm .x3 { base := some .rbx }" if op[4] == "m" else ".vshufb .x3 .x2"
    return CZ.lean_term(op, vk)


def anchors_block():
    import mk_evexa_anchors as AA
    vk = AA.vbin_kinds()                                          # {mnemonic with its v: the model's kind}, read from X86/Syntax.lean
    ty = " × ".join(["BitVec 256"] * 3 + ["BitVec 64", "BitVec 64", "List (Nat × BitVec 64)", "BitVec 64", "BitVec 256"])
    lines = [BEGIN]
    for name, _fn, op, y1, y2, y3, f, rax, mem, off, w3, _a, _b in ROWS:
        n, nb = len(op[5]) // 2, op[3] // 8
        span = range(off // 8, (off + nb - 1) // 8 + 1) if op[4] == "m" else ()   # the operand's qwords: all that the form reads
        qs = "[%s]" % ", ".join("(%d, 0x%016x)" % (j, mem >> 64 * j & CZ.M64) for j in span)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem df_%s_pin :" % name, "  ([  -- %s · %s" % (name, op[6]),
                  "    (0x%064x, 0x%064x, 0x%064x, 0x%03x, 0x%016x, %s, 0x%02x, 0x%064x)" % (y1, y2, y3, f, rax, qs, off, w3),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (y1, y2, y3, f, rax, mem, off, w3) =>",
                  "      let s := czPre y1 y2 y3 f rax mem off",
                  "      czAgrees (step ⟨%s, %d⟩ s) s %d w3) = true := by decide" % (lean_term(op, vk), n, n)]
    return lines + ["", END]


def anchors_check():
    return CY.block_check(ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    import csv
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    say(len({op[0] for op in OPS}) == len(OPS) and len({r[0] for r in ROWS}) == len(ROWS) and {r[1] for r in ROWS} == {op[0] for op in OPS},
        "%d functions and %d rows, every name its own" % (len(OPS), len(ROWS)))
    # the count of older rows, asked of another file: docs/EVIDENCE.tsv's, less this set's own once it is read there
    evid = {}
    for r in csv.DictReader((l for l in open(os.path.join(ROOT, "docs", "EVIDENCE.tsv"), encoding="utf-8") if not l.startswith("#")), delimiter="\t"):
        if r["encoding"] == "VEX or legacy":
            evid[(r["mnemonic"], r["operands"])] = (int(r["rows"].strip("+")), r["sets"].split())
    off = []
    for f in FORMS:
        r = "x" if f[2] == 128 else "y"
        n, sets = evid[("" if f[0] else "v") + f[1], ",".join(["m" if f[3] == "m" else r] + [r] * (1 if f[0] else 2))]
        mine = sum(x[2][1:5] == f for x in ROWS) if "vexsildf" in sets else 0
        if n - mine != len(older()[f]):
            off.append((f, n, mine, len(older()[f])))
    say(not off, "every one of the model's %d forms has as many older rows here as docs/EVIDENCE.tsv counts, %d together (not so: %s)" % (len(FORMS), sum(map(len, older().values())), off or "none"))
    wrong = [f for f, v in older().items() if any(not DE.right("v" + f[1], a, b) == textbook(f[1], a, b) == w for a, b, w in v)]
    say(not wrong, "both derivations give the result that each older row holds (not so: %s)" % (wrong or "none"))
    # which forms have a gap, a second way: each rule against the result that the older row itself holds, no question dropped on the way
    gap, size = {}, {f: 8 if f[1] == "psadbw" else 16 for f in FORMS}
    for f in FORMS:
        gap[f] = sum(all(g(a, b)[q:q + size[f]] == w[q:q + size[f]] for a, b, w in older()[f]) for g in rules(f[1]).values() for q in range(0, f[2] // 8, size[f]))
    say([f for f in FORMS if gap[f]] == [op[1:5] for op in OPS] and all(gap[f] == len(passing(f)) for f in FORMS),
        "the forms with rows are the forms with a gap, asked two ways: %s" % ", ".join("%s %d" % (op[0][3:], gap[op[1:5]]) for op in OPS))
    n, bad, framed = refuse_wrong()
    want_f = {(op[0], "read at 0") for op in OPS if "(%rbx)" in op[6]} | {(op[0], f) for op in OPS if "%ymm" not in op[6] for f in CZ.FRAME["vex" if op[6][0] == "v" else "legacy"]}
    say(set(framed) == want_f and len(framed) == len(want_f) and any(f != "read at 0" for _, f in framed),
        "the frame's questions: the operand's address at each memory form, the upper half of YMM3 at each form of 128 bits, %d" % len(framed))
    say(not bad, "with its rows here no form lets a wrong rule through, of the list in each lane or of the frame (%d asked, not refused: %s)" % (n, bad[:6] or "none"))
    idle = [r[0] for r in ROWS if not passing(r[2][1:5], [x[11:13] for x in ROWS if x[2] is r[2] and x is not r])]
    say(not idle, "each row is needed: without it a wrong rule of the list passes in some lane (idle: %s)" % (idle or "none"))
    lanes = [r[0] for r in ROWS if r[2][2] == "pshufb" for i in range(0, len(r[11]), 16)
             if sorted(c & 15 for c in r[12][i:i + 16]) != list(range(16)) or len(set(r[11][i:i + 16]) - {0}) < 16 or 0x8f in r[12][i:i + 16]
             or any(sorted(c >> 4 & 7 for c in r[12][i:i + 16] if c >> 7 == z) != list(range(8)) for z in (0, 1))]
    say(not lanes, "in each lane of a VPSHUFB each of the 16 places is named once over 16 different bytes, none 0; eight are zeroed, and there and at the others bits 6 to 4 take each value once (not so: %s)" % (lanes or "none"))
    mask = {r[0]: (1 << r[2][3]) - 1 for r in ROWS}
    lost = [r[0] for r in ROWS if CZ.num(r[11]) != (r[5] if r[2][1] else r[3]) & mask[r[0]] or CZ.num(r[12]) != (r[8] >> 8 * r[9] if r[2][4] == "m" else r[4]) & mask[r[0]]]
    say(not lost, "the two sources stand in the registers and the buffer that the header is written from (not so: %s)" % (lost or "none"))
    # the header's own text, read as the probe's compiler reads it: the result again from what stands where the instruction reads
    said, amiss = [x for x in header().split("\n") if x.startswith('  {"') and "0x%04x}," % MX in x], []
    for line, r in zip(said, ROWS):
        g = re.fullmatch(r'  \{"(\w+)", (\w+), \{(.*?)\}, \{(.*?)\}, \{(.*?)\}, 0x\w+, 0x\w+, 0x\w+, \{(.*?)\}, (\d+), \{(.*?)\}, 0x\w+, 0x\w+\},', line)
        y1, y2, y3, mem, w3 = (sum(int(x.strip().rstrip("ULL"), 16) << 64 * i for i, x in enumerate(g[k].split(","))) for k in (3, 4, 5, 6, 8)) if g else (0,) * 5
        op, nb = r[2], r[2][3] // 8
        a = (y3 if "%xmm3" in op[6] and op[6][0] != "v" else y1).to_bytes(32, "little")[:nb]
        b = mem.to_bytes(64, "little")[int(g[7]):][:nb] if g and "(%rbx)" in op[6] else y2.to_bytes(32, "little")[:nb]
        if not g or (g[1], g[2]) != r[:2] or len(b) != nb or textbook(op[2], a, b) + (y3.to_bytes(32, "little")[16:] if op[6][0] != "v" else bytes(32 - nb)) != w3.to_bytes(32, "little"):
            amiss.append(r[0])
    say(len(said) == len(ROWS) and not amiss, "the header's text, read back: each row's result follows from the registers and the buffer that it gives (not so: %s)" % (amiss or "none"))
    still = [r[0] for r in ROWS if r[10] == r[5] or r[10] & M128 == r[5] & M128 or r[2][3] == 256 and r[10] >> 128 == r[5] >> 128]
    say(not still, "an instruction that does nothing passes in no row, and in neither half of a YMM (%s)" % (still or "none"))
    say(all((r[10] >> 128 == r[5] >> 128) if r[2][1] else (r[2][3] == 256) == bool(r[10] >> 128) for r in ROWS), "YMM3's upper half: kept at legacy, zero at VEX.128, a result at VEX.256")
    say([r[2][1:4:2] for r in ROWS if r[0] == PLANT_HI] == [(False, 128)], "--plant-hi's row is one whose upper half must be zero")
    say(all(r[9] % 16 == 0 if r[2][1] else r[9] % 2 for r in ROWS if r[2][4] == "m") and all(r[9] + r[2][3] // 8 <= 64 for r in ROWS),
        "a legacy memory operand is aligned and a VEX one is not, each within the buffer")
    every = [op_of(*f) for f in FORMS]
    got = OA.encode_forms([op[6] for op in every])
    diffs = [(op[0], op[5], got.get(op[6])) for op in every if got.get(op[6]) != op[5]]
    say(not diffs, "clang gives the declared bytes for all %d forms, those without a row too (%s)" % (len(every), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw, who in (("plant", PLANT_ROW), ("plant_op", OPS[0][0]), ("plant_hi", PLANT_HI)):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and '"%s"' % who in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), who))
    sp = os.path.join(HERE, "vexsildf_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm(), "the committed vexsildf_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_vexsildf_rows selftest" if ok else "⛔ mk_vexsildf_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--open" in argv:
        for f in FORMS:
            left = passing(f)
            print("%s%s %d %s: %d older rows; passing: %s" % ("" if f[0] else "v", f[1], f[2], f[3], len(older()[f]), " ".join("%s@byte-%d" % x for x in left) or "none"))
        return 0
    build()
    if "--asm" in argv:
        sys.stdout.write(asm())
        return 0
    if "--anchors" in argv:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in argv:
        ok, msg = anchors_check()
        print("mk_vexsildf_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s plant-hi %s" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0][0], PLANT_HI))
        return 0
    if "--refuse-wrong" in argv:
        n, bad, _ = refuse_wrong()
        print("refuse-wrong: %d questions of a form and a wrong rule, not refused: %s" % (n, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv, "--plant-hi" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
