#!/usr/bin/env python3
"""hwprobe/mk_evexkg_rows.py — D771 set CW (row 544): EVEX forms that had ONE row, asked again where that row can not tell a wrong rule from the right one. Refereed by SILICON alone
(x86isa refuses every EVEX encoding, D481 §1).

WHY. Sets AV (packed integers), AW (shifts) and BX (compares into a mask) ask many forms at .128 and .256 with one state. The one immediate shift of `vpsrad i,y,y` has a count of 5, so a count of 32
or more was asked at .512 alone; no sum of `vpmaddubsw x,x,x` saturates; of `vpcmpltub y,y,k` no element is one lower than its partner. The model has one rule for all lengths, and a processor need not.

WHICH FORMS: found, never listed. For each form with one row in its set, its RIVALS are the wrong models of that set, the faults of `FAULTS` below, and every other instruction of the set with the same
operands. A rival that gives the row's answer is a gap, unless it is the same function (`vandps` and `vandpd`: it gives the same answer on all of `TWIN` states too). A form with a gap is in this set.

THE ROWS. States are drawn with elements at the edges (equal, one apart, the sign bit, one half equal), and the one that tells the most rivals apart is taken until no gap is left; `build` refuses a gap
that stays. An immediate shift has a function of its own, whose count is the element's width (16 for the byte shifts). A compare under a write mask is asked too that each bit of the mask counts.

EVERY ROW IS DERIVED TWICE and `build` refuses a row the two disagree on: THE TEXTBOOK below, on integers (a shift is a product or a quotient by 2^count, with no case for a large count); and the
sealed set's own textbook.

THE NAME begins with `evexk`: `mk_evexkw_rows.py` (set BW-W) takes its functions from every other `*_ops.S` file here, so one of another name would change that set's rows.

⛔ NOT ASKED: two bits of a write mask exchanged; the forms that set BW-W runs beside their unmasked twin; a wrong rule that is no rival.

Usage: mk_evexkg_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --anchors | --check | --selftest]"""
import os
import random
import re
import sys
from collections import defaultdict, namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  the writers, and set CE's frame
import mk_evexa_rows as AV  # noqa: E402
import mk_evexs_rows as AW  # noqa: E402
import mk_kcmp_rows as BX  # noqa: E402

REGS, M64, MEM = CJ.REGS, CJ.M64, 99          # MEM stands for the operand at (%rbx) where a sealed textbook wants a register
Op = namedtuple("Op", "fn src fam mn w ln d a b k imm asm old")
TWIN, DRAWS = 60, 24          # 1,000 states find no other gap than 60 (D771)
FAULTS = {"AW": ["top-count"], "AV": ["no-saturation"], "BX": []}
ROWS = []       # set CJ's row


def shape(text):
    """The form of a text: its mnemonic and the kinds of its operands."""
    return re.sub(r"%([xyz])mm\d+", r"\1", re.sub(r"%k\d", "k", re.sub(r"\$\d+", "i", text)))


def width(src, t):
    """The element's width in bits, that the states are drawn at."""
    if src == "BX":
        return t[4]
    if src == "AW":
        return 8 if t[2] == "dq" else 32 if t[2] == "v" else 8 * AW.ESHIFT[t[1]][1]
    return {"b": 8, "w": 16, "d": 32, "q": 64}.get(t[1][-1], 32) if t[1] != "vpmaddubsw" else 8


def op_of(src, t):
    """A sealed set's tuple as an Op of this one."""
    if src == "BX":
        fn, fam, pred, u, w, ln, d, a, b, k, text = t
        return Op("kg_" + fn[2:], src, fam, BX.mnemonic(fam, pred, u, w), w, ln, d, a, MEM if b is None else b, k, 0, text, t)
    if src == "AW":
        fn, mn, form, ln, d, a, b, imm, text = t
        return Op("kg_" + fn[2:], src, form, mn, width(src, t), ln, d, a, b, 0, imm, text, t)
    fn, mn, ln, form, d, a, b, text = t
    return Op("kg_" + fn[2:], src, form, mn, width(src, t), ln, d, a, b, 0, 0, text, t)


def ints(b, w, n, signed=False):
    v = int.from_bytes(b, "little")
    out = [v >> w * i & (1 << w) - 1 for i in range(n)]
    return [x - (x >> w - 1 << w) for x in out] if signed else out


def joined(vals, w):
    return sum((v & (1 << w) - 1) << w * i for i, v in enumerate(vals))


# ── THE TEXTBOOK, on integers ────────────────────────────────────────────────────────────────────────────────────────
def arithmetic(op, x, y):
    """A set-AV instruction with a gap: the result's bits."""
    n = op.ln // 16
    sat = lambda v: max(-32768, min(32767, v))  # noqa: E731
    if op.mn == "vpmaddubsw":
        p = [i * j for i, j in zip(ints(x, 8, 2 * n), ints(y, 8, 2 * n, True))]
        return joined([sat(p[2 * i] + p[2 * i + 1]) for i in range(n)], 16)
    if op.mn == "vpaddsw":
        return joined([sat(i + j) for i, j in zip(ints(x, 16, n, True), ints(y, 16, n, True))], 16)
    if op.mn in ("vpminuw", "vpminud"):
        return joined([i if i < j else j for i, j in zip(ints(x, op.w, op.ln // op.w), ints(y, op.w, op.ln // op.w))], op.w)
    if op.mn == "vpmaxsd":
        return joined([i if i > j else j for i, j in zip(ints(x, 32, op.ln // 32, True), ints(y, 32, op.ln // 32, True))], 32)
    raise SystemExit("⛔ mk_evexkg_rows REFUSES: a gap at %s, and the textbook has no rule for it" % op.asm)


def shifted(op, x, counts):
    """A shift as a product or a quotient: the count has no special case, and floor division keeps the sign."""
    w = 128 if op.fam == "dq" else op.w
    kind = "sll" if op.mn == "vpslldq" else "srl" if op.mn == "vpsrldq" else AW.VSHIFT.get(op.mn) or AW.ESHIFT[op.mn][0]
    els = ints(x, w, op.ln // w, kind == "sra")
    return joined([v * 2 ** min(c, 2 * w) if kind == "sll" else v // 2 ** min(c, 2 * w) for v, c in zip(els, counts)], w)


def compared(op, x, y, mask):
    """A set-BX instruction: the mask it writes."""
    _fn, fam, pred, u, w = op.old[:5]
    n, res = op.ln // w, 0
    signed = fam in ("pcmp", "named") and not u
    for i, (v, z) in enumerate(zip(ints(x, w, n, signed), ints(y, w, n, signed))):
        if fam == "pmov2m":
            true = v >= 1 << w - 1
        elif fam in ("ptestm", "ptestnm"):
            true = (v & z > 0) == (fam == "ptestm")
        elif fam == "named":
            true = v == z if pred == "eq" else v > z
        else:       # imm8[1:0]: equal, less, either, never; imm8[2] turns the answer round
            true = (v == z and pred & 3 in (0, 2) or v < z and pred & 3 in (1, 2)) != (pred > 3)
        res |= (true and mask >> i & 1) << i
    return res


def textbook(op, seeds, kseed, mem):
    """(registers, k registers)."""
    regs, ks = {r: bytes(seeds[r]) for r in REGS}, list(kseed)
    x = seeds[op.a]
    y = mem if op.b == MEM else seeds.get(op.b)
    if op.src == "BX":
        ks[op.d] = compared(op, x, y, kseed[op.k] if op.k else M64)
        return regs, ks
    if op.src == "AV":
        z = arithmetic(op, x, y)
    else:
        z = shifted(op, x, [8 * op.imm] * 4 if op.fam == "dq" else ints(y, 32, op.ln // 32) if op.fam == "v" else [op.imm] * 32)
    regs[op.d] = z.to_bytes(64, "little")
    return regs, ks


# ── THE SEALED SETS' TEXTBOOKS, right and wrong ──────────────────────────────────────────────────────────────────────
def sealed(op, seeds, kseed, mem, rival=None):
    """The destination by the set's own textbook, or by a rival: a defect's name, or the tuple of another instruction of the set."""
    t = op.old if not isinstance(rival, tuple) else rival
    defect = rival if isinstance(rival, str) else None
    if op.src == "BX":
        if defect and defect.startswith("mask bit "):
            kseed, defect = [v ^ (1 << int(defect[9:]) if i == op.k else 0) for i, v in enumerate(kseed)], None
        t = t[:8] + (op.b,) + t[9:]
        return BX.textbook(t, {**seeds, MEM: mem}, kseed, defect)
    if op.src == "AW":
        t = t[:7] + (op.imm if t[2] != "v" else None,) + t[8:]
        if defect == "top-count":       # a large count held to the width less one, which is the arithmetic shift's rule alone
            top = (16 if op.fam == "dq" else op.w) - 1
            if op.fam == "v":
                seeds = {**seeds, op.b: AW.pk([min(c, top) for c in AW.els(bytes(seeds[op.b]), 4)], 4)}
            else:
                t = t[:7] + (min(op.imm, top),) + t[8:]
            defect = None
        return bytes(AW.step(t, {r: seeds[r] for r in REGS}, 0, b"", defect)[0][op.d])
    kept = AV.sat
    try:
        if defect == "no-saturation":
            AV.sat, defect = (lambda v, lo, hi: v), None
        return bytes(AV.step(t, {r: seeds[r] for r in REGS}, AV.REF, 0, defect)[0][op.d])
    finally:
        AV.sat = kept


def rivals(op):
    """Every rival of a form, the ones that are the same function among them."""
    if op.src == "BX":
        kinds = [("pmov2m", None, False, w) for w in BX.SZ] if op.fam == "pmov2m" else (
            [("pcmp", p, u, w) for p in range(8) for u in (False, True) for w in BX.SZ] + [("named", p, False, w) for p in ("eq", "gt") for w in BX.SZ]
            + [(f, None, False, w) for f in ("ptestm", "ptestnm") for w in BX.SZ])
        return [n for _w, n in BX.WRONG] + ["mask bit %d" % i for i in range(op.ln // op.w) if op.k] + [
            op.old[:1] + k + op.old[5:] for k in kinds if k != op.old[1:5]]
    if op.src == "AW":
        own = {"i": AW.ESHIFT, "dq": AW.DQ, "v": AW.VSHIFT}
        forms = ("v",) if op.fam == "v" else ("i", "dq")
        return [n for _w, n in AW.WRONG if n != "lane-count"] + FAULTS["AW"] + [(op.old[0], mn, f) + op.old[3:] for f in forms for mn in own[f] if mn != op.mn]
    return [n for _w, n in AV.WRONG] + FAULTS["AV"] + [(op.old[0], mn) + op.old[2:] for mn in AV.KIND if mn != op.mn]


def name_of(rival):
    return rival if isinstance(rival, str) else rival[1] if not isinstance(rival[2], (int, str, type(None))) or len(rival) < 11 else BX.mnemonic(*rival[1:5])


# ── THE STATES ───────────────────────────────────────────────────────────────────────────────────────────────────────
def state(op, rnd):
    """(seeds, k registers, memory) with the elements of the two sources at the edges."""
    w, n = op.w, 512 // op.w
    top, full = 1 << w - 1, (1 << w) - 1
    low = (1 << w // 2) - 1
    seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
    kseed = [rnd.getrandbits(64) for _ in range(8)]
    if op.src == "BX" and op.d != op.k:
        kseed[op.d] = M64
    want, a, b = rnd.choice((None, True, False)), [], []
    for i in range(n):
        for _ in range(12):
            r, s = rnd.getrandbits(w), rnd.getrandbits(w)
            y = rnd.choice((s, s, s, s, 0, full, top, top - 1, 1))
            x = rnd.choice((r, r, y, y + 1, y - 1, y ^ top, y ^ 1, y ^ 1 << w // 2, r & ~y, r & ~y | y & low, r & ~y | y & ~low, 0, full, top, top - 1)) & full
            if op.src != "BX" or want is None or op.fam == "pmov2m" or i >= op.ln // w:
                break
            if bool(compared(op, x.to_bytes(64, "little"), y.to_bytes(64, "little"), 1) & 1) == want:
                break
        a.append(x)
        b.append(y)
    mem = joined(b, w).to_bytes(64, "little")
    seeds[op.a] = joined(a, w).to_bytes(64, "little")
    if op.src == "AW" and op.fam == "v":
        seeds[op.b] = AW.pk([rnd.choice(AW.VCOUNTS) for _ in range(16)], 4)
    elif op.b not in (None, MEM):
        seeds[op.b] = mem
    return seeds, kseed, mem if op.b == MEM else bytes(64)


def the_row(src, row):
    """The state of a sealed row: (seeds, k registers, memory)."""
    if src == "BX":
        return row[2], row[3], bytes(BX.REF[BX.MID:BX.MID + 64])
    return row[3], [0] * 8, bytes(64)


def tells(op, st, rs):
    """The rivals whose answer in this state is another one."""
    right = sealed(op, *st)
    return [r for r in rs if sealed(op, *st, r) != right]


def gaps():
    """[(the Op, the rivals that its one row does not tell apart)], the same functions left out."""
    out = []
    for src, M in (("AV", AV), ("AW", AW), ("BX", BX)):
        M.build()
        by = defaultdict(list)
        for r in M.ROWS:
            by[shape(r[1][-1])].append(r)
        for rows in by.values():
            if len(rows) > 1:
                continue
            op = op_of(src, rows[0][1])
            seen = tells(op, the_row(src, rows[0]), rivals(op))
            left = [r for r in rivals(op) if r not in seen]
            ask = new_count(op)
            rnd, real = random.Random("twin_" + op.fn), []
            for _ in range(TWIN):
                if not left:
                    break
                told = tells(ask, state(ask, rnd), left)
                real += told
                left = [r for r in left if r not in told]
            if real:
                out.append((ask, real))
    return out


def new_count(op):
    """An immediate shift, with a count of its element's width (16 for a byte shift) in the place of 5."""
    if op.src != "AW" or op.fam == "v":
        return op
    imm = 16 if op.fam == "dq" else op.w
    return op._replace(fn=op.fn[:op.fn.rindex("_") + 1] + str(imm), imm=imm, asm=op.asm.replace("$%d," % op.imm, "$%d," % imm))


GAPS = gaps()
OPS = [op for op, _r in GAPS]


def bytes_of(op):
    """The sealed set's bytes; an immediate is the last of them."""
    old = {"AV": AV, "AW": AW, "BX": BX}[op.src].BYTES[op.old[0]]
    return old if op.asm == op.old[-1] else old[:-2] + "%02x" % op.imm


BYTES = {op.fn: bytes_of(op) for op in OPS}
PLANT_ROW = OPS[0].fn + "_0"


def build():
    ROWS.clear()
    for op, left in GAPS:
        rnd, k = random.Random("row_" + op.fn), 0
        while left:
            best = max(((tells(op, st, left), -i, st) for i, st in ((i, state(op, rnd)) for i in range(DRAWS))), key=lambda x: (len(x[0]), x[1]))
            if not best[0] or k > 8:
                raise SystemExit("⛔ mk_evexkg_rows REFUSES: %s, and no row tells it from %s" % (op.asm, ", ".join(map(name_of, left))))
            seeds, kseed, mem = best[2]
            want = textbook(op, seeds, kseed, mem)
            got = want[1][op.d] if op.src == "BX" else want[0][op.d]
            if got != sealed(op, seeds, kseed, mem):
                raise SystemExit("⛔ the two derivations disagree on %s_%d" % (op.fn, k))
            ROWS.append(("%s_%d" % (op.fn, k), op, 0, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0, mem, want))
            left, k = [r for r in left if r not in best[0]], k + 1


def unseen():
    """[(form, rival)] that no row of this set tells apart."""
    return [(op.asm, name_of(r)) for op, left in GAPS for r in left
            if all(sealed(op, x[3], x[4], x[6], r) == sealed(op, x[3], x[4], x[6]) for x in ROWS if x[1].fn == op.fn)]


def asm():
    return CJ.asm_of("evexkg", "D771 set CW: EVEX forms that had one row, where that row told too little", OPS, BYTES)


BEGIN = "-- ⟦D771 SET-CW PINS BEGIN — GENERATED by hwprobe/mk_evexkg_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦D771 SET-CW PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKg.lean")


def lean_term(op, vk, sp):
    """The Lean `Op` term for one CW function, derived from X86/Syntax.lean via the sibling anchor modules."""
    import mk_evexa_anchors as AA
    el, var, dq = sp
    l = AA.LEN[op.ln]
    if op.src == "AV":
        return ".evex (.bin .%s %s (%s) (%s) (%s))" % (vk[op.mn], l, AA.ZREG[op.d], AA.ZREG[op.a], AA.ZREG[op.b])
    if op.src == "AW":
        if op.fam == "i":
            o, w = el[op.mn]
            return ".evex (.shifti .%s .%s %s (%s) (%s) %d)" % (o, w, l, AA.ZREG[op.d], AA.ZREG[op.a], op.imm)
        if op.fam == "dq":
            return ".evex (.shiftdq %s %s (%s) (%s) %d)" % ("true" if dq[op.mn] else "false", l, AA.ZREG[op.d], AA.ZREG[op.a], op.imm)
        return ".evex (.shiftv .%s %s (%s) (%s) (%s))" % (var[op.mn], l, AA.ZREG[op.d], AA.ZREG[op.a], AA.ZREG[op.b])
    return ".kcmp .k%d (%s)" % (op.k, BX.kcmp_term(op.old))


def anchors_block():
    """One theorem per CW function (60 theorems, 70 rows), using set CJ's frame (`kbPre`, `kbAgreesK`, `kbAgreesZ`)."""
    import mk_evexa_anchors as AA
    import mk_evexs_anchors as AS
    vk, sp = AA.vbin_kinds(), AS.spellings()
    lines = [BEGIN]
    for op in OPS:
        n = len(BYTES[op.fn]) // 2
        rows = [r for r in ROWS if r[1].fn == op.fn]
        kd = op.src == "BX"
        ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64", "Nat"] + ["BitVec 64"] * 8 + ["BitVec 512", "BitVec 64" if kd else "BitVec 512"])
        lines += ["", "set_option maxRecDepth 8000 in", "theorem d771_%s_pins :" % op.fn,
                  "  ([  -- all %d of hwprobe's %s rows · %s · x86isa refuses it" % (len(rows), op.fn, op.asm)]
        for i, (nm, _op, off, seeds, kseed, f, mem, want) in enumerate(rows):
            lines.append("    (%s, 0x%03x, %d, %s, %s, %s)%s  -- %s" % (
                ", ".join(AA.hx(seeds[r]) for r in REGS), f, off, ", ".join("0x%016x" % v for v in kseed), AA.hx(mem),
                "0x%016x" % want[1][op.d] if kd else AA.hx(want[0][op.d]), "," if i + 1 < len(rows) else "", nm))
        agrees = ("kbAgreesK (step ⟨%s, %d⟩ s) s %d (fun k => { k with k%d := w }) off mi" % (lean_term(op, vk, sp), n, n, op.d) if kd else
                  "kbAgreesZ (step ⟨%s, %d⟩ s) s %d (%s) off w" % (lean_term(op, vk, sp), n, n, AA.ZREG[op.d]))
        lines += ["  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, off, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s := kbPre z1 z2 z3 z17 z18 z19 f off { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                  "      %s) = true := by decide" % agrees]
    return lines + ["", END]


def anchors_check():
    """(ok, message): the committed block in Tests/AnchorsEvexKg.lean equals --anchors' output byte for byte."""
    if not os.path.exists(ANCHORS):
        return False, "Tests/AnchorsEvexKg.lean is absent"
    t = open(ANCHORS, encoding="utf-8").read()
    if t.count(BEGIN) != 1 or t.count(END) != 1:
        return False, "the markers are not each present once"
    got, want = t[t.index(BEGIN):t.index(END) + len(END)], "\n".join(anchors_block())
    return got == want, "the pinned block %s --anchors' output (%d rows)" % ("equals" if got == want else "DIFFERS from", len(ROWS))


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    n = {s: sum(op.src == s for op in OPS) for s in ("AV", "AW", "BX")}
    say(n["AV"] and n["AW"] and n["BX"] and len({op.fn for op in OPS}) == len(OPS), "the forms with a gap are found, in each of the three sets (%s)" % n)
    lone = defaultdict(list)
    for r in AW.ROWS:
        lone[shape(r[1][-1])].append(r[1])
    lone = {k for k, v in lone.items() if len(v) == 1 and v[0][2] in ("i", "dq")}
    say(len(lone) > 15 and {shape(op.asm): op.imm for op in OPS if op.fam in ("i", "dq")} == {k: 16 if k.startswith(("vpslldq", "vpsrldq")) else 8 * AW.ESHIFT[k.split()[0]][1] for k in lone},
        "each immediate shift that had one row is here (%d), with a count that shifts everything out" % len(lone))
    say(len({r[0] for r in ROWS}) == len(ROWS) and {r[1].fn for r in ROWS} == {op.fn for op in OPS}, "%d rows of %d functions, every name its own" % (len(ROWS), len(OPS)))
    say(not unseen(), "every gap is closed: %d pairs of a form and a rival, each told apart by a row here (%s)" % (sum(len(r) for _o, r in GAPS), unseen()[:3]))
    got = OA.encode_forms([op.asm for op in OPS])
    say(all(got[op.asm] == BYTES[op.fn] for op in OPS), "the bytes, the sealed sets' or those with a new count, equal clang's for all %d" % len(OPS))
    try:
        committed = open(os.path.join(HERE, "evexkg_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexkg_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "mk_evexkg_rows.py --refuse-wrong" in yml and "^REFUSED %s:" % OPS[0].fn in yml and "evexkg_build" in yml, "hwprobe.yml runs set CW: the plant named, the wrong models refused, the op plant named")
    print("✅ mk_evexkg_rows selftest" if ok else "⛔ mk_evexkg_rows selftest FAILED")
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
        print("mk_evexkg_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        for op, left in GAPS:
            print("%-44s %2d rows refuse %s" % (op.asm, sum(r[1].fn == op.fn for r in ROWS), ", ".join(map(name_of, left))))
        bad = unseen()
        print("not refused: %s" % (bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(CJ.header_of("evexkg", "CW", OPS, BYTES, ROWS, PLANT_ROW, "--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
