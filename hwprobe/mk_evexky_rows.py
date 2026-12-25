#!/usr/bin/env python3
"""hwprobe/mk_evexky_rows.py — set CY, first half (row 598): sharper rows for EVEX forms that are in the model, in set CE's frame
(`evexkf_probe.c` built with `-DKF_ZOUT -DKF_ECX7`). No new form. Refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1).
The second half, the gathers and scatters, is mk_evexkz_rows.py.

WHY. A reader put wrong rules to the rows of sets AV, AW and AZ, and set CX beside them. The forms in `GAPS` let one through: each
is a case that the SDM names and no row at EVEX took. One row each closes it.

  vpmaddwd            all four words 8000H: the sum is 80000000H, and a rule that saturates gives 7FFFFFFFH
  vpmulhrsw           8000H by 8000H is 8000H, and a rule that saturates gives 7FFFH
  vpmaddubsw          one sum over the top and one under the bottom: a wrap, or a clamp at one end alone
  vpabsb, w, d        the most negative value stays as it is, and a rule that saturates gives 7F..FH
  vpalignr            a count of 21H gives zero (a count read mod 16 or mod 32 is 1), and of 11H the first source moved by one byte
  vpsllvd, vpsrlvd,   counts whose low 8, 16, 24 or 31 bits are a count in range
  vpsravd
  vpmaxub, vpminub,   equal high halves, with the low halves in both orders
  vpminuw
  vpclmulqdq          an imm8 whose two selectors differ

EVERY ROW IS DERIVED TWICE and `build()` refuses a disagreement: by `rule` below, written from the SDM's Operation sections (Vol. 2B
and 2C) over whole vectors, and by the older set's own textbook (`AV.step`, `AW.step`, `AZ.step`).

THE LIST IS ASKED, NOT TRUSTED: the selftest puts every wrong rule of `faults_of` to every row that sets AV, AW, AZ and CX have for these
instructions, and requires the pairs that no row refuses to be exactly `GAPS`. A form that was no gap, or one left out, reds it.

TWO ROWS NEED ONE CPUID BIT MORE than the frame asks for: VPCLMULQDQ, 07H.0:ECX[10]. Each row names what it needs, and a processor without it
SKIPS the row and counts it; without the switch the two would fault there and read as disagreements.

THE NAME begins with `evexk`: `mk_evexkw_rows.py` (set BW-W) scans every other `*_ops.S` file here.

Usage: mk_evexky_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --anchors | --check | --selftest]"""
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
import mk_evexa_rows as AV  # noqa: E402
import mk_evexs_rows as AW  # noqa: E402
import mk_evexsh_rows as AZ  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402  set CJ: the frame's assembly and header writers

REGS, MID, M64 = CJ.REGS, CJ.MID, CJ.M64
Op = namedtuple("Op", "fn src mn ln sh d a b imm asm old fam k")
NEEDS = {"vpclmulqdq": 1 << 10}          # CPUID 07H.0:ECX bits beyond the frame's own guard (AVX512F, DQ, BW and VL)
WIDTH = {"b": 8, "w": 16, "d": 32, "q": 64}
SH = ("r", "m")


def cross(lens, shapes=SH):
    return [(ln, sh) for ln in lens for sh in shapes]


ALL = cross((512, 256, 128))
# (mnemonic, its open (length, shape) pairs, the wrong rules that no older row refuses there, the imm8 of the new function)
GAPS = [
    ("vpmaddwd", ALL, ("saturates",), None),
    ("vpmulhrsw", ALL, ("saturates",), None),
    ("vpmaddubsw", [(128, "r")], ("wrap", "hi-only", "lo-only"), None),
    ("vpabsb", [(512, "m"), (256, "m"), (128, "r"), (128, "m")], ("saturates",), None),
    ("vpabsw", ALL, ("saturates",), None),
    ("vpabsd", ALL, ("saturates",), None),
    ("vpalignr", [(512, "m"), (256, "r"), (256, "m"), (128, "m")], ("mod-32",), 0x21),
    ("vpalignr", [(512, "m")], ("mod-16", "zero-past-16"), 0x11),
    ("vpsllvd", [(128, "r")], ("count-16", "count-24", "count-31"), None),
    ("vpsrlvd", [(128, "r")], ("count-16", "count-24", "count-31"), None),
    ("vpsravd", [(256, "r")], ("count-16", "count-24", "count-31"), None),
    ("vpmaxub", [(256, "r"), (128, "r"), (128, "m")], ("high-half", "high-half-tie"), None),
    ("vpminub", [(128, "r")], ("high-half-tie",), None),
    ("vpminub", [(128, "m")], ("high-half",), None),
    ("vpminuw", [(128, "r")], ("high-half", "high-half-tie"), None),
    ("vpclmulqdq", [(128, "r")], ("selectors-exchanged",), 0x01),
    ("vpclmulqdq", [(256, "m")], ("selectors-exchanged",), 0x10),
]
ROWS = []


def faults_of(mn):
    """every wrong rule asked of an instruction, in the older sets' rows and in the new ones."""
    if mn in ("vpmaddwd", "vpmulhrsw") or mn.startswith("vpabs"):
        return ("saturates",)
    if mn == "vpmaddubsw":
        return ("wrap", "hi-only", "lo-only")
    if mn == "vpalignr":
        return ("mod-16", "mod-32", "zero-past-16")
    if mn == "vpclmulqdq":
        return ("selectors-exchanged",)
    if mn in AW.VSHIFT:
        return ("count-8", "count-16", "count-24", "count-31")
    if re.fullmatch(r"vp(min|max)[su][bwd]", mn):
        return ("high-half", "high-half-tie")
    return ()


# ── DERIVATION 1: the SDM's Operation sections, over a whole vector as one integer list ──────────────────────────────
def els(b, w, signed=False):
    n = w // 8
    return [int.from_bytes(b[i:i + n], "little", signed=signed) for i in range(0, len(b), n)]


def out(vals, w):
    return b"".join((v & ((1 << w) - 1)).to_bytes(w // 8, "little") for v in vals)


def clamp(v, fault):
    if fault == "wrap":
        return v
    if fault == "hi-only":
        return min(v, 32767)
    return max(v, -32768) if fault == "lo-only" else max(-32768, min(32767, v))


def rule(mn, imm, a, b, fault=None):
    """The destination's bytes below the vector length: `a` is the first source (EVEX.vvvv; None where there is none), `b` the ModRM.rm one."""
    if mn == "vpmaddwd":
        x, y = els(a, 16, True), els(b, 16, True)
        s = [x[i] * y[i] + x[i + 1] * y[i + 1] for i in range(0, len(x), 2)]
        return out([min(v, 2**31 - 1) for v in s] if fault == "saturates" else s, 32)
    if mn == "vpmulhrsw":
        s = [(((x * y) >> 14) + 1) >> 1 for x, y in zip(els(a, 16, True), els(b, 16, True))]
        return out([min(v, 32767) for v in s] if fault == "saturates" else s, 16)
    if mn == "vpmaddubsw":
        x, y = els(a, 8), els(b, 8, True)
        return out([clamp(x[i] * y[i] + x[i + 1] * y[i + 1], fault) for i in range(0, len(x), 2)], 16)
    if mn.startswith("vpabs"):
        w = WIDTH[mn[-1]]
        s = [abs(v) for v in els(b, w, True)]
        return out([min(v, (1 << (w - 1)) - 1) for v in s] if fault == "saturates" else s, w)
    if mn in AW.VSHIFT:
        kind, bits = AW.VSHIFT[mn], {"count-8": 8, "count-16": 16, "count-24": 24, "count-31": 31}.get(fault, 32)
        res = []
        for x, c in zip(els(a, 32, kind == "sra"), els(b, 32)):
            c = min(c & ((1 << bits) - 1), 32)          # 32 and more are one case: zero, or the sign
            res.append(x << c if kind == "sll" else x >> c)
        return out(res, 32)
    m = re.fullmatch(r"vp(min|max)([su])([bwd])", mn)
    if m:
        w = WIDTH[m.group(3)]
        cut = w // 2 if fault in ("high-half", "high-half-tie") else 0
        res = []
        for x, y in zip(els(a, w, m.group(2) == "s"), els(b, w, m.group(2) == "s")):
            p, q = x >> cut, y >> cut
            first = p < q if m.group(1) == "min" else p > q
            res.append(x if first or (fault == "high-half-tie" and p == q) else y)
        return out(res, w)
    if mn == "vpalignr":
        c = imm % 16 if fault == "mod-16" else imm % 32 if fault == "mod-32" else imm
        if fault == "zero-past-16" and c > 16:
            return bytes(len(b))
        pair = lambda i: int.from_bytes(b[i:i + 16] + a[i:i + 16], "little")  # noqa: E731
        return b"".join((pair(i) >> 8 * c & (1 << 128) - 1).to_bytes(16, "little") for i in range(0, len(b), 16))
    if mn == "vpclmulqdq":
        p, q = (imm >> 4 & 1, imm & 1) if fault == "selectors-exchanged" else (imm & 1, imm >> 4 & 1)
        x, y, res = els(a, 64), els(b, 64), b""
        for i in range(0, len(x), 2):
            r = 0
            for t in range(64):
                r ^= (x[i + p] << t) * (y[i + q] >> t & 1)
            res += r.to_bytes(16, "little")
        return res
    raise SystemExit("⛔ mk_evexky_rows: no rule for %s" % mn)


# ── THE FORMS: each an older set's function of the same form, under a new name and, where it has one, a new imm8 ──────
def older(mn, ln, sh):
    """(set, its first function of this form, the first source's register, the second's or None for memory)."""
    for t in AV.OPS:
        if (t[1], t[2], t[3]) == (mn, ln, sh):
            return "AV", t, t[4], t[5], t[6]
    for t in AW.OPS:
        if (t[1], t[2], t[3]) == (mn, "v", ln) and sh == "r":
            return "AW", t, t[4], t[5], t[6]
    for t in AZ.OPS:
        if (t[1], t[2], t[3]) == (mn, ln, sh):
            return "AZ", t, t[4], t[5], t[6]
    raise SystemExit("⛔ mk_evexky_rows: no older function for %s %d %s" % (mn, ln, sh))


def ops():
    res = []
    for mn, forms, _faults, imm in GAPS:
        for ln, sh in forms:
            src, t, d, a, b = older(mn, ln, sh)
            fn, asm = "ky_" + t[0], t[-1]
            if imm is not None:
                fn, asm = "%s_i%02x" % (fn, imm), re.sub(r"\$0x[0-9a-f]+,", "$0x%x," % imm, asm)
            res.append(Op(fn, src, mn, ln, sh, d, a, b, imm, asm, t, "", 0))
    return res


# ── EVERY ROW THE OLDER SETS HAVE FOR THESE INSTRUCTIONS, and what they leave open ───────────────────────────────────
def older_rows():
    """(mnemonic, length, shape, imm8, first source, second source), the sources cut at the vector length."""
    import mk_evexks_rows as CX
    for m in (AV, AW, AZ):
        m.build()
    for r in AV.ROWS:
        _fn, mn, ln, sh, _d, a, b, _t = r[1]
        nb = ln // 8
        yield mn, ln, sh, None, r[3][a][:nb], bytes(r[3][b][:nb] if sh == "r" else AV.REF[MID + r[2]:][:nb])
    for r in AW.ROWS:
        _fn, mn, form, ln, _d, a, b, _imm, _t = r[1]
        if form == "v":
            yield mn, ln, "r", None, bytes(r[3][a][:ln // 8]), bytes(r[3][b][:ln // 8])
    for r in AZ.ROWS:
        _fn, mn, ln, sh, _d, a, b, imm, _t = r[1]
        nb = ln // 8
        yield mn, ln, sh, imm, bytes(r[3][a][:nb]) if a is not None else None, bytes(r[3][b][:nb] if sh == "r" else AZ.REF[MID + r[2]:][:nb])
    CX.build()
    for r in CX.ROWS:
        op = r[1]
        if op.src in ("AV", "AW") and op.kind[:3] in ("sat", "mm_", "v"):
            nb, sh = op.ln // 8, "m" if op.b == CX.MEM else "r"
            yield op.mn, op.ln, sh, None, bytes(r[3][op.a][:nb]), bytes(r[6][:nb] if sh == "m" else r[3][op.b][:nb])


def open_pairs():
    """{(mnemonic, length, shape, wrong rule)} that no older row refuses, over every form of the instructions in GAPS."""
    asked, refused = set(), set()
    names = {g[0] for g in GAPS}
    for mn, ln, sh, imm, a, b in older_rows():
        if mn in names:
            right = rule(mn, imm, a, b)
            for f in faults_of(mn):
                asked.add((mn, ln, sh, f))
                if rule(mn, imm, a, b, f) != right:
                    refused.add((mn, ln, sh, f))
    return asked, asked - refused


def claimed_pairs():
    return {(mn, ln, sh, f) for mn, forms, faults, _imm in GAPS for ln, sh in forms for f in faults}


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def operands(op, rnd):
    """(first source, second source), 64 bytes each: random bytes, with the case the row is for at places that move from lane to lane."""
    a, b = (bytearray(rnd.getrandbits(8) for _ in range(64)) for _ in "ab")

    def put(buf, w, i, v):
        buf[i * w // 8:(i + 1) * w // 8] = (v & ((1 << w) - 1)).to_bytes(w // 8, "little")
    if op.mn == "vpmaddwd":
        for lane in range(4):
            for e in (lane, (lane + 2) % 4):
                put(a, 32, 4 * lane + e, 0x80008000)
                put(b, 32, 4 * lane + e, 0x80008000)
    elif op.mn == "vpmulhrsw":
        for lane in range(4):
            for e in (lane, lane + 4):
                put(a, 16, 8 * lane + e, 0x8000)
                put(b, 16, 8 * lane + e, 0x8000)
    elif op.mn == "vpmaddubsw":
        for e, y in ((1, 0x7f7f), (4, 0x8080)):
            put(a, 16, e, 0xffff)
            put(b, 16, e, y)
    elif op.mn.startswith("vpabs"):
        w = WIDTH[op.mn[-1]]
        for i in range(512 // w):
            if i % 2 == i * w // 128 % 2:                # even elements in lanes 0 and 2, odd ones in 1 and 3
                put(b, w, i, 1 << (w - 1))
    elif op.mn in AW.VSHIFT:
        for i in range(16):
            put(a, 32, i, rnd.getrandbits(32) & 0x7fffffff | 1 | (i % 4 != 1) << 31)
            put(b, 32, i, (0x10000, 0x01000001, 0x80000003, 5, 0x10001, 31, 0x00200002, 0x100)[i % 8])
    elif op.mn in ("vpmaxub", "vpminub", "vpminuw"):
        w = WIDTH[op.mn[-1]]
        h = w // 2
        for i in range(512 // w):
            hi, lo = rnd.getrandbits(h), rnd.randrange(1, 1 << h)
            less = rnd.randrange(lo)
            put(a, w, i, hi << h | (less if i % 2 else lo))
            put(b, w, i, hi << h | (lo if i % 2 else less))
    return bytes(a), bytes(b)


def sealed(op, seeds, mem):
    """the older set's own textbook: the destination register whole."""
    buf = bytearray(AV.REF)
    buf[MID:MID + 64] = mem
    if op.src == "AV":
        return bytes(AV.step(op.old, seeds, bytes(buf), 0)[0][op.d])
    if op.src == "AW":
        return bytes(AW.step(op.old, seeds, 0)[0][op.d])
    t = op.old[:7] + (op.imm,) + op.old[8:]
    return bytes(AZ.step(t, seeds, bytes(buf), 0)[0][op.d])


def build():
    """(name, op, off, seeds, k seeds, flags, the 64 bytes at RBX, (registers after, k registers after)), set CJ's row shape."""
    ROWS.clear()
    for i, op in enumerate(OPS):
        rnd = random.Random("set CY " + op.fn)
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
        ks = [rnd.getrandbits(64) for _ in range(8)]
        a, b = operands(op, rnd)
        if op.a is not None:
            seeds[op.a] = a
        mem = b if op.sh == "m" else bytes(rnd.getrandbits(8) for _ in range(64))
        if op.sh == "r":
            seeds[op.b] = b
        nb = op.ln // 8
        z = rule(op.mn, op.imm, a[:nb], b[:nb]) + bytes(64 - nb)
        if z != sealed(op, seeds, mem):
            raise SystemExit("⛔ mk_evexky_rows: the two derivations disagree on %s" % op.fn)
        ROWS.append((op.fn + "_0", op, 0, seeds, ks, 0x8d5 if i % 2 == 0 else 0, mem, ({**seeds, op.d: z}, ks)))


def wrong(row, fault):
    """the destination under a wrong rule."""
    op, seeds, mem, nb = row[1], row[3], row[6], row[1].ln // 8
    a = seeds[op.a][:nb] if op.a is not None else None
    return rule(op.mn, op.imm, a, (mem if op.sh == "m" else seeds[op.b])[:nb], fault) + bytes(64 - nb)


def refuse_wrong():
    """(pairs asked, those not refused): every wrong rule that a function was added for, and every other one its operands can tell."""
    by = {}
    for mn, forms, faults, imm in GAPS:
        for ln, sh in forms:
            by[mn, ln, sh, imm] = faults
    asked = [(r[0], f, wrong(r, f) != r[7][0][r[1].d]) for r in ROWS for f in by[r[1].mn, r[1].ln, r[1].sh, r[1].imm]]
    return len(asked), [x[:2] for x in asked if not x[2]]


def asm():
    t = CJ.asm_of("evexky", "set CY, first half: sharper rows for EVEX forms that are in the model", OPS, BYTES)
    if t.count("built with -DKF_ZOUT)") != 1:
        raise SystemExit("⛔ mk_evexky_rows: set CJ's writer no longer names its switch once")
    return t.replace("built with -DKF_ZOUT)", "built with -DKF_ZOUT -DKF_ECX7)")


def header(plant=False, plant_op=False):
    """set CJ's header, with the bits that each row needs at its end (`rq` of the probe's row under -DKF_ECX7)."""
    need = {r[0]: NEEDS.get(r[1].mn, 0) for r in ROWS}
    lines, told = CJ.header_of("evexky", "CY", OPS, BYTES, ROWS, PLANT_ROW, plant, plant_op).split("\n"), []
    if lines[1:4:2] != ["#if defined KF_ECX7 || !defined KF_ZOUT", "#endif"]:
        raise SystemExit("⛔ mk_evexky_rows: set CJ's header does not begin with the guard that this one replaces")
    lines[1:3] = ["#if !defined KF_ECX7 || !defined KF_ZOUT", '#error "set CY rows expect registers and name CPUID bits: -DKF_ZOUT -DKF_ECX7"']
    for i in range(lines.index("static const struct kfrow KFROWS[] = {") + 1, lines.index("static const struct kzop KZOPS[] = {") - 1):
        m = re.fullmatch(r'(  \{"(\w+)", .*), (-?\d+)\},', lines[i])
        told.append(m.group(2))
        lines[i] = "%s, %s, 0x%08xu}," % (m.group(1), m.group(3), need[m.group(2)])
    if told != list(need):
        raise SystemExit("⛔ mk_evexky_rows: the header's rows are not ROWS")
    return "\n".join(lines)


def encode_all():
    """each function's bytes: the older function's, its last byte the new imm8. The selftest asks clang for them again."""
    old = {"AV": AV, "AW": AW, "AZ": AZ}
    return {op.fn: old[op.src].BYTES[op.old[0]] if op.imm is None else old[op.src].BYTES[op.old[0]][:-2] + "%02x" % op.imm for op in OPS}


OPS = ops()
BYTES = encode_all()
PLANT_ROW = OPS[0].fn + "_0"

# ── THE PINS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦SET-CY PINS, FIRST HALF, BEGIN — GENERATED by hwprobe/mk_evexky_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦SET-CY PINS, FIRST HALF, END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKy.lean")


def lean_term(op, vk, var):
    import mk_evexa_anchors as AA
    import mk_evexsh_anchors as AH
    z, l, ea = AA.ZREG, AA.LEN[op.ln], "{ base := some .rbx }"
    rm = ea if op.sh == "m" else "(%s)" % z[op.b]
    if op.src == "AV":
        return ".evex (.bin%s .%s %s (%s) (%s) %s)" % ("m" if op.sh == "m" else "", vk[op.mn], l, z[op.d], z[op.a], rm)
    if op.src == "AW":
        return ".evex (.shiftv .%s %s (%s) (%s) %s)" % (var[op.mn], l, z[op.d], z[op.a], rm)
    if op.mn in AH.K2:
        return ".evex (.lane2%s (%s) %s (%s) (%s) %s 0x%02x)" % ("m" if op.sh == "m" else "", AH.K2[op.mn], l, z[op.d], z[op.a], rm, op.imm)
    return ".evex (.lane1%s (%s) %s (%s) %s)" % ("m" if op.sh == "m" else "", AH.K1[op.mn], l, z[op.d], rm)


def anchors_block():
    import mk_evexa_anchors as AA
    import mk_evexs_anchors as AS
    vk, var = AA.vbin_kinds(), AS.spellings()[1]
    ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512"] * 2)
    lines = [BEGIN]
    for name, op, _off, seeds, ks, f, mem, want in ROWS:
        n = len(BYTES[op.fn]) // 2
        lines += ["", "set_option maxRecDepth 8000 in", "theorem %s_pin :" % op.fn, "  ([  -- %s · %s · x86isa refuses it" % (name, op.asm),
                  "    (%s, 0x%03x, %s, %s, %s)" % (", ".join(AA.hx(seeds[r]) for r in REGS), f, ", ".join("0x%016x" % v for v in ks), AA.hx(mem),
                                                    AA.hx(want[0][op.d])),
                  "  ] : List (%s)).all" % ty,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s := kbPre z1 z2 z3 z17 z18 z19 f 0 { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                  "      kbAgreesZ (step ⟨%s, %d⟩ s) s %d (%s) 0 w) = true := by decide" % (lean_term(op, vk, var), n, n, AA.ZREG[op.d])]
    return lines + ["", END]


def block_check(path, begin, end, want, n):
    """(ok, message): the block between the two markers of a Lean file is `want`, byte for byte (the second half's generator calls it too)."""
    base = os.path.basename(path)
    if not os.path.exists(path):
        return False, "%s is absent" % base
    t = open(path, encoding="utf-8").read()
    if t.count(begin) != 1 or t.count(end) != 1:
        return False, "%s: the markers are not each present once" % base
    got = t[t.index(begin):t.index(end) + len(end)]
    return got == "\n".join(want), "%s: the pinned block %s --anchors' output (%d rows)" % (base, "equals" if got == "\n".join(want) else "DIFFERS from", n)


def anchors_check():
    return block_check(ANCHORS, BEGIN, END, anchors_block(), len(ROWS))


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)

    build()
    say(len({op.fn for op in OPS}) == len(OPS) == len(ROWS), "%d functions, one row each, every name its own" % len(OPS))
    asked, is_open = open_pairs()
    want = claimed_pairs()
    say(is_open == want, "the older sets' rows leave open exactly the %d pairs in GAPS, of %d asked (left out: %s · no gap: %s)" % (
        len(want), len(asked), sorted(is_open - want) or "none", sorted(want - is_open) or "none"))
    tested, bad = refuse_wrong()
    say(tested >= len(want) and not bad, "each new row refuses the wrong rules it was added for (%d asked, not refused: %s)" % (tested, bad or "none"))
    say(all(r[7][0][r[1].d] != r[3][r[1].d] and any(r[7][0][r[1].d]) or r[1].mn == "vpalignr" and r[1].imm == 0x21 and any(r[3][r[1].d])
            for r in ROWS), "an instruction that does nothing passes in no row, and none but vpalignr's 21H rows wants a zero vector")
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "clang gives the declared bytes for all %d functions (%s)" % (len(OPS), diffs or "no difference"))
    h0 = header().split("\n")[1:]
    for kw in ("plant", "plant_op"):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        say(len(h0) == len(hp) and len(diff) == 1 and OPS[0].fn in diff[0], "--%s changes one line below the banner, %s's" % (kw.replace("_", "-"), OPS[0].fn))
    bits = {m: int(b, 16) for m, b in ((x, (re.findall(r"#define ZREQ_ECX7 (0x[0-9a-f]+)u", old.header()) or ["0"])[0]) for x, old in (("AV", AV), ("AW", AW), ("AZ", AZ)))}
    rq = {m.group(1): int(m.group(2), 16) for m in re.finditer(r'(?m)^  \{"(\w+)", .*, 0x([0-9a-f]{8})u\},$', "\n".join(h0))}
    told = {r[1].mn for r in ROWS if rq[r[0]]}
    say(len(rq) == len(ROWS) and told == {"vpclmulqdq"} and all(rq[r[0]] in (0, bits[r[1].src]) for r in ROWS) and bits["AV"] == bits["AW"] == 0,
        "each row names the CPUID bits it needs: %d name one, all of vpclmulqdq, and it is the bit that set AZ's guard asks for (%#x)" % (
            sum(map(bool, rq.values())), bits["AZ"]))
    sp = os.path.join(HERE, "evexky_ops.S")
    say(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexky_ops.S is `--asm`'s output")
    say(*anchors_check())
    print("✅ mk_evexky_rows selftest" if ok else "⛔ mk_evexky_rows selftest FAILED")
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
        print("mk_evexky_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d plant %s plant-op %s" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0].fn))
        return 0
    if "--refuse-wrong" in argv:
        tested, bad = refuse_wrong()
        print("refuse-wrong: %d pairs of a row and a wrong rule, not refused: %s" % (tested, bad or "none"))
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
