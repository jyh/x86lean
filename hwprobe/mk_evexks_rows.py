#!/usr/bin/env python3
"""hwprobe/mk_evexks_rows.py — D814 set CX (rows 510, 556 and 566): sharper rows for EVEX forms that are in the model, in set CE's frame
(`evexkf_probe.c` built with `-DKF_ZOUT`). No new form. Refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1).

WHY. Existing EVEX sets (AV, AW, BR, BX, CJ, CQ, CE, CW) leave specific wrong rules unrefused on forms already in the
model (rows 510 and 556):
  - 556.1: immediate shift count 128 (`0x80`) vs `imm8 & 0x7f` and `imm8 % (2*w)` on all 63 EVEX imm shifts (AW + BR).
  - 556.2: one-sided saturation (`sat_hi_only` and `sat_lo_only`) on the 8 blind AV saturating forms.
  - 556.3 & 556.4: shift count `c & 0xff` and `c > 32` (for `c >= 32`) on the 5 blind AW variable-shift forms.
  - 556.5: ordering by high halves alone (both strict tie->b and non-strict tie->a) on the 47 blind AV+BR min/max forms.
  - 510.1: low32 / high32 alone on all 48 `{1toN}` quadword compare/test forms (CJ + CQ; `.512` uses 510.4's 8-byte row).
  - 510.2a & 510.3: default quiet NaN (`0x7FC00000`/`0x7FF8000000000000`) and `+0` beside `-0` on all blind `d`/`q`
    integer `eq`/`neq` compares (BX + CJ + CQ, excluding the 2 forms CW already refuses).
  - 510.2b: default quiet NaN on all 16 CE `vcmpps`/`vcmppd` UNORD/ORD/UNORD_S/ORD_S forms vs low-half fraction checks.
  - 510.4: 8-byte isolation (`drop_byte_0..7`) on all quadword compare/test families at `.512` (`{1to8}` and BX reg).

EVERY ROW IS DERIVED TWICE and `build()` refuses any disagreement:
  1. From-scratch SDM Vol. 2 textbook below (pure integer / IEEE-754 bit-field arithmetic, independent of every set).
  2. The sealed set's own textbook (`AV.step`, `AW.step`, `BR.step`, `BX.textbook`, `CJ.textbook`, `CE.lane_table`).

THE NAME begins with `evexk`: `mk_evexkw_rows.py` (set BW-W) scans every other `*_ops.S` file here, so another prefix
would perturb that set's rows.

Usage: mk_evexks_rows.py [--plant | --plant-op | --asm | --summary | --refuse-wrong | --anchors | --check | --selftest]"""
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
import mk_evexbcst_rows as BR  # noqa: E402
import mk_kcmp_rows as BX  # noqa: E402
import mk_evexkb_rows as CJ  # noqa: E402
import mk_evexkd_rows as CQ  # noqa: E402
import mk_evexkf_rows as CE  # noqa: E402
import mk_cmp_rows as AJ  # noqa: E402

REGS, M64, MID, q_u64 = CJ.REGS, CJ.M64, CJ.MID, CJ.q
MEM = 99
Op = namedtuple("Op", "fn src kind mn w ln d a b k imm bc sae pred u asm old")
ROWS = []


def is_kdst(op):
    return op.src in ("BX", "CJ", "CQ", "CE")


def signed_val(x, w):
    m = 1 << (w - 1)
    x &= (1 << w) - 1
    return x - (1 << w) if x & m else x


def unpack(b, w, n, signed=False):
    v = int.from_bytes(b, "little")
    mask = (1 << w) - 1
    out = [(v >> (w * i)) & mask for i in range(n)]
    return [signed_val(x, w) for x in out] if signed else out


def pack(vals, w):
    mask = (1 << w) - 1
    return sum((v & mask) << (w * i) for i, v in enumerate(vals)).to_bytes(64, "little")


def sdm_sat(v, lo, hi, fault=None):
    if fault == "sat_hi_only":
        return hi if v > hi else v
    if fault == "sat_lo_only":
        return lo if v < lo else v
    return hi if v > hi else lo if v < lo else v


def is_fp_nan(x, w, fault=None):
    eb, fb = (8, 23) if w == 32 else (11, 52)
    exp = (x >> fb) & ((1 << eb) - 1)
    frac = x & ((1 << fb) - 1)
    if exp != (1 << eb) - 1:
        return False
    if fault == "is_nan_low_elem":
        return (frac & (0xffff if w == 32 else 0xffffffff)) != 0
    if fault == "is_nan_low_frac":
        return (frac & (0xfff if w == 32 else 0x3ffffff)) != 0
    return frac != 0


def is_fp_snan(x, w):
    fb = 23 if w == 32 else 52
    return is_fp_nan(x, w) and ((x >> (fb - 1)) & 1) == 0


def fp_eq_bits(w, x, y):
    if is_fp_nan(x, w) or is_fp_nan(y, w):
        return False
    mag = (1 << (w - 1)) - 1
    if (x & mag) == 0 and (y & mag) == 0:
        return True
    return x == y


def drop_byte(x, k):
    return x & ~(0xff << (8 * k))


# ── COLLECT FORMS FROM SEALED SETS (no new form invented) ────────────────────────────────────────────────────────────
def collect_ops():
    for m in (AV, AW, BR, BX, CJ, CQ, CE):
        m.build()
    ops = []
    seen_fn = set()

    def add(op):
        if op.fn in seen_fn:
            return
        seen_fn.add(op.fn)
        ops.append(op)

    # 556.1: all 60 AW immediate-shift forms (10 mnemonics x {reg,mem} x {128,256,512}) with imm8=128
    aw_seen = set()
    for t in AW.OPS:
        fn, mn, form, ln, d, a, b, imm, text = t
        if form not in ("i", "im", "dq", "dqm"):
            continue
        key = (mn, form, ln)
        if key in aw_seen:
            continue
        aw_seen.add(key)
        w = 128 if form in ("dq", "dqm") else 8 * AW.ESHIFT[mn][1]
        new_fn = "ks_" + fn[:fn.rindex("_") + 1] + "128"
        new_asm = text.replace("$%d," % imm, "$128,")
        add(Op(new_fn, "AW", form, mn, w, ln, d, a, MEM if form in ("im", "dqm") else b, 0, 128, False, False, None, False, new_asm, t))

    # 556.1: 3 BR {1toN} vpsllq forms (128, 256, 512) with imm8=128
    br_sllq_seen = set()
    for t in BR.OPS:
        fn, mn, ln, w, fam, fop, text = t
        if mn != "vpsllq" or ln in br_sllq_seen:
            continue
        br_sllq_seen.add(ln)
        imm = fop[7]
        new_fn = "ks_" + fn[:fn.rindex("_") + 1] + "128"
        new_asm = text.replace("$%d," % imm, "$128,")
        add(Op(new_fn, "BR", "shiftim", mn, 64, ln, fop[4], None, MEM, 0, 128, True, False, None, False, new_asm, t))

    # 556.2: 8 blind AV saturating forms
    sat_targets = {
        ("vpaddsw", 128, "r"), ("vpsubsb", 256, "r"), ("vpsubsw", 128, "r"),
        ("vpmaddubsw", 128, "m"), ("vpmaddubsw", 256, "m"), ("vpmaddubsw", 256, "r"),
        ("vpmaddubsw", 512, "m"), ("vpmaddubsw", 512, "r"),
    }
    av_sat_seen = set()
    for t in AV.OPS:
        fn, mn, ln, sh, d, a, b, text = t
        key = (mn, ln, sh)
        if key in sat_targets and key not in av_sat_seen:
            av_sat_seen.add(key)
            w = 8 if mn == "vpmaddubsw" else (8 if mn.endswith("b") else 16)
            add(Op("ks_" + fn, "AV", "sat_" + sh, mn, w, ln, d, a, MEM if sh == "m" else b, 0, 0, False, False, None, False, text, t))

    # 556.3 & 556.4: 5 blind AW variable-shift forms
    var_targets = {("vpsrlvd", 128), ("vpsllvd", 128), ("vpsravd", 256), ("vpsllvd", 256), ("vpsrlvd", 256)}
    aw_var_seen = set()
    for t in AW.OPS:
        fn, mn, form, ln, d, a, b, imm, text = t
        if form == "v" and (mn, ln) in var_targets and (mn, ln) not in aw_var_seen:
            aw_var_seen.add((mn, ln))
            add(Op("ks_" + fn, "AW", "v", mn, 32, ln, d, a, b, 0, 0, False, False, None, False, text, t))

    # 556.5: 41 blind AV min/max forms (all w/d except vpminuw 128 r) + 6 BR {1toN} vpmin{u,s}d
    mm_mns = {"vpminud", "vpmaxsd", "vpminsd", "vpminsw", "vpmaxsw", "vpmaxuw", "vpminuw"}
    av_mm_seen = set()
    for t in AV.OPS:
        fn, mn, ln, sh, d, a, b, text = t
        key = (mn, ln, sh)
        if mn in mm_mns and key != ("vpminuw", 128, "r") and key not in av_mm_seen:
            av_mm_seen.add(key)
            w = 32 if mn.endswith("d") else 16
            add(Op("ks_" + fn, "AV", "mm_" + sh, mn, w, ln, d, a, MEM if sh == "m" else b, 0, 0, False, False, None, False, text, t))
    br_mm_seen = set()
    for t in BR.OPS:
        fn, mn, ln, w, fam, fop, text = t
        if mn in ("vpminud", "vpminsd") and (mn, ln) not in br_mm_seen:
            br_mm_seen.add((mn, ln))
            add(Op("ks_" + fn, "BR", "binm", mn, 32, ln, fop[4], fop[5], MEM, 0, 0, True, False, None, False, text, t))

    # 510.1 & 510.4 ({1toN} quadword compares/tests): 48 forms (12 pcmp non-const + 2 named + 2 ptest x 3 lengths)
    q_bcst = {}
    for src, src_ops in (("CJ", CJ.OPS), ("CQ", CQ.OPS)):
        for t in src_ops:
            bc = True if src == "CJ" else t.bc
            if not bc or t.w != 64 or t.fam not in ("pcmp", "named", "ptestm", "ptestnm"):
                continue
            if t.fam == "pcmp" and t.pred in (3, 7):
                continue
            key = (t.fam, t.pred, t.u, t.ln)
            if key not in q_bcst or (q_bcst[key][1].k != 0 and t.k == 0):
                q_bcst[key] = (src, t)
    for key in sorted(q_bcst, key=lambda k: (k[0], str(k[1]), k[2], k[3])):
        src, t = q_bcst[key]
        add(Op("ks_" + t.fn, src, t.fam, t.mn, t.w, t.ln, t.d, t.a, MEM, t.k, 0, True, False, t.pred, t.u, t.asm, t))

    # 510.2a & 510.3: blind eq/neq d/q forms across BX, CJ, CQ (excluding the 2 CW-covered forms)
    cw_covered = {("pcmp", 0, True, 32, 128, "r"), ("named", "eq", False, 64, 512, "r")}
    eq_map = {}
    for t in BX.OPS:
        fn, fam, pred, u, w, ln, d, a, b, k, text = t
        if w in (32, 64) and ((fam == "pcmp" and pred in (0, 4)) or (fam == "named" and pred == "eq")):
            sh = "m" if b is None else "r"
            key = (fam, pred, u, w, ln, sh)
            if key not in cw_covered and (key not in eq_map or (eq_map[key][1][9] != 0 and k == 0)):
                eq_map[key] = ("BX", t)
    for src, src_ops in (("CJ", CJ.OPS), ("CQ", CQ.OPS)):
        for t in src_ops:
            bc = True if src == "CJ" else t.bc
            if t.w in (32, 64) and ((t.fam == "pcmp" and t.pred in (0, 4)) or (t.fam == "named" and t.pred == "eq")):
                sh = "b" if bc else ("m" if t.b is None else "r")
                key = (t.fam, t.pred, t.u, t.w, t.ln, sh)
                if key not in cw_covered and key not in eq_map:
                    eq_map[key] = (src, t)
    for key in sorted(eq_map, key=lambda k: (k[0], str(k[1]), k[2], k[3], k[4], k[5])):
        src, t = eq_map[key]
        if src == "BX":
            fn, fam, pred, u, w, ln, d, a, b, k, text = t
            add(Op("ks_" + fn, "BX", fam, BX.mnemonic(fam, pred, u, w), w, ln, d, a, MEM if b is None else b, k, 0, False, False, pred, u, text, t))
        else:
            bc = True if src == "CJ" else t.bc
            add(Op("ks_" + t.fn, src, t.fam, t.mn, t.w, t.ln, t.d, t.a, MEM if (bc or t.b is None) else t.b, t.k, 0, bc, False, t.pred, t.u, t.asm, t))

    # 510.4 (BX .512 reg): also cover all 16 quadword compare/test families in BX .512 reg
    bx_q512 = {}
    for t in BX.OPS:
        fn, fam, pred, u, w, ln, d, a, b, k, text = t
        if w == 64 and ln == 512 and b is not None and fam in ("pcmp", "named", "ptestm", "ptestnm"):
            if fam == "pcmp" and pred in (3, 7):
                continue
            key = (fam, pred, u)
            if key not in bx_q512 or (bx_q512[key][9] != 0 and k == 0):
                bx_q512[key] = t
    for key in sorted(bx_q512, key=lambda k: (k[0], str(k[1]), k[2])):
        t = bx_q512[key]
        fn, fam, pred, u, w, ln, d, a, b, k, text = t
        add(Op("ks_" + fn, "BX", fam, BX.mnemonic(fam, pred, u, w), w, ln, d, a, b, k, 0, False, False, pred, u, text, t))

    # 510.2b: all 16 CE UNORD/ORD/UNORD_S/ORD_S forms (memory forms use disp=0 `(%rbx)` to match CJ.header_of)
    for t in CE.OPS:
        fn, w, ln, sh, pred, k, a, b, text = t
        if pred not in (3, 7, 19, 23):
            continue
        new_asm = text.replace("64(%rbx)", "(%rbx)") if sh == "m" else text
        add(Op("ks_" + fn, "CE", "fcmp_" + sh, "vcmppd" if w == 64 else "vcmpps", w, ln, k, a, MEM if sh == "m" else b, 0, 0, False, sh == "s", pred, False, new_asm, t))

    return ops


OPS = collect_ops()


def encode_all():
    import oracle_availability as OA
    out = {}
    need_clang = []
    for op in OPS:
        if op.src == "AW":
            old = AW.BYTES[op.old[0]]
            out[op.fn] = old if op.asm == op.old[-1] else old[:-2] + "%02x" % op.imm
        elif op.src == "BR":
            old = BR.BYTES[op.old[0]]
            out[op.fn] = old if op.asm == op.old[-1] else old[:-2] + "%02x" % op.imm
        elif op.src == "AV":
            out[op.fn] = AV.BYTES[op.old[0]]
        elif op.src == "BX":
            out[op.fn] = BX.BYTES[op.old[0]]
        elif op.src == "CJ":
            out[op.fn] = CJ.BYTES[op.old.fn]
        elif op.src == "CQ":
            out[op.fn] = CQ.BYTES[op.old.fn]
        elif op.src == "CE":
            if op.asm == op.old[-1]:
                out[op.fn] = CE.BYTES[op.old[0]]
            else:
                need_clang.append(op)
    if need_clang:
        got = OA.encode_forms([op.asm for op in need_clang])
        for op in need_clang:
            out[op.fn] = got[op.asm]
    return out


BYTES = encode_all()
PLANT_ROW = OPS[0].fn + "_0"


# ── DERIVATION 1: FROM-SCRATCH SDM VOL. 2 TEXTBOOK (with optional wrong-rule fault) ──────────────────────────────────
def sdm_textbook(op, seeds, kseed, mem, fault=None):
    regs = {r: bytes(seeds[r]) for r in REGS}
    ks = list(kseed)
    w, ln = op.w, op.ln
    n = ln // w
    mx_in, mx_out = 0x1f80, 0x1f80

    if op.src == "CE":
        xs = unpack(seeds[op.a], w, n)
        ys = unpack(mem if op.b == MEM else seeds[op.b], w, n)
        res, ie = 0, False
        for i, (x, y) in enumerate(zip(xs, ys)):
            un = is_fp_nan(x, w, fault) or is_fp_nan(y, w, fault)
            t = un if op.pred in (3, 19) else (not un)
            if t:
                res |= 1 << i
            if not op.sae:
                if op.pred in (19, 23):
                    if is_fp_nan(x, w) or is_fp_nan(y, w):
                        ie = True
                elif is_fp_snan(x, w) or is_fp_snan(y, w):
                    ie = True
        ks[op.d] = res
        mx_out = 0x1f81 if ie else 0x1f80
        return regs, ks, (mx_in, mx_out)

    if op.src in ("BX", "CJ", "CQ"):
        xs = unpack(seeds[op.a], w, n)
        if op.bc:
            b0 = unpack(mem, w, 1)[0]
            ys = [b0] * n
        else:
            ys = unpack(mem if op.b == MEM else seeds[op.b], w, n)
        mask = kseed[op.k] if op.k else M64
        signed = op.kind in ("pcmp", "named") and not op.u
        res = 0
        for i, (xu, yu) in enumerate(zip(xs, ys)):
            ew, x, y = w, xu, yu
            if fault == "low32":
                ew, x, y = 32, xu & 0xffffffff, yu & 0xffffffff
            elif fault == "high32":
                ew, x, y = 32, xu >> 32, yu >> 32
            elif fault and fault.startswith("drop_byte_"):
                k_b = int(fault.rsplit("_", 1)[1])
                x, y = drop_byte(xu, k_b), drop_byte(yu, k_b)
            if op.kind in ("ptestm", "ptestnm"):
                bit = (x & y) != 0
                if op.kind == "ptestnm":
                    bit = not bit
            elif fault in ("fp_eq", "nan_only", "pm0_equal"):
                if fault == "fp_eq":
                    eq = fp_eq_bits(ew, x, y)
                elif fault == "nan_only":
                    eq = False if (is_fp_nan(x, ew) or is_fp_nan(y, ew)) else (x == y)
                else:
                    eq = (x == y) or (((x | y) & ((1 << (ew - 1)) - 1)) == 0)
                is_eq = (op.kind == "named" and op.pred == "eq") or (op.kind == "pcmp" and op.pred == 0)
                bit = eq if is_eq else (not eq)
            else:
                xv = signed_val(x, ew) if signed else x
                yv = signed_val(y, ew) if signed else y
                if op.kind == "named":
                    bit = (xv == yv) if op.pred == "eq" else (xv > yv)
                else:
                    p = op.pred
                    bit = (xv == yv and (p & 3) in (0, 2)) or (xv < yv and (p & 3) in (1, 2))
                    if p > 3:
                        bit = not bit
            if bit and ((mask >> i) & 1):
                res |= 1 << i
        ks[op.d] = res
        return regs, ks, (mx_in, mx_out)

    # Vector destination (AV, AW, BR)
    if op.kind in ("i", "im", "dq", "dqm", "shiftim"):
        if op.kind in ("dq", "dqm"):
            # 128-bit lane byte shift
            src_b = mem if op.b == MEM else seeds[op.a]
            c = op.imm
            if fault == "imm_7bit":
                c = c & 0x7f
            elif fault == "imm_mod2w":
                c = c % 32
            lanes = []
            for j in range(ln // 128):
                chunk = src_b[16 * j:16 * (j + 1)]
                if c >= 16:
                    lanes.append(bytes(16))
                elif op.mn == "vpslldq":
                    lanes.append(bytes(c) + chunk[:16 - c])
                else:
                    lanes.append(chunk[c:] + bytes(c))
            out = b"".join(lanes) + bytes(64 - ln // 8)
            regs[op.d] = out
            return regs, ks, (mx_in, mx_out)
        # Element immediate shift
        if op.bc:
            b0 = unpack(mem, 64, 1)[0]
            xs = [b0] * n
        else:
            src_b = mem if op.kind == "im" else seeds[op.a]
            xs = unpack(src_b, w, n)
        c = op.imm
        if fault == "imm_7bit":
            c = c & 0x7f
        elif fault == "imm_mod2w":
            c = c % (2 * w)
        kind = AW.ESHIFT[op.mn][0]
        res = []
        for x in xs:
            if kind == "sll":
                res.append(0 if c >= w else (x << c))
            elif kind == "srl":
                res.append(0 if c >= w else (x >> c))
            else:
                sx = signed_val(x, w)
                res.append((sx >> min(c, w - 1)))
        regs[op.d] = pack(res, w)
        return regs, ks, (mx_in, mx_out)

    if op.kind == "v":
        xs = unpack(seeds[op.a], 32, n)
        cs = unpack(seeds[op.b], 32, n)
        kind = AW.VSHIFT[op.mn]
        res = []
        for x, c in zip(xs, cs):
            if fault == "cnt_low8":
                c = c & 0xff
            if kind == "sll":
                if fault == "gt32":
                    res.append(0 if c > 32 else ((x << (c & 31)) & 0xffffffff))
                else:
                    res.append(0 if c >= 32 else ((x << c) & 0xffffffff))
            elif kind == "srl":
                if fault == "gt32":
                    res.append(0 if c > 32 else (x >> (c & 31)))
                else:
                    res.append(0 if c >= 32 else (x >> c))
            else:
                res.append(signed_val(x, 32) >> min(c, 31))
        regs[op.d] = pack(res, 32)
        return regs, ks, (mx_in, mx_out)

    if op.kind.startswith("sat_"):
        x_b, y_b = seeds[op.a], (mem if op.b == MEM else seeds[op.b])
        if op.mn == "vpmaddubsw":
            xs = unpack(x_b, 8, ln // 8, False)
            ys = unpack(y_b, 8, ln // 8, True)
            out = [sdm_sat(xs[2 * i] * ys[2 * i] + xs[2 * i + 1] * ys[2 * i + 1], -32768, 32767, fault) for i in range(ln // 16)]
            regs[op.d] = pack(out, 16)
        elif op.mn == "vpaddsw":
            xs, ys = unpack(x_b, 16, ln // 16, True), unpack(y_b, 16, ln // 16, True)
            regs[op.d] = pack([sdm_sat(x + y, -32768, 32767, fault) for x, y in zip(xs, ys)], 16)
        elif op.mn == "vpsubsb":
            xs, ys = unpack(x_b, 8, ln // 8, True), unpack(y_b, 8, ln // 8, True)
            regs[op.d] = pack([sdm_sat(x - y, -128, 127, fault) for x, y in zip(xs, ys)], 8)
        elif op.mn == "vpsubsw":
            xs, ys = unpack(x_b, 16, ln // 16, True), unpack(y_b, 16, ln // 16, True)
            regs[op.d] = pack([sdm_sat(x - y, -32768, 32767, fault) for x, y in zip(xs, ys)], 16)
        return regs, ks, (mx_in, mx_out)

    # Min / Max (AV + BR)
    is_min = op.mn.startswith("vpmin")
    is_signed = op.mn[-2] == "s"
    xs = unpack(seeds[op.a], w, n)
    if op.bc:
        b0 = unpack(mem, w, 1)[0]
        ys = [b0] * n
    else:
        ys = unpack(mem if op.b == MEM else seeds[op.b], w, n)
    out = []
    for x, y in zip(xs, ys):
        if fault in ("hi_strict", "hi_nonstrict"):
            hw = w // 2
            hx = signed_val(x >> hw, hw) if is_signed else (x >> hw)
            hy = signed_val(y >> hw, hw) if is_signed else (y >> hw)
            if fault == "hi_strict":
                pick_x = (hx < hy) if is_min else (hx > hy)
            else:
                pick_x = (hx <= hy) if is_min else (hx >= hy)
            out.append(x if pick_x else y)
        else:
            xv = signed_val(x, w) if is_signed else x
            yv = signed_val(y, w) if is_signed else y
            pick_x = (xv < yv) if is_min else (xv > yv)
            out.append(x if pick_x else y)
    regs[op.d] = pack(out, w)
    return regs, ks, (mx_in, mx_out)


# ── DERIVATION 2: THE SEALED SETS' OWN TEXTBOOKS ─────────────────────────────────────────────────────────────────────
def sealed_textbook(op, seeds, kseed, mem):
    if op.src == "AV":
        buf = bytearray(AV.REF)
        buf[AV.MID:AV.MID + 64] = mem
        z = bytes(AV.step(op.old, {r: seeds[r] for r in REGS}, bytes(buf), 0)[0][op.d])
        return z, None
    if op.src == "AW":
        t = op.old[:7] + (op.imm if op.old[2] != "v" else None,) + op.old[8:]
        z = bytes(AW.step(t, {r: seeds[r] for r in REGS}, 0, mem)[0][op.d])
        return z, None
    if op.src == "BR":
        fn, mn, ln, w, fam, fop, text = op.old
        if fam == "AW":
            fop = fop[:7] + (op.imm,) + fop[8:]
        t = (fn, mn, ln, w, fam, fop, op.asm)
        buf = bytearray(BR.REF)
        buf[BR.MID:BR.MID + 64] = mem
        old_ref = BR.REF
        try:
            BR.REF = bytes(buf)
            z = bytes(BR.textbook(t, {r: seeds[r] for r in REGS}, 0)[0][op.d])
        finally:
            BR.REF = old_ref
        return z, None
    if op.src == "BX":
        t = op.old[:8] + (MEM if op.b == MEM else op.b,) + op.old[9:]
        return BX.textbook(t, {**seeds, MEM: mem}, kseed), None
    if op.src in ("CJ", "CQ"):
        if op.bc:
            return CJ.textbook(op.old, seeds, kseed, mem, 0)[1][op.d], None
        t = (op.old.fn, op.old.fam, op.old.pred, op.old.u, op.old.w, op.old.ln, op.old.d, op.old.a, MEM if op.b == MEM else op.b, op.old.k, op.asm)
        return BX.textbook(t, {**seeds, MEM: mem}, kseed), None
    if op.src == "CE":
        w, n = op.w, op.ln // op.w
        xs = unpack(seeds[op.a], w, n)
        ys = unpack(mem if op.b == MEM else seeds[op.b], w, n)
        res, fl = 0, 0
        for i, (x, y) in enumerate(zip(xs, ys)):
            v, f = AJ.lane_table(op.pred, w, x, y)
            if v:
                res |= 1 << i
            fl |= f
        wmx = 0x1f80 | (0 if op.sae else fl)
        return res, wmx
    raise SystemExit("unknown src %s" % op.src)


# ── BUILD DETERMINISTIC SHARPER ROWS ─────────────────────────────────────────────────────────────────────────────────
def seed_bg(tag):
    rnd = random.Random("ks_bg_" + tag)
    seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
    kseed = [rnd.getrandbits(64) for _ in range(8)]
    return seeds, kseed, rnd


def put_lanes(vals, w, ln, bg):
    n = ln // w
    base = list(unpack(bg, w, 512 // w))
    for i, v in enumerate(vals):
        if i < n:
            base[i] = v & ((1 << w) - 1)
    return pack(base, w)


def make_rows_for(op):
    """Returns [(suffix, seeds, kseed, mem, faults_expected_to_fail)]."""
    out = []

    # 556.1: imm8=128
    if op.kind in ("i", "im", "dq", "dqm", "shiftim"):
        seeds, kseed, _ = seed_bg(op.fn)
        mem = bytes(64)
        if op.kind in ("dq", "dqm"):
            l0 = bytearray(16)
            l0[0], l0[15] = 0x01, 0x80
            buf = bytes(l0) * (op.ln // 128) + bytes(64 - op.ln // 8)
            if op.b == MEM:
                mem = buf
            else:
                seeds[op.a] = buf
        else:
            w = op.w
            v0 = (1 << (w - 1)) | 1
            v1 = 1
            if op.bc:
                mem = pack([v0], 64)
            elif op.b == MEM:
                mem = pack([v0, v1], w)
            else:
                seeds[op.a] = pack([v0, v1], w)
        out.append(("0", seeds, kseed, mem, ["imm_7bit", "imm_mod2w"]))
        return out

    # 556.2: one-sided saturation (both hi and lo overflow/underflow in one row!)
    if op.kind.startswith("sat_"):
        seeds, kseed, _ = seed_bg(op.fn)
        mem = bytes(64)
        if op.mn == "vpmaddubsw":
            # L0 (bytes 0..1): (ff,ff) * (80,80) = -65280 -> -32768 (kills sat_hi_only)
            # L1 (bytes 2..3): (ff,ff) * (7f,7f) = +64770 -> +32767 (kills sat_lo_only)
            xa = [0xff, 0xff, 0xff, 0xff]
            yb = [0x80, 0x80, 0x7f, 0x7f]
            seeds[op.a] = pack(xa, 8)
            if op.b == MEM:
                mem = pack(yb, 8)
            else:
                seeds[op.b] = pack(yb, 8)
        elif op.mn == "vpaddsw":
            seeds[op.a] = pack([0x8000, 0x7fff], 16)
            seeds[op.b] = pack([0xffff, 0x0001], 16)
        elif op.mn == "vpsubsb":
            seeds[op.a] = pack([0x80, 0x7f], 8)
            seeds[op.b] = pack([0x01, 0xff], 8)
        elif op.mn == "vpsubsw":
            seeds[op.a] = pack([0x7fff, 0x8000], 16)
            seeds[op.b] = pack([0xffff, 0x0001], 16)
        out.append(("0", seeds, kseed, mem, ["sat_hi_only", "sat_lo_only"]))
        return out

    # 556.3 & 556.4: variable shift counts (low8 and c>32)
    if op.kind == "v":
        seeds, kseed, _ = seed_bg(op.fn)
        if op.mn == "vpsravd":
            seeds[op.a] = pack([0x80000001, 0x12345678], 32)
            seeds[op.b] = pack([0x00000100, 0x00000100], 32)
            out.append(("0", seeds, kseed, bytes(64), ["cnt_low8"]))
        else:
            seeds[op.a] = pack([0x12345678, 0x80000001], 32)
            seeds[op.b] = pack([0x00000100, 0x00000020], 32)
            out.append(("0", seeds, kseed, bytes(64), ["cnt_low8", "gt32"]))
        return out

    # 556.5: min/max high-half ordering
    if op.kind.startswith("mm_") or op.kind == "binm":
        seeds, kseed, _ = seed_bg(op.fn)
        mem = bytes(64)
        if op.bc:
            mem = pack([0x7fff0002], 32)
            seeds[op.a] = pack([0x7fff0001, 0x7fff0003], 32)
        elif op.w == 32:
            seeds[op.a] = pack([0x7fff0001, 0x00000002], 32)
            yb = pack([0x7fff0002, 0x00000001], 32)
            if op.b == MEM:
                mem = yb
            else:
                seeds[op.b] = yb
        else:
            seeds[op.a] = pack([0x7f01, 0x0002], 16)
            yb = pack([0x7f02, 0x0001], 16)
            if op.b == MEM:
                mem = yb
            else:
                seeds[op.b] = yb
        out.append(("0", seeds, kseed, mem, ["hi_strict", "hi_nonstrict"]))
        return out

    # 510.2b: CE FP UNORD/ORD/UNORD_S/ORD_S with default quiet NaN
    if op.src == "CE":
        seeds, kseed, _ = seed_bg(op.fn)
        kseed[op.d] = M64
        qnan = 0x7FF8000000000000 if op.w == 64 else 0x7FC00000
        one = 0x3FF0000000000000 if op.w == 64 else 0x3F800000
        n = op.ln // op.w
        xa = [qnan] + [one] * (n - 1)
        yb = [one, qnan] + [one] * (n - 2)
        seeds[op.a] = pack(xa, op.w)
        mem = pack(yb, op.w) if op.b == MEM else bytes(64)
        if op.b != MEM:
            seeds[op.b] = pack(yb, op.w)
        out.append(("0", seeds, kseed, mem, ["is_nan_low_elem", "is_nan_low_frac"]))
        return out

    # 510.1 / 510.2a / 510.3 / 510.4 (BX / CJ / CQ)
    is_eq_neq = (op.kind == "pcmp" and op.pred in (0, 4)) or (op.kind == "named" and op.pred == "eq")

    # (a) 510.1 / 510.4 for quadword compares/tests ({1toN} at all lengths, and BX .512 reg)
    if op.w == 64 and (op.bc or (op.src == "BX" and op.ln == 512 and op.b != MEM)):
        seeds, kseed, _ = seed_bg(op.fn + "_q")
        kseed[op.d] = M64
        if op.k:
            kseed[op.k] = M64
        mem = bytes(64)
        if op.ln == 512:
            # 8-byte isolation pattern (subsumes low32, high32, and all drop_byte_0..7!)
            if op.kind in ("ptestm", "ptestnm"):
                b_val = 0x0101010101010101
                xa = [1 << (8 * j) for j in range(8)]
            elif op.kind == "pcmp" and op.pred in (1, 5):  # lt / nlt
                b_val = 0x1010101010101010
                xa = [b_val - (1 << (8 * j)) for j in range(8)]
            else:
                b_val = 0x1010101010101010
                xa = [b_val + (1 << (8 * j)) for j in range(8)]
            seeds[op.a] = pack(xa, 64)
            yb = pack([b_val] * 8, 64)
            if op.b == MEM:
                mem = yb
            else:
                seeds[op.b] = yb
            faults = ["low32", "high32"] + ["drop_byte_%d" % j for j in range(8)]
            out.append(("b8", seeds, kseed, mem, faults))
        else:
            # .128 / .256 {1toN}: 2-lane pattern kills low32 + high32
            n = op.ln // 64
            if op.kind in ("ptestm", "ptestnm"):
                b_val = 0x0000000100000001
                xa = [0x0000000000000001, 0x0000000100000000] + [0] * (n - 2)
            elif op.kind == "pcmp" and op.pred in (1, 5):
                b_val = 0x1000000000000002
                xa = [b_val - 1, b_val - (1 << 32)] + [b_val] * (n - 2)
            else:
                b_val = 0x1000000000000002
                xa = [b_val + 1, b_val + (1 << 32)] + [b_val] * (n - 2)
            seeds[op.a] = pack(xa, 64)
            mem = pack([b_val], 64)
            out.append(("lh", seeds, kseed, mem, ["low32", "high32"]))

    # (b) 510.2a & 510.3 for eq/neq d/q forms
    if is_eq_neq and op.w in (32, 64):
        qnan = 0x7FC00000 if op.w == 32 else 0x7FF8000000000000
        neg0 = 0x80000000 if op.w == 32 else 0x8000000000000000
        n = op.ln // op.w
        if op.bc:
            # Row A: B = qNaN
            sA, kA, _ = seed_bg(op.fn + "_qn")
            kA[op.d] = M64
            if op.k:
                kA[op.k] = M64
            sA[op.a] = pack([qnan] + [1] * (n - 1), op.w)
            out.append(("qn", sA, kA, pack([qnan], op.w), ["fp_eq", "nan_only"]))
            # Row B: B = -0
            sB, kB, _ = seed_bg(op.fn + "_z0")
            kB[op.d] = M64
            if op.k:
                kB[op.k] = M64
            sB[op.a] = pack([0] + [1] * (n - 1), op.w)
            out.append(("z0", sB, kB, pack([neg0], op.w), ["fp_eq", "pm0_equal"]))
        else:
            # Combined reg/mem row: L0=(qNaN, qNaN), L1=(0, -0), rest=(1, 1)
            sC, kC, _ = seed_bg(op.fn + "_fp")
            kC[op.d] = M64
            if op.k:
                kC[op.k] = M64
            sC[op.a] = pack([qnan, 0] + [1] * (n - 2), op.w)
            yb = pack([qnan, neg0] + [1] * (n - 2), op.w)
            mem = yb if op.b == MEM else bytes(64)
            if op.b != MEM:
                sC[op.b] = yb
            out.append(("fp", sC, kC, mem, ["fp_eq", "nan_only", "pm0_equal"]))

    assert out, "no rows built for %s" % op.fn
    return out


def build():
    ROWS.clear()
    for op in OPS:
        for suf, seeds, kseed, mem, faults in make_rows_for(op):
            nm = "%s_%s" % (op.fn, suf)
            want = sdm_textbook(op, seeds, kseed, mem)
            s_val, s_mx = sealed_textbook(op, seeds, kseed, mem)
            got = want[1][op.d] if is_kdst(op) else want[0][op.d]
            if got != s_val or (s_mx is not None and want[2][1] != s_mx):
                raise SystemExit("⛔ the two derivations disagree on %s: sdm=%r sealed=(%r, %r)" % (nm, (got, want[2]), s_val, s_mx))
            f = 0x8d5 if (len(ROWS) % 2 == 0) else 0
            ROWS.append((nm, op, 0, seeds, kseed, f, mem, want, faults))


def refuse_wrong():
    bad = []
    tested = 0
    for nm, op, _off, seeds, kseed, _f, mem, want, faults in ROWS:
        right = want[1][op.d] if is_kdst(op) else want[0][op.d]
        for flt in faults:
            tested += 1
            w_flt = sdm_textbook(op, seeds, kseed, mem, fault=flt)
            got = w_flt[1][op.d] if is_kdst(op) else w_flt[0][op.d]
            if got == right:
                bad.append((nm, op.asm, flt))
    return tested, bad


def header(plant=False, plant_op=False):
    out = [
        "/* GENERATED by hwprobe/mk_evexks_rows.py%s. Do not edit. */" % "".join(
            f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on),
        "#if defined KF_ECX7 || !defined KF_ZOUT",
        '#error "evexks rows expect registers and name no CPUID bit: -DKF_ZOUT alone"',
        "#endif",
    ]
    for op in OPS:
        out += ["void %s(struct kfio *, unsigned char *);" % op.fn, "extern const unsigned char %s_at[];" % op.fn]
    ks = lambda v: ", ".join("0x%016xULL" % x for x in v)  # noqa: E731
    out.append("static const struct kfrow KFROWS[] = {")
    for nm, op, off, seeds, kseed, f, mem, want, _faults in ROWS:
        kw = list(want[1])
        wz = {r: bytearray(want[0][r]) for r in REGS}
        mx = want[2]
        d = op.d if is_kdst(op) else op.k
        if plant and nm == PLANT_ROW:
            if is_kdst(op):
                kw[op.d] ^= 1
            else:
                wz[op.d][0] ^= 1
        out.append('  {"%s", %s, 0x%03x, %d, 0x%04x, 0x%04x, {%s}, {%s}, {%s}, %d, 64, {%s}, {%s}, %d},' % (
            nm, op.fn, f, d, mx[0], mx[1], q_u64(b"".join(seeds[r] for r in REGS)), ks(kseed), ks(kw),
            MID + off, q_u64(mem), q_u64(b"".join(bytes(wz[r]) for r in REGS)), off))
    out += ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op.fn])
        if plant_op and i == 0:
            bb[-1] ^= 1
        out.append('  {"%s", %s_at, %d, {%s}},' % (op.fn, op.fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(out + ["};"]) + "\n"


def asm():
    return CJ.asm_of("evexks", "D814 set CX: sharper rows for EVEX forms that are in the model", OPS, BYTES)


# ── LEAN PINS GENERATOR ──────────────────────────────────────────────────────────────────────────────────────────────
BEGIN = "-- ⟦D814 SET-CX PINS BEGIN — GENERATED by hwprobe/mk_evexks_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦D814 SET-CX PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsEvexKs.lean")
EA = "{ base := some .rbx }"


def lean_term(op, vk, sp):
    import mk_evexa_anchors as AA
    el, var, dq = sp
    l = AA.LEN[op.ln]
    if op.src == "AV":
        if op.b == MEM:
            return ".evex (.binm .%s %s (%s) (%s) %s)" % (vk[op.mn], l, AA.ZREG[op.d], AA.ZREG[op.a], EA)
        return ".evex (.bin .%s %s (%s) (%s) (%s))" % (vk[op.mn], l, AA.ZREG[op.d], AA.ZREG[op.a], AA.ZREG[op.b])
    if op.src == "AW":
        if op.kind == "i":
            o, w = el[op.mn]
            return ".evex (.shifti .%s .%s %s (%s) (%s) %d)" % (o, w, l, AA.ZREG[op.d], AA.ZREG[op.a], op.imm)
        if op.kind == "im":
            o, w = el[op.mn]
            return ".evex (.shiftim .%s .%s %s (%s) %s %d)" % (o, w, l, AA.ZREG[op.d], EA, op.imm)
        if op.kind == "dq":
            return ".evex (.shiftdq %s %s (%s) (%s) %d)" % ("true" if dq[op.mn] else "false", l, AA.ZREG[op.d], AA.ZREG[op.a], op.imm)
        if op.kind == "dqm":
            return ".evex (.shiftdqm %s %s (%s) %s %d)" % ("true" if dq[op.mn] else "false", l, AA.ZREG[op.d], EA, op.imm)
        return ".evex (.shiftv .%s %s (%s) (%s) (%s))" % (var[op.mn], l, AA.ZREG[op.d], AA.ZREG[op.a], AA.ZREG[op.b])
    if op.src == "BR":
        if op.kind == "shiftim":
            o, w = el[op.mn]
            return ".evexb (.shiftim .%s .%s %s (%s) %s %d)" % (o, w, l, AA.ZREG[op.d], EA, op.imm)
        return ".evexb (.binm .%s %s (%s) (%s) %s)" % (vk[op.mn], l, AA.ZREG[op.d], AA.ZREG[op.a], EA)
    if op.src == "BX":
        return ".kcmp .k%d (%s)" % (op.k, BX.kcmp_term(op.old))
    if op.src in ("CJ", "CQ"):
        c = BX.kcmp_term((op.fn, op.kind, op.pred, op.u, op.w, op.ln, op.d, op.a, None if (op.bc or op.b == MEM) else op.b, op.k, ""))
        return ".kbcst (.cmp .k%d (%s))" % (op.k, c) if op.bc else ".kcmp .k%d (%s)" % (op.k, c)
    if op.src == "CE":
        dbl = "true" if op.w == 64 else "false"
        if op.b == MEM:
            return ".kcmp .k0 (.fcmpm %s 0x%02x %s .k%d (%s) %s)" % (dbl, op.pred, l, op.d, AA.ZREG[op.a], EA)
        return ".kcmp .k0 (.fcmp %s 0x%02x %s %s .k%d (%s) (%s))" % (dbl, op.pred, "true" if op.sae else "false", l, op.d, AA.ZREG[op.a], AA.ZREG[op.b])
    raise SystemExit("no lean term for %s" % op.fn)


def anchors_block():
    import mk_evexa_anchors as AA
    import mk_evexs_anchors as AS
    vk, sp = AA.vbin_kinds(), AS.spellings()
    lines = [BEGIN]
    for op in OPS:
        n = len(BYTES[op.fn]) // 2
        rows = [r for r in ROWS if r[1].fn == op.fn]
        if op.src == "CE":
            ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64", "BitVec 32"] + ["BitVec 64"] * 8 + ["BitVec 512", "BitVec 64", "BitVec 32"])
            lines += ["", "set_option maxRecDepth 8000 in", "theorem ks_%s_pins :" % op.fn[3:],
                      "  ([  -- all %d of hwprobe's %s rows · %s · x86isa refuses it" % (len(rows), op.fn, op.asm)]
            for i, (nm, _op, _off, seeds, kseed, f, mem, want, _faults) in enumerate(rows):
                lines.append("    (%s, 0x%03x, 0x%04x, %s, %s, 0x%016x, 0x%04x)%s  -- %s" % (
                    ", ".join(AA.hx(seeds[r]) for r in REGS), f, want[2][0], ", ".join("0x%016x" % v for v in kseed),
                    AA.hx(mem), want[1][op.d], want[2][1], "," if i + 1 < len(rows) else "", nm))
            lines += ["  ] : List (%s)).all" % ty,
                      "    (fun (z1, z2, z3, z17, z18, z19, f, mx, k0, k1, k2, k3, k4, k5, k6, k7, mi, w, wmx) =>",
                      "      let s := ksFpPre z1 z2 z3 z17 z18 z19 f mx { k0, k1, k2, k3, k4, k5, k6, k7 } mi",
                      "      ksFpAgrees (step ⟨%s, %d⟩ s) s %d { s.kmask with k%d := w } wmx) = true := by decide" % (lean_term(op, vk, sp), n, n, op.d)]
        else:
            kd = is_kdst(op)
            ty = " × ".join(["BitVec 512"] * 6 + ["BitVec 64", "Nat"] + ["BitVec 64"] * 8 + ["BitVec 512", "BitVec 64" if kd else "BitVec 512"])
            lines += ["", "set_option maxRecDepth 8000 in", "theorem ks_%s_pins :" % op.fn[3:],
                      "  ([  -- all %d of hwprobe's %s rows · %s · x86isa refuses it" % (len(rows), op.fn, op.asm)]
            for i, (nm, _op, off, seeds, kseed, f, mem, want, _faults) in enumerate(rows):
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
    if not os.path.exists(ANCHORS):
        return False, "Tests/AnchorsEvexKs.lean is absent"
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
    say(len({op.fn for op in OPS}) == len(OPS) and len({r[0] for r in ROWS}) == len(ROWS),
        "%d rows across %d functions, every name its own" % (len(ROWS), len(OPS)))
    tested, bad = refuse_wrong()
    say(tested > 0 and not bad, "every planted wrong rule refused (%d form-fault checks, %d missed)" % (tested, len(bad)))
    got = OA.encode_forms([op.asm for op in OPS])
    diffs = [(op.fn, op.asm, BYTES[op.fn], got.get(op.asm)) for op in OPS if got.get(op.asm) != BYTES[op.fn]]
    say(not diffs, "instruction bytes match clang on all %d functions (%d diffs)" % (len(OPS), len(diffs)))
    try:
        committed = open(os.path.join(HERE, "evexks_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "committed evexks_ops.S equals `--asm`")
    ok_a, msg_a = anchors_check()
    say(ok_a, msg_a)
    print("✅ mk_evexks_rows selftest" if ok else "⛔ mk_evexks_rows selftest FAILED")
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
        print("mk_evexks_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--summary" in argv:
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        tested, bad = refuse_wrong()
        print("refuse-wrong: %d form-fault checks, %d missed" % (tested, len(bad)))
        for b in bad[:20]:
            print("  MISSED:", b)
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
