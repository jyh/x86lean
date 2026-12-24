#!/usr/bin/env python3
"""hwprobe/mk_ksel_rows.py — D574 set BY (Z2-5a step 1b): a BLEND SELECTED BY A MASK and a MASK INTO A VECTOR on silicon.

WHAT IT REFEREES. `stepKSel` (X86/Semantics.lean, D574 §2): VPBLENDM{B,W,D,Q} and VBLENDMP{S,D} (element j of DEST is
SRC2's where bit j of the write mask is set, every element when there is none, else SRC1's, or zero under `{z}`),
VPMOVM2{B,W,D,Q} (element j all ones where bit j of the source k is set, else zero) and VPBROADCASTMW2D / VPBROADCASTMB2Q
(the source k's low 16 or 8 bits, zero-extended, in every doubleword or quadword), each writing bits 511:len of DEST
zero. x86isa refuses every EVEX encoding (D481 §1), so a processor is the only referee.

THE ROWS (D574 §2.5). Each of the six blends at EVEX.512 under a write mask, zero-masked, and with no write mask (k0); at
.256 and .128 under a write mask; at .512 with a memory source at `(%rbx)`; two aliasing blend rows (DEST = SRC1, and
DEST = SRC2, the demand's own `vblendmpd %zmm2, %zmm5, %zmm2 {%k4}`). VPMOVM2* on each width at each length, and
VPBROADCASTM* at each length, the source k rotating through k0-k7 (k0 as a SOURCE is a register like any other: only
EVEX.aaa = 0 means "no write mask"). Each write mask is HIGH (set BW's: an irregular pattern below len/w and every bit at
and above it set); each F7 source k carries bits at and above len/w (VPMOVM2*) or above its field (VPBROADCASTM*), which
no form may read; DEST is seeded with neither source's value, so a model that keeps DEST reads DIFF.

THE EXPECTATION, derived independently of the Lean model: `textbook` below is written from the SDM's Operation sections
(VPBLENDMB/VPBLENDMW, VPBLENDMD/VPBLENDMQ, VBLENDMPS/VBLENDMPD: `IF k1[j] OR *no writemask* THEN DEST[i+w-1:i] :=
SRC2[i+w-1:i] ELSE IF *merging-masking* THEN DEST := SRC1 ELSE DEST := 0`; VPMOVM2B/W/D/Q: `IF SRC[j] THEN DEST := -1
ELSE DEST := 0`; VPBROADCASTMB2Q/VPBROADCASTMW2D: `DEST[i+63:i] := ZeroExtend(SRC[7:0])`, `DEST[i+31:i] :=
ZeroExtend(SRC[15:0])`; each `DEST[MAXVL-1:VL] := 0`). The model's `maskSelect`, `elemMask` and `bcstmBits` are never
read. The wrong models of D574 P3 must each disagree on named rows (`--refuse-wrong`).

THE BYTES have two origins: clang's assembly of each row's text (`--bytes` writes the BYTES block below, re-assembled by
the selftest, never typed); and, read off those bytes against the row, EVEX P2's `aaa`, `z` and `L'L`, the map (0F38),
the prefix (66 for the blends, F3 for F7), the opcode and EVEX.W (the SDM's, by mnemonic). clang refuses a write mask on
an F7 form, and drops a `{z}` that has no write mask (it emits z = 0), so neither is a row: the model halts both (#UD; the
second by reading: XED's source names the shape `XED_ERROR_BAD_EVEX_Z_NO_MASKING`; its decoder is not run), and that is
declared, not refereed.

THE FRAME is set BW's (`mk_evexk_rows.frame()`: set AT's six ZMM registers, the flags and the buffer, with k0-k7 seeded and
read back), and so are the probe's structs (`mk_evexk_rows.structs()`): set BY's rows, like set BW's, write one vector
register and no k register. The probe is `ksel_probe.c`, set BW's with the guard widened by AVX512DQ (VPMOVM2D/Q) and
AVX512CD (VPBROADCASTM*).

NOT READ: a fault; a broadcast (`{1toN}`: the one demand instance, `vpblendmd` with `{1to4}`, waits for Z4's reader on a
masked blend); a `{z}` with no write mask, and an F7 form under a write mask (#UD in the model; clang assembles neither).

Usage: mk_ksel_rows.py [--plant | --plant-op | --summary | --refuse-wrong | --asm | --bytes | --anchors | --check |
                       --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the buffer, q()
import mk_evexk_rows as BW  # noqa: E402  set BW: the k frame, the masks, the structs

REGS, REF, MID = AT.REGS, AT.REF, AT.MID
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
SZ = {8: "b", 16: "w", 32: "d", 64: "q"}
M64 = (1 << 64) - 1
# (mnemonic, element width, the model's BlendM). SDM opcodes (map 0F38, prefix 66): VPBLENDMB/W 66, VPBLENDMD/Q 64,
# VBLENDMPS/PD 65; EVEX.W1 at w, q and pd.
BLENDS = (("vpblendmb", 8, "b"), ("vpblendmw", 16, "w"), ("vpblendmd", 32, "d"), ("vpblendmq", 64, "q"),
          ("vblendmps", 32, "ps"), ("vblendmpd", 64, "pd"))
# SDM opcode and EVEX.W by mnemonic. F7 (map 0F38, prefix F3): VPMOVM2B/W 28, VPMOVM2D/Q 38 (W1 at w and q);
# VPBROADCASTMW2D 3A (W0), VPBROADCASTMB2Q 2A (W1).
OPC = {"vpblendmb": (0x66, 0), "vpblendmw": (0x66, 1), "vpblendmd": (0x64, 0), "vpblendmq": (0x64, 1),
       "vblendmps": (0x65, 0), "vblendmpd": (0x65, 1), "vpmovm2b": (0x28, 0), "vpmovm2w": (0x28, 1),
       "vpmovm2d": (0x38, 0), "vpmovm2q": (0x38, 1), "vpbroadcastmw2d": (0x3A, 0), "vpbroadcastmb2q": (0x2A, 1)}
TRIPLES = ((18, 17, 19), (3, 1, 2), (2, 3, 17), (19, 18, 1))  # (DEST, SRC1 = EVEX.vvvv, SRC2 = ModRM.rm), rotating


def ops():
    """(fn, fam, mnemonic, w, len, dst, src1, src2 or None, source k or None, write mask or 0, z, asm)."""
    plan = []
    for mn, w, _k in BLENDS:
        plan += [("blend", mn, w, 512, "m", False), ("blend", mn, w, 512, "z", False), ("blend", mn, w, 512, "-", False),
                 ("blend", mn, w, 256, "m", False), ("blend", mn, w, 128, "m", False), ("blend", mn, w, 512, "m", True)]
    plan += [("blend", "vpblendmb", 8, 512, "m", "dst=src1"), ("blend", "vblendmpd", 64, 512, "m", "dst=src2")]
    for w in (8, 16, 32, 64):
        for ln in (512, 256, 128):
            plan.append(("pmovm2", "vpmovm2" + SZ[w], w, ln, "-", False))
    for mn, w in (("vpbroadcastmw2d", 32), ("vpbroadcastmb2q", 64)):
        for ln in (512, 256, 128):
            plan.append(("pbcstm", mn, w, ln, "-", False))
    out = []
    for i, (fam, mn, w, ln, mode, extra) in enumerate(plan):
        t, reg = W[ln]
        dst, s1, s2 = TRIPLES[i % len(TRIPLES)]
        if extra == "dst=src1":
            dst, s1, s2 = 17, 17, 19
        elif extra == "dst=src2":
            dst, s1, s2 = 19, 17, 19
        ks, wm, z = None, 0, False
        if fam == "blend":
            if mode in ("m", "z"):
                wm = 1 + i % 7
            z = mode == "z"
            src2 = "(%rbx)" if extra is True else "%%%s%d" % (reg, s2)
            if extra is True:
                s2 = None
            text = "%s %s, %%%s%d, %%%s%d%s%s" % (mn, src2, reg, s1, reg, dst, " {%%k%d}" % wm if wm else "",
                                                  " {z}" if z else "")
            fn = "s_%s_%s_%d_%d_%s_k%d%s" % (mn, t, dst, s1, "m" if s2 is None else s2, wm, "z" if z else "")
        else:
            s1, s2 = None, None
            ks = i % 8
            text = "%s %%k%d, %%%s%d" % (mn, ks, reg, dst)
            fn = "s_%s_%s_%d_k%d" % (mn, t, dst, ks)
        out.append((fn, fam, mn, w, ln, dst, s1, s2, ks, wm, z, text))
    return out


OPS = ops()
# the row --plant corrupts: derived from OPS, never typed (the first blend at .256; the plant flips byte 0 of its DEST).
PLANT_ROW = next(op[0] for op in OPS if op[1] == "blend" and op[4] == 256)


def elems(v, w, n):
    x = int.from_bytes(bytes(v), "little")
    return [(x >> (j * w)) & ((1 << w) - 1) for j in range(n)]


def pack(es, w, keep=None, ln=512):
    """64 bytes: the elements `es` (w bits each) in bits ln-1:0, and above them `keep`'s bytes or zero."""
    x = 0
    for j, e in enumerate(es):
        x |= e << (j * w)
    out = bytearray(x.to_bytes(64, "little"))
    if keep is not None:
        out[ln // 8:] = bytes(keep)[ln // 8:]
    return bytes(out)


def textbook(op, seeds, kseed, defect=None):
    """DEST's 64 bytes, from the SDM's Operation sections (module docstring). `defect` names a wrong model of D574 P3."""
    _fn, fam, mn, w, ln, dst, s1, s2, ks, wm, z, _t = op
    if fam == "blend":
        if defect == "w6-d-as-bytes" and mn == "vpblendmd":
            w = 8
        n = ln // w
        a = elems(seeds[dst] if defect == "w3-old-from-dest" else seeds[s1], w, n)
        b = elems(REF[MID:MID + ln // 8] if s2 is None else seeds[s2], w, n)
        m = kseed[wm] if wm else (kseed[0] if defect == "w4-k0-as-value" else M64)
        out = []
        for j in range(n):
            sel = bool((m >> j) & 1)
            if defect == "w1-reversed":
                sel = not sel
            if sel:
                out.append(b[j])  # IF k1[j] OR *no writemask* THEN DEST[j] := SRC2[j]
            elif z and defect != "w2-zero-as-merge":
                out.append(0)  # ELSE (zeroing-masking) DEST[j] := 0
            else:
                out.append(a[j])  # ELSE IF *merging-masking* THEN DEST[j] := SRC1[j]
        return pack(out, w)
    n = ln // w
    keep = seeds[dst] if defect == "w5-high-kept" else None
    if fam == "pmovm2":
        return pack([((1 << w) - 1) if (kseed[ks] >> j) & 1 else 0 for j in range(n)], w, keep, ln)
    field = 16 if w == 32 else 8
    if defect in ("r-field-wide", "w7-field-short"):
        field = field * 2 if defect == "r-field-wide" else field - 1
    return pack([kseed[ks] & ((1 << field) - 1) | (defect == "w8-field-odd")] * n, w, keep, ln)


WRONG = [
    ("(w1) the select reversed (a set bit takes SRC1)", "w1-reversed"),
    ("(w2) {z} read as merging", "w2-zero-as-merge"),
    ("(w3) the old value taken from DEST, not SRC1 (Z2-3a's layer applied to a blend)", "w3-old-from-dest"),
    ("(w4) k0 read as k0's value, not as no write mask", "w4-k0-as-value"),
    ("(w5) VPMOVM2* or VPBROADCASTM* keeping DEST's bits at and above len", "w5-high-kept"),
    ("(w6) vpblendmd's element width read as bytes (a mask bit per byte)", "w6-d-as-bytes"),
    ("(w7) VPBROADCASTM*'s field one bit short (D721: no row had that bit set)", "w7-field-short"),
    ("(w8) VPBROADCASTM*'s field with bit 0 set whatever the mask holds (D721)", "w8-field-odd"),
]

ROWS = []


def build():
    """(name, op, seeds, kseed, flags, (the six registers after, the eight k registers after))."""
    ROWS.clear()
    rnd = random.Random(5741)
    for i, op in enumerate(OPS):
        _fn, fam, _mn, w, ln, dst, s1, s2, ks, wm, _z, _t = op
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
        kseed = [rnd.getrandbits(64) for _ in range(8)]
        n = ln // w
        if wm:
            kseed[wm] = BW.masks(ln, w)[1][1]
        if fam == "pmovm2":
            # element 0's bit set and element 1's clear (both occur at n = 2), every bit at and above n set (never read)
            low = (kseed[ks] | 1) & ~2 & ((1 << n) - 1)
            kseed[ks] = ((M64 << n) & M64 | low) if n < 64 else low
        elif fam == "pbcstm":
            field = 16 if w == 32 else 8
            # a field that is neither 0 nor all ones, and the 16 bits above it nonzero (never read)
            f = (kseed[ks] & ((1 << field) - 1)) | 1
            f &= ~(1 << (field - 1))
            kseed[ks] = (kseed[ks] & ~((1 << field) - 1) & M64) | f | (0xA5C3 << field)
        f = 0x8d5 if rnd.getrandbits(1) else 0
        v = dict(seeds)
        v[dst] = textbook(op, seeds, kseed)
        ROWS.append((op[0], op, seeds, kseed, f, (v, list(kseed))))
    for op in OPS:                                                  # D721: after every older row, the field's HIGHEST bit alone
        if op[1] != "pbcstm":
            continue
        near = random.Random("row_%s_near" % op[0])
        seeds = {r: bytes(near.getrandbits(8) for _ in range(64)) for r in REGS}
        kseed = [near.getrandbits(64) for _ in range(8)]
        field = 16 if op[3] == 32 else 8
        kseed[op[8]] = 1 << (field - 1) | 0xA5C3 << field
        v = dict(seeds)
        v[op[5]] = textbook(op, seeds, kseed)
        ROWS.append((op[0] + "_near", op, seeds, kseed, 0, (v, list(kseed))))


def disagreements(defect):
    return [name for name, op, seeds, kseed, _f, want in ROWS if textbook(op, seeds, kseed, defect) != want[0][op[5]]]


def asm():
    out = ["/* hwprobe/ksel_ops.S — D574 set BY: a blend selected by a mask and a mask into a vector in set BW's frame (set",
           "   AT's with k0-k7 seeded and read back; ksel_probe.c). GENERATED by `mk_ksel_rows.py --asm`; its selftest",
           "   refuses a committed copy that differs, and the probe refuses the run unless each function's bytes are the ones",
           "   declared here. */",
           "", BW.frame()]
    for op in OPS:
        bs = BYTES[op[0]]
        out += ["FN(%s)" % op[0], "        PRE", "AT(%s_at)" % op[0],
                "        %-44s/* %s */" % (op[11], " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_ksel_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on), "#include <stdint.h>"] + BW.structs()
    for op in OPS:
        out.append("void %s(struct kzio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct kzrow KZROWS[] = {")
    for name, op, seeds, kseed, f, (wr, wk) in ROWS:
        o = b"".join(bytes(wr[r]) for r in REGS)
        if plant and name == PLANT_ROW:
            p = 64 * REGS.index(op[5])  # byte 0 of the plant row's DEST
            o = o[:p] + bytes([o[p] ^ 1]) + o[p + 1:]
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, 0x%03x, {%s}, {%s}, {%s}},'
                   % (name, op[0], op[0], f, AT.q(z), AT.q(o), ", ".join("0x%016xULL" % x for x in wk)))
    out.append("};")
    out.append("static const struct kzop KZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    """The `BYTES = {…}` block below: clang's bytes for every row's text, one assembly unit per form."""
    import oracle_availability as OA
    got = OA.encode_forms([op[11] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[11]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return "\n".join(["BYTES = {"] + ['    "%s": "%s",' % (op[0], got[op[11]]) for op in OPS] + ["}", ""])


# clang's encoding of every row's text, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "s_vpblendmb_z_18_17_19_k1": "62a2754166d3",
    "s_vpblendmb_z_3_1_2_k2z": "62f275ca66da",
    "s_vpblendmb_z_2_3_17_k0": "62b2654866d1",
    "s_vpblendmb_y_19_18_1_k4": "62e26d2466d9",
    "s_vpblendmb_x_18_17_19_k5": "62a2750566d3",
    "s_vpblendmb_z_3_1_m_k6": "62f2754e661b",
    "s_vpblendmw_z_2_3_17_k7": "62b2e54f66d1",
    "s_vpblendmw_z_19_18_1_k1z": "62e2edc166d9",
    "s_vpblendmw_z_18_17_19_k0": "62a2f54066d3",
    "s_vpblendmw_y_3_1_2_k3": "62f2f52b66da",
    "s_vpblendmw_x_2_3_17_k4": "62b2e50c66d1",
    "s_vpblendmw_z_19_18_m_k5": "62e2ed45661b",
    "s_vpblendmd_z_18_17_19_k6": "62a2754664d3",
    "s_vpblendmd_z_3_1_2_k7z": "62f275cf64da",
    "s_vpblendmd_z_2_3_17_k0": "62b2654864d1",
    "s_vpblendmd_y_19_18_1_k2": "62e26d2264d9",
    "s_vpblendmd_x_18_17_19_k3": "62a2750364d3",
    "s_vpblendmd_z_3_1_m_k4": "62f2754c641b",
    "s_vpblendmq_z_2_3_17_k5": "62b2e54d64d1",
    "s_vpblendmq_z_19_18_1_k6z": "62e2edc664d9",
    "s_vpblendmq_z_18_17_19_k0": "62a2f54064d3",
    "s_vpblendmq_y_3_1_2_k1": "62f2f52964da",
    "s_vpblendmq_x_2_3_17_k2": "62b2e50a64d1",
    "s_vpblendmq_z_19_18_m_k3": "62e2ed43641b",
    "s_vblendmps_z_18_17_19_k4": "62a2754465d3",
    "s_vblendmps_z_3_1_2_k5z": "62f275cd65da",
    "s_vblendmps_z_2_3_17_k0": "62b2654865d1",
    "s_vblendmps_y_19_18_1_k7": "62e26d2765d9",
    "s_vblendmps_x_18_17_19_k1": "62a2750165d3",
    "s_vblendmps_z_3_1_m_k2": "62f2754a651b",
    "s_vblendmpd_z_2_3_17_k3": "62b2e54b65d1",
    "s_vblendmpd_z_19_18_1_k4z": "62e2edc465d9",
    "s_vblendmpd_z_18_17_19_k0": "62a2f54065d3",
    "s_vblendmpd_y_3_1_2_k6": "62f2f52e65da",
    "s_vblendmpd_x_2_3_17_k7": "62b2e50f65d1",
    "s_vblendmpd_z_19_18_m_k1": "62e2ed41651b",
    "s_vpblendmb_z_17_17_19_k2": "62a2754266cb",
    "s_vblendmpd_z_19_17_19_k3": "62a2f54365db",
    "s_vpmovm2b_z_2_k6": "62f27e4828d6",
    "s_vpmovm2b_y_19_k7": "62e27e2828df",
    "s_vpmovm2b_x_18_k0": "62e27e0828d0",
    "s_vpmovm2w_z_3_k1": "62f2fe4828d9",
    "s_vpmovm2w_y_2_k2": "62f2fe2828d2",
    "s_vpmovm2w_x_19_k3": "62e2fe0828db",
    "s_vpmovm2d_z_18_k4": "62e27e4838d4",
    "s_vpmovm2d_y_3_k5": "62f27e2838dd",
    "s_vpmovm2d_x_2_k6": "62f27e0838d6",
    "s_vpmovm2q_z_19_k7": "62e2fe4838df",
    "s_vpmovm2q_y_18_k0": "62e2fe2838d0",
    "s_vpmovm2q_x_3_k1": "62f2fe0838d9",
    "s_vpbroadcastmw2d_z_2_k2": "62f27e483ad2",
    "s_vpbroadcastmw2d_y_19_k3": "62e27e283adb",
    "s_vpbroadcastmw2d_x_18_k4": "62e27e083ad4",
    "s_vpbroadcastmb2q_z_3_k5": "62f2fe482add",
    "s_vpbroadcastmb2q_y_2_k6": "62f2fe282ad6",
    "s_vpbroadcastmb2q_x_19_k7": "62e2fe082adf",
}


BEGIN = "-- ⟦D574 SET-BY PINS BEGIN — GENERATED by hwprobe/mk_ksel_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦D574 SET-BY PINS END⟧"
ANCHORS = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsKsel.lean")
TY = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512"] * 2)


def ksel_term(op):
    """The `KSel` term of a row, as `X86/Syntax.lean` spells its constructors."""
    import mk_evexa_anchors as AA
    _fn, fam, mn, w, ln, dst, s1, s2, ks, _wm, _z, _t = op
    if fam == "blend":
        k = dict((m, b) for m, _w, b in BLENDS)[mn]
        if s2 is None:
            return ".blendmm .%s %s (%s) (%s) %s" % (k, AA.LEN[ln], AA.ZREG[dst], AA.ZREG[s1], AA.EA)
        return ".blendm .%s %s (%s) (%s) (%s)" % (k, AA.LEN[ln], AA.ZREG[dst], AA.ZREG[s1], AA.ZREG[s2])
    if fam == "pmovm2":
        return ".pmovm2 .%s %s (%s) .k%d" % (SZ[w], AA.LEN[ln], AA.ZREG[dst], ks)
    return ".pbcstm %s %s (%s) .k%d" % ("true" if w == 64 else "false", AA.LEN[ln], AA.ZREG[dst], ks)


def anchors_block():
    """One theorem per row: the model's `step` on `Op.ksel` from set AT's pre-state with k0-k7 written into `kmask` by
    their own field names (never `KMasks.set`), judged by set AT's `emAgrees` (DEST equals the want, no other register,
    flag or buffer byte moves, RIP advances) and the eight k registers unchanged."""
    import mk_evexa_anchors as AA
    lines = [BEGIN]
    for name, op, seeds, kseed, f, (wr, _wk) in ROWS:
        _fn, fam, mn, w, ln, dst, s1, s2, ks, wm, z, text = op
        n = len(BYTES[op[0]]) // 2
        regs = ", ".join(AA.hx(seeds[r]) for r in REGS)
        kk = ", ".join("0x%016x" % x for x in kseed)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem d574_%s_pin :" % name[2:],
                  "  ([  -- hwprobe's %s · %s · x86isa refuses it" % (name, text),
                  "    (%s, 0x%03x, %s, %s, %s)" % (regs, f, kk, AA.hx(REF[MID:MID + ln // 8]), AA.hx(wr[dst])),
                  "  ] : List (%s)).all" % TY,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s : Cpu := { emPre z1 z2 z3 z17 z18 z19 f 0 %s mi with" % AA.LEN[ln],
                  "        kmask := { k0 := k0, k1 := k1, k2 := k2, k3 := k3, k4 := k4, k5 := k5, k6 := k6, k7 := k7 } }",
                  "      let t := step ⟨.ksel .k%d %s (%s), %d⟩ s" % (wm, "true" if z else "false", ksel_term(op), n),
                  "      emAgrees t s %d %s (some (%s)) 0 w false && t.kmask == s.kmask) = true := by decide"
                  % (n, AA.LEN[ln], AA.ZREG[dst])]
    return lines + ["", END]


def anchors_check():
    """(ok, message): the committed block equals --anchors' output byte for byte."""
    if not os.path.exists(ANCHORS):
        return False, "Tests/AnchorsKsel.lean is absent"
    t = open(ANCHORS, encoding="utf-8").read()
    if t.count(BEGIN) != 1 or t.count(END) != 1:
        return False, "the markers are not each present once"
    got = t[t.index(BEGIN):t.index(END) + len(END)]
    want = "\n".join(anchors_block())
    return got == want, "the pinned block %s --anchors' output (%d rows)" % ("equals" if got == want else "DIFFERS from",
                                                                         len(ROWS))


def summary():
    n = {}
    for _name, op, *_ in ROWS:
        n[op[2]] = n.get(op[2], 0) + 1
    return ("rows %d functions %d plant %s plant-op %s\n" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0][0])
            + "set BY: %d rows, one function each and six near ones (%s); %d write-masked, %d zero-masked, %d with a memory source"
            % (len(ROWS), ", ".join("%s %d" % kv for kv in n.items()), sum(1 for op in OPS if op[9]),
               sum(1 for op in OPS if op[10]), sum(1 for op in OPS if op[1] == "blend" and op[7] is None)))


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and cond

    build()
    near = [r for r in ROWS if r[0].endswith("_near")]
    arm(len(OPS) == 56 and [r[0] for r in ROWS] == [op[0] for op in OPS] + [op[0] + "_near" for op in OPS if op[1] == "pbcstm"] and len(near) == 6,
        "56 rows, one function each, and after them a near row for each of the six VPBROADCASTM* (%d)" % len(ROWS))
    arm(sorted(BYTES) == sorted(op[0] for op in OPS), "BYTES has exactly one entry per function")
    eb = {op[0]: bytearray.fromhex(BYTES.get(op[0], "00" * 8)) for op in OPS}
    arm(all(eb[op[0]][0] == 0x62 for op in OPS), "every row's bytes are an EVEX encoding (0x62)")
    arm(all(eb[op[0]][3] & 7 == op[9] and bool(eb[op[0]][3] & 0x80) == op[10] for op in OPS),
        "every row's EVEX P2 names its own write mask in aaa (0 = none) and its own z bit")
    arm(all((eb[op[0]][3] >> 5) & 3 == {128: 0, 256: 1, 512: 2}[op[4]] for op in OPS), "every row's P2 L'L is its length")
    arm(all(eb[op[0]][1] & 3 == 2 for op in OPS), "every row's EVEX P0 names map 0F38 (mm = 10)")
    arm(all(eb[op[0]][2] & 3 == (1 if op[1] == "blend" else 2) for op in OPS),
        "every row's EVEX P1 names its prefix: 66 for the blends (pp = 01), F3 for VPMOVM2* and VPBROADCASTM* (pp = 10)")
    arm(all(eb[op[0]][4] == OPC[op[2]][0] and (eb[op[0]][2] >> 7) == OPC[op[2]][1] for op in OPS),
        "every row's opcode and EVEX.W are the SDM's for its mnemonic (66/64/65 for the blends, 28/38 for VPMOVM2*, 3A/2A"
        " for VPBROADCASTM*; W1 at w, q and pd)")
    want_mn = set(OPC)
    have_mn = {op[2] for op in OPS}
    arm(want_mn == have_mn and len(want_mn) == 12,
        "every mnemonic of the twelve (6 blends, 4 VPMOVM2*, 2 VPBROADCASTM*) has a row, and no row has another (%d)"
        % len(have_mn))
    bl = [op for op in OPS if op[1] == "blend"]
    arm(all({(op[4], op[9] > 0, op[10], op[7] is None) for op in bl if op[2] == mn} >=
            {(512, True, False, False), (512, True, True, False), (512, False, False, False), (256, True, False, False),
             (128, True, False, False), (512, True, False, True)} for mn, _w, _k in BLENDS),
        "every blend has a row merge-masked, zero-masked and unmasked at .512, merge-masked at .256 and .128, and with a"
        " memory source")
    arm({op[9] for op in OPS if op[9]} == set(range(1, 8)), "the write masks use every register k1-k7, and never k0")
    arm({op[8] for op in OPS if op[8] is not None} == set(range(8)),
        "the F7 source k registers use every register k0-k7 (k0 as a source is a register, not \"no mask\")")
    arm(all(r[3][r[1][9]] == BW.masks(r[1][4], r[1][3])[1][1] for r in ROWS if r[1][9]),
        "every write mask is HIGH at its len/w (bits at and above it set, which no write may read)")
    pm = [r for r in ROWS if r[1][1] == "pmovm2"]
    arm(len(pm) == 12 and all((r[3][r[1][8]] & 1) and not (r[3][r[1][8]] & 2)
                              and (r[1][4] // r[1][3] == 64 or r[3][r[1][8]] >> (r[1][4] // r[1][3]) ==
                                   M64 >> (r[1][4] // r[1][3])) for r in pm),
        "every VPMOVM2* source k has element 0's bit set and element 1's clear, and every bit at and above len/w set (%d)"
        % len(pm))
    pb = [r for r in ROWS if r[1][1] == "pbcstm"]
    arm(len(pb) == 12 and all(0 < r[3][r[1][8]] & ((1 << (16 if r[1][3] == 32 else 8)) - 1)
                             < (1 << (16 if r[1][3] == 32 else 8)) - 1
                             and (r[3][r[1][8]] >> (16 if r[1][3] == 32 else 8)) & 0xFFFF for r in pb),
        "every VPBROADCASTM* source k has a field neither 0 nor all ones, and nonzero bits above the field (%d)" % len(pb))
    arm(all(r[5][0][r[1][5]][r[1][4] // 8:] == bytes(64 - r[1][4] // 8) for r in ROWS),
        "every want writes DEST's bits 511:len zero (SDM DEST[MAXVL-1:VL] := 0)")
    arm(all(r[2][r[1][5]] != r[5][0][r[1][5]] for r in ROWS), "every row changes its DEST (no want equals DEST's seed)")
    arm(all(r[5][0][x] == r[2][x] for r in ROWS for x in REGS if x != r[1][5]) and all(r[5][1] == r[3] for r in ROWS),
        "every want leaves the other five registers and all eight k registers as seeded")
    al = [r for r in ROWS if r[1][1] == "blend" and r[1][5] in (r[1][6], r[1][7])]
    arm(len(al) == 2, "two aliasing blend rows: DEST = SRC1 and DEST = SRC2 (%d)" % len(al))
    for label, defect in WRONG:
        dis = disagreements(defect)
        arm(len(dis) > 0, "%s: refused on %d row(s), e.g. %s" % (label, len(dis), dis[0] if dis else "NONE"))
    arm(disagreements("w7-field-short") == [r[0] for r in near] == disagreements("w8-field-odd"),
        "a field one bit short, and one with bit 0 always set, are refused by the six near rows and by no other (D721)")
    # a REACH arm, not a P3 wrong model: only silicon can refute a textbook that reads past VPBROADCASTM*'s field, and
    # it can do so only if every such row's source carries bits above the field (D574 §4's fourth WRONG IF)
    dis = disagreements("r-field-wide")
    arm(len(dis) == len(pb) == 12, "a VPBROADCASTM* reading twice its field disagrees on every one of its rows (%d of %d), so"
        " silicon can refute a textbook that reads past the field" % (len(dis), len(pb)))
    try:
        import oracle_availability as OA
        got = OA.encode_forms([op[11] for op in OPS])
        arm(all(got[op[11]] == BYTES[op[0]] for op in OPS), "clang re-assembles every row's text to its BYTES entry")
    except Exception as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % e)
    h0, hp = header().split("\n")[1:], header(plant=True).split("\n")[1:]  # line 0 names the flag; the rows follow
    diff = [x for x, y in zip(h0, hp) if x != y]
    arm(len(h0) == len(hp) and len(diff) == 1 and PLANT_ROW in diff[0],
        "--plant changes exactly one row's line below the banner, %s's (%d changed)" % (PLANT_ROW, len(diff)))
    hq = header(plant_op=True).split("\n")[1:]
    dq = [x for x, y in zip(h0, hq) if x != y]
    arm(len(dq) == 1 and OPS[0][0] in dq[0] and "KZROWS" not in dq[0],
        "--plant-op changes exactly one declared-bytes line, %s's" % OPS[0][0])
    arm(header().split("\n")[2:2 + len(BW.structs())] == BW.structs(), "the header carries set BW's structs, verbatim")
    sp = os.path.join(HERE, "ksel_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n",
        "the committed hwprobe/ksel_ops.S is `--asm`'s output, byte for byte")
    print("mk_ksel_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-op", "--summary", "--refuse-wrong", "--asm", "--bytes", "--selftest", "--anchors", "--check"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_ksel_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
    if "--bytes" in a:
        sys.stdout.write(bytes_module())
        return 0
    build()
    if "--selftest" in a:
        return selftest()
    if "--summary" in a:
        print(summary())
        return 0
    if "--refuse-wrong" in a:
        bad = 0
        for label, defect in WRONG:
            dis = disagreements(defect)
            print("%s: %d row(s) disagree%s" % (label, len(dis), (": " + ", ".join(dis[:3])) if dis else " ⛔ NOT REFUSED"))
            bad += not dis
        return 1 if bad else 0
    if "--anchors" in a:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in a:
        ok, msg = anchors_check()
        print("mk_ksel_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--asm" in a:
        print(asm())
        return 0
    sys.stdout.write(header(plant="--plant" in a, plant_op="--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
