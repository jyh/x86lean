#!/usr/bin/env python3
"""hwprobe/mk_evexs_rows.py — D487 set AW: class A's family A2, the shifts the model computes at VEX.256 (vexshifti/x/xm/v256
and vexshiftdq256), at every EVEX width and registers 0-31, refereed by SILICON alone (x86isa refuses all 66 encodings
D487 P1 reads). Set AT's probe (`evexmov_probe.c`, its rows header renamed) runs these rows in the same frame (ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, RBX into a 4096-byte buffer of set AL's byte function). A row
may SEED the buffer (`soff`, `slen`, `sb`: written before the instruction and folded into the expected buffer), which is
how the count-from-memory rows choose their count.

Every row is derived by `step`, a TEXTBOOK over byte arrays written from the SDM's Operation sections (PSRLW/D/Q, PSRAW/D,
PSLLW/D/Q, PSRLDQ/PSLLDQ, VPSRAVD/VPSLLVD/VPSRLVD), independently of the Lean model and of the older sets' generators.
Each 128-bit lane of the destination is a function of the same lane of the source, over len/128 lanes, and bits 511:len
are zeroed. The count, by form: the imm8 (i, im); bits 63:0 of an xmm register (x) or of the 16 bytes at RBX (xm), ONE
count for every lane, compared unsigned against the element width; each element's own count (v); the byte count of the
whole lane, capped at 16 (dq, dqm). A count past the element width writes zero (logical) or the sign (arithmetic).
The imm forms are NDD: the destination is EVEX.vvvv plus V'. No A2 form has an alignment rule, so each memory form runs
at a 64-byte-aligned address and at 0x48 past one. The arms are D487 P2's eight wrong rules and D722's one; each must disagree on at
least one named row.

Usage: mk_evexs_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}

# ── the family, in the corpus's demand order (D487 §1) ─────────────────────────────────────────────────────────────────
ESHIFT = {"vpsrad": ("sra", 4), "vpsrlw": ("srl", 2), "vpslld": ("sll", 4), "vpsraw": ("sra", 2), "vpsrld": ("srl", 4),
          "vpsrlq": ("srl", 8), "vpsllw": ("sll", 2), "vpsllq": ("sll", 8)}
VSHIFT = {"vpsravd": "sra", "vpsllvd": "sll", "vpsrlvd": "srl"}
DQ = {"vpsrldq": False, "vpslldq": True}  # left?
ORDER = ["vpsrad", "vpsrlw", "vpslld", "vpsraw", "vpsrld", "vpsravd", "vpsrlq", "vpsllw", "vpsllq", "vpsrldq", "vpslldq",
         "vpsllvd", "vpsrlvd"]
PLANT_ROW = "s_vpsrad_z_i_18_17_5_s0"


# ── the textbook ───────────────────────────────────────────────────────────────────────────────────────────────────────
def els(b, e):
    return [int.from_bytes(b[i:i + e], "little") for i in range(0, len(b), e)]


def pk(vals, e):
    return b"".join((v & ((1 << (8 * e)) - 1)).to_bytes(e, "little") for v in vals)


def shift_el(op, e, x, c):
    """One element (unsigned, e bytes) by an UNSIGNED count c of any size. SDM: IF COUNT > bits-1 THEN DEST := 0 (logical),
    and for the arithmetic shift COUNT := bits-1 (every bit the sign)."""
    bits = 8 * e
    m = (1 << bits) - 1
    if op == "sll":
        return 0 if c > bits - 1 else (x << c) & m
    if op == "srl":
        return 0 if c > bits - 1 else x >> c
    s = x - (1 << bits) if x >> (bits - 1) else x
    return (s >> min(c, bits - 1)) & m


def lane_shift(op, e, lane, c):
    return pk([shift_el(op, e, x, c) for x in els(lane, e)], e)


def lane_var(op, lane, cnt):
    """VPSxAVD: each dword by the dword of the count at the same position (unsigned)."""
    return pk([shift_el(op, 4, x, c) for x, c in zip(els(lane, 4), els(cnt, 4))], 4)


def lane_dq(left, lane, imm):
    """PSLLDQ/PSRLDQ: TEMP := imm8; IF TEMP > 15 THEN TEMP := 16; the 128-bit lane shifted by TEMP bytes."""
    t = min(imm, 16)
    return (bytes(t) + lane)[:16] if left else lane[t:] + bytes(t)


# ── the functions ──────────────────────────────────────────────────────────────────────────────────────────────────────
def ops():
    """(function, mnemonic, form, len, dst, src (or src1), cnt (or src2), imm, asm). Forms: i (imm, register source),
    im (imm, the len/8 bytes at RBX: EVEX-only), x (count in an xmm register), xm (count = the 16 bytes at RBX), v (per
    element), dq (byte shift per lane), dqm (the same from the len/8 bytes at RBX: EVEX-only)."""
    out = []

    def add(mn, form, ln, d, a, b, imm):
        t, w = W[ln]
        if form in ("i", "dq"):
            fn, asm = "s_%s_%s_%s_%d_%d_%d" % (mn, t, form, d, a, imm), "%s $%d, %%%s%d, %%%s%d" % (mn, imm, w, a, w, d)
        elif form in ("im", "dqm"):
            fn, asm = "s_%s_%s_%s_%d_%d" % (mn, t, form, d, imm), "%s $%d, (%%rbx), %%%s%d" % (mn, imm, w, d)
        elif form == "x":
            fn, asm = "s_%s_%s_x_%d_%d_%d" % (mn, t, d, a, b), "%s %%xmm%d, %%%s%d, %%%s%d" % (mn, b, w, a, w, d)
        elif form == "xm":
            fn, asm = "s_%s_%s_xm_%d_%d" % (mn, t, d, a), "%s (%%rbx), %%%s%d, %%%s%d" % (mn, w, a, w, d)
        else:
            fn, asm = "s_%s_%s_v_%d_%d_%d" % (mn, t, d, a, b), "%s %%%s%d, %%%s%d, %%%s%d" % (mn, w, b, w, a, w, d)
        out.append((fn, mn, form, ln, d, a, b, imm, asm))

    for mn in ORDER:
        if mn in ESHIFT:
            bits = 8 * ESHIFT[mn][1]
            for imm in (0, 1, 5, bits - 1, bits, bits + 1, 255):
                add(mn, "i", 512, 18, 17, None, imm)
            # 0-15; the destination alone in 16-31 (EVEX.V', the NDD case); the source alone in 16-31 (EVEX.X)
            for d, a in ((2, 1), (18, 1), (2, 17)):
                add(mn, "i", 512, d, a, None, 5)
            for ln in (256, 128):
                add(mn, "i", ln, 18, 17, None, 5)
            for ln in (512, 256, 128):
                add(mn, "im", ln, 18, None, None, 5)
            add(mn, "im", 512, 2, None, None, 5)
            for ln in (512, 256, 128):
                add(mn, "x", ln, 18, 17, 19, None)
            for d, a, b in ((2, 1, 3), (2, 17, 3), (18, 1, 3)):   # 0-15; src1 alone in 16-31 (V'); dst alone (R')
                add(mn, "x", 512, d, a, b, None)
            for ln in (512, 256, 128):
                add(mn, "xm", ln, 18, 17, None, None)
            for d, a in ((2, 1), (2, 17), (18, 1)):
                add(mn, "xm", 512, d, a, None, None)
        elif mn in VSHIFT:
            for d, a, b in ((18, 17, 19), (2, 1, 3), (2, 17, 3)):
                add(mn, "v", 512, d, a, b, None)
            for ln in (256, 128):
                add(mn, "v", ln, 18, 17, 19, None)
        else:
            for imm in (0, 1, 5, 15, 16, 17, 255):
                add(mn, "dq", 512, 18, 17, None, imm)
            for d, a in ((2, 1), (18, 1)):
                add(mn, "dq", 512, d, a, None, 5)
            for ln in (256, 128):
                add(mn, "dq", ln, 18, 17, None, 5)
            for ln in (512, 256, 128):
                add(mn, "dqm", ln, 18, None, None, 5)
            add(mn, "dqm", 512, 2, None, None, 5)
    return out


OPS = ops()
# clang's encoding of every function, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "s_vpsrad_z_i_18_17_0": "62b16d4072e100",
    "s_vpsrad_z_i_18_17_1": "62b16d4072e101",
    "s_vpsrad_z_i_18_17_5": "62b16d4072e105",
    "s_vpsrad_z_i_18_17_31": "62b16d4072e11f",
    "s_vpsrad_z_i_18_17_32": "62b16d4072e120",
    "s_vpsrad_z_i_18_17_33": "62b16d4072e121",
    "s_vpsrad_z_i_18_17_255": "62b16d4072e1ff",
    "s_vpsrad_z_i_2_1_5": "62f16d4872e105",
    "s_vpsrad_z_i_18_1_5": "62f16d4072e105",
    "s_vpsrad_z_i_2_17_5": "62b16d4872e105",
    "s_vpsrad_y_i_18_17_5": "62b16d2072e105",
    "s_vpsrad_x_i_18_17_5": "62b16d0072e105",
    "s_vpsrad_z_im_18_5": "62f16d40722305",
    "s_vpsrad_y_im_18_5": "62f16d20722305",
    "s_vpsrad_x_im_18_5": "62f16d00722305",
    "s_vpsrad_z_im_2_5": "62f16d48722305",
    "s_vpsrad_z_x_18_17_19": "62a17540e2d3",
    "s_vpsrad_y_x_18_17_19": "62a17520e2d3",
    "s_vpsrad_x_x_18_17_19": "62a17500e2d3",
    "s_vpsrad_z_x_2_1_3": "62f17548e2d3",
    "s_vpsrad_z_x_2_17_3": "62f17540e2d3",
    "s_vpsrad_z_x_18_1_3": "62e17548e2d3",
    "s_vpsrad_z_xm_18_17": "62e17540e213",
    "s_vpsrad_y_xm_18_17": "62e17520e213",
    "s_vpsrad_x_xm_18_17": "62e17500e213",
    "s_vpsrad_z_xm_2_1": "62f17548e213",
    "s_vpsrad_z_xm_2_17": "62f17540e213",
    "s_vpsrad_z_xm_18_1": "62e17548e213",
    "s_vpsrlw_z_i_18_17_0": "62b16d4071d100",
    "s_vpsrlw_z_i_18_17_1": "62b16d4071d101",
    "s_vpsrlw_z_i_18_17_5": "62b16d4071d105",
    "s_vpsrlw_z_i_18_17_15": "62b16d4071d10f",
    "s_vpsrlw_z_i_18_17_16": "62b16d4071d110",
    "s_vpsrlw_z_i_18_17_17": "62b16d4071d111",
    "s_vpsrlw_z_i_18_17_255": "62b16d4071d1ff",
    "s_vpsrlw_z_i_2_1_5": "62f16d4871d105",
    "s_vpsrlw_z_i_18_1_5": "62f16d4071d105",
    "s_vpsrlw_z_i_2_17_5": "62b16d4871d105",
    "s_vpsrlw_y_i_18_17_5": "62b16d2071d105",
    "s_vpsrlw_x_i_18_17_5": "62b16d0071d105",
    "s_vpsrlw_z_im_18_5": "62f16d40711305",
    "s_vpsrlw_y_im_18_5": "62f16d20711305",
    "s_vpsrlw_x_im_18_5": "62f16d00711305",
    "s_vpsrlw_z_im_2_5": "62f16d48711305",
    "s_vpsrlw_z_x_18_17_19": "62a17540d1d3",
    "s_vpsrlw_y_x_18_17_19": "62a17520d1d3",
    "s_vpsrlw_x_x_18_17_19": "62a17500d1d3",
    "s_vpsrlw_z_x_2_1_3": "62f17548d1d3",
    "s_vpsrlw_z_x_2_17_3": "62f17540d1d3",
    "s_vpsrlw_z_x_18_1_3": "62e17548d1d3",
    "s_vpsrlw_z_xm_18_17": "62e17540d113",
    "s_vpsrlw_y_xm_18_17": "62e17520d113",
    "s_vpsrlw_x_xm_18_17": "62e17500d113",
    "s_vpsrlw_z_xm_2_1": "62f17548d113",
    "s_vpsrlw_z_xm_2_17": "62f17540d113",
    "s_vpsrlw_z_xm_18_1": "62e17548d113",
    "s_vpslld_z_i_18_17_0": "62b16d4072f100",
    "s_vpslld_z_i_18_17_1": "62b16d4072f101",
    "s_vpslld_z_i_18_17_5": "62b16d4072f105",
    "s_vpslld_z_i_18_17_31": "62b16d4072f11f",
    "s_vpslld_z_i_18_17_32": "62b16d4072f120",
    "s_vpslld_z_i_18_17_33": "62b16d4072f121",
    "s_vpslld_z_i_18_17_255": "62b16d4072f1ff",
    "s_vpslld_z_i_2_1_5": "62f16d4872f105",
    "s_vpslld_z_i_18_1_5": "62f16d4072f105",
    "s_vpslld_z_i_2_17_5": "62b16d4872f105",
    "s_vpslld_y_i_18_17_5": "62b16d2072f105",
    "s_vpslld_x_i_18_17_5": "62b16d0072f105",
    "s_vpslld_z_im_18_5": "62f16d40723305",
    "s_vpslld_y_im_18_5": "62f16d20723305",
    "s_vpslld_x_im_18_5": "62f16d00723305",
    "s_vpslld_z_im_2_5": "62f16d48723305",
    "s_vpslld_z_x_18_17_19": "62a17540f2d3",
    "s_vpslld_y_x_18_17_19": "62a17520f2d3",
    "s_vpslld_x_x_18_17_19": "62a17500f2d3",
    "s_vpslld_z_x_2_1_3": "62f17548f2d3",
    "s_vpslld_z_x_2_17_3": "62f17540f2d3",
    "s_vpslld_z_x_18_1_3": "62e17548f2d3",
    "s_vpslld_z_xm_18_17": "62e17540f213",
    "s_vpslld_y_xm_18_17": "62e17520f213",
    "s_vpslld_x_xm_18_17": "62e17500f213",
    "s_vpslld_z_xm_2_1": "62f17548f213",
    "s_vpslld_z_xm_2_17": "62f17540f213",
    "s_vpslld_z_xm_18_1": "62e17548f213",
    "s_vpsraw_z_i_18_17_0": "62b16d4071e100",
    "s_vpsraw_z_i_18_17_1": "62b16d4071e101",
    "s_vpsraw_z_i_18_17_5": "62b16d4071e105",
    "s_vpsraw_z_i_18_17_15": "62b16d4071e10f",
    "s_vpsraw_z_i_18_17_16": "62b16d4071e110",
    "s_vpsraw_z_i_18_17_17": "62b16d4071e111",
    "s_vpsraw_z_i_18_17_255": "62b16d4071e1ff",
    "s_vpsraw_z_i_2_1_5": "62f16d4871e105",
    "s_vpsraw_z_i_18_1_5": "62f16d4071e105",
    "s_vpsraw_z_i_2_17_5": "62b16d4871e105",
    "s_vpsraw_y_i_18_17_5": "62b16d2071e105",
    "s_vpsraw_x_i_18_17_5": "62b16d0071e105",
    "s_vpsraw_z_im_18_5": "62f16d40712305",
    "s_vpsraw_y_im_18_5": "62f16d20712305",
    "s_vpsraw_x_im_18_5": "62f16d00712305",
    "s_vpsraw_z_im_2_5": "62f16d48712305",
    "s_vpsraw_z_x_18_17_19": "62a17540e1d3",
    "s_vpsraw_y_x_18_17_19": "62a17520e1d3",
    "s_vpsraw_x_x_18_17_19": "62a17500e1d3",
    "s_vpsraw_z_x_2_1_3": "62f17548e1d3",
    "s_vpsraw_z_x_2_17_3": "62f17540e1d3",
    "s_vpsraw_z_x_18_1_3": "62e17548e1d3",
    "s_vpsraw_z_xm_18_17": "62e17540e113",
    "s_vpsraw_y_xm_18_17": "62e17520e113",
    "s_vpsraw_x_xm_18_17": "62e17500e113",
    "s_vpsraw_z_xm_2_1": "62f17548e113",
    "s_vpsraw_z_xm_2_17": "62f17540e113",
    "s_vpsraw_z_xm_18_1": "62e17548e113",
    "s_vpsrld_z_i_18_17_0": "62b16d4072d100",
    "s_vpsrld_z_i_18_17_1": "62b16d4072d101",
    "s_vpsrld_z_i_18_17_5": "62b16d4072d105",
    "s_vpsrld_z_i_18_17_31": "62b16d4072d11f",
    "s_vpsrld_z_i_18_17_32": "62b16d4072d120",
    "s_vpsrld_z_i_18_17_33": "62b16d4072d121",
    "s_vpsrld_z_i_18_17_255": "62b16d4072d1ff",
    "s_vpsrld_z_i_2_1_5": "62f16d4872d105",
    "s_vpsrld_z_i_18_1_5": "62f16d4072d105",
    "s_vpsrld_z_i_2_17_5": "62b16d4872d105",
    "s_vpsrld_y_i_18_17_5": "62b16d2072d105",
    "s_vpsrld_x_i_18_17_5": "62b16d0072d105",
    "s_vpsrld_z_im_18_5": "62f16d40721305",
    "s_vpsrld_y_im_18_5": "62f16d20721305",
    "s_vpsrld_x_im_18_5": "62f16d00721305",
    "s_vpsrld_z_im_2_5": "62f16d48721305",
    "s_vpsrld_z_x_18_17_19": "62a17540d2d3",
    "s_vpsrld_y_x_18_17_19": "62a17520d2d3",
    "s_vpsrld_x_x_18_17_19": "62a17500d2d3",
    "s_vpsrld_z_x_2_1_3": "62f17548d2d3",
    "s_vpsrld_z_x_2_17_3": "62f17540d2d3",
    "s_vpsrld_z_x_18_1_3": "62e17548d2d3",
    "s_vpsrld_z_xm_18_17": "62e17540d213",
    "s_vpsrld_y_xm_18_17": "62e17520d213",
    "s_vpsrld_x_xm_18_17": "62e17500d213",
    "s_vpsrld_z_xm_2_1": "62f17548d213",
    "s_vpsrld_z_xm_2_17": "62f17540d213",
    "s_vpsrld_z_xm_18_1": "62e17548d213",
    "s_vpsravd_z_v_18_17_19": "62a2754046d3",
    "s_vpsravd_z_v_2_1_3": "62f2754846d3",
    "s_vpsravd_z_v_2_17_3": "62f2754046d3",
    "s_vpsravd_y_v_18_17_19": "62a2752046d3",
    "s_vpsravd_x_v_18_17_19": "62a2750046d3",
    "s_vpsrlq_z_i_18_17_0": "62b1ed4073d100",
    "s_vpsrlq_z_i_18_17_1": "62b1ed4073d101",
    "s_vpsrlq_z_i_18_17_5": "62b1ed4073d105",
    "s_vpsrlq_z_i_18_17_63": "62b1ed4073d13f",
    "s_vpsrlq_z_i_18_17_64": "62b1ed4073d140",
    "s_vpsrlq_z_i_18_17_65": "62b1ed4073d141",
    "s_vpsrlq_z_i_18_17_255": "62b1ed4073d1ff",
    "s_vpsrlq_z_i_2_1_5": "62f1ed4873d105",
    "s_vpsrlq_z_i_18_1_5": "62f1ed4073d105",
    "s_vpsrlq_z_i_2_17_5": "62b1ed4873d105",
    "s_vpsrlq_y_i_18_17_5": "62b1ed2073d105",
    "s_vpsrlq_x_i_18_17_5": "62b1ed0073d105",
    "s_vpsrlq_z_im_18_5": "62f1ed40731305",
    "s_vpsrlq_y_im_18_5": "62f1ed20731305",
    "s_vpsrlq_x_im_18_5": "62f1ed00731305",
    "s_vpsrlq_z_im_2_5": "62f1ed48731305",
    "s_vpsrlq_z_x_18_17_19": "62a1f540d3d3",
    "s_vpsrlq_y_x_18_17_19": "62a1f520d3d3",
    "s_vpsrlq_x_x_18_17_19": "62a1f500d3d3",
    "s_vpsrlq_z_x_2_1_3": "62f1f548d3d3",
    "s_vpsrlq_z_x_2_17_3": "62f1f540d3d3",
    "s_vpsrlq_z_x_18_1_3": "62e1f548d3d3",
    "s_vpsrlq_z_xm_18_17": "62e1f540d313",
    "s_vpsrlq_y_xm_18_17": "62e1f520d313",
    "s_vpsrlq_x_xm_18_17": "62e1f500d313",
    "s_vpsrlq_z_xm_2_1": "62f1f548d313",
    "s_vpsrlq_z_xm_2_17": "62f1f540d313",
    "s_vpsrlq_z_xm_18_1": "62e1f548d313",
    "s_vpsllw_z_i_18_17_0": "62b16d4071f100",
    "s_vpsllw_z_i_18_17_1": "62b16d4071f101",
    "s_vpsllw_z_i_18_17_5": "62b16d4071f105",
    "s_vpsllw_z_i_18_17_15": "62b16d4071f10f",
    "s_vpsllw_z_i_18_17_16": "62b16d4071f110",
    "s_vpsllw_z_i_18_17_17": "62b16d4071f111",
    "s_vpsllw_z_i_18_17_255": "62b16d4071f1ff",
    "s_vpsllw_z_i_2_1_5": "62f16d4871f105",
    "s_vpsllw_z_i_18_1_5": "62f16d4071f105",
    "s_vpsllw_z_i_2_17_5": "62b16d4871f105",
    "s_vpsllw_y_i_18_17_5": "62b16d2071f105",
    "s_vpsllw_x_i_18_17_5": "62b16d0071f105",
    "s_vpsllw_z_im_18_5": "62f16d40713305",
    "s_vpsllw_y_im_18_5": "62f16d20713305",
    "s_vpsllw_x_im_18_5": "62f16d00713305",
    "s_vpsllw_z_im_2_5": "62f16d48713305",
    "s_vpsllw_z_x_18_17_19": "62a17540f1d3",
    "s_vpsllw_y_x_18_17_19": "62a17520f1d3",
    "s_vpsllw_x_x_18_17_19": "62a17500f1d3",
    "s_vpsllw_z_x_2_1_3": "62f17548f1d3",
    "s_vpsllw_z_x_2_17_3": "62f17540f1d3",
    "s_vpsllw_z_x_18_1_3": "62e17548f1d3",
    "s_vpsllw_z_xm_18_17": "62e17540f113",
    "s_vpsllw_y_xm_18_17": "62e17520f113",
    "s_vpsllw_x_xm_18_17": "62e17500f113",
    "s_vpsllw_z_xm_2_1": "62f17548f113",
    "s_vpsllw_z_xm_2_17": "62f17540f113",
    "s_vpsllw_z_xm_18_1": "62e17548f113",
    "s_vpsllq_z_i_18_17_0": "62b1ed4073f100",
    "s_vpsllq_z_i_18_17_1": "62b1ed4073f101",
    "s_vpsllq_z_i_18_17_5": "62b1ed4073f105",
    "s_vpsllq_z_i_18_17_63": "62b1ed4073f13f",
    "s_vpsllq_z_i_18_17_64": "62b1ed4073f140",
    "s_vpsllq_z_i_18_17_65": "62b1ed4073f141",
    "s_vpsllq_z_i_18_17_255": "62b1ed4073f1ff",
    "s_vpsllq_z_i_2_1_5": "62f1ed4873f105",
    "s_vpsllq_z_i_18_1_5": "62f1ed4073f105",
    "s_vpsllq_z_i_2_17_5": "62b1ed4873f105",
    "s_vpsllq_y_i_18_17_5": "62b1ed2073f105",
    "s_vpsllq_x_i_18_17_5": "62b1ed0073f105",
    "s_vpsllq_z_im_18_5": "62f1ed40733305",
    "s_vpsllq_y_im_18_5": "62f1ed20733305",
    "s_vpsllq_x_im_18_5": "62f1ed00733305",
    "s_vpsllq_z_im_2_5": "62f1ed48733305",
    "s_vpsllq_z_x_18_17_19": "62a1f540f3d3",
    "s_vpsllq_y_x_18_17_19": "62a1f520f3d3",
    "s_vpsllq_x_x_18_17_19": "62a1f500f3d3",
    "s_vpsllq_z_x_2_1_3": "62f1f548f3d3",
    "s_vpsllq_z_x_2_17_3": "62f1f540f3d3",
    "s_vpsllq_z_x_18_1_3": "62e1f548f3d3",
    "s_vpsllq_z_xm_18_17": "62e1f540f313",
    "s_vpsllq_y_xm_18_17": "62e1f520f313",
    "s_vpsllq_x_xm_18_17": "62e1f500f313",
    "s_vpsllq_z_xm_2_1": "62f1f548f313",
    "s_vpsllq_z_xm_2_17": "62f1f540f313",
    "s_vpsllq_z_xm_18_1": "62e1f548f313",
    "s_vpsrldq_z_dq_18_17_0": "62b16d4073d900",
    "s_vpsrldq_z_dq_18_17_1": "62b16d4073d901",
    "s_vpsrldq_z_dq_18_17_5": "62b16d4073d905",
    "s_vpsrldq_z_dq_18_17_15": "62b16d4073d90f",
    "s_vpsrldq_z_dq_18_17_16": "62b16d4073d910",
    "s_vpsrldq_z_dq_18_17_17": "62b16d4073d911",
    "s_vpsrldq_z_dq_18_17_255": "62b16d4073d9ff",
    "s_vpsrldq_z_dq_2_1_5": "62f16d4873d905",
    "s_vpsrldq_z_dq_18_1_5": "62f16d4073d905",
    "s_vpsrldq_y_dq_18_17_5": "62b16d2073d905",
    "s_vpsrldq_x_dq_18_17_5": "62b16d0073d905",
    "s_vpsrldq_z_dqm_18_5": "62f16d40731b05",
    "s_vpsrldq_y_dqm_18_5": "62f16d20731b05",
    "s_vpsrldq_x_dqm_18_5": "62f16d00731b05",
    "s_vpsrldq_z_dqm_2_5": "62f16d48731b05",
    "s_vpslldq_z_dq_18_17_0": "62b16d4073f900",
    "s_vpslldq_z_dq_18_17_1": "62b16d4073f901",
    "s_vpslldq_z_dq_18_17_5": "62b16d4073f905",
    "s_vpslldq_z_dq_18_17_15": "62b16d4073f90f",
    "s_vpslldq_z_dq_18_17_16": "62b16d4073f910",
    "s_vpslldq_z_dq_18_17_17": "62b16d4073f911",
    "s_vpslldq_z_dq_18_17_255": "62b16d4073f9ff",
    "s_vpslldq_z_dq_2_1_5": "62f16d4873f905",
    "s_vpslldq_z_dq_18_1_5": "62f16d4073f905",
    "s_vpslldq_y_dq_18_17_5": "62b16d2073f905",
    "s_vpslldq_x_dq_18_17_5": "62b16d0073f905",
    "s_vpslldq_z_dqm_18_5": "62f16d40733b05",
    "s_vpslldq_y_dqm_18_5": "62f16d20733b05",
    "s_vpslldq_x_dqm_18_5": "62f16d00733b05",
    "s_vpslldq_z_dqm_2_5": "62f16d48733b05",
    "s_vpsllvd_z_v_18_17_19": "62a2754047d3",
    "s_vpsllvd_z_v_2_1_3": "62f2754847d3",
    "s_vpsllvd_z_v_2_17_3": "62f2754047d3",
    "s_vpsllvd_y_v_18_17_19": "62a2752047d3",
    "s_vpsllvd_x_v_18_17_19": "62a2750047d3",
    "s_vpsrlvd_z_v_18_17_19": "62a2754045d3",
    "s_vpsrlvd_z_v_2_1_3": "62f2754845d3",
    "s_vpsrlvd_z_v_2_17_3": "62f2754045d3",
    "s_vpsrlvd_y_v_18_17_19": "62a2752045d3",
    "s_vpsrlvd_x_v_18_17_19": "62a2750045d3",
}


def count_of(op, regs, mem, addr, defect):
    """The ONE count of the x and xm forms, or the per-lane counts wrong rule (c) reads."""
    _fn, _mn, form, ln, _d, _a, b, _imm, _asm = op
    if form == "x":
        c = [int.from_bytes(bytes(regs[b][:8]), "little")] * (ln // 128)
    elif defect == "lane-count":
        c = [int.from_bytes(bytes(mem[addr + 16 * i:addr + 16 * i + 8]), "little") for i in range(ln // 128)]
    else:
        c = [int.from_bytes(bytes(mem[addr:addr + 8]), "little") & ((1 << (63 if defect == "m-bit63" else 64)) - 1)] * (ln // 128)
    return [x & 0xff for x in c] if defect == "low8" else c


def step(op, regs, off, seed=b"", defect=None):
    """THE TEXTBOOK. Returns (regs', mem'); no A2 row faults or writes memory."""
    _fn, mn, form, ln, d, a, b, imm, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    mem = bytearray(REF)
    addr = MID + off
    mem[addr:addr + len(seed)] = seed
    if form in ("im", "dqm"):
        src = bytes(mem[addr:addr + 16]) * (nb // 16) if defect == "mem16" else bytes(mem[addr:addr + nb])
    else:
        src = bytes(regs[a][:nb])
    lanes = [src[i:i + 16] for i in range(0, nb, 16)]
    if form in ("i", "im", "x", "xm"):
        opk, e = ESHIFT[mn]
        cs = [imm] * len(lanes) if form in ("i", "im") else count_of(op, regs, mem, addr, defect)
        if defect == "mod":
            cs = [c % (8 * e) for c in cs]
        z = b"".join(lane_shift(opk, e, ln_, c) for ln_, c in zip(lanes, cs))
    elif form == "v":
        cnt = bytes(regs[b][:nb])
        if defect == "el0":
            cnt = cnt[:4] * (nb // 4)
        if defect == "mod":
            cnt = pk([c % 32 for c in els(cnt, 4)], 4)
        z = b"".join(lane_var(VSHIFT[mn], ln_, cnt[i:i + 16]) for ln_, i in zip(lanes, range(0, nb, 16)))
    else:
        left = DQ[mn]
        if defect == "whole":
            t = min(imm, nb)
            z = (bytes(t) + src)[:nb] if left else src[t:] + bytes(t)
        else:
            z = b"".join(lane_dq(left, ln_, imm) for ln_ in lanes)
    if defect == "z-low256" and ln == 512:
        z = z[:32] + bytes(regs[d][32:64])
    dst = d - 16 if (defect == "alias-v" and form in ("i", "im", "dq", "dqm") and d >= 16) else d
    regs[dst][:] = z + bytes(64 - nb)
    return regs, mem


WRONG = [
    ("(a) the EVEX.512 form leaving lanes 3:2 unwritten", "z-low256"),
    ("(b) a count of at least the element width taken modulo the width (the scalar shift's rule)", "mod"),
    ("(c) the m128 count read per 128-bit lane from a len/8-byte read, not once from bits 63:0", "lane-count"),
    ("(d) the xmm/m128 count read from its low 8 bits alone (the immediate's habit)", "low8"),
    ("(e) the memory-source imm form reading 16 bytes, reused for every lane", "mem16"),
    ("(f) the byte shift moving bytes across 128-bit lanes (a whole-vector shift)", "whole"),
    ("(g) an imm form's destination in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(h) the variable shift taking every element's count from element 0", "el0"),
    ("(i) bit 63 of a count from memory lost (D722: no row had it set)", "m-bit63"),
]

ROWS = []
# The counts the x rows carry, per element width in bits (D487 §2.5): 0, 1, in range, the last in range, the width, one
# past it, and two whose low 8 bits read small (2^32 + 1 and 2^63 + 3), which only a 64-bit comparison writes as zero or
# the sign.
def counts(bits):
    return [0, 1, 5, bits - 1, bits, bits + 1, (1 << 32) + 1, (1 << 63) + 3]


VCOUNTS = [0, 1, 5, 15, 16, 31, 32, 33, 0x80000000, 0xffffffff]


def build():
    """(name, op, off, seeds, flags, seed, want=(regs', mem')), the frame and row shape of set AT."""
    ROWS.clear()
    rnd = random.Random(4871)

    def seeds_():
        return {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}

    def add(tag, op, off, seeds, seed=b""):
        seeds = {r: bytes(v) for r, v in seeds.items()}
        f = 0x8d5 if rnd.getrandbits(1) else 0
        ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, seed, step(op, seeds, off, seed)))

    for op in OPS:
        _fn, mn, form, ln, d, a, b, imm, _asm = op
        if form in ("i", "dq"):
            add("s0", op, 0, seeds_())
        elif form in ("im", "dqm"):
            add("a0", op, 0, seeds_())
            add("mis", op, 64 + 8, seeds_())
        elif form == "x":
            bits = 8 * ESHIFT[mn][1]
            cs = counts(bits) if (ln == 512 and d == 18) else [5, (1 << 32) + 1]
            for k, c in enumerate(cs):
                s = seeds_()
                s[b][:8] = c.to_bytes(8, "little")
                add("c%d" % k, op, 0, s)
        elif form == "xm":
            bits = 8 * ESHIFT[mn][1]
            for k, c in enumerate([5, bits, (1 << 32) + 1]):
                # the count at bytes 0..7; bytes 16..63 hold three other in-range counts, which only wrong rule (c) reads
                seed = c.to_bytes(8, "little") + bytes(rnd.getrandbits(8) for _ in range(8))
                for j in (1, 2, 3):
                    seed += (j + 1).to_bytes(8, "little") + bytes(rnd.getrandbits(8) for _ in range(8))
                add("c%d" % k, op, 0, seeds_(), seed)
            seed = (3).to_bytes(8, "little") + bytes(8) + b"".join((j + 7).to_bytes(8, "little") + bytes(8) for j in (1, 2, 3))
            add("mis", op, 64 + 8, seeds_(), seed)
        else:
            s = seeds_()
            vals = [rnd.choice(VCOUNTS) for _ in range(16)]
            vals[0], vals[1] = 1, 33          # element 0 differs from element 1: wrong rule (h) is visible in every row
            s[b][:] = pk(vals, 4)
            add("s0", op, 0, s)
    # D722: after every older row, one for each mnemonic with a count in memory: 2^63 + 1, whose low 63 bits are a count of 1
    for k, mn in enumerate(m for m in ORDER if m in ESHIFT):
        op = next(o for o in OPS if o[0] == "s_%s_%s_xm_18_17" % (mn, "xyz"[k % 3]))
        near = random.Random("row_%s_c63" % op[0])
        seeds = {r: bytes(near.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
        seed = b"".join(c.to_bytes(8, "little") + bytes(near.getrandbits(8) for _ in range(8)) for c in ((1 << 63) + 1, 2, 3, 4))
        ROWS.append(("%s_c63" % op[0], op, 0, seeds, 0, seed, step(op, seeds, 0, seed)))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, seed, want in ROWS:
        got = step(op, seeds, off, seed, defect)
        if got[0] != want[0]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexs_ops.S — D487 set AW: class A's family A2 (the shifts) in set AT's frame (evexmov_probe.c): ZMM1-3",
           "   and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED by",
           "   `mk_evexs_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
           "   unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[8], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexs_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, seed, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            o = o[:64 * 4] + bytes([o[64 * 4] ^ 1]) + o[64 * 4 + 1:]
        z = b"".join(seeds[r] for r in REGS)
        sb = seed + bytes(64 - len(seed))
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, 0, 0, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(o), A.q(bytes(64)),
                      (MID + off) if seed else 0, len(seed), A.q(sb)))
    out.append("};")
    out.append("static const struct zop ZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    """The `BYTES = {…}` block above: clang's bytes for every function, one assembly unit per form (OA.encode_forms)."""
    import oracle_availability as OA
    got = OA.encode_forms([op[8] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[8]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    lines = ["BYTES = {"]
    lines += ['    "%s": "%s",' % (op[0], got[op[8]]) for op in OPS]
    return "\n".join(lines + ["}", ""])


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(sorted(ORDER) == sorted(list(ESHIFT) + list(VSHIFT) + list(DQ)) and len(ORDER) == 13,
        "the textbook has A2's 13 mnemonics, each in one class (%d)" % len(ORDER))
    say({o[1] for o in OPS} == set(ORDER), "every mnemonic has functions")
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[8] for op in OPS])
    bad = [op[0] for op in OPS if got[op[8]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    say(all(b.startswith("62") for b in BYTES.values()), "every encoding is EVEX (62)")
    build()
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    near = [r[0] for r in ROWS if r[0].endswith("_c63")]
    say(len(near) == 8 and [r[0] for r in ROWS][-8:] == near and {r[1][1] for r in ROWS[-8:]} == set(ESHIFT) and {r[1][3] for r in ROWS[-8:]} == {128, 256, 512}
        and disagreements("m-bit63") == near, "a lost bit 63 of a count from memory is refused by the 8 last rows, one a mnemonic and at each length, and by no other (D722)")
    wr = [r for r in ROWS if r[1][3] < 512]
    seen = [r for r in wr if not any(r[6][0][r[1][4]][r[1][3] // 8:]) and any(r[3][r[1][4]][r[1][3] // 8:])]
    say(wr and len(seen) == len(wr), "every register write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    xm = [r for r in ROWS if r[1][2] == "xm"]
    say(xm and all(len(r[5]) == 64 and MID + r[2] + 64 <= len(REF) for r in xm),
        "every count-from-memory row seeds the 64 bytes at RBX, inside the buffer (%d rows)" % len(xm))
    # ⭐ textbook spot checks against the SDM's Operation sections (typed here ONLY as controls on the textbook's own
    # arithmetic, never as row expectations)
    tb = [
        ("psraw 0x8000 >> 1 keeps the sign", lane_shift("sra", 2, pk([0x8000] * 8, 2), 1)[:2], pk([0xc000], 2)),
        ("psraw by 16 fills with the sign", lane_shift("sra", 2, pk([0x8000] * 8, 2), 16)[:2], pk([0xffff], 2)),
        ("psrlw by 16 writes zero", lane_shift("srl", 2, pk([0xffff] * 8, 2), 16)[:2], pk([0], 2)),
        ("psllw by 15 keeps one bit", lane_shift("sll", 2, pk([1] * 8, 2), 15)[:2], pk([0x8000], 2)),
        ("psrlq by 2^32+1 is a 64-bit comparison: zero", lane_shift("srl", 8, pk([-1] * 2, 8), (1 << 32) + 1)[:8], bytes(8)),
        ("psrad by 2^63+3 fills with the sign", lane_shift("sra", 4, pk([-8] * 4, 4), (1 << 63) + 3)[:4], pk([-1], 4)),
        ("psrldq by 1 moves byte 1 to byte 0", lane_dq(False, bytes(range(16)), 1)[:2], bytes([1, 2])),
        ("pslldq by 1 zeroes byte 0", lane_dq(True, bytes(range(16)), 1)[:2], bytes([0, 0])),
        ("psrldq by 16 and by 255 write zero", lane_dq(False, bytes(range(16)), 16) + lane_dq(False, bytes(range(16)), 255),
         bytes(32)),
        ("vpsravd by 0xffffffff fills with the sign", lane_var("sra", pk([-5] * 4, 4), pk([0xffffffff] * 4, 4))[:4],
         pk([-1], 4)),
        ("vpsllvd uses each element's own count", lane_var("sll", pk([1] * 4, 4), pk([0, 1, 2, 32], 4)), pk([1, 2, 4, 0], 4)),
    ]
    for what, got_, want in tb:
        say(got_ == want, "textbook: %s" % what)
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    # ⭐ D487 §6: the two names hwprobe.yml's controls step greps for, READ FROM THE WORKFLOW. Measured on its first run:
    # the counts were widened after the step was written, `--plant-op` then broke the FIRST function (imm 0, not imm 5),
    # and the step reddened on silicon with both plants behaving. A literal typed from one build goes stale at the next.
    import re as _re
    try:
        wf = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    except OSError:
        wf = ""
    d_ = _re.findall(r"grep -q '\^DIFF (\S+) ' evexs_plant\.out", wf)
    r_ = _re.findall(r"grep -q '\^REFUSED (\S+):' evexs_plant-op\.out", wf)
    say(d_ == [PLANT_ROW], "hwprobe.yml's plant step names the plant row %s (it names %s)" % (PLANT_ROW, d_))
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s, which --plant-op breaks (it names %s)"
        % (OPS[0][0], r_))
    try:
        committed = open(os.path.join(HERE, "evexs_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexs_ops.S equals `--asm`")
    print("✅ mk_evexs_rows selftest" if ok else "⛔ mk_evexs_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-34s %s" % (op[0], op[8]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-92s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
