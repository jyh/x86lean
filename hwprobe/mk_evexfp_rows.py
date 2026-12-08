#!/usr/bin/env python3
"""hwprobe/mk_evexfp_rows.py — D494 set BC: class A's family A8, the FP arithmetic (VADDP/VSUBP/VMULP S/D), the 36 packed
FMA3 kinds and the 7 packed conversions (49 kinds) at EVEX.128, EVEX.256 and EVEX.512, registers 0-31, a register or a
memory source, MXCSR read (RC) and written (the sticky flags), refereed by SILICON alone (x86isa refuses all 588 encodings
D494 P1 read). The probe is `evexfp_probe.c`: set AT's probe and frame (ZMM1-3 and ZMM17-19 seeded with 512 random bits
and read back whole, RBX into a 4096-byte buffer of set AL's byte function, set AW's SEED for a memory operand) with
MXCSR in and MXCSR expected added. No A8 form needs a CPUID bit beyond set AT's four (AVX512F + VL).

THE LANE ARITHMETIC IS IMPORTED, THE GEOMETRY IS NEW (D494 §2.3). Each ELEMENT is computed by the lane rule its VEX set
was refereed by on silicon, and `build` refuses a row on which any element differs from that set's second derivation:
  arithmetic   `mk_vexfp_rows.lane_op` (mk_rows's B-series `arith` / `mul`), checked against `tb_lane` (`exact_round`;
               a finite non-zero result's value, as set AF checks it)
  FMA3         `mk_fma_rows.lane_rule`, checked against `lane_textbook` (value and flags)
  conversions  `mk_cvt_rows.lane_rule`, checked against `lane_textbook` (value and flags where it has a say)
What is written HERE, from the SDM's Operation sections and independently of the model, is everything EVEX adds: the
elements of each length (len/w), registers 0-31 (EVEX.R'/V'/X), the zeroing of bits 511:len (a narrowing: 511:len/2),
the memory read sizes (len/8 bytes; a widening len/16), the widening (a len/2-bit source) and narrowing (a len/2-bit
result) geometry, and MXCSR's flags as the OR over EVERY element of the length. FMA3's maddsub/msubadd parity is by
element index, so it is the same in every 128-bit lane. ⚠️ THE INDEPENDENCE LIMIT: this generator and the model share
each lane rule's provenance (both were refereed against silicon at VEX). A defect they shared would still disagree with a
processor on any row that exercises it, and every row here runs on one.

Per kind, 8 functions: EVEX.512 register with every vector operand in 16-31 (17, 18, 19), at 0-15 (1, 2, 3), and with
`src1` (VEX.vvvv; FMA3's operand 2), or a conversion's source, alone in 16-31 (1, 18, 3) / (1, 18); EVEX.256 and EVEX.128
register in 16-31; a memory source at EVEX.512 and EVEX.256 into 17 (src1 18), and at EVEX.128 into 1 (`{evex}`, src1 2).
392 functions, each run twice, 784 rows, none of them FAULT (every exception masked):
  s0  RC = nearest; every IEEE special the older sets designed (NaN, infinity, denormal, signed zero, overflowing and
      tiny values) confined to the TOP 128-bit lane of the length (the last len/128-th of the elements; at EVEX.128, all
      of them), with one element there that must raise a flag (an SNaN, or for VCVTDQ2PS an inexact integer; VCVTDQ2PD
      raises nothing, by IEEE); the other lanes hold moderate values that raise at most PE.
  s1  a DIRECTED RC (down, up, toward zero, cycling by function) over moderate values that round inexactly.
A memory operand is written into the buffer by the row's SEED (at offset 0 in s0 and at an ODD offset in s1); a register
source's bits above its operand are random. The arms are D494 P2's nine wrong rules; each must disagree on at least one
named row, and only within its declared reach.

Usage: mk_evexfp_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros
import mk_vexfp_rows as AF  # noqa: E402  set AF: the arithmetic lane rule and its second derivation
import mk_fma_rows as AG  # noqa: E402  set AG: the FMA3 lane rule and its second derivation
import mk_cvt_rows as AI  # noqa: E402  set AI: the conversion lane rule and its second derivation

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
HALF = {128: "xmm", 256: "xmm", 512: "ymm"}            # the register naming len/2 bits
MX = 0x1f80
ODD = 3 * 64 + 5
DEMAND = ("vfmadd213pd", "vfmadd213ps", "vsubpd", "vmulpd", "vaddpd", "vmulps", "vfnmadd231pd", "vfnmadd231ps",
          "vcvtdq2ps", "vsubps", "vcvtps2pd", "vfmsub213pd", "vcvtdq2pd", "vfmadd231pd", "vfnmadd132pd", "vfnmadd132ps",
          "vaddps", "vcvtpd2ps", "vcvttps2dq", "vfmadd132pd", "vfmadd132ps", "vfnmadd213pd", "vfnmadd213ps",
          "vfmadd231ps", "vcvtps2dq")
_FMA = ["v%s%s%s" % (k, o, t) for k in ("fmadd", "fmsub", "fnmadd", "fnmsub", "fmaddsub", "fmsubadd")
        for o in ("132", "213", "231") for t in ("ps", "pd")]
_AR = ["v%s%s" % (op, t) for op in ("add", "sub", "mul") for t in ("ps", "pd")]
_CV = ["vcvtdq2ps", "vcvtps2dq", "vcvttps2dq", "vcvtdq2pd", "vcvttpd2dq", "vcvtps2pd", "vcvtpd2ps"]
# §2.2's row order: the demand order, then the 24 kinds with no demand by name.
KINDS = DEMAND + tuple(sorted(set(_AR + _FMA + _CV) - set(DEMAND)))
FMA_KIND = {"fmadd": "madd", "fmsub": "msub", "fnmadd": "nmadd", "fnmsub": "nmsub", "fmaddsub": "maddsub",
            "fmsubadd": "msubadd"}
CV_KIND = {"v" + m: k for k, m in AI.MNEMONIC.items()}
PLANT_ROW = "u_vfmadd213pd_z_r_17_18_19_s0"
SNAN = {32: 0x7f800123, 64: 0x7ff0000000000789}
# the one element of a conversion's s0 top lane that must raise a flag (None: VCVTDQ2PD raises nothing, by IEEE)
CV_FLAG = {"dq2ps": 16777219, "ps2dq": 0x7fc00123, "tps2dq": 0x7fc00123, "tpd2dq": 0x7ff8000000000123,
           "ps2pd": 0x7f800567, "pd2ps": 0x7ff0000000000567, "dq2pd": None}


def parse(mn):
    """('ar', op, w) | ('fma', (kind, ord), w) | ('cv', kind, None)."""
    if mn in CV_KIND:
        return "cv", CV_KIND[mn], None
    m = re.fullmatch(r"v(f[a-z]+?)(132|213|231)p([sd])", mn)
    if m:
        return "fma", (FMA_KIND[m.group(1)], m.group(2)), 32 if m.group(3) == "s" else 64
    m = re.fullmatch(r"v(add|sub|mul)p([sd])", mn)
    return "ar", m.group(1), 32 if m.group(2) == "s" else 64


def geom(mn, ln):
    """(source element bits, result element bits, element count, source operand bits, result bits) at length ln."""
    fam, det, w = parse(mn)
    if fam != "cv":
        return w, w, ln // w, ln, ln
    _p, _o, _pp, sw, dw, g, _rc = AI.KINDS[det]
    if g == "same":
        return sw, dw, ln // sw, ln, ln
    if g == "widen":
        return sw, dw, ln // dw, ln // 2, ln
    return sw, dw, ln // sw, ln, ln // 2


def ops():
    """(function, mnemonic, len, src, regs, asm). regs: (dst, src1, src2) for arithmetic and FMA3 at a register source,
    (dst, src1) at a memory source; (dst, src) / (dst,) for a conversion."""
    out = []
    for mn in KINDS:
        cv = parse(mn)[0] == "cv"
        fns = [(512, "r", (17, 18, 19)), (512, "r", (1, 2, 3)), (512, "r", (1, 18, 3)), (256, "r", (17, 18, 19)),
               (128, "r", (17, 18, 19)), (512, "m", (17, 18)), (256, "m", (17, 18)), (128, "m", (1, 2))]
        for ln, src, regs in fns:
            if cv:
                regs = regs[:2] if src == "r" else regs[:1]
            t, w = W[ln]
            pre = "{evex} " if (ln != 512 and all(x < 16 for x in regs)) else ""
            if cv:
                g = AI.KINDS[CV_KIND[mn]][5]
                sr = HALF[ln] if g == "widen" else w
                dr = HALF[ln] if g == "narrow" else w
                m2 = mn + ({128: "x", 256: "y", 512: ""}[ln] if (g == "narrow" and src == "m") else "")
                rm = "(%rbx)" if src == "m" else "%%%s%d" % (sr, regs[1])
                a = "%s%s %s, %%%s%d" % (pre, m2, rm, dr, regs[0])
            else:
                rm = "(%rbx)" if src == "m" else "%%%s%d" % (w, regs[2])
                a = "%s%s %s, %%%s%d, %%%s%d" % (pre, mn, rm, w, regs[1], w, regs[0])
            name = "u_%s_%s_%s_%s" % (mn, t, src, "_".join(str(x) for x in regs))
            out.append((name, mn, ln, src, regs, a))
    return out


OPS = ops()
# clang's encoding of every function, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "u_vfmadd213pd_z_r_17_18_19": "62a2ed40a8cb",
    "u_vfmadd213pd_z_r_1_2_3": "62f2ed48a8cb",
    "u_vfmadd213pd_z_r_1_18_3": "62f2ed40a8cb",
    "u_vfmadd213pd_y_r_17_18_19": "62a2ed20a8cb",
    "u_vfmadd213pd_x_r_17_18_19": "62a2ed00a8cb",
    "u_vfmadd213pd_z_m_17_18": "62e2ed40a80b",
    "u_vfmadd213pd_y_m_17_18": "62e2ed20a80b",
    "u_vfmadd213pd_x_m_1_2": "62f2ed08a80b",
    "u_vfmadd213ps_z_r_17_18_19": "62a26d40a8cb",
    "u_vfmadd213ps_z_r_1_2_3": "62f26d48a8cb",
    "u_vfmadd213ps_z_r_1_18_3": "62f26d40a8cb",
    "u_vfmadd213ps_y_r_17_18_19": "62a26d20a8cb",
    "u_vfmadd213ps_x_r_17_18_19": "62a26d00a8cb",
    "u_vfmadd213ps_z_m_17_18": "62e26d40a80b",
    "u_vfmadd213ps_y_m_17_18": "62e26d20a80b",
    "u_vfmadd213ps_x_m_1_2": "62f26d08a80b",
    "u_vsubpd_z_r_17_18_19": "62a1ed405ccb",
    "u_vsubpd_z_r_1_2_3": "62f1ed485ccb",
    "u_vsubpd_z_r_1_18_3": "62f1ed405ccb",
    "u_vsubpd_y_r_17_18_19": "62a1ed205ccb",
    "u_vsubpd_x_r_17_18_19": "62a1ed005ccb",
    "u_vsubpd_z_m_17_18": "62e1ed405c0b",
    "u_vsubpd_y_m_17_18": "62e1ed205c0b",
    "u_vsubpd_x_m_1_2": "62f1ed085c0b",
    "u_vmulpd_z_r_17_18_19": "62a1ed4059cb",
    "u_vmulpd_z_r_1_2_3": "62f1ed4859cb",
    "u_vmulpd_z_r_1_18_3": "62f1ed4059cb",
    "u_vmulpd_y_r_17_18_19": "62a1ed2059cb",
    "u_vmulpd_x_r_17_18_19": "62a1ed0059cb",
    "u_vmulpd_z_m_17_18": "62e1ed40590b",
    "u_vmulpd_y_m_17_18": "62e1ed20590b",
    "u_vmulpd_x_m_1_2": "62f1ed08590b",
    "u_vaddpd_z_r_17_18_19": "62a1ed4058cb",
    "u_vaddpd_z_r_1_2_3": "62f1ed4858cb",
    "u_vaddpd_z_r_1_18_3": "62f1ed4058cb",
    "u_vaddpd_y_r_17_18_19": "62a1ed2058cb",
    "u_vaddpd_x_r_17_18_19": "62a1ed0058cb",
    "u_vaddpd_z_m_17_18": "62e1ed40580b",
    "u_vaddpd_y_m_17_18": "62e1ed20580b",
    "u_vaddpd_x_m_1_2": "62f1ed08580b",
    "u_vmulps_z_r_17_18_19": "62a16c4059cb",
    "u_vmulps_z_r_1_2_3": "62f16c4859cb",
    "u_vmulps_z_r_1_18_3": "62f16c4059cb",
    "u_vmulps_y_r_17_18_19": "62a16c2059cb",
    "u_vmulps_x_r_17_18_19": "62a16c0059cb",
    "u_vmulps_z_m_17_18": "62e16c40590b",
    "u_vmulps_y_m_17_18": "62e16c20590b",
    "u_vmulps_x_m_1_2": "62f16c08590b",
    "u_vfnmadd231pd_z_r_17_18_19": "62a2ed40bccb",
    "u_vfnmadd231pd_z_r_1_2_3": "62f2ed48bccb",
    "u_vfnmadd231pd_z_r_1_18_3": "62f2ed40bccb",
    "u_vfnmadd231pd_y_r_17_18_19": "62a2ed20bccb",
    "u_vfnmadd231pd_x_r_17_18_19": "62a2ed00bccb",
    "u_vfnmadd231pd_z_m_17_18": "62e2ed40bc0b",
    "u_vfnmadd231pd_y_m_17_18": "62e2ed20bc0b",
    "u_vfnmadd231pd_x_m_1_2": "62f2ed08bc0b",
    "u_vfnmadd231ps_z_r_17_18_19": "62a26d40bccb",
    "u_vfnmadd231ps_z_r_1_2_3": "62f26d48bccb",
    "u_vfnmadd231ps_z_r_1_18_3": "62f26d40bccb",
    "u_vfnmadd231ps_y_r_17_18_19": "62a26d20bccb",
    "u_vfnmadd231ps_x_r_17_18_19": "62a26d00bccb",
    "u_vfnmadd231ps_z_m_17_18": "62e26d40bc0b",
    "u_vfnmadd231ps_y_m_17_18": "62e26d20bc0b",
    "u_vfnmadd231ps_x_m_1_2": "62f26d08bc0b",
    "u_vcvtdq2ps_z_r_17_18": "62a17c485bca",
    "u_vcvtdq2ps_z_r_1_2": "62f17c485bca",
    "u_vcvtdq2ps_z_r_1_18": "62b17c485bca",
    "u_vcvtdq2ps_y_r_17_18": "62a17c285bca",
    "u_vcvtdq2ps_x_r_17_18": "62a17c085bca",
    "u_vcvtdq2ps_z_m_17": "62e17c485b0b",
    "u_vcvtdq2ps_y_m_17": "62e17c285b0b",
    "u_vcvtdq2ps_x_m_1": "62f17c085b0b",
    "u_vsubps_z_r_17_18_19": "62a16c405ccb",
    "u_vsubps_z_r_1_2_3": "62f16c485ccb",
    "u_vsubps_z_r_1_18_3": "62f16c405ccb",
    "u_vsubps_y_r_17_18_19": "62a16c205ccb",
    "u_vsubps_x_r_17_18_19": "62a16c005ccb",
    "u_vsubps_z_m_17_18": "62e16c405c0b",
    "u_vsubps_y_m_17_18": "62e16c205c0b",
    "u_vsubps_x_m_1_2": "62f16c085c0b",
    "u_vcvtps2pd_z_r_17_18": "62a17c485aca",
    "u_vcvtps2pd_z_r_1_2": "62f17c485aca",
    "u_vcvtps2pd_z_r_1_18": "62b17c485aca",
    "u_vcvtps2pd_y_r_17_18": "62a17c285aca",
    "u_vcvtps2pd_x_r_17_18": "62a17c085aca",
    "u_vcvtps2pd_z_m_17": "62e17c485a0b",
    "u_vcvtps2pd_y_m_17": "62e17c285a0b",
    "u_vcvtps2pd_x_m_1": "62f17c085a0b",
    "u_vfmsub213pd_z_r_17_18_19": "62a2ed40aacb",
    "u_vfmsub213pd_z_r_1_2_3": "62f2ed48aacb",
    "u_vfmsub213pd_z_r_1_18_3": "62f2ed40aacb",
    "u_vfmsub213pd_y_r_17_18_19": "62a2ed20aacb",
    "u_vfmsub213pd_x_r_17_18_19": "62a2ed00aacb",
    "u_vfmsub213pd_z_m_17_18": "62e2ed40aa0b",
    "u_vfmsub213pd_y_m_17_18": "62e2ed20aa0b",
    "u_vfmsub213pd_x_m_1_2": "62f2ed08aa0b",
    "u_vcvtdq2pd_z_r_17_18": "62a17e48e6ca",
    "u_vcvtdq2pd_z_r_1_2": "62f17e48e6ca",
    "u_vcvtdq2pd_z_r_1_18": "62b17e48e6ca",
    "u_vcvtdq2pd_y_r_17_18": "62a17e28e6ca",
    "u_vcvtdq2pd_x_r_17_18": "62a17e08e6ca",
    "u_vcvtdq2pd_z_m_17": "62e17e48e60b",
    "u_vcvtdq2pd_y_m_17": "62e17e28e60b",
    "u_vcvtdq2pd_x_m_1": "62f17e08e60b",
    "u_vfmadd231pd_z_r_17_18_19": "62a2ed40b8cb",
    "u_vfmadd231pd_z_r_1_2_3": "62f2ed48b8cb",
    "u_vfmadd231pd_z_r_1_18_3": "62f2ed40b8cb",
    "u_vfmadd231pd_y_r_17_18_19": "62a2ed20b8cb",
    "u_vfmadd231pd_x_r_17_18_19": "62a2ed00b8cb",
    "u_vfmadd231pd_z_m_17_18": "62e2ed40b80b",
    "u_vfmadd231pd_y_m_17_18": "62e2ed20b80b",
    "u_vfmadd231pd_x_m_1_2": "62f2ed08b80b",
    "u_vfnmadd132pd_z_r_17_18_19": "62a2ed409ccb",
    "u_vfnmadd132pd_z_r_1_2_3": "62f2ed489ccb",
    "u_vfnmadd132pd_z_r_1_18_3": "62f2ed409ccb",
    "u_vfnmadd132pd_y_r_17_18_19": "62a2ed209ccb",
    "u_vfnmadd132pd_x_r_17_18_19": "62a2ed009ccb",
    "u_vfnmadd132pd_z_m_17_18": "62e2ed409c0b",
    "u_vfnmadd132pd_y_m_17_18": "62e2ed209c0b",
    "u_vfnmadd132pd_x_m_1_2": "62f2ed089c0b",
    "u_vfnmadd132ps_z_r_17_18_19": "62a26d409ccb",
    "u_vfnmadd132ps_z_r_1_2_3": "62f26d489ccb",
    "u_vfnmadd132ps_z_r_1_18_3": "62f26d409ccb",
    "u_vfnmadd132ps_y_r_17_18_19": "62a26d209ccb",
    "u_vfnmadd132ps_x_r_17_18_19": "62a26d009ccb",
    "u_vfnmadd132ps_z_m_17_18": "62e26d409c0b",
    "u_vfnmadd132ps_y_m_17_18": "62e26d209c0b",
    "u_vfnmadd132ps_x_m_1_2": "62f26d089c0b",
    "u_vaddps_z_r_17_18_19": "62a16c4058cb",
    "u_vaddps_z_r_1_2_3": "62f16c4858cb",
    "u_vaddps_z_r_1_18_3": "62f16c4058cb",
    "u_vaddps_y_r_17_18_19": "62a16c2058cb",
    "u_vaddps_x_r_17_18_19": "62a16c0058cb",
    "u_vaddps_z_m_17_18": "62e16c40580b",
    "u_vaddps_y_m_17_18": "62e16c20580b",
    "u_vaddps_x_m_1_2": "62f16c08580b",
    "u_vcvtpd2ps_z_r_17_18": "62a1fd485aca",
    "u_vcvtpd2ps_z_r_1_2": "62f1fd485aca",
    "u_vcvtpd2ps_z_r_1_18": "62b1fd485aca",
    "u_vcvtpd2ps_y_r_17_18": "62a1fd285aca",
    "u_vcvtpd2ps_x_r_17_18": "62a1fd085aca",
    "u_vcvtpd2ps_z_m_17": "62e1fd485a0b",
    "u_vcvtpd2ps_y_m_17": "62e1fd285a0b",
    "u_vcvtpd2ps_x_m_1": "62f1fd085a0b",
    "u_vcvttps2dq_z_r_17_18": "62a17e485bca",
    "u_vcvttps2dq_z_r_1_2": "62f17e485bca",
    "u_vcvttps2dq_z_r_1_18": "62b17e485bca",
    "u_vcvttps2dq_y_r_17_18": "62a17e285bca",
    "u_vcvttps2dq_x_r_17_18": "62a17e085bca",
    "u_vcvttps2dq_z_m_17": "62e17e485b0b",
    "u_vcvttps2dq_y_m_17": "62e17e285b0b",
    "u_vcvttps2dq_x_m_1": "62f17e085b0b",
    "u_vfmadd132pd_z_r_17_18_19": "62a2ed4098cb",
    "u_vfmadd132pd_z_r_1_2_3": "62f2ed4898cb",
    "u_vfmadd132pd_z_r_1_18_3": "62f2ed4098cb",
    "u_vfmadd132pd_y_r_17_18_19": "62a2ed2098cb",
    "u_vfmadd132pd_x_r_17_18_19": "62a2ed0098cb",
    "u_vfmadd132pd_z_m_17_18": "62e2ed40980b",
    "u_vfmadd132pd_y_m_17_18": "62e2ed20980b",
    "u_vfmadd132pd_x_m_1_2": "62f2ed08980b",
    "u_vfmadd132ps_z_r_17_18_19": "62a26d4098cb",
    "u_vfmadd132ps_z_r_1_2_3": "62f26d4898cb",
    "u_vfmadd132ps_z_r_1_18_3": "62f26d4098cb",
    "u_vfmadd132ps_y_r_17_18_19": "62a26d2098cb",
    "u_vfmadd132ps_x_r_17_18_19": "62a26d0098cb",
    "u_vfmadd132ps_z_m_17_18": "62e26d40980b",
    "u_vfmadd132ps_y_m_17_18": "62e26d20980b",
    "u_vfmadd132ps_x_m_1_2": "62f26d08980b",
    "u_vfnmadd213pd_z_r_17_18_19": "62a2ed40accb",
    "u_vfnmadd213pd_z_r_1_2_3": "62f2ed48accb",
    "u_vfnmadd213pd_z_r_1_18_3": "62f2ed40accb",
    "u_vfnmadd213pd_y_r_17_18_19": "62a2ed20accb",
    "u_vfnmadd213pd_x_r_17_18_19": "62a2ed00accb",
    "u_vfnmadd213pd_z_m_17_18": "62e2ed40ac0b",
    "u_vfnmadd213pd_y_m_17_18": "62e2ed20ac0b",
    "u_vfnmadd213pd_x_m_1_2": "62f2ed08ac0b",
    "u_vfnmadd213ps_z_r_17_18_19": "62a26d40accb",
    "u_vfnmadd213ps_z_r_1_2_3": "62f26d48accb",
    "u_vfnmadd213ps_z_r_1_18_3": "62f26d40accb",
    "u_vfnmadd213ps_y_r_17_18_19": "62a26d20accb",
    "u_vfnmadd213ps_x_r_17_18_19": "62a26d00accb",
    "u_vfnmadd213ps_z_m_17_18": "62e26d40ac0b",
    "u_vfnmadd213ps_y_m_17_18": "62e26d20ac0b",
    "u_vfnmadd213ps_x_m_1_2": "62f26d08ac0b",
    "u_vfmadd231ps_z_r_17_18_19": "62a26d40b8cb",
    "u_vfmadd231ps_z_r_1_2_3": "62f26d48b8cb",
    "u_vfmadd231ps_z_r_1_18_3": "62f26d40b8cb",
    "u_vfmadd231ps_y_r_17_18_19": "62a26d20b8cb",
    "u_vfmadd231ps_x_r_17_18_19": "62a26d00b8cb",
    "u_vfmadd231ps_z_m_17_18": "62e26d40b80b",
    "u_vfmadd231ps_y_m_17_18": "62e26d20b80b",
    "u_vfmadd231ps_x_m_1_2": "62f26d08b80b",
    "u_vcvtps2dq_z_r_17_18": "62a17d485bca",
    "u_vcvtps2dq_z_r_1_2": "62f17d485bca",
    "u_vcvtps2dq_z_r_1_18": "62b17d485bca",
    "u_vcvtps2dq_y_r_17_18": "62a17d285bca",
    "u_vcvtps2dq_x_r_17_18": "62a17d085bca",
    "u_vcvtps2dq_z_m_17": "62e17d485b0b",
    "u_vcvtps2dq_y_m_17": "62e17d285b0b",
    "u_vcvtps2dq_x_m_1": "62f17d085b0b",
    "u_vcvttpd2dq_z_r_17_18": "62a1fd48e6ca",
    "u_vcvttpd2dq_z_r_1_2": "62f1fd48e6ca",
    "u_vcvttpd2dq_z_r_1_18": "62b1fd48e6ca",
    "u_vcvttpd2dq_y_r_17_18": "62a1fd28e6ca",
    "u_vcvttpd2dq_x_r_17_18": "62a1fd08e6ca",
    "u_vcvttpd2dq_z_m_17": "62e1fd48e60b",
    "u_vcvttpd2dq_y_m_17": "62e1fd28e60b",
    "u_vcvttpd2dq_x_m_1": "62f1fd08e60b",
    "u_vfmaddsub132pd_z_r_17_18_19": "62a2ed4096cb",
    "u_vfmaddsub132pd_z_r_1_2_3": "62f2ed4896cb",
    "u_vfmaddsub132pd_z_r_1_18_3": "62f2ed4096cb",
    "u_vfmaddsub132pd_y_r_17_18_19": "62a2ed2096cb",
    "u_vfmaddsub132pd_x_r_17_18_19": "62a2ed0096cb",
    "u_vfmaddsub132pd_z_m_17_18": "62e2ed40960b",
    "u_vfmaddsub132pd_y_m_17_18": "62e2ed20960b",
    "u_vfmaddsub132pd_x_m_1_2": "62f2ed08960b",
    "u_vfmaddsub132ps_z_r_17_18_19": "62a26d4096cb",
    "u_vfmaddsub132ps_z_r_1_2_3": "62f26d4896cb",
    "u_vfmaddsub132ps_z_r_1_18_3": "62f26d4096cb",
    "u_vfmaddsub132ps_y_r_17_18_19": "62a26d2096cb",
    "u_vfmaddsub132ps_x_r_17_18_19": "62a26d0096cb",
    "u_vfmaddsub132ps_z_m_17_18": "62e26d40960b",
    "u_vfmaddsub132ps_y_m_17_18": "62e26d20960b",
    "u_vfmaddsub132ps_x_m_1_2": "62f26d08960b",
    "u_vfmaddsub213pd_z_r_17_18_19": "62a2ed40a6cb",
    "u_vfmaddsub213pd_z_r_1_2_3": "62f2ed48a6cb",
    "u_vfmaddsub213pd_z_r_1_18_3": "62f2ed40a6cb",
    "u_vfmaddsub213pd_y_r_17_18_19": "62a2ed20a6cb",
    "u_vfmaddsub213pd_x_r_17_18_19": "62a2ed00a6cb",
    "u_vfmaddsub213pd_z_m_17_18": "62e2ed40a60b",
    "u_vfmaddsub213pd_y_m_17_18": "62e2ed20a60b",
    "u_vfmaddsub213pd_x_m_1_2": "62f2ed08a60b",
    "u_vfmaddsub213ps_z_r_17_18_19": "62a26d40a6cb",
    "u_vfmaddsub213ps_z_r_1_2_3": "62f26d48a6cb",
    "u_vfmaddsub213ps_z_r_1_18_3": "62f26d40a6cb",
    "u_vfmaddsub213ps_y_r_17_18_19": "62a26d20a6cb",
    "u_vfmaddsub213ps_x_r_17_18_19": "62a26d00a6cb",
    "u_vfmaddsub213ps_z_m_17_18": "62e26d40a60b",
    "u_vfmaddsub213ps_y_m_17_18": "62e26d20a60b",
    "u_vfmaddsub213ps_x_m_1_2": "62f26d08a60b",
    "u_vfmaddsub231pd_z_r_17_18_19": "62a2ed40b6cb",
    "u_vfmaddsub231pd_z_r_1_2_3": "62f2ed48b6cb",
    "u_vfmaddsub231pd_z_r_1_18_3": "62f2ed40b6cb",
    "u_vfmaddsub231pd_y_r_17_18_19": "62a2ed20b6cb",
    "u_vfmaddsub231pd_x_r_17_18_19": "62a2ed00b6cb",
    "u_vfmaddsub231pd_z_m_17_18": "62e2ed40b60b",
    "u_vfmaddsub231pd_y_m_17_18": "62e2ed20b60b",
    "u_vfmaddsub231pd_x_m_1_2": "62f2ed08b60b",
    "u_vfmaddsub231ps_z_r_17_18_19": "62a26d40b6cb",
    "u_vfmaddsub231ps_z_r_1_2_3": "62f26d48b6cb",
    "u_vfmaddsub231ps_z_r_1_18_3": "62f26d40b6cb",
    "u_vfmaddsub231ps_y_r_17_18_19": "62a26d20b6cb",
    "u_vfmaddsub231ps_x_r_17_18_19": "62a26d00b6cb",
    "u_vfmaddsub231ps_z_m_17_18": "62e26d40b60b",
    "u_vfmaddsub231ps_y_m_17_18": "62e26d20b60b",
    "u_vfmaddsub231ps_x_m_1_2": "62f26d08b60b",
    "u_vfmsub132pd_z_r_17_18_19": "62a2ed409acb",
    "u_vfmsub132pd_z_r_1_2_3": "62f2ed489acb",
    "u_vfmsub132pd_z_r_1_18_3": "62f2ed409acb",
    "u_vfmsub132pd_y_r_17_18_19": "62a2ed209acb",
    "u_vfmsub132pd_x_r_17_18_19": "62a2ed009acb",
    "u_vfmsub132pd_z_m_17_18": "62e2ed409a0b",
    "u_vfmsub132pd_y_m_17_18": "62e2ed209a0b",
    "u_vfmsub132pd_x_m_1_2": "62f2ed089a0b",
    "u_vfmsub132ps_z_r_17_18_19": "62a26d409acb",
    "u_vfmsub132ps_z_r_1_2_3": "62f26d489acb",
    "u_vfmsub132ps_z_r_1_18_3": "62f26d409acb",
    "u_vfmsub132ps_y_r_17_18_19": "62a26d209acb",
    "u_vfmsub132ps_x_r_17_18_19": "62a26d009acb",
    "u_vfmsub132ps_z_m_17_18": "62e26d409a0b",
    "u_vfmsub132ps_y_m_17_18": "62e26d209a0b",
    "u_vfmsub132ps_x_m_1_2": "62f26d089a0b",
    "u_vfmsub213ps_z_r_17_18_19": "62a26d40aacb",
    "u_vfmsub213ps_z_r_1_2_3": "62f26d48aacb",
    "u_vfmsub213ps_z_r_1_18_3": "62f26d40aacb",
    "u_vfmsub213ps_y_r_17_18_19": "62a26d20aacb",
    "u_vfmsub213ps_x_r_17_18_19": "62a26d00aacb",
    "u_vfmsub213ps_z_m_17_18": "62e26d40aa0b",
    "u_vfmsub213ps_y_m_17_18": "62e26d20aa0b",
    "u_vfmsub213ps_x_m_1_2": "62f26d08aa0b",
    "u_vfmsub231pd_z_r_17_18_19": "62a2ed40bacb",
    "u_vfmsub231pd_z_r_1_2_3": "62f2ed48bacb",
    "u_vfmsub231pd_z_r_1_18_3": "62f2ed40bacb",
    "u_vfmsub231pd_y_r_17_18_19": "62a2ed20bacb",
    "u_vfmsub231pd_x_r_17_18_19": "62a2ed00bacb",
    "u_vfmsub231pd_z_m_17_18": "62e2ed40ba0b",
    "u_vfmsub231pd_y_m_17_18": "62e2ed20ba0b",
    "u_vfmsub231pd_x_m_1_2": "62f2ed08ba0b",
    "u_vfmsub231ps_z_r_17_18_19": "62a26d40bacb",
    "u_vfmsub231ps_z_r_1_2_3": "62f26d48bacb",
    "u_vfmsub231ps_z_r_1_18_3": "62f26d40bacb",
    "u_vfmsub231ps_y_r_17_18_19": "62a26d20bacb",
    "u_vfmsub231ps_x_r_17_18_19": "62a26d00bacb",
    "u_vfmsub231ps_z_m_17_18": "62e26d40ba0b",
    "u_vfmsub231ps_y_m_17_18": "62e26d20ba0b",
    "u_vfmsub231ps_x_m_1_2": "62f26d08ba0b",
    "u_vfmsubadd132pd_z_r_17_18_19": "62a2ed4097cb",
    "u_vfmsubadd132pd_z_r_1_2_3": "62f2ed4897cb",
    "u_vfmsubadd132pd_z_r_1_18_3": "62f2ed4097cb",
    "u_vfmsubadd132pd_y_r_17_18_19": "62a2ed2097cb",
    "u_vfmsubadd132pd_x_r_17_18_19": "62a2ed0097cb",
    "u_vfmsubadd132pd_z_m_17_18": "62e2ed40970b",
    "u_vfmsubadd132pd_y_m_17_18": "62e2ed20970b",
    "u_vfmsubadd132pd_x_m_1_2": "62f2ed08970b",
    "u_vfmsubadd132ps_z_r_17_18_19": "62a26d4097cb",
    "u_vfmsubadd132ps_z_r_1_2_3": "62f26d4897cb",
    "u_vfmsubadd132ps_z_r_1_18_3": "62f26d4097cb",
    "u_vfmsubadd132ps_y_r_17_18_19": "62a26d2097cb",
    "u_vfmsubadd132ps_x_r_17_18_19": "62a26d0097cb",
    "u_vfmsubadd132ps_z_m_17_18": "62e26d40970b",
    "u_vfmsubadd132ps_y_m_17_18": "62e26d20970b",
    "u_vfmsubadd132ps_x_m_1_2": "62f26d08970b",
    "u_vfmsubadd213pd_z_r_17_18_19": "62a2ed40a7cb",
    "u_vfmsubadd213pd_z_r_1_2_3": "62f2ed48a7cb",
    "u_vfmsubadd213pd_z_r_1_18_3": "62f2ed40a7cb",
    "u_vfmsubadd213pd_y_r_17_18_19": "62a2ed20a7cb",
    "u_vfmsubadd213pd_x_r_17_18_19": "62a2ed00a7cb",
    "u_vfmsubadd213pd_z_m_17_18": "62e2ed40a70b",
    "u_vfmsubadd213pd_y_m_17_18": "62e2ed20a70b",
    "u_vfmsubadd213pd_x_m_1_2": "62f2ed08a70b",
    "u_vfmsubadd213ps_z_r_17_18_19": "62a26d40a7cb",
    "u_vfmsubadd213ps_z_r_1_2_3": "62f26d48a7cb",
    "u_vfmsubadd213ps_z_r_1_18_3": "62f26d40a7cb",
    "u_vfmsubadd213ps_y_r_17_18_19": "62a26d20a7cb",
    "u_vfmsubadd213ps_x_r_17_18_19": "62a26d00a7cb",
    "u_vfmsubadd213ps_z_m_17_18": "62e26d40a70b",
    "u_vfmsubadd213ps_y_m_17_18": "62e26d20a70b",
    "u_vfmsubadd213ps_x_m_1_2": "62f26d08a70b",
    "u_vfmsubadd231pd_z_r_17_18_19": "62a2ed40b7cb",
    "u_vfmsubadd231pd_z_r_1_2_3": "62f2ed48b7cb",
    "u_vfmsubadd231pd_z_r_1_18_3": "62f2ed40b7cb",
    "u_vfmsubadd231pd_y_r_17_18_19": "62a2ed20b7cb",
    "u_vfmsubadd231pd_x_r_17_18_19": "62a2ed00b7cb",
    "u_vfmsubadd231pd_z_m_17_18": "62e2ed40b70b",
    "u_vfmsubadd231pd_y_m_17_18": "62e2ed20b70b",
    "u_vfmsubadd231pd_x_m_1_2": "62f2ed08b70b",
    "u_vfmsubadd231ps_z_r_17_18_19": "62a26d40b7cb",
    "u_vfmsubadd231ps_z_r_1_2_3": "62f26d48b7cb",
    "u_vfmsubadd231ps_z_r_1_18_3": "62f26d40b7cb",
    "u_vfmsubadd231ps_y_r_17_18_19": "62a26d20b7cb",
    "u_vfmsubadd231ps_x_r_17_18_19": "62a26d00b7cb",
    "u_vfmsubadd231ps_z_m_17_18": "62e26d40b70b",
    "u_vfmsubadd231ps_y_m_17_18": "62e26d20b70b",
    "u_vfmsubadd231ps_x_m_1_2": "62f26d08b70b",
    "u_vfnmsub132pd_z_r_17_18_19": "62a2ed409ecb",
    "u_vfnmsub132pd_z_r_1_2_3": "62f2ed489ecb",
    "u_vfnmsub132pd_z_r_1_18_3": "62f2ed409ecb",
    "u_vfnmsub132pd_y_r_17_18_19": "62a2ed209ecb",
    "u_vfnmsub132pd_x_r_17_18_19": "62a2ed009ecb",
    "u_vfnmsub132pd_z_m_17_18": "62e2ed409e0b",
    "u_vfnmsub132pd_y_m_17_18": "62e2ed209e0b",
    "u_vfnmsub132pd_x_m_1_2": "62f2ed089e0b",
    "u_vfnmsub132ps_z_r_17_18_19": "62a26d409ecb",
    "u_vfnmsub132ps_z_r_1_2_3": "62f26d489ecb",
    "u_vfnmsub132ps_z_r_1_18_3": "62f26d409ecb",
    "u_vfnmsub132ps_y_r_17_18_19": "62a26d209ecb",
    "u_vfnmsub132ps_x_r_17_18_19": "62a26d009ecb",
    "u_vfnmsub132ps_z_m_17_18": "62e26d409e0b",
    "u_vfnmsub132ps_y_m_17_18": "62e26d209e0b",
    "u_vfnmsub132ps_x_m_1_2": "62f26d089e0b",
    "u_vfnmsub213pd_z_r_17_18_19": "62a2ed40aecb",
    "u_vfnmsub213pd_z_r_1_2_3": "62f2ed48aecb",
    "u_vfnmsub213pd_z_r_1_18_3": "62f2ed40aecb",
    "u_vfnmsub213pd_y_r_17_18_19": "62a2ed20aecb",
    "u_vfnmsub213pd_x_r_17_18_19": "62a2ed00aecb",
    "u_vfnmsub213pd_z_m_17_18": "62e2ed40ae0b",
    "u_vfnmsub213pd_y_m_17_18": "62e2ed20ae0b",
    "u_vfnmsub213pd_x_m_1_2": "62f2ed08ae0b",
    "u_vfnmsub213ps_z_r_17_18_19": "62a26d40aecb",
    "u_vfnmsub213ps_z_r_1_2_3": "62f26d48aecb",
    "u_vfnmsub213ps_z_r_1_18_3": "62f26d40aecb",
    "u_vfnmsub213ps_y_r_17_18_19": "62a26d20aecb",
    "u_vfnmsub213ps_x_r_17_18_19": "62a26d00aecb",
    "u_vfnmsub213ps_z_m_17_18": "62e26d40ae0b",
    "u_vfnmsub213ps_y_m_17_18": "62e26d20ae0b",
    "u_vfnmsub213ps_x_m_1_2": "62f26d08ae0b",
    "u_vfnmsub231pd_z_r_17_18_19": "62a2ed40becb",
    "u_vfnmsub231pd_z_r_1_2_3": "62f2ed48becb",
    "u_vfnmsub231pd_z_r_1_18_3": "62f2ed40becb",
    "u_vfnmsub231pd_y_r_17_18_19": "62a2ed20becb",
    "u_vfnmsub231pd_x_r_17_18_19": "62a2ed00becb",
    "u_vfnmsub231pd_z_m_17_18": "62e2ed40be0b",
    "u_vfnmsub231pd_y_m_17_18": "62e2ed20be0b",
    "u_vfnmsub231pd_x_m_1_2": "62f2ed08be0b",
    "u_vfnmsub231ps_z_r_17_18_19": "62a26d40becb",
    "u_vfnmsub231ps_z_r_1_2_3": "62f26d48becb",
    "u_vfnmsub231ps_z_r_1_18_3": "62f26d40becb",
    "u_vfnmsub231ps_y_r_17_18_19": "62a26d20becb",
    "u_vfnmsub231ps_x_r_17_18_19": "62a26d00becb",
    "u_vfnmsub231ps_z_m_17_18": "62e26d40be0b",
    "u_vfnmsub231ps_y_m_17_18": "62e26d20be0b",
    "u_vfnmsub231ps_x_m_1_2": "62f26d08be0b",
}


def ival(b):
    return int.from_bytes(bytes(b), "little")


def elems(v, bits, n):
    return [(v >> (bits * i)) & ((1 << bits) - 1) for i in range(n)]


def pack(xs, bits):
    return sum((x & ((1 << bits) - 1)) << (bits * i) for i, x in enumerate(xs))


def lane(mn, rc, i, args):
    """One element by the IMPORTED rule: (bits, flags). args: (a, b) | (op1, op2, op3) | (x,)."""
    fam, det, w = parse(mn)
    if fam == "ar":
        return AF.lane_op(det, w, rc, args[0], args[1])
    if fam == "fma":
        kind, o = det
        _b, _alt, ev, od = AG.KINDS[kind]
        np_, nz = ev if i % 2 == 0 else od
        x, y, z = AG.xyz(o, *args)
        return AG.lane_rule(w, rc, np_, nz, x, y, z)
    return AI.lane_rule(det, rc, args[0])


def second(mn, rc, i, args):
    """The second derivation of one element, or None where it has no say: (bits or None, flags or None)."""
    fam, det, w = parse(mn)
    if fam == "ar":
        return AF.tb_lane(det, w, rc, args[0], args[1]), None
    if fam == "fma":
        kind, o = det
        _b, _alt, ev, od = AG.KINDS[kind]
        np_, nz = ev if i % 2 == 0 else od
        x, y, z = AG.xyz(o, *args)
        return AG.lane_textbook(w, rc, np_, nz, x, y, z)
    t = AI.lane_textbook(det, rc, args[0])
    return (None, None) if t is None else (t[0], t[1])


def operands(op, regs, buf, off, defect=None):
    """THE GEOMETRY: per element i, the lane rule's arguments, from the registers and the buffer (bytes at MID + off)."""
    _fn, mn, ln, src, rr, _a = op
    fam = parse(mn)[0]
    sw, _dw, n, sbits, _rbits = geom(mn, ln)

    def reg(r, which):
        return r - 16 if (defect == which and r >= 16) else r

    def memv(nbits):
        k = nbits // 8
        b = bytes(buf[MID + off:MID + off + k])
        if defect == "mem-vex256" and ln == 512:
            b = b[:k // 2] * 2
        return ival(b)
    if fam == "cv":
        s = memv(sbits) if src == "m" else ival(regs[reg(rr[1], "alias-src")]) & ((1 << sbits) - 1)
        xs = elems(s, sw, n)
        if defect == "widen-low128" and ln == 512 and AI.KINDS[CV_KIND[mn]][5] == "widen":
            xs = xs[:n // 2] * 2
        return [(x,) for x in xs]
    d = ival(regs[reg(rr[0], "alias-dst")]) & ((1 << ln) - 1)
    s1 = ival(regs[reg(rr[1], "alias-src")]) & ((1 << ln) - 1)
    s2 = memv(ln) if src == "m" else ival(regs[rr[2]]) & ((1 << ln) - 1)
    D, S1, S2 = elems(d, sw, n), elems(s1, sw, n), elems(s2, sw, n)
    if fam == "ar":
        return list(zip(S1, S2))
    return list(zip(D, S1, S2))                       # FMA3: operand 1 = dst, 2 = VEX.vvvv, 3 = ModRM.rm


def step(op, regs, buf, off, mx, defect=None):
    """THE TEXTBOOK. Returns (regs', MXCSR'); nothing here faults or writes memory."""
    _fn, mn, ln, src, rr, _a = op
    fam, det, _w = parse(mn)
    sw, dw, n, _sbits, _rbits = geom(mn, ln)
    rc = (mx >> 13) & 3
    regs = {r: bytearray(v) for r, v in regs.items()}
    args = operands(op, regs, buf, off, defect)
    out, fl = [], 0
    for i, a in enumerate(args):
        r_ = 0 if (defect == "rc-high-nearest" and ln == 512 and i >= n // 2) else rc
        v, g = lane(mn, r_, i, a)
        out.append(v & ((1 << dw) - 1))
        if not (defect == "flags-low" and ln == 512 and i >= n // 2):
            fl |= g
    if defect == "narrow-low128" and ln == 512 and fam == "cv" and AI.KINDS[det][5] == "narrow":
        out = out[:n // 2] + [0] * (n - n // 2)
    res = pack(out, dw)
    dd = rr[0] - 16 if (defect == "alias-dst" and rr[0] >= 16) else rr[0]
    old = ival(regs[dd])
    if defect == "z-low256" and ln == 512:
        res = (res & ((1 << 256) - 1)) | (old & ~((1 << 256) - 1))
    if defect == "keep-upper" and ln < 512:
        res |= old & ~((1 << ln) - 1)
    regs[dd][:] = (res & ((1 << 512) - 1)).to_bytes(64, "little")
    return regs, mx | fl


WRONG = [
    ("(a) the EVEX.512 form leaving bits 511:256 unwritten (VEX.256's width)", "z-low256"),
    ("(b) EVEX.128/256 preserving bits 511:len (the legacy rule)", "keep-upper"),
    ("(c) src1, or a conversion's source, in 16-31 aliased onto 0-15", "alias-src"),
    ("(d) the destination in 16-31 aliased onto 0-15, read and written", "alias-dst"),
    ("(e) the EVEX.512 memory form reading VEX.256's operand size and reusing it for the upper half", "mem-vex256"),
    ("(f) MXCSR's flags the OR over lanes 1:0 only (VEX.256's OR at EVEX.512)", "flags-low"),
    ("(g) lanes 3:2 rounded to nearest whatever MXCSR.RC", "rc-high-nearest"),
    ("(h) a widening at EVEX.512 reading the source's low 128 bits (VEX.256's read)", "widen-low128"),
    ("(i) a narrowing at EVEX.512 writing bits 127:0 only (VEX.256's output width)", "narrow-low128"),
]


# ── THE ROWS ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def moderate(rnd, kind_or_w, inexact=False):
    """A value that raises at most PE: a finite normal of exponent within ±8 (FP), a small integer (int32 sources; with
    `inexact`, a random int32, so that VCVTDQ2PS rounds), a fraction below 2^20 (float -> int)."""
    if kind_or_w in (32, 64, "ps2pd", "pd2ps"):
        w = {"ps2pd": 32, "pd2ps": 64}.get(kind_or_w, kind_or_w)
        ew, mw = (8, 23) if w == 32 else (11, 52)
        bias = (1 << (ew - 1)) - 1
        e = bias + rnd.randint(-8, 8)
        return (rnd.getrandbits(1) << (w - 1)) | (e << mw) | rnd.getrandbits(mw)
    if kind_or_w in ("dq2ps", "dq2pd"):
        return rnd.getrandbits(32) if inexact else rnd.randint(-(1 << 20), 1 << 20) & 0xffffffff
    if kind_or_w in ("ps2dq", "tps2dq"):
        return AI.fb(32, rnd.uniform(-1e6, 1e6))
    if kind_or_w == "tpd2dq":
        return AI.fb(64, rnd.uniform(-1e6, 1e6))
    raise KeyError(kind_or_w)


def designed(mn, rnd, n, ntop, first):
    """One operand's n elements for s0: moderate below the top lane, designed specials in it (`first`: whether this is
    the operand that carries the flag-raising element)."""
    fam, det, w = parse(mn)
    if fam == "cv":
        pool, key, flag = AI.designed(det), det, CV_FLAG[det]
    else:
        pool, key, flag = AF.specials(w), w, SNAN[w]
    xs = [moderate(rnd, key) for _ in range(n - ntop)] + [rnd.choice(pool) for _ in range(ntop)]
    if first and flag is not None:
        xs[n - ntop] = flag
    return xs


ROWS = []   # (name, op, off, seeds, f, mx, seed_bytes, want=(regs', wmx))
SECOND = {"checked": 0, "silent": 0}


def build():
    ROWS.clear()
    SECOND.update(checked=0, silent=0)
    rnd = random.Random(4941)
    for fidx, op in enumerate(OPS):
        _fn, mn, ln, src, rr, _a = op
        fam, det, w = parse(mn)
        sw, _dw, n, sbits, _rb = geom(mn, ln)
        ntop = max(1, n * 128 // ln)
        for tag in ("s0", "s1"):
            off = 0 if (src == "r" or tag == "s0") else ODD
            mx = MX if tag == "s0" else MX | ((1 + fidx % 3) << 13)
            seeds = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            nops = 1 if fam == "cv" else (2 if fam == "ar" else 3)
            vals = []
            for k in range(nops):
                if tag == "s0":
                    vals.append(designed(mn, rnd, n, ntop, k == 0))
                else:
                    key = det if fam == "cv" else w
                    vals.append([moderate(rnd, key, inexact=True) for _ in range(n)])
            # place the operands: (src1, src2) for arithmetic, (dst, src2, src3) for FMA3, (src,) for a conversion
            if fam == "cv":
                places = [rr[1] if src == "r" else "m"]
            elif fam == "ar":
                places = [rr[1], rr[2] if src == "r" else "m"]
            else:
                places = [rr[0], rr[1], rr[2] if src == "r" else "m"]
            seedb = b""
            for where, xs in zip(places, vals):
                bits = pack(xs, sw)
                nb = sbits if fam == "cv" else ln
                if where == "m":
                    seedb = bits.to_bytes(nb // 8, "little")
                else:
                    hi = ival(seeds[where]) & ~((1 << nb) - 1)
                    seeds[where][:] = (hi | bits).to_bytes(64, "little")
            seeds = {r: bytes(v) for r, v in seeds.items()}
            buf = bytearray(REF)
            buf[MID + off:MID + off + len(seedb)] = seedb
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = step(op, seeds, buf, off, mx)
            # THE SECOND DERIVATION, element by element: build refuses a row on which the imported rule and its set's
            # second derivation differ in a value or a flag where the second derivation has a say.
            rc = (mx >> 13) & 3
            for i, a in enumerate(operands(op, seeds, buf, off)):
                v, g = lane(mn, rc, i, a)
                tv, tg = second(mn, rc, i, a)
                if tv is None and tg is None:
                    SECOND["silent"] += 1
                    continue
                SECOND["checked"] += 1
                if (tv is not None and tv != v & ((1 << _dw) - 1)) or (tg is not None and tg != g):
                    raise SystemExit("⛔ build REFUSES %s_%s element %d: the rule gives (%x, %x), its set's second "
                                     "derivation (%s, %s)" % (op[0], tag, i, v, g, tv, tg))
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, mx, seedb, want))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, mx, seedb, want in ROWS:
        buf = bytearray(REF)
        buf[MID + off:MID + off + len(seedb)] = seedb
        got = step(op, seeds, buf, off, mx, defect)
        if got != want:
            out.append(name)
    return out


_PRE_END = "        pushq %r10;                     \\\n        popfq\n"
_POST_TOP = "#define POST                            \\\n"
assert A.PRE_POST.count(_PRE_END) == 1 and A.PRE_POST.count(_POST_TOP) == 1, "set AT's PRE/POST changed shape"
PRE_POST = A.PRE_POST.replace(_PRE_END, "        pushq %r10;                     \\\n        popfq;                          \\\n"
                              "        ldmxcsr 784(%rdi)\n").replace(
    _POST_TOP, _POST_TOP + "        stmxcsr 788(%rdi);              \\\n        ldmxcsr 792(%rdi);              \\\n")


def asm():
    out = ["/* hwprobe/evexfp_ops.S — D494 set BC: class A's family A8 (FP arithmetic, FMA3, the packed conversions) in",
           "   evexfp_probe.c's frame: set AT's (ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in",
           "   the probe's buffer), with MXCSR loaded from the frame just before the instruction, stored just after it, and",
           "   restored to 0x1F80. GENERATED by `mk_evexfp_rows.py --asm`; its selftest refuses a committed copy that",
           "   differs, and the probe refuses the run unless each function's bytes are the declared ones. */",
           "", PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[5], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE",
                "AT(%s_at)" % fn, "        %-50s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))),
                "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexfp_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on),
        "/* D494: no ZREQ_ECX7 -- set BC needs only set AT's four EBX features (A8: AVX512F + VL) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, mx, seedb, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            k = 64 * REGS.index(op[4][0])
            o = o[:k] + bytes([o[k] ^ 1]) + o[k + 1:]
        z = b"".join(seeds[r] for r in REGS)
        sb = seedb + bytes(64 - len(seedb))
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, 0x%04x, 0x%04x, {%s}, {%s}, 0, 0, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, mx, want[1], A.q(z), A.q(o), A.q(bytes(64)),
                      MID + off, len(seedb), A.q(sb)))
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
    got = OA.encode_forms([op[5] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[5]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    lines = ["BYTES = {"]
    lines += ['    "%s": "%s",' % (op[0], got[op[5]]) for op in OPS]
    return "\n".join(lines + ["}", ""])


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(KINDS) == 49 and len(set(KINDS)) == 49 and set(DEMAND) <= set(KINDS), "49 distinct kinds, the 25 demanded "
        "among them (%d)" % len(KINDS))
    say(len(OPS) == 392, "392 functions, as D494 §2.3 seals (%d)" % len(OPS))
    say(len({o[0] for o in OPS}) == len(OPS), "every function name is distinct")
    say(all(sum(1 for o in OPS if o[1] == m) == 8 for m in KINDS), "8 functions for each of the 49 kinds")
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[5] for op in OPS])
    bad = [op[0] for op in OPS if got[op[5]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    say(all(b.startswith("62") for b in BYTES.values()), "every encoding is EVEX (62), `{evex}` included")
    ll = {128: 0, 256: 1, 512: 2}
    say(all((int(BYTES[o[0]][6:8], 16) >> 5) & 3 == ll[o[2]] for o in OPS),
        "every encoding's EVEX.L'L is its length (128: 00, 256: 01, 512: 10)")
    nev = sum(1 for o in OPS if o[5].startswith("{evex}"))
    say(nev == 49, "49 functions carry `{evex}`: the EVEX.128 memory form at registers 0-15, one per kind (%d)" % nev)
    build()
    say(len(ROWS) == 784, "784 rows, as sealed (%d)" % len(ROWS))
    say(SECOND["checked"] > 0, "the second derivation agrees on all %d elements it has a say on (%d it has none on: "
        "NaN results of a float -> float conversion, an arithmetic NaN, infinity or exact zero)"
        % (SECOND["checked"], SECOND["silent"]))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    byname = {r[0]: r for r in ROWS}

    def geo(o):
        return AI.KINDS[CV_KIND[o[1]]][5] if parse(o[1])[0] == "cv" else "same"

    def aliased(o):
        return o[4][1] >= 16 if (parse(o[1])[0] != "cv" or o[3] == "r") else False

    def only(defect, pred, what):
        dis = disagreements(defect)
        say(dis and all(pred(byname[n][1], n) for n in dis), "%s disagrees only on %s (%d)" % (defect, what, len(dis)))
    only("z-low256", lambda o, n: o[2] == 512, "EVEX.512 rows")
    only("keep-upper", lambda o, n: o[2] < 512, "EVEX.128/256 rows")
    only("alias-src", lambda o, n: aliased(o), "rows whose src1 (or conversion source) is in 16-31")
    only("alias-dst", lambda o, n: o[4][0] >= 16, "destinations in 16-31")
    only("mem-vex256", lambda o, n: o[3] == "m" and o[2] == 512, "EVEX.512 memory rows")
    only("flags-low", lambda o, n: o[2] == 512 and n.endswith("_s0"), "EVEX.512 s0 rows")
    only("rc-high-nearest", lambda o, n: o[2] == 512 and n.endswith("_s1"), "EVEX.512 s1 rows")
    only("widen-low128", lambda o, n: o[2] == 512 and geo(o) == "widen", "widening EVEX.512 rows")
    only("narrow-low128", lambda o, n: o[2] == 512 and geo(o) == "narrow", "narrowing EVEX.512 rows")
    for d in ("z-low256", "keep-upper", "alias-dst"):
        seen = {byname[n][1][1] for n in disagreements(d)}
        say(seen == set(KINDS), "%s is seen on every one of the 49 kinds (%d)" % (d, len(seen)))
    seen = {byname[n][1][1] for n in disagreements("flags-low")}
    say(seen == set(KINDS) - {"vcvtdq2pd"}, "flags-low is seen on every kind but VCVTDQ2PD, which raises nothing (%d)"
        % len(seen))
    rcs = {m for m in KINDS if parse(m)[0] != "cv" or AI.KINDS[CV_KIND[m]][6]}
    seen = {byname[n][1][1] for n in disagreements("rc-high-nearest")}
    say(seen == rcs, "rc-high-nearest is seen on every kind that reads MXCSR.RC (%d of %d; the truncations and the exact "
        "widenings read none)" % (len(seen), len(rcs)))
    wr = [r for r in ROWS if r[1][2] < 512 or geo(r[1]) == "narrow"]
    top = {r[0]: geom(r[1][1], r[1][2])[4] for r in wr}
    seen = [r for r in wr if not ival(r[7][0][r[1][4][0]]) >> top[r[0]] and ival(r[3][r[1][4][0]]) >> top[r[0]]]
    say(wr and len(seen) == len(wr), "every write narrower than 512 bits reads its bits 511:len (a narrowing's 511:len/2) "
        "ZERO over a non-zero seed (%d of %d)" % (len(seen), len(wr)))
    s0 = [r for r in ROWS if r[0].endswith("_s0") and r[1][1] != "vcvtdq2pd"]
    say(all(r[7][1] != r[5] for r in s0), "every s0 row but VCVTDQ2PD's raises a flag (%d rows)" % len(s0))
    say(all(r[5] & 0xffff9fff == MX for r in ROWS) and all(r[7][1] & ~0x3f == r[5] for r in ROWS),
        "every row's MXCSR is 0x1F80 with RC, and its expected MXCSR adds sticky flags only")
    say(sorted({(r[5] >> 13) & 3 for r in ROWS if r[0].endswith("_s1")}) == [1, 2, 3],
        "the s1 rows cycle the three directed RCs")
    # textbook controls (typed ONLY to check the geometry's own arithmetic, never as row expectations)
    one, two = AI.fb(32, 1.0), AI.fb(32, 2.0)
    zop = next(o for o in OPS if o[0] == "u_vaddps_z_r_17_18_19")
    sd = {r: bytes(64) for r in REGS}
    sd[18] = pack([one] * 16, 32).to_bytes(64, "little")
    sd[19] = pack([one] * 16, 32).to_bytes(64, "little")
    r_, m_ = step(zop, sd, REF, 0, MX)
    say(ival(r_[17]) == pack([two] * 16, 32) and m_ == MX, "geometry: vaddps zmm of sixteen 1.0 + 1.0 is sixteen 2.0, "
        "MXCSR unchanged")
    wop = next(o for o in OPS if o[0] == "u_vcvtps2pd_z_r_17_18")
    sd = {r: bytes(64) for r in REGS}
    sd[18] = pack([AI.fb(32, float(k)) for k in range(16)], 32).to_bytes(64, "little")
    r_, _m = step(wop, sd, REF, 0, MX)
    say(ival(r_[17]) == pack([AI.fb(64, float(k)) for k in range(8)], 64),
        "geometry: vcvtps2pd zmm widens the source's low 256 bits in order (elements 0-7; 8-15 unread)")
    nop = next(o for o in OPS if o[0] == "u_vcvtpd2ps_z_r_17_18")
    sd = {r: bytes([0xff] * 64) for r in REGS}
    sd[18] = pack([AI.fb(64, float(k)) for k in range(8)], 64).to_bytes(64, "little")
    r_, _m = step(nop, sd, REF, 0, MX)
    say(ival(r_[17]) == pack([AI.fb(32, float(k)) for k in range(8)], 32),
        "geometry: vcvtpd2ps zmm narrows to bits 255:0 and zeroes 511:256 over an all-ones seed")
    fop = next(o for o in OPS if o[0] == "u_vfmaddsub213ps_x_r_17_18_19")
    sd = {r: bytes(64) for r in REGS}
    for r_n, v in ((17, 2.0), (18, 3.0), (19, 1.0)):
        sd[r_n] = pack([AI.fb(32, v)] * 4, 32).to_bytes(64, "little")
    r_, _m = step(fop, sd, REF, 0, MX)
    say(ival(r_[17]) == pack([AI.fb(32, 5.0), AI.fb(32, 7.0)] * 2, 32),
        "geometry: vfmaddsub213ps: element 0 is 3*2-1 = 5, element 1 is 3*2+1 = 7 (even subtracts, by index)")
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    say("ZREQ_ECX7" not in header().replace("no ZREQ_ECX7", ""),
        "the rows header defines no ZREQ_ECX7 (set BC needs only set AT's four features)")
    try:
        wf = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    except OSError:
        wf = ""
    d_ = re.findall(r"grep -q '\^DIFF (\S+) ' evexfp_plant\.out", wf)
    r_ = re.findall(r"grep -q '\^REFUSED (\S+):' evexfp_plant-op\.out", wf)
    say(d_ == [PLANT_ROW], "hwprobe.yml's plant step names the plant row %s (it names %s)" % (PLANT_ROW, d_))
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    try:
        committed = open(os.path.join(HERE, "evexfp_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexfp_ops.S equals `--asm`")
    print("✅ mk_evexfp_rows selftest" if ok else "⛔ mk_evexfp_rows selftest FAILED")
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
            print("%-36s %s" % (op[0], op[5]))
        print("rows %d functions %d; second derivation: %d elements checked, %d silent"
              % (len(ROWS), len(OPS), SECOND["checked"], SECOND["silent"]))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-100s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                           ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
