#!/usr/bin/env python3
"""hwprobe/mk_evexsh_rows.py — D490 set AZ: class A's family A5, the in-lane imm shuffles, dups, abs and clmul (VPSHUFD,
VPSHUFLW, VPSHUFHW, VMOVSHDUP, VMOVSLDUP, VMOVDDUP, VPABSB, VPABSW, VPABSD; VSHUFPS, VSHUFPD, VPALIGNR, VPCLMULQDQ) at
EVEX.128, EVEX.256 and EVEX.512, registers 0-31, a register or a memory source, refereed by SILICON alone (x86isa refuses
all 156 encodings D490 P1 read). Set AT's probe (`evexmov_probe.c`, its rows header renamed) and frame (ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, RBX into a 4096-byte buffer of set AL's byte function). The
rows header defines ZREQ_ECX7 = CPUID 07H.0:ECX[10] (VPCLMULQDQ), which the probe adds to its guard for this set alone.

Every row is derived by `step`, a TEXTBOOK over byte arrays written from the SDM's Operation sections (Vol. 2B PSHUFD,
PSHUFLW, PSHUFHW, MOVSHDUP, MOVSLDUP, MOVDDUP, PABSB/PABSW/PABSD, SHUFPS, SHUFPD, PALIGNR; Vol. 2C VPCLMULQDQ), independently
of the Lean model and of the older sets' generators. Each 128-bit lane of the destination's len/8 bytes is the
instruction's function of the sources' same lane, with the ONE imm8, except VSHUFPD, whose lane i reads imm8[2i+1:2i];
bits 511:len are zeroed. A memory source is the len/8 bytes at RBX, except VMOVDDUP, whose lane i reads the 8 bytes at
RBX + 16i (its EVEX.128 operand is m64). No form has an alignment rule.
Per one-source mnemonic, 14 functions: EVEX.512 register at (dst, src) = (17, 18), (1, 2), (1, 18), (17, 2); EVEX.256 and
EVEX.128 register at (17, 18) and, `{evex}`, at (1, 2); a memory source at each width into 17 and into 1. Per two-source
mnemonic, 15: EVEX.512 register at (dst, src1, src2) = (17, 18, 19), (1, 2, 3), (1, 18, 19), (1, 18, 3), (1, 2, 19);
EVEX.256 and EVEX.128 register at (17, 18, 19) and, `{evex}`, at (1, 2, 3); a memory source at each width with (dst,
src1) = (17, 18) and (1, 2). 186 functions; each runs twice (two seeds; a memory source at offset 0 and at an ODD
offset), 372 rows, and D684's 6 functions (VPALIGNR at 1FH, 20H and 10H), 12 rows. The arms are D490 P2's nine wrong rules and D684's one; each must disagree on at least one named row.

Usage: mk_evexsh_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
ONE = ("vpshufd", "vpshuflw", "vpshufhw", "vmovshdup", "vmovsldup", "vmovddup", "vpabsb", "vpabsw", "vpabsd")
TWO = ("vshufps", "vshufpd", "vpalignr", "vpclmulqdq")
# The imm8 of each function, cycled per mnemonic in function order. None: the instruction has no imm8. VSHUFPD's bits
# 5:4 and 7:6 differ from 3:2 so (f) can be seen; VPALIGNR's include counts at and above 16 and one at 32 or more.
IMMS = {"vpshufd": (0x1b, 0x4e, 0xb1, 0x93, 0x39, 0xd8, 0x72), "vpshuflw": (0x1b, 0x4e, 0xb1, 0x93, 0x39, 0xd8, 0x72),
        "vpshufhw": (0x1b, 0x4e, 0xb1, 0x93, 0x39, 0xd8, 0x72), "vshufps": (0x1b, 0x4e, 0xb1, 0x93, 0x39, 0xd8, 0x72),
        "vshufpd": (0x5a, 0xa5, 0x3c, 0xc3, 0x69, 0x96, 0x0f, 0xf0),
        "vpalignr": (0x03, 0x09, 0x11, 0x0e, 0x01, 0x17, 0x08, 0x21, 0x0f),
        "vpclmulqdq": (0x00, 0x01, 0x10, 0x11)}
EB = {"vpabsb": 1, "vpabsw": 2, "vpabsd": 4}
ODD = 3 * 64 + 5
PLANT_ROW = "h_vpshufd_z_r_17_18_s0"


def ops():
    """(function, mnemonic, len, src, dst, src1, src2, imm, asm). src r: a register (src2 for a two-source mnemonic, the
    ModRM.rm operand); m: the bytes at RBX. src1 is EVEX.vvvv (a two-source mnemonic only, else None)."""
    out = []
    for mn in ONE + TWO:
        fns = []
        two = mn in TWO
        for ln in (512, 256, 128):
            if two:
                regs = ([(17, 18, 19), (1, 2, 3), (1, 18, 19), (1, 18, 3), (1, 2, 19)] if ln == 512
                        else [(17, 18, 19), (1, 2, 3)])
                fns += [(ln, "r", d, s1, s2) for d, s1, s2 in regs]
            else:
                regs = [(17, 18), (1, 2), (1, 18), (17, 2)] if ln == 512 else [(17, 18), (1, 2)]
                fns += [(ln, "r", d, None, s) for d, s in regs]
        for ln in (512, 256, 128):
            fns += [(ln, "m", d, s1, None) for d, s1 in ((17, 18), (1, 2))] if two else \
                   [(ln, "m", d, None, None) for d in (17, 1)]
        for i, (ln, src, d, s1, s2) in enumerate(fns):
            t, w = W[ln]
            imm = IMMS[mn][i % len(IMMS[mn])] if mn in IMMS else None
            used = [x for x in (d, s1, s2) if x is not None]
            pre = "{evex} " if (w != "zmm" and all(x < 16 for x in used)) else ""
            ims = "$0x%x, " % imm if imm is not None else ""
            rm = "(%rbx)" if src == "m" else "%%%s%d" % (w, s2)
            mid = ", %%%s%d" % (w, s1) if two else ""
            name = "h_%s_%s_%s_%s" % (mn, t, src, "_".join(str(x) for x in used))
            out.append((name, mn, ln, src, d, s1, s2, imm, "%s%s %s%s%s, %%%s%d" % (pre, mn, ims, rm, mid, w, d)))
    # D684 (D684): VPALIGNR's counts beside its limit of 32. The nearest above were 0x17 and 0x21, so any limit from 24 to 33 agreed with them; and the count of one whole lane.
    # APPENDED: `build` draws every row's seeds from one stream in OPS order.
    for imm in (0x1f, 0x20, 0x10):
        for ln in (512, 128):
            w = W[ln][1]
            out.append(("h_vpalignr_%s_r_17_18_19_i%02x" % (W[ln][0], imm), "vpalignr", ln, "r", 17, 18, 19, imm, "vpalignr $0x%x, %%%s19, %%%s18, %%%s17" % (imm, w, w, w)))
    return out


OPS = ops()
# clang's encoding of every function, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "h_vpshufd_z_r_17_18": "62a17d4870ca1b",
    "h_vpshufd_z_r_1_2": "62f17d4870ca4e",
    "h_vpshufd_z_r_1_18": "62b17d4870cab1",
    "h_vpshufd_z_r_17_2": "62e17d4870ca93",
    "h_vpshufd_y_r_17_18": "62a17d2870ca39",
    "h_vpshufd_y_r_1_2": "62f17d2870cad8",
    "h_vpshufd_x_r_17_18": "62a17d0870ca72",
    "h_vpshufd_x_r_1_2": "62f17d0870ca1b",
    "h_vpshufd_z_m_17": "62e17d48700b4e",
    "h_vpshufd_z_m_1": "62f17d48700bb1",
    "h_vpshufd_y_m_17": "62e17d28700b93",
    "h_vpshufd_y_m_1": "62f17d28700b39",
    "h_vpshufd_x_m_17": "62e17d08700bd8",
    "h_vpshufd_x_m_1": "62f17d08700b72",
    "h_vpshuflw_z_r_17_18": "62a17f4870ca1b",
    "h_vpshuflw_z_r_1_2": "62f17f4870ca4e",
    "h_vpshuflw_z_r_1_18": "62b17f4870cab1",
    "h_vpshuflw_z_r_17_2": "62e17f4870ca93",
    "h_vpshuflw_y_r_17_18": "62a17f2870ca39",
    "h_vpshuflw_y_r_1_2": "62f17f2870cad8",
    "h_vpshuflw_x_r_17_18": "62a17f0870ca72",
    "h_vpshuflw_x_r_1_2": "62f17f0870ca1b",
    "h_vpshuflw_z_m_17": "62e17f48700b4e",
    "h_vpshuflw_z_m_1": "62f17f48700bb1",
    "h_vpshuflw_y_m_17": "62e17f28700b93",
    "h_vpshuflw_y_m_1": "62f17f28700b39",
    "h_vpshuflw_x_m_17": "62e17f08700bd8",
    "h_vpshuflw_x_m_1": "62f17f08700b72",
    "h_vpshufhw_z_r_17_18": "62a17e4870ca1b",
    "h_vpshufhw_z_r_1_2": "62f17e4870ca4e",
    "h_vpshufhw_z_r_1_18": "62b17e4870cab1",
    "h_vpshufhw_z_r_17_2": "62e17e4870ca93",
    "h_vpshufhw_y_r_17_18": "62a17e2870ca39",
    "h_vpshufhw_y_r_1_2": "62f17e2870cad8",
    "h_vpshufhw_x_r_17_18": "62a17e0870ca72",
    "h_vpshufhw_x_r_1_2": "62f17e0870ca1b",
    "h_vpshufhw_z_m_17": "62e17e48700b4e",
    "h_vpshufhw_z_m_1": "62f17e48700bb1",
    "h_vpshufhw_y_m_17": "62e17e28700b93",
    "h_vpshufhw_y_m_1": "62f17e28700b39",
    "h_vpshufhw_x_m_17": "62e17e08700bd8",
    "h_vpshufhw_x_m_1": "62f17e08700b72",
    "h_vmovshdup_z_r_17_18": "62a17e4816ca",
    "h_vmovshdup_z_r_1_2": "62f17e4816ca",
    "h_vmovshdup_z_r_1_18": "62b17e4816ca",
    "h_vmovshdup_z_r_17_2": "62e17e4816ca",
    "h_vmovshdup_y_r_17_18": "62a17e2816ca",
    "h_vmovshdup_y_r_1_2": "62f17e2816ca",
    "h_vmovshdup_x_r_17_18": "62a17e0816ca",
    "h_vmovshdup_x_r_1_2": "62f17e0816ca",
    "h_vmovshdup_z_m_17": "62e17e48160b",
    "h_vmovshdup_z_m_1": "62f17e48160b",
    "h_vmovshdup_y_m_17": "62e17e28160b",
    "h_vmovshdup_y_m_1": "62f17e28160b",
    "h_vmovshdup_x_m_17": "62e17e08160b",
    "h_vmovshdup_x_m_1": "62f17e08160b",
    "h_vmovsldup_z_r_17_18": "62a17e4812ca",
    "h_vmovsldup_z_r_1_2": "62f17e4812ca",
    "h_vmovsldup_z_r_1_18": "62b17e4812ca",
    "h_vmovsldup_z_r_17_2": "62e17e4812ca",
    "h_vmovsldup_y_r_17_18": "62a17e2812ca",
    "h_vmovsldup_y_r_1_2": "62f17e2812ca",
    "h_vmovsldup_x_r_17_18": "62a17e0812ca",
    "h_vmovsldup_x_r_1_2": "62f17e0812ca",
    "h_vmovsldup_z_m_17": "62e17e48120b",
    "h_vmovsldup_z_m_1": "62f17e48120b",
    "h_vmovsldup_y_m_17": "62e17e28120b",
    "h_vmovsldup_y_m_1": "62f17e28120b",
    "h_vmovsldup_x_m_17": "62e17e08120b",
    "h_vmovsldup_x_m_1": "62f17e08120b",
    "h_vmovddup_z_r_17_18": "62a1ff4812ca",
    "h_vmovddup_z_r_1_2": "62f1ff4812ca",
    "h_vmovddup_z_r_1_18": "62b1ff4812ca",
    "h_vmovddup_z_r_17_2": "62e1ff4812ca",
    "h_vmovddup_y_r_17_18": "62a1ff2812ca",
    "h_vmovddup_y_r_1_2": "62f1ff2812ca",
    "h_vmovddup_x_r_17_18": "62a1ff0812ca",
    "h_vmovddup_x_r_1_2": "62f1ff0812ca",
    "h_vmovddup_z_m_17": "62e1ff48120b",
    "h_vmovddup_z_m_1": "62f1ff48120b",
    "h_vmovddup_y_m_17": "62e1ff28120b",
    "h_vmovddup_y_m_1": "62f1ff28120b",
    "h_vmovddup_x_m_17": "62e1ff08120b",
    "h_vmovddup_x_m_1": "62f1ff08120b",
    "h_vpabsb_z_r_17_18": "62a27d481cca",
    "h_vpabsb_z_r_1_2": "62f27d481cca",
    "h_vpabsb_z_r_1_18": "62b27d481cca",
    "h_vpabsb_z_r_17_2": "62e27d481cca",
    "h_vpabsb_y_r_17_18": "62a27d281cca",
    "h_vpabsb_y_r_1_2": "62f27d281cca",
    "h_vpabsb_x_r_17_18": "62a27d081cca",
    "h_vpabsb_x_r_1_2": "62f27d081cca",
    "h_vpabsb_z_m_17": "62e27d481c0b",
    "h_vpabsb_z_m_1": "62f27d481c0b",
    "h_vpabsb_y_m_17": "62e27d281c0b",
    "h_vpabsb_y_m_1": "62f27d281c0b",
    "h_vpabsb_x_m_17": "62e27d081c0b",
    "h_vpabsb_x_m_1": "62f27d081c0b",
    "h_vpabsw_z_r_17_18": "62a27d481dca",
    "h_vpabsw_z_r_1_2": "62f27d481dca",
    "h_vpabsw_z_r_1_18": "62b27d481dca",
    "h_vpabsw_z_r_17_2": "62e27d481dca",
    "h_vpabsw_y_r_17_18": "62a27d281dca",
    "h_vpabsw_y_r_1_2": "62f27d281dca",
    "h_vpabsw_x_r_17_18": "62a27d081dca",
    "h_vpabsw_x_r_1_2": "62f27d081dca",
    "h_vpabsw_z_m_17": "62e27d481d0b",
    "h_vpabsw_z_m_1": "62f27d481d0b",
    "h_vpabsw_y_m_17": "62e27d281d0b",
    "h_vpabsw_y_m_1": "62f27d281d0b",
    "h_vpabsw_x_m_17": "62e27d081d0b",
    "h_vpabsw_x_m_1": "62f27d081d0b",
    "h_vpabsd_z_r_17_18": "62a27d481eca",
    "h_vpabsd_z_r_1_2": "62f27d481eca",
    "h_vpabsd_z_r_1_18": "62b27d481eca",
    "h_vpabsd_z_r_17_2": "62e27d481eca",
    "h_vpabsd_y_r_17_18": "62a27d281eca",
    "h_vpabsd_y_r_1_2": "62f27d281eca",
    "h_vpabsd_x_r_17_18": "62a27d081eca",
    "h_vpabsd_x_r_1_2": "62f27d081eca",
    "h_vpabsd_z_m_17": "62e27d481e0b",
    "h_vpabsd_z_m_1": "62f27d481e0b",
    "h_vpabsd_y_m_17": "62e27d281e0b",
    "h_vpabsd_y_m_1": "62f27d281e0b",
    "h_vpabsd_x_m_17": "62e27d081e0b",
    "h_vpabsd_x_m_1": "62f27d081e0b",
    "h_vshufps_z_r_17_18_19": "62a16c40c6cb1b",
    "h_vshufps_z_r_1_2_3": "62f16c48c6cb4e",
    "h_vshufps_z_r_1_18_19": "62b16c40c6cbb1",
    "h_vshufps_z_r_1_18_3": "62f16c40c6cb93",
    "h_vshufps_z_r_1_2_19": "62b16c48c6cb39",
    "h_vshufps_y_r_17_18_19": "62a16c20c6cbd8",
    "h_vshufps_y_r_1_2_3": "62f16c28c6cb72",
    "h_vshufps_x_r_17_18_19": "62a16c00c6cb1b",
    "h_vshufps_x_r_1_2_3": "62f16c08c6cb4e",
    "h_vshufps_z_m_17_18": "62e16c40c60bb1",
    "h_vshufps_z_m_1_2": "62f16c48c60b93",
    "h_vshufps_y_m_17_18": "62e16c20c60b39",
    "h_vshufps_y_m_1_2": "62f16c28c60bd8",
    "h_vshufps_x_m_17_18": "62e16c00c60b72",
    "h_vshufps_x_m_1_2": "62f16c08c60b1b",
    "h_vshufpd_z_r_17_18_19": "62a1ed40c6cb5a",
    "h_vshufpd_z_r_1_2_3": "62f1ed48c6cba5",
    "h_vshufpd_z_r_1_18_19": "62b1ed40c6cb3c",
    "h_vshufpd_z_r_1_18_3": "62f1ed40c6cbc3",
    "h_vshufpd_z_r_1_2_19": "62b1ed48c6cb69",
    "h_vshufpd_y_r_17_18_19": "62a1ed20c6cb96",
    "h_vshufpd_y_r_1_2_3": "62f1ed28c6cb0f",
    "h_vshufpd_x_r_17_18_19": "62a1ed00c6cbf0",
    "h_vshufpd_x_r_1_2_3": "62f1ed08c6cb5a",
    "h_vshufpd_z_m_17_18": "62e1ed40c60ba5",
    "h_vshufpd_z_m_1_2": "62f1ed48c60b3c",
    "h_vshufpd_y_m_17_18": "62e1ed20c60bc3",
    "h_vshufpd_y_m_1_2": "62f1ed28c60b69",
    "h_vshufpd_x_m_17_18": "62e1ed00c60b96",
    "h_vshufpd_x_m_1_2": "62f1ed08c60b0f",
    "h_vpalignr_z_r_17_18_19": "62a36d400fcb03",
    "h_vpalignr_z_r_1_2_3": "62f36d480fcb09",
    "h_vpalignr_z_r_1_18_19": "62b36d400fcb11",
    "h_vpalignr_z_r_1_18_3": "62f36d400fcb0e",
    "h_vpalignr_z_r_1_2_19": "62b36d480fcb01",
    "h_vpalignr_y_r_17_18_19": "62a36d200fcb17",
    "h_vpalignr_y_r_1_2_3": "62f36d280fcb08",
    "h_vpalignr_x_r_17_18_19": "62a36d000fcb21",
    "h_vpalignr_x_r_1_2_3": "62f36d080fcb0f",
    "h_vpalignr_z_m_17_18": "62e36d400f0b03",
    "h_vpalignr_z_m_1_2": "62f36d480f0b09",
    "h_vpalignr_y_m_17_18": "62e36d200f0b11",
    "h_vpalignr_y_m_1_2": "62f36d280f0b0e",
    "h_vpalignr_x_m_17_18": "62e36d000f0b01",
    "h_vpalignr_x_m_1_2": "62f36d080f0b17",
    "h_vpclmulqdq_z_r_17_18_19": "62a36d4044cb00",
    "h_vpclmulqdq_z_r_1_2_3": "62f36d4844cb01",
    "h_vpclmulqdq_z_r_1_18_19": "62b36d4044cb10",
    "h_vpclmulqdq_z_r_1_18_3": "62f36d4044cb11",
    "h_vpclmulqdq_z_r_1_2_19": "62b36d4844cb00",
    "h_vpclmulqdq_y_r_17_18_19": "62a36d2044cb01",
    "h_vpclmulqdq_y_r_1_2_3": "62f36d2844cb10",
    "h_vpclmulqdq_x_r_17_18_19": "62a36d0044cb11",
    "h_vpclmulqdq_x_r_1_2_3": "62f36d0844cb00",
    "h_vpclmulqdq_z_m_17_18": "62e36d40440b01",
    "h_vpclmulqdq_z_m_1_2": "62f36d48440b10",
    "h_vpclmulqdq_y_m_17_18": "62e36d20440b11",
    "h_vpclmulqdq_y_m_1_2": "62f36d28440b00",
    "h_vpclmulqdq_x_m_17_18": "62e36d00440b01",
    "h_vpclmulqdq_x_m_1_2": "62f36d08440b10",
    "h_vpalignr_z_r_17_18_19_i1f": "62a36d400fcb1f",
    "h_vpalignr_x_r_17_18_19_i1f": "62a36d000fcb1f",
    "h_vpalignr_z_r_17_18_19_i20": "62a36d400fcb20",
    "h_vpalignr_x_r_17_18_19_i20": "62a36d000fcb20",
    "h_vpalignr_z_r_17_18_19_i10": "62a36d400fcb10",
    "h_vpalignr_x_r_17_18_19_i10": "62a36d000fcb10",
}


def lane1(mn, imm, x):
    """The one-source functions of one 128-bit lane (16 bytes, little-endian)."""
    if mn == "vpshufd":
        return b"".join(x[4 * ((imm >> 2 * j) & 3):][:4] for j in range(4))
    if mn == "vpshuflw":
        return b"".join(x[2 * ((imm >> 2 * j) & 3):][:2] for j in range(4)) + x[8:16]
    if mn == "vpshufhw":
        return x[0:8] + b"".join(x[8 + 2 * ((imm >> 2 * j) & 3):][:2] for j in range(4))
    if mn == "vmovshdup":
        return x[4:8] * 2 + x[12:16] * 2
    if mn == "vmovsldup":
        return x[0:4] * 2 + x[8:12] * 2
    if mn == "vmovddup":
        return x[0:8] * 2
    n = EB[mn]
    out = b""
    for j in range(0, 16, n):
        v = int.from_bytes(x[j:j + n], "little", signed=True)
        out += (abs(v) % (1 << (8 * n))).to_bytes(n, "little")
    return out


def clmul(a, b):
    r = 0
    for i in range(64):
        if (b >> i) & 1:
            r ^= a << i
    return r


def lane2(mn, i, imm, a, b, defect=None):
    """The two-source functions of lane i: a = src1's lane (EVEX.vvvv), b = src2's (ModRM.rm)."""
    if mn == "vshufps":
        return (a[4 * (imm & 3):][:4] + a[4 * ((imm >> 2) & 3):][:4] + b[4 * ((imm >> 4) & 3):][:4]
                + b[4 * ((imm >> 6) & 3):][:4])
    if mn == "vshufpd":
        sel = (imm >> 2) if (defect == "shufpd-hisel" and i >= 2) else (imm >> (2 * i))
        return a[8 * (sel & 1):][:8] + b[8 * ((sel >> 1) & 1):][:8]
    if mn == "vpalignr":
        t = b + a                                          # SRC1:SRC2, SRC2 the low 16 bytes
        return bytes(16) if imm >= (31 if defect == "alignr-31" else 32) else (t[imm:] + bytes(32))[:16]
    x = int.from_bytes(a[8 * (imm & 1):][:8], "little")
    y = int.from_bytes(b[8 * ((imm >> 4) & 1):][:8], "little")
    return clmul(x, y).to_bytes(16, "little")


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, mn, ln, src, d, s1, s2, imm, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off

    def reg(r, which):
        return r - 16 if (defect == which and r >= 16) else r
    if src == "m":
        if mn == "vmovddup":
            ls = [bytes(buf[addr + 16 * (k % 2 if defect == "mem32" and ln == 512 else k):][:8]) * 2
                  for k in range(nb // 16)]
            m = b"".join(ls)
        else:
            m = bytes(buf[addr:addr + nb])
            if defect == "mem32" and ln == 512:
                m = m[:32] * 2
        srcb = m
    else:
        srcb = bytes(regs[reg(s2, "alias-src")][:nb])
    lanes = [srcb[16 * k:16 * k + 16] for k in range(nb // 16)]
    if mn in TWO:
        a = bytes(regs[reg(s1, "alias-src1")][:nb])
        al = [a[16 * k:16 * k + 16] for k in range(nb // 16)]
        if mn == "vpalignr" and defect == "alignr-wide":
            t = srcb + a
            z = bytes(nb) if imm >= 2 * nb else (t[imm:] + bytes(2 * nb))[:nb]
        else:
            z = b"".join(lane2(mn, k, imm, al[k], lanes[k], defect) for k in range(nb // 16))
    elif mn == "vmovddup" and defect == "ddup-low":
        z = lanes[0][:8] * (nb // 8) if src == "r" else bytes(buf[addr:addr + 8]) * (nb // 8)
    else:
        z = b"".join(lane1(mn, imm, lanes[k]) if src == "r" or mn != "vmovddup" else lanes[k]
                     for k in range(nb // 16))
    if defect == "z-low256" and ln == 512:
        z = z[:32] + bytes(regs[d][32:64])
    dd = reg(d, "alias-dst")
    upper = bytes(regs[dd][nb:64]) if defect == "keep-upper" else bytes(64 - nb)
    regs[dd][:] = z + upper
    return regs, bytearray(buf)


WRONG = [
    ("(a) the EVEX.512 form leaving lanes 3:2 unwritten (VEX.256's function, no lane reuse)", "z-low256"),
    ("(b) EVEX.128/256 preserving bits 511:len (the legacy rule)", "keep-upper"),
    ("(c) the ModRM.rm source in 16-31 aliased onto 0-15", "alias-src"),
    ("(d) src1 in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-src1"),
    ("(e) a destination in 16-31 aliased onto 0-15", "alias-dst"),
    ("(f) VSHUFPD's lanes 2 and 3 reading imm8[3:2] (VEX.256's high-lane rule reused)", "shufpd-hisel"),
    ("(g) VPALIGNR shifting one len-bit concatenation instead of each lane's own", "alignr-wide"),
    ("(h) VMOVDDUP copying the vector's low quadword into every lane", "ddup-low"),
    ("(j) VPALIGNR zero from a count of 31 (D684)", "alignr-31"),
    ("(i) the EVEX.512 memory form reading 32 bytes and reusing them for lanes 3:2", "mem32"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT."""
    ROWS.clear()
    rnd = random.Random(4901)
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[3] == "r" else [("a0", 0), ("odd", ODD)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, step(op, seeds, REF, off)))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, want in ROWS:
        got = step(op, seeds, REF, off, defect)
        if got[0] != want[0]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexsh_ops.S — D490 set AZ: class A's family A5 (the in-lane imm shuffles, dups, abs and clmul) in set",
           "   AT's frame (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the",
           "   probe's buffer. GENERATED by `mk_evexsh_rows.py --asm`; its selftest refuses a committed copy that differs, and",
           "   the probe refuses the run unless each function's bytes are the declared ones. */",
           "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[8], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE",
                "AT(%s_at)" % fn, "        %-50s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))),
                "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexsh_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on),
        "#define ZREQ_ECX7 0x400u  /* D490: VPCLMULQDQ, CPUID 07H.0:ECX[10], beside set AT's four EBX features */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            k = 64 * REGS.index(op[4])
            o = o[:k] + bytes([o[k] ^ 1]) + o[k + 1:]
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, 0, 0, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(o), A.q(bytes(64))))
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
    say(len(OPS) == 192, "192 functions: the 186 that D490 §2.4 seals and D684's 6 (%d)" % len(OPS))
    say(len({o[0] for o in OPS}) == len(OPS), "every function name is distinct")
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[8] for op in OPS])
    bad = [op[0] for op in OPS if got[op[8]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    say(all(b.startswith("62") for b in BYTES.values()), "every encoding is EVEX (62), `{evex}` included")
    build()
    say(len(ROWS) == 384, "384 rows: the 372 as sealed and D684's 12 (%d)" % len(ROWS))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    byname = {r[0]: r[1] for r in ROWS}

    def only(defect, pred, what):
        dis = disagreements(defect)
        say(dis and all(pred(byname[n]) for n in dis), "%s disagrees only on %s" % (defect, what))
    only("alias-src1", lambda o: o[1] in TWO, "two-source rows")
    only("shufpd-hisel", lambda o: o[1] == "vshufpd" and o[2] == 512, "vshufpd's EVEX.512 rows")
    only("alignr-wide", lambda o: o[1] == "vpalignr" and o[2] > 128, "vpalignr's EVEX.256/512 rows")
    only("ddup-low", lambda o: o[1] == "vmovddup" and o[2] > 128, "vmovddup's EVEX.256/512 rows")
    only("mem32", lambda o: o[3] == "m" and o[2] == 512, "EVEX.512 memory rows")
    seen_mn = {byname[n][1] for n in disagreements("z-low256")}
    say(seen_mn == set(ONE + TWO), "(a) is seen on every one of the 13 mnemonics (%d)" % len(seen_mn))
    wr = [r for r in ROWS if r[1][2] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(wr and len(seen) == len(wr), "every register write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    # textbook controls (typed ONLY to check the textbook's own arithmetic, never as row expectations)
    x = bytes(range(16))
    say(lane1("vpshufd", 0x1b, x) == x[12:16] + x[8:12] + x[4:8] + x[0:4], "textbook: vpshufd $0x1b reverses the dwords")
    say(lane1("vpshuflw", 0x1b, x) == x[6:8] + x[4:6] + x[2:4] + x[0:2] + x[8:16]
        and lane1("vpshufhw", 0x1b, x) == x[0:8] + x[14:16] + x[12:14] + x[10:12] + x[8:10],
        "textbook: vpshuflw/vpshufhw $0x1b reverse their four words and copy the other quadword")
    say(lane1("vpabsb", None, bytes([0x80, 0xff, 0x7f, 0x01] * 4)) == bytes([0x80, 0x01, 0x7f, 0x01] * 4),
        "textbook: vpabsb of -128 is 0x80 and of -1 is 1")
    say(lane2("vpclmulqdq", 0, 0x00, (3).to_bytes(16, "little"), (3).to_bytes(16, "little")) == (5).to_bytes(16, "little"),
        "textbook: 3 clmul 3 = 5")
    a_, b_ = bytes(range(16, 32)), bytes(range(16))
    say(lane2("vpalignr", 0, 16, a_, b_) == a_ and lane2("vpalignr", 0, 0, a_, b_) == b_
        and lane2("vpalignr", 0, 32, a_, b_) == bytes(16), "textbook: vpalignr 0 is src2, 16 is src1, 32 is zero")
    say(lane2("vshufps", 0, 0xe4, a_, b_) == a_[:8] + b_[8:], "textbook: vshufps $0xe4 takes src1's low and src2's high half")
    say(lane2("vshufpd", 3, 0x80, a_, b_) == a_[:8] + b_[8:] and lane2("vshufpd", 1, 0x80, a_, b_) == a_[:8] + b_[:8],
        "textbook: vshufpd's lane 3 reads imm8[7:6], lane 1 imm8[3:2]")
    mop = next(o for o in OPS if o[0] == "h_vmovddup_x_m_17")
    r_, _ = step(mop, {r: bytes(range(64)) for r in REGS}, REF, ODD)
    say(bytes(r_[17][:16]) == bytes(REF[MID + ODD:MID + ODD + 8]) * 2 and not any(r_[17][16:]),
        "textbook: vmovddup m64 at an ODD offset reads exactly its 8 bytes into both halves, 511:128 zero")
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    say("#define ZREQ_ECX7 0x400u" in header(), "the rows header requires VPCLMULQDQ (CPUID 07H.0:ECX[10])")
    try:
        pc = open(os.path.join(HERE, "evexmov_probe.c"), encoding="utf-8").read()
    except OSError:
        pc = ""
    say("#ifndef ZREQ_ECX7" in pc and "ZREQ_ECX7) != ZREQ_ECX7" in pc,
        "evexmov_probe.c defaults ZREQ_ECX7 and refuses a part that lacks a required ECX bit")
    try:
        wf = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    except OSError:
        wf = ""
    d_ = re.findall(r"grep -q '\^DIFF (\S+) ' evexsh_plant\.out", wf)
    r_ = re.findall(r"grep -q '\^REFUSED (\S+):' evexsh_plant-op\.out", wf)
    say(d_ == [PLANT_ROW], "hwprobe.yml's plant step names the plant row %s (it names %s)" % (PLANT_ROW, d_))
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    try:
        committed = open(os.path.join(HERE, "evexsh_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexsh_ops.S equals `--asm`")
    print("✅ mk_evexsh_rows selftest" if ok else "⛔ mk_evexsh_rows selftest FAILED")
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
            print("%-86s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
