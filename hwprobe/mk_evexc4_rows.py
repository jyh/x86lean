#!/usr/bin/env python3
"""hwprobe/mk_evexc4_rows.py — D522 set BD (Z3-C4): the EVEX.128 spellings of seven VEX.128-only moves, at registers 0-15
(`{evex}`) and 16-31, refereed by SILICON alone (x86isa refuses all 68 encodings D522 P1 read). Seventeen mnemonics over
the seven `EvexOp` arms, each its VEX.128 twin's meaning:
  movg    vmovd/vmovq  %r32/%r64 <-> %xmm         movgld/movgst  vmovd/vmovq  m32/m64 <-> %xmm
  loadq   vmov{l,h}p{s,d}  m64, %xmm, %xmm         storeq         vmov{l,h}p{s,d}  %xmm -> m64
  extr    vpextr{b,w,d,q} and vextractps  $i, %xmm -> %r32/%r64 or memory
  insr    vpinsr{b,w,d,q}  $i, %r32/%r64 or memory, %xmm, %xmm
THE FRAME is set AT's (`evexmov_probe.c`: ZMM1-3 and ZMM17-19 seeded with 512 random bits and read back whole, the six
flags, RBX into a 4096-byte buffer of set AL's byte function, the whole buffer compared) WITH TWO GPRs ADDED, because
four of the arms read or write a general register and set AT's frame holds none: RAX and R9 are seeded from the frame
just before the instruction and read back whole just after it (`evexc4_probe.c`; D522 §8). Both are compared on every
row, so a write that should not happen is read as surely as one that should; R9 is the GPR the rows' `_r9` functions
name, so EVEX.B (a GPR in ModRM.rm) and EVEX.R (vpextrw's 0F C5, the GPR in ModRM.reg) are each read set and clear.

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE RULE      the VEX.128 twin's own rule, imported from the set that refereed it on silicon (D371's `mk_vexsilf_rows`
                for vmovd/vmovq, D376's `mk_vexsili_rows` for the half-moves, D415's `mk_vexsilo_rows` for vpinsr/vpextr,
                D437's `mk_resid_rows` for vextractps), applied to the low 128 bits, then the EVEX.128 write: a vector
                destination's bits 127:0 are the twin's, bits 511:128 ZERO (the twin's own write zeroes 255:128; on a part
                with AVX-512 every VEX.128 write zeroes 511:128 too, which is why the reuse theorem is `rfl`).
  THE TEXTBOOK  `step` below, byte arrays over the whole frame (six 64-byte registers, two 8-byte GPRs, the 4096-byte
                buffer), written here from the SDM pages, never from the rule's integers.
No form here has an alignment rule, so a memory row runs at offset 0 and at 43 (odd, across a 16-byte boundary); every
row is a RUN row. A 32-bit (or narrower) GPR destination is zero-extended to 64 bits; the seeds set bit 63 of both GPRs,
so that zeroing is read on every such row. NOT READ: vpextrw's EVEX 0F 3A 15 REGISTER encoding (assemblers choose 0F C5;
the AST is the same `extr`), masked or broadcast spellings (none exist for these), an address but the two offsets.

Usage: mk_evexc4_rows.py [--plant | --plant-gpr | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong |
                          --asm | --bytes | --selftest]
  --plant        flips bit 128 of one vpinsrb row's expected ZMM18 (the EVEX.128 zeroing): exactly that row must disagree
  --plant-gpr    flips bit 32 of one vmovd xmm -> r32 row's expected RAX (the zero-extension): exactly that row
  --plant-mem    flips one buffer bit just BEYOND a vpextrb store's byte: exactly that row (the buffer compare's control)
  --plant-op     declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --bytes        prints the BYTES block from clang (one assembly unit per form), for pasting
"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros
import mk_vexsilf_rows as VF  # noqa: E402  D371: vmovd/vmovq (movg, movgld, movgst)
import mk_vexsili_rows as VI  # noqa: E402  D376: the VEX half-moves (loadq, storeq)
import mk_vexsilo_rows as VO  # noqa: E402  D415: vpinsr/vpextr (insr, extr)
import mk_resid_rows as VR  # noqa: E402  D437: vextractps (extr, ps)

MID, REGS, REF = A.MID, A.REGS, A.REF
GPRS = ("rax", "r9")                    # the frame's two GPRs, in frame order
OFF_U = 43                              # the odd offset: an 8-byte access at 43 crosses the 16-byte boundary at 48
M128 = (1 << 128) - 1
M64 = (1 << 64) - 1
W = {"vmovd": 32, "vmovq": 64, "vpextrb": 8, "vpextrw": 16, "vpextrd": 32, "vpextrq": 64, "vextractps": 32,
     "vpinsrb": 8, "vpinsrw": 16, "vpinsrd": 32, "vpinsrq": 64, "vmovlps": 64, "vmovhps": 64, "vmovlpd": 64,
     "vmovhpd": 64}
HALF = ("vmovlps", "vmovhps", "vmovlpd", "vmovhpd")
EXTR = ("vpextrb", "vpextrw", "vpextrd", "vpextrq", "vextractps")
INSR = ("vpinsrb", "vpinsrw", "vpinsrd", "vpinsrq")
IMMS = VO.IMMS                          # D415's: one function per imm8, each list with the bit just above SEL set
PLANT_ROW = "y_vpinsrb_xxri_18_17_i9_s0"
PLANT_GPR = "y_vmovd_rx_17_s0"
PLANT_MEM = "y_vpextrb_mxi_17_i21_u"


def gname(g, w):
    return {"rax": ("%eax", "%rax"), "r9": ("%r9d", "%r9")}[g][w == 64]


def ops():
    """(function, arm, mnemonic, shape, dst, src1, src, gpr, imm, asm). dst: the vector written (None for a store or a
    GPR write); src1: the vector merged (insr, loadq); src: the vector read (movg to a GPR, a store, extr)."""
    out = []

    def add(fn, arm, mn, shape, d, a, s, g, imm, asm):
        vecs = [r for r in (d, a, s) if r is not None]
        out.append((fn, arm, mn, shape, d, a, s, g, imm, ("{evex} " if max(vecs) < 16 else "") + asm))

    for mn in ("vmovd", "vmovq"):
        w = W[mn]
        for d, g in ((2, "rax"), (18, "rax"), (18, "r9")):
            add("y_%s_xr_%d%s" % (mn, d, "_r9" if g == "r9" else ""), "movg_x", mn, "xr", d, None, None, g, None,
                "%s %s, %%xmm%d" % (mn, gname(g, w), d))
        for s, g in ((1, "rax"), (17, "rax"), (17, "r9")):
            add("y_%s_rx_%d%s" % (mn, s, "_r9" if g == "r9" else ""), "movg_r", mn, "rx", None, None, s, g, None,
                "%s %%xmm%d, %s" % (mn, s, gname(g, w)))
        for d in (2, 18):
            add("y_%s_xm_%d" % (mn, d), "movgld", mn, "xm", d, None, None, None, None, "%s (%%rbx), %%xmm%d" % (mn, d))
        for s in (1, 17):
            add("y_%s_mx_%d" % (mn, s), "movgst", mn, "mx", None, None, s, None, None, "%s %%xmm%d, (%%rbx)" % (mn, s))
    for mn in HALF:
        for d, a in ((2, 1), (18, 17), (2, 17), (18, 1)):
            add("y_%s_xxm_%d_%d" % (mn, d, a), "loadq", mn, "xxm", d, a, None, None, None,
                "%s (%%rbx), %%xmm%d, %%xmm%d" % (mn, a, d))
        for s in (1, 17):
            add("y_%s_mx_%d" % (mn, s), "storeq", mn, "mx", None, None, s, None, None, "%s %%xmm%d, (%%rbx)" % (mn, s))
    for mn in EXTR:
        w = W[mn]
        ims = IMMS[w]
        for s in (1, 17):
            for i in ims:
                add("y_%s_rxi_%d_i%d" % (mn, s, i), "extr", mn, "rxi", None, None, s, "rax", i,
                    "%s $%d, %%xmm%d, %s" % (mn, i, s, gname("rax", w)))
        add("y_%s_rxi_17_i%d_r9" % (mn, ims[1]), "extr", mn, "rxi", None, None, 17, "r9", ims[1],
            "%s $%d, %%xmm17, %s" % (mn, ims[1], gname("r9", w)))
        for s in (1, 17):
            for i in (ims[2], ims[3]):
                add("y_%s_mxi_%d_i%d" % (mn, s, i), "extr", mn, "mxi", None, None, s, None, i,
                    "%s $%d, %%xmm%d, (%%rbx)" % (mn, i, s))
    for mn in INSR:
        w = W[mn]
        ims = IMMS[w]
        for d, a in ((2, 1), (18, 17)):
            for i in ims:
                add("y_%s_xxri_%d_%d_i%d" % (mn, d, a, i), "insr", mn, "xxri", d, a, None, "rax", i,
                    "%s $%d, %s, %%xmm%d, %%xmm%d" % (mn, i, gname("rax", w), a, d))
        for d, a in ((2, 17), (18, 1)):
            add("y_%s_xxri_%d_%d_i%d" % (mn, d, a, ims[1]), "insr", mn, "xxri", d, a, None, "rax", ims[1],
                "%s $%d, %s, %%xmm%d, %%xmm%d" % (mn, ims[1], gname("rax", w), a, d))
        add("y_%s_xxri_18_17_i%d_r9" % (mn, ims[1]), "insr", mn, "xxri", 18, 17, None, "r9", ims[1],
            "%s $%d, %s, %%xmm17, %%xmm18" % (mn, ims[1], gname("r9", w)))
        for d, a in ((2, 1), (18, 17)):
            for i in (ims[2], ims[3]):
                add("y_%s_xxmi_%d_%d_i%d" % (mn, d, a, i), "insr", mn, "xxmi", d, a, None, None, i,
                    "%s $%d, (%%rbx), %%xmm%d, %%xmm%d" % (mn, i, a, d))
    # ⭐ D522 §11: GNU's encodings of vmovq's two memory forms, their own functions, APPENDED LAST (`build` draws every
    # row's seeds from one RNG in this order, so an append leaves the other 338 rows and their P7 pins byte-identical).
    # The asm text is the twin's; the bytes are GNU's (`GNU_ALT` below), pinned by `.byte`. The corpus runs ONLY these:
    # 105 EVEX vmovq loads as 66 0F W1 6E and 172 stores as 66 0F W1 7E, none as clang's F3 7E / 66 D6.
    for d in (2, 18):
        add("y_vmovq_xm_%d_g" % d, "movgld", "vmovq", "xm", d, None, None, None, None, "vmovq (%%rbx), %%xmm%d" % d)
    for s in (1, 17):
        add("y_vmovq_mx_%d_g" % s, "movgst", "vmovq", "mx", None, None, s, None, None, "vmovq %%xmm%d, (%%rbx)" % s)
    return out


OPS = ops()
# clang's bytes for each function (`--bytes`: one assembly unit per form, OA.encode_forms); the selftest re-derives them.
BYTES = {
    "y_vmovd_xr_2": "62f17d086ed0",
    "y_vmovd_xr_18": "62e17d086ed0",
    "y_vmovd_xr_18_r9": "62c17d086ed1",
    "y_vmovd_rx_1": "62f17d087ec8",
    "y_vmovd_rx_17": "62e17d087ec8",
    "y_vmovd_rx_17_r9": "62c17d087ec9",
    "y_vmovd_xm_2": "62f17d086e13",
    "y_vmovd_xm_18": "62e17d086e13",
    "y_vmovd_mx_1": "62f17d087e0b",
    "y_vmovd_mx_17": "62e17d087e0b",
    "y_vmovq_xr_2": "62f1fd086ed0",
    "y_vmovq_xr_18": "62e1fd086ed0",
    "y_vmovq_xr_18_r9": "62c1fd086ed1",
    "y_vmovq_rx_1": "62f1fd087ec8",
    "y_vmovq_rx_17": "62e1fd087ec8",
    "y_vmovq_rx_17_r9": "62c1fd087ec9",
    "y_vmovq_xm_2": "62f1fe087e13",
    "y_vmovq_xm_18": "62e1fe087e13",
    "y_vmovq_mx_1": "62f1fd08d60b",
    "y_vmovq_mx_17": "62e1fd08d60b",
    "y_vmovlps_xxm_2_1": "62f174081213",
    "y_vmovlps_xxm_18_17": "62e174001213",
    "y_vmovlps_xxm_2_17": "62f174001213",
    "y_vmovlps_xxm_18_1": "62e174081213",
    "y_vmovlps_mx_1": "62f17c08130b",
    "y_vmovlps_mx_17": "62e17c08130b",
    "y_vmovhps_xxm_2_1": "62f174081613",
    "y_vmovhps_xxm_18_17": "62e174001613",
    "y_vmovhps_xxm_2_17": "62f174001613",
    "y_vmovhps_xxm_18_1": "62e174081613",
    "y_vmovhps_mx_1": "62f17c08170b",
    "y_vmovhps_mx_17": "62e17c08170b",
    "y_vmovlpd_xxm_2_1": "62f1f5081213",
    "y_vmovlpd_xxm_18_17": "62e1f5001213",
    "y_vmovlpd_xxm_2_17": "62f1f5001213",
    "y_vmovlpd_xxm_18_1": "62e1f5081213",
    "y_vmovlpd_mx_1": "62f1fd08130b",
    "y_vmovlpd_mx_17": "62e1fd08130b",
    "y_vmovhpd_xxm_2_1": "62f1f5081613",
    "y_vmovhpd_xxm_18_17": "62e1f5001613",
    "y_vmovhpd_xxm_2_17": "62f1f5001613",
    "y_vmovhpd_xxm_18_1": "62e1f5081613",
    "y_vmovhpd_mx_1": "62f1fd08170b",
    "y_vmovhpd_mx_17": "62e1fd08170b",
    "y_vpextrb_rxi_1_i0": "62f37d0814c800",
    "y_vpextrb_rxi_1_i9": "62f37d0814c809",
    "y_vpextrb_rxi_1_i15": "62f37d0814c80f",
    "y_vpextrb_rxi_1_i21": "62f37d0814c815",
    "y_vpextrb_rxi_17_i0": "62e37d0814c800",
    "y_vpextrb_rxi_17_i9": "62e37d0814c809",
    "y_vpextrb_rxi_17_i15": "62e37d0814c80f",
    "y_vpextrb_rxi_17_i21": "62e37d0814c815",
    "y_vpextrb_rxi_17_i9_r9": "62c37d0814c909",
    "y_vpextrb_mxi_1_i15": "62f37d08140b0f",
    "y_vpextrb_mxi_1_i21": "62f37d08140b15",
    "y_vpextrb_mxi_17_i15": "62e37d08140b0f",
    "y_vpextrb_mxi_17_i21": "62e37d08140b15",
    "y_vpextrw_rxi_1_i0": "62f17d08c5c100",
    "y_vpextrw_rxi_1_i3": "62f17d08c5c103",
    "y_vpextrw_rxi_1_i7": "62f17d08c5c107",
    "y_vpextrw_rxi_1_i13": "62f17d08c5c10d",
    "y_vpextrw_rxi_17_i0": "62b17d08c5c100",
    "y_vpextrw_rxi_17_i3": "62b17d08c5c103",
    "y_vpextrw_rxi_17_i7": "62b17d08c5c107",
    "y_vpextrw_rxi_17_i13": "62b17d08c5c10d",
    "y_vpextrw_rxi_17_i3_r9": "62317d08c5c903",
    "y_vpextrw_mxi_1_i7": "62f37d08150b07",
    "y_vpextrw_mxi_1_i13": "62f37d08150b0d",
    "y_vpextrw_mxi_17_i7": "62e37d08150b07",
    "y_vpextrw_mxi_17_i13": "62e37d08150b0d",
    "y_vpextrd_rxi_1_i0": "62f37d0816c800",
    "y_vpextrd_rxi_1_i1": "62f37d0816c801",
    "y_vpextrd_rxi_1_i3": "62f37d0816c803",
    "y_vpextrd_rxi_1_i6": "62f37d0816c806",
    "y_vpextrd_rxi_17_i0": "62e37d0816c800",
    "y_vpextrd_rxi_17_i1": "62e37d0816c801",
    "y_vpextrd_rxi_17_i3": "62e37d0816c803",
    "y_vpextrd_rxi_17_i6": "62e37d0816c806",
    "y_vpextrd_rxi_17_i1_r9": "62c37d0816c901",
    "y_vpextrd_mxi_1_i3": "62f37d08160b03",
    "y_vpextrd_mxi_1_i6": "62f37d08160b06",
    "y_vpextrd_mxi_17_i3": "62e37d08160b03",
    "y_vpextrd_mxi_17_i6": "62e37d08160b06",
    "y_vpextrq_rxi_1_i0": "62f3fd0816c800",
    "y_vpextrq_rxi_1_i1": "62f3fd0816c801",
    "y_vpextrq_rxi_1_i2": "62f3fd0816c802",
    "y_vpextrq_rxi_1_i255": "62f3fd0816c8ff",
    "y_vpextrq_rxi_17_i0": "62e3fd0816c800",
    "y_vpextrq_rxi_17_i1": "62e3fd0816c801",
    "y_vpextrq_rxi_17_i2": "62e3fd0816c802",
    "y_vpextrq_rxi_17_i255": "62e3fd0816c8ff",
    "y_vpextrq_rxi_17_i1_r9": "62c3fd0816c901",
    "y_vpextrq_mxi_1_i2": "62f3fd08160b02",
    "y_vpextrq_mxi_1_i255": "62f3fd08160bff",
    "y_vpextrq_mxi_17_i2": "62e3fd08160b02",
    "y_vpextrq_mxi_17_i255": "62e3fd08160bff",
    "y_vextractps_rxi_1_i0": "62f37d0817c800",
    "y_vextractps_rxi_1_i1": "62f37d0817c801",
    "y_vextractps_rxi_1_i3": "62f37d0817c803",
    "y_vextractps_rxi_1_i6": "62f37d0817c806",
    "y_vextractps_rxi_17_i0": "62e37d0817c800",
    "y_vextractps_rxi_17_i1": "62e37d0817c801",
    "y_vextractps_rxi_17_i3": "62e37d0817c803",
    "y_vextractps_rxi_17_i6": "62e37d0817c806",
    "y_vextractps_rxi_17_i1_r9": "62c37d0817c901",
    "y_vextractps_mxi_1_i3": "62f37d08170b03",
    "y_vextractps_mxi_1_i6": "62f37d08170b06",
    "y_vextractps_mxi_17_i3": "62e37d08170b03",
    "y_vextractps_mxi_17_i6": "62e37d08170b06",
    "y_vpinsrb_xxri_2_1_i0": "62f3750820d000",
    "y_vpinsrb_xxri_2_1_i9": "62f3750820d009",
    "y_vpinsrb_xxri_2_1_i15": "62f3750820d00f",
    "y_vpinsrb_xxri_2_1_i21": "62f3750820d015",
    "y_vpinsrb_xxri_18_17_i0": "62e3750020d000",
    "y_vpinsrb_xxri_18_17_i9": "62e3750020d009",
    "y_vpinsrb_xxri_18_17_i15": "62e3750020d00f",
    "y_vpinsrb_xxri_18_17_i21": "62e3750020d015",
    "y_vpinsrb_xxri_2_17_i9": "62f3750020d009",
    "y_vpinsrb_xxri_18_1_i9": "62e3750820d009",
    "y_vpinsrb_xxri_18_17_i9_r9": "62c3750020d109",
    "y_vpinsrb_xxmi_2_1_i15": "62f3750820130f",
    "y_vpinsrb_xxmi_2_1_i21": "62f37508201315",
    "y_vpinsrb_xxmi_18_17_i15": "62e3750020130f",
    "y_vpinsrb_xxmi_18_17_i21": "62e37500201315",
    "y_vpinsrw_xxri_2_1_i0": "62f17508c4d000",
    "y_vpinsrw_xxri_2_1_i3": "62f17508c4d003",
    "y_vpinsrw_xxri_2_1_i7": "62f17508c4d007",
    "y_vpinsrw_xxri_2_1_i13": "62f17508c4d00d",
    "y_vpinsrw_xxri_18_17_i0": "62e17500c4d000",
    "y_vpinsrw_xxri_18_17_i3": "62e17500c4d003",
    "y_vpinsrw_xxri_18_17_i7": "62e17500c4d007",
    "y_vpinsrw_xxri_18_17_i13": "62e17500c4d00d",
    "y_vpinsrw_xxri_2_17_i3": "62f17500c4d003",
    "y_vpinsrw_xxri_18_1_i3": "62e17508c4d003",
    "y_vpinsrw_xxri_18_17_i3_r9": "62c17500c4d103",
    "y_vpinsrw_xxmi_2_1_i7": "62f17508c41307",
    "y_vpinsrw_xxmi_2_1_i13": "62f17508c4130d",
    "y_vpinsrw_xxmi_18_17_i7": "62e17500c41307",
    "y_vpinsrw_xxmi_18_17_i13": "62e17500c4130d",
    "y_vpinsrd_xxri_2_1_i0": "62f3750822d000",
    "y_vpinsrd_xxri_2_1_i1": "62f3750822d001",
    "y_vpinsrd_xxri_2_1_i3": "62f3750822d003",
    "y_vpinsrd_xxri_2_1_i6": "62f3750822d006",
    "y_vpinsrd_xxri_18_17_i0": "62e3750022d000",
    "y_vpinsrd_xxri_18_17_i1": "62e3750022d001",
    "y_vpinsrd_xxri_18_17_i3": "62e3750022d003",
    "y_vpinsrd_xxri_18_17_i6": "62e3750022d006",
    "y_vpinsrd_xxri_2_17_i1": "62f3750022d001",
    "y_vpinsrd_xxri_18_1_i1": "62e3750822d001",
    "y_vpinsrd_xxri_18_17_i1_r9": "62c3750022d101",
    "y_vpinsrd_xxmi_2_1_i3": "62f37508221303",
    "y_vpinsrd_xxmi_2_1_i6": "62f37508221306",
    "y_vpinsrd_xxmi_18_17_i3": "62e37500221303",
    "y_vpinsrd_xxmi_18_17_i6": "62e37500221306",
    "y_vpinsrq_xxri_2_1_i0": "62f3f50822d000",
    "y_vpinsrq_xxri_2_1_i1": "62f3f50822d001",
    "y_vpinsrq_xxri_2_1_i2": "62f3f50822d002",
    "y_vpinsrq_xxri_2_1_i255": "62f3f50822d0ff",
    "y_vpinsrq_xxri_18_17_i0": "62e3f50022d000",
    "y_vpinsrq_xxri_18_17_i1": "62e3f50022d001",
    "y_vpinsrq_xxri_18_17_i2": "62e3f50022d002",
    "y_vpinsrq_xxri_18_17_i255": "62e3f50022d0ff",
    "y_vpinsrq_xxri_2_17_i1": "62f3f50022d001",
    "y_vpinsrq_xxri_18_1_i1": "62e3f50822d001",
    "y_vpinsrq_xxri_18_17_i1_r9": "62c3f50022d101",
    "y_vpinsrq_xxmi_2_1_i2": "62f3f508221302",
    "y_vpinsrq_xxmi_2_1_i255": "62f3f5082213ff",
    "y_vpinsrq_xxmi_18_17_i2": "62e3f500221302",
    "y_vpinsrq_xxmi_18_17_i255": "62e3f5002213ff",
}
# ⭐ D522 §11: GNU's encodings, DERIVED from the clang twin's bytes by the one field each differs in, never typed. A load:
# F3 0F W1 7E /r (pp = 10) becomes 66 0F W1 6E /r (pp = 01, opcode 6E); a store: 66 0F W1 D6 /r becomes 66 0F W1 7E /r
# (opcode 7E). EVEX.R/R', ModRM and the map are the twin's: in all four the XMM is ModRM.reg and the memory ModRM.rm. The
# selftest reads each back through LLVM's decoder (the twin's text) and, where a GNU assembler exists, through GNU's
# encoder (these bytes).
GNU_ALT = {"y_vmovq_xm_2_g": "y_vmovq_xm_2", "y_vmovq_xm_18_g": "y_vmovq_xm_18",
           "y_vmovq_mx_1_g": "y_vmovq_mx_1", "y_vmovq_mx_17_g": "y_vmovq_mx_17"}


def gnu_bytes(twin_hex, arm):
    b = bytearray.fromhex(twin_hex)
    if not (b[0] == 0x62 and b[2] & 0x80 and len(b) == 6):
        raise SystemExit("⛔ gnu_bytes: %s is not a 6-byte EVEX W1 encoding" % twin_hex)
    if arm == "movgld" and b[2] & 3 == 2 and b[4] == 0x7E:
        b[2], b[4] = (b[2] & ~3) | 1, 0x6E
    elif arm == "movgst" and b[2] & 3 == 1 and b[4] == 0xD6:
        b[4] = 0x7E
    else:
        raise SystemExit("⛔ gnu_bytes: %s is not clang's %s encoding (F3 7E load / 66 D6 store)" % (twin_hex, arm))
    return b.hex()


for _fn, _tw in GNU_ALT.items():
    BYTES[_fn] = gnu_bytes(BYTES[_tw], next(o[1] for o in OPS if o[0] == _fn))
# THE PIN SET: every function one of the two assemblers would encode otherwise is written as `.byte` in evexc4_ops.S,
# so the probe runs the declared bytes whichever assembler builds it. GNU_DIFFERS is what GNU as re-encodes: read on
# hwprobe run 48386524991's ubuntu leg (REFUSED, "the bytes at its _at label are not the declared instruction") and
# re-derived by the selftest wherever a GNU assembler exists (CI's build job; hwprobe's ubuntu leg).
GNU_DIFFERS = {"y_vmovq_xm_2", "y_vmovq_xm_18", "y_vmovq_mx_1", "y_vmovq_mx_17"}
PIN = set(GNU_ALT) | GNU_DIFFERS


# ── THE TEXTBOOK: byte arrays over the whole frame ───────────────────────────────────────────────────────────────

def step(op, regs, gprs, buf, off, defect=None):
    """Returns (regs', gprs', buf'). `regs` maps a register to its 64 bytes, `gprs` a GPR name to its 8 bytes
    (little-endian), `buf` is the 4096-byte buffer and RBX = buf + MID + off. Nothing here faults."""
    _fn, arm, mn, shape, d, a, s, g, imm, _asm = op
    n = W[mn] // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    gprs = {k: bytearray(v) for k, v in gprs.items()}
    buf = bytearray(buf)
    at = MID + off
    lo = lambda r: r - 16 if r >= 16 else r                     # noqa: E731
    if defect == "alias-r" and d is not None:
        d = lo(d)
    if defect == "alias-v" and a is not None:
        a = lo(a)
    if defect == "alias-s" and s is not None:
        s = lo(s)
    if defect == "gpr-alias" and g == "r9":
        g = "rax"

    def vwrite(r, v16):
        """The EVEX.128 write: bits 127:0 := v, bits 511:128 := 0."""
        old = regs[r]
        if defect == "merge128":
            regs[r][:] = bytes(v16[:16]) + bytes(old[16:64])
        elif defect == "zx256":
            regs[r][:] = bytes(v16[:16]) + bytes(16) + bytes(old[32:64])
        else:
            regs[r][:] = bytes(v16[:16]) + bytes(48)

    def gwrite(k, v):
        """A GPR destination of len(v) bytes: r32 and narrower writes zero-extend to 64 bits."""
        if defect == "gpr-keep-high" and len(v) < 8:
            gprs[k][:len(v)] = v
        else:
            gprs[k][:] = bytes(v) + bytes(8 - len(v))

    def store(src_bytes):
        if defect == "store16":
            buf[at:at + 16] = regs[s][:16]
        else:
            buf[at:at + len(src_bytes)] = bytes(src_bytes)

    if arm == "movg_x":
        vwrite(d, bytes(gprs[g][:n]) + bytes(16 - n))
    elif arm == "movg_r":
        gwrite(g, bytes(regs[s][:n]))
    elif arm == "movgld":
        v = bytes(buf[at:at + n]) + bytes(16 - n)
        if defect == "ld-merge":
            v = bytes(buf[at:at + n]) + bytes(regs[d][n:16])
        vwrite(d, v)
    elif arm == "movgst":
        store(regs[s][:n])
    elif arm == "loadq":
        hi = mn.startswith("vmovh")
        base = regs[d] if defect == "loadq-dest-merge" else regs[a]
        v = bytearray(base[:16])
        if hi:
            v[8:16] = buf[at:at + 8]
        else:
            v[0:8] = buf[at:at + 8]
        vwrite(d, v)
    elif arm == "storeq":
        hi = mn.startswith("vmovh") and defect != "st-hi-lo"
        store(regs[s][8:16] if hi else regs[s][0:8])
    elif arm == "extr":
        lanes = 16 // n
        k = imm % (2 * lanes) if defect == "sel-wide" else imm & (lanes - 1)
        lane = bytes(regs[s][n * k:n * k + n])
        if shape == "rxi":
            gwrite(g, lane)
        else:
            store(lane)
    else:   # insr
        lanes = 16 // n
        k = imm % (2 * lanes) if defect == "sel-wide" else imm & (lanes - 1)
        base = regs[d] if defect == "insr-dest-merge" else regs[a]
        v = bytearray(base[:16])
        v[n * k:n * k + n] = bytes(gprs[g][:n]) if shape == "xxri" else bytes(buf[at:at + n])
        vwrite(d, v)
    return regs, gprs, buf


# ── THE RULE: the VEX.128 twin's own rule (imported), then the EVEX.128 write ─────────────────────────────────────

def rule(op, regs, gprs, buf, off):
    _fn, arm, mn, shape, d, a, s, g, imm, _asm = op
    w = W[mn]
    I = lambda b: int.from_bytes(bytes(b), "little")            # noqa: E731,E741
    win = I(buf[MID:MID + 64])
    y = lambda r: I(regs[r][:32]) if r is not None else 0       # noqa: E731  the twin's YMM
    gv = I(gprs[g]) if g else 0
    regs2 = {r: bytes(v) for r, v in regs.items()}
    gprs2 = {k: bytes(v) for k, v in gprs.items()}
    vec = gpr = None
    if mn in ("vmovd", "vmovq"):
        form = {"xr": "gx", "rx": "xg", "xm": "ld", "mx": "st"}[shape]
        vec, gpr, win = VF.rule(form, w, y(s), y(d), gv, win, off)
        vec = vec if form in ("gx", "ld") else None
        gpr = gpr if form == "xg" else None
    elif mn in HALF:
        kind = "ld" if shape == "xxm" else "st"
        vec, win = VI.rule(kind, mn[4], y(a if kind == "ld" else s), y(d), win, off)
        vec = vec if kind == "ld" else None
    elif mn == "vextractps":
        _y1, _y2, _y3, _f, win, gpr = VR.rule(mn, 128, "r" if shape == "rxi" else "m", imm, 0, 0, y(s), 0, gv, win, off)
        gpr = gpr if shape == "rxi" else None
    else:
        form = {"rxi": "ext", "mxi": "extm", "xxri": "ins", "xxmi": "insm"}[shape]
        vec, gpr, win = VO.rule(form, w, imm, y(s), y(a), y(d), gv, win, off)
        vec = vec if form in ("ins", "insm") else None
        gpr = gpr if form == "ext" else None
    if vec is not None:
        regs2[d] = (vec & M128).to_bytes(16, "little") + bytes(48)     # the EVEX.128 write
    if gpr is not None:
        gprs2[g] = (gpr & M64).to_bytes(8, "little")
    buf2 = bytes(buf[:MID]) + win.to_bytes(64, "little") + bytes(buf[MID + 64:])
    return {r: bytearray(v) for r, v in regs2.items()}, {k: bytearray(v) for k, v in gprs2.items()}, bytearray(buf2)


WRONG = [
    ("(a) a vector write PRESERVING bits 511:128 (the legacy SSE merge)", "merge128"),
    ("(b) a vector write leaving bits 511:256 unwritten (a 256-bit register file's VEX.128)", "zx256"),
    ("(c) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(d) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(e) a vector source in 16-31 read from 0-15 (EVEX.R' or EVEX.X dropped)", "alias-s"),
    ("(f) R9 read or written as RAX (EVEX.B, or vpextrw's EVEX.R, dropped)", "gpr-alias"),
    ("(g) a GPR write narrower than 64 bits keeping the GPR's upper bits", "gpr-keep-high"),
    ("(h) the lane SEL taken one bit too wide (imm8 mod 2*128/w)", "sel-wide"),
    ("(i) vpinsr* merging with the DESTINATION, not src1 (the legacy PINSR's rule)", "insr-dest-merge"),
    ("(j) a half-move load merging with the DESTINATION, not src1 (MOVHPS's legacy rule)", "loadq-dest-merge"),
    ("(k) a vmovd/vmovq load merging bits 127:w from the old destination", "ld-merge"),
    ("(l) a store writing 16 bytes (the whole xmm)", "store16"),
    ("(m) vmovhp* storing the LOW quadword", "st-hi-lo"),
]

ROWS = []


def build():
    """(name, op, off, seeds, gseeds, flags, want=(regs', gprs', buf')). Refuses a row whose two derivations differ."""
    ROWS.clear()
    rnd = random.Random(5228)
    bad = []
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[3] in ("xr", "rx", "rxi", "xxri") else [("a0", 0), ("u", OFF_U)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            gseeds = {k: (rnd.getrandbits(64) | (1 << 63)).to_bytes(8, "little") for k in GPRS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            name = "%s_%s" % (op[0], tag)
            want = step(op, seeds, gseeds, REF, off)
            if want != rule(op, seeds, gseeds, REF, off):
                bad.append(name)
            ROWS.append((name, op, off, seeds, gseeds, f, want))
    if bad:
        raise SystemExit("⛔ mk_evexc4_rows: the textbook and the twins' rules DISAGREE on %d rows (first: %s)"
                         % (len(bad), bad[0]))


def disagreements(defect):
    out = []
    for name, op, off, seeds, gseeds, _f, want in ROWS:
        if step(op, seeds, gseeds, REF, off, defect) != want:
            out.append(name)
    return out


_PRE_END = "        pushq %r10;                     \\\n        popfq\n"
_POST_FLAGS = "        movq %r10, 776(%rdi);           \\\n"
assert A.PRE_POST.count(_PRE_END) == 1 and A.PRE_POST.count(_POST_FLAGS) == 1, "set AT's PRE/POST changed shape"
PRE_POST = A.PRE_POST.replace(_PRE_END, "        pushq %r10;                     \\\n        popfq;                          \\\n"
                              "        movq 784(%rdi), %rax;           \\\n        movq 792(%rdi), %r9\n").replace(
    _POST_FLAGS, _POST_FLAGS + "        movq %rax, 800(%rdi);           \\\n        movq %r9, 808(%rdi);            \\\n")


def asm():
    out = ["/* hwprobe/evexc4_ops.S — D522 set BD (Z3-C4): the EVEX.128 spellings of seven VEX.128-only moves in",
           "   evexc4_probe.c's frame: set AT's (ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in",
           "   the probe's buffer), with RAX and R9 loaded from the frame just before the instruction and stored just after",
           "   it. GENERATED by `mk_evexc4_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe",
           "   refuses the run unless each function's bytes are the declared ones. */", "", PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[9], BYTES[op[0]]
        if fn in PIN:   # D522 §11: an assembler would encode it otherwise; the text is kept beside the bytes
            line = "        %-48s/* %s, by .byte (%s) */" % (
                ".byte " + ", ".join("0x" + bs[i:i + 2] for i in range(0, len(bs), 2)), a,
                "GNU's encoding" if fn in GNU_ALT else "clang's encoding; GNU as writes another")
        else:
            line = "        %-48s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2)))
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn, line, "        POST", ""]
    return "\n".join(out)


def store_bytes(op, off, want):
    """(woff, wlen, wb): the bytes a store writes, read off the textbook's buffer; (0, 0, zeros) for no store."""
    _fn, arm, mn, shape, *_r = op
    if arm in ("movgst", "storeq") or shape == "mxi":
        n = W[mn] // 8
        return MID + off, n, bytes(want[2][MID + off:MID + off + n]) + bytes(64 - n)
    return 0, 0, bytes(64)


def header(plant=False, plant_gpr=False, plant_mem=False, plant_op=False):
    flags = "".join(f for f, on in ((" --plant", plant), (" --plant-gpr", plant_gpr), (" --plant-mem", plant_mem),
                                    (" --plant-op", plant_op)) if on)
    out = ["/* GENERATED by hwprobe/mk_evexc4_rows.py%s. Do not edit. */" % flags,
           "/* D522: no ZREQ_ECX7 -- set BD needs only set AT's four EBX features (C4: AVX512F, BW for b/w, DQ for d/q) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, gseeds, f, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            k = 64 * REGS.index(op[4]) + 16
            o = o[:k] + bytes([o[k] ^ 1]) + o[k + 1:]
        g = b"".join(gseeds[k] for k in GPRS)
        wg = bytearray(b"".join(bytes(want[1][k]) for k in GPRS))
        if plant_gpr and name == PLANT_GPR:
            wg[4] ^= 1
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = store_bytes(op, off, want)
        if plant_mem and name == PLANT_MEM:
            wb = bytearray(wb)
            wb[wlen] = REF[woff + wlen] ^ 1
            wlen += 1
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, {%s}, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(g), A.q(bytes(wg)), A.q(z), A.q(o), woff, wlen, A.q(bytes(wb))))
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
    import oracle_availability as OA
    cl = [op for op in OPS if op[0] not in GNU_ALT]     # D522 §11: GNU_ALT's bytes are derived, not clang's
    got = OA.encode_forms([op[9] for op in cl])
    bad = [op[0] for op in cl if not all(c in "0123456789abcdef" for c in got[op[9]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[cl[0][9]]))
    return "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[9]]) for op in cl) + "}\n"


def _assemble_each(asms, cmd):
    """{asm: objdump -d listing} for one assembler, one .s per form (a refusal is NAMED, never shifts a neighbour)."""
    import subprocess
    import tempfile
    out = {}
    with tempfile.TemporaryDirectory(prefix="x86lean-c4-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def _insn_text(listing):
    """The instruction text (mnemonic and operands, spaces normalised) of a one-instruction `objdump -d` listing."""
    import oracle_availability as OA
    for ln in listing.splitlines():
        if not OA._ADDR.match(ln):
            continue
        f = [x for x in OA._ADDR.sub("", ln, count=1).split("\t") if x.strip()]
        while f and OA._BYTES_ONLY.fullmatch(f[0]):
            f.pop(0)
        if f:
            return " ".join(" ".join(f).split())
    return None


def gnu_as():
    """The GNU assembler's argv on this box, or None (macOS's `as` is clang's)."""
    import shutil
    import subprocess
    a = shutil.which("as")
    if not a:
        return None
    v = subprocess.run([a, "--version"], capture_output=True, text=True).stdout
    return [a, "--64"] if v.startswith("GNU assembler") else None


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[9] for op in OPS])
    bad = [op[0] for op in OPS if op[0] not in GNU_ALT and got[op[9]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions but GNU_ALT's %d%s"
        % (len(OPS) - len(GNU_ALT), len(GNU_ALT), (": %s" % bad[:4]) if bad else ""))
    # ⭐ D522 §11: GNU_ALT's bytes are derived; three readings of them, none of which is the derivation.
    ops_ = {o[0]: o for o in OPS}
    say(set(GNU_ALT) <= set(ops_) and all(ops_[f][1:10] == ops_[t][1:10] for f, t in GNU_ALT.items())
        and all(BYTES[f] != BYTES[t] for f, t in GNU_ALT.items()),
        "each GNU_ALT function is its twin's (arm, mnemonic, shape, registers, text) at other bytes (%d)" % len(GNU_ALT))
    differ = {op[0] for op in OPS if got[op[9]] != BYTES[op[0]]}
    say(differ == set(GNU_ALT), "the functions whose bytes are not clang's encoding of their text are exactly GNU_ALT "
        "(%s)" % ", ".join(sorted(differ)))
    say(PIN == set(GNU_ALT) | GNU_DIFFERS and not (GNU_DIFFERS & set(GNU_ALT)) and GNU_DIFFERS == set(GNU_ALT.values()),
        "the pin set is GNU_ALT and the clang twins GNU as re-encodes (%d by .byte)" % len(PIN))
    clang_c = ["clang", "-target", "x86_64-unknown-linux-gnu", "-c"]
    dec = _assemble_each([".byte " + ",".join("0x" + BYTES[f][i:i + 2] for i in range(0, len(BYTES[f]), 2))
                          for f in sorted(GNU_ALT) + sorted(GNU_ALT.values())], clang_c)
    # The box's `objdump` is the decoder: LLVM's on macOS, GNU's on Linux, which prefixes `{evex} ` where the
    # registers alone would allow a VEX encoding (hwprobe run 48424463706 read this arm red on that prefix alone).
    def _unpseudo(t):
        return t[len("{evex} "):] if t and t.startswith("{evex} ") else t
    txt = {f: _unpseudo(_insn_text(dec[".byte " + ",".join("0x" + BYTES[f][i:i + 2]
                                                          for i in range(0, len(BYTES[f]), 2))]))
           for f in list(GNU_ALT) + list(GNU_ALT.values())}
    say(all(txt[f] and txt[f] == txt[t] and txt[f].split()[0] == "vmovq" for f, t in GNU_ALT.items()),
        "the box's decoder (objdump: LLVM's on macOS, GNU's on Linux) reads each GNU_ALT encoding as its twin's "
        "instruction (%s)" % "; ".join("%s: %s" % (f, txt[f]) for f in sorted(GNU_ALT)))
    ga = gnu_as()
    if ga is None:
        print("  ◌ NOT RUN, declared: no GNU assembler on this box, so GNU_DIFFERS is the record's (run 48386524991's "
              "REFUSED lines); it is re-derived in CI's build job and on hwprobe's ubuntu leg")
    else:
        gg = _assemble_each(sorted({op[9] for op in OPS}), ga)
        gdiff = {op[0] for op in OPS if OA.bytes_of(gg[op[9]]) != BYTES[op[0]]}
        say(gdiff == GNU_DIFFERS, "GNU as re-encodes exactly GNU_DIFFERS, and writes GNU_ALT's bytes for their text "
            "(%d differ: %s)" % (len(gdiff), ", ".join(sorted(gdiff)[:6])))
    bs = [bytes.fromhex(b) for b in BYTES.values()]
    say(all(len(b) <= 8 for b in bs), "every encoding fits the probe's 8-byte op slot")
    say(all(b[0] == 0x62 and (b[3] >> 5) & 3 == 0 for b in bs),
        "every encoding is EVEX (62) with L'L = 00, EVEX.128 (%d)" % len(bs))
    mns = {o[2] for o in OPS}
    say(mns == set(W), "the %d mnemonics each have functions (%d)" % (len(W), len(mns)))
    # every value of every arm's parameters (D522 §1: an implemented form is a refereed form)
    params = {(o[1], o[2], o[3]) for o in OPS}
    want_params = ({("movg_x", m, "xr") for m in ("vmovd", "vmovq")} | {("movg_r", m, "rx") for m in ("vmovd", "vmovq")}
                   | {("movgld", m, "xm") for m in ("vmovd", "vmovq")} | {("movgst", m, "mx") for m in ("vmovd", "vmovq")}
                   | {("loadq", m, "xxm") for m in HALF} | {("storeq", m, "mx") for m in HALF}
                   | {("extr", m, sh) for m in EXTR for sh in ("rxi", "mxi")}
                   | {("insr", m, sh) for m in INSR for sh in ("xxri", "xxmi")})
    say(params == want_params, "every (arm, mnemonic, operand shape) the seven arms implement has functions (%d of %d)"
        % (len(params & want_params), len(want_params)))
    sels = {(o[2], o[3]): set() for o in OPS if o[8] is not None}
    for o in OPS:
        if o[8] is not None:
            sels[(o[2], o[3])].add(o[8] & (128 // W[o[2]] - 1))
    say(all(len(v) >= 2 for v in sels.values()), "every extract/insert shape reads at least two lanes")
    hi = [o for o in OPS if o[8] is not None and o[8] >= 128 // W[o[2]]]
    say({(o[2], o[3]) for o in hi} == set(sels), "every extract/insert shape carries an imm8 above SEL's bits (%d)"
        % len(hi))
    r9 = {o[1] for o in OPS if o[7] == "r9"}
    say(r9 == {"movg_x", "movg_r", "extr", "insr"}, "R9 is named by every GPR arm (%s)" % ", ".join(sorted(r9)))
    build()
    say(True, "every row's two derivations agree (the textbook and the VEX twins' rules): %d rows" % len(ROWS))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    vw = [r for r in ROWS if r[1][4] is not None]
    seen = [r for r in vw if not any(r[6][0][r[1][4]][16:]) and any(r[3][r[1][4]][16:])]
    say(vw and len(seen) == len(vw), "every vector write reads its bits 511:128 ZERO over a non-zero seed (%d of %d)"
        % (len(seen), len(vw)))
    gw = [r for r in ROWS if r[1][1] in ("movg_r",) or r[1][3] == "rxi"]
    narrow = [r for r in gw if W[r[1][2]] < 64]
    seen = [r for r in narrow if not any(r[6][1][r[1][7]][4:]) and any(r[4][r[1][7]][4:])]
    say(narrow and len(seen) == len(narrow), "every GPR write narrower than 64 bits reads bits 63:32 ZERO over a "
        "non-zero seed (%d of %d)" % (len(seen), len(narrow)))
    stores = [r for r in ROWS if store_bytes(r[1], r[2], r[6])[1]]
    say(stores and all(r[6][2][:MID + r[2]] == REF[:MID + r[2]] and
                       r[6][2][MID + r[2] + W[r[1][2]] // 8:] == REF[MID + r[2] + W[r[1][2]] // 8:] for r in stores),
        "every store changes its w/8 bytes and nothing else (%d rows)" % len(stores))
    for p in (PLANT_ROW, PLANT_GPR, PLANT_MEM):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    try:
        wf = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    except OSError:
        wf = ""
    for p, out_ in ((PLANT_ROW, "evexc4_plant"), (PLANT_GPR, "evexc4_plant-gpr"), (PLANT_MEM, "evexc4_plant-mem")):
        d_ = re.findall(r"grep -q '\^DIFF (\S+) [^']*' %s\.out" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (\S+):' evexc4_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexc4_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexc4_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexc4_ops.S equals `--asm`")
    print("✅ mk_evexc4_rows selftest" if ok else "⛔ mk_evexc4_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-36s %s" % (op[0], op[9]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-90s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-gpr" in sys.argv, "--plant-mem" in sys.argv,
                            "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
