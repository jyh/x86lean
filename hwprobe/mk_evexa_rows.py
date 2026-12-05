#!/usr/bin/env python3
"""hwprobe/mk_evexa_rows.py — D485 set AV: class A's family A1, the 56 lane-wise binary kinds the model computes at
VEX.256 by `vbinApply` per 128-bit lane, at every EVEX width and registers 0-31, refereed by SILICON alone (x86isa
refuses all 242 encodings D485 P1 reads). Set AT's probe (`evexmov_probe.c`, its rows header renamed) runs these rows:
the same frame (ZMM1-3 and ZMM17-19 seeded with 512 random bits and read back whole, RBX into a 4096-byte buffer of set
AL's byte function).

Every row is derived by `step`, a TEXTBOOK over byte arrays written from the SDM's Operation sections, independently of
the Lean model and of the older sets' generators: each 128-bit lane of the destination is the kind's function of the
same lane of SRC1 (EVEX.vvvv) and SRC2 (ModRM.rm or the len/8 bytes at RBX), over len/128 lanes, and bits 511:len are
zeroed. No A1 form has an alignment rule, so the memory form runs at a 64-byte-aligned address and at 0x48 past one, both
RUN rows. Per kind, eight functions: EVEX.512 with all three registers in 16-31, EVEX.512 at 0-15, EVEX.256 and EVEX.128
in 16-31, SRC1 alone in 16-31 at EVEX.512 (the V' bit), and the memory form at each of the three widths (D485 §3.4's six,
widened in §7 because the corpus's cells hold EVEX.128/256 memory forms: the rows are a superset of the cells, D483 §1). The arms are D485 P2's six
wrong rules; each must disagree on at least one named row.

Usage: mk_evexa_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes | --selftest]"""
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
PLANT_ROW = "a_vpaddw_z_r_18_17_19_s0"


# ── the textbook: one function per kind, on ONE 16-byte lane of SRC1 and SRC2 (both bytes, little-endian) ──────────
def el(b, e, signed=False):
    """the lane's elements of e bytes."""
    return [int.from_bytes(b[i:i + e], "little", signed=signed) for i in range(0, len(b), e)]


def pk(vals, e):
    """elements back to bytes, each reduced modulo 2^(8e)."""
    return b"".join((v % (1 << (8 * e))).to_bytes(e, "little") for v in vals)


def sat(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


def S(e):
    return -(1 << (8 * e - 1)), (1 << (8 * e - 1)) - 1


def U(e):
    return 0, (1 << (8 * e)) - 1


def ew(e, f, signed=False):
    """an element-wise kind: f(a, b) per element of e bytes."""
    return lambda x, y: pk([f(a, b) for a, b in zip(el(x, e, signed), el(y, e, signed))], e)


def unpack(e, high):
    """PUNPCKL/H: the low (high) 8 bytes of SRC1 and SRC2, interleaved element by element, SRC1 first."""
    def f(x, y):
        h = 8 if high else 0
        a, b = el(x[h:h + 8], e), el(y[h:h + 8], e)
        return pk([v for p in zip(a, b) for v in p], e)
    return f


def pack(e, signed_out):
    """PACKSS/PACKUS: SRC1's signed elements of e bytes saturated to e/2 bytes, then SRC2's."""
    lo, hi = S(e // 2) if signed_out else U(e // 2)
    return lambda x, y: pk([sat(v, lo, hi) for v in el(x, e, True) + el(y, e, True)], e // 2)


def mulhrsw(a, b):
    return (((a * b) >> 14) + 1) >> 1


def maddwd(x, y):
    a, b = el(x, 2, True), el(y, 2, True)
    return pk([a[2 * i] * b[2 * i] + a[2 * i + 1] * b[2 * i + 1] for i in range(4)], 4)


def maddubsw(x, y):
    """SRC1's bytes UNSIGNED times SRC2's bytes SIGNED, adjacent products summed, saturated to a signed word."""
    a, b = el(x, 1), el(y, 1, True)
    return pk([sat(a[2 * i] * b[2 * i] + a[2 * i + 1] * b[2 * i + 1], *S(2)) for i in range(8)], 2)


def pshufb(x, y):
    return bytes(0 if c & 0x80 else x[c & 0x0f] for c in y)


def psadbw(x, y):
    out = b""
    for q in (0, 8):
        out += sum(abs(x[q + i] - y[q + i]) for i in range(8)).to_bytes(8, "little")
    return out


def bitwise(f):
    return lambda x, y: bytes(f(a, b) & 0xff for a, b in zip(x, y))


KIND = {
    "vpaddb": ew(1, lambda a, b: a + b), "vpaddw": ew(2, lambda a, b: a + b),
    "vpaddd": ew(4, lambda a, b: a + b), "vpaddq": ew(8, lambda a, b: a + b),
    "vpsubb": ew(1, lambda a, b: a - b), "vpsubw": ew(2, lambda a, b: a - b),
    "vpsubd": ew(4, lambda a, b: a - b), "vpsubq": ew(8, lambda a, b: a - b),
    "vpaddsb": ew(1, lambda a, b: sat(a + b, *S(1)), True), "vpaddsw": ew(2, lambda a, b: sat(a + b, *S(2)), True),
    "vpsubsb": ew(1, lambda a, b: sat(a - b, *S(1)), True), "vpsubsw": ew(2, lambda a, b: sat(a - b, *S(2)), True),
    "vpaddusb": ew(1, lambda a, b: sat(a + b, *U(1))), "vpaddusw": ew(2, lambda a, b: sat(a + b, *U(2))),
    "vpsubusb": ew(1, lambda a, b: sat(a - b, *U(1))), "vpsubusw": ew(2, lambda a, b: sat(a - b, *U(2))),
    "vpmullw": ew(2, lambda a, b: a * b, True), "vpmulhw": ew(2, lambda a, b: (a * b) >> 16, True),
    "vpmulhuw": ew(2, lambda a, b: (a * b) >> 16), "vpmulld": ew(4, lambda a, b: a * b, True),
    "vpmulhrsw": ew(2, mulhrsw, True), "vpmaddwd": maddwd, "vpmaddubsw": maddubsw, "vpshufb": pshufb,
    "vpunpcklbw": unpack(1, False), "vpunpcklwd": unpack(2, False), "vpunpckldq": unpack(4, False),
    "vpunpcklqdq": unpack(8, False), "vpunpckhbw": unpack(1, True), "vpunpckhwd": unpack(2, True),
    "vpunpckhdq": unpack(4, True), "vpunpckhqdq": unpack(8, True),
    "vpacksswb": pack(2, True), "vpackssdw": pack(4, True), "vpackuswb": pack(2, False), "vpackusdw": pack(4, False),
    "vpminsd": ew(4, min, True), "vpmaxsd": ew(4, max, True), "vpminud": ew(4, min),
    "vpminsw": ew(2, min, True), "vpmaxsw": ew(2, max, True), "vpminuw": ew(2, min), "vpmaxuw": ew(2, max),
    "vpminub": ew(1, min), "vpmaxub": ew(1, max), "vpsadbw": psadbw,
    "vpavgb": ew(1, lambda a, b: (a + b + 1) >> 1), "vpavgw": ew(2, lambda a, b: (a + b + 1) >> 1),
    "vandps": bitwise(lambda a, b: a & b), "vandpd": bitwise(lambda a, b: a & b),
    "vorps": bitwise(lambda a, b: a | b), "vorpd": bitwise(lambda a, b: a | b),
    "vxorps": bitwise(lambda a, b: a ^ b), "vxorpd": bitwise(lambda a, b: a ^ b),
    "vandnps": bitwise(lambda a, b: ~a & b), "vandnpd": bitwise(lambda a, b: ~a & b),
}
PACKS = {"vpacksswb", "vpackssdw", "vpackuswb", "vpackusdw"}
UNPACKS = {m for m in KIND if m.startswith("vpunpck")}

def ops():
    """(function, kind, len, shape, dst, src1, src2, asm). Shape r: three registers; m: SRC2 is the len/8 bytes at RBX.
    Every kind runs every width and both shapes here, not only the corpus's cells: the arm is one function of the kind
    and the length."""
    out = []
    for mn in KIND:
        for ln, (t, w), combos in ((512, W[512], [(18, 17, 19), (2, 1, 3), (2, 17, 3)]),
                                   (256, W[256], [(18, 17, 19)]), (128, W[128], [(18, 17, 19)])):
            for d, a, b in combos:
                out.append(("a_%s_%s_r_%d_%d_%d" % (mn, t, d, a, b), mn, ln, "r", d, a, b,
                            "%s %%%s%d, %%%s%d, %%%s%d" % (mn, w, b, w, a, w, d)))
        for ln in (512, 256, 128):
            t, w = W[ln]
            out.append(("a_%s_%s_m_18_17" % (mn, t), mn, ln, "m", 18, 17, None,
                        "%s (%%rbx), %%%s17, %%%s18" % (mn, w, w)))
    return out


OPS = ops()
# clang's encoding of every function, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "a_vpaddb_z_r_18_17_19": "62a17540fcd3",
    "a_vpaddb_z_r_2_1_3": "62f17548fcd3",
    "a_vpaddb_z_r_2_17_3": "62f17540fcd3",
    "a_vpaddb_y_r_18_17_19": "62a17520fcd3",
    "a_vpaddb_x_r_18_17_19": "62a17500fcd3",
    "a_vpaddb_z_m_18_17": "62e17540fc13",
    "a_vpaddb_y_m_18_17": "62e17520fc13",
    "a_vpaddb_x_m_18_17": "62e17500fc13",
    "a_vpaddw_z_r_18_17_19": "62a17540fdd3",
    "a_vpaddw_z_r_2_1_3": "62f17548fdd3",
    "a_vpaddw_z_r_2_17_3": "62f17540fdd3",
    "a_vpaddw_y_r_18_17_19": "62a17520fdd3",
    "a_vpaddw_x_r_18_17_19": "62a17500fdd3",
    "a_vpaddw_z_m_18_17": "62e17540fd13",
    "a_vpaddw_y_m_18_17": "62e17520fd13",
    "a_vpaddw_x_m_18_17": "62e17500fd13",
    "a_vpaddd_z_r_18_17_19": "62a17540fed3",
    "a_vpaddd_z_r_2_1_3": "62f17548fed3",
    "a_vpaddd_z_r_2_17_3": "62f17540fed3",
    "a_vpaddd_y_r_18_17_19": "62a17520fed3",
    "a_vpaddd_x_r_18_17_19": "62a17500fed3",
    "a_vpaddd_z_m_18_17": "62e17540fe13",
    "a_vpaddd_y_m_18_17": "62e17520fe13",
    "a_vpaddd_x_m_18_17": "62e17500fe13",
    "a_vpaddq_z_r_18_17_19": "62a1f540d4d3",
    "a_vpaddq_z_r_2_1_3": "62f1f548d4d3",
    "a_vpaddq_z_r_2_17_3": "62f1f540d4d3",
    "a_vpaddq_y_r_18_17_19": "62a1f520d4d3",
    "a_vpaddq_x_r_18_17_19": "62a1f500d4d3",
    "a_vpaddq_z_m_18_17": "62e1f540d413",
    "a_vpaddq_y_m_18_17": "62e1f520d413",
    "a_vpaddq_x_m_18_17": "62e1f500d413",
    "a_vpsubb_z_r_18_17_19": "62a17540f8d3",
    "a_vpsubb_z_r_2_1_3": "62f17548f8d3",
    "a_vpsubb_z_r_2_17_3": "62f17540f8d3",
    "a_vpsubb_y_r_18_17_19": "62a17520f8d3",
    "a_vpsubb_x_r_18_17_19": "62a17500f8d3",
    "a_vpsubb_z_m_18_17": "62e17540f813",
    "a_vpsubb_y_m_18_17": "62e17520f813",
    "a_vpsubb_x_m_18_17": "62e17500f813",
    "a_vpsubw_z_r_18_17_19": "62a17540f9d3",
    "a_vpsubw_z_r_2_1_3": "62f17548f9d3",
    "a_vpsubw_z_r_2_17_3": "62f17540f9d3",
    "a_vpsubw_y_r_18_17_19": "62a17520f9d3",
    "a_vpsubw_x_r_18_17_19": "62a17500f9d3",
    "a_vpsubw_z_m_18_17": "62e17540f913",
    "a_vpsubw_y_m_18_17": "62e17520f913",
    "a_vpsubw_x_m_18_17": "62e17500f913",
    "a_vpsubd_z_r_18_17_19": "62a17540fad3",
    "a_vpsubd_z_r_2_1_3": "62f17548fad3",
    "a_vpsubd_z_r_2_17_3": "62f17540fad3",
    "a_vpsubd_y_r_18_17_19": "62a17520fad3",
    "a_vpsubd_x_r_18_17_19": "62a17500fad3",
    "a_vpsubd_z_m_18_17": "62e17540fa13",
    "a_vpsubd_y_m_18_17": "62e17520fa13",
    "a_vpsubd_x_m_18_17": "62e17500fa13",
    "a_vpsubq_z_r_18_17_19": "62a1f540fbd3",
    "a_vpsubq_z_r_2_1_3": "62f1f548fbd3",
    "a_vpsubq_z_r_2_17_3": "62f1f540fbd3",
    "a_vpsubq_y_r_18_17_19": "62a1f520fbd3",
    "a_vpsubq_x_r_18_17_19": "62a1f500fbd3",
    "a_vpsubq_z_m_18_17": "62e1f540fb13",
    "a_vpsubq_y_m_18_17": "62e1f520fb13",
    "a_vpsubq_x_m_18_17": "62e1f500fb13",
    "a_vpaddsb_z_r_18_17_19": "62a17540ecd3",
    "a_vpaddsb_z_r_2_1_3": "62f17548ecd3",
    "a_vpaddsb_z_r_2_17_3": "62f17540ecd3",
    "a_vpaddsb_y_r_18_17_19": "62a17520ecd3",
    "a_vpaddsb_x_r_18_17_19": "62a17500ecd3",
    "a_vpaddsb_z_m_18_17": "62e17540ec13",
    "a_vpaddsb_y_m_18_17": "62e17520ec13",
    "a_vpaddsb_x_m_18_17": "62e17500ec13",
    "a_vpaddsw_z_r_18_17_19": "62a17540edd3",
    "a_vpaddsw_z_r_2_1_3": "62f17548edd3",
    "a_vpaddsw_z_r_2_17_3": "62f17540edd3",
    "a_vpaddsw_y_r_18_17_19": "62a17520edd3",
    "a_vpaddsw_x_r_18_17_19": "62a17500edd3",
    "a_vpaddsw_z_m_18_17": "62e17540ed13",
    "a_vpaddsw_y_m_18_17": "62e17520ed13",
    "a_vpaddsw_x_m_18_17": "62e17500ed13",
    "a_vpsubsb_z_r_18_17_19": "62a17540e8d3",
    "a_vpsubsb_z_r_2_1_3": "62f17548e8d3",
    "a_vpsubsb_z_r_2_17_3": "62f17540e8d3",
    "a_vpsubsb_y_r_18_17_19": "62a17520e8d3",
    "a_vpsubsb_x_r_18_17_19": "62a17500e8d3",
    "a_vpsubsb_z_m_18_17": "62e17540e813",
    "a_vpsubsb_y_m_18_17": "62e17520e813",
    "a_vpsubsb_x_m_18_17": "62e17500e813",
    "a_vpsubsw_z_r_18_17_19": "62a17540e9d3",
    "a_vpsubsw_z_r_2_1_3": "62f17548e9d3",
    "a_vpsubsw_z_r_2_17_3": "62f17540e9d3",
    "a_vpsubsw_y_r_18_17_19": "62a17520e9d3",
    "a_vpsubsw_x_r_18_17_19": "62a17500e9d3",
    "a_vpsubsw_z_m_18_17": "62e17540e913",
    "a_vpsubsw_y_m_18_17": "62e17520e913",
    "a_vpsubsw_x_m_18_17": "62e17500e913",
    "a_vpaddusb_z_r_18_17_19": "62a17540dcd3",
    "a_vpaddusb_z_r_2_1_3": "62f17548dcd3",
    "a_vpaddusb_z_r_2_17_3": "62f17540dcd3",
    "a_vpaddusb_y_r_18_17_19": "62a17520dcd3",
    "a_vpaddusb_x_r_18_17_19": "62a17500dcd3",
    "a_vpaddusb_z_m_18_17": "62e17540dc13",
    "a_vpaddusb_y_m_18_17": "62e17520dc13",
    "a_vpaddusb_x_m_18_17": "62e17500dc13",
    "a_vpaddusw_z_r_18_17_19": "62a17540ddd3",
    "a_vpaddusw_z_r_2_1_3": "62f17548ddd3",
    "a_vpaddusw_z_r_2_17_3": "62f17540ddd3",
    "a_vpaddusw_y_r_18_17_19": "62a17520ddd3",
    "a_vpaddusw_x_r_18_17_19": "62a17500ddd3",
    "a_vpaddusw_z_m_18_17": "62e17540dd13",
    "a_vpaddusw_y_m_18_17": "62e17520dd13",
    "a_vpaddusw_x_m_18_17": "62e17500dd13",
    "a_vpsubusb_z_r_18_17_19": "62a17540d8d3",
    "a_vpsubusb_z_r_2_1_3": "62f17548d8d3",
    "a_vpsubusb_z_r_2_17_3": "62f17540d8d3",
    "a_vpsubusb_y_r_18_17_19": "62a17520d8d3",
    "a_vpsubusb_x_r_18_17_19": "62a17500d8d3",
    "a_vpsubusb_z_m_18_17": "62e17540d813",
    "a_vpsubusb_y_m_18_17": "62e17520d813",
    "a_vpsubusb_x_m_18_17": "62e17500d813",
    "a_vpsubusw_z_r_18_17_19": "62a17540d9d3",
    "a_vpsubusw_z_r_2_1_3": "62f17548d9d3",
    "a_vpsubusw_z_r_2_17_3": "62f17540d9d3",
    "a_vpsubusw_y_r_18_17_19": "62a17520d9d3",
    "a_vpsubusw_x_r_18_17_19": "62a17500d9d3",
    "a_vpsubusw_z_m_18_17": "62e17540d913",
    "a_vpsubusw_y_m_18_17": "62e17520d913",
    "a_vpsubusw_x_m_18_17": "62e17500d913",
    "a_vpmullw_z_r_18_17_19": "62a17540d5d3",
    "a_vpmullw_z_r_2_1_3": "62f17548d5d3",
    "a_vpmullw_z_r_2_17_3": "62f17540d5d3",
    "a_vpmullw_y_r_18_17_19": "62a17520d5d3",
    "a_vpmullw_x_r_18_17_19": "62a17500d5d3",
    "a_vpmullw_z_m_18_17": "62e17540d513",
    "a_vpmullw_y_m_18_17": "62e17520d513",
    "a_vpmullw_x_m_18_17": "62e17500d513",
    "a_vpmulhw_z_r_18_17_19": "62a17540e5d3",
    "a_vpmulhw_z_r_2_1_3": "62f17548e5d3",
    "a_vpmulhw_z_r_2_17_3": "62f17540e5d3",
    "a_vpmulhw_y_r_18_17_19": "62a17520e5d3",
    "a_vpmulhw_x_r_18_17_19": "62a17500e5d3",
    "a_vpmulhw_z_m_18_17": "62e17540e513",
    "a_vpmulhw_y_m_18_17": "62e17520e513",
    "a_vpmulhw_x_m_18_17": "62e17500e513",
    "a_vpmulhuw_z_r_18_17_19": "62a17540e4d3",
    "a_vpmulhuw_z_r_2_1_3": "62f17548e4d3",
    "a_vpmulhuw_z_r_2_17_3": "62f17540e4d3",
    "a_vpmulhuw_y_r_18_17_19": "62a17520e4d3",
    "a_vpmulhuw_x_r_18_17_19": "62a17500e4d3",
    "a_vpmulhuw_z_m_18_17": "62e17540e413",
    "a_vpmulhuw_y_m_18_17": "62e17520e413",
    "a_vpmulhuw_x_m_18_17": "62e17500e413",
    "a_vpmulld_z_r_18_17_19": "62a2754040d3",
    "a_vpmulld_z_r_2_1_3": "62f2754840d3",
    "a_vpmulld_z_r_2_17_3": "62f2754040d3",
    "a_vpmulld_y_r_18_17_19": "62a2752040d3",
    "a_vpmulld_x_r_18_17_19": "62a2750040d3",
    "a_vpmulld_z_m_18_17": "62e275404013",
    "a_vpmulld_y_m_18_17": "62e275204013",
    "a_vpmulld_x_m_18_17": "62e275004013",
    "a_vpmulhrsw_z_r_18_17_19": "62a275400bd3",
    "a_vpmulhrsw_z_r_2_1_3": "62f275480bd3",
    "a_vpmulhrsw_z_r_2_17_3": "62f275400bd3",
    "a_vpmulhrsw_y_r_18_17_19": "62a275200bd3",
    "a_vpmulhrsw_x_r_18_17_19": "62a275000bd3",
    "a_vpmulhrsw_z_m_18_17": "62e275400b13",
    "a_vpmulhrsw_y_m_18_17": "62e275200b13",
    "a_vpmulhrsw_x_m_18_17": "62e275000b13",
    "a_vpmaddwd_z_r_18_17_19": "62a17540f5d3",
    "a_vpmaddwd_z_r_2_1_3": "62f17548f5d3",
    "a_vpmaddwd_z_r_2_17_3": "62f17540f5d3",
    "a_vpmaddwd_y_r_18_17_19": "62a17520f5d3",
    "a_vpmaddwd_x_r_18_17_19": "62a17500f5d3",
    "a_vpmaddwd_z_m_18_17": "62e17540f513",
    "a_vpmaddwd_y_m_18_17": "62e17520f513",
    "a_vpmaddwd_x_m_18_17": "62e17500f513",
    "a_vpmaddubsw_z_r_18_17_19": "62a2754004d3",
    "a_vpmaddubsw_z_r_2_1_3": "62f2754804d3",
    "a_vpmaddubsw_z_r_2_17_3": "62f2754004d3",
    "a_vpmaddubsw_y_r_18_17_19": "62a2752004d3",
    "a_vpmaddubsw_x_r_18_17_19": "62a2750004d3",
    "a_vpmaddubsw_z_m_18_17": "62e275400413",
    "a_vpmaddubsw_y_m_18_17": "62e275200413",
    "a_vpmaddubsw_x_m_18_17": "62e275000413",
    "a_vpshufb_z_r_18_17_19": "62a2754000d3",
    "a_vpshufb_z_r_2_1_3": "62f2754800d3",
    "a_vpshufb_z_r_2_17_3": "62f2754000d3",
    "a_vpshufb_y_r_18_17_19": "62a2752000d3",
    "a_vpshufb_x_r_18_17_19": "62a2750000d3",
    "a_vpshufb_z_m_18_17": "62e275400013",
    "a_vpshufb_y_m_18_17": "62e275200013",
    "a_vpshufb_x_m_18_17": "62e275000013",
    "a_vpunpcklbw_z_r_18_17_19": "62a1754060d3",
    "a_vpunpcklbw_z_r_2_1_3": "62f1754860d3",
    "a_vpunpcklbw_z_r_2_17_3": "62f1754060d3",
    "a_vpunpcklbw_y_r_18_17_19": "62a1752060d3",
    "a_vpunpcklbw_x_r_18_17_19": "62a1750060d3",
    "a_vpunpcklbw_z_m_18_17": "62e175406013",
    "a_vpunpcklbw_y_m_18_17": "62e175206013",
    "a_vpunpcklbw_x_m_18_17": "62e175006013",
    "a_vpunpcklwd_z_r_18_17_19": "62a1754061d3",
    "a_vpunpcklwd_z_r_2_1_3": "62f1754861d3",
    "a_vpunpcklwd_z_r_2_17_3": "62f1754061d3",
    "a_vpunpcklwd_y_r_18_17_19": "62a1752061d3",
    "a_vpunpcklwd_x_r_18_17_19": "62a1750061d3",
    "a_vpunpcklwd_z_m_18_17": "62e175406113",
    "a_vpunpcklwd_y_m_18_17": "62e175206113",
    "a_vpunpcklwd_x_m_18_17": "62e175006113",
    "a_vpunpckldq_z_r_18_17_19": "62a1754062d3",
    "a_vpunpckldq_z_r_2_1_3": "62f1754862d3",
    "a_vpunpckldq_z_r_2_17_3": "62f1754062d3",
    "a_vpunpckldq_y_r_18_17_19": "62a1752062d3",
    "a_vpunpckldq_x_r_18_17_19": "62a1750062d3",
    "a_vpunpckldq_z_m_18_17": "62e175406213",
    "a_vpunpckldq_y_m_18_17": "62e175206213",
    "a_vpunpckldq_x_m_18_17": "62e175006213",
    "a_vpunpcklqdq_z_r_18_17_19": "62a1f5406cd3",
    "a_vpunpcklqdq_z_r_2_1_3": "62f1f5486cd3",
    "a_vpunpcklqdq_z_r_2_17_3": "62f1f5406cd3",
    "a_vpunpcklqdq_y_r_18_17_19": "62a1f5206cd3",
    "a_vpunpcklqdq_x_r_18_17_19": "62a1f5006cd3",
    "a_vpunpcklqdq_z_m_18_17": "62e1f5406c13",
    "a_vpunpcklqdq_y_m_18_17": "62e1f5206c13",
    "a_vpunpcklqdq_x_m_18_17": "62e1f5006c13",
    "a_vpunpckhbw_z_r_18_17_19": "62a1754068d3",
    "a_vpunpckhbw_z_r_2_1_3": "62f1754868d3",
    "a_vpunpckhbw_z_r_2_17_3": "62f1754068d3",
    "a_vpunpckhbw_y_r_18_17_19": "62a1752068d3",
    "a_vpunpckhbw_x_r_18_17_19": "62a1750068d3",
    "a_vpunpckhbw_z_m_18_17": "62e175406813",
    "a_vpunpckhbw_y_m_18_17": "62e175206813",
    "a_vpunpckhbw_x_m_18_17": "62e175006813",
    "a_vpunpckhwd_z_r_18_17_19": "62a1754069d3",
    "a_vpunpckhwd_z_r_2_1_3": "62f1754869d3",
    "a_vpunpckhwd_z_r_2_17_3": "62f1754069d3",
    "a_vpunpckhwd_y_r_18_17_19": "62a1752069d3",
    "a_vpunpckhwd_x_r_18_17_19": "62a1750069d3",
    "a_vpunpckhwd_z_m_18_17": "62e175406913",
    "a_vpunpckhwd_y_m_18_17": "62e175206913",
    "a_vpunpckhwd_x_m_18_17": "62e175006913",
    "a_vpunpckhdq_z_r_18_17_19": "62a175406ad3",
    "a_vpunpckhdq_z_r_2_1_3": "62f175486ad3",
    "a_vpunpckhdq_z_r_2_17_3": "62f175406ad3",
    "a_vpunpckhdq_y_r_18_17_19": "62a175206ad3",
    "a_vpunpckhdq_x_r_18_17_19": "62a175006ad3",
    "a_vpunpckhdq_z_m_18_17": "62e175406a13",
    "a_vpunpckhdq_y_m_18_17": "62e175206a13",
    "a_vpunpckhdq_x_m_18_17": "62e175006a13",
    "a_vpunpckhqdq_z_r_18_17_19": "62a1f5406dd3",
    "a_vpunpckhqdq_z_r_2_1_3": "62f1f5486dd3",
    "a_vpunpckhqdq_z_r_2_17_3": "62f1f5406dd3",
    "a_vpunpckhqdq_y_r_18_17_19": "62a1f5206dd3",
    "a_vpunpckhqdq_x_r_18_17_19": "62a1f5006dd3",
    "a_vpunpckhqdq_z_m_18_17": "62e1f5406d13",
    "a_vpunpckhqdq_y_m_18_17": "62e1f5206d13",
    "a_vpunpckhqdq_x_m_18_17": "62e1f5006d13",
    "a_vpacksswb_z_r_18_17_19": "62a1754063d3",
    "a_vpacksswb_z_r_2_1_3": "62f1754863d3",
    "a_vpacksswb_z_r_2_17_3": "62f1754063d3",
    "a_vpacksswb_y_r_18_17_19": "62a1752063d3",
    "a_vpacksswb_x_r_18_17_19": "62a1750063d3",
    "a_vpacksswb_z_m_18_17": "62e175406313",
    "a_vpacksswb_y_m_18_17": "62e175206313",
    "a_vpacksswb_x_m_18_17": "62e175006313",
    "a_vpackssdw_z_r_18_17_19": "62a175406bd3",
    "a_vpackssdw_z_r_2_1_3": "62f175486bd3",
    "a_vpackssdw_z_r_2_17_3": "62f175406bd3",
    "a_vpackssdw_y_r_18_17_19": "62a175206bd3",
    "a_vpackssdw_x_r_18_17_19": "62a175006bd3",
    "a_vpackssdw_z_m_18_17": "62e175406b13",
    "a_vpackssdw_y_m_18_17": "62e175206b13",
    "a_vpackssdw_x_m_18_17": "62e175006b13",
    "a_vpackuswb_z_r_18_17_19": "62a1754067d3",
    "a_vpackuswb_z_r_2_1_3": "62f1754867d3",
    "a_vpackuswb_z_r_2_17_3": "62f1754067d3",
    "a_vpackuswb_y_r_18_17_19": "62a1752067d3",
    "a_vpackuswb_x_r_18_17_19": "62a1750067d3",
    "a_vpackuswb_z_m_18_17": "62e175406713",
    "a_vpackuswb_y_m_18_17": "62e175206713",
    "a_vpackuswb_x_m_18_17": "62e175006713",
    "a_vpackusdw_z_r_18_17_19": "62a275402bd3",
    "a_vpackusdw_z_r_2_1_3": "62f275482bd3",
    "a_vpackusdw_z_r_2_17_3": "62f275402bd3",
    "a_vpackusdw_y_r_18_17_19": "62a275202bd3",
    "a_vpackusdw_x_r_18_17_19": "62a275002bd3",
    "a_vpackusdw_z_m_18_17": "62e275402b13",
    "a_vpackusdw_y_m_18_17": "62e275202b13",
    "a_vpackusdw_x_m_18_17": "62e275002b13",
    "a_vpminsd_z_r_18_17_19": "62a2754039d3",
    "a_vpminsd_z_r_2_1_3": "62f2754839d3",
    "a_vpminsd_z_r_2_17_3": "62f2754039d3",
    "a_vpminsd_y_r_18_17_19": "62a2752039d3",
    "a_vpminsd_x_r_18_17_19": "62a2750039d3",
    "a_vpminsd_z_m_18_17": "62e275403913",
    "a_vpminsd_y_m_18_17": "62e275203913",
    "a_vpminsd_x_m_18_17": "62e275003913",
    "a_vpmaxsd_z_r_18_17_19": "62a275403dd3",
    "a_vpmaxsd_z_r_2_1_3": "62f275483dd3",
    "a_vpmaxsd_z_r_2_17_3": "62f275403dd3",
    "a_vpmaxsd_y_r_18_17_19": "62a275203dd3",
    "a_vpmaxsd_x_r_18_17_19": "62a275003dd3",
    "a_vpmaxsd_z_m_18_17": "62e275403d13",
    "a_vpmaxsd_y_m_18_17": "62e275203d13",
    "a_vpmaxsd_x_m_18_17": "62e275003d13",
    "a_vpminud_z_r_18_17_19": "62a275403bd3",
    "a_vpminud_z_r_2_1_3": "62f275483bd3",
    "a_vpminud_z_r_2_17_3": "62f275403bd3",
    "a_vpminud_y_r_18_17_19": "62a275203bd3",
    "a_vpminud_x_r_18_17_19": "62a275003bd3",
    "a_vpminud_z_m_18_17": "62e275403b13",
    "a_vpminud_y_m_18_17": "62e275203b13",
    "a_vpminud_x_m_18_17": "62e275003b13",
    "a_vpminsw_z_r_18_17_19": "62a17540ead3",
    "a_vpminsw_z_r_2_1_3": "62f17548ead3",
    "a_vpminsw_z_r_2_17_3": "62f17540ead3",
    "a_vpminsw_y_r_18_17_19": "62a17520ead3",
    "a_vpminsw_x_r_18_17_19": "62a17500ead3",
    "a_vpminsw_z_m_18_17": "62e17540ea13",
    "a_vpminsw_y_m_18_17": "62e17520ea13",
    "a_vpminsw_x_m_18_17": "62e17500ea13",
    "a_vpmaxsw_z_r_18_17_19": "62a17540eed3",
    "a_vpmaxsw_z_r_2_1_3": "62f17548eed3",
    "a_vpmaxsw_z_r_2_17_3": "62f17540eed3",
    "a_vpmaxsw_y_r_18_17_19": "62a17520eed3",
    "a_vpmaxsw_x_r_18_17_19": "62a17500eed3",
    "a_vpmaxsw_z_m_18_17": "62e17540ee13",
    "a_vpmaxsw_y_m_18_17": "62e17520ee13",
    "a_vpmaxsw_x_m_18_17": "62e17500ee13",
    "a_vpminuw_z_r_18_17_19": "62a275403ad3",
    "a_vpminuw_z_r_2_1_3": "62f275483ad3",
    "a_vpminuw_z_r_2_17_3": "62f275403ad3",
    "a_vpminuw_y_r_18_17_19": "62a275203ad3",
    "a_vpminuw_x_r_18_17_19": "62a275003ad3",
    "a_vpminuw_z_m_18_17": "62e275403a13",
    "a_vpminuw_y_m_18_17": "62e275203a13",
    "a_vpminuw_x_m_18_17": "62e275003a13",
    "a_vpmaxuw_z_r_18_17_19": "62a275403ed3",
    "a_vpmaxuw_z_r_2_1_3": "62f275483ed3",
    "a_vpmaxuw_z_r_2_17_3": "62f275403ed3",
    "a_vpmaxuw_y_r_18_17_19": "62a275203ed3",
    "a_vpmaxuw_x_r_18_17_19": "62a275003ed3",
    "a_vpmaxuw_z_m_18_17": "62e275403e13",
    "a_vpmaxuw_y_m_18_17": "62e275203e13",
    "a_vpmaxuw_x_m_18_17": "62e275003e13",
    "a_vpminub_z_r_18_17_19": "62a17540dad3",
    "a_vpminub_z_r_2_1_3": "62f17548dad3",
    "a_vpminub_z_r_2_17_3": "62f17540dad3",
    "a_vpminub_y_r_18_17_19": "62a17520dad3",
    "a_vpminub_x_r_18_17_19": "62a17500dad3",
    "a_vpminub_z_m_18_17": "62e17540da13",
    "a_vpminub_y_m_18_17": "62e17520da13",
    "a_vpminub_x_m_18_17": "62e17500da13",
    "a_vpmaxub_z_r_18_17_19": "62a17540ded3",
    "a_vpmaxub_z_r_2_1_3": "62f17548ded3",
    "a_vpmaxub_z_r_2_17_3": "62f17540ded3",
    "a_vpmaxub_y_r_18_17_19": "62a17520ded3",
    "a_vpmaxub_x_r_18_17_19": "62a17500ded3",
    "a_vpmaxub_z_m_18_17": "62e17540de13",
    "a_vpmaxub_y_m_18_17": "62e17520de13",
    "a_vpmaxub_x_m_18_17": "62e17500de13",
    "a_vpsadbw_z_r_18_17_19": "62a17540f6d3",
    "a_vpsadbw_z_r_2_1_3": "62f17548f6d3",
    "a_vpsadbw_z_r_2_17_3": "62f17540f6d3",
    "a_vpsadbw_y_r_18_17_19": "62a17520f6d3",
    "a_vpsadbw_x_r_18_17_19": "62a17500f6d3",
    "a_vpsadbw_z_m_18_17": "62e17540f613",
    "a_vpsadbw_y_m_18_17": "62e17520f613",
    "a_vpsadbw_x_m_18_17": "62e17500f613",
    "a_vpavgb_z_r_18_17_19": "62a17540e0d3",
    "a_vpavgb_z_r_2_1_3": "62f17548e0d3",
    "a_vpavgb_z_r_2_17_3": "62f17540e0d3",
    "a_vpavgb_y_r_18_17_19": "62a17520e0d3",
    "a_vpavgb_x_r_18_17_19": "62a17500e0d3",
    "a_vpavgb_z_m_18_17": "62e17540e013",
    "a_vpavgb_y_m_18_17": "62e17520e013",
    "a_vpavgb_x_m_18_17": "62e17500e013",
    "a_vpavgw_z_r_18_17_19": "62a17540e3d3",
    "a_vpavgw_z_r_2_1_3": "62f17548e3d3",
    "a_vpavgw_z_r_2_17_3": "62f17540e3d3",
    "a_vpavgw_y_r_18_17_19": "62a17520e3d3",
    "a_vpavgw_x_r_18_17_19": "62a17500e3d3",
    "a_vpavgw_z_m_18_17": "62e17540e313",
    "a_vpavgw_y_m_18_17": "62e17520e313",
    "a_vpavgw_x_m_18_17": "62e17500e313",
    "a_vandps_z_r_18_17_19": "62a1744054d3",
    "a_vandps_z_r_2_1_3": "62f1744854d3",
    "a_vandps_z_r_2_17_3": "62f1744054d3",
    "a_vandps_y_r_18_17_19": "62a1742054d3",
    "a_vandps_x_r_18_17_19": "62a1740054d3",
    "a_vandps_z_m_18_17": "62e174405413",
    "a_vandps_y_m_18_17": "62e174205413",
    "a_vandps_x_m_18_17": "62e174005413",
    "a_vandpd_z_r_18_17_19": "62a1f54054d3",
    "a_vandpd_z_r_2_1_3": "62f1f54854d3",
    "a_vandpd_z_r_2_17_3": "62f1f54054d3",
    "a_vandpd_y_r_18_17_19": "62a1f52054d3",
    "a_vandpd_x_r_18_17_19": "62a1f50054d3",
    "a_vandpd_z_m_18_17": "62e1f5405413",
    "a_vandpd_y_m_18_17": "62e1f5205413",
    "a_vandpd_x_m_18_17": "62e1f5005413",
    "a_vorps_z_r_18_17_19": "62a1744056d3",
    "a_vorps_z_r_2_1_3": "62f1744856d3",
    "a_vorps_z_r_2_17_3": "62f1744056d3",
    "a_vorps_y_r_18_17_19": "62a1742056d3",
    "a_vorps_x_r_18_17_19": "62a1740056d3",
    "a_vorps_z_m_18_17": "62e174405613",
    "a_vorps_y_m_18_17": "62e174205613",
    "a_vorps_x_m_18_17": "62e174005613",
    "a_vorpd_z_r_18_17_19": "62a1f54056d3",
    "a_vorpd_z_r_2_1_3": "62f1f54856d3",
    "a_vorpd_z_r_2_17_3": "62f1f54056d3",
    "a_vorpd_y_r_18_17_19": "62a1f52056d3",
    "a_vorpd_x_r_18_17_19": "62a1f50056d3",
    "a_vorpd_z_m_18_17": "62e1f5405613",
    "a_vorpd_y_m_18_17": "62e1f5205613",
    "a_vorpd_x_m_18_17": "62e1f5005613",
    "a_vxorps_z_r_18_17_19": "62a1744057d3",
    "a_vxorps_z_r_2_1_3": "62f1744857d3",
    "a_vxorps_z_r_2_17_3": "62f1744057d3",
    "a_vxorps_y_r_18_17_19": "62a1742057d3",
    "a_vxorps_x_r_18_17_19": "62a1740057d3",
    "a_vxorps_z_m_18_17": "62e174405713",
    "a_vxorps_y_m_18_17": "62e174205713",
    "a_vxorps_x_m_18_17": "62e174005713",
    "a_vxorpd_z_r_18_17_19": "62a1f54057d3",
    "a_vxorpd_z_r_2_1_3": "62f1f54857d3",
    "a_vxorpd_z_r_2_17_3": "62f1f54057d3",
    "a_vxorpd_y_r_18_17_19": "62a1f52057d3",
    "a_vxorpd_x_r_18_17_19": "62a1f50057d3",
    "a_vxorpd_z_m_18_17": "62e1f5405713",
    "a_vxorpd_y_m_18_17": "62e1f5205713",
    "a_vxorpd_x_m_18_17": "62e1f5005713",
    "a_vandnps_z_r_18_17_19": "62a1744055d3",
    "a_vandnps_z_r_2_1_3": "62f1744855d3",
    "a_vandnps_z_r_2_17_3": "62f1744055d3",
    "a_vandnps_y_r_18_17_19": "62a1742055d3",
    "a_vandnps_x_r_18_17_19": "62a1740055d3",
    "a_vandnps_z_m_18_17": "62e174405513",
    "a_vandnps_y_m_18_17": "62e174205513",
    "a_vandnps_x_m_18_17": "62e174005513",
    "a_vandnpd_z_r_18_17_19": "62a1f54055d3",
    "a_vandnpd_z_r_2_1_3": "62f1f54855d3",
    "a_vandnpd_z_r_2_17_3": "62f1f54055d3",
    "a_vandnpd_y_r_18_17_19": "62a1f52055d3",
    "a_vandnpd_x_r_18_17_19": "62a1f50055d3",
    "a_vandnpd_z_m_18_17": "62e1f5405513",
    "a_vandnpd_y_m_18_17": "62e1f5205513",
    "a_vandnpd_x_m_18_17": "62e1f5005513",
}


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, mn, ln, shape, d, a, s, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off
    src1 = bytes(regs[a - 16 if (defect == "alias-v" and a >= 16) else a][:nb])
    if shape == "r":
        src2 = bytes(regs[s][:nb])
    elif defect == "mem512-32" and ln == 512:
        src2 = bytes(buf[addr:addr + 32]) * 2
    else:
        src2 = bytes(buf[addr:addr + nb])
    f = KIND[mn]
    if defect == "lanes-whole" and (mn in PACKS or mn in UNPACKS):
        z = whole(mn, src1, src2)
    elif defect == "pshufb-whole" and mn == "vpshufb":
        z = bytes(0 if c & 0x80 else src1[c & (nb - 1) & 0x3f] for c in src2)
    else:
        z = b"".join(f(src1[i:i + 16], src2[i:i + 16]) for i in range(0, nb, 16))
    if defect == "z-low256" and ln == 512:
        z = z[:32] + bytes(regs[d][32:64])
    upper = bytes(regs[d][nb:64]) if defect == "keep-upper" else bytes(64 - nb)
    regs[d][:] = z + upper
    return regs, bytearray(buf)


def whole(mn, x, y):
    """wrong rule (e): a pack or unpack computed across the whole vector as ONE lane."""
    if mn in UNPACKS:
        k = {"bw": 1, "wd": 2, "dq": 4, "qdq": 8}[mn[len("vpunpckl"):]]
        h = len(x) // 2
        lo = 0 if "unpckl" in mn else h
        a, b = el(x[lo:lo + h], k), el(y[lo:lo + h], k)
        return pk([v for p in zip(a, b) for v in p], k)
    k = 2 if mn.endswith("wb") else 4
    lo, hi = S(k // 2) if mn.startswith("vpackss") else U(k // 2)
    return pk([sat(v, lo, hi) for v in el(x, k, True) + el(y, k, True)], k // 2)


WRONG = [
    ("(a) the EVEX.512 form leaving lanes 3:2 unwritten (VEX.256's function, no lane reuse)", "z-low256"),
    ("(b) EVEX.128/256 preserving bits 511:len (the legacy rule)", "keep-upper"),
    ("(c) src1 in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(d) the EVEX.512 memory form reading 32 bytes, reused for lanes 3:2", "mem512-32"),
    ("(e) packs and unpacks computed across the whole vector, not per 128-bit lane", "lanes-whole"),
    ("(f) vpshufb indexing the whole vector with six index bits (VPERMB's rule)", "pshufb-whole"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT."""
    ROWS.clear()
    rnd = random.Random(4851)
    for op in OPS:
        offs = [("s0", 0)] if op[3] == "r" else [("a0", 0), ("mis", 64 + 8)]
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
    out = ["/* hwprobe/evexa_ops.S — D485 set AV: class A's family A1 in set AT's frame (evexmov_probe.c): ZMM1-3 and",
           "   ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED by",
           "   `mk_evexa_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
           "   unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexa_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            o = o[:64 * 4] + bytes([o[64 * 4] ^ 1]) + o[64 * 4 + 1:]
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
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[7]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    lines = ["BYTES = {"]
    lines += ['    "%s": "%s",' % (op[0], got[op[7]]) for op in OPS]
    return "\n".join(lines + ["}", ""])


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(KIND) == 56, "the textbook has the 56 A1 kinds (%d)" % len(KIND))
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if got[op[7]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    say(all(b.startswith("62") for b in BYTES.values()), "every encoding is EVEX (62)")
    build()
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][2] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(wr and len(seen) == len(wr), "every register write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    # ⭐ textbook spot checks against the SDM's worked values (typed here ONLY as controls on the textbook's own
    # arithmetic, never as row expectations)
    tb = [
        ("vpmulhrsw 0x4000*0x4000", KIND["vpmulhrsw"](pk([0x4000] * 8, 2), pk([0x4000] * 8, 2))[:2], pk([0x2000], 2)),
        ("vpmulhrsw -32768*-32768 wraps", KIND["vpmulhrsw"](pk([-32768] * 8, 2), pk([-32768] * 8, 2))[:2], pk([-32768], 2)),
        ("vpmaddubsw 255*127*2 saturates", KIND["vpmaddubsw"](bytes([255] * 16), bytes([127] * 16))[:2], pk([32767], 2)),
        ("vpmaddubsw src1 unsigned, src2 signed", KIND["vpmaddubsw"](bytes([2, 0] * 8), bytes([0xff, 0] * 8))[:2], pk([-2], 2)),
        ("vpackuswb clamps -1 to 0 and 300 to 255", KIND["vpackuswb"](pk([-1, 300, 0, 0, 0, 0, 0, 0], 2), bytes(16))[:2], bytes([0, 255])),
        ("vpshufb high bit zeroes", KIND["vpshufb"](bytes(range(16)), bytes([0x80, 0x0f] + [0] * 14))[:2], bytes([0, 15])),
        ("vpsadbw sums |a-b| into the low word", KIND["vpsadbw"](bytes([10] * 16), bytes([3] * 16))[:8], (56).to_bytes(8, "little")),
        ("vpunpcklbw interleaves SRC1 first", KIND["vpunpcklbw"](bytes(range(16)), bytes(range(16, 32)))[:4], bytes([0, 16, 1, 17])),
        ("vpmaddwd 0x8000*0x8000*2 wraps to 0x80000000", KIND["vpmaddwd"](pk([-32768] * 8, 2), pk([-32768] * 8, 2))[:4], pk([0x80000000], 4)),
        ("vandnps is (NOT src1) AND src2", KIND["vandnps"](bytes([0xf0] * 16), bytes([0xff] * 16))[:1], bytes([0x0f])),
    ]
    for what, got_, want in tb:
        say(got_ == want, "textbook: %s" % what)
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    try:
        committed = open(os.path.join(HERE, "evexa_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexa_ops.S equals `--asm`")
    print("✅ mk_evexa_rows selftest" if ok else "⛔ mk_evexa_rows selftest FAILED")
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
            print("%-34s %s" % (op[0], op[7]))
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
