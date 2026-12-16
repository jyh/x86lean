#!/usr/bin/env python3
"""hwprobe/mk_evexb_rows.py — D484 set AU: the rest of class B — the EVEX logic ops (VPXORD/Q, VPORD/Q, VPANDD/Q,
VPANDND/Q), VINSERTI32X4, VEXTRACTI32X4 and VBROADCASTI32X4 — at the widths the corpus uses, at registers 0-15 and
16-31, refereed by SILICON alone (x86isa refuses all 60 encodings D484 P1 read). Set AT's probe (`evexmov_probe.c`, its
rows header renamed) runs these rows: the same frame (ZMM1-3 and ZMM17-19 seeded with 512 random bits and read back
whole, RBX into a 4096-byte buffer of set AL's byte function, a store's bytes read from the whole buffer).

Every row is derived by `step`, a TEXTBOOK of D484 §2's rule over byte arrays, independently of the Lean one: a logic op
is bytewise over len/8 bytes (`andn` is (NOT src1) AND src2); an insert copies src1 and replaces lane imm8[0] (EVEX.256)
or imm8[1:0] (EVEX.512) by the 16-byte source; an extract takes that lane of the source into an EVEX.128 destination or
16 bytes of memory; a broadcast repeats 16 bytes of memory len/128 times; every register write zeroes bits 511:len. No
form here has an alignment rule, so memory rows run at two aligned addresses and at 0x48 past a 64-byte boundary, all
RUN rows. The arms are D484 P2's six wrong rules; each must disagree on at least one named row.

Usage: mk_evexb_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
LOGIC = {"vpxord": "xor", "vpxorq": "xor", "vpord": "or", "vporq": "or", "vpandd": "and", "vpandq": "and",
         "vpandnd": "andn", "vpandnq": "andn"}
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
PLANT_ROW = "b_vpxord_z_r_18_17_19_s0"


def ops():
    """(function, family, mnemonic, len, shape, dst, src1, src, imm, asm). Shape r: registers; m: the memory form (a
    load for logic/insert/broadcast, a store for an extract)."""
    out = []
    for mn, _f in LOGIC.items():
        full = mn.endswith("d")
        for ln in (128, 256, 512):
            t, w = W[ln]
            combos = [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 19)] if full else [(18, 17, 19)]
            for d, a, b in combos:
                out.append(("b_%s_%s_r_%d_%d_%d" % (mn, t, d, a, b), "logic", mn, ln, "r", d, a, b, None,
                            "%s %%%s%d, %%%s%d, %%%s%d" % (mn, w, b, w, a, w, d)))
        for ln in ((256, 512) if full else (512,)):
            t, w = W[ln]
            for d, a in ([(2, 1), (18, 17)] if full else [(18, 17)]):
                out.append(("b_%s_%s_m_%d_%d" % (mn, t, d, a), "logic", mn, ln, "m", d, a, None, None,
                            "%s (%%rbx), %%%s%d, %%%s%d" % (mn, w, a, w, d)))
    for ln in (256, 512):
        t, w = W[ln]
        imms = (0, 1) if ln == 256 else (0, 1, 2, 3)
        for i in imms:
            for d, a, b in [(2, 1, 3), (18, 17, 19)]:
                out.append(("b_vinserti32x4_%s_r_%d_%d_%d_i%d" % (t, d, a, b, i), "ins", "vinserti32x4", ln, "r", d, a, b,
                            i, "vinserti32x4 $%d, %%xmm%d, %%%s%d, %%%s%d" % (i, b, w, a, w, d)))
            for d, a in [(2, 1), (18, 17)]:
                out.append(("b_vinserti32x4_%s_m_%d_%d_i%d" % (t, d, a, i), "ins", "vinserti32x4", ln, "m", d, a, None, i,
                            "vinserti32x4 $%d, (%%rbx), %%%s%d, %%%s%d" % (i, w, a, w, d)))
            for d, s in [(2, 1), (18, 17)]:
                out.append(("b_vextracti32x4_%s_r_%d_%d_i%d" % (t, d, s, i), "ext", "vextracti32x4", ln, "r", d, None, s,
                            i, "vextracti32x4 $%d, %%%s%d, %%xmm%d" % (i, w, s, d)))
            for s in (1, 17):
                out.append(("b_vextracti32x4_%s_m_%d_i%d" % (t, s, i), "ext", "vextracti32x4", ln, "m", None, None, s, i,
                            "vextracti32x4 $%d, %%%s%d, (%%rbx)" % (i, w, s)))
        for d in (2, 18):
            out.append(("b_vbroadcasti32x4_%s_m_%d" % (t, d), "bcast", "vbroadcasti32x4", ln, "m", d, None, None, None,
                        "vbroadcasti32x4 (%%rbx), %%%s%d" % (w, d)))
    # an EVEX.512 insert/extract whose imm8 has bits above 1:0 set: only imm8[1:0] selects the lane
    out.append(("b_vinserti32x4_z_r_18_17_19_ife", "ins", "vinserti32x4", 512, "r", 18, 17, 19, 0xfe,
                "vinserti32x4 $0xfe, %xmm19, %zmm17, %zmm18"))
    out.append(("b_vextracti32x4_z_r_18_17_ife", "ext", "vextracti32x4", 512, "r", 18, None, 17, 0xfe,
                "vextracti32x4 $0xfe, %zmm17, %xmm18"))
    # ⭐ D530 (row 229 (b)): the logic ops' memory form at EVERY length the arm takes, both kinds. Until D530 the q kinds
    # ran it at EVEX.512 only and the d kinds at .256 and .512, and #257's encoding sweep found glibc running vpxorq m256 (52)
    # with no probe function behind it. APPENDED LAST, so every earlier row keeps its seeds (`build` draws one stream in
    # this order) and its silicon reading stands.
    for mn, _f in LOGIC.items():
        full = mn.endswith("d")
        for ln in ((128,) if full else (128, 256)):
            t, w = W[ln]
            for d, a in ([(2, 1), (18, 17)] if full else [(18, 17)]):
                out.append(("b_%s_%s_m_%d_%d" % (mn, t, d, a), "logic", mn, ln, "m", d, a, None, None,
                            "%s (%%rbx), %%%s%d, %%%s%d" % (mn, w, a, w, d)))
    return out


OPS = ops()
BYTES = {
    "b_vpxord_x_r_2_1_3": "62f17508efd3",
    "b_vpxord_x_r_18_17_19": "62a17500efd3",
    "b_vpxord_x_r_2_17_3": "62f17500efd3",
    "b_vpxord_x_r_18_1_19": "62a17508efd3",
    "b_vpxord_y_r_2_1_3": "62f17528efd3",
    "b_vpxord_y_r_18_17_19": "62a17520efd3",
    "b_vpxord_y_r_2_17_3": "62f17520efd3",
    "b_vpxord_y_r_18_1_19": "62a17528efd3",
    "b_vpxord_z_r_2_1_3": "62f17548efd3",
    "b_vpxord_z_r_18_17_19": "62a17540efd3",
    "b_vpxord_z_r_2_17_3": "62f17540efd3",
    "b_vpxord_z_r_18_1_19": "62a17548efd3",
    "b_vpxord_y_m_2_1": "62f17528ef13",
    "b_vpxord_y_m_18_17": "62e17520ef13",
    "b_vpxord_z_m_2_1": "62f17548ef13",
    "b_vpxord_z_m_18_17": "62e17540ef13",
    "b_vpxorq_x_r_18_17_19": "62a1f500efd3",
    "b_vpxorq_y_r_18_17_19": "62a1f520efd3",
    "b_vpxorq_z_r_18_17_19": "62a1f540efd3",
    "b_vpxorq_z_m_18_17": "62e1f540ef13",
    "b_vpord_x_r_2_1_3": "62f17508ebd3",
    "b_vpord_x_r_18_17_19": "62a17500ebd3",
    "b_vpord_x_r_2_17_3": "62f17500ebd3",
    "b_vpord_x_r_18_1_19": "62a17508ebd3",
    "b_vpord_y_r_2_1_3": "62f17528ebd3",
    "b_vpord_y_r_18_17_19": "62a17520ebd3",
    "b_vpord_y_r_2_17_3": "62f17520ebd3",
    "b_vpord_y_r_18_1_19": "62a17528ebd3",
    "b_vpord_z_r_2_1_3": "62f17548ebd3",
    "b_vpord_z_r_18_17_19": "62a17540ebd3",
    "b_vpord_z_r_2_17_3": "62f17540ebd3",
    "b_vpord_z_r_18_1_19": "62a17548ebd3",
    "b_vpord_y_m_2_1": "62f17528eb13",
    "b_vpord_y_m_18_17": "62e17520eb13",
    "b_vpord_z_m_2_1": "62f17548eb13",
    "b_vpord_z_m_18_17": "62e17540eb13",
    "b_vporq_x_r_18_17_19": "62a1f500ebd3",
    "b_vporq_y_r_18_17_19": "62a1f520ebd3",
    "b_vporq_z_r_18_17_19": "62a1f540ebd3",
    "b_vporq_z_m_18_17": "62e1f540eb13",
    "b_vpandd_x_r_2_1_3": "62f17508dbd3",
    "b_vpandd_x_r_18_17_19": "62a17500dbd3",
    "b_vpandd_x_r_2_17_3": "62f17500dbd3",
    "b_vpandd_x_r_18_1_19": "62a17508dbd3",
    "b_vpandd_y_r_2_1_3": "62f17528dbd3",
    "b_vpandd_y_r_18_17_19": "62a17520dbd3",
    "b_vpandd_y_r_2_17_3": "62f17520dbd3",
    "b_vpandd_y_r_18_1_19": "62a17528dbd3",
    "b_vpandd_z_r_2_1_3": "62f17548dbd3",
    "b_vpandd_z_r_18_17_19": "62a17540dbd3",
    "b_vpandd_z_r_2_17_3": "62f17540dbd3",
    "b_vpandd_z_r_18_1_19": "62a17548dbd3",
    "b_vpandd_y_m_2_1": "62f17528db13",
    "b_vpandd_y_m_18_17": "62e17520db13",
    "b_vpandd_z_m_2_1": "62f17548db13",
    "b_vpandd_z_m_18_17": "62e17540db13",
    "b_vpandq_x_r_18_17_19": "62a1f500dbd3",
    "b_vpandq_y_r_18_17_19": "62a1f520dbd3",
    "b_vpandq_z_r_18_17_19": "62a1f540dbd3",
    "b_vpandq_z_m_18_17": "62e1f540db13",
    "b_vpandnd_x_r_2_1_3": "62f17508dfd3",
    "b_vpandnd_x_r_18_17_19": "62a17500dfd3",
    "b_vpandnd_x_r_2_17_3": "62f17500dfd3",
    "b_vpandnd_x_r_18_1_19": "62a17508dfd3",
    "b_vpandnd_y_r_2_1_3": "62f17528dfd3",
    "b_vpandnd_y_r_18_17_19": "62a17520dfd3",
    "b_vpandnd_y_r_2_17_3": "62f17520dfd3",
    "b_vpandnd_y_r_18_1_19": "62a17528dfd3",
    "b_vpandnd_z_r_2_1_3": "62f17548dfd3",
    "b_vpandnd_z_r_18_17_19": "62a17540dfd3",
    "b_vpandnd_z_r_2_17_3": "62f17540dfd3",
    "b_vpandnd_z_r_18_1_19": "62a17548dfd3",
    "b_vpandnd_y_m_2_1": "62f17528df13",
    "b_vpandnd_y_m_18_17": "62e17520df13",
    "b_vpandnd_z_m_2_1": "62f17548df13",
    "b_vpandnd_z_m_18_17": "62e17540df13",
    "b_vpandnq_x_r_18_17_19": "62a1f500dfd3",
    "b_vpandnq_y_r_18_17_19": "62a1f520dfd3",
    "b_vpandnq_z_r_18_17_19": "62a1f540dfd3",
    "b_vpandnq_z_m_18_17": "62e1f540df13",
    "b_vinserti32x4_y_r_2_1_3_i0": "62f3752838d300",
    "b_vinserti32x4_y_r_18_17_19_i0": "62a3752038d300",
    "b_vinserti32x4_y_m_2_1_i0": "62f37528381300",
    "b_vinserti32x4_y_m_18_17_i0": "62e37520381300",
    "b_vextracti32x4_y_r_2_1_i0": "62f37d2839ca00",
    "b_vextracti32x4_y_r_18_17_i0": "62a37d2839ca00",
    "b_vextracti32x4_y_m_1_i0": "62f37d28390b00",
    "b_vextracti32x4_y_m_17_i0": "62e37d28390b00",
    "b_vinserti32x4_y_r_2_1_3_i1": "62f3752838d301",
    "b_vinserti32x4_y_r_18_17_19_i1": "62a3752038d301",
    "b_vinserti32x4_y_m_2_1_i1": "62f37528381301",
    "b_vinserti32x4_y_m_18_17_i1": "62e37520381301",
    "b_vextracti32x4_y_r_2_1_i1": "62f37d2839ca01",
    "b_vextracti32x4_y_r_18_17_i1": "62a37d2839ca01",
    "b_vextracti32x4_y_m_1_i1": "62f37d28390b01",
    "b_vextracti32x4_y_m_17_i1": "62e37d28390b01",
    "b_vbroadcasti32x4_y_m_2": "62f27d285a13",
    "b_vbroadcasti32x4_y_m_18": "62e27d285a13",
    "b_vinserti32x4_z_r_2_1_3_i0": "62f3754838d300",
    "b_vinserti32x4_z_r_18_17_19_i0": "62a3754038d300",
    "b_vinserti32x4_z_m_2_1_i0": "62f37548381300",
    "b_vinserti32x4_z_m_18_17_i0": "62e37540381300",
    "b_vextracti32x4_z_r_2_1_i0": "62f37d4839ca00",
    "b_vextracti32x4_z_r_18_17_i0": "62a37d4839ca00",
    "b_vextracti32x4_z_m_1_i0": "62f37d48390b00",
    "b_vextracti32x4_z_m_17_i0": "62e37d48390b00",
    "b_vinserti32x4_z_r_2_1_3_i1": "62f3754838d301",
    "b_vinserti32x4_z_r_18_17_19_i1": "62a3754038d301",
    "b_vinserti32x4_z_m_2_1_i1": "62f37548381301",
    "b_vinserti32x4_z_m_18_17_i1": "62e37540381301",
    "b_vextracti32x4_z_r_2_1_i1": "62f37d4839ca01",
    "b_vextracti32x4_z_r_18_17_i1": "62a37d4839ca01",
    "b_vextracti32x4_z_m_1_i1": "62f37d48390b01",
    "b_vextracti32x4_z_m_17_i1": "62e37d48390b01",
    "b_vinserti32x4_z_r_2_1_3_i2": "62f3754838d302",
    "b_vinserti32x4_z_r_18_17_19_i2": "62a3754038d302",
    "b_vinserti32x4_z_m_2_1_i2": "62f37548381302",
    "b_vinserti32x4_z_m_18_17_i2": "62e37540381302",
    "b_vextracti32x4_z_r_2_1_i2": "62f37d4839ca02",
    "b_vextracti32x4_z_r_18_17_i2": "62a37d4839ca02",
    "b_vextracti32x4_z_m_1_i2": "62f37d48390b02",
    "b_vextracti32x4_z_m_17_i2": "62e37d48390b02",
    "b_vinserti32x4_z_r_2_1_3_i3": "62f3754838d303",
    "b_vinserti32x4_z_r_18_17_19_i3": "62a3754038d303",
    "b_vinserti32x4_z_m_2_1_i3": "62f37548381303",
    "b_vinserti32x4_z_m_18_17_i3": "62e37540381303",
    "b_vextracti32x4_z_r_2_1_i3": "62f37d4839ca03",
    "b_vextracti32x4_z_r_18_17_i3": "62a37d4839ca03",
    "b_vextracti32x4_z_m_1_i3": "62f37d48390b03",
    "b_vextracti32x4_z_m_17_i3": "62e37d48390b03",
    "b_vbroadcasti32x4_z_m_2": "62f27d485a13",
    "b_vbroadcasti32x4_z_m_18": "62e27d485a13",
    "b_vinserti32x4_z_r_18_17_19_ife": "62a3754038d3fe",
    "b_vextracti32x4_z_r_18_17_ife": "62a37d4839cafe",
    "b_vpxord_x_m_2_1": "62f17508ef13",
    "b_vpxord_x_m_18_17": "62e17500ef13",
    "b_vpxorq_x_m_18_17": "62e1f500ef13",
    "b_vpxorq_y_m_18_17": "62e1f520ef13",
    "b_vpord_x_m_2_1": "62f17508eb13",
    "b_vpord_x_m_18_17": "62e17500eb13",
    "b_vporq_x_m_18_17": "62e1f500eb13",
    "b_vporq_y_m_18_17": "62e1f520eb13",
    "b_vpandd_x_m_2_1": "62f17508db13",
    "b_vpandd_x_m_18_17": "62e17500db13",
    "b_vpandq_x_m_18_17": "62e1f500db13",
    "b_vpandq_y_m_18_17": "62e1f520db13",
    "b_vpandnd_x_m_2_1": "62f17508df13",
    "b_vpandnd_x_m_18_17": "62e17500df13",
    "b_vpandnq_x_m_18_17": "62e1f500df13",
    "b_vpandnq_y_m_18_17": "62e1f520df13",
}


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK. Returns (regs', buf'); nothing here faults."""
    _fn, fam, mn, ln, shape, d, a, s, imm, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    buf = bytearray(buf)
    addr = MID + off
    rd = lambda r: regs[r - 16 if (defect == "alias-v" and r >= 16 and r == a) else r]

    def write(r, ln2, v):
        n2 = ln2 // 8
        regs[r][:] = bytes(v[:n2]) + bytes(64 - n2)

    if fam == "logic":
        x = bytes(rd(a)[:nb])
        y = bytes(regs[s][:nb]) if shape == "r" else bytes(buf[addr:addr + nb])
        k = LOGIC[mn]
        if k == "andn":
            z = bytes((~p & q) & 0xff for p, q in zip(x, y)) if defect != "andn-src2" else \
                bytes((p & ~q) & 0xff for p, q in zip(x, y))
        else:
            z = bytes((p ^ q) if k == "xor" else (p | q) if k == "or" else (p & q) for p, q in zip(x, y))
        if defect == "logic512-low256" and ln == 512:
            z = z[:32] + bytes(regs[d][32:64])
        write(d, ln, z)
    elif fam == "ins":
        v = bytearray(rd(a)[:nb])
        lane = imm & (1 if (ln == 256 or defect == "ins512-imm0") else 3)
        src = bytes(regs[s][:16]) if shape == "r" else bytes(buf[addr:addr + 16])
        v[16 * lane:16 * lane + 16] = src
        write(d, ln, v)
    elif fam == "ext":
        lane = imm & (1 if (ln == 256 or defect == "ext512-imm0") else 3)
        x = bytes(regs[s][16 * lane:16 * lane + 16])
        if shape == "r":
            write(d, 128, x)
        else:
            buf[addr:addr + 16] = x
    else:
        m = bytes(buf[addr:addr + 16])
        v = m * (ln // 128)
        if defect == "bcast512-half" and ln == 512:
            v = m * 2 + bytes(32)
        write(d, ln, v)
    return regs, buf


WRONG = [
    ("(a) the EVEX.512 insert lane from imm8[0] only (VEX.256's index)", "ins512-imm0"),
    ("(b) the EVEX.512 extract lane from imm8[0] only", "ext512-imm0"),
    ("(c) the EVEX.512 broadcast filling bits 255:0 only", "bcast512-half"),
    ("(d) the EVEX.512 logic op leaving lanes 3:2 unwritten (VEX.256's function)", "logic512-low256"),
    ("(e) andn complementing src2 instead of src1", "andn-src2"),
    ("(f) src1 in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-v"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT."""
    ROWS.clear()
    rnd = random.Random(4841)
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[4] == "r" else [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, step(op, seeds, REF, off)))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, want in ROWS:
        got = step(op, seeds, REF, off, defect)
        if got[0] != want[0] or got[1] != want[1]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexb_ops.S — D484 set AU: the rest of class B in set AT's frame (evexmov_probe.c): ZMM1-3 and",
           "   ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED by",
           "   `mk_evexb_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
           "   unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[9], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexb_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            o = o[:64] + bytes([o[64] ^ 1]) + o[65:]
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = 0, 0, bytes(64)
        if op[1] == "ext" and op[4] == "m":
            woff, wlen = MID + off, 16
            wb = bytes(want[1][woff:woff + 16]) + bytes(48)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(o), woff, wlen, A.q(wb)))
    out.append("};")
    out.append("static const struct zop ZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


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
    bad = [op[0] for op in OPS if got[op[9]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    mns = {o[2] for o in OPS}
    say(mns == set(LOGIC) | {"vinserti32x4", "vextracti32x4", "vbroadcasti32x4"},
        "the eleven mnemonics each have functions (%d)" % len(mns))
    build()
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if (r[1][1] == "ext" and r[1][4] == "r") or (r[1][1] != "ext" and r[1][3] < 512)]
    nb = lambda r: 16 if r[1][1] == "ext" else r[1][3] // 8
    seen = [r for r in wr if not any(r[5][0][r[1][5]][nb(r):]) and any(r[3][r[1][5]][nb(r):])]
    say(wr and len(seen) == len(wr), "every register write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    try:
        committed = open(os.path.join(HERE, "evexb_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexb_ops.S equals `--asm`")
    print("✅ mk_evexb_rows selftest" if ok else "⛔ mk_evexb_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-34s %s" % (op[0], op[9]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-78s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
