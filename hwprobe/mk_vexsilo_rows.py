#!/usr/bin/env python3
"""hwprobe/mk_vexsilo_rows.py — D415: VEX.128 `vpinsr{b,w,d,q}` and `vpextr{b,w,d,q}` between an XMM register and a GPR
or memory, the rows the x86-64 referee runs, with expectations DERIVED HERE.

The forms (x86isa refuses every register form, D415 P1; its catalogue names no function at any of them), all VEX.128
(VEX.L = 1 is #UD for these, and VPEXTR*'s VEX.vvvv must be 1111b):
  ins    `vpinsrX $i, %eax, %xmm2, %xmm3`  (vpinsrq: %rax)    XMM3 := XMM2 with lane SEL replaced by the GPR's low w bits
  insm   `vpinsrX $i, (%rbx), %xmm2, %xmm3`                    the same with the w/8 bytes at mem[off]
  ext    `vpextrX $i, %xmm1, %eax` (vpextrq: %rax)             RAX := lane SEL of XMM1, zero-extended to 64
  ext3   vpextrw's 0F 3A 15 REGISTER encoding, by `.byte`        (assemblers choose 0F C5 for `vpextrw $i, %xmm1, %eax`)
  extm   `vpextrX $i, %xmm1, (%rbx)`                           the w/8 bytes at mem[off] := lane SEL of XMM1
A fifteenth probe path: `vexsilo_ops.S`, `vexsilo_probe.c` (D371's `vexsilf_probe.c` with its header renamed: the same
registers, the same EXPECTED buffer), and this file. One 64-byte buffer per row, RBX = &mem[off], and every memory case
runs twice: at offset 0 and at an odd offset.

Every expected value comes from a stated rule (SDM Vol. 2B, the PINSRB/PINSRD/PINSRQ, PINSRW, PEXTRB/PEXTRD/PEXTRQ and
PEXTRW pages, their VEX rows), never from ACL2 x86isa and never from x86lean, and is derived TWICE: the rule slices
integers, the textbook moves byte lists.

THE RULES (`rule`). w = 8, 16, 32 or 64; SEL = imm8 mod (128 / w) (imm8[3:0], [2:0], [1:0], [0]); Y1, Y2, Y3 = YMM1, 2, 3;
R = RAX; M = the w/8 bytes at mem[off:]:
  ins/insm   YMM3[127:0] := Y2[127:0] with bits SEL*w+w-1 : SEL*w replaced by R[w-1:0] (or M); YMM3[255:128] := 0
  ext/ext3   RAX := Y1[SEL*w+w-1 : SEL*w], zero-extended to 64 ("the upper bits of r32 or r64 are zeroed")
  extm       the w/8 bytes at mem[off] := Y1[SEL*w+w-1 : SEL*w]; nothing else in the buffer moves
  NO-ALIGN   no row faults on an unaligned `off`
  NO-OTHERS  flags, MXCSR, YMM1, YMM2 unchanged; YMM3 unchanged where it is not the destination, RAX where it is not

Usage: mk_vexsilo_rows.py [--plant | --plant-op | --plant-zx | --plant-mem | --summary | --reach | --selftest]
  --plant      flips bit 128 of one vpinsrb row's expected YMM3 (the VEX.128 zeroing): exactly that row must disagree
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --plant-zx   sets bit 8 of one vpextrb register row's expected RAX: exactly that row must disagree
  --plant-mem  flips one bit of one vpextrb store row's expected buffer, just past the stored byte: exactly that row
  --summary    per-function row counts, not C
  --reach      per D415 prediction 3 arm, how many rows it disagrees on (0 would be a vacuous row set; exit 1)
  --selftest   hand cases, a sweep, every row's two derivations, the arms' reach, the plants
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
M512 = (1 << 512) - 1

MN = {8: "b", 16: "w", 32: "d", 64: "q"}
# clang's bytes for each form (`clang -arch x86_64 -c`, read back with `objdump -d`); the imm8 is appended per function.
# ins: ModRM 11 011 000 (XMM3 ← EAX), vvvv = XMM2. insm: 00 011 011 ((%rbx)). ext: 11 001 000 (EAX ← XMM1), except
# vpextrw's 0F C5, whose GPR is ModRM.reg: 11 000 001. extm: 00 001 011.
ENC = {
    ("ins", 8): "c4e36920d8", ("ins", 16): "c5e9c4d8", ("ins", 32): "c4e36922d8", ("ins", 64): "c4e3e922d8",
    ("insm", 8): "c4e369201b", ("insm", 16): "c5e9c41b", ("insm", 32): "c4e369221b", ("insm", 64): "c4e3e9221b",
    ("ext", 8): "c4e37914c8", ("ext", 16): "c5f9c5c1", ("ext", 32): "c4e37916c8", ("ext", 64): "c4e3f916c8",
    ("ext3", 16): "c4e37915c8",
    ("extm", 8): "c4e379140b", ("extm", 16): "c4e379150b", ("extm", 32): "c4e379160b", ("extm", 64): "c4e3f9160b",
}
# One function per imm8. Each list carries a value with the bit just above SEL set, so arm (a) reaches.
IMMS = {8: [0, 9, 15, 21], 16: [0, 3, 7, 13], 32: [0, 1, 3, 6], 64: [0, 1, 2, 255]}
FORMS = [("ins", 8), ("ins", 16), ("ins", 32), ("ins", 64), ("insm", 8), ("insm", 16), ("insm", 32), ("insm", 64),
         ("ext", 8), ("ext", 16), ("ext", 32), ("ext", 64), ("ext3", 16),
         ("extm", 8), ("extm", 16), ("extm", 32), ("extm", 64)]
MEMORY = ("insm", "extm")
UNALIGNED = [1, 13, 7, 29]           # ODD offsets: unaligned at every width; each memory case runs at 0 AND one


def fn_name(form, w, imm):
    return "x_vp%s%s_%s_i%d" % ("insr" if form.startswith("ins") else "extr", MN[w], form, imm)


OPS = [(fn_name(f, w, i), f, w, i, ENC[(f, w)] + "%02x" % i) for f, w in FORMS for i in IMMS[w]]

PLANT_ROW = "vpinsrb_ins_i9_ones_r"
PLANT_ZX = "vpextrb_ext_i9_ones_r"
PLANT_MEM = "vpextrb_extm_i9_ones_u"


# ── THE RULE ─────────────────────────────────────────────────────────────────────────────────────────────────────

def mem_operand(mem, off, n):
    return (mem >> (8 * off)) & ((1 << (8 * n)) - 1)


def place(mem, off, value, n):
    mask = ((1 << (8 * n)) - 1) << (8 * off)
    return (mem & ~mask & M512) | ((value & ((1 << (8 * n)) - 1)) << (8 * off))


def sel(w, imm):
    return imm % (128 // w)


def lane(v, w, s):
    return (v >> (w * s)) & ((1 << w) - 1)


def insert(dst, w, s, v):
    m = ((1 << w) - 1) << (w * s)
    return (dst & ~m & M128) | ((v & ((1 << w) - 1)) << (w * s))


def rule(form, w, imm, y1, y2, y3, rax, mem, off):
    """-> (YMM3, RAX, the buffer)."""
    s = sel(w, imm)
    if form == "ins":
        return insert(y2 & M128, w, s, rax), rax, mem
    if form == "insm":
        return insert(y2 & M128, w, s, mem_operand(mem, off, w // 8)), rax, mem
    if form in ("ext", "ext3"):
        return y3, lane(y1, w, s), mem
    return y3, rax, place(mem, off, lane(y1, w, s), w // 8)


# ── THE TEXTBOOK: byte lists, the lane located by byte index ─────────────────────────────────────────────────────

def tb_bytes(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def tb_int(bs):
    return sum(b << (8 * i) for i, b in enumerate(bs))


def textbook(form, w, imm, y1, y2, y3, rax, mem, off):
    n = w // 8
    first = n * (imm & (16 // n - 1))          # the lane's first byte: a mask, where the rule takes a remainder
    buf = tb_bytes(mem, 64)
    if form in ("ins", "insm"):
        x = tb_bytes(y2, 16)
        src = tb_bytes(rax, 8)[:n] if form == "ins" else buf[off:off + n]
        x[first:first + n] = src
        return tb_int(x + [0] * 16), rax, mem
    a = tb_bytes(y1, 16)[first:first + n]
    if form in ("ext", "ext3"):
        return y3, tb_int(a + [0] * (8 - n)), mem
    return y3, rax, tb_int(buf[:off] + a + buf[off + n:])


# ── D415 §3 PREDICTION 3's ARMS, as wrong rules (each must disagree on at least one row) ──────────────────────────

def a_wide(form, w, imm, y1, y2, y3, rax, mem, off):
    """(a) SEL one bit too wide: a lane past the register inserts nothing and extracts zero."""
    s = imm % (2 * 128 // w)
    if s < 128 // w:
        return rule(form, w, s, y1, y2, y3, rax, mem, off)
    if form in ("ins", "insm"):
        return y2 & M128, rax, mem
    if form in ("ext", "ext3"):
        return y3, 0, mem
    return y3, rax, place(mem, off, 0, w // 8)


def b_merged(form, w, imm, y1, y2, y3, rax, mem, off):
    """(b) a narrow extract MERGED into RAX: bits 63:w kept (b and w only)."""
    d, r, m = rule(form, w, imm, y1, y2, y3, rax, mem, off)
    if form in ("ext", "ext3") and w < 32:
        r = (rax & ~((1 << w) - 1) & M64) | r
    return d, r, m


def d_zeroing(form, w, imm, y1, y2, y3, rax, mem, off):
    """(d) the insert zeroing the other lanes."""
    if form in ("ins", "insm"):
        return rule(form, w, imm, y1, 0, y3, rax, mem, off)
    return rule(form, w, imm, y1, y2, y3, rax, mem, off)


def e_dest_merge(form, w, imm, y1, y2, y3, rax, mem, off):
    """(e1) the merge read from DEST (YMM3) instead of SRC1 (YMM2), the legacy PINSR rule."""
    if form in ("ins", "insm"):
        return rule(form, w, imm, y1, y3, y3, rax, mem, off)
    return rule(form, w, imm, y1, y2, y3, rax, mem, off)


def e_upper_kept(form, w, imm, y1, y2, y3, rax, mem, off):
    """(e2) the destination's YMM upper half kept (the legacy SSE rule)."""
    d, r, m = rule(form, w, imm, y1, y2, y3, rax, mem, off)
    if form in ("ins", "insm"):
        d |= y3 >> 128 << 128
    return d, r, m


ARMS = [("(a) SEL one bit too wide", a_wide), ("(b) a narrow extract merged into RAX", b_merged),
        ("(d) the insert zeroing the other lanes", d_zeroing), ("(e) the merge read from DEST", e_dest_merge),
        ("(e) the YMM upper half kept", e_upper_kept)]


# ── the rows ────────────────────────────────────────────────────────────────────────────────────────────────────

ROWS = []   # (name, fn, form, w, imm, y1, y2, y3, f, rax, mem, off, w3, wrax, wmem)


def cases(rng):
    return [("zero", 0), ("ones", M128), ("sign", 1 << 127 | 1 << 63 | 1 << 31 | 1 << 15 | 1 << 7)] + \
           [("rand", rng.getrandbits(128))]


def build():
    ROWS.clear()
    for k, (fn, form, w, imm, _bs) in enumerate(OPS):
        rng = random.Random(415000 + k)
        variants = "au" if form in MEMORY else "r"
        for j, (nm, v) in enumerate(cases(rng)):
            for var in variants:
                off = UNALIGNED[j % len(UNALIGNED)] if var == "u" else 0
                # every byte that is NOT the moved value is seeded NONZERO, so a rule that keeps an old bit has one
                y1 = (v if form.startswith("ext") else rng.getrandbits(128)) | ((rng.getrandbits(128) | 1) << 128)
                y2 = rng.getrandbits(256) | 1 | (1 << 128)
                y3 = rng.getrandbits(256) | (1 << 128) | (1 << 64) | 1
                rax = (v & M64) if form == "ins" else rng.getrandbits(64) | (1 << 63) | (1 << 31) | (1 << 15) | (1 << 8)
                mem = rng.getrandbits(512) | (1 << 511)
                if form == "insm":
                    mem = place(mem, off, v, w // 8)
                f = ARITH if j % 2 else 0
                name = "%s_%s_i%d_%s_%s" % (fn[2:].split("_")[0], form, imm, nm, var)
                got = rule(form, w, imm, y1, y2, y3, rax, mem, off)
                want = textbook(form, w, imm, y1, y2, y3, rax, mem, off)
                if got != want:
                    raise SystemExit("mk_vexsilo_rows: ⛔ row %s: the RULE and the TEXTBOOK differ (%s)" % (
                        name, ", ".join(n for n, g, t in zip(("ymm3", "rax", "mem"), got, want) if g != t)))
                ROWS.append((name, fn, form, w, imm, y1, y2, y3, f, rax, mem, off, got[0], got[1], got[2]))


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def disagreements(rl):
    return {r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[9], r[10], r[11]) != (r[12], r[13], r[14])}


def selftest():
    bad = 0

    def say(ok, msg):
        nonlocal bad
        print(("  ✔ " if ok else "  ✖ ") + msg)
        bad += not ok

    y2 = int.from_bytes(bytes(range(16)), "little")
    want = int.from_bytes(bytes([0, 1, 2, 3, 4, 0xab] + list(range(6, 16))), "little")
    say(rule("ins", 8, 5, 0, y2, M256, 0x11ab, 0, 0)[0] == want == textbook("ins", 8, 5, 0, y2, M256, 0x11ab, 0, 0)[0],
        "hand: vpinsrb $5 of 0x11ab into bytes 0..15 writes 0xab at byte 5 only and zeroes YMM3[255:128], both references")
    say(rule("ins", 8, 21, 0, y2, M256, 0x11ab, 0, 0) == rule("ins", 8, 5, 0, y2, M256, 0x11ab, 0, 0),
        "hand: imm8 21 selects byte 5 (imm8[3:0]); bit 4 is ignored")
    y1 = 0x0123456789abcdef_fedcba9876543210
    say(rule("ext", 16, 13, y1, 0, 0, M64, 0, 0)[1] == 0x89ab == textbook("ext", 16, 13, y1, 0, 0, M64, 0, 0)[1],
        "hand: vpextrw $13 over an all-ones RAX leaves RAX = word 5 = 0x89ab, zero above, both references")
    mem = M512
    w = mem & ~(0xFF << 8) | (0x10 << 8)
    say(rule("extm", 8, 0, y1, 0, 0, 0, mem, 1)[2] == w == textbook("extm", 8, 0, y1, 0, 0, 0, mem, 1)[2],
        "hand: vpextrb $0 to (%rbx) at offset 1 writes byte 1 alone, both references")
    rng = random.Random(415999)
    nd = 0
    for i in range(4000):
        _fn, form, wd, imm, _b = OPS[i % len(OPS)]
        imm = rng.getrandbits(8)
        a, b2, b3, r, m = rng.getrandbits(256), rng.getrandbits(256), rng.getrandbits(256), rng.getrandbits(64), \
            rng.getrandbits(512)
        off = rng.choice([0] + UNALIGNED)
        nd += rule(form, wd, imm, a, b2, b3, r, m, off) != textbook(form, wd, imm, a, b2, b3, r, m, off)
    say(nd == 0, "the rule and the textbook agree on 4,000 swept (form, width, imm8, registers, buffer, offset) cases")
    build()
    say(len(ROWS) > 0, "%d rows built, every one equal under the rule and the textbook" % len(ROWS))
    for label, rl in ARMS:
        hit = disagreements(rl)
        say(bool(hit), "arm %s disagrees on %d rows" % (label, len(hit)))
    say(all(r[12] >> 128 == 0 for r in ROWS if r[2] in ("ins", "insm")) and all(r[7] >> 128 for r in ROWS),
        "every insert row expects YMM3[255:128] = 0, over a YMM3 seeded nonzero there")
    say(all(r[13] >> r[3] == 0 for r in ROWS if r[2] in ("ext", "ext3") and r[3] < 64)
        and all(r[9] >> 32 for r in ROWS if r[2] in ("ext", "ext3")),
        "every register extract row expects RAX zero above its lane, over a RAX seeded nonzero there")
    say(all(r[14] == r[10] for r in ROWS if r[2] != "extm"),
        "only the store rows expect the buffer to change")
    for nm, form in ((PLANT_ROW, "ins"), (PLANT_ZX, "ext"), (PLANT_MEM, "extm")):
        pk = [r for r in ROWS if r[0] == nm]
        say(len(pk) == 1 and pk[0][2] == form, "the plant row %s exists once and is a %s row" % (nm, form))
    say({r[1] for r in ROWS} == {o[0] for o in OPS}, "the rows cover exactly the %d functions" % len(OPS))
    print("✅ mk_vexsilo_rows selftest" if not bad else "⛔ mk_vexsilo_rows selftest FAILED")
    return 1 if bad else 0


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    build()
    if "--summary" in sys.argv:
        for fn, _f, _w, _i, _b in OPS:
            print("%-24s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        vac = 0
        for label, rl in ARMS:
            n = len(disagreements(rl))
            vac += n == 0
            print("%s %-44s disagrees on %3d of %d rows" % ("✔" if n else "⛔", label, n, len(ROWS)))
        print("reach: " + ("PASS" if not vac else "FAIL (%d vacuous)" % vac))
        return 1 if vac else 0
    plant, plant_zx, plant_mem = "--plant" in sys.argv, "--plant-zx" in sys.argv, "--plant-mem" in sys.argv
    hits = 0
    print("/* GENERATED by hwprobe/mk_vexsilo_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, _f, _w, _i, _b in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, form, w, imm, y1, y2, y3, f, rax, mem, off, w3, wrax, wmem in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
            hits += 1
        if plant_zx and name == PLANT_ZX:
            wrax |= 1 << 8
            hits += 1
        if plant_mem and name == PLANT_MEM:
            wmem ^= 1 << (8 * (off + w // 8))
            hits += 1
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, {%s}},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, rax, q(mem, 8), off, q(w3, 4), wrax, q(wmem, 8)))
    print("};")
    if (plant or plant_zx or plant_mem) and hits != 1:
        raise SystemExit("mk_vexsilo_rows: the plant hit %d rows, not 1" % hits)
    print("static const struct xop XOPS[] = {")
    for i, (fn, _f, _w, _i, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
