#!/usr/bin/env python3
"""hwprobe/mk_vexsilab_rows.py — D430 part A: VPSRLDQ/VPSLLDQ at VEX.256, VBROADCASTSS/VBROADCASTSD, legacy PBLENDW and
VBLENDPS, the rows the x86-64 referee runs, with expectations DERIVED HERE. D424's `mk_vexsilv_rows.py` with these four
families in place of its three; its frame, probe, row struct, row layout and plants are that file's.

The forms (x86isa's listing has a NIL semantic field for every one, and D430 §6 asked each by execution: all refuse), the
shapes D430 §3's forks take and no others:
  vpsrldq / vpslldq  VEX.256.66.0F.WIG 73 /3 ib, /7 ib      register SRC (ModRM.rm), DEST = VEX.vvvv; one function per imm8
  vbroadcastss       VEX.{128,256}.66.0F38.W0 18 /r         xmm or m32 SRC (F2 (A) widens all four of D425's constructors)
  vbroadcastsd       VEX.256.66.0F38.W0 19 /r               xmm or m64 SRC (there is no VEX.128 form)
  pblendw            66 0F 3A 0E /r ib (legacy SSE4.1)      register SRC only (F3 (A): the aligned m128 twin is not taken)
  vblendps           VEX.{128,256}.66.0F3A.WIG 0C /r ib     register SRC2; one function per imm8
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilab_rows.h`) and `vexsilab_ops.S` uses its frame: YMM1 =
SRC1 (VEX.vvvv of vblendps), YMM2 = SRC (ModRM.rm) or RBX = &mem[off] (the memory source), YMM3 = DEST (ModRM.reg, or
VEX.vvvv for the two shifts); MXCSR, RAX, the six arithmetic flags and the 64-byte buffer loaded from the row and read
back. Only vblendps names YMM1, so it must come back unchanged everywhere.

THE RULES (SDM Vol. 2C VPSRLDQ/VPSLLDQ, VBROADCAST, BLENDPS; Vol. 2B PBLENDW):
  SHIFTDQ      for each 128-bit lane: TEMP := imm8, 16 if imm8 > 15; DEST.lane := SRC.lane >> 8·TEMP (vpsrldq) or
               (SRC.lane << 8·TEMP) mod 2^128 (vpslldq). ONE imm8 for both lanes; no byte crosses a lane.
  BCAST        every n-byte element of DEST := the source's LOW n-byte element (n = 4 ss, 8 sd): SRC[8n-1:0] of the xmm
               register, or the n bytes at mem[off].
  BLENDW       DEST.w[i] := imm8[i] ? SRC.w[i] : DEST.w[i], i = 0..7 (legacy: SRC1 is DEST itself).
  BLENDPS      DEST.d[i] := imm8[i] ? SRC2.d[i] : SRC1.d[i]; i = 0..3 at VEX.128 (imm8[7:4] ignored), 0..7 at VEX.256
               (the high lane reads imm8[7:4]).
  VEX.128      DEST[255:128] := 0
  LEGACY       DEST[255:128] UNCHANGED (pblendw).
  MEMORY       NO alignment check: any byte offset (VEX Exception Type 6/7 for the broadcasts).
  NO-OTHERS    flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, the selectors and the shift count read out of
the imm8 by division and comparison, calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM's VEX rule, not copied from an assembler:
  shifts       C5 (two-byte VEX), R̄ vvvv̄ L pp = E5 (R̄ 1, vvvv = 3 so vvvv̄ = 1100, L1, pp 01), 73, ModRM DA (/3, rm 2)
               or FA (/7, rm 2), imm8.
  broadcasts   C4, R̄X̄B̄ m-mmmm = E2 (map 0F38), W vvvv̄ L pp = 79 (W0, vvvv̄ = 1111, L0, pp 01) or 7D (L1), the opcode
               (18, 19), ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX]).
  vblendps     C4 E3 (map 0F3A), 71 / 75 (W0, vvvv = 1 so vvvv̄ = 1110, L0 / L1, pp 01), 0C, ModRM DA, imm8.
  pblendw      66 0F 3A 0E, ModRM DA, imm8.
`vexsile_probe.c` refuses the run unless the assembled bytes match.

THE ROWS. The shifts: nine imm8 values each (0, 1, 3, 7, 8, 15, 16, 17, 255: every count, both edges of the TEMP clamp),
two rows each. The blends: ten imm8 values (00, FF, and eight whose two nibbles differ, so arm (f) is asked), two rows
each. The broadcasts: four rows per function; memory rows at offsets 0, 0 and two odd offsets, the source's element 0
different from element 1 (so arm (d) is asked). YMM3, YMM1 and the buffer are random and nonzero everywhere, so the
VEX.128 zeroing and the legacy preservation of YMM3[255:128] are both read.

Usage: mk_vexsilab_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
  --plant      flips bit 128 (the HIGH lane) of one VEX.256 row's expectation: exactly that row must disagree (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --plant-hi   one VEX.128 row's expectation keeps YMM3's upper half: exactly that row must disagree
  --summary    per-function row counts, not C
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --selftest   the bytes against the SDM rule's derivation and clang, every row's two derivations, the wrong rules'
               reach, the plants
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
M256 = (1 << 256) - 1
MX = 0x1f80

WIDTH = {"vbroadcastss": 4, "vbroadcastsd": 8}
IMM_S = [0x00, 0x01, 0x03, 0x07, 0x08, 0x0f, 0x10, 0x11, 0xff]
IMM_B = [0x00, 0xff, 0x0f, 0xf0, 0x5a, 0xa5, 0x3c, 0x96, 0x81, 0x7e]
OFFS = [0, 0, 1, 7]
PLANT_ROW = "vpsrldq256_i03_s0"       # --plant: bit 128 of its expectation
PLANT_HI = "vbroadcastss128_m_s0"     # --plant-hi: its expectation keeps YMM3's upper half


def enc(mn, L, shape, imm):
    """The SDM's encoding of each form, with this probe's registers."""
    if mn in ("vpsrldq", "vpslldq"):
        if L != 256 or shape != "r":
            raise SystemExit("mk_vexsilab_rows: set AB probes the shifts at VEX.256, register only")
        return "c5e573" + ("da" if mn == "vpsrldq" else "fa") + "%02x" % imm
    if mn in WIDTH:
        if mn == "vbroadcastsd" and L != 256:
            raise SystemExit("mk_vexsilab_rows: vbroadcastsd has no VEX.128 form")
        return "c4e2" + ("79" if L == 128 else "7d") + ("18" if mn == "vbroadcastss" else "19") + \
            ("da" if shape == "r" else "1b")
    if shape != "r":
        raise SystemExit("mk_vexsilab_rows: the blends are probed register only")
    if mn == "pblendw":
        if L != 128:
            raise SystemExit("mk_vexsilab_rows: pblendw is legacy SSE4.1, an xmm form")
        return "660f3a0eda%02x" % imm
    return "c4e3" + ("71" if L == 128 else "75") + "0cda%02x" % imm


OPS = []   # (function, mnemonic, L, shape, imm, declared bytes)
for _mn in ("vpsrldq", "vpslldq"):
    for _i in IMM_S:
        OPS.append(("x_%s256_i%02x" % (_mn, _i), _mn, 256, "r", _i, enc(_mn, 256, "r", _i)))
for _mn, _Ls in (("vbroadcastss", (128, 256)), ("vbroadcastsd", (256,))):
    for _L in _Ls:
        for _s in ("r", "m"):
            OPS.append(("x_%s%d_%s" % (_mn, _L, _s), _mn, _L, _s, 0, enc(_mn, _L, _s, 0)))
for _i in IMM_B:
    OPS.append(("x_pblendw128_i%02x" % _i, "pblendw", 128, "r", _i, enc("pblendw", 128, "r", _i)))
for _L in (128, 256):
    for _i in IMM_B:
        OPS.append(("x_vblendps%d_i%02x" % (_L, _i), "vblendps", _L, "r", _i, enc("vblendps", _L, "r", _i)))


def shiftdq(left, v, imm):
    """VPSRLDQ / VPSLLDQ at VEX.256 on an integer: each 128-bit lane by the same clamped byte count."""
    t = 16 if imm > 15 else imm
    out = 0
    for lane in range(2):
        x = (v >> (128 * lane)) & M128
        x = ((x << (8 * t)) & M128) if left else (x >> (8 * t))
        out |= x << (128 * lane)
    return out


def bcast(n, e, L):
    return sum(e << (8 * n * i) for i in range(L // (8 * n)))


def blend(w, nel, a, b, imm):
    """Element i (w bits wide, nel of them) from b where imm8 bit i is set, else from a."""
    m = (1 << w) - 1
    return sum((((b if (imm >> i) & 1 else a) >> (w * i)) & m) << (w * i) for i in range(nel))


def source(mn, shape, y2, mem, off):
    """The bcast's source bits: the xmm register's low 16 bytes, or the n bytes at mem[off]."""
    n = WIDTH[mn]
    return y2 & M128 if shape == "r" else (mem >> (8 * off)) & ((1 << (8 * n)) - 1)


def rule(mn, L, shape, imm, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    if mn in ("vpsrldq", "vpslldq"):
        return shiftdq(mn == "vpslldq", y2 & M256, imm)
    if mn in WIDTH:
        n = WIDTH[mn]
        return bcast(n, source(mn, shape, y2, mem, off) & ((1 << (8 * n)) - 1), L)
    if mn == "pblendw":
        return (y3 >> 128 << 128) | blend(16, 8, y3 & M128, y2 & M128, imm)
    return blend(32, L // 32, y1, y2, imm)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, imm, y1, y2, y3, mem, off):
    """The same, from byte lists, calling no rule above: the count and the selectors read out of the imm8 by comparison
    and division."""
    a, b, d = le(y1, 32), le(y2, 32), le(y3, 32)
    if mn in ("vpsrldq", "vpslldq"):
        t = imm if imm < 16 else 16
        out = []
        for lane in (b[0:16], b[16:32]):
            out += [0] * t + lane[:16 - t] if mn == "vpslldq" else lane[t:] + [0] * t
        return un(out)
    if mn in WIDTH:
        n = WIDTH[mn]
        src = b[:n] if shape == "r" else le(mem, 64)[off:off + n]
        out = src * (L // (8 * n))
        return un(out + [0] * (32 - len(out)))
    if mn == "pblendw":
        out = []
        for e in range(8):
            out += (b if imm // 2 ** e % 2 else d)[2 * e:2 * e + 2]
        return un(out + d[16:32])
    out = []
    for e in range(L // 32):
        out += (b if imm // 2 ** e % 2 else a)[4 * e:4 * e + 4]
    return un(out + [0] * (32 - len(out)))


# --reach: the wrong rules D430 §4.3 names. Each must disagree with the rule on at least one row.
def w_keep_upper(mn, L, shape, imm, y1, y2, y3, mem, off):            # (a) VEX.128 keeps YMM3[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r | (y3 >> 128 << 128) if L == 128 and mn != "pblendw" else r


def w_low_lane_only(mn, L, shape, imm, y1, y2, y3, mem, off):         # (b) VEX.256 writes the low lane only
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if L == 256 else r


def w_shift_256(mn, L, shape, imm, y1, y2, y3, mem, off):             # (c) the shift as ONE 256-bit shift
    if mn not in ("vpsrldq", "vpslldq"):
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    t = 16 if imm > 15 else imm
    return ((y2 << (8 * t)) & M256) if mn == "vpslldq" else ((y2 & M256) >> (8 * t))


def w_bcastsd_dword(mn, L, shape, imm, y1, y2, y3, mem, off):         # (d) vbroadcastsd reading a dword
    if mn != "vbroadcastsd":
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    e = (y2 if shape == "r" else mem >> (8 * off)) & 0xffffffff
    return bcast(4, e, L)


def w_legacy_zeroes(mn, L, shape, imm, y1, y2, y3, mem, off):         # (e) legacy pblendw zeroing YMM3[255:128]
    r = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return r & M128 if mn == "pblendw" else r


def w_blendps_repeat(mn, L, shape, imm, y1, y2, y3, mem, off):        # (f) vblendps's high lane reading imm8[3:0]
    if mn != "vblendps" or L != 256:
        return rule(mn, L, shape, imm, y1, y2, y3, mem, off)
    return blend(32, 4, y1 & M128, y2 & M128, imm) | (blend(32, 4, y1 >> 128, y2 >> 128, imm) << 128)


def w_aligned_read(mn, L, shape, imm, y1, y2, y3, mem, off):          # (g) the memory operand read from mem[off & ~15]
    return rule(mn, L, shape, imm, y1, y2, y3, mem, off & ~15)


WRONG = [("(a) VEX.128 keeps YMM3[255:128]", w_keep_upper), ("(b) VEX.256 low lane only", w_low_lane_only),
         ("(c) VPSRLDQ/VPSLLDQ as one 256-bit shift", w_shift_256),
         ("(d) VBROADCASTSD reading a dword", w_bcastsd_dword),
         ("(e) legacy PBLENDW zeroing YMM3[255:128]", w_legacy_zeroes),
         ("(f) VBLENDPS's high lane reading imm8[3:0]", w_blendps_repeat),
         ("(g) the operand read from the aligned address", w_aligned_read)]

ROWS = []   # (name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, w3) — D424's layout


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, imm, _bs) in enumerate(OPS):
        rng = random.Random(430100 + k)
        offs = OFFS if shape == "m" else ([0, 0, 0, 0] if mn in WIDTH else [0, 0])
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            mem = rng.getrandbits(512)
            if mn in WIDTH:
                n = WIDTH[mn]
                m = (1 << (8 * n)) - 1
                src = y2 if shape == "r" else mem >> (8 * off)
                if (src & m) == ((src >> (8 * n)) & m):      # element 0 must differ from element 1
                    if shape == "r":
                        y2 ^= 1 << (8 * n)
                    else:
                        mem ^= 1 << (8 * (off + n))
                if mn == "vbroadcastsd":                     # and the qword's two dwords must differ, for arm (d)
                    s = y2 if shape == "r" else mem >> (8 * off)
                    if (s & 0xffffffff) == ((s >> 32) & 0xffffffff):
                        if shape == "r":
                            y2 ^= 1 << 32
                        else:
                            mem ^= 1 << (8 * (off + 4))
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, shape, imm, y1, y2, y3, mem, off)
            tb = textbook(mn, L, shape, imm, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilab_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, L, shape, imm, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12]) != r[13]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    clang = {   # clang's bytes (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01), one imm8 per form
        ("vpsrldq", 256, "r", 0x5a): "c5e573da5a", ("vpslldq", 256, "r", 0x5a): "c5e573fa5a",
        ("vbroadcastss", 128, "r", 0): "c4e27918da", ("vbroadcastss", 128, "m", 0): "c4e279181b",
        ("vbroadcastss", 256, "r", 0): "c4e27d18da", ("vbroadcastss", 256, "m", 0): "c4e27d181b",
        ("vbroadcastsd", 256, "r", 0): "c4e27d19da", ("vbroadcastsd", 256, "m", 0): "c4e27d191b",
        ("pblendw", 128, "r", 0x5a): "660f3a0eda5a",
        ("vblendps", 128, "r", 0x5a): "c4e3710cda5a", ("vblendps", 256, "r", 0x5a): "c4e3750cda5a"}
    for (v, L, s, imm), want in clang.items():
        say(enc(v, L, s, imm) == want, "%s %d %s: the SDM derivation gives clang's %s" % (v, L, s, want))
    nfn = 2 * len(IMM_S) + 6 + 3 * len(IMM_B)
    say(len({o[0] for o in OPS}) == len(OPS) == nfn,
        "%d distinct functions = 2 × %d + 6 + 3 × %d" % (len(OPS), len(IMM_S), len(IMM_B)))
    say(any(i > 15 for i in IMM_S) and 15 in IMM_S and 16 in IMM_S and 0 in IMM_S,
        "IMM_S asks 0, both sides of the clamp (15, 16) and a count above it")
    say(sum(1 for i in IMM_B if i >> 4 != i & 15) == 8, "eight of IMM_B's ten have nibbles that differ")
    build()
    want = 2 * 2 * len(IMM_S) + 6 * 4 + 3 * 2 * len(IMM_B)
    say(len(ROWS) == want, "%d rows = 2 × 2 × %d + 6 × 4 + 3 × 2 × %d" % (len(ROWS), len(IMM_S), len(IMM_B)))
    say(all(r[12] == 0 or r[12] % 2 for r in ROWS) and any(r[12] for r in ROWS),
        "every memory row is at offset 0 or an odd offset, and some are odd")
    say(all(r[13] >> 128 == 0 for r in ROWS if r[3] == 128 and r[2] != "pblendw"),
        "every VEX.128 row expects YMM3[255:128] = 0")
    say(all(r[13] >> 128 == r[8] >> 128 for r in ROWS if r[2] == "pblendw"),
        "every pblendw row expects YMM3[255:128] unchanged")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 and r[2] != "pblendw" for r in ROWS),
        "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    # the rule's own anchors, each a fact the SDM states
    x = sum(i << (8 * i) for i in range(32))
    say(shiftdq(False, x, 1) & 0xff == 1 and (shiftdq(False, x, 1) >> 120) & 0xff == 0
        and (shiftdq(False, x, 1) >> 128) & 0xff == 17 and shiftdq(True, x, 1) & 0xff == 0
        and (shiftdq(True, x, 1) >> 128) & 0xff == 0 and shiftdq(False, x, 16) == 0 == shiftdq(True, x, 255)
        and shiftdq(False, x, 0) == x,
        "the rule: a VEX.256 shift by 1 moves no byte across the lanes, 16 and 255 clear, 0 is the identity")
    say(blend(32, 8, 0, M256, 0x0f) == M128 and blend(16, 8, 0, M128, 0x01) == 0xffff,
        "the rule: VBLENDPS 0FH at VEX.256 takes the low lane from SRC2; PBLENDW 01H takes word 0")
    # the textbook refuses each mutant of the rule: it is a second derivation, not a copy
    build()
    for label, mut in (("a shift that crosses lanes", w_shift_256), ("vbroadcastsd at dword", w_bcastsd_dword),
                       ("vblendps repeating imm8[3:0]", w_blendps_repeat), ("legacy zeroing", w_legacy_zeroes)):
        bad = sum(1 for r in ROWS if mut(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12])
                  != textbook(r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[11], r[12]))
        say(bad > 0, "the textbook refuses %s on %d rows" % (label, bad))
    try:
        committed = open(os.path.join(HERE, "vexsilab_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilab_ops.S equals `--asm`")
    print("✅ mk_vexsilab_rows selftest" if ok else "⛔ mk_vexsilab_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsilab_ops.S — D430 part A: vpsrldq/vpslldq (VEX.256, register), vbroadcastss (VEX.128/256, xmm or m32),
   vbroadcastsd (VEX.256, xmm or m64), legacy pblendw (register) and vblendps (VEX.128/256, register), one function per
   imm8, in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them
   against `vexsilab_rows.h`: YMM1 = SRC1 (vblendps's VEX.vvvv), YMM2 = SRC (a register form), RBX = &mem[off] (a memory
   form), YMM3 = DEST. GENERATED by `mk_vexsilab_rows.py --asm`; its selftest refuses a committed copy that differs, and
   the probe refuses the run unless each function's bytes are the ones `mk_vexsilab_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, imm, bs in OPS:
        r = "%xmm" if L == 128 else "%ymm"
        if mn in ("vpsrldq", "vpslldq"):
            line = "%s $0x%02x, %%ymm2, %%ymm3" % (mn, imm)
        elif mn in WIDTH:
            line = "%s %s, %s3" % (mn, "%xmm2" if shape == "r" else "(%rbx)", r)
        elif mn == "pblendw":
            line = "pblendw $0x%02x, %%xmm2, %%xmm3" % imm
        else:
            line = "%s $0x%02x, %s2, %s1, %s3" % (mn, imm, r, r, r)
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, line, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for fn, *_ in OPS:
            print("%-24s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        bad = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-52s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant, plant_hi = "--plant" in sys.argv, "--plant-hi" in sys.argv
    print("/* GENERATED by hwprobe/mk_vexsilab_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, L, _s, _imm, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _L, _s, _imm, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-2] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
