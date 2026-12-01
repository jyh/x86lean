#!/usr/bin/env python3
"""hwprobe/mk_vexsilw_rows.py — D425: the AVX2 broadcasts, the rows the x86-64 referee runs, with expectations DERIVED HERE.
D423's `mk_vexsilu_rows.py` (D414's shape) with the broadcasts in place of its families; its frame, probe, row struct and
plants are that file's.

The forms (x86isa's listing has a NIL semantic field for every one, and D425 §6 asked each by execution: all refuse):
  vpbroadcastb   VEX.{128,256}.66.0F38.W0 78 /r    xmm or m8 source
  vpbroadcastw   VEX.{128,256}.66.0F38.W0 79 /r    xmm or m16 source
  vpbroadcastq   VEX.{128,256}.66.0F38.W0 59 /r    xmm or m64 source
  vbroadcasti128 VEX.256.66.0F38.W0 5A /r          m128 only
  vbroadcastf128 VEX.256.66.0F38.W0 1A /r          m128 only
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilw_rows.h`) and `vexsilw_ops.S` uses its frame: YMM2 =
SRC (ModRM.rm) or RBX = &mem[off] (the memory source), YMM3 = DEST; YMM1, MXCSR, RAX, the six arithmetic flags and the
64-byte buffer loaded from the row and read back. No form here names VEX.vvvv (1111b), so YMM1 must come back unchanged.

THE RULES (SDM Vol. 2C VPBROADCAST, VBROADCAST):
  BCAST        every n-byte element of DEST := the source's LOW n-byte element (n = 1, 2, 8): SRC[8n-1:0] of the xmm
               register, or the n bytes at mem[off].
  BCAST128     DEST[127:0] := DEST[255:128] := the 16 bytes at mem[off].
  VEX.128      DEST[255:128] := 0
  MEMORY       NO alignment check: any byte offset.
  NO-OTHERS    flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged.
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, the element taken as the first n bytes of the
source and repeated, calling no rule above; every row must agree with the rule or the build refuses.

THE BYTES are derived from the SDM's VEX rule, not copied from an assembler: C4, R̄X̄B̄ m-mmmm = E2 (map 0F38), then
W vvvv̄ L pp = 79 (W0, vvvv̄ = 1111, L0, pp 01) or 7D (L1); the opcode; ModRM DA (reg 3, rm 2) or 1B (reg 3, [RBX]).
`vexsile_probe.c` refuses the run unless the assembled bytes match.

THE ROWS. Register forms: four rows each, the source random with element 0 different from element 1 (so the width and
element rules are asked). Memory forms: four rows each, at offsets 0, 0 and two odd offsets. YMM3, YMM1 and the buffer
are random and nonzero; at VEX.128 YMM3's upper half is nonzero, so the zeroing is read.

Usage: mk_vexsilw_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]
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

WIDTH = {"vpbroadcastb": 1, "vpbroadcastw": 2, "vpbroadcastq": 8, "vbroadcasti128": 16, "vbroadcastf128": 16}
OPC = {"vpbroadcastb": "78", "vpbroadcastw": "79", "vpbroadcastq": "59", "vbroadcasti128": "5a", "vbroadcastf128": "1a"}
OFFS = [0, 0, 1, 7]
OFFS128 = [0, 0, 3, 13]
PLANT_ROW = "vpbroadcastw256_r_s0"      # --plant: bit 128 of its expectation
PLANT_HI = "vpbroadcastw128_r_s0"       # --plant-hi: its expectation keeps YMM3's upper half


def enc(mn, L, shape):
    """The SDM's VEX.66.0F38.W0 encoding of each form, with this probe's registers."""
    if WIDTH[mn] == 16 and (L != 256 or shape != "m"):
        raise SystemExit("mk_vexsilw_rows: %s is VEX.256 and memory only" % mn)
    return "c4e2" + ("79" if L == 128 else "7d") + OPC[mn] + ("da" if shape == "r" else "1b")


OPS = []   # (function, mnemonic, L, shape, declared bytes)
for _mn in ("vpbroadcastb", "vpbroadcastw", "vpbroadcastq"):
    for _L in (128, 256):
        for _s in ("r", "m"):
            OPS.append(("x_%s%d_%s" % (_mn, _L, _s), _mn, _L, _s, enc(_mn, _L, _s)))
for _mn in ("vbroadcasti128", "vbroadcastf128"):
    OPS.append(("x_%s_m" % _mn, _mn, 256, "m", enc(_mn, 256, "m")))


def source(mn, shape, y2, mem, off):
    """The bits the instruction reads: the xmm register's low 16 bytes, or the n bytes at mem[off]."""
    n = WIDTH[mn]
    return y2 & M128 if shape == "r" else (mem >> (8 * off)) & ((1 << (8 * n)) - 1)


def bcast(n, e, L):
    return sum(e << (8 * n * i) for i in range(L // (8 * n)))


def rule(mn, L, shape, y1, y2, y3, mem, off):
    """YMM3 after the instruction."""
    n = WIDTH[mn]
    return bcast(n, source(mn, shape, y2, mem, off) & ((1 << (8 * n)) - 1), L)


def le(v, n):
    return [(v >> (8 * i)) & 0xff for i in range(n)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(mn, L, shape, y1, y2, y3, mem, off):
    """The same, from byte lists, calling no rule above: the first n source bytes repeated across L bits."""
    n = WIDTH[mn]
    src = le(y2, 32) if shape == "r" else le(mem, 64)[off:off + n]
    out = src[:n] * (L // (8 * n))
    return un(out + [0] * (32 - len(out)))


# --reach: the wrong rules D425 §4.3 names. Each must disagree with the rule on at least one row.
def w_keep_upper(mn, L, shape, y1, y2, y3, mem, off):            # (a) VEX.128 keeps YMM3[255:128]
    r = rule(mn, L, shape, y1, y2, y3, mem, off)
    return r | (y3 >> 128 << 128) if L == 128 else r


def w_low_lane_only(mn, L, shape, y1, y2, y3, mem, off):         # (b) VEX.256 writes the low lane only
    r = rule(mn, L, shape, y1, y2, y3, mem, off)
    return r & M128 if L == 256 else r


def w_dword(mn, L, shape, y1, y2, y3, mem, off):                 # (c) VPBROADCASTD's element width
    if WIDTH[mn] == 16:
        return rule(mn, L, shape, y1, y2, y3, mem, off)
    e = (y2 if shape == "r" else mem >> (8 * off)) & 0xffffffff
    return bcast(4, e, L)


def w_element1(mn, L, shape, y1, y2, y3, mem, off):              # (d) the source's element 1, not element 0
    n = WIDTH[mn]
    if n == 16:
        return rule(mn, L, shape, y1, y2, y3, mem, off)
    e = ((y2 if shape == "r" else mem >> (8 * off)) >> (8 * n)) & ((1 << (8 * n)) - 1)
    return bcast(n, e, L)


def w_bcast128_32(mn, L, shape, y1, y2, y3, mem, off):           # (e) VBROADCASTI128 reading 32 bytes
    r = rule(mn, L, shape, y1, y2, y3, mem, off)
    if WIDTH[mn] != 16:
        return r
    return (r & M128) | (((mem >> (8 * (off + 16))) & M128) << 128)


def w_aligned_read(mn, L, shape, y1, y2, y3, mem, off):          # (f) the memory operand read from mem[off & ~15]
    return rule(mn, L, shape, y1, y2, y3, mem, off & ~15)


WRONG = [("(a) VEX.128 keeps YMM3[255:128]", w_keep_upper), ("(b) VEX.256 low lane only", w_low_lane_only),
         ("(c) the dword element at another width", w_dword), ("(d) the source's element 1", w_element1),
         ("(e) VBROADCASTI128/F128 reading 32 bytes", w_bcast128_32),
         ("(f) the operand read from the aligned address", w_aligned_read)]

ROWS = []   # (name, fn, mn, L, shape, y1, y2, y3, f, rax, mem, off, w3)


def build():
    ROWS.clear()
    for k, (fn, mn, L, shape, _bs) in enumerate(OPS):
        rng = random.Random(425100 + k)
        n = WIDTH[mn]
        offs = (OFFS128 if n == 16 else OFFS) if shape == "m" else [0, 0, 0, 0]
        for i, off in enumerate(offs):
            y3 = rng.getrandbits(256) | (1 << 128) | 1
            rax = rng.getrandbits(64) | (1 << 63)
            y1 = rng.getrandbits(256) | 1 | (1 << 128)
            y2 = rng.getrandbits(256) | 1 | (1 << 128)
            mem = rng.getrandbits(512)
            m = (1 << (8 * n)) - 1
            src = y2 if shape == "r" else mem >> (8 * off)
            if n < 16 and (src & m) == ((src >> (8 * n)) & m):      # element 0 must differ from element 1
                if shape == "r":
                    y2 ^= 1 << (8 * n)
                else:
                    mem ^= 1 << (8 * (off + n))
            f = ARITH if i % 2 else 0
            name = "%s_s%d" % (fn[2:], i)
            got = rule(mn, L, shape, y1, y2, y3, mem, off)
            tb = textbook(mn, L, shape, y1, y2, y3, mem, off)
            if got != tb:
                raise SystemExit("mk_vexsilw_rows: ⛔ row %s: the rule gives %064x, the textbook %064x" % (name, got, tb))
            ROWS.append((name, fn, mn, L, shape, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[4], r[5], r[6], r[7], r[10], r[11]) != r[12]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    clang = {   # clang's bytes (`clang -target x86_64-unknown-linux-gnu`, `objdump -d`, 2026-12-01), all fourteen forms
        ("vpbroadcastb", 128, "r"): "c4e27978da", ("vpbroadcastb", 256, "r"): "c4e27d78da",
        ("vpbroadcastb", 128, "m"): "c4e279781b", ("vpbroadcastb", 256, "m"): "c4e27d781b",
        ("vpbroadcastw", 128, "r"): "c4e27979da", ("vpbroadcastw", 256, "r"): "c4e27d79da",
        ("vpbroadcastw", 128, "m"): "c4e279791b", ("vpbroadcastw", 256, "m"): "c4e27d791b",
        ("vpbroadcastq", 128, "r"): "c4e27959da", ("vpbroadcastq", 256, "r"): "c4e27d59da",
        ("vpbroadcastq", 128, "m"): "c4e279591b", ("vpbroadcastq", 256, "m"): "c4e27d591b",
        ("vbroadcasti128", 256, "m"): "c4e27d5a1b", ("vbroadcastf128", 256, "m"): "c4e27d1a1b"}
    for (v, L, s), want in clang.items():
        say(enc(v, L, s) == want, "%s %d %s: the SDM derivation gives clang's %s" % (v, L, s, want))
    say(len({o[0] for o in OPS}) == len(OPS) == 14, "%d distinct functions = 3 × 2 × 2 + 2" % len(OPS))
    build()
    say(len(ROWS) == 4 * len(OPS), "%d rows = 4 × %d" % (len(ROWS), len(OPS)))
    say(all(r[11] == 0 or r[11] % 2 for r in ROWS) and any(r[11] for r in ROWS),
        "every memory row is at offset 0 or an odd offset, and some are odd")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW and r[3] == 256 for r in ROWS), "--plant's row %s exists and is VEX.256" % PLANT_ROW)
    say(any(r[0] == PLANT_HI and r[3] == 128 for r in ROWS), "--plant-hi's row %s exists and is VEX.128" % PLANT_HI)
    say(bcast(2, 0xabcd, 256) == int("abcd" * 16, 16) and bcast(16, 7, 256) == 7 | (7 << 128)
        and rule("vpbroadcastb", 128, "r", 0, 0x1234, 0, 0, 0) == int("34" * 16, 16),
        "the rules: a word broadcast fills 16 words; BCAST128 fills both lanes; VPBROADCASTB takes the LOW byte")
    try:
        committed = open(os.path.join(HERE, "vexsilw_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilw_ops.S equals `--asm`")
    print("✅ mk_vexsilw_rows selftest" if ok else "⛔ mk_vexsilw_rows selftest FAILED")
    return 0 if ok else 1


ASM_HEAD = r"""/* hwprobe/vexsilw_ops.S — D425: vpbroadcastb/w/q (VEX.128 and VEX.256, register and memory) and vbroadcasti128/f128
   (VEX.256, memory), in D361's frame (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c`
   runs them against `vexsilw_rows.h`: YMM2 = SRC (a register form), RBX = &mem[off] (a memory form), YMM3 = DEST.
   GENERATED by `mk_vexsilw_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the
   run unless each function's bytes are the ones `mk_vexsilw_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, shape, bs in OPS:
        line = "%s %s, %s3" % (mn, "%xmm2" if shape == "r" else "(%rbx)", "%xmm" if L == 128 else "%ymm")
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
    print("/* GENERATED by hwprobe/mk_vexsilw_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, L, _s, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if plant and name == PLANT_ROW:
            w3 ^= 1 << 128
        if plant_hi and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _L, _s, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
