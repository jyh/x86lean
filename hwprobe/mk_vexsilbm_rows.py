#!/usr/bin/env python3
"""hwprobe/mk_vexsilbm_rows.py — D609 set CR (row 319): the VEX blends with a MEMORY second source, the rows the x86-64 referee runs, with expectations DERIVED HERE. D424 and D429
took the register forms (sets V and AA) and priced these; D604's form-level pass names seven of them, 141 corpus instances, as run by nothing.

The forms (x86isa's listing has a NIL semantic field for every one; D423 §7 and D429 §6 asked the family by execution: all refuse):
  vpblendd / vpblendw / vblendps      VEX.{128,256}.66.0F3A 02 / 0E / 0C /r ib     m128 or m256, the select an imm8
  vpblendvb / vblendvps / vblendvpd   VEX.{128,256}.66.0F3A.W0 4C / 4A / 4B /r /is4   m128 or m256, the select the top bits of a REGISTER
All twelve, not only the seven in demand: the model's two constructors take the kind and the length as arguments, so they claim all twelve.
The probe is D361's (`vexsile_probe.c`, compiled against `vexsilbm_rows.h`) and `vexsilbm_ops.S` uses its frame: YMM1 = SRC1 (VEX.vvvv), RBX = &mem[off] (SRC2), YMM3 = DEST, the mask
register YMM1, YMM2 or YMM3 (with YMM3 the instruction reads its destination's old value); MXCSR, RAX, the six arithmetic flags and the 64-byte buffer loaded from the row and read back.

THE RULES (SDM Vol. 2C VPBLENDD, VPBLENDVB, VBLENDVPS, VBLENDVPD; Vol. 2B PBLENDW; Vol. 2A BLENDPS):
  BLENDD, BLENDPS   DEST.d[i] := imm8[i] ? SRC2.d[i] : SRC1.d[i]; at VEX.256 the high lane reads imm8[7:4]
  BLENDW            DEST.w[i] := imm8[i mod 8] ? SRC2.w[i] : SRC1.w[i]; at VEX.256 the imm8 is REPEATED in each lane
  BLENDV            element i := the mask's element i has its TOP bit set ? SRC2's : SRC1's; a byte, a dword or a quadword
  VEX.128           DEST[255:128] := 0, and 16 bytes are read
  MEMORY            SRC2 := the 16 or 32 bytes at mem[off], NO alignment check (VEX Exception Type 4)
  NO-OTHERS         flags, MXCSR, RAX, YMM1, YMM2 and the buffer unchanged
THE SECOND DERIVATION (`textbook`) re-derives every row from byte lists, the immediate's bits by division and a mask element's top bit from its LAST byte, calling no rule above.

THE BYTES are derived from the SDM: C4, E3 (map 0F3A), W vvvv̄ L pp = 71 or 75, the opcode, ModRM 1B (reg 3, [RBX]), then the imm8 or the mask register << 4. The selftest asks clang.
THE ROWS. Four imm8 values whose nibbles differ and each take something from both sources, or three mask registers, at each length; three rows each, at offsets 0, 3 and 13, every register and the buffer random.

Usage: mk_vexsilbm_rows.py [--plant | --plant-op | --plant-hi | --summary | --reach | --asm | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402

ARITH, MX = 0x8d5, 0x1f80
M64, M128, M256 = ((1 << n) - 1 for n in (64, 128, 256))
IMM = {"vpblendd": ("02", 32), "vpblendw": ("0e", 16), "vblendps": ("0c", 32)}
VAR = {"vpblendvb": ("4c", 8), "vblendvps": ("4a", 32), "vblendvpd": ("4b", 64)}
IMMS = (0x5a, 0xa6, 0x39, 0xc5)
OFFS = (0, 3, 13)
PLANT_ROW = "vpblendd256_m5a_s1"
PLANT_HI = "vpblendvb128_mk3_s1"


def enc(mn, L, sel):
    """`sel` is the imm8, or the mask register's number."""
    return "c4e3" + ("71" if L == 128 else "75") + {**IMM, **VAR}[mn][0] + "1b" + "%02x" % (sel if mn in IMM else sel << 4)


OPS = [("x_%s%d_m%s" % (mn, L, "%02x" % s if mn in IMM else "k%d" % s), mn, L, s, enc(mn, L, s))       # (function, mnemonic, L, imm8 or mask register, declared bytes)
       for mn in (*IMM, *VAR) for L in (128, 256) for s in (IMMS if mn in IMM else (1, 2, 3))]


def pick(w, a, b, on, L):
    """Element i from b where on(i), else from a."""
    return sum(((b if on(i) else a) >> (w * i) & ((1 << w) - 1)) << (w * i) for i in range(L // w))


def rule(mn, L, sel, y1, y2, y3, mem, off, defect=None):
    """YMM3 after the instruction. `defect` names a wrong model."""
    b = mem >> (8 * (off & ~15 if defect == "aligned" else off)) & ((1 << L) - 1)
    if defect == "one-lane" and L == 256:
        b = b & M128 | (b & M128) << 128
    a = y1
    if defect == "inverted":
        a, b = b, a
    if defect == "src2-register":
        b = y2
    w = {**IMM, **VAR}[mn][1]
    if mn in IMM:
        repeat = (mn == "vpblendw") ^ (defect == "other-lane-rule")
        per = 128 // w
        out = pick(w, a, b, lambda i: sel >> (i % per + (0 if repeat else 4 * (i // per))) & 1, L)
    else:
        m = (y1, y2, y3)[{"mask-is-src1": 1, "mask-is-dst": 3}.get(defect, sel) - 1]
        g = 8 if defect == "bytewise" else w
        out = pick(g, a, b, lambda i: m >> (g * i + (0 if defect == "low-bit" else g - 1)) & 1, L)
    if defect == "low-lane-only":
        out &= M128
    if defect == "keep-upper" and L == 128:
        out |= y3 >> 128 << 128
    return out


def textbook(mn, L, sel, y1, y2, y3, mem, off):
    """The same from byte lists."""
    n = {**IMM, **VAR}[mn][1] // 8
    a, b = y1.to_bytes(32, "little"), mem.to_bytes(64, "little")[off:off + L // 8]
    m = (y1, y2, y3)[sel - 1].to_bytes(32, "little") if mn in VAR else b""
    out = b""
    for e in range(L // 8 // n):
        on = m[n * e + n - 1] >= 128 if mn in VAR else sel // 2 ** (e % 8) % 2 == 1
        out += (b if on else a)[n * e:n * e + n]
    return int.from_bytes(out, "little")


WRONG = [("keep-upper", "VEX.128 keeps DEST[255:128]"), ("low-lane-only", "VEX.256 writes the low lane only"), ("inverted", "the select inverted"),
         ("other-lane-rule", "VPBLENDD's and VPBLENDW's rules for the high lane exchanged"), ("aligned", "the operand read from the address rounded down to 16"),
         ("one-lane", "16 bytes read for both lanes"), ("src2-register", "the second source read from YMM2"), ("low-bit", "the mask's LOW bit"),
         ("bytewise", "the FP blends at byte granularity"), ("mask-is-src1", "the mask always YMM1"), ("mask-is-dst", "the mask always the destination")]


def applies(mn, L, sel, defect):
    if defect in ("low-bit", "bytewise", "mask-is-src1", "mask-is-dst"):
        return mn in VAR and not (defect == "bytewise" and mn == "vpblendvb") and sel != {"mask-is-src1": 1, "mask-is-dst": 3}.get(defect)
    return {"keep-upper": L == 128, "low-lane-only": L == 256, "one-lane": L == 256, "other-lane-rule": L == 256 and mn in IMM}.get(defect, True)


ROWS = []   # (name, fn, mn, L, sel, y1, y2, y3, f, rax, mem, off, w3)


def build():
    ROWS.clear()
    for fn, mn, L, sel, _bs in OPS:
        for i, off in enumerate(OFFS):
            name = "%s_s%d" % (fn[2:], i)
            rnd = random.Random("row_%s" % name)
            y1, y2, y3 = (rnd.getrandbits(256) | 1 | 1 << 128 for _ in range(3))
            mem, rax = rnd.getrandbits(512), rnd.getrandbits(64) | 1 << 63
            got = rule(mn, L, sel, y1, y2, y3, mem, off)
            if got != textbook(mn, L, sel, y1, y2, y3, mem, off):
                raise SystemExit("⛔ the two derivations disagree on %s" % name)
            ROWS.append((name, fn, mn, L, sel, y1, y2, y3, ARITH if i % 2 else 0, rax, mem, off, got))


def disagreements(defect):
    return [r[0] for r in ROWS if rule(*r[2:8], r[10], r[11], defect) != r[12]]


def q(v, n):
    return ", ".join("0x%016xULL" % (v >> (64 * i) & M64) for i in range(n))


def att(mn, L, sel):
    r = "%xmm" if L == 128 else "%ymm"
    return "%s %s, (%%rbx), %s1, %s3" % (mn, "$0x%02x" % sel if mn in IMM else "%s%d" % (r, sel), r, r)


def asm():
    src = open(os.path.join(HERE, "vexsiln_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = ["/* hwprobe/vexsilbm_ops.S — D609 set CR: the VEX blends with a memory second source (VEX.128 and VEX.256), one function per imm8 or mask register, in D361's frame\n"
           "   (`vexsile_ops.S`, copied below unchanged from `vexsiln_ops.S`), so `vexsile_probe.c` runs them against `vexsilbm_rows.h`. GENERATED by `mk_vexsilbm_rows.py --asm`;\n"
           "   its selftest refuses a committed copy that differs, and the probe refuses the run unless each function's bytes are the declared ones. */\n\n", src[a:src.index("\n", z) + 1]]
    for fn, mn, L, sel, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-44s/* %s */\n        POST\n" % (fn, fn, att(mn, L, sel), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def selftest():
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    say(len({o[0] for o in OPS}) == len(OPS) == 42 and len({r[0] for r in ROWS}) == len(ROWS) == 3 * len(OPS), "%d functions, %d rows, every name its own; every row derived twice, equal" % (len(OPS), len(ROWS)))
    say({(o[1], o[2]) for o in OPS} == {(m, L) for m in (*IMM, *VAR) for L in (128, 256)}, "all six blends at both lengths")
    got = OA.encode_forms([att(*o[1:4]) for o in OPS])
    say(all(got[att(*o[1:4])] == o[4] for o in OPS), "the SDM derivation gives clang's bytes for all %d functions" % len(OPS))
    say(all(i >> 4 != i & 15 for i in IMMS) and all({i >> b & 1 for i in IMMS} == {0, 1} for b in range(8)), "every imm8's nibbles differ, and each of its bits is both clear and set over the four")
    say(all(0 < n < 15 for i in IMMS for n in (i >> 4, i & 15)), "and neither nibble takes one source alone")
    for name, what in WRONG:
        mine, d = [o for o in OPS if applies(*o[1:4], name)], set(disagreements(name))
        blind = [o[0] for o in mine if not any(r[0] in d for r in ROWS if r[1] == o[0])]
        say(mine and not blind, "%s (%s) is red on a row of every function it applies to (%d)%s" % (name, what, len(mine), ", blind: %s" % blind[:3] if blind else ""))
    say({PLANT_ROW, PLANT_HI} <= {r[0] for r in ROWS}, "the two plants' rows exist")
    try:
        committed = open(os.path.join(HERE, "vexsilbm_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsilbm_ops.S equals `--asm`")
    yml = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "DIFF %s " % PLANT_HI in yml and "mk_vexsilbm_rows.py --reach" in yml and "REFUSED %s:" % OPS[0][0] in yml, "hwprobe.yml runs set CR: both plants and the op plant named, the wrong rules refused")
    print("✅ mk_vexsilbm_rows selftest" if ok else "⛔ mk_vexsilbm_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--asm" in argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in argv:
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in argv:
        bad = 0
        for name, what in WRONG:
            n = len(disagreements(name))
            print("%-16s %-64s disagrees on %3d of %d rows" % (name, what, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    print("/* GENERATED by hwprobe/mk_vexsilbm_rows.py %s. Do not edit. */" % " ".join(argv))
    for fn, *_ in OPS:
        print("void %s(struct xio *);\nextern const unsigned char %s_at[];" % (fn, fn))
    print("static const struct xrow XROWS[] = {")
    for name, fn, _mn, _L, _s, y1, y2, y3, f, rax, mem, off, w3 in ROWS:
        if "--plant" in argv and name == PLANT_ROW:
            w3 ^= 1 << 128
        if "--plant-hi" in argv and name == PLANT_HI:
            w3 |= y3 >> 128 << 128
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%04x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x%04x},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, MX, rax, q(mem, 8), off, q(w3, 4), rax, MX))
    print("};\nstatic const struct xop XOPS[] = {")
    for i, (fn, _mn, _L, _s, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in argv and i == 0:
            bb[-1] ^= 1
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
