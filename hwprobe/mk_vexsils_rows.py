#!/usr/bin/env python3
"""hwprobe/mk_vexsils_rows.py — D421: the NON-TEMPORAL STORES, the rows the x86-64 referee runs, with expectations DERIVED
HERE. D376's `mk_vexsili_rows.py` shape (an expected buffer), its forms, rules, seeds, offsets, plants and arms changed.

The forms (x86isa refuses all six by execution under both CR4 arms, D421 §6), every one a STORE of SRC = XMM1/YMM1:
  movntdq  %xmm1, (%rbx)     66 0F E7 /r           16 bytes, 16-byte aligned (#GP otherwise)
  movntps  %xmm1, (%rbx)     NP 0F 2B /r           16 bytes, 16-byte aligned
  vmovntdq %xmm1, (%rbx)     VEX.128.66.0F E7 /r   16 bytes, 16-byte aligned
  vmovntdq %ymm1, (%rbx)     VEX.256.66.0F E7 /r   32 bytes, 32-byte aligned
  vmovntps %xmm1, (%rbx)     VEX.128.0F 2B /r      16 bytes, 16-byte aligned
  vmovntps %ymm1, (%rbx)     VEX.256.0F 2B /r      32 bytes, 32-byte aligned
The probe is D371's (`vexsilf_probe.c`, compiled against `vexsils_rows.h`): YMM1/YMM2/YMM3, RAX, the six flags and a
64-byte buffer from the row (32-byte aligned in its struct), RBX = &mem[off], and an EXPECTED buffer, because the forms
write it.

THE RULE (SDM Vol. 2B MOVNTDQ, MOVNTPS; the non-temporal hint has no architectural effect in this model's state):
  STORE        mem[off : off + n] := SRC[8n - 1 : 0], n = 16 (legacy and VEX.128) or 32 (VEX.256)
  NO-OTHERS    flags, MXCSR (0x1F80), RAX, YMM1, YMM2 and YMM3 unchanged; the buffer unchanged outside the n bytes
`textbook` re-derives each row by splicing byte lists; every row must agree or the build refuses.

OFFSETS: aligned only (an unaligned store is #GP(0), a fault the probe cannot read as a value): 0, 16, 32, 48 for the
16-byte stores and 0, 32 for the 32-byte ones. The alignment rule itself is the model's existing `aligned` check.

THE BYTES are the SDM's encodings with ModRM 0B (reg XMM1, [RBX]): legacy 66 0F E7 0B and 0F 2B 0B; the VEX forms C5,
then R̄ vvvv̄ L pp with vvvv = 1111 (unused by a store), so F9/FD (pp 01) and F8/FC (pp 00), then E7 or 2B, then 0B.

Usage: mk_vexsils_rows.py [--plant | --plant-op | --plant-mem | --summary | --reach | --asm | --selftest]
  --plant      flips one bit INSIDE the stored 32 bytes of one VEX.256 row's expected buffer: exactly that row (exit 1)
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --plant-mem  flips one bit just PAST the 16 stored bytes of one movntdq row's expected buffer: exactly that row
  --reach      per named wrong rule, how many rows it disagrees on (every count must be non-zero)
  --asm        prints `vexsils_ops.S`
  --selftest   the bytes against clang's, every row's two derivations, the wrong rules' reach, the plants, the .S
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

M64 = (1 << 64) - 1
M512 = (1 << 512) - 1
N_CASES = 4
OFFS = {16: [0, 16, 32, 48], 32: [0, 32]}
PLANT_ROW = "vmovntdq256_c0_o32"
PLANT_MEM = "movntdq_c0_o16"

# (function, mnemonic, store length n, the assembler line, declared bytes)
OPS = [("x_movntdq", "movntdq", 16, "movntdq %xmm1, (%rbx)", "660fe70b"),
       ("x_movntps", "movntps", 16, "movntps %xmm1, (%rbx)", "0f2b0b"),
       ("x_vmovntdq128", "vmovntdq", 16, "vmovntdq %xmm1, (%rbx)", "c5f9e70b"),
       ("x_vmovntdq256", "vmovntdq", 32, "vmovntdq %ymm1, (%rbx)", "c5fde70b"),
       ("x_vmovntps128", "vmovntps", 16, "vmovntps %xmm1, (%rbx)", "c5f82b0b"),
       ("x_vmovntps256", "vmovntps", 32, "vmovntps %ymm1, (%rbx)", "c5fc2b0b")]


def mask(n):
    return (1 << (8 * n)) - 1


def rule(n, y1, mem, off):
    """The buffer after the store."""
    return (mem & ~(mask(n) << (8 * off)) & M512) | ((y1 & mask(n)) << (8 * off))


def le(v, k):
    return [(v >> (8 * i)) & 0xff for i in range(k)]


def un(bs):
    return sum(x << (8 * i) for i, x in enumerate(bs))


def textbook(n, y1, mem, off):
    m = le(mem, 64)
    return un(m[:off] + le(y1, 32)[:n] + m[off + n:])


def w_store_16(n, y1, mem, off):          # (a) a VEX.256 store of 16 bytes
    return rule(16, y1, mem, off)


def w_reversed(n, y1, mem, off):          # (b) the stored bytes reversed
    return (mem & ~(mask(n) << (8 * off)) & M512) | (un(le(y1, 32)[:n][::-1]) << (8 * off))


def w_store_32(n, y1, mem, off):          # (c) a 16-byte store writing the source's upper half too (32 bytes)
    return rule(32, y1, mem, off) if n == 16 and off + 32 <= 64 else rule(n, y1, mem, off)


def w_one_past(n, y1, mem, off):          # (d) one byte past the operand written (SRC's next byte)
    return rule(n + 1, y1, mem, off) if off + n < 64 else rule(n, y1, mem, off)


WRONG = [("(a) a VEX.256 store of 16 bytes", w_store_16), ("(b) the stored bytes reversed", w_reversed),
         ("(c) a 16-byte store writing 32", w_store_32), ("(d) one byte past the operand", w_one_past)]

ROWS = []   # (name, fn, n, y1, y2, y3, f, rax, mem, off, wmem)


def build():
    ROWS.clear()
    for k, (fn, mn, n, _line, _bs) in enumerate(OPS):
        rng = random.Random(421000 + k)
        for c in range(N_CASES):
            for off in OFFS[n]:
                y1 = rng.getrandbits(256) | 1 | (1 << 127) | (1 << 128) | (1 << 255)
                y2 = rng.getrandbits(256) | 1 | (1 << 128)
                y3 = rng.getrandbits(256) | 1 | (1 << 128)
                rax = rng.getrandbits(64) | (1 << 63)
                mem = rng.getrandbits(512) | 1 | (1 << 511)
                f = 0x8d5 if (c + off // 16) % 2 else 0
                length = "" if fn in ("x_movntdq", "x_movntps") else "128" if n == 16 else "256"
                name = "%s%s_c%d_o%d" % (mn, length, c, off)
                got = rule(n, y1, mem, off)
                if got != textbook(n, y1, mem, off):
                    raise SystemExit("mk_vexsils_rows: ⛔ row %s: the rule and the textbook disagree" % name)
                ROWS.append((name, fn, n, y1, y2, y3, f, rax, mem, off, got))


def disagreements(rl):
    return [r[0] for r in ROWS if rl(r[2], r[3], r[8], r[9]) != r[10]]


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


ASM_HEAD = r"""/* hwprobe/vexsils_ops.S — D421: the non-temporal stores (movntdq movntps vmovntdq vmovntps), one function per form
   and length, in D371's frame (`vexsilf_ops.S`, copied below unchanged), so `vexsilf_probe.c` runs them against
   `vexsils_rows.h`: SRC = XMM1/YMM1, RBX = &mem[off]; the buffer is read back and compared with an expected one.
   GENERATED by `mk_vexsils_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the
   run unless each function's bytes are the ones `mk_vexsils_rows.py` declares. */
"""


def asm():
    src = open(os.path.join(HERE, "vexsilf_ops.S"), encoding="utf-8").read()
    a, z = src.index("#ifdef __APPLE__"), src.index("#define AT(name)")
    out = [ASM_HEAD, "\n", src[a:src.index("\n", z) + 1]]
    for fn, _mn, _n, line, bs in OPS:
        out.append("\nFN(%s)\n        PRE\nAT(%s_at)\n        %-36s/* %s */\n        POST\n" % (
            fn, fn, line, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))))
    return "".join(out)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ✖ ") + what)
        ok = ok and c
    # clang's bytes (`clang -target x86_64-unknown-linux-gnu -c`, `objdump -d`, 2026-12-01; ModRM 0B = %xmm1/%ymm1, [rbx])
    clang = {"x_movntdq": "660fe70b", "x_movntps": "0f2b0b", "x_vmovntdq128": "c5f9e70b", "x_vmovntdq256": "c5fde70b",
             "x_vmovntps128": "c5f82b0b", "x_vmovntps256": "c5fc2b0b"}
    for fn, _mn, _n, _l, bs in OPS:
        say(clang.get(fn) == bs, "%s: the SDM derivation %s equals clang's %s" % (fn, bs, clang.get(fn)))
    build()
    want = N_CASES * sum(len(OFFS[n]) for _f, _m, n, _l, _b in OPS)
    say(len(ROWS) == want, "%d rows = %d cases × the aligned offsets of each form (want %d)" % (len(ROWS), N_CASES, want))
    say(all(r[9] % r[2] == 0 for r in ROWS), "every row's offset is aligned to its store length")
    say(all((r[3] >> 128) != 0 for r in ROWS), "every row's YMM1 upper half is non-zero, so a 32-byte write is read")
    for label, rl in WRONG:
        n = len(disagreements(rl))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    names = {r[0] for r in ROWS}
    say(PLANT_ROW in names and PLANT_MEM in names, "the plant rows %s and %s exist" % (PLANT_ROW, PLANT_MEM))
    try:
        committed = open(os.path.join(HERE, "vexsils_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed vexsils_ops.S equals `--asm`")
    print("✅ mk_vexsils_rows selftest" if ok else "⛔ mk_vexsils_rows selftest FAILED")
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
        for fn, *_ in OPS:
            print("%-20s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        bad = 0
        for label, rl in WRONG:
            n = len(disagreements(rl))
            print("%-40s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            bad += n == 0
        return 1 if bad else 0
    plant, plant_mem = "--plant" in sys.argv, "--plant-mem" in sys.argv
    print("/* GENERATED by hwprobe/mk_vexsils_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for fn, *_ in OPS:
        print("void %s(struct xio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct xrow XROWS[] = {")
    for name, fn, n, y1, y2, y3, f, rax, mem, off, wmem in ROWS:
        if plant and name == PLANT_ROW:
            wmem ^= 1 << (8 * (off + 20))          # inside the 32 stored bytes, in the upper half's
        if plant_mem and name == PLANT_MEM:
            wmem ^= 1 << (8 * (off + n))           # the first byte past the 16 stored ones
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, {%s}},' % (
            name, fn, q(y1, 4), q(y2, 4), q(y3, 4), f, rax, q(mem, 8), off, q(y3, 4), rax, q(wmem, 8)))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, (fn, _mn, _n, _l, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
