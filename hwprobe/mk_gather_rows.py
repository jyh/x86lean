#!/usr/bin/env python3
"""hwprobe/mk_gather_rows.py — D438 set AL: the AVX2 gathers the corpus reads, refereed by SILICON alone (x86isa refuses
every one, D438 §1), on a NEW probe (`gather_probe.c`): YMM0 the destination, YMM1 the index, YMM2 the mask, RBX = the
middle of a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56.

Every row is derived by D438 §2's rule (`gather`, step (a)'s textbook, D438 §12) over buffer offsets. Designed masks: all
set, none set, alternate elements, LOW bits only (no element taken), random, and alternate elements whose masked-OFF
indices are WILD (far outside the buffer): a masked-off element is not read, so it cannot fault. The arms are wrong rules;
each must disagree on at least one row (`--reach`).

Usage: mk_gather_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

M64 = (1 << 64) - 1
MID = 2048
PLANT_ROW = "x_vpgatherdd256_s1_s2"

# (function, kind, VEX.256, scale, displacement, asm, bytes from clang via oracle_availability.encode_forms)
OPS = [
    ("x_vpgatherdd256_s1", "dd", True, 1, 0, "vpgatherdd %ymm2, (%rbx,%ymm1,1), %ymm0", "c4e26d90040b"),
    ("x_vpgatherdd256_s1d", "dd", True, 1, 0x40, "vpgatherdd %ymm2, 0x40(%rbx,%ymm1,1), %ymm0", "c4e26d90440b40"),
    ("x_vpgatherdq256_s1", "dq", True, 1, 0, "vpgatherdq %ymm2, (%rbx,%xmm1,1), %ymm0", "c4e2ed90040b"),
    ("x_vpgatherdq256_s2", "dq", True, 2, 0, "vpgatherdq %ymm2, (%rbx,%xmm1,2), %ymm0", "c4e2ed90044b"),
    ("x_vgatherdpd256_s8", "dpd", True, 8, 0, "vgatherdpd %ymm2, (%rbx,%xmm1,8), %ymm0", "c4e2ed9204cb"),
    ("x_vgatherdpd128_s8", "dpd", False, 8, 0, "vgatherdpd %xmm2, (%rbx,%xmm1,8), %xmm0", "c4e2e99204cb"),
    ("x_vgatherdpd256_s1d", "dpd", True, 1, -0x10, "vgatherdpd %ymm2, -0x10(%rbx,%xmm1,1), %ymm0", "c4e2ed92440bf0"),
    ("x_vgatherqpd256_s8", "qpd", True, 8, 0, "vgatherqpd %ymm2, (%rbx,%ymm1,8), %ymm0", "c4e2ed9304cb"),
    ("x_vgatherqpd256_s1d", "qpd", True, 1, 0x40, "vgatherqpd %ymm2, 0x40(%rbx,%ymm1,1), %ymm0", "c4e2ed93440b40"),
    ("x_vgatherdps256_s1", "dps", True, 1, 0, "vgatherdps %ymm2, (%rbx,%ymm1,1), %ymm0", "c4e26d92040b"),
]
KINDS = {"dd": (False, False), "dq": (True, False), "dpd": (True, False), "qpd": (True, True), "dps": (False, False)}


def byte(k):
    return ((k * 0x9E3779B97F4A7C15) & M64) >> 56


def rd(off, nbytes):
    if off < 0 or off + nbytes > 4096:
        raise ValueError("an element outside the buffer: offset %d" % off)
    return sum(byte(off + k) << (8 * k) for k in range(nbytes))


def sext(v, w):
    return v - (1 << w) if v >> (w - 1) else v


def gather(kind, l256, scale, disp, dst, mask, idx, defect=None):
    dataQ, idxQ = KINDS[kind]
    wd, wi = (64 if dataQ else 32), (64 if idxQ else 32)
    n = (256 if l256 else 128) // max(wd, wi)
    out = dst if defect == "keep-upper" else dst & ((1 << (n * wd)) - 1)
    for j in range(n):
        bit = (mask >> (wd * j)) & 1 if defect == "mask-low-bit" else (mask >> (wd * j + wd - 1)) & 1
        if bit:
            raw = (idx >> (wi * j)) & ((1 << wi) - 1)
            ix = raw if defect == "index-zext" else sext(raw, wi)
            off = MID + ix * scale + disp
            if defect in ("mask-low-bit", "index-zext") and not (0 <= off <= 4096 - wd // 8):
                v = 0                              # a wrong rule may reach outside; it disagrees either way
            else:
                v = rd(off, wd // 8)
            out = (out & ~(((1 << wd) - 1) << (wd * j))) | (v << (wd * j))
        elif defect == "unmasked-zeroed":
            out &= ~(((1 << wd) - 1) << (wd * j))
    return out


WRONG = [
    ("the mask's LOW bit read, not its sign bit", "mask-low-bit"),
    ("the index zero-extended", "index-zext"),
    ("the bits above n x width kept", "keep-upper"),
    ("unmasked elements zeroed instead of kept", "unmasked-zeroed"),
]

ROWS = []


def build():
    ROWS.clear()
    rnd = random.Random(4383)
    for op in OPS:
        fn, kind, l256, scale, disp, _a, _bs = op
        dataQ, idxQ = KINDS[kind]
        wd, wi = (64 if dataQ else 32), (64 if idxQ else 32)
        n = (256 if l256 else 128) // max(wd, wi)
        for s in range(18):
            pat = s % 6
            sign = lambda js: sum(1 << (wd * j + wd - 1) for j in js)
            if pat == 0:
                mask = (1 << 256) - 1
            elif pat == 1:
                mask = 0
            elif pat == 2:
                mask = sign(range(0, 8, 2))
            elif pat == 3:
                mask = sum(((1 << (wd - 1)) - 1) << (wd * j) for j in range(256 // wd))
            elif pat == 4:
                mask = rnd.getrandbits(256)
            else:
                mask = sign(range(1, 8, 2))
            lanes = []
            for j in range(256 // wi):
                taken = j < n and (mask >> (wd * j + wd - 1)) & 1
                if pat == 5 and not taken:
                    v = rnd.choice([0x7FFFFFF0, -0x7FFFFFF0, 0x40000000])     # WILD: a masked-off element is not read
                else:
                    v = rnd.randrange(-120, 120)
                    if s % 3 == 2 and j % 2 and pat != 5:
                        v = lanes[-1] if lanes else v                         # a repeated index (never a wild one)
                lanes.append(v)
            idx = sum((v & ((1 << wi) - 1)) << (wi * j) for j, v in enumerate(lanes))
            y0 = rnd.getrandbits(256)
            w0 = gather(kind, l256, scale, disp, y0, mask, idx)
            f = 0x8d5 if s % 2 else 0
            ROWS.append(("%s_s%d" % (fn, s), op, y0, idx, mask, f, w0))


def disagreements(defect):
    out = []
    for name, op, y0, idx, mask, _f, w0 in ROWS:
        _fn, kind, l256, scale, disp, _a, _bs = op
        if gather(kind, l256, scale, disp, y0, mask, idx, defect) != w0:
            out.append(name)
    return out


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


PRE_POST = r"""#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                       \
        pushq %rbx;               \
        movq %rsi, %rbx;          \
        vmovdqu 0(%rdi), %ymm0;   \
        vmovdqu 32(%rdi), %ymm1;  \
        vmovdqu 64(%rdi), %ymm2;  \
        pushfq;                   \
        popq %r10;                \
        andq $-0x8d6, %r10;       \
        movq 192(%rdi), %rcx;     \
        andq $0x8d5, %rcx;        \
        orq %rcx, %r10;           \
        pushq %r10;               \
        popfq

#define POST                      \
        pushfq;                   \
        popq %r10;                \
        movq %r10, 200(%rdi);     \
        vmovdqu %ymm0, 96(%rdi);  \
        vmovdqu %ymm1, 128(%rdi); \
        vmovdqu %ymm2, 160(%rdi); \
        vzeroupper;               \
        popq %rbx;                \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):
"""


def asm():
    out = ["/* hwprobe/gather_ops.S — D438 set AL: the AVX2 gathers the corpus reads, in gather_probe.c's frame: YMM0 the",
           "   destination, YMM1 the index, YMM2 the mask, RBX = the middle of the probe's buffer. GENERATED by",
           "   `mk_gather_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
           "   unless each function's bytes are the ones the generator declares. */", "", PRE_POST]
    for fn, *_r, a, bs in OPS:
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-46s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    got = OA.encode_forms([op[5] for op in OPS])
    bad = [op[0] for op in OPS if got[op[5]] != op[6]]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad) if bad else ""))
    build()
    say(len(ROWS) == 18 * len(OPS), "%d rows over %d functions" % (len(ROWS), len(OPS)))
    for label, d in WRONG:
        n = len(disagreements(d))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    say(byte(0) == 0 and byte(1) == 0x9E, "the buffer's byte function: byte(0) = 0, byte(1) = 0x9e")
    took = sum(1 for r in ROWS if r[6] != (r[2] & ((1 << 256) - 1)))
    say(took > len(ROWS) // 2, "%d rows change the destination (an element is taken, or bits are zeroed)" % took)
    try:
        committed = open(os.path.join(HERE, "gather_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed gather_ops.S equals `--asm`")
    print("✅ mk_gather_rows selftest" if ok else "⛔ mk_gather_rows selftest FAILED")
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
            print("%-24s %3d" % (op[0], sum(1 for r in ROWS if r[1][0] == op[0])))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        zero = 0
        for label, d in WRONG:
            n = len(disagreements(d))
            print("%-48s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            zero += n == 0
        return 1 if zero else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_gather_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for op in OPS:
        print("void %s(struct gio *, unsigned char *);" % op[0])
        print("extern const unsigned char %s_at[];" % op[0])
    print("static const struct grow GROWS[] = {")
    for name, op, y0, idx, mask, f, w0 in ROWS:
        if plant and name == PLANT_ROW:
            w0 ^= 1
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, {%s}},' % (name, op[0], q(y0, 4), q(idx, 4), q(mask, 4), f, q(w0, 4)))
    print("};")
    print("static const struct gop GOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(op[6])
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
