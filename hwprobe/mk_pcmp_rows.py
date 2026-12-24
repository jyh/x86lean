#!/usr/bin/env python3
"""hwprobe/mk_pcmp_rows.py — D438 set AM: the SSE4.2 string compares the corpus reads (PCMPISTRI at imm8 0x1a, 0x3a,
0x02, 0x12; PCMPISTRM at 0x02; PCMPESTRI at 0x00), register and memory forms, refereed by SILICON alone (x86isa refuses
every one, D438 §1). Set AF's probe (`vexfp_probe.c`, its rows header renamed) runs `pcmp_ops.S` in its own frame:

  XMM1 = the FIRST operand (the frame's YMM1), XMM2 = the SECOND (YMM2's low half) or RBX = &mem[off] (the m128, at an
  offset that is NOT 16-byte aligned on most rows: these instructions carry no alignment rule), XMM0 = the frame's YMM3
  (PCMPISTRM's output, compared in all 256 bits), RAX = the frame's RAX (PCMPESTRI's first length), RDX = YMM2 bits
  191:128 (its second length), RCX = -1 before the instruction and stored to the frame's RAX-out slot after it (the index,
  and the zero-extension of the ECX write), the six arithmetic flags in and out.

Every row is derived twice: by D438 §2's rule (`rule`, the textbook of step (a)) and by a string-function reading of the
index (`libc_index`: strcmp's first difference, strpbrk's first member, strspn's first non-member). The arms are wrong
rules; each must disagree with the right one on at least one row (`--reach`).

THE NEAR ROWS (D712). An explicit length above 16 is 16. A model that lets it be 17 reads one byte past the first operand, a 0, and matches a 0 byte of the second; the drawn
rows never put a length above 16 beside a first operand without a 0 and a second with one. Two rows more for each PCMPESTRI function do, after every older row.

THE LATE FUNCTIONS (D718), NOT corpus shapes: a polarity where format and aggregation are 0 (imm8 0x10 and 0x30), and imm8[7], which the SDM calls reserved, set
beside each kind of answer (0x90, 0x9a, 0x82, 0x80). Eight rows each, after the near rows, on streams of their own, the deciding elements placed and not drawn.

Usage: mk_pcmp_rows.py [--plant | --plant-op | --summary | --reach | --asm | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

ARITH = 0x8d5
M64 = (1 << 64) - 1
SENT = M64                      # RCX before the instruction
PLANT_ROW = "x_istri1a_r_s3"

# (function, mnemonic, imm8, kind, shape, bytes from clang via oracle_availability.encode_forms)
OPS = [
    ("x_istri1a_r", "pcmpistri", 0x1a, "i", "r", "660f3a63ca1a"),
    ("x_istri1a_m", "pcmpistri", 0x1a, "i", "m", "660f3a630b1a"),
    ("x_istri3a_r", "pcmpistri", 0x3a, "i", "r", "660f3a63ca3a"),
    ("x_istri02_r", "pcmpistri", 0x02, "i", "r", "660f3a63ca02"),
    ("x_istri02_m", "pcmpistri", 0x02, "i", "m", "660f3a630b02"),
    ("x_istri12_r", "pcmpistri", 0x12, "i", "r", "660f3a63ca12"),
    ("x_istri12_m", "pcmpistri", 0x12, "i", "m", "660f3a630b12"),
    ("x_istrm02_r", "pcmpistrm", 0x02, "m", "r", "660f3a62ca02"),
    ("x_estri00_r", "pcmpestri", 0x00, "e", "r", "660f3a61ca00"),
    ("x_estri00_m", "pcmpestri", 0x00, "e", "m", "660f3a610b00"),
    ("x_istri10_r", "pcmpistri", 0x10, "i", "r", "660f3a63ca10"),
    ("x_istri30_r", "pcmpistri", 0x30, "i", "r", "660f3a63ca30"),
    ("x_istri90_r", "pcmpistri", 0x90, "i", "r", "660f3a63ca90"),
    ("x_istri9a_r", "pcmpistri", 0x9a, "i", "r", "660f3a63ca9a"),
    ("x_istrm82_r", "pcmpistrm", 0x82, "m", "r", "660f3a62ca82"),
    ("x_estri80_r", "pcmpestri", 0x80, "e", "r", "660f3a61ca80"),
]
LATE = OPS[-6:]
# a late function's rows: the two lengths, and the first and the last element that decide (None: no element does)
PLACED = ((16, 16, 0, 9), (16, 16, 3, 15), (16, 16, 7, 8), (9, 16, 11, 14), (16, 12, 5, 10), (5, 9, 2, 4), (0, 7, None, None), (16, 16, None, None))


def ilen(bs):
    return next((i for i in range(16) if bs[i] == 0), 16)


def elen(r):
    v = r & 0xFFFFFFFF
    if v >> 31:
        v -= 1 << 32
    return min(16, abs(v))


def rule(imm, A, B, la, lb, defect=None):
    """D438 §2's rule over byte lists A (first operand) and B (second): (IntRes2, index, CF, ZF, SF, OF)."""
    agg, pol = (imm >> 2) & 3, imm // 17 & 3 if defect == "pol-div17" else (imm >> 4) % 5 if defect == "pol-mod5" else (imm >> 4) & 3
    r1 = 0
    for j in range(16):
        if agg == 0:
            n = 16 if defect == "any-ignores-la" else la
            hit = j < lb and any(A[i] == B[j] for i in range(n))
        else:
            va, vb = j < la, j < lb
            both_invalid = False if defect == "each-no-both-invalid" else True
            hit = (A[j] == B[j]) if (va and vb) else (both_invalid if (not va and not vb) else False)
        r1 |= int(hit) << j
    if pol == 1 or (pol == 3 and defect == "masked-as-negative"):
        r2 = r1 ^ 0xFFFF
    elif pol == 3:
        r2 = r1 ^ ((1 << lb) - 1)
    else:
        r2 = r1
    none = 0 if defect == "ecx-zero-when-none" else 16
    idx = next((j for j in (range(15, -1, -1) if defect == "bit7-as-bit6" and imm & 0x80 else range(16)) if (r2 >> j) & 1), none)
    zf, sf = int(lb < 16), int(la < 16)
    if defect == "zf-sf-exchanged":
        zf, sf = sf, zf
    return r2, idx, int(r2 != 0), zf, sf, r2 & 1


def libc_index(imm, A, B, la, lb):
    """The index by string-function semantics, written apart from `rule` (D438 §0's readings of the five imm8 values; D718: bit 7 says nothing)."""
    imm %= 128
    if imm == 0x1a:                               # strcmp: the first difference; both strings ended is no difference
        for i in range(16):
            va, vb = i < la, i < lb
            if not va and not vb:
                return 16
            if va != vb or A[i] != B[i]:
                return i
        return 16
    if imm == 0x3a:                               # masked: B live and (A ended or differs), or both ended
        for i in range(16):
            va, vb = i < la, i < lb
            if (vb and (not va or A[i] != B[i])) or (not va and not vb):
                return i
        return 16
    member = set(A[:la])
    if imm in (0x02, 0x00):                       # strpbrk: the first element of B that is in A's set
        return next((j for j in range(lb) if B[j] in member), 16)
    if imm in (0x12, 0x10):                       # strspn: the first position that is NOT a member (B's end counts)
        return next((j for j in range(16) if j >= lb or B[j] not in member), 16)
    if imm == 0x30:                               # the same, masked: B's end is no answer
        return next((j for j in range(lb) if B[j] not in member), 16)
    raise ValueError(hex(imm))


WRONG = [
    ("equal each without the both-invalid rule", "each-no-both-invalid"),
    ("masked negative read as negative", "masked-as-negative"),
    ("ZF and SF exchanged", "zf-sf-exchanged"),
    ("ECX = 0 when nothing matches", "ecx-zero-when-none"),
    ("equal any reads A past its length", "any-ignores-la"),
    ("the explicit length read without its absolute value", "elen-no-abs"),
    ("AF and PF kept from the input flags", "afpf-kept"),
    ("an explicit length saturated at 17, not 16 (D712)", "elen-17"),
    ("the polarity from imm8 divided by 17, not 16 (D718)", "pol-div17"),
    ("the polarity from bits 7:4 modulo 5, not 4 (D718)", "pol-mod5"),
    ("imm8[7] read as imm8[6]: the last index, not the first (D718)", "bit7-as-bit6"),
]

ROWS = []


def lens_of(kind, A, B, rax, rdx, defect=None):
    if kind == "e":
        if defect == "elen-no-abs":
            def e(r):
                v = r & 0xFFFFFFFF
                return 0 if v >> 31 else min(16, v)
            return e(rax), e(rdx)
        if defect == "elen-17":
            return tuple(17 if elen(r) == 16 and r & 0xFFFFFFFF not in (16, 0xFFFFFFF0) else elen(r) for r in (rax, rdx))
        return elen(rax), elen(rdx)
    return ilen(A), ilen(B)


def outputs(op, A, B, rax, rdx, y3, f, defect=None):
    _fn, _mn, imm, kind, _s, _bs = op
    la, lb = lens_of(kind, A, B, rax, rdx, defect)
    r2, idx, cf, zf, sf, of = rule(imm, *((A + [0], B + [0]) if defect == "elen-17" else (A, B)), la, lb, defect)      # past its 16 bytes a register reads 0
    wf = cf | (zf << 6) | (sf << 7) | (of << 11)
    if defect == "afpf-kept":
        wf |= f & 0x14
    if kind == "m":
        w3 = ((y3 >> 128) << 128) | r2
        wrcx = SENT
    else:
        w3 = y3
        wrcx = idx
    return w3, wrcx, wf


def le(bs):
    return sum(b << (8 * i) for i, b in enumerate(bs))


def build():
    ROWS.clear()
    rnd = random.Random(4381)
    alpha = [0x61, 0x62, 0x63, 0x80, 0xFF]
    nulls = [None, 0, 1, 7, 15]
    lens = [0, 1, 5, 15, 16, 17, 100, -1, -15, -16, -17, -(1 << 31), (1 << 31) - 1]
    offs = [1, 7, 33, 16, 47, 3]

    def placed(op, rnd):
        """The pairs of a late function. Two elements of B decide: they differ from A's (equal each), are no member (a negative polarity), or are the only members."""
        _fn, _mn, imm, kind, _s, _bs = op
        for la, lb, p, last in PLACED:
            A = [rnd.choice((0x61, 0x62, 0x63)) for _ in range(16)]
            if imm & 0x0c:
                B = [rnd.choice((0x80, 0xFF)) if j in (p, last) else a for j, a in enumerate(A)]
            else:
                B = [rnd.choice(A[:la] or A) if (j in (p, last)) != bool(imm & 0x10) else rnd.choice((0x80, 0xFF)) for j in range(16)]
            if kind != "e":
                A, B = [x[:n] + [0] + x[n + 1:] if n < 16 else x for x, n in ((A, la), (B, lb))]
            yield A, B, rnd.getrandbits(32) << 32 | la, -lb & M64

    def drawn(op, rnd, late=False):
        """The rows of the older pattern, or those of a late function."""
        fn, mn, imm, kind, shape, _bs = op
        pairs = list(placed(op, rnd)) if late else []
        if late:
            pass
        elif kind in ("i", "m"):
            for na in nulls:
                for nb in nulls:
                    A = [rnd.choice(alpha) for _ in range(16)]
                    if imm in (0x1a, 0x3a):           # equal each: B is A with one change, or A itself
                        B = list(A)
                        k = rnd.randrange(17)
                        if k < 16:
                            B[k] = rnd.choice([x for x in alpha if x != A[k]])
                    else:
                        B = [rnd.choice(alpha) for _ in range(16)]
                    if na is not None:
                        A[na] = 0
                    if nb is not None:
                        B[nb] = 0
                    pairs.append((A, B, rnd.getrandbits(32), rnd.getrandbits(64)))
            pairs.append(([0x80 + i for i in range(16)], [0x80 + i for i in range(16)], 0, 0))
        else:
            for k in range(26):
                A = [rnd.choice(alpha + [0]) for _ in range(16)]
                B = [rnd.choice(alpha + [0]) for _ in range(16)]
                ra = lens[k % len(lens)] & 0xFFFFFFFF
                rd = lens[(k * 5 + 3) % len(lens)] & M64
                pairs.append((A, B, ra | (rnd.getrandbits(32) << 32), rd))
        for s, (A, B, rax, rdx) in enumerate(pairs):
            y1 = (rnd.getrandbits(128) << 128) | le(A)
            mem = rnd.getrandbits(512)
            off = offs[s % len(offs)] if shape == "m" else 0
            if shape == "m":
                mem = (mem & ~(((1 << 128) - 1) << (8 * off))) | (le(B) << (8 * off))
                low2 = rnd.getrandbits(128)
            else:
                low2 = le(B)
            y2 = (rnd.getrandbits(64) << 192) | ((rdx & M64) << 128) | low2
            y3 = rnd.getrandbits(256)
            f = ARITH if s % 2 else 0
            w3, wrcx, wf = outputs(op, A, B, rax, rdx, y3, f)
            ROWS.append(("%s_s%d" % (fn, s), op, A, B, rax, rdx, y1, y2, y3, f, mem, off, w3, wrcx, wf))
    for op in OPS:
        if op not in LATE:
            drawn(op, rnd)
    for op in OPS:
        if op[3] != "e" or op in LATE:
            continue
        rnd = random.Random("near_" + op[0])                              # after every older row, from a stream of its own
        for i, (ra, rd) in enumerate(((17, 16), (-17 & 0xFFFFFFFF, 17))):
            A, B = [rnd.randrange(1, 128) for _ in range(16)], [rnd.randrange(128, 256) for _ in range(16)]
            for k in rnd.sample(range(16), 3):
                B[k] = 0
            off = (7, 16)[i] if op[4] == "m" else 0
            y1, mem, low2 = rnd.getrandbits(128) << 128 | le(A), rnd.getrandbits(512), rnd.getrandbits(128)
            if op[4] == "m":
                mem = mem & ~(((1 << 128) - 1) << (8 * off)) | le(B) << (8 * off)
            else:
                low2 = le(B)
            rax, y2, y3, f = ra | rnd.getrandbits(32) << 32, rnd.getrandbits(64) << 192 | rd << 128 | low2, rnd.getrandbits(256), ARITH if i else 0
            ROWS.append(("%s_near%d" % (op[0], i), op, A, B, rax, rd, y1, y2, y3, f, mem, off) + outputs(op, A, B, rax, rd, y3, f))
    for op in LATE:
        drawn(op, random.Random("late_" + op[0]), True)


def disagreements(defect):
    out = []
    for name, op, A, B, rax, rdx, _y1, _y2, y3, f, _mem, _off, w3, wrcx, wf in ROWS:
        if outputs(op, A, B, rax, rdx, y3, f, defect) != (w3, wrcx, wf & ARITH):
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
        movq %rdi, %r11;          \
        leaq 256(%r11), %rbx;     \
        addq 240(%r11), %rbx;     \
        subq $8, %rsp;            \
        stmxcsr (%rsp);           \
        vmovdqu 0(%r11), %ymm1;   \
        vmovdqu 32(%r11), %ymm2;  \
        vmovdqu 64(%r11), %ymm0;  \
        ldmxcsr 208(%r11);        \
        movq 224(%r11), %rax;     \
        movq 48(%r11), %rdx;      \
        movq $-1, %rcx;           \
        pushfq;                   \
        popq %r10;                \
        andq $-0x8d6, %r10;       \
        movq 192(%r11), %rsi;     \
        andq $0x8d5, %rsi;        \
        orq %rsi, %r10;           \
        pushq %r10;               \
        popfq

#define POST                      \
        pushfq;                   \
        popq %r10;                \
        movq %r10, 200(%r11);     \
        stmxcsr 216(%r11);        \
        movq %rcx, 232(%r11);     \
        vmovdqu %ymm1, 96(%r11);  \
        vmovdqu %ymm2, 128(%r11); \
        vmovdqu %ymm0, 160(%r11); \
        ldmxcsr (%rsp);           \
        addq $8, %rsp;            \
        vzeroupper;               \
        popq %rbx;                \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):
"""


def asm_line(op):
    _fn, mn, imm, _k, shape, _bs = op
    return "%s $0x%02x, %s, %%xmm1" % (mn, imm, "%xmm2" if shape == "r" else "(%rbx)")


def asm():
    out = ["/* hwprobe/pcmp_ops.S — D438 set AM: PCMPISTRI (imm8 0x1a, 0x3a, 0x02, 0x12), PCMPISTRM (0x02) and PCMPESTRI",
           "   (0x00), register and memory, in set AM's frame (see mk_pcmp_rows.py): XMM1 = the first operand, XMM2 or",
           "   RBX = &mem[off] the second, XMM0 = YMM3's slot, RAX and RDX the explicit lengths, RCX = -1 before and stored to",
           "   the RAX-out slot after. GENERATED by `mk_pcmp_rows.py --asm`; its selftest refuses a committed copy that",
           "   differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */",
           "", PRE_POST]
    for op in OPS:
        fn, *_r, bs = op
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-36s/* %s */" % (asm_line(op), " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))),
                "        POST", ""]
    return "\n".join(out)


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    lines = {op[0]: asm_line(op) for op in OPS}
    got = OA.encode_forms(list(lines.values()))
    bad = [op[0] for op in OPS if got[lines[op[0]]] != op[5]]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad) if bad else ""))
    build()
    say(len(ROWS) > 250, "%d rows over %d functions" % (len(ROWS), len(OPS)))
    # the second derivation: the index by string-function semantics, on every index-producing row
    mism = []
    for name, op, A, B, rax, rdx, *_r in ROWS:
        _fn, _mn, imm, kind, _s, _bs = op
        if kind == "m":
            continue
        la, lb = lens_of(kind, A, B, rax, rdx)
        if rule(imm, A, B, la, lb)[1] != libc_index(imm, A, B, la, lb):
            mism.append(name)
    say(not mism, "the string-function reading of the index equals the rule on every PCMPxSTRI row%s" %
        ((": %s" % mism[:4]) if mism else ""))
    for label, d in WRONG:
        n = len(disagreements(d))
        say(n > 0, "%s disagrees on %d rows" % (label, n))
    say(disagreements("elen-17") == [r[0] for r in ROWS if "_near" in r[0]] and len(disagreements("elen-17")) == 4, "a length of 17 is refused by the four near rows and by no other (D712)")
    for d in ("pol-div17", "pol-mod5", "bit7-as-bit6"):
        got = {n.rsplit("_s", 1)[0] for n in disagreements(d)}
        say(got and got <= {op[0] for op in LATE}, "%s is refused by late functions alone (D718): %s" % (d, " ".join(sorted(got))))
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    unaligned = sum(1 for r in ROWS if r[1][4] == "m" and r[11] % 16)
    say(unaligned > 0, "%d memory rows address an UNALIGNED m128" % unaligned)
    reach = {}
    for r in ROWS:
        reach.setdefault(r[1][0], set()).add(r[13] if r[1][3] != "m" else r[12] & 0xFFFF)
    say(all(len(v) > 3 for v in reach.values()), "every function reaches more than three distinct results")
    try:
        committed = open(os.path.join(HERE, "pcmp_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed pcmp_ops.S equals `--asm`")
    print("✅ mk_pcmp_rows selftest" if ok else "⛔ mk_pcmp_rows selftest FAILED")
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
            print("%-16s %3d" % (op[0], sum(1 for r in ROWS if r[1][0] == op[0])))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv:
        zero = 0
        for label, d in WRONG:
            n = len(disagreements(d))
            print("%-56s disagrees on %4d of %d rows" % (label, n, len(ROWS)))
            zero += n == 0
        return 1 if zero else 0
    plant = "--plant" in sys.argv
    print("/* GENERATED by hwprobe/mk_pcmp_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    for op in OPS:
        print("void %s(struct xio *);" % op[0])
        print("extern const unsigned char %s_at[];" % op[0])
    print("static const struct xrow XROWS[] = {")
    for name, op, _A, _B, rax, _rdx, y1, y2, y3, f, mem, off, w3, wrcx, wf in ROWS:
        if plant and name == PLANT_ROW:
            wrcx ^= 1
        print('  {"%s", %s, {%s}, {%s}, {%s}, 0x%03x, 0x1f80, 0x%016xULL, {%s}, %d, {%s}, 0x%016xULL, 0x1f80, 0x%03x},' % (
            name, op[0], q(y1, 4), q(y2, 4), q(y3, 4), f, rax, q(mem, 8), off, q(w3, 4), wrcx, wf & ARITH))
    print("};")
    print("static const struct xop XOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(op[5])
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
