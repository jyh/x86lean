#!/usr/bin/env python3
"""hwprobe/mk_mmxmov_rows.py — D436 B4, set AJ: MOVQ2DQ and MOVDQ2Q's VALUES, the rows the x86-64 referee runs
(`mmxmov_probe.c`), with expectations DERIVED HERE (never from x86isa, never from x86lean). Their x87 transition is
`mmx87_probe.c`'s `movq2dq_j7` / `movdq2q_j7` (D436 §10); this set reads the registers.

THE RULE (SDM Vol. 2B MOVQ2DQ, MOVDQ2Q):
  movq2dq %mm1, %xmm0   XMM0[63:0] <- MM1; XMM0[127:64] <- 0; YMM0[255:128] KEPT (a legacy SSE instruction)
  movdq2q %xmm1, %mm0   MM0 <- XMM1[63:0]
Each row preloads all of YMM0 (or MM0) with a value that differs from the expectation in every region the rule names,
so a form that kept 127:64, zeroed 255:128, read the wrong quadword or wrote nothing is seen. THE SECOND DERIVATION is
byte-wise (a 32-byte buffer: the eight bytes of MM1, eight zero bytes, then the preload's bytes 16-31), and `build`
REFUSES a row on which the two differ. CONTROL rows run `movq %mm1, %mm0` (a differential form): the probe REFUSES
(exit 2) if one disagrees.

Usage: mk_mmxmov_rows.py [--plant | --reach | --selftest]   writes C rows on stdout
  --plant     flips bit 0 of one movq2dq expectation's low quadword: exactly that row must disagree (exit 1)
  --reach     per named wrong rule, how many rows it disagrees on (every count must be non-zero)
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
PLANT_ROW = "movq2dq_s3"
VALS = [0, M64, 1 << 63, 0x0123456789abcdef, 0xfedcba9876543210, 0x00000000ffffffff, 0xffffffff00000000]


def rule(op, ymm, mm, xmm):
    """(YMM0 after, MM0 after) — the bit rule."""
    if op == "movq2dq":
        return (ymm & ~M128) | mm, None
    if op == "movdq2q":
        return None, xmm & M64
    return None, mm                                     # the control: movq %mm1, %mm0


def bytewise(op, ymm, mm, xmm):
    """The same, by bytes."""
    yb = ymm.to_bytes(32, "little")
    if op == "movq2dq":
        return int.from_bytes(mm.to_bytes(8, "little") + bytes(8) + yb[16:], "little"), None
    if op == "movdq2q":
        return None, int.from_bytes(xmm.to_bytes(16, "little")[:8], "little")
    return None, mm


WRONG = [("(m) movq2dq keeping 127:64", lambda op, y, m, x: ((y & ~M64) | m, None) if op == "movq2dq" else rule(op, y, m, x)),
         ("(n) movq2dq zeroing YMM 255:128", lambda op, y, m, x: (m, None) if op == "movq2dq" else rule(op, y, m, x)),
         ("(q) movdq2q reading the high quadword",
          lambda op, y, m, x: (None, x >> 64) if op == "movdq2q" else rule(op, y, m, x))]

ROWS = []   # (name, op, ymm, mm, xmm, mm0_pre, want_ymm, want_mm)


def build():
    ROWS.clear()
    rng = random.Random(436200)
    for op, n in (("movq2dq", 12), ("movdq2q", 12), ("ctrl", 4)):
        for i in range(n):
            mm = VALS[i] if i < len(VALS) else rng.getrandbits(64)
            ymm = rng.getrandbits(256) | (1 << 255) | (1 << 127) | (1 << 64)
            xmm = (rng.getrandbits(64) << 64) | (VALS[(i + 3) % len(VALS)] if i < len(VALS) else rng.getrandbits(64))
            if op == "movdq2q" and (xmm >> 64) == (xmm & M64):
                xmm ^= 1 << 64
            pre = rng.getrandbits(64) | 1
            if op == "movdq2q" and pre == xmm & M64:
                pre ^= 2
            if op == "ctrl" and pre == mm:
                pre ^= 2
            r, t = rule(op, ymm, mm, xmm), bytewise(op, ymm, mm, xmm)
            if r != t:
                raise SystemExit("mk_mmxmov_rows: ⛔ %s_s%d: the rule gives %s, the bytes %s" % (op, i, r, t))
            wy = r[0] if r[0] is not None else ymm
            wm = r[1] if r[1] is not None else 0
            ROWS.append(("%s_s%d" % (op, i), op, ymm, mm, xmm, pre, wy, wm))


def disagreements(f):
    out = []
    for name, op, ymm, mm, xmm, _pre, wy, wm in ROWS:
        y, m = f(op, ymm, mm, xmm)
        if (op == "movq2dq" and y != wy) or (op != "movq2dq" and m != wm):
            out.append(name)
    return out


def q(v, n):
    return ", ".join("0x%016xULL" % ((v >> (64 * i)) & M64) for i in range(n))


def main(argv):
    P.strict_flags(__file__, argv)
    build()
    if "--reach" in argv or "--selftest" in argv:
        bad = 0
        for label, f in WRONG:
            n = len(disagreements(f))
            print("  %s %-40s disagrees on %d of %d rows" % ("✔" if n else "⛔", label, n, len(ROWS)))
            bad += n == 0
        if "--selftest" in argv:
            ok = not bad and any(r[0] == PLANT_ROW for r in ROWS) and len(ROWS) == 28
            print("  %s %d rows, the bit rule and the bytes agree on every one; --plant's row %s exists" % (
                "✔" if ok else "✖", len(ROWS), PLANT_ROW))
            print("✅ mk_mmxmov_rows selftest" if ok else "⛔ mk_mmxmov_rows selftest FAILED")
            return 0 if ok else 1
        return 1 if bad else 0
    plant = "--plant" in argv
    print("/* GENERATED by hwprobe/mk_mmxmov_rows.py%s. Do not edit by hand. */" % (" --plant" if plant else ""))
    print("enum { OP_MOVQ2DQ, OP_MOVDQ2Q, OP_CTRL };")
    print("typedef struct { const char *name; int op; unsigned long long ymm[4], mm, xmm[2], pre, wy[4], wm; } row_t;")
    print("static const row_t ROWS[] = {")
    for name, op, ymm, mm, xmm, pre, wy, wm in ROWS:
        if plant and name == PLANT_ROW:
            wy ^= 1
        print('  {"%s", OP_%s, {%s}, 0x%016xULL, {%s}, 0x%016xULL, {%s}, 0x%016xULL},' % (
            name, op.upper(), q(ymm, 4), mm, q(xmm, 2), pre, q(wy, 4), wm))
    print("};")
    print("#define N_ROWS (sizeof ROWS / sizeof ROWS[0])")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
