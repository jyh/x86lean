#!/usr/bin/env python3
"""hwprobe/mk_movmsk_rows.py — D433 step (c), set AE: the rows of `movmsk_probe.c`, derived from the SDM's rule (never typed).

The question. MOVMSKPS / MOVMSKPD and their VEX forms (SDM Vol. 2B) write a 32-bit GPR whose bit i is the SIGN BIT of the
source's lane i (32-bit lanes for PS, 64-bit for PD; 4/2 lanes at 128 bits, 8/4 at VEX.256), every higher bit 0, and the
64-bit register's upper half zeroed by the 32-bit write. ACL2 x86isa STALLS on all six forms (no RIP write; it reads the
source from ModRM.reg, D432 §1), so this set is their only referee.

Six functions in `movmsk_ops.S` (YMM1 the source, RAX the destination; YMM0 and RCX distinct, so x86isa's reversed reading,
source YMM0 and destination RCX, is a different row). Each expectation is computed twice, by `rule` (lane arithmetic) and
by `textbook` (the bit 7 of each lane's top byte, from byte lists), and `build` REFUSES a row on which they differ. Each of
D433 §4's wrong rules must be refused that way (`--refuse-wrong`) and must reach at least one row (`--reach`).

Usage: mk_movmsk_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --selftest]
  (none)          the rows header on stdout
  --plant         bit 0 of one row's expected RAX flipped: exactly that row must DIFF
  --plant-op      the first function's declared bytes with one bit flipped: the probe must REFUSE (exit 2)
  --summary       rows per function
  --reach         per wrong rule, how many rows it disagrees on
  --refuse-wrong  builds the rows under each wrong rule and shows `build` REFUSE it
  --selftest      hand cases, both derivations on every row, the refusals, the reach, the plant
"""
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
import portable as P  # noqa: E402

# (fn, lane bits, width bits, declared bytes) — the bytes clang assembles for movmsk_ops.S's lines (D432 §1's encodings).
OPS = [("x_movmskps", 32, 128, "0f50c1"), ("x_movmskpd", 64, 128, "660f50c1"),
       ("x_vmovmskps128", 32, 128, "c5f850c1"), ("x_vmovmskps256", 32, 256, "c5fc50c1"),
       ("x_vmovmskpd128", 64, 128, "c5f950c1"), ("x_vmovmskpd256", 64, 256, "c5fd50c1")]
RAX0 = 0xDEADBEEFCAFEF00D        # RAX before: garbage in both halves, so a kept upper half or no write shows
RCX0 = 0x0123456789ABCDEF        # RCX before: the reversed reading's destination
PLANT_ROW = "vmovmskps256_sign_l5"
M256 = (1 << 256) - 1


def lanes_of(v, lane):
    return [(v >> (lane * i)) & ((1 << lane) - 1) for i in range(256 // lane)]


def from_lanes(ls, lane):
    v = 0
    for i, x in enumerate(ls):
        v |= x << (lane * i)
    return v


def sources(lane):
    """The YMM1 sources for one lane width: designed classes, then deterministic pseudo-random ones."""
    n, top = 256 // lane, 1 << (lane - 1)
    lmask = (1 << lane) - 1
    out = [("zero", 0), ("all", M256)]
    out += [("sign_l%d" % i, top << (lane * i)) for i in range(n)]                       # each lane's sign bit alone
    out += [("alt_a", from_lanes([top if i % 2 == 0 else 0 for i in range(n)], lane)),
            ("alt_b", from_lanes([top if i % 2 == 1 else 0 for i in range(n)], lane))]
    out.append(("below_sign", from_lanes([lmask ^ top] * n, lane)))                      # every bit but the sign
    if lane == 32:
        fp = [0x7FC00000, 0xFFC00000, 0x7F800000, 0xFF800000, 0x00000001, 0x80000001, 0x80000000, 0x00000000]
    else:
        fp = [0x7FF8000000000000, 0xFFF8000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x1, 0x8000000000000001,
              0x8000000000000000, 0x0]
    out.append(("fp_specials", from_lanes([fp[i % len(fp)] for i in range(n)], lane)))   # NaN, ±inf, ±denormal, ±0
    out.append(("fp_specials_rot", from_lanes([fp[(i + 3) % len(fp)] for i in range(n)], lane)))
    x = 0x9E3779B97F4A7C15
    for k in range(6):
        v = 0
        for _ in range(4):
            x ^= (x << 13) & 0xFFFFFFFFFFFFFFFF
            x ^= x >> 7
            x ^= (x << 17) & 0xFFFFFFFFFFFFFFFF
            v = (v << 64) | x
        out.append(("rnd%d" % k, v & M256))
    return out


def y0_of(y1):
    """YMM0: distinct from YMM1 in every lane's sign, so the reversed reading reads a different mask."""
    return y1 ^ M256 ^ 0x5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A5A


# ── THE RULE ─────────────────────────────────────────────────────────────────────────────────────────────────────
def rule(lane, width, y0, y1):
    """(RAX after, RCX after)."""
    m = 0
    for i, x in enumerate(lanes_of(y1, lane)[:width // lane]):
        m |= ((x >> (lane - 1)) & 1) << i
    return m, RCX0


def textbook(lane, width, y0, y1):
    """The same from bytes: bit i is bit 7 of the TOP byte of lane i, read from YMM1's little-endian byte list."""
    bs = y1.to_bytes(32, "little")
    step = lane // 8
    bits = [(bs[step * i + step - 1] >> 7) & 1 for i in range(width // lane)]
    return sum(b << i for i, b in enumerate(bits)), RCX0


# ── WRONG RULES (D433 §4; each must be refused by `build`, and must reach a row) ──────────────────────────────────
def w_reversed(lane, width, y0, y1):     # (a) x86isa's reading: source ModRM.reg (YMM0), destination ModRM.rm (RCX)
    return RAX0, rule(lane, width, y1, y0)[0]


def w_lane_width(lane, width, y0, y1):   # (b) PS read as PD and back
    return rule(96 - lane, width, y0, y1)


def w_drop_high(lane, width, y0, y1):    # (c) VEX.256's high lane dropped
    return rule(lane, min(width, 128), y0, y1)


def w_read_upper(lane, width, y0, y1):   # (d) a 128-bit form reading all 256 bits
    return rule(lane, 256, y0, y1)


def w_keep_upper(lane, width, y0, y1):   # (e) RAX's upper half kept
    m, c = rule(lane, width, y0, y1)
    return (RAX0 & 0xFFFFFFFF00000000) | m, c


def w_bit0(lane, width, y0, y1):         # (f) bit 0 of each lane instead of its sign
    m = 0
    for i, x in enumerate(lanes_of(y1, lane)[:width // lane]):
        m |= (x & 1) << i
    return m, RCX0


WRONG = [("w_reversed", "(a) operands reversed (x86isa's reading)", w_reversed),
         ("w_lane_width", "(b) lane width wrong", w_lane_width),
         ("w_drop_high", "(c) VEX.256 high lane dropped", w_drop_high),
         ("w_read_upper", "(d) 128-bit form reads the upper lane", w_read_upper),
         ("w_keep_upper", "(e) RAX upper half kept", w_keep_upper),
         ("w_bit0", "(f) bit 0 instead of the sign", w_bit0)]

ROWS = []   # (name, fn, y0, y1, want_rax, want_rcx)


def build(rl=None):
    rl = rl or rule
    out = []
    for fn, lane, width, _b in OPS:
        for nm, y1 in sources(lane):
            y0 = y0_of(y1)
            name = "%s_%s" % (fn[2:], nm)
            a, b = rl(lane, width, y0, y1), textbook(lane, width, y0, y1)
            if a != b:
                raise SystemExit("REFUSED %s: the rule and the textbook differ (%r vs %r)" % (name, a, b))
            out.append((name, fn, y0, y1, a[0], a[1]))
    ROWS[:] = out
    return out


def disagreements(rl):
    n = 0
    for fn, lane, width, _b in OPS:
        for nm, y1 in sources(lane):
            y0 = y0_of(y1)
            n += rl(lane, width, y0, y1) != rule(lane, width, y0, y1)
    return n


def refusals():
    missed = 0
    for key, label, fn in WRONG:
        try:
            build(fn)
            print("⛔ NOT refused: %s %s" % (key, label))
            missed += 1
        except SystemExit as e:
            print("refused: %-13s %s" % (key, str(e).split(":")[0]))
    build()
    return missed


def q4(v):
    return ", ".join("0x%016xULL" % ((v >> (64 * k)) & 0xFFFFFFFFFFFFFFFF) for k in range(4))


def selftest():
    bad = 0

    def say(ok, what):
        nonlocal bad
        print(("ok   " if ok else "FAIL ") + what)
        bad += 0 if ok else 1
    say(rule(32, 128, 0, 0x80000000 << 96)[0] == 0b1000, "ps: lane 3's sign is bit 3")
    say(rule(64, 256, 0, 1 << 255)[0] == 0b1000, "pd at 256: lane 3's sign is bit 3")
    say(rule(32, 128, 0, 1 << 255)[0] == 0, "a 128-bit form ignores the upper lane")
    say(rule(32, 256, 0, M256)[0] == 0xFF and rule(64, 128, 0, M256)[0] == 0x3, "all ones: 8 bits at ps256, 2 at pd128")
    rows = build()
    say(len(rows) == sum(len(sources(l)) for _f, l, _w, _b in OPS), "%d rows: every (function, source)" % len(rows))
    say(all(r[5] == RCX0 for r in rows) and all(r[4] < (1 << 8) for r in rows), "RCX untouched; RAX a mask of <= 8 bits")
    say(len({r[0] for r in rows}) == len(rows), "row names are distinct")
    say(sum(1 for r in rows if r[0] == PLANT_ROW) == 1, "the plant row exists once")
    say(all(len(bytes.fromhex(b)) in (3, 4) for _f, _l, _w, b in OPS), "every function declares its bytes")
    say(all(disagreements(fn) >= 1 for _k, _l, fn in WRONG), "every wrong rule reaches a row")
    say(refusals() == 0, "every wrong rule is refused by build")
    print("✅ mk_movmsk_rows selftest" if not bad else "⛔ mk_movmsk_rows selftest FAILED")
    return 1 if bad else 0


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--refuse-wrong" in sys.argv:
        m = refusals()
        print("wrong rules refused %d of %d" % (len(WRONG) - m, len(WRONG)))
        return 1 if m else 0
    build()
    if "--reach" in sys.argv:
        for key, label, fn in WRONG:
            print("%-44s disagrees on %3d rows" % (label, disagreements(fn)))
        return 0
    if "--summary" in sys.argv:
        for fn, *_ in OPS:
            print("%-16s %3d" % (fn, sum(1 for r in ROWS if r[1] == fn)))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    print("/* GENERATED by hwprobe/mk_movmsk_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    print("#define RAX0 0x%016xULL" % RAX0)
    print("#define RCX0 0x%016xULL" % RCX0)
    for fn, *_ in OPS:
        print("void %s(struct kio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct krow KROWS[] = {")
    for name, fn, y0, y1, wrax, wrcx in ROWS:
        if "--plant" in sys.argv and name == PLANT_ROW:
            wrax ^= 1
        print('  {"%s", %s, {%s}, {%s}, 0x%016xULL, 0x%016xULL},' % (name, fn, q4(y0), q4(y1), wrax, wrcx))
    print("};")
    print("static const struct kop KOPS[] = {")
    for i, (fn, _l, _w, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if "--plant-op" in sys.argv and i == 0:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
