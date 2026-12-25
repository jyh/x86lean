#!/usr/bin/env python3
"""hwprobe/mk_bound_rows.py — D449 step (c), set AP: the vendor-approximate forms on silicon, refereed by a RANGE.

RCPPS, RCPSS, RSQRTPS (legacy) and VRCPPS, VRSQRTPS (VEX.128 and VEX.256), register forms. The SDM BOUNDS these results
(relative error at most 1.5 · 2^-12) and does not define them, so a processor's lane is checked against a PREDICATE, not
an expected value: this file's `rcp_within` and `rsqrt_within` are the integer predicates of D449 §2, the same comparisons
`X86/Bound.lean` states and proves its canonical values satisfy. The special cases are compared EXACTLY:
  RCP:   ±0 and a denormal (treated as 0.0 of its sign) → ∞ of its sign; ±∞ → 0 of its sign (not SDM-stated: D449 §4
         prediction 2); an SNaN → its QNaN; a QNaN → itself; a tiny result is flushed to 0 of the operand's sign, and in
         the window (L, U) of D449 §1 either ±0 or an in-bound normal is accepted.
  RSQRT: ±0 and a denormal → ∞ of its sign; a negative value other than −0.0 (−∞ included) → the indefinite 0xFFC00000;
         +∞ → +0 (not SDM-stated); NaNs as RCP.
The FRAME is compared exactly: a legacy packed form keeps the destination's bits 255:128, RCPSS keeps lanes 1-7, a
VEX.128 form zeroes bits 255:128, MXCSR is unchanged, and the result does not depend on MXCSR.RC (each row is run at RC
00, 01 and 11, and the three outputs must be identical).

The probe (`bound_probe.c`, `bound_ops.S`) MEASURES and prints every output; this file REFEREES it (`--check FILE`).

Usage: mk_bound_rows.py [--plant-op | --summary | --check FILE [--exact | --plant] | --anchors [--check-anchors] | --selftest]
  --anchors    the Lean block of Tests/AnchorsBound.lean: the SAME predicate and lane values decided by X86.Bound's
               definitions, so the Python referee and the Lean model cannot drift apart (--check-anchors: byte for byte)
  (none)       the C header: rows (8 source lanes, the destination's pre-state, MXCSR) and the declared bytes
  --plant-op   declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --check F    referee the probe's output F: every lane, the frame, MXCSR, RC-independence; exit 1 on any OUT
  --exact      with --check: compare every normal lane with the CANONICAL value instead (D449 §4 prediction 4: a vendor
               is not the canonical function, so this must report DIFFs and exit 1)
  --plant      with --check: one normal lane's reading moved by 16,384 ulps (outside the bound for every significand)
               before the check: exactly that lane must be reported OUT
  --selftest   the predicates against exact rationals at their edges, the canonical values against the predicates, the
               special cases, the window rows, the plant
"""
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
import portable as P  # noqa: E402

# (function, kind, width, declared bytes): width "ss" scalar, "x" legacy packed, "vx" VEX.128, "vy" VEX.256.
OPS = [("b_rcpps", "rcp", "x", "0f53c1"), ("b_rcpss", "rcp", "ss", "f30f53c1"), ("b_rsqrtps", "rsqrt", "x", "0f52c1"),
       ("b_vrcpps_x", "rcp", "vx", "c5f853c1"), ("b_vrcpps_y", "rcp", "vy", "c5fc53c1"),
       ("b_vrsqrtps_x", "rsqrt", "vx", "c5f852c1"), ("b_vrsqrtps_y", "rsqrt", "vy", "c5fc52c1")]
MX = [0x1F80, 0x3F80, 0x7F80]          # RC = 00, 01, 11; every exception masked
INDEF = 0xFFC00000
RCP_L, RCP_U = 0x7E7FE800, 0x7E800C01  # D449 §1, from the SDM's two binary numbers
EPS = Fr(3, 2 ** 13)


def sgn(x): return x >> 31
def bexp(x): return (x >> 23) & 0xFF
def frac(x): return x & 0x7FFFFF
def mant(x): return 0x800000 | frac(x)
def mag(x): return x & 0x7FFFFFFF


def val(x):
    return (-1) ** sgn(x) * Fr(mant(x), 2 ** 23) * Fr(2) ** (bexp(x) - 127)


# ── the predicates of D449 §2, as X86/Bound.lean states them (integers over the bit patterns) ──────────────────────
def rcp_within(x, r):
    if mag(r) == 0:
        return sgn(r) == sgn(x) and RCP_L < mag(x)
    if not (sgn(r) == sgn(x) and mag(x) < RCP_U and 1 <= bexp(r) <= 254 and bexp(r) + bexp(x) <= 300):
        return False
    k, p = 300 - bexp(r) - bexp(x), mant(r) * mant(x)
    return 8189 * 2 ** k <= 8192 * p <= 8195 * 2 ** k


def rsqrt_within(x, r):
    if not (sgn(r) == 0 and 1 <= bexp(r) <= 254 and 2 * bexp(r) + bexp(x) <= 450):
        return False
    k, p = 450 - 2 * bexp(r) - bexp(x), mant(r) * mant(r) * mant(x)
    return 67059721 * 2 ** k <= 67108864 * p <= 67158025 * 2 ** k


# ── the canonical values of D449 §3 (A), as X86/Bound.lean defines them ─────────────────────────────────────────────
def rcp_canon(x):
    s = sgn(x) << 31
    if frac(x) == 0:
        return s + ((254 - bexp(x)) << 23) if bexp(x) <= 253 else s
    if bexp(x) <= 252:
        return s + ((253 - bexp(x)) << 23) + (2 ** 47 // mant(x) - 2 ** 23)
    return s


def isqrt(n):
    import math
    return math.isqrt(n)


def rsqrt_canon(x):
    m2 = 2 * mant(x) if bexp(x) % 2 == 1 else mant(x)
    q0 = isqrt(2 ** 72 // m2)
    e = (bexp(x) - bexp(x) % 2) // 2
    if q0 < 2 ** 24:
        return ((189 - e) << 23) + (q0 - 2 ** 23)
    return ((190 - e) << 23) + (q0 // 2 - 2 ** 23)


def special(kind, x):
    """The exact answer for a special source, or None for a finite normal one (and for RSQRT a positive one)."""
    s = sgn(x) << 31
    if bexp(x) == 0:
        return s | 0x7F800000
    if bexp(x) == 255:
        if frac(x):
            return x | 0x400000
        return s if kind == "rcp" else (0 if sgn(x) == 0 else INDEF)
    if kind == "rsqrt" and sgn(x):
        return INDEF
    return None


def lane_ok(kind, x, r):
    sp = special(kind, x)
    if sp is not None:
        return r == sp
    return rcp_within(x, r) if kind == "rcp" else rsqrt_within(x, r)


def canon(kind, x):
    sp = special(kind, x)
    if sp is not None:
        return sp
    return rcp_canon(x) if kind == "rcp" else rsqrt_canon(x)


# ── the rows ─────────────────────────────────────────────────────────────────────────────────────────────────────────
def values():
    """Every source value set AP reads: the special cases, the RCP window, an exponent sweep, random normals."""
    v = [0x00000000, 0x80000000, 0x00000001, 0x807FFFFF, 0x7F800000, 0xFF800000, 0x7F800001, 0x7FC00000, 0xFFA00000,
         0xFFC00001, 0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000, 0xBF800000]
    v += [RCP_L - 1, RCP_L, RCP_L + 1, 0x7E800000, RCP_U - 1, RCP_U, RCP_U + 1, 0x7EFFFFFF,
          (RCP_L - 1) | 0x80000000, RCP_U | 0x80000000]
    for e in (1, 2, 63, 64, 125, 126, 127, 128, 129, 190, 191, 250, 251, 252, 253, 254):
        for f in (0, 1, 0x400000, 0x7FFFFF):
            v.append((e << 23) | f)
    rng = random.Random(449000)
    v += [(rng.getrandbits(1) << 31) | (rng.randint(1, 254) << 23) | rng.getrandbits(23) for _ in range(64)]
    while len(v) % 4:
        v.append(0x3F800000)
    return v


def rows():
    """[(name, src[8], dst[8], mxcsr)]: groups of four values, lanes 0-3 = group i, lanes 4-7 = group i + 1 (so each
    value is read in a low lane once and an upper lane once); each at the three RC settings; dst random, every lane
    non-zero, so preservation and zeroing are both visible."""
    v = values()
    g = [v[i:i + 4] for i in range(0, len(v), 4)]
    rng = random.Random(449001)
    out = []
    for i in range(len(g)):
        src = g[i] + g[(i + 1) % len(g)]
        dst = [rng.getrandbits(32) | 1 for _ in range(8)]
        for mx in MX:
            out.append(("g%02d_rc%d" % (i, (mx >> 13) & 3), src, dst, mx))
    return out


def expect_frame(width, dst, out):
    """The lanes the FRAME fixes (index -> required value): legacy keeps 4-7, RCPSS keeps 1-7, VEX.128 zeroes 4-7."""
    if width == "ss":
        return {i: dst[i] for i in range(1, 8)}
    if width == "x":
        return {i: dst[i] for i in range(4, 8)}
    if width == "vx":
        return {i: 0 for i in range(4, 8)}
    return {}


def result_lanes(width):
    return [0] if width == "ss" else (range(4) if width in ("x", "vx") else range(8))


def header(plant_op=False):
    rs = rows()
    lines = ["/* GENERATED by hwprobe/mk_bound_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:])]
    for fn, _k, _w, _b in OPS:
        lines += ["void %s(struct bio *);" % fn, "extern const unsigned char %s_at[];" % fn]
    lines.append("static const struct brow BROWS[] = {")
    for name, src, dst, mx in rs:
        lines.append('  {"%s", {%s}, {%s}, 0x%04xu},' % (name, ", ".join("0x%08xu" % s for s in src),
                                                         ", ".join("0x%08xu" % d for d in dst), mx))
    lines.append("};")
    lines.append("static const struct bop BOPS[] = {")
    for i, (fn, _k, _w, bs) in enumerate(OPS):
        bb = bytearray.fromhex(bs)
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        lines.append('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % b for b in bb)))
    lines.append("};")
    lines.append("static void (*const BFNS[])(struct bio *) = {%s};" % ", ".join(fn for fn, _k, _w, _b in OPS))
    return "\n".join(lines)


# ── the referee ──────────────────────────────────────────────────────────────────────────────────────────────────────
def parse(text):
    """{(fn, row): (out[8], mx_out)} from the probe's `R fn row o0 .. o7 mx` lines, and the brand line."""
    got, brand = {}, "?"
    for line in text.splitlines():
        t = line.split()
        if t and t[0] == "brand":
            brand = line[6:].strip()
        if len(t) == 12 and t[0] == "R":
            got[(t[1], t[2])] = ([int(w, 16) for w in t[3:11]], int(t[11], 16))
    return got, brand


def check(text, exact=False, plant=False):
    got, brand = parse(text)
    rs = {name: (src, dst, mx) for name, src, dst, mx in rows()}
    want = len(OPS) * len(rs)
    if len(got) != want:
        print("⛔ REFUSED: %d result lines read, %d expected (the probe's output is not the rows')" % (len(got), want))
        return 2
    planted = None
    if plant:
        for fn, kind, width, _b in OPS:
            for name in sorted(rs):
                src = rs[name][0]
                if special(kind, src[0]) is None and bexp(src[0]) < 250 and planted is None:
                    o, mxo = got[(fn, name)]
                    o = list(o)
                    o[0] = (o[0] + 16384) & 0xFFFFFFFF
                    got[(fn, name)] = (o, mxo)
                    planted = (fn, name, 0)
    bad = diffs = lanes = 0
    for fn, kind, width, _b in OPS:
        for name, (src, dst, mx) in rs.items():
            out, mxo = got[(fn, name)]
            if mxo != mx:
                print("OUT %s %s MXCSR %04x after, %04x before" % (fn, name, mxo, mx))
                bad += 1
            for i, w in expect_frame(width, dst, out).items():
                if out[i] != w:
                    print("OUT %s %s lane %d FRAME %08x want %08x" % (fn, name, i, out[i], w))
                    bad += 1
            for i in result_lanes(width):
                lanes += 1
                x, r = src[i], out[i]
                if exact:
                    if special(kind, x) is None and r != canon(kind, x):
                        diffs += 1
                elif not lane_ok(kind, x, r):
                    print("OUT %s %s lane %d x %08x r %08x (%s)" % (fn, name, i, x, r,
                                                                    "special" if special(kind, x) is not None else "bound"))
                    bad += 1
            base = name[:-1] + "0"
            if got[(fn, base)][0] != out:
                print("OUT %s %s differs from its RC=00 row %s (MXCSR.RC must not matter)" % (fn, name, base))
                bad += 1
    print("brand %s" % brand)
    if exact:
        print("exact mode: %d of %d lanes read, %d normal lanes differ from the canonical value" % (lanes, lanes, diffs))
        return 1 if diffs else 0
    if planted:
        print("plant: %s %s lane %d moved by 16384 ulps" % planted)
    print("lanes %d out %d" % (lanes, bad))
    return 1 if bad else 0


def simulate(off, frame_break=False):
    """A simulated processor's output for every (form, row): the canonical lanes moved by `off` ulps toward zero (in
    bound for a small `off`), the frame as the SDM fixes it; with `frame_break`, b_rcpps zeroes bits 255:128."""
    lines = ["brand simulated"]
    for fn, kind, width, _b in OPS:
        for name, src, dst, mx in rows():
            out = list(dst)
            if width == "vx":
                out[4:8] = [0, 0, 0, 0]
            if frame_break and fn == "b_rcpps":
                out[4:8] = [0, 0, 0, 0]
            for i in result_lanes(width):
                r = canon(kind, src[i])
                if special(kind, src[i]) is None and 1 <= bexp(r) <= 254 and frac(r) >= off:
                    r -= off
                out[i] = r
            lines.append("R %s %s %s %04x" % (fn, name, " ".join("%08x" % o for o in out), mx))
    return "\n".join(lines)


ANCHORS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "Tests", "AnchorsBound.lean")
A_BEGIN = "-- ⟦D449 BOUND PINS BEGIN — GENERATED by hwprobe/mk_bound_rows.py --anchors; change it and regenerate⟧"
A_END = "-- ⟦D449 BOUND PINS END⟧"


def anchor_pairs():
    """[(kind, x, r, verdict)]: at twelve sources' canonical values, the last accepted and first refused value on each
    side of the bound (walked here, in Python), the window's zero cases, r's lowest exponents and the exact edges; every verdict Python's predicate."""
    rng, out = random.Random(4493), []
    srcs = [(rng.randint(1, 250) << 23) | rng.getrandbits(23) for _ in range(12)]
    for x in srcs:
        for kind, within in (("rcp", rcp_within), ("rsqrt", rsqrt_within)):
            r0 = canon(kind, x)
            out.append((kind, x, r0, True))
            for d in (1, -1):
                k = 0
                while within(x, r0 + d * (k + 1)):
                    k += 1
                out += [(kind, x, r0 + d * k, True), (kind, x, r0 + d * (k + 1), False)]
    for x, r in ((RCP_L, 0), (RCP_L + 1, 0), (RCP_U, 0), (RCP_U, 0x00800000), (RCP_U - 1, 0), (RCP_L | 0x80000000, 0x80000000)):
        out.append(("rcp", x, r, rcp_within(x, r)))
    # D808 (row 575): the low end of r's exponent, where a denormal's pattern would pass for an answer (RCP alone: an RSQRT answer has 62 to 190),
    # and the four edges met exactly: an error of 1.5 * 2^-12 to the last bit is inside, for the manual says "less than or equal".
    for kind, x, r in (("rcp", 0x7E7FE825, 0x007FFFFF), ("rcp", 0x7E400000, 0x00AAAAAA), ("rcp", 0x3FFFE800, 0x3F000000), ("rcp", 0x3F800C00, 0x3F800000),
                       ("rsqrt", 0x3F800000, 0x3F7FE800), ("rsqrt", 0x3F800000, 0x3F800C00)):
        out.append((kind, x, r, (rcp_within if kind == "rcp" else rsqrt_within)(x, r)))
    return out


def anchors_block():
    pairs = anchor_pairs()
    lanes = [x for x in values()]
    ls = [A_BEGIN, "", "theorem d449_within_pins :", "  ([  -- (kind: true = RCP, false = RSQRT, x, r, the Python predicate's verdict)"]
    for i, (kind, x, r, v) in enumerate(pairs):
        ls.append("    (%s, 0x%08x, 0x%08x, %s)%s" % ("true" if kind == "rcp" else "false", x, r, "true" if v else "false",
                                                  "," if i + 1 < len(pairs) else ""))
    ls += ["  ] : List (Bool × Nat × Nat × Bool)).all", "    (fun (k, x, r, v) => (if k then rcpWithin x r else rsqrtWithin x r) == v) = true := by decide",
           "", "theorem d449_lane_pins :",
           "  ([  -- (x, the RCP lane, the RSQRT lane or `none` where it reaches the root): the Python special cases and values"]
    for i, x in enumerate(lanes):
        # D709: `none`, never 0. The mark for "not asked" was 0, which is the right answer for +∞, so that lane was read on every processor and pinned by nothing.
        rs = "none" if special("rsqrt", x) is None else "some 0x%08x" % canon("rsqrt", x)
        ls.append("    (0x%08x, 0x%08x, %s)%s" % (x, canon("rcp", x), rs, "," if i + 1 < len(lanes) else ""))
    ls += ["  ] : List (Nat × Nat × Option Nat)).all",
           "    (fun (x, a, b) => rcpLane x == a && b.all (rsqrtLane x == ·)) = true := by decide",
           "", "theorem d449_rsqrt_q_pins :",
           "  ([  -- (x, Python's ⌊√⌊2^72/m2⌋⌋, the RSQRT lane): q's defining inequalities and the lane assembled from q"]
    pos = [x for x in lanes if special("rsqrt", x) is None]
    for i, x in enumerate(pos):
        m2 = 2 * mant(x) if bexp(x) % 2 == 1 else mant(x)
        q = isqrt(2 ** 72 // m2)
        ls.append("    (0x%08x, %d, 0x%08x)%s" % (x, q, canon("rsqrt", x), "," if i + 1 < len(pos) else ""))
    ls += ["  ] : List (Nat × Nat × Nat)).all",
           "    (fun (x, q, b) => decide (q * q ≤ 4722366482869645213696 / rsqrtM2 x)",
           "      && decide (4722366482869645213696 / rsqrtM2 x < (q + 1) * (q + 1)) && rsqrtFromQ x q == b) = true := by decide",
           "", A_END]
    return ls


def selftest():
    bad = 0

    def say(ok, msg):
        nonlocal bad
        print(("  ✔ " if ok else "  ✖ ") + msg)
        bad += not ok

    vs = values()
    norm = [x for x in vs if 1 <= bexp(x) <= 254]
    say(all(rcp_within(x, rcp_canon(x)) for x in norm), "the RCP canonical value satisfies rcp_within on all %d normal "
        "source values" % len(norm))
    say(all(rsqrt_within(x, rsqrt_canon(x)) for x in norm if sgn(x) == 0), "the RSQRT canonical value satisfies "
        "rsqrt_within on every positive normal source value")
    # the predicates' edges in exact rationals, at the canonical values of twenty sources
    rng, edges = random.Random(4492), 0
    for _ in range(20):
        x = (rng.randint(1, 250) << 23) | rng.getrandbits(23)
        for kind in ("rcp", "rsqrt"):
            r0, X = canon(kind, x), val(x)
            for d in (1, -1):
                k = 0
                while lane_ok(kind, x, r0 + d * (k + 1)):
                    k += 1
                last, first = val(r0 + d * k), val(r0 + d * (k + 1))
                inb = (lambda R: abs(R * X - 1) <= EPS) if kind == "rcp" else \
                    (lambda R: (1 - EPS) ** 2 <= R * R * X <= (1 + EPS) ** 2)
                edges += inb(last) and not inb(first)
    say(edges == 80, "each predicate flips exactly at the SDM's bound: %d of 80 walked edges" % edges)
    say(special("rcp", 0x80000000) == 0xFF800000 and special("rcp", 0x007FFFFF) == 0x7F800000
        and special("rsqrt", 0xBF800000) == INDEF and special("rsqrt", 0xFF800000) == INDEF
        and special("rsqrt", 0x7F800000) == 0 and special("rcp", 0x7F800001) == 0x7FC00001,
        "the special cases: -0 -> -inf, a denormal -> +inf, RSQRT(-1) and RSQRT(-inf) -> indefinite, RSQRT(+inf) -> +0, "
        "an SNaN quieted")
    say(rcp_within(RCP_L, 0x00000000) is False and rcp_within(RCP_L + 1, 0) and rcp_within(RCP_U, 0)
        and not rcp_within(RCP_U, 0x00800000), "the window: at L a zero is refused, above it accepted, at U only zero")
    say(rcp_within(RCP_L, rcp_canon(RCP_L)) and bexp(rcp_canon(RCP_L)) == 1, "at L the canonical value is the "
        "smallest normal binade's (not flushed)")
    say(len(rows()) == 3 * len(values()) // 4 and all(all(d for d in r[2]) for r in rows()),
        "%d rows (each group at three RC settings), every destination lane seeded non-zero" % len(rows()))
    # the plant reaches a lane: a reading moved by 16384 ulps is outside the bound for every significand
    say(all(not rcp_within(x, rcp_canon(x) + 16384) for x in norm if bexp(x) < 250 and bexp(rcp_canon(x)) < 254),
        "a 16,384-ulp move leaves the RCP bound for every swept normal source")
    # THE REFEREE, DRIVEN: a simulated processor writing the canonical values (control: check 0, exact 0), one writing
    # in-bound values that are NOT canonical (check 0, exact 1), the plant (exactly one lane OUT), and a frame break
    import contextlib
    import io

    def run(text, **kw):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = check(text, **kw)
        return rc, buf.getvalue()
    say(run(simulate(0))[0] == 0, "control: a simulated canonical processor passes the check")
    say(run(simulate(0), exact=True)[0] == 0, "control: ... and reads 0 differences in exact mode")
    rc_v, out_v = run(simulate(37))
    rc_e, out_e = run(simulate(37), exact=True)
    say(rc_v == 0 and rc_e == 1, "a simulated vendor 37 ulps off the canonical value passes the RANGE check and reds "
        "in exact mode")
    rc_p, out_p = run(simulate(0), plant=True)
    bl = [l for l in out_p.splitlines() if l.startswith("OUT ") and l.endswith("(bound)")]
    pl = [l for l in out_p.splitlines() if l.startswith("plant: ")]
    say(rc_p == 1 and len(bl) == 1 and len(pl) == 1 and bl[0].split()[1:5] == pl[0].split()[1:3] + ["lane", "0"],
        "the plant: exactly one lane OUT of its bound, the planted one (its RC siblings then differ, as they must)")
    rc_f, out_f = run(simulate(0, frame_break=True))
    say(rc_f == 1 and "FRAME" in out_f, "a legacy form that zeroes its destination's upper half reds as FRAME")
    print("✅ mk_bound_rows selftest" if not bad else "⛔ mk_bound_rows selftest FAILED")
    return 1 if bad else 0


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--summary" in argv:
        print("values %d rows %d functions %d" % (len(values()), len(rows()), len(OPS)))
        return 0
    if "--anchors" in argv:
        want = anchors_block()
        if "--check-anchors" in argv:
            text = open(ANCHORS, encoding="utf-8").read().split("\n")
            ok = A_BEGIN in text and A_END in text and text[text.index(A_BEGIN):text.index(A_END) + 1] == want
            print(("✅ Tests/AnchorsBound.lean carries mk_bound_rows.py's block byte for byte (%d lines)" % len(want))
                  if ok else "⛔ Tests/AnchorsBound.lean's block is not mk_bound_rows.py --anchors' output")
            return 0 if ok else 1
        print("\n".join(want))
        return 0
    if "--check" in argv:
        f = argv[argv.index("--check") + 1]
        return check(open(f, encoding="utf-8", errors="replace").read(), exact="--exact" in argv,
                     plant="--plant" in argv)
    print(header(plant_op="--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
