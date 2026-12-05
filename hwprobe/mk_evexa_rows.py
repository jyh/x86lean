#!/usr/bin/env python3
"""hwprobe/mk_evexa_rows.py — D485 set AV: class A's family A1, the 56 lane-wise binary kinds the model computes at
VEX.256 by `vbinApply` per 128-bit lane, at every EVEX width and registers 0-31, refereed by SILICON alone (x86isa
refuses all 242 encodings D485 P1 reads). Set AT's probe (`evexmov_probe.c`, its rows header renamed) runs these rows:
the same frame (ZMM1-3 and ZMM17-19 seeded with 512 random bits and read back whole, RBX into a 4096-byte buffer of set
AL's byte function).

Every row is derived by `step`, a TEXTBOOK over byte arrays written from the SDM's Operation sections, independently of
the Lean model and of the older sets' generators: each 128-bit lane of the destination is the kind's function of the
same lane of SRC1 (EVEX.vvvv) and SRC2 (ModRM.rm or the len/8 bytes at RBX), over len/128 lanes, and bits 511:len are
zeroed. No A1 form has an alignment rule, so the memory form runs at a 64-byte-aligned address and at 0x48 past one, both
RUN rows. Per kind, six functions (D485 §3.4): EVEX.512 with all three registers in 16-31, EVEX.512 at 0-15, EVEX.512
memory, EVEX.256 and EVEX.128 in 16-31, and SRC1 alone in 16-31 at EVEX.512 (the V' bit). The arms are D485 P2's six
wrong rules; each must disagree on at least one named row.

Usage: mk_evexa_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes | --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
PLANT_ROW = "a_vpaddw_z_r_18_17_19_s0"


# ── the textbook: one function per kind, on ONE 16-byte lane of SRC1 and SRC2 (both bytes, little-endian) ──────────
def el(b, e, signed=False):
    """the lane's elements of e bytes."""
    return [int.from_bytes(b[i:i + e], "little", signed=signed) for i in range(0, len(b), e)]


def pk(vals, e):
    """elements back to bytes, each reduced modulo 2^(8e)."""
    return b"".join((v % (1 << (8 * e))).to_bytes(e, "little") for v in vals)


def sat(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


def S(e):
    return -(1 << (8 * e - 1)), (1 << (8 * e - 1)) - 1


def U(e):
    return 0, (1 << (8 * e)) - 1


def ew(e, f, signed=False):
    """an element-wise kind: f(a, b) per element of e bytes."""
    return lambda x, y: pk([f(a, b) for a, b in zip(el(x, e, signed), el(y, e, signed))], e)


def unpack(e, high):
    """PUNPCKL/H: the low (high) 8 bytes of SRC1 and SRC2, interleaved element by element, SRC1 first."""
    def f(x, y):
        h = 8 if high else 0
        a, b = el(x[h:h + 8], e), el(y[h:h + 8], e)
        return pk([v for p in zip(a, b) for v in p], e)
    return f


def pack(e, signed_out):
    """PACKSS/PACKUS: SRC1's signed elements of e bytes saturated to e/2 bytes, then SRC2's."""
    lo, hi = S(e // 2) if signed_out else U(e // 2)
    return lambda x, y: pk([sat(v, lo, hi) for v in el(x, e, True) + el(y, e, True)], e // 2)


def mulhrsw(a, b):
    return (((a * b) >> 14) + 1) >> 1


def maddwd(x, y):
    a, b = el(x, 2, True), el(y, 2, True)
    return pk([a[2 * i] * b[2 * i] + a[2 * i + 1] * b[2 * i + 1] for i in range(4)], 4)


def maddubsw(x, y):
    """SRC1's bytes UNSIGNED times SRC2's bytes SIGNED, adjacent products summed, saturated to a signed word."""
    a, b = el(x, 1), el(y, 1, True)
    return pk([sat(a[2 * i] * b[2 * i] + a[2 * i + 1] * b[2 * i + 1], *S(2)) for i in range(8)], 2)


def pshufb(x, y):
    return bytes(0 if c & 0x80 else x[c & 0x0f] for c in y)


def psadbw(x, y):
    out = b""
    for q in (0, 8):
        out += sum(abs(x[q + i] - y[q + i]) for i in range(8)).to_bytes(8, "little")
    return out


def bitwise(f):
    return lambda x, y: bytes(f(a, b) & 0xff for a, b in zip(x, y))


KIND = {
    "vpaddb": ew(1, lambda a, b: a + b), "vpaddw": ew(2, lambda a, b: a + b),
    "vpaddd": ew(4, lambda a, b: a + b), "vpaddq": ew(8, lambda a, b: a + b),
    "vpsubb": ew(1, lambda a, b: a - b), "vpsubw": ew(2, lambda a, b: a - b),
    "vpsubd": ew(4, lambda a, b: a - b), "vpsubq": ew(8, lambda a, b: a - b),
    "vpaddsb": ew(1, lambda a, b: sat(a + b, *S(1)), True), "vpaddsw": ew(2, lambda a, b: sat(a + b, *S(2)), True),
    "vpsubsb": ew(1, lambda a, b: sat(a - b, *S(1)), True), "vpsubsw": ew(2, lambda a, b: sat(a - b, *S(2)), True),
    "vpaddusb": ew(1, lambda a, b: sat(a + b, *U(1))), "vpaddusw": ew(2, lambda a, b: sat(a + b, *U(2))),
    "vpsubusb": ew(1, lambda a, b: sat(a - b, *U(1))), "vpsubusw": ew(2, lambda a, b: sat(a - b, *U(2))),
    "vpmullw": ew(2, lambda a, b: a * b, True), "vpmulhw": ew(2, lambda a, b: (a * b) >> 16, True),
    "vpmulhuw": ew(2, lambda a, b: (a * b) >> 16), "vpmulld": ew(4, lambda a, b: a * b, True),
    "vpmulhrsw": ew(2, mulhrsw, True), "vpmaddwd": maddwd, "vpmaddubsw": maddubsw, "vpshufb": pshufb,
    "vpunpcklbw": unpack(1, False), "vpunpcklwd": unpack(2, False), "vpunpckldq": unpack(4, False),
    "vpunpcklqdq": unpack(8, False), "vpunpckhbw": unpack(1, True), "vpunpckhwd": unpack(2, True),
    "vpunpckhdq": unpack(4, True), "vpunpckhqdq": unpack(8, True),
    "vpacksswb": pack(2, True), "vpackssdw": pack(4, True), "vpackuswb": pack(2, False), "vpackusdw": pack(4, False),
    "vpminsd": ew(4, min, True), "vpmaxsd": ew(4, max, True), "vpminud": ew(4, min),
    "vpminsw": ew(2, min, True), "vpmaxsw": ew(2, max, True), "vpminuw": ew(2, min), "vpmaxuw": ew(2, max),
    "vpminub": ew(1, min), "vpmaxub": ew(1, max), "vpsadbw": psadbw,
    "vpavgb": ew(1, lambda a, b: (a + b + 1) >> 1), "vpavgw": ew(2, lambda a, b: (a + b + 1) >> 1),
    "vandps": bitwise(lambda a, b: a & b), "vandpd": bitwise(lambda a, b: a & b),
    "vorps": bitwise(lambda a, b: a | b), "vorpd": bitwise(lambda a, b: a | b),
    "vxorps": bitwise(lambda a, b: a ^ b), "vxorpd": bitwise(lambda a, b: a ^ b),
    "vandnps": bitwise(lambda a, b: ~a & b), "vandnpd": bitwise(lambda a, b: ~a & b),
}
PACKS = {"vpacksswb", "vpackssdw", "vpackuswb", "vpackusdw"}
UNPACKS = {m for m in KIND if m.startswith("vpunpck")}

def ops():
    """(function, kind, len, shape, dst, src1, src2, asm). Shape r: three registers; m: SRC2 is the len/8 bytes at RBX.
    Every kind runs every width here, not only the corpus's: the arm is one function of the kind and the length."""
    out = []
    for mn in KIND:
        for ln, (t, w), combos in ((512, W[512], [(18, 17, 19), (2, 1, 3), (2, 17, 3)]),
                                   (256, W[256], [(18, 17, 19)]), (128, W[128], [(18, 17, 19)])):
            for d, a, b in combos:
                out.append(("a_%s_%s_r_%d_%d_%d" % (mn, t, d, a, b), mn, ln, "r", d, a, b,
                            "%s %%%s%d, %%%s%d, %%%s%d" % (mn, w, b, w, a, w, d)))
        out.append(("a_%s_z_m_18_17" % mn, mn, 512, "m", 18, 17, None, "%s (%%rbx), %%zmm17, %%zmm18" % mn))
    return out


OPS = ops()
BYTES = {}  # filled from mk_evexa_bytes.py (generated by `--bytes`, checked against clang by the selftest)
try:
    from mk_evexa_bytes import BYTES  # noqa: E402,F811
except ImportError:
    pass


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, mn, ln, shape, d, a, s, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off
    src1 = bytes(regs[a - 16 if (defect == "alias-v" and a >= 16) else a][:nb])
    if shape == "r":
        src2 = bytes(regs[s][:nb])
    elif defect == "mem512-32" and ln == 512:
        src2 = bytes(buf[addr:addr + 32]) * 2
    else:
        src2 = bytes(buf[addr:addr + nb])
    f = KIND[mn]
    if defect == "lanes-whole" and (mn in PACKS or mn in UNPACKS):
        z = whole(mn, src1, src2)
    elif defect == "pshufb-whole" and mn == "vpshufb":
        z = bytes(0 if c & 0x80 else src1[c & (nb - 1) & 0x3f] for c in src2)
    else:
        z = b"".join(f(src1[i:i + 16], src2[i:i + 16]) for i in range(0, nb, 16))
    if defect == "z-low256" and ln == 512:
        z = z[:32] + bytes(regs[d][32:64])
    upper = bytes(regs[d][nb:64]) if defect == "keep-upper" else bytes(64 - nb)
    regs[d][:] = z + upper
    return regs, bytearray(buf)


def whole(mn, x, y):
    """wrong rule (e): a pack or unpack computed across the whole vector as ONE lane."""
    if mn in UNPACKS:
        k = {"bw": 1, "wd": 2, "dq": 4, "qdq": 8}[mn[len("vpunpckl"):]]
        h = len(x) // 2
        lo = 0 if "unpckl" in mn else h
        a, b = el(x[lo:lo + h], k), el(y[lo:lo + h], k)
        return pk([v for p in zip(a, b) for v in p], k)
    k = 2 if mn.endswith("wb") else 4
    lo, hi = S(k // 2) if mn.startswith("vpackss") else U(k // 2)
    return pk([sat(v, lo, hi) for v in el(x, k, True) + el(y, k, True)], k // 2)


WRONG = [
    ("(a) the EVEX.512 form leaving lanes 3:2 unwritten (VEX.256's function, no lane reuse)", "z-low256"),
    ("(b) EVEX.128/256 preserving bits 511:len (the legacy rule)", "keep-upper"),
    ("(c) src1 in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(d) the EVEX.512 memory form reading 32 bytes, reused for lanes 3:2", "mem512-32"),
    ("(e) packs and unpacks computed across the whole vector, not per 128-bit lane", "lanes-whole"),
    ("(f) vpshufb indexing the whole vector with six index bits (VPERMB's rule)", "pshufb-whole"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT."""
    ROWS.clear()
    rnd = random.Random(4851)
    for op in OPS:
        offs = [("s0", 0)] if op[3] == "r" else [("a0", 0), ("mis", 64 + 8)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, step(op, seeds, REF, off)))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, want in ROWS:
        got = step(op, seeds, REF, off, defect)
        if got[0] != want[0]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexa_ops.S — D485 set AV: class A's family A1 in set AT's frame (evexmov_probe.c): ZMM1-3 and",
           "   ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED by",
           "   `mk_evexa_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
           "   unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexa_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            o = o[:64 * 4] + bytes([o[64 * 4] ^ 1]) + o[64 * 4 + 1:]
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, 0, 0, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(o), A.q(bytes(64))))
    out.append("};")
    out.append("static const struct zop ZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    """mk_evexa_bytes.py: clang's bytes for every function, one assembly unit per form (OA.encode_forms)."""
    import oracle_availability as OA
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[7]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    lines = ['"""GENERATED by hwprobe/mk_evexa_rows.py --bytes: clang\'s encoding of every set AV function. Do not edit;',
             'mk_evexa_rows.py --selftest re-assembles every form and refuses a copy that differs."""', "BYTES = {"]
    lines += ['    "%s": "%s",' % (op[0], got[op[7]]) for op in OPS]
    return "\n".join(lines + ["}", ""])


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(KIND) == 56, "the textbook has the 56 A1 kinds (%d)" % len(KIND))
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if got[op[7]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    say(all(b.startswith("62") for b in BYTES.values()), "every encoding is EVEX (62)")
    build()
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][2] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(wr and len(seen) == len(wr), "every register write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    # ⭐ textbook spot checks against the SDM's worked values (typed here ONLY as controls on the textbook's own
    # arithmetic, never as row expectations)
    tb = [
        ("vpmulhrsw 0x4000*0x4000", KIND["vpmulhrsw"](pk([0x4000] * 8, 2), pk([0x4000] * 8, 2))[:2], pk([0x2000], 2)),
        ("vpmulhrsw -32768*-32768 wraps", KIND["vpmulhrsw"](pk([-32768] * 8, 2), pk([-32768] * 8, 2))[:2], pk([-32768], 2)),
        ("vpmaddubsw 255*127*2 saturates", KIND["vpmaddubsw"](bytes([255] * 16), bytes([127] * 16))[:2], pk([32767], 2)),
        ("vpmaddubsw src1 unsigned, src2 signed", KIND["vpmaddubsw"](bytes([2, 0] * 8), bytes([0xff, 0] * 8))[:2], pk([-2], 2)),
        ("vpackuswb clamps -1 to 0 and 300 to 255", KIND["vpackuswb"](pk([-1, 300, 0, 0, 0, 0, 0, 0], 2), bytes(16))[:2], bytes([0, 255])),
        ("vpshufb high bit zeroes", KIND["vpshufb"](bytes(range(16)), bytes([0x80, 0x0f] + [0] * 14))[:2], bytes([0, 15])),
        ("vpsadbw sums |a-b| into the low word", KIND["vpsadbw"](bytes([10] * 16), bytes([3] * 16))[:8], (56).to_bytes(8, "little")),
        ("vpunpcklbw interleaves SRC1 first", KIND["vpunpcklbw"](bytes(range(16)), bytes(range(16, 32)))[:4], bytes([0, 16, 1, 17])),
        ("vpmaddwd 0x8000*0x8000*2 wraps to 0x80000000", KIND["vpmaddwd"](pk([-32768] * 8, 2), pk([-32768] * 8, 2))[:4], pk([0x80000000], 4)),
        ("vandnps is (NOT src1) AND src2", KIND["vandnps"](bytes([0xf0] * 16), bytes([0xff] * 16))[:1], bytes([0x0f])),
    ]
    for what, got_, want in tb:
        say(got_ == want, "textbook: %s" % what)
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    try:
        committed = open(os.path.join(HERE, "evexa_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexa_ops.S equals `--asm`")
    print("✅ mk_evexa_rows selftest" if ok else "⛔ mk_evexa_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-34s %s" % (op[0], op[7]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-86s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
