#!/usr/bin/env python3
"""hwprobe/mk_evexrnd_rows.py — D542 set BP (Z3-C10a): the round-to-scale VRNDSCALEPD at scale 0 (imm8[7:4] = 0) at
EVEX.128, .256 and .512, registers 0-15 and 16-31, register and memory sources, MXCSR read (RC, under imm8[2]) and written
(IE, and PE unless imm8[3]), refereed by SILICON alone (x86isa implements no EVEX encoding, D481 §1). The two `EvexOp`
arms D542 adds: `prndscale` and `prndscalem`.
THE FRAME is set BC's (`evexfp_probe.c`, its rows header renamed; the renamed copy is `evexrnd_probe*.c`): set AT's
probe (ZMM1-3 and ZMM17-19 seeded with 512 random bits and read back whole, RBX into a 4096-byte buffer, set AW's SEED for
a memory operand) with MXCSR in and MXCSR expected (D494). VRNDSCALEPD needs AVX512F (and VL below 512), inside set AT's
four EBX features, so the rows header defines no CPUID guard of its own and set AT's line in `legs-ran` covers the set.

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below: each 64-bit element by `mk_tail_rows.round_lane` (D441's ROUND* textbook over EXACT
                RATIONALS, the rule set AN's ROUND* rows were refereed by on silicon), the SDM's VRNDSCALEPD text for the
                rest (SDM Vol. 2C, Operation): the direction MXCSR.RC if imm8[2] = 1, else imm8[1:0]; at M = 0 the result
                is round(SRC); the precision flag only when imm8[3] = 0; an SNaN quieted with Invalid; the flags the OR
                over EVERY element of the length; DEST[MAXVL-1:VL] := 0.
  THE RULE      a second derivation: the element as a Python FLOAT, `round` (half to even) / `math.floor` / `math.ceil` /
                `math.trunc` by the direction, the sign carried by `math.copysign`, and the special cases (±0, ±∞, NaNs,
                |x| ≥ 2^52) as a table; never a rational, never a field of the bit pattern.
THE OPERANDS (D542 §2): the register functions of each length cycle all sixteen imm8[3:0] values (M = 0), the demanded
0x08 first (EVEX.512 registers 0-15 is the corpus's form); a memory function runs 0x08 and 0x0C. Per function three rows:
  s0  MXCSR.RC nearest; the top 128-bit lane (the last two elements) holds two DESIGNED special values, cycled by function
      (±0, ±∞, a QNaN, an SNaN, ±denormals, halves at even and odd integers, the largest value under 0.5, 2^52 − 0.5,
      2^52, huge and tiny normals); the lower elements integral values that raise nothing.
  s1  a DIRECTED MXCSR.RC (down, up, toward zero, cycling by function) over moderate values that round inexactly.
  s2  MXCSR.RC cycling over all four, every element a HALF or a value just beside an integer.
No form here has an alignment rule; a memory row's operand is the row's SEED at offset 0 (s0), 3 × 64 (s1) and 0x48 past
a 64-byte boundary (s2). Every row is a RUN row (every exception masked). NOT READ IN THIS SET: nonzero scales and
VRNDSCALEPS (added later in D596, set CN), masked, broadcast ({1toN}) and {sae} spellings (added later in Z2/Z4), and
MXCSR.DAZ/FTZ (refused by withSimd, D432; VFPCLASS reads DAZ since D588 and D449 reciprocals read neither, D628).

Usage: mk_evexrnd_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes |
                           --selftest]
  --plant        flips bit 0 of one register row's expected destination: exactly that row must disagree
  --plant-mem    declares one byte of one load row's operand STORED back changed: exactly that row must disagree (MEMORY)
  --plant-op     declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --bytes        prints the BYTES block from clang (one assembly unit per form), for pasting
"""
import math
import os
import random
import re
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the registers, the buffer, the asm macros
import mk_evexfp_rows as FP  # noqa: E402  set BC: the MXCSR frame (PRE/POST)
import mk_tail_rows as T  # noqa: E402  set AN: ROUND*'s exact-rational lane (D441 §6)

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
MN = "vrndscalepd"
MNS = (MN,)
MX = 0x1F80
M64 = (1 << 64) - 1
IMMS = (0x08,) + tuple(i for i in range(16) if i != 0x08)
MEM_IMMS = (0x08, 0x0C)
OFFS = {"s0": 0, "s1": 3 * 64, "s2": 64 + 8}

PLANT_ROW = "r_vrndscalepd_z_r_18_17_i0_s0"
PLANT_MEM_ROW = "r_vrndscalepd_z_m_18_i0_s0"


def d2b(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def b2d(v):
    return struct.unpack("<d", struct.pack("<Q", v & M64))[0]


SPECIALS = [0x0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000123, 0x7FF0000000000789,
            0xFFF0000000000456, 0x1, 0x800000000000000F, d2b(0.5), d2b(-0.5), d2b(1.5), d2b(2.5), d2b(-2.5),
            d2b(0.49999999999999994), d2b(4503599627370495.5), d2b(4503599627370496.0), d2b(1e300), d2b(-1e-300),
            d2b(-3.7), d2b(0.3), d2b(-0.0000001)]
SNAN = (0x7FF0000000000789, 0xFFF0000000000456)
CLASSES = {"zero": (0x0, 0x8000000000000000), "inf": (0x7FF0000000000000, 0xFFF0000000000000),
           "qnan": (0x7FF8000000000123,), "snan": SNAN, "denormal": (0x1, 0x800000000000000F),
           "half-even": (d2b(0.5), d2b(2.5), d2b(-2.5), d2b(-0.5)), "half-odd": (d2b(1.5),),
           "integral-2^52": (d2b(4503599627370496.0), d2b(1e300))}


def ops():
    """(function, mnemonic, len, shape, dst, src, asm, imm). Shape r: two registers (src ModRM.rm); m: the source the
    len/8 bytes at RBX. The register functions of a length cycle IMMS (0x08 first), the memory ones MEM_IMMS."""
    out = []
    for ln in (128, 256, 512):
        r = W[ln][1]
        k = 0
        for d, s in [(2, 1), (18, 17), (2, 17), (18, 1)]:
            for slot in range(4):
                imm = IMMS[k]
                k += 1
                fn = "r_%s_%s_r_%d_%d_i%d" % (MN, W[ln][0], d, s, slot)
                out.append((fn, MN, ln, "r", d, s, "%s $0x%02x, %%%s%d, %%%s%d" % (MN, imm, r, s, r, d), imm))
        for d in (2, 18):
            for slot, imm in enumerate(MEM_IMMS):
                fn = "r_%s_%s_m_%d_i%d" % (MN, W[ln][0], d, slot)
                out.append((fn, MN, ln, "m", d, None, "%s $0x%02x, (%%rbx), %%%s%d" % (MN, imm, r, d), imm))
    return out


OPS = ops()
BYTES = {}
try:
    from evexrnd_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def _alias(r, on):
    return r - 16 if (on and r is not None and r >= 16) else r


def source(op, regs, buf, off, defect=None):
    _fn, _mn, ln, shape, _d, s, _asm, _imm = op
    if shape == "r":
        return int.from_bytes(regs[_alias(s, defect == "alias-x")], "little") & ((1 << ln) - 1)
    return int.from_bytes(bytes(buf[MID + off:MID + off + ln // 8]), "little")


def direction(imm, mx, defect=None):
    if defect == "rs-ignored":
        return imm & 3
    if defect == "mxcsr-always":
        return (mx >> 13) & 3
    return (mx >> 13) & 3 if imm & 4 else imm & 3


def step(op, regs, buf, off, mx, defect=None):
    """THE TEXTBOOK. Returns (regs', MXCSR'); nothing here faults or writes memory."""
    _fn, _mn, ln, _shape, d, _s, _asm, imm = op
    v = source(op, regs, buf, off, defect)
    mode = direction(imm, mx, defect)
    tdef = defect if defect in ("snan-kept", "ties-away") else None
    out, fl, flo = 0, 0, 0
    if defect == "ps-lanes":
        for j in range(ln // 32):
            lane, f = T.round_lane(False, mode, (v >> (32 * j)) & 0xFFFFFFFF)
            out |= lane << (32 * j)
            fl |= f
            flo |= f if j < 4 else 0
    else:
        for j in range(ln // 64):
            lane, f = T.round_lane(True, mode, (v >> (64 * j)) & M64, tdef)
            out |= lane << (64 * j)
            fl |= f
            flo |= f if j < 2 else 0
    if defect == "flags-low":
        fl = flo
    if imm & 8 and defect != "spe-ignored":
        fl &= ~0x20
    regs = {r: bytearray(x) for r, x in regs.items()}
    dd = _alias(d, defect == "alias-r")
    ob = out.to_bytes(64, "little")
    if defect == "keep-high":
        regs[dd][:ln // 8] = ob[:ln // 8]
    else:
        regs[dd][:] = ob[:ln // 8] + bytes(64 - ln // 8)
    return {r: bytes(x) for r, x in regs.items()}, mx | fl


def rule_lane(mode, v):
    """THE RULE's element: a Python float rounded by `round`/`floor`/`ceil`/`trunc`; specials by table."""
    e, f = (v >> 52) & 0x7FF, v & ((1 << 52) - 1)
    if e == 0x7FF:
        if f and not (f >> 51) & 1:
            return v | (1 << 51), 0x01
        return v, 0
    x = b2d(v)
    if x == 0.0 or abs(x) >= 4503599627370496.0:
        return v, 0
    y = (round, math.floor, math.ceil, math.trunc)[mode](x)
    r = math.copysign(float(y), x)
    return d2b(r), (0 if r == x else 0x20)


def rule(op, regs, buf, off, mx):
    _fn, _mn, ln, _shape, d, _s, _asm, imm = op
    v = source(op, regs, buf, off)
    mode = (mx >> 13) & 3 if imm & 4 else imm & 3
    out, fl = 0, 0
    for j in range(ln // 64):
        lane, f = rule_lane(mode, (v >> (64 * j)) & M64)
        out |= lane << (64 * j)
        fl |= f
    if imm & 8:
        fl &= ~0x20
    regs = {r: bytes(x) for r, x in regs.items()}
    regs[d] = out.to_bytes(ln // 8, "little") + bytes(64 - ln // 8)
    return regs, mx | fl


WRONG = [
    ("(a) imm8[2] (RS) ignored: the direction always imm8[1:0]", "rs-ignored"),
    ("(b) the direction always MXCSR.RC", "mxcsr-always"),
    ("(c) imm8[3] (SPE) ignored: the precision flag raised regardless", "spe-ignored"),
    ("(d) an SNaN not quieted, no Invalid", "snan-kept"),
    ("(e) ties away from zero at RC 00", "ties-away"),
    ("(f) binary32 lanes (VRNDSCALEPS's rule at the pd spelling)", "ps-lanes"),
    ("(g) MXCSR's flags the OR over lanes 1:0 only", "flags-low"),
    ("(h1) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(h2) the r/m register in 16-31 read from 0-15 (EVEX.X dropped)", "alias-x"),
    ("(i) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
]

HALVES = [d2b(x) for x in (0.5, 1.5, 2.5, 3.5, -0.5, -1.5, -2.5, -3.5, 0.49999999999999994, 1.0000000000000002,
                           0.9999999999999999, -2.0000000000000004, 4503599627370495.5, -4503599627370494.5, 1023.5,
                           -1024.5)]
ROWS = []   # (name, op, off, seeds, f, mx, seed_bytes, want=(regs', wmx))


def values(op, tag, fidx, rnd):
    n = op[2] // 64
    if tag == "s0":
        lows = [d2b(float(rnd.randint(-1000, 1000))) for _ in range(n - 2)]
        top = [SPECIALS[(2 * fidx) % len(SPECIALS)], SPECIALS[(2 * fidx + 1) % len(SPECIALS)]]
        return lows + top
    if tag == "s1":
        return [d2b(rnd.randint(-1000, 1000) + rnd.choice((0.125, 0.25, 0.375, 0.625, 0.75, 0.9)))
                for _ in range(n)]
    return [HALVES[(fidx * 3 + j) % len(HALVES)] for j in range(n)]


def build():
    """(name, op, off, seeds, f, mx, seedb, want); refuses a row whose two derivations disagree."""
    ROWS.clear()
    for fidx, op in enumerate(OPS):
        _fn, _mn, ln, shape, _d, s, _asm, _imm = op
        for tag in ("s0", "s1", "s2"):
            rnd = random.Random("row_%s_%s" % (op[0], tag))
            mx = MX if tag == "s0" else (MX | ((1 + fidx % 3) << 13) if tag == "s1" else MX | ((fidx % 4) << 13))
            seeds = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            bits = 0
            for j, x in enumerate(values(op, tag, fidx, rnd)):
                bits |= x << (64 * j)
            off = 0 if shape == "r" else OFFS[tag]
            seedb = b""
            if shape == "r":
                hi = int.from_bytes(seeds[s], "little") & ~((1 << ln) - 1)
                seeds[s][:] = (hi | bits).to_bytes(64, "little")
            else:
                seedb = bits.to_bytes(ln // 8, "little")
            seeds = {r: bytes(x) for r, x in seeds.items()}
            buf = bytearray(REF)
            buf[MID + off:MID + off + len(seedb)] = seedb
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = step(op, seeds, buf, off, mx)
            other = rule(op, seeds, buf, off, mx)
            if want != other:
                raise SystemExit("⛔ the two derivations disagree on %s_%s" % (op[0], tag))
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, mx, seedb, want))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, mx, seedb, want in ROWS:
        buf = bytearray(REF)
        buf[MID + off:MID + off + len(seedb)] = seedb
        if step(op, seeds, buf, off, mx, defect) != want:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexrnd_ops.S — D542 set BP (Z3-C10a): VRNDSCALEPD at scale 0 in set BC's frame (evexfp_probe.c):",
           "   set AT's (ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer),",
           "   with MXCSR loaded from the frame just before the instruction, stored just after it, and restored to 0x1F80.",
           "   GENERATED by `mk_evexrnd_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe",
           "   refuses the run unless each function's bytes are the declared ones. */", "", FP.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[6], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexrnd_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "/* D542: no CPUID guard of its own -- set BP needs only set AT's four EBX features (VRNDSCALEPD: AVX512F + VL) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, mx, seedb, want in ROWS:
        o = bytearray(b"".join(bytes(want[0][r]) for r in REGS))
        if plant and name == PLANT_ROW:
            o[64 * REGS.index(op[4])] ^= 1
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = 0, 0, bytes(64)
        if plant_mem and name == PLANT_MEM_ROW:
            woff, wlen = MID + off, 1
            wb = bytes([seedb[0] ^ 1]) + bytes(63)
        sb = seedb + bytes(64 - len(seedb))
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, 0x%04x, 0x%04x, {%s}, {%s}, %d, %d, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, mx, want[1], A.q(z), A.q(bytes(o)), woff, wlen, A.q(wb),
                      MID + off, len(seedb), A.q(sb)))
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
    import oracle_availability as OA
    got = OA.encode_forms([op[6] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[6]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][6]]))
    return ('"""hwprobe/evexrnd_bytes.py — GENERATED by `mk_evexrnd_rows.py --bytes` (clang, one assembly unit '
            'per form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[6]]) for op in OPS) + "}\n")


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: `EvexOp.mnemonic`'s C10a line."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    return set(re.findall(r'\| \.prndscale \.\. \| \.prndscalem \.\. => "([a-z0-9]+)"', src))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[6] for op in OPS])
    bad = [op[0] for op in OPS if got[op[6]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[2]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its function's length (00, 01, 10; %d)" % len(bs))
    # EVEX.66.0F3A.W1 09 /r ib: map 0F3A, pp 66, W1, opcode 09, imm8 the last byte; EVEX.vvvv reserved 1111b and V' 1
    wrong_op = [op[0] for op in OPS if op[0] in bs and (bs[op[0]][1] & 3 != 3 or bs[op[0]][4] != 0x09
                                                        or (bs[op[0]][2] >> 7) != 1 or bs[op[0]][2] & 3 != 1
                                                        or (bs[op[0]][2] >> 3) & 0xF != 0xF or not (bs[op[0]][3] >> 3) & 1
                                                        or bs[op[0]][-1] != op[7])]
    say(bs and not wrong_op, "every encoding is map 0F3A, pp 66, EVEX.W1, opcode 09, vvvv 1111 and V' 1 (reserved), its "
        "last byte its imm8 (%d%s)" % (len(bs), (": %s" % wrong_op[:4]) if wrong_op else ""))
    model = model_spellings()
    say({o[1] for o in OPS} == set(MNS) == model, "the mnemonic has functions, and it is the model's spelling read from "
        "X86/Syntax.lean (%s)" % sorted(model))
    want = {(ln, sh) for ln in (128, 256, 512) for sh in "rm"}
    have = {(o[2], o[3]) for o in OPS}
    say(have == want, "every (length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[2], o[3]), set()).add(all(r is None or r >= 16 for r in (o[4], o[5])))
    say(all(v == {True, False} for v in banks.values()),
        "every (length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    alone = {}
    for o in OPS:
        if o[3] == "r":
            for i in (4, 5):
                if o[i] >= 16 and o[9 - i] < 16:
                    alone.setdefault(o[2], set()).add(i)
    say(all(alone.get(ln) == {4, 5} for ln in (128, 256, 512)),
        "every length has a register row with EACH operand ALONE in 16-31 (%s)" % {k: sorted(v) for k, v in alone.items()})
    say(any(o[2] == 512 and o[3] == "r" and o[7] == 0x08 and o[4] < 16 and o[5] < 16 for o in OPS),
        "the corpus's form runs: EVEX.512, registers 0-15, a register source, imm8 0x08")
    imms = {}
    for o in OPS:
        if o[3] == "r":
            imms.setdefault(o[2], set()).add(o[7])
    say(all(imms.get(ln) == set(range(16)) for ln in (128, 256, 512)),
        "every length's register functions run all sixteen imm8[3:0] values with M = 0 (%s)"
        % {k: len(v) for k, v in imms.items()})
    build()
    say(True, "every row's two derivations agree (the exact-rational textbook, and Python's float round/floor/ceil/trunc "
        "with a table of specials): %d rows" % len(ROWS))
    cls = {}
    for name, op, off, seeds, _f, mx, seedb, _w in ROWS:
        buf = bytearray(REF)
        buf[MID + off:MID + off + len(seedb)] = seedb
        v = source(op, seeds, buf, off)
        lanes = {(v >> (64 * j)) & M64 for j in range(op[2] // 64)}
        for c, members in CLASSES.items():
            if lanes & set(members):
                cls.setdefault(op[2], set()).add(c)
    say(all(cls.get(ln) == set(CLASSES) for ln in (128, 256, 512)),
        "every length runs every class of source (%s)" % {k: len(v) for k, v in cls.items()})
    rs1 = {r[1][2] for r in ROWS if r[1][7] & 4 and (r[5] >> 13) & 3 != r[1][7] & 3}
    rs0 = {r[1][2] for r in ROWS if not r[1][7] & 4 and (r[5] >> 13) & 3 != r[1][7] & 3}
    say(rs1 == rs0 == {128, 256, 512}, "every length has rows where MXCSR.RC and imm8[1:0] differ under RS = 1 AND under "
        "RS = 0 (so (a) and (b) are each reachable)")
    ie = {r[1][2] for r in ROWS if r[7][1] & 1}
    pe_sup = {r[1][2] for r in ROWS if r[1][7] & 8 and not r[7][1] & 0x20}
    pe = {r[1][2] for r in ROWS if r[7][1] & 0x20}
    say(ie == pe == pe_sup == {128, 256, 512}, "every length has a row raising IE, a row raising PE, and a row whose PE "
        "imm8[3] suppressed")
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][2] < 512]
    seen = [r for r in wr if not any(r[7][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(wr and len(seen) == len(wr), "every write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    hd = header()
    say("ZREQ_ECX7" not in hd and "ZREQ_EBX7" not in hd,
        "the rows header requires no CPUID bit of its own (set AT's four EBX features only)")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexrnd_plant.out", PLANT_ROW), ("evexrnd_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (r_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (r_\w+):' evexrnd_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexrnd_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexrnd_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexrnd_ops.S equals `--asm`")
    print("✅ mk_evexrnd_rows selftest" if ok else "⛔ mk_evexrnd_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-40s %s" % (op[0], op[6]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-82s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-mem" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
