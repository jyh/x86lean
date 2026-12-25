#!/usr/bin/env python3
"""hwprobe/mk_evexalign_rows.py — D540 set BO (Z3-C9): the quadword alignment VALIGNQ at EVEX.128, .256 and .512, at
registers 0-15 and 16-31, register and memory sources, refereed by SILICON alone (x86isa implements no EVEX encoding,
D481 §1). The two `EvexOp` arms D540 adds: `palignq` and `palignqm`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexalign_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register. VALIGNQ needs AVX512F (and VL below
512), inside set AT's four EBX features, so the rows header defines neither ZREQ_ECX7 nor ZREQ_EBX7 and set AT's line in `legs-ran`
covers the set (set BK's shape, D534).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, the SDM's text as integers (SDM Vol. 2C VALIGND/VALIGNQ, Operation): TEMP[2VL-1:VL] :=
                SRC1 (EVEX.vvvv, the HIGH half), TEMP[VL-1:0] := SRC2 (the r/m operand, the LOW half), SHIFT := imm8[0] at
                128, imm8[1:0] at 256, imm8[2:0] at 512, TEMP >>= 64·SHIFT, DEST := TEMP[VL-1:0], DEST[MAXVL-1:VL] := 0.
                ONE shift over the whole 2VL-bit concatenation, never per lane.
  THE RULE      a second derivation: the 2k quadwords (k = VL/64) as a LIST, src2's first, rotated left by SHIFT mod k
                (never a shift, never an integer wider than a quadword), the first k kept.
THE OPERANDS (D540 §2): slots i0 and i1 cycle each length's NAMED imm8 values (every SHIFT 0 .. k − 1, then 0x08 and 0xFF,
whose bits above the field must be masked), one counter per length; slot i2 is a seeded random imm8. Row s0 seeds every
quadword with a TAG (its register and its index), so an element taken from the wrong place reads as a different tag;
s1-s3 are random. No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a
64-byte boundary; every row is a RUN row. VALIGNQ has NO VEX spelling, so no `{evex}` is written; the selftest reads EVEX
(62) in every encoding. NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), VALIGND (0 in the corpus, D540 §1), an
address but the three offsets.

Usage: mk_evexalign_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                             --bytes | --selftest]
  --plant        flips bit 256 of one register row's expected ZMM18 (the lane-2 boundary): exactly that row must disagree
  --plant-mem    declares one source byte of one load row CHANGED: exactly that row must disagree (MEMORY), the buffer
                 compare's control for a set whose every memory access is a load
  --plant-op     declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --bytes        prints the BYTES block from clang (one assembly unit per form), for pasting
"""
import collections
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
MN = "valignq"
MNS = (MN,)
M64 = (1 << 64) - 1
FIELD = {128: 0x1, 256: 0x3, 512: 0x7}          # the SHIFT field: imm8[0], imm8[1:0], imm8[2:0]


def named_imms(ln):
    """Every SHIFT value at the length, then two imm8 values with bits ABOVE the field set."""
    return tuple(range(ln // 64)) + (0x08, 0xFF)


PLANT_ROW = "w_valignq_z_r_18_17_19_i0_s0"
PLANT_MEM_ROW = "w_valignq_z_m_18_17_i0_a0"


def ops():
    """(function, mnemonic, len, shape, dst, src1, src2, asm, imm). Shape r: three registers (src1 EVEX.vvvv, the HIGH
    half; src2 the r/m register, the LOW half); m: src2 the len/8 bytes at RBX. Slots i0 and i1 cycle the length's
    named imm8 values (one counter per length), slot i2 a seeded random imm8."""
    out = []
    for ln in (128, 256, 512):
        r = W[ln][1]
        k = 0
        named = named_imms(ln)
        shapes = [("r", d, a, s) for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3), (2, 1, 19)]] + \
                 [("m", d, a, None) for d, a in [(2, 1), (18, 17)]]
        for sh, d, a, s in shapes:
            regs = "%d_%d_%d" % (d, a, s) if sh == "r" else "%d_%d" % (d, a)
            for slot in range(3):
                fn = "w_%s_%s_%s_%s_i%d" % (MN, W[ln][0], sh, regs, slot)
                if slot < 2:
                    imm = named[k % len(named)]
                    k += 1
                else:
                    imm = random.Random("imm_" + fn).getrandbits(8)
                src = "%%%s%d" % (r, s) if sh == "r" else "(%rbx)"
                out.append((fn, MN, ln, sh, d, a, s,
                            "%s $0x%02x, %s, %%%s%d, %%%s%d" % (MN, imm, src, r, a, r, d), imm))
    return out


OPS = ops()
BYTES = {}
try:
    from evexalign_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def _alias(r, on):
    return r - 16 if (on and r is not None and r >= 16) else r


def _q(b, i):
    return int.from_bytes(b[8 * i:8 * i + 8], "little")


def shift_of(ln, imm, defect=None):
    """SHIFT, the SDM's field (with the wrong rule (c), the imm8 mod 8 at every length, as a defect)."""
    return imm % 8 if defect == "no-mask" else imm & FIELD[ln]


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, the SDM's text as integers. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm = op
    nb = ln // 8
    mask = (1 << ln) - 1
    regs = {r: bytearray(v) for r, v in regs.items()}
    s1 = int.from_bytes(regs[_alias(a, defect == "alias-v")], "little") & mask
    s2 = (int.from_bytes(regs[_alias(s, defect == "alias-x")], "little") if shape == "r"
          else int.from_bytes(buf[MID + off:MID + off + nb], "little")) & mask
    if defect == "swap-halves":
        s1, s2 = s2, s1
    sh = shift_of(ln, imm, defect)
    if defect == "per-lane":
        res = 0
        for lane in range(ln // 128):
            h, lo = (s1 >> (128 * lane)) & ((1 << 128) - 1), (s2 >> (128 * lane)) & ((1 << 128) - 1)
            res |= ((((h << 128) | lo) >> (64 * (sh & 1))) & ((1 << 128) - 1)) << (128 * lane)
    else:
        temp = (s1 << ln) | s2
        if defect == "shift-left":
            res = (temp << (64 * sh)) & mask
        elif defect == "dword":
            res = (temp >> (32 * sh)) & mask
        else:
            res = (temp >> (64 * sh)) & mask
    out = res.to_bytes(64, "little")
    dd = _alias(d, defect == "alias-r")
    if defect == "keep-high":
        regs[dd][:nb] = out[:nb]
    else:
        regs[dd][:] = bytes(out[:nb]) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: the 2k quadwords as a list (src2's first, then src1's), rotated left by SHIFT mod k, the first k kept."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm = op
    nb, k = ln // 8, ln // 64
    lo = bytes(regs[s]) if shape == "r" else bytes(buf[MID + off:MID + off + nb]) + bytes(64 - nb)
    hi = bytes(regs[a])
    qs = collections.deque([lo[8 * i:8 * i + 8] for i in range(k)] + [hi[8 * i:8 * i + 8] for i in range(k)])
    qs.rotate(-(imm % k))
    out = {r: bytes(v) for r, v in regs.items()}
    out[d] = b"".join(list(qs)[:k]) + bytes(64 - nb)
    return out, bytearray(buf)


WRONG = [
    ("(a) SRC1 and SRC2's halves swapped (src1 the LOW half)", "swap-halves"),
    ("(b) the concatenation shifted LEFT", "shift-left"),
    ("(c) the imm8 not masked to the length's field (mod 8 at every length)", "no-mask"),
    ("(d) the shift within each 128-bit lane (a PALIGNR-like rule, imm8[0])", "per-lane"),
    ("(e) dword elements (VALIGND's rule at the q spelling)", "dword"),
    ("(f1) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(f2) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(f3) the r/m register in 16-31 read from 0-15 (EVEX.X dropped)", "alias-x"),
    ("(g) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
]

ROWS = []


def _seeds(op, tag, rnd):
    seeds = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
    if tag == "s0":
        # every quadword a TAG: 0xA1<reg><index> in its top bytes over random low bytes, so a wrong element reads as a
        # different tag (and quadword 0's byte 0 stays odd, the frame's non-zero seed)
        for r in REGS:
            for i in range(8):
                seeds[r][8 * i + 6] = i
                seeds[r][8 * i + 7] = 0xA0 | (REGS.index(r) + 1)
    return {r: bytes(v) for r, v in seeds.items()}


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    for op in OPS:
        if op[3] == "m":
            offs = [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        else:
            offs = [("s%d" % t, 0) for t in range(4)]
        for tag, off in offs:
            rnd = random.Random("row_%s_%s" % (op[0], tag))
            seeds = _seeds(op, tag, rnd)
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = step(op, seeds, REF, off)
            other = rule(op, seeds, REF, off)
            if {r: bytes(v) for r, v in want[0].items()} != {r: bytes(v) for r, v in other[0].items()} \
                    or bytes(want[1]) != bytes(other[1]):
                raise SystemExit("⛔ the two derivations disagree on %s_%s" % (op[0], tag))
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, want))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, want in ROWS:
        got = step(op, seeds, REF, off, defect)
        if got[0] != want[0] or got[1] != want[1]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexalign_ops.S — D540 set BO (Z3-C9): the quadword alignment VALIGNQ in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexalign_rows.py --asm`; its selftest refuses a committed copy that differs, and",
           "   the probe refuses the run unless each function's bytes are the ones the generator declares. */", "",
           A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexalign_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "/* D540: no CPUID guard of its own -- set BO needs only set AT's four EBX features (VALIGNQ: AVX512F + VL) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = bytearray(b"".join(bytes(want[0][r]) for r in REGS))
        if plant and name == PLANT_ROW:
            o[64 * REGS.index(op[4]) + 32] ^= 1
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = 0, 0, bytes(64)
        if plant_mem and name == PLANT_MEM_ROW:
            woff, wlen = MID + off, 1
            wb = bytes([REF[MID + off] ^ 1]) + bytes(63)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(bytes(o)), woff, wlen, A.q(wb)))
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
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[7]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][7]]))
    return ('"""hwprobe/evexalign_bytes.py — GENERATED by `mk_evexalign_rows.py --bytes` (clang, one assembly unit '
            'per form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[7]]) for op in OPS) + "}\n")


def gnu_as():
    """The GNU assembler's argv on this box, or None (macOS's `as` is clang's)."""
    import shutil
    import subprocess
    a = shutil.which("as")
    if not a:
        return None
    v = subprocess.run([a, "--version"], capture_output=True, text=True).stdout
    return [a, "--64"] if v.startswith("GNU assembler") else None


def _gnu_bytes(asms, cmd):
    """{asm: hex} from the GNU assembler, one .s per form (a refusal is NAMED, never shifts a neighbour)."""
    import subprocess
    import tempfile
    import oracle_availability as OA
    out = {}
    with tempfile.TemporaryDirectory(prefix="x86lean-align-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: `EvexOp.mnemonic`'s C9 line."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    return set(re.findall(r'\| \.palignq \.\. \| \.palignqm \.\. => "([a-z0-9]+)"', src))


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[7] for op in OPS])
    bad = [op[0] for op in OPS if got[op[7]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    ga = gnu_as()
    if ga is None:
        print("  ◌ NOT RUN, declared: no GNU assembler on this box; GNU as's reading of every form is taken in CI's build "
              "job and on hwprobe's ubuntu leg")
    else:
        gg = _gnu_bytes(sorted({op[7] for op in OPS}), ga)
        gdiff = sorted(op[0] for op in OPS if gg[op[7]] != BYTES[op[0]])
        say(not gdiff, "GNU as encodes every form's text to the declared bytes (%d of %d differ%s)"
            % (len(gdiff), len(OPS), (": " + ", ".join(gdiff[:4])) if gdiff else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[2]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its function's length (00, 01, 10; %d)" % len(bs))
    # the map, opcode, EVEX.W and pp the SDM's table gives (EVEX.66.0F3A.W1 03 /r ib), read from the bytes; imm8 the last
    wrong_op = [op[0] for op in OPS if op[0] in bs and (bs[op[0]][1] & 3 != 3 or bs[op[0]][4] != 0x03
                                                        or (bs[op[0]][2] >> 7) != 1 or bs[op[0]][2] & 3 != 1
                                                        or bs[op[0]][-1] != op[8])]
    say(bs and not wrong_op, "every encoding is map 0F3A, pp 66, EVEX.W1, opcode 03, its last byte its imm8 (%d%s)"
        % (len(bs), (": %s" % wrong_op[:4]) if wrong_op else ""))
    mns = {o[1] for o in OPS}
    model = model_spellings()
    say(mns == set(MNS) == model, "the mnemonic has functions, and it is the model's spelling read from "
        "X86/Syntax.lean (%s)" % sorted(model))
    want = {(mn, ln, sh) for mn in MNS for ln in (128, 256, 512) for sh in "rm"}
    have = {(o[1], o[2], o[3]) for o in OPS}
    say(have == want, "every (mnemonic, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[1], o[2], o[3]), set()).add(all(r is None or r >= 16 for r in o[4:7]))
    say(all(v == {True, False} for v in banks.values()),
        "every (mnemonic, length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    alone = {}
    for o in OPS:
        if o[3] != "r":
            continue
        for i in (4, 5, 6):
            if o[i] >= 16 and all(o[k] < 16 for k in (4, 5, 6) if k != i):
                alone.setdefault((o[1], o[2]), set()).add(i)
    miss_alone = [(m, ln) for m in MNS for ln in (128, 256, 512) if alone.get((m, ln), set()) != {4, 5, 6}]
    say(not miss_alone, "every (mnemonic, length) has a row with EACH register operand ALONE in 16-31 (%d%s)"
        % (len(alone), (": missing %s" % miss_alone[:3]) if miss_alone else ""))
    build()
    say(True, "every row's two derivations agree (the SDM's 2VL-bit shift as integers, and a list rotation of the 2k "
        "quadwords): %d rows" % len(ROWS))
    imms = {}
    for o in OPS:
        imms.setdefault(o[2], set()).add(o[8])
    say(len(imms) == 3 and all(set(named_imms(ln)) <= v and v - set(named_imms(ln)) for ln, v in imms.items()),
        "every length runs every SHIFT value 0 .. k-1, 0x08 and 0xFF, and at least one other imm8 (%s)"
        % {ln: len(v) for ln, v in sorted(imms.items())})
    shapes_imm = {}
    for o in OPS:
        shapes_imm.setdefault((o[2], o[3]), set()).add(shift_of(o[2], o[8]))
    say(all(len(v) >= 2 for v in shapes_imm.values()),
        "every (length, shape) runs at least two distinct SHIFT values (%s)"
        % {"%d%s" % kk: len(v) for kk, v in sorted(shapes_imm.items())})
    masked = {o[2] for o in OPS if o[8] & ~FIELD[o[2]] & 0xFF and o[8] & FIELD[o[2]] != o[8] % 8}
    say(masked == {128, 256}, "at 128 and 256 some imm8 has a field that differs from imm8 mod 8, so (c) can be "
        "refused there; at 512 the two coincide by construction (%s)" % sorted(masked))
    crosses = [r[0] for r in ROWS if r[1][2] > 128 and shift_of(r[1][2], r[1][8]) % 2 == 1]
    say(crosses, "some row above EVEX.128 runs an ODD shift, which moves a quadword across a 128-bit lane (%d rows)"
        % len(crosses))
    # the tag row: quadword i of the destination carries the tag of element i + SHIFT of (lo, hi), read from the WANT
    tagged = [r for r in ROWS if r[0].endswith("_s0") and r[1][3] == "r"]
    tag_ok = 0
    for name, op, _off, seeds, _f, want in tagged:
        ln, k, sh = op[2], op[2] // 64, shift_of(op[2], op[8])
        exp = []
        for i in range(k):
            j = i + sh
            src = op[6] if j < k else op[5]
            exp.append((REGS.index(src) + 1, j % k))
        got_ = [(want[0][op[4]][8 * i + 7] & 0x0F, want[0][op[4]][8 * i + 6]) for i in range(k)]
        tag_ok += got_ == exp
    say(tagged and tag_ok == len(tagged), "every tagged register row's destination quadword i carries the tag of "
        "element i + SHIFT of (src2, src1) (%d of %d rows)" % (tag_ok, len(tagged)))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][2] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(wr and len(seen) == len(wr), "every write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    say(all(bytes(r[5][1]) == REF for r in ROWS), "no row writes memory (%d rows; the buffer is compared whole)" % len(ROWS))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    hd = header()
    say("ZREQ_ECX7" not in hd and "ZREQ_EBX7" not in hd,
        "the rows header requires no CPUID bit of its own (set AT's four EBX features only)")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexalign_plant.out", PLANT_ROW), ("evexalign_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (w_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (w_\w+):' evexalign_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexalign_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexalign_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexalign_ops.S equals `--asm`")
    print("✅ mk_evexalign_rows selftest" if ok else "⛔ mk_evexalign_rows selftest FAILED")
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
            print("%-40s %s" % (op[0], op[7]))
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
