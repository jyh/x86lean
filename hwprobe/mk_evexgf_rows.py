#!/usr/bin/env python3
"""hwprobe/mk_evexgf_rows.py — D537 set BM (Z3-C11b): the GF(2) affine transform VGF2P8AFFINEQB at EVEX.128, .256 and
.512, at registers 0-15 and 16-31, register and memory sources, refereed by SILICON alone (x86isa implements no EVEX
encoding, D481 §1). The two `EvexOp` arms D537 adds: `gfaff` and `gfaffm`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexgf_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register. The rows header defines ZREQ_ECX7 =
CPUID 07H.0:ECX[8] (GFNI), so a part without it REFUSES by CPUID, exit 3 (D446's arm).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays, BYTE BY BYTE AND BIT BY BIT, the SDM's text (SDM Vol. 2B GF2P8AFFINEQB,
                Operation): for quadword j and byte b, DEST.qword[j].byte[b] := affine_byte(SRC2.qword[j],
                SRC1.qword[j].byte[b], imm8), where retbyte.bit[i] := parity(tsrc2qw.byte[7-i] AND src1byte) XOR
                imm8.bit[i]; SRC1 = EVEX.vvvv (the BYTES), SRC2 = the r/m operand (the MATRIX); DEST[MAXVL-1:VL] := 0.
  THE RULE      a second derivation: the 8x8 bit matrix transposed into eight integer COLUMNS over GF(2), and the product
                computed as the XOR of the columns the byte's set bits select (never a parity, never a row), then imm8.
THE OPERANDS (D537 §2): a register function's rows s0 and s1 put the NAMED matrices (the identity 0x0102040810204080,
zero, all-ones, and the AES S-box's affine matrix 0xF1E3C78F1F3E7CF8) in its matrix quadwords, so every length runs all
four; s2 and s3 are random. Slots i0 and i1 cycle the NAMED imm8 values (0, 0x63, 0x10, 0xFF), slot i2 is a seeded
random imm8. No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a 64-byte
boundary; every row is a RUN row. GFNI HAS A VEX SPELLING, so an xmm/ymm form whose registers are all 0-15 is written
`{evex}` (an assembler would otherwise pick VEX, a different form); the selftest reads EVEX (62) in every encoding. NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), the VEX and legacy GFNI
spellings (0 in the corpus's register-file bucket, D537 §2), an address but the three offsets.

Usage: mk_evexgf_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                          --bytes | --selftest]
  --plant        flips bit 256 of one register row's expected ZMM18 (the lane-2 boundary): exactly that row must disagree
  --plant-mem    declares one source byte of one load row CHANGED: exactly that row must disagree (MEMORY), the buffer
                 compare's control for a set whose every memory access is a load
  --plant-op     declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --bytes        prints the BYTES block from clang (one assembly unit per form), for pasting
"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
from legs_ran import SETS  # noqa: E402  the sets that a leg may refuse (D775)
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
MN = "vgf2p8affineqb"
MNS = (MN,)
M64 = (1 << 64) - 1
IDENT = 0x0102040810204080       # row i (bit i of the result) is byte 7 - i: byte 0 = 0x80 ... byte 7 = 0x01
AES = 0xF1E3C78F1F3E7CF8         # the AES S-box's affine matrix (with imm8 0x63, after the inverse)
NAMED_MATS = (IDENT, 0, M64, AES)
NAMED_IMMS = (0x00, 0x63, 0x10, 0xFF)

PLANT_ROW = "f_vgf2p8affineqb_z_r_18_17_19_i0_s0"
PLANT_MEM_ROW = "f_vgf2p8affineqb_z_m_18_17_i0_a0"
ZREQ_ECX7 = 0x100           # GFNI, CPUID 07H.0:ECX[8]
ZREQ_NAME = "GFNI"          # the name the probe's guard line prints for that bit (selftest: the probe source agrees)


def ops():
    """(function, mnemonic, len, shape, dst, src1, src2, asm, imm). Shape r: three registers (src1 EVEX.vvvv, the bytes;
    src2 the r/m register, the matrix); m: src2 the len/8 bytes at RBX. Slots i0 and i1 cycle NAMED_IMMS (one counter for
    the mnemonic), slot i2 a seeded random imm8."""
    out = []
    k = 0
    for ln in (128, 256, 512):
        r = W[ln][1]
        shapes = [("r", d, a, s) for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3), (2, 1, 19)]] + \
                 [("m", d, a, None) for d, a in [(2, 1), (18, 17)]]
        for sh, d, a, s in shapes:
            regs = "%d_%d_%d" % (d, a, s) if sh == "r" else "%d_%d" % (d, a)
            for slot in range(3):
                fn = "f_%s_%s_%s_%s_i%d" % (MN, W[ln][0], sh, regs, slot)
                if slot < 2:
                    imm = NAMED_IMMS[k % len(NAMED_IMMS)]
                    k += 1
                else:
                    imm = random.Random("imm_" + fn).getrandbits(8)
                src = "%%%s%d" % (r, s) if sh == "r" else "(%rbx)"
                # GFNI has a VEX spelling, so an assembler picks VEX for xmm/ymm at registers 0-15: `{evex}` forces the
                # EVEX encoding this set referees (mk_evexbc_rows.py's and mk_evexfp_rows.py's rule)
                pre = "{evex} " if ln != 512 and all(x < 16 for x in (d, a, s) if x is not None) else ""
                out.append((fn, MN, ln, sh, d, a, s,
                            "%s%s $0x%02x, %s, %%%s%d, %%%s%d" % (pre, MN, imm, src, r, a, r, d), imm))
    return out


OPS = ops()
BYTES = {}
try:
    from evexgf_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def _alias(r, on):
    return r - 16 if (on and r is not None and r >= 16) else r


def _q(b, i):
    return int.from_bytes(b[8 * i:8 * i + 8], "little")


def _parity(v):
    p = 0
    for i in range(8):
        p ^= (v >> i) & 1
    return p


def affine_byte(a, x, imm, defect=None):
    """The SDM's affine_byte, bit by bit (with the wrong rules (a)-(c) as defects)."""
    out = 0
    for i in range(8):
        row = (a >> (8 * (i if defect == "row-order" else 7 - i))) & 0xff
        ib = (imm >> (7 - i if defect == "imm-rev" else i)) & 1
        bit = _parity(row & x) ^ (0 if defect == "no-imm" else ib)
        out |= bit << i
    return out


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays and one byte at a time, the SDM's text. Returns (regs', buf'); nothing here faults or
    writes memory."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    s1 = bytes(regs[_alias(a, defect == "alias-v")])
    s2 = bytes(regs[_alias(s, defect == "alias-x")]) if shape == "r" else bytes(buf[MID + off:MID + off + nb]) + bytes(64 - nb)
    if defect == "swap-roles":
        s1, s2 = s2, s1
    out = bytearray(64)
    for j in range(8):
        qa = _q(s2, (j & ~1) if defect == "low-qword" else j)
        for b in range(8):
            out[8 * j + b] = affine_byte(qa, s1[8 * j + b], imm, defect)
    dd = _alias(d, defect == "alias-r")
    if defect == "keep-high":
        regs[dd][:nb] = out[:nb]
    else:
        regs[dd][:] = bytes(out[:nb]) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: the matrix transposed into eight columns; the product the XOR of the columns the byte's bits select."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm = op
    nb = ln // 8
    S1 = int.from_bytes(regs[a], "little")
    S2 = int.from_bytes(regs[s], "little") if shape == "r" else int.from_bytes(buf[MID + off:MID + off + nb], "little")
    acc = 0
    for q in range(ln // 64):
        x, m = (S1 >> (64 * q)) & M64, (S2 >> (64 * q)) & M64
        rows = [(m >> (8 * (7 - i))) & 0xff for i in range(8)]                   # row i: the result's bit i
        cols = [sum(((rows[i] >> c) & 1) << i for i in range(8)) for c in range(8)]   # column c: input bit c's image
        for b in range(8):
            xb = (x >> (8 * b)) & 0xff
            y = imm
            for c in range(8):
                if (xb >> c) & 1:
                    y ^= cols[c]
            acc |= y << (64 * q + 8 * b)
    out = {r: bytes(v) for r, v in regs.items()}
    out[d] = acc.to_bytes(64, "little")
    return out, bytearray(buf)


WRONG = [
    ("(a) the matrix's bytes in the wrong order (row i = byte i, not byte 7 - i)", "row-order"),
    ("(b) the imm8 not XORed", "no-imm"),
    ("(c) the imm8's bits reversed", "imm-rev"),
    ("(d) SRC1 and SRC2's roles swapped (the bytes taken from the matrix operand)", "swap-roles"),
    ("(e) every quadword's matrix taken from its lane's LOW quadword", "low-qword"),
    ("(f1) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(f2) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(f3) the r/m register in 16-31 read from 0-15 (EVEX.X dropped)", "alias-x"),
    ("(g) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
]

ROWS = []


def _seeds(op, tag, rnd):
    seeds = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
    _fn, _mn, _ln, shape, _d, _a, s, _asm, _imm = op
    if shape == "r" and tag in ("s0", "s1"):
        t = 2 * int(tag[1])
        seeds[s][:] = b"".join(NAMED_MATS[(i + t) % 4].to_bytes(8, "little") for i in range(8))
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
    out = ["/* hwprobe/evexgf_ops.S — D537 set BM (Z3-C11b): the GF(2) affine transform VGF2P8AFFINEQB in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexgf_rows.py --asm`; its selftest refuses a committed copy that differs, and the",
           "   probe refuses the run unless each function's bytes are the ones the generator declares. */", "",
           A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexgf_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "#define ZREQ_ECX7 0x%xu  /* D537: %s, CPUID 07H.0:ECX[8], beside set AT's four EBX features */"
        % (ZREQ_ECX7, ZREQ_NAME)]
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
    return ('"""hwprobe/evexgf_bytes.py — GENERATED by `mk_evexgf_rows.py --bytes` (clang, one assembly unit '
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
    with tempfile.TemporaryDirectory(prefix="x86lean-gf-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: `EvexOp.mnemonic`'s C11b line."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    return set(re.findall(r'\| \.gfaff \.\. \| \.gfaffm \.\. => "([a-z0-9]+)"', src))


def guard_names():
    """{bit: name} the probe's ECX guard line prints, read from evexmov_probe.c's printf (the format and its
    `(c7 >> N) & 1u` arguments, in order)."""
    pc = open(os.path.join(HERE, "evexmov_probe.c"), encoding="utf-8").read()
    m = re.search(r'printf\("cpuid\.07\.ecx %08x  required %08x  ([^"]*)\\n", c7, ZREQ_ECX7((?:, \(c7 >> \d+\) & 1u)*)\);',
                  pc)
    if not m:
        return {}
    names = re.findall(r"(\w+)=%u", m.group(1))
    bits = [int(b) for b in re.findall(r"\(c7 >> (\d+)\)", m.group(2))]
    return dict(zip(bits, names)) if len(names) == len(bits) else {}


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
    # the map, opcode, EVEX.W and pp the SDM's table gives (EVEX.66.0F3A.W1 CE /r ib), read from the bytes; imm8 the last
    wrong_op = [op[0] for op in OPS if op[0] in bs and (bs[op[0]][1] & 3 != 3 or bs[op[0]][4] != 0xCE
                                                        or (bs[op[0]][2] >> 7) != 1 or bs[op[0]][2] & 3 != 1
                                                        or bs[op[0]][-1] != op[8])]
    say(bs and not wrong_op, "every encoding is map 0F3A, pp 66, EVEX.W1, opcode CE, its last byte its imm8 (%d%s)"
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
    say(True, "every row's two derivations agree (the SDM's text, bit by bit as a parity of matrix rows, and the XOR of "
        "matrix columns): %d rows" % len(ROWS))
    mats = {}
    for r in ROWS:
        if r[1][3] == "r" and r[0][-3:] in ("_s0", "_s1"):
            mats.setdefault(r[1][2], set()).update(_q(r[3][r[1][6]], i) for i in range(r[1][2] // 64))
    say(len(mats) == 3 and all(set(NAMED_MATS) <= v for v in mats.values()),
        "every length runs all four NAMED matrices (identity, zero, all-ones, AES) inside its length (%s)"
        % {k: len(set(NAMED_MATS) & v) for k, v in sorted(mats.items())})
    imms = {}
    for o in OPS:
        imms.setdefault((o[2], o[3]), set()).add(o[8])
    say(len(imms) == 6 and all(set(NAMED_IMMS) <= v and v - set(NAMED_IMMS) for v in imms.values()),
        "every (length, shape) runs all four NAMED imm8 values and at least one other (%d)" % len(imms))
    ident = [r[0] for r in ROWS if r[1][3] == "r" and r[1][8] == 0 and r[0].endswith("_s0")]
    ok_id = [n for n in ident for r in ROWS if r[0] == n
             and r[5][0][r[1][4]][:8] == r[3][r[1][5]][:8]]
    say(ident and ok_id == ident, "on the identity matrix with imm8 0 a row returns its bytes (quadword 0; %d of %d rows)"
        % (len(ok_id), len(ident)))
    say(affine_byte(AES, 0x01, 0x63) == 0x7C and affine_byte(AES, 0x8D, 0x63) == 0x77 and affine_byte(AES, 0, 0x63) == 0x63,
        "FIPS-197's S-box through the textbook: S(0)=0x63, S(1)=0x7c (inverse 1), S(2)=0x77 (inverse 0x8d)")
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
    gn = guard_names()
    say(gn.get(8) == ZREQ_NAME and ZREQ_ECX7 == 1 << 8,
        "the probe's ECX guard line prints bit 8 as %s, the bit this rows header requires (it prints %s)" % (ZREQ_NAME, gn))
    say("#define ZREQ_ECX7 0x100u" in header(), "the rows header requires GFNI (CPUID 07H.0:ECX[8])")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexgf_plant.out", PLANT_ROW), ("evexgf_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (f_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (f_\w+):' evexgf_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexgf_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    say("legs-ran:" in wf and "evexgf" in SETS, "hwprobe.yml carries the `legs-ran` job, and it asks this set (a run where every leg refused gives a notice)")
    try:
        committed = open(os.path.join(HERE, "evexgf_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexgf_ops.S equals `--asm`")
    print("✅ mk_evexgf_rows selftest" if ok else "⛔ mk_evexgf_rows selftest FAILED")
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
