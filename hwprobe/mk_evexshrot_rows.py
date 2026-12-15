#!/usr/bin/env python3
"""hwprobe/mk_evexshrot_rows.py — D534 set BK (Z3-C8): the variable word shifts VPSRLVW, VPSRAVW, VPSLLVW and the
immediate rotates VPROLD, VPRORD, VPROLQ, VPRORQ at EVEX.128, .256 and .512, at registers 0-15 and 16-31, the rotates
from a register and from memory, refereed by SILICON alone (x86isa implements no EVEX encoding, D481 §1). The three
`EvexOp` arms D534 adds: `shiftvw`, `prot` and `protm`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexshrot_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register. No C8 form needs a CPUID bit beyond
set AT's four (AVX512F, DQ, BW, VL), so the rows header requires no ECX bit (set BJ's shape).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays, ELEMENT BY ELEMENT, the SDM's text (SDM Vol. 2C VPSLLVW/VPSRLVW/VPSRAVW and
                VPROLD/VPROLQ/VPRORD/VPRORQ, Operation): a shift's word j of SRC1 (EVEX.vvvv) by the WHOLE word j of
                SRC2 (the r/m operand), a count above 15 giving 0 (logical) or 16 sign bits (arithmetic); a rotate's
                element j of SRC1 (the r/m operand) by COUNT = imm8 MOD w, DEST <- SRC1 << COUNT | SRC1 >> (w - COUNT)
                and the mirror, DEST = EVEX.vvvv for a rotate; DEST[MAXVL-1:VL] := 0.
  THE RULE      a second derivation: a shift over Python's unbounded integers with NO count guard (x << c masked, x >> c,
                and the signed word >> c, each exact for every c), a rotate as a rotation of the element's BIT STRING.
THE COUNTS (D534 §2): a shift row's count register carries, word by word, the NAMED counts (0, 1, 15, 16, 17, 255, 256,
0x7fff, 0x8000, 0xffff, then 2..14) in row s0, random counts below 16 in s1, random counts below 32 in s2 and random
16-bit words in s3; its SRC1 carries 0x8000 and 0x7fff beside random words. A rotate's (mnemonic, length, shape,
registers) has three functions, slots i0 and i1 cycling through the NAMED imm8 values of its width (0, 1, w-1, w, w+1,
0x10, 0x14, 0x20, 0x3f, 0x80, 0xff), slot i2 a seeded random imm8.
No form here has an alignment rule, so a rotate's memory row runs at two aligned addresses and at 0x48 past a 64-byte
boundary; every row is a RUN row. NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), an address but the three
offsets, the memory forms of the word shifts (the model has no arm, as the dword `shiftv` has none; 0 in the corpus), the
variable rotates VPROLV*/VPRORV* (0 in the corpus; a different count source).

Usage: mk_evexshrot_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                             --bytes | --selftest]
  --plant        flips bit 256 of one vpsrlvw row's expected ZMM18 (the lane-2 boundary): exactly that row must disagree
  --plant-mem    declares one source byte of one vprorq load row CHANGED: exactly that row must disagree (MEMORY), the
                 buffer compare's control for a set whose every memory access is a load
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
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
SHIFTS = ("vpsrlvw", "vpsravw", "vpsllvw")
ROTS = ("vprold", "vprord", "vprolq", "vprorq")
MNS = SHIFTS + ROTS
WIDTH = {"d": 32, "q": 64}
NAMED_COUNTS = (0, 1, 15, 16, 17, 255, 256, 0x7fff, 0x8000, 0xffff) + tuple(range(2, 15))
CORPUS_IMMS = (0x10, 0x14, 0x20)                                          # D534 §1, the three the corpus runs


def named_imms(w):
    """The NAMED imm8 values of a rotate at element width w: the mod-w rule's edges and the corpus's, each once."""
    return tuple(sorted(set((0, 1, w - 1, w, w + 1, 0x3f, 0x80, 0xff) + CORPUS_IMMS)))


PLANT_ROW = "v_vpsrlvw_z_r_18_17_19_s0"
PLANT_MEM_ROW = "v_vprorq_z_m_18_i0_a0"


def ops():
    """(function, mnemonic, len, shape, dst, src1, src2, asm, imm, kind, w). A shift (kind "sh"): shape r, dst/src1/src2
    registers, src1 EVEX.vvvv, src2 the r/m count, imm None, w 16. A rotate (kind "rot"): shape r (src1 the r/m register,
    src2 None) or m (src1 None: the len/8 bytes at RBX), dst EVEX.vvvv, imm the imm8, w 32 or 64."""
    out = []
    for mn in SHIFTS:
        for ln in (128, 256, 512):
            r = W[ln][1]
            for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3), (2, 1, 19)]:
                out.append(("v_%s_%s_r_%d_%d_%d" % (mn, W[ln][0], d, a, s), mn, ln, "r", d, a, s,
                            "%s %%%s%d, %%%s%d, %%%s%d" % (mn, r, s, r, a, r, d), None, "sh", 16))
    for mn in ROTS:
        w = WIDTH[mn[-1]]
        nm = named_imms(w)
        k = 0                                        # the slot counter, per mnemonic, so each cycles its NAMED list
        for ln in (128, 256, 512):
            r = W[ln][1]
            shapes = [("r", d, a) for d, a in [(2, 1), (18, 17), (2, 17), (18, 1)]] + [("m", d, None) for d in (2, 18)]
            for sh, d, a in shapes:
                regs = "%d_%d" % (d, a) if sh == "r" else "%d" % d
                for slot in range(3):
                    key = "%s_%d_%s_%s_i%d" % (mn, ln, sh, regs, slot)
                    if slot < 2:
                        imm = nm[k % len(nm)]
                        k += 1
                    else:
                        imm = random.Random("imm_" + key).getrandbits(8)
                    src = "%%%s%d" % (r, a) if sh == "r" else "(%rbx)"
                    out.append(("v_%s_%s_%s_%s_i%d" % (mn, W[ln][0], sh, regs, slot), mn, ln, sh, d, a, None,
                                "%s $0x%02x, %s, %%%s%d" % (mn, imm, src, r, d), imm, "rot", w))
    return out


OPS = ops()
BYTES = {}
try:
    from evexshrot_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def _alias(r, on):
    return r - 16 if (on and r is not None and r >= 16) else r


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays and one element at a time, the SDM's text. Returns (regs', buf'); nothing here faults or
    writes memory."""
    _fn, mn, ln, shape, d, a, s, _asm, imm, kind, w = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    out = bytearray(64)
    if kind == "sh":
        x_src = bytes(regs[_alias(a, defect == "alias-v")])
        c_src = bytes(regs[_alias(s, defect == "alias-x")])
        op_ = mn[2:5]                                                    # srl, sra, sll
        if defect == "op-swap":
            op_ = {"srl": "sra", "sra": "srl", "sll": "sll"}[op_]
        ew = 32 if defect == "dword-rule" else 16
        eb, mask = ew // 8, (1 << ew) - 1
        for j in range(64 // eb):
            x = int.from_bytes(x_src[j * eb:(j + 1) * eb], "little")
            c = int.from_bytes(c_src[j * eb:(j + 1) * eb], "little")
            if defect == "count-mod16":
                c &= 15
            elif defect == "count-lowbyte":
                c &= 0xff
            neg = (x >> (ew - 1)) & 1
            if c > ew - 1:                                               # the SDM: a count above 15 (31) is all out
                e = mask if (op_ == "sra" and neg and defect != "sra-big-zero") else 0
            elif op_ == "sll":
                e = (x << c) & mask
            elif op_ == "srl":
                e = x >> c
            else:                                                        # sra: shift in copies of the sign bit
                e = (x >> c) | ((mask << (ew - c)) & mask if neg else 0)
            out[j * eb:(j + 1) * eb] = e.to_bytes(eb, "little")
        dd = _alias(d, defect == "alias-r")
    else:
        src = bytes(regs[_alias(a, defect == "alias-x")]) if shape == "r" else \
            bytes(buf[MID + off:MID + off + nb]) + bytes(64 - nb)
        left = mn[4] == "l"
        if defect == "rot-dir":
            left = not left
        if defect == "rotq-mod32" and w == 64:
            n = imm % 32
        elif defect == "rot-noreduce":
            n = imm
        else:
            n = imm % w
        eb, mask = w // 8, (1 << w) - 1
        for j in range(64 // eb):
            x = int.from_bytes(src[j * eb:(j + 1) * eb], "little")
            if n >= w:                                                   # only the unreduced wrong rule reaches here
                e = 0
            elif left:
                e = ((x << n) | (x >> (w - n))) & mask
            else:
                e = ((x >> n) | (x << (w - n))) & mask
            out[j * eb:(j + 1) * eb] = e.to_bytes(eb, "little")
        dd = _alias(d, defect == "alias-v")                              # a rotate's DEST is EVEX.vvvv
    if defect == "keep-high":
        regs[dd][:nb] = out[:nb]
    else:
        regs[dd][:] = bytes(out[:nb]) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: a shift over unbounded integers with no count guard; a rotate as a rotation of the bit string."""
    _fn, mn, ln, shape, d, a, s, _asm, imm, kind, w = op
    nb = ln // 8
    acc = 0
    if kind == "sh":
        X, C = int.from_bytes(regs[a], "little"), int.from_bytes(regs[s], "little")
        for j in range(ln // 16):
            x, c = (X >> (16 * j)) & 0xffff, (C >> (16 * j)) & 0xffff
            sx = x - 0x10000 if x & 0x8000 else x
            e = {"sll": (x << c) & 0xffff, "srl": x >> c, "sra": (sx >> c) & 0xffff}[mn[2:5]]
            acc |= e << (16 * j)
    else:
        S = int.from_bytes(regs[a], "little") if shape == "r" else int.from_bytes(buf[MID + off:MID + off + nb], "little")
        n = imm % w
        for j in range(ln // w):
            bits = format((S >> (w * j)) & ((1 << w) - 1), "0%db" % w)     # most significant bit first
            rot = bits[n:] + bits[:n] if mn[4] == "l" else bits[w - n:] + bits[:w - n]
            acc |= int(rot, 2) << (w * j)
    out = {r: bytes(v) for r, v in regs.items()}
    out[d] = acc.to_bytes(64, "little")
    return out, bytearray(buf)


WRONG = [
    ("(a) the shift count masked to 4 bits (count mod 16, the scalar rule)", "count-mod16"),
    ("(b) an arithmetic count above 15 giving 0, not the sign fill", "sra-big-zero"),
    ("(c) the shift count read from its low byte only", "count-lowbyte"),
    ("(d) the dword rule (32-bit elements and counts) at the word spellings", "dword-rule"),
    ("(e) arithmetic and logical right shifts swapped", "op-swap"),
    ("(f) the rotate's direction swapped", "rot-dir"),
    ("(g) the rotate count not reduced (a count of w or more giving 0, as a shift would)", "rot-noreduce"),
    ("(h) the qword rotate's count reduced mod 32", "rotq-mod32"),
    ("(i1) the EVEX.vvvv operand in 16-31 read or written at 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(i2) a shift's destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(i3) the r/m register in 16-31 read from 0-15 (EVEX.X dropped)", "alias-x"),
    ("(j) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
]

ROWS = []


def _shift_seeds(op, tag, rnd):
    """A shift row's seeds: every register random, then the count register's words by the row's tag and SRC1's first
    two words 0x8000 and 0x7fff (the sign edge)."""
    seeds = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
    _fn, _mn, _ln, _sh, _d, a, s = op[:7]
    if tag == "s0":
        words = [NAMED_COUNTS[j % len(NAMED_COUNTS)] for j in range(32)]
    elif tag == "s1":
        words = [rnd.randrange(16) for _ in range(32)]
    elif tag == "s2":
        words = [rnd.randrange(32) for _ in range(32)]
    else:                                            # the last two named edges lead, so EVEX.128's 8 words see them too
        words = [0x8000, 0xffff] + [rnd.getrandbits(16) for _ in range(30)]
    seeds[s][:] = b"".join(x.to_bytes(2, "little") for x in words)
    seeds[a][0:4] = (0x8000).to_bytes(2, "little") + (0x7fff).to_bytes(2, "little")
    return {r: bytes(v) for r, v in seeds.items()}


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    for op in OPS:
        if op[9] == "sh":
            offs = [("s0", 0), ("s1", 0), ("s2", 0), ("s3", 0)]
        elif op[3] == "r":
            offs = [("s0", 0), ("s1", 0)]
        else:
            offs = [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            rnd = random.Random("row_%s_%s" % (op[0], tag))
            if op[9] == "sh":
                seeds = _shift_seeds(op, tag, rnd)
            else:
                seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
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
    out = ["/* hwprobe/evexshrot_ops.S — D534 set BK (Z3-C8): the variable word shifts and the immediate rotates in set",
           "   AT's frame (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in",
           "   the probe's buffer. GENERATED by `mk_evexshrot_rows.py --asm`; its selftest refuses a committed copy that",
           "   differs, and the probe refuses the run unless each function's bytes are the ones the generator declares. */",
           "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexshrot_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on)]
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
    return ('"""hwprobe/evexshrot_bytes.py — GENERATED by `mk_evexshrot_rows.py --bytes` (clang, one assembly unit '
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
    with tempfile.TemporaryDirectory(prefix="x86lean-shrot-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: the three names on `EvexOp.mnemonic`'s `shiftvw`
    line, and `EvexRot.tag`'s suffixes after the two prefixes its `prot` line names."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    sv = re.search(r'\| \.shiftvw op \.\. => match op with ((?:\| \.\w+ => "[a-z]+" ?)+)', src)
    t = re.search(r"def EvexRot\.tag : EvexRot → String\n((?:  \|.*\n)+)", src)
    p = re.search(r'\| \.prot k left \.\. \| \.protm k left \.\. => \(if left then "([a-z]+)" else "([a-z]+)"\) \+\+ k\.tag',
                  src)
    if not (sv and t and p):
        return set()
    return set(re.findall(r'=> "([a-z]+)"', sv.group(1))) | \
        {pre + tag for pre in p.groups() for tag in re.findall(r'=> "([a-z])"', t.group(1))}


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
    say(bs and all(bs[op[0]][-1] == op[8] for op in OPS if op[0] in bs and op[9] == "rot"),
        "every rotate's last byte is its function's imm8 (%d)" % sum(op[9] == "rot" for op in OPS))
    # the map, opcode, EVEX.W and ModRM.reg the SDM's tables give, read from the bytes, so a declared encoding of another
    # instruction is refused by name: the shifts 66.0F38.W1 10 (srlv) 11 (srav) 12 (sllv) /r; the rotates 66.0F 72 with
    # W0 (d) or W1 (q), ModRM.reg /1 (rol) or /0 (ror), and an imm8
    want_op = {"vpsrlvw": (2, 0x10, 1, None), "vpsravw": (2, 0x11, 1, None), "vpsllvw": (2, 0x12, 1, None),
               "vprold": (1, 0x72, 0, 1), "vprord": (1, 0x72, 0, 0), "vprolq": (1, 0x72, 1, 1), "vprorq": (1, 0x72, 1, 0)}
    wrong_op = []
    for op in OPS:
        b = bs.get(op[0])
        if b is None:
            continue
        mm, opc, wbit, reg = want_op[op[1]]
        if b[1] & 3 != mm or b[4] != opc or (b[2] >> 7) != wbit or (reg is not None and (b[5] >> 3) & 7 != reg):
            wrong_op.append(op[0])
    say(bs and not wrong_op, "every encoding carries its mnemonic's map, opcode, EVEX.W and (a rotate) ModRM.reg (%d%s)"
        % (len(bs), (": %s" % wrong_op[:4]) if wrong_op else ""))
    say(bs and all((bs[op[0]][2] & 3) == 1 for op in OPS if op[0] in bs), "every encoding's EVEX.pp is 66 (%d)" % len(bs))
    mns = {o[1] for o in OPS}
    model = model_spellings()
    say(mns == set(MNS) == model, "all seven mnemonics have functions, and they are the model's spellings read from "
        "X86/Syntax.lean (%s)" % sorted(model))
    want = {(mn, ln, "r") for mn in MNS for ln in (128, 256, 512)} | {(mn, ln, "m") for mn in ROTS for ln in (128, 256, 512)}
    have = {(o[1], o[2], o[3]) for o in OPS}
    say(have == want, "every (mnemonic, length, shape) has functions, a rotate's register AND memory source (%d of %d)"
        % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[1], o[2], o[3]), set()).add(all(r is None or r >= 16 for r in o[4:7]))
    say(all(v == {True, False} for v in banks.values()),
        "every (mnemonic, length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    hi = lambda o, i: o[i] is not None and o[i] >= 16  # noqa: E731
    lo = lambda o, i: o[i] is None or o[i] < 16  # noqa: E731
    alone = {}
    for o in OPS:
        if o[3] != "r":
            continue
        for i in (4, 5, 6):
            if hi(o, i) and all(lo(o, k) for k in (4, 5, 6) if k != i):
                alone.setdefault((o[1], o[2]), set()).add(i)
    need = {m: ({4, 5, 6} if m in SHIFTS else {4, 5}) for m in MNS}
    miss_alone = [(m, ln) for m in MNS for ln in (128, 256, 512) if alone.get((m, ln), set()) != need[m]]
    say(not miss_alone, "every (mnemonic, length) has a row with EACH register operand ALONE in 16-31 (%d%s)"
        % (len(alone), (": missing %s" % miss_alone[:3]) if miss_alone else ""))
    for mn in ROTS:
        nm = named_imms(WIDTH[mn[-1]])
        ran = {o[8] for o in OPS if o[1] == mn}
        miss = [t for t in nm if t not in ran]
        say(not miss, "%s runs all %d named imm8 values (0, 1, w-1, w, w+1, 0x10, 0x14, 0x20, 0x3f, 0x80, 0xff)%s"
            % (mn, len(nm), (": missing %s" % ["0x%02x" % t for t in miss]) if miss else ""))
    build()
    say(True, "every row's two derivations agree (the SDM's text, element by element, and the guard-free integers / the "
        "bit-string rotation): %d rows" % len(ROWS))
    counts = {}
    for r in ROWS:
        if r[1][9] == "sh":
            counts.setdefault(r[1][0], set()).update(
                int.from_bytes(r[3][r[1][6]][2 * j:2 * j + 2], "little") for j in range(r[1][2] // 16))
    named_ok = [f for f, cw in counts.items() if set(NAMED_COUNTS[:10]) <= cw]
    say(counts and len(named_ok) == len(counts), "every shift function's rows carry all ten named edge counts inside its "
        "length (0, 1, 15, 16, 17, 255, 256, 0x7fff, 0x8000, 0xffff; %d of %d functions)" % (len(named_ok), len(counts)))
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
    say("ZREQ_ECX7" not in header(), "the rows header requires no CPUID ECX bit (set AT's four EBX features only)")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexshrot_plant.out", PLANT_ROW), ("evexshrot_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (v_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (v_\w+):' evexshrot_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexshrot_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexshrot_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexshrot_ops.S equals `--asm`")
    print("✅ mk_evexshrot_rows selftest" if ok else "⛔ mk_evexshrot_rows selftest FAILED")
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
