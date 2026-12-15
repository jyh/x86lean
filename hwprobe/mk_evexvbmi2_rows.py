#!/usr/bin/env python3
"""hwprobe/mk_evexvbmi2_rows.py — D531 set BI (Z3-C6): the VBMI2 concatenating shifts VPSHLD{W,D,Q} and VPSHRD{W,D,Q} at
EVEX.128, .256 and .512, at registers 0-15 and 16-31, register and memory sources, refereed by SILICON alone (x86isa
implements no EVEX encoding, D481 §1). The two `EvexOp` arms D531 adds: `shd` and `shdm`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexvbmi2_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register. The rows header defines ZREQ_ECX7 =
CPUID 07H.0:ECX[6] (AVX512_VBMI2), so a part without it REFUSES by CPUID, exit 3 (D446's arm, set BF's shape).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays, ELEMENT BY ELEMENT, the SDM's text (SDM Vol. 2C VPSHLD/VPSHRD, Operation):
                VPSHLD: tmp := concat(SRC2.elem[j], SRC3.elem[j]) << (imm8 & (w-1)), DEST.elem[j] := tmp's HIGH half;
                VPSHRD: DEST.elem[j] := concat(SRC3.elem[j], SRC2.elem[j]) >> (imm8 & (w-1)), the LOW half; `concat`
                with its first operand high, SRC2 = EVEX.vvvv, SRC3 = the r/m operand; DEST[MAXVL-1:VL] := 0.
  THE RULE      a second derivation over w-bit INTEGERS, never a concat: VPSHLD (a << n) | (b >> (w - n)), VPSHRD
                (a >> n) | (b << (w - n)), each masked to w bits (the scalar SHLD/SHRD result's spelling; D531 P4's
                theorems in the model).
THE COUNTS (D531 §2): each (mnemonic, length, shape, registers) has three functions, slots i0 and i1 cycling through the
NAMED counts of its width (the corpus's five, 0x8 0xd 0x10 0x20 0x30, and 0, 1, w-1, w, w+1, 2w-1, 0xff: the mod-w rule
at each width), slot i2 a seeded random count.
No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a 64-byte boundary;
every row is a RUN row. NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), an address but the three offsets, the
variable-count spellings VPSHLDV*/VPSHRDV* (0 in the corpus; a different rule).

Usage: mk_evexvbmi2_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                             --bytes | --selftest]
  --plant        flips bit 256 of one vpshldd row's expected ZMM18 (the lane-2 boundary): exactly that row must disagree
  --plant-mem    declares one source byte of one vpshrdq load row CHANGED: exactly that row must disagree (MEMORY), the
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
WIDTH = {"w": 16, "d": 32, "q": 64}
MNS = tuple("vpsh%s%s" % (dr, k) for dr in ("ld", "rd") for k in "wdq")   # vpshldw vpshldd vpshldq vpshrdw vpshrdd vpshrdq
CORPUS_COUNTS = (0x08, 0x0d, 0x10, 0x20, 0x30)                            # D531 §1, the five the corpus runs


def named(w):
    """The NAMED counts at element width w: the corpus's five and the mod-w rule's edges, each once, ascending."""
    return tuple(sorted(set(CORPUS_COUNTS + (0, 1, w - 1, w, w + 1, 2 * w - 1, 0xff))))


PLANT_ROW = "o_vpshldd_z_r_18_17_19_i0_s0"
PLANT_MEM_ROW = "o_vpshrdq_z_m_18_17_i0_a0"
ZREQ_ECX7 = 0x40            # AVX512_VBMI2, CPUID 07H.0:ECX[6]
ZREQ_NAME = "AVX512_VBMI2"  # the name the probe's guard line prints for that bit (selftest: the probe source agrees)


def ops():
    """(function, mnemonic, len, shape, dst, src1, src2, asm, imm, left, w). Shape r: three registers; m: src2 the len/8
    bytes at RBX."""
    out = []
    for mn in MNS:
        left, w = mn[4:6] == "ld", WIDTH[mn[6]]
        nm = named(w)
        k = 0                                        # the slot counter, per mnemonic, so each cycles its NAMED list
        for ln in (128, 256, 512):
            r = W[ln][1]
            shapes = [("r", d, a, s) for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3)]] + \
                     [("m", d, a, None) for d, a in [(2, 1), (18, 17)]]
            for sh, d, a, s in shapes:
                regs = "%d_%d_%d" % (d, a, s) if sh == "r" else "%d_%d" % (d, a)
                for slot in range(3):
                    key = "%s_%d_%s_%s_i%d" % (mn, ln, sh, regs, slot)
                    if slot < 2:
                        imm = nm[k % len(nm)]
                        k += 1
                    else:
                        imm = random.Random("imm_" + key).getrandbits(8)
                    src2 = "%%%s%d" % (r, s) if sh == "r" else "(%rbx)"
                    out.append(("o_%s_%s_%s_%s_i%d" % (mn, W[ln][0], sh, regs, slot), mn, ln, sh, d, a, s,
                                "%s $0x%02x, %s, %%%s%d, %%%s%d" % (mn, imm, src2, r, a, r, d), imm, left, w))
    return out


OPS = ops()
BYTES = {}
try:
    from evexvbmi2_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays and one element at a time, the SDM's concat. Returns (regs', buf'); nothing here faults
    or writes memory."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm, left, w = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off
    src1 = bytes(regs[a - 16 if (defect == "alias-v" and a >= 16) else a])
    if defect == "dest-read":
        src1 = bytes(regs[d])
    src2 = bytes(regs[s]) if shape == "r" else bytes(buf[addr:addr + nb]) + bytes(64 - nb)
    if defect == "width-wrong":
        w = {16: 32, 32: 64, 64: 32}[w]
    if defect == "count-whole":
        n = imm
    elif defect == "count-scalar":
        n = imm & (63 if w == 64 else 31)
    else:
        n = imm & (w - 1)
    eb = w // 8
    out = bytearray(64)
    for j in range(512 // w):
        x = int.from_bytes(src1[j * eb:(j + 1) * eb], "little")      # SRC2 in the SDM's names (EVEX.vvvv)
        y = int.from_bytes(src2[j * eb:(j + 1) * eb], "little")      # SRC3 (the r/m operand)
        mask = (1 << w) - 1
        hi, lo = (x, y) if left else (y, x)                           # VPSHLD concat(SRC2, SRC3), VPSHRD concat(SRC3, SRC2)
        if defect == "concat-rev":
            hi, lo = lo, hi
        cat = (hi << w) | lo                                         # concat(hi, lo): hi in the high half
        if left:
            t = cat << n
            e = (t & mask) if defect == "half-rev" else ((t >> w) & mask)
        else:
            t = cat >> n
            e = ((t >> w) & mask) if defect == "half-rev" else (t & mask)
        out[j * eb:(j + 1) * eb] = e.to_bytes(eb, "little")
    dd = d - 16 if (defect == "alias-r" and d >= 16) else d
    if defect == "keep-high":
        regs[dd][:nb] = out[:nb]
    else:
        regs[dd][:] = bytes(out[:nb]) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: the or-of-shifts over w-bit integers, element by element, never a concat."""
    _fn, _mn, ln, shape, d, a, s, _asm, imm, left, w = op
    nb = ln // 8
    addr = MID + off
    S1 = int.from_bytes(regs[a], "little")
    S2 = int.from_bytes(regs[s], "little") if shape == "r" else int.from_bytes(buf[addr:addr + nb], "little")
    n, mask, acc = imm % w, (1 << w) - 1, 0
    for j in range(ln // w):
        x, y = (S1 >> (j * w)) & mask, (S2 >> (j * w)) & mask
        e = ((x << n) | (y >> (w - n))) if left else ((x >> n) | (y << (w - n)))
        acc |= (e & mask) << (j * w)
    out = {r: bytes(v) for r, v in regs.items()}
    out[d] = acc.to_bytes(64, "little")
    return out, bytearray(buf)


WRONG = [
    ("(a) the concat order reversed (VPSHLD from SRC3:SRC2, VPSHRD from SRC2:SRC3)", "concat-rev"),
    ("(b) the half reversed (VPSHLD keeping the low half, VPSHRD the high)", "half-rev"),
    ("(c) the count not reduced (imm8 whole, the 2w-bit concat shifted by up to 255)", "count-whole"),
    ("(d) the count masked as the scalar SHLD's (5 bits, 6 at q), not mod w", "count-scalar"),
    ("(e) DEST read in SRC2's place (the scalar instruction's roles)", "dest-read"),
    ("(f) the element width wrong (w at 32, d at 64, q at 32)", "width-wrong"),
    ("(g) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
    ("(h1) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(h2) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[3] == "r" else [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            rnd = random.Random("row_%s_%s" % (op[0], tag))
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
    out = ["/* hwprobe/evexvbmi2_ops.S — D531 set BI (Z3-C6): the VBMI2 concatenating shifts in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexvbmi2_rows.py --asm`; its selftest refuses a committed copy that differs, and",
           "   the probe refuses the run unless each function's bytes are the ones the generator declares. */", "",
           A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[7], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexvbmi2_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "#define ZREQ_ECX7 0x%xu  /* D531: %s, CPUID 07H.0:ECX[6], beside set AT's four EBX features */"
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
    return ('"""hwprobe/evexvbmi2_bytes.py — GENERATED by `mk_evexvbmi2_rows.py --bytes` (clang, one assembly unit '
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
    with tempfile.TemporaryDirectory(prefix="x86lean-vbmi2-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: `EvexShd.tag`'s suffixes after the two prefixes
    `EvexOp.mnemonic`'s C6 line names."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    t = re.search(r"def EvexShd\.tag : EvexShd → String\n((?:  \|.*\n)+)", src)
    p = re.search(r'\| \.shd k left \.\. \| \.shdm k left \.\. => \(if left then "([a-z]+)" else "([a-z]+)"\) \+\+ k\.tag',
                  src)
    if not (t and p):
        return set()
    return {pre + tag for pre in p.groups() for tag in re.findall(r'=> "([a-z])"', t.group(1))}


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
    say(bs and all(bs[op[0]][-1] == op[8] for op in OPS if op[0] in bs),
        "every encoding's last byte is its function's imm8 (%d)" % len(bs))
    # the opcode map and W bit the SDM's table gives (0F3A: P0's mm = 11; 70 W1 VPSHLDW, 71 W0/W1 D/Q, 72 W1 VPSHRDW,
    # 73 W0/W1 D/Q), read from the bytes, so a declared encoding of another instruction is refused by name
    opc = {"vpshldw": (0x70, 1), "vpshldd": (0x71, 0), "vpshldq": (0x71, 1),
           "vpshrdw": (0x72, 1), "vpshrdd": (0x73, 0), "vpshrdq": (0x73, 1)}
    wrong_op = [op[0] for op in OPS if op[0] in bs and (bs[op[0]][1] & 3 != 3 or bs[op[0]][4] != opc[op[1]][0]
                                                        or (bs[op[0]][2] >> 7) != opc[op[1]][1])]
    say(bs and not wrong_op, "every encoding is map 0F3A with its mnemonic's opcode and EVEX.W (%d%s)"
        % (len(bs), (": %s" % wrong_op[:4]) if wrong_op else ""))
    mns = {o[1] for o in OPS}
    model = model_spellings()
    say(mns == set(MNS) == model, "all six mnemonics have functions, and they are the model's spellings read from "
        "X86/Syntax.lean (%s)" % sorted(model))
    want = {(mn, ln, sh) for mn in MNS for ln in (128, 256, 512) for sh in "rm"}
    have = {(o[1], o[2], o[3]) for o in OPS}
    say(have == want, "every (mnemonic, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[1], o[2], o[3]), set()).add(all(r is None or r >= 16 for r in o[4:7]))
    say(all(v == {True, False} for v in banks.values()),
        "every (mnemonic, length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    lone = {(o[1], o[2]) for o in OPS if o[3] == "r" and o[5] >= 16 and o[4] < 16 and o[6] < 16} & \
        {(o[1], o[2]) for o in OPS if o[3] == "r" and o[4] >= 16 and o[5] < 16 and o[6] < 16}
    say(lone == {(mn, ln) for mn in MNS for ln in (128, 256, 512)},
        "every (mnemonic, length) has a row with src1 ALONE in 16-31 and one with the destination alone (%d)" % len(lone))
    for mn in MNS:
        nm = named(WIDTH[mn[6]])
        ran = {o[8] for o in OPS if o[1] == mn}
        miss = [t for t in nm if t not in ran]
        say(not miss, "%s runs all %d named counts (the corpus's five, 0, 1, w-1, w, w+1, 2w-1, 0xff)%s"
            % (mn, len(nm), (": missing %s" % ["0x%02x" % t for t in miss]) if miss else ""))
    over = {o[1] for o in OPS if o[8] >= o[10]}
    say(over == set(MNS), "every mnemonic runs a count at or above its width, where only mod w decides (%d)" % len(over))
    build()
    say(True, "every row's two derivations agree (the SDM's concat, element by element, and the or-of-shifts): %d rows"
        % len(ROWS))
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
    say(gn.get(6) == ZREQ_NAME and ZREQ_ECX7 == 1 << 6,
        "the probe's ECX guard line prints bit 6 as %s, the bit this rows header requires (it prints %s)"
        % (ZREQ_NAME, gn))
    say("#define ZREQ_ECX7 0x40u" in header(), "the rows header requires AVX512_VBMI2 (CPUID 07H.0:ECX[6])")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexvbmi2_plant.out", PLANT_ROW), ("evexvbmi2_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (o_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (o_\w+):' evexvbmi2_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexvbmi2_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexvbmi2_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexvbmi2_ops.S equals `--asm`")
    print("✅ mk_evexvbmi2_rows selftest" if ok else "⛔ mk_evexvbmi2_rows selftest FAILED")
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
