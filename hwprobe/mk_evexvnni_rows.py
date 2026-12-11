#!/usr/bin/env python3
"""hwprobe/mk_evexvnni_rows.py — D526 set BF (Z3-C1): the VNNI dot products VPDPWSSD and VPDPBUSD at EVEX.128, .256 and
.512, at registers 0-15 and 16-31, register and memory sources, refereed by SILICON alone (x86isa implements no EVEX
encoding, D481 §1). The two `EvexOp` arms D526 §4 added, `dp` and `dpm`, over `EvexDpKind ∈ {wssd, busd}`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexvnni_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register (set AU's pattern). The rows header
defines ZREQ_ECX7 = CPUID 07H.0:ECX[11] (AVX512_VNNI), so a part without it REFUSES by CPUID, exit 3 (D446's arm).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays over the frame, written from the SDM's two Operation sections (Vol. 2C VPDPWSSD,
                VPDPBUSD): per dword i of the length, VPDPWSSD adds SRC1.word[2i]·SRC2.word[2i] + SRC1.word[2i+1]·
                SRC2.word[2i+1] (both SIGNED) to ORIGDEST.dword[i]; VPDPBUSD adds the four products ZeroExtend(SRC1.byte
                [4i+j])·SignExtend(SRC2.byte[4i+j]); neither saturates; DEST[MAXVL-1:VL] ← 0.
  THE RULE      a second derivation in other terms: VPDPWSSD as set AV's OWN silicon-refereed textbook for `vpaddd`
                applied to the accumulator and set AV's `vpmaddwd` of the sources (`mk_evexa_rows.KIND`), which is D495
                §2's claim that the instruction is that composition, checked on every row; VPDPBUSD over 512-bit
                INTEGERS (shifts, masks and two's complement), never over byte arrays.
No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a 64-byte boundary;
every row is a RUN row. Every value of every arm's parameters runs (D526 §2): both kinds, all three lengths, registers
0-15 and 16-31 (all three operands in each band, and each of src1 and the destination alone in 16-31), the destination
IS src1 (register 2, D547: the forms appended last, so no earlier row's seeds move), register and memory sources. The seeds include each overflow case: an all-8000H dword in both sources (VPMADDWD's pair sum 2^31) and
an accumulator next to 7FFFFFFFH, and src1 bytes FFH against src2 bytes 7FH and 80H (a VPMADDUBSW pair out of 16 bits).
NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), the saturating spellings VPDPWSSDS and VPDPBUSDS, the
AVX-VNNI VEX encodings (D526 §1: 0 instances; CPUID 07H.1:EAX[4]), an address but the three offsets.

Usage: mk_evexvnni_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes |
                            --selftest]
  --plant        flips bit 256 of one vpdpbusd row's expected ZMM18 (the lane-2 boundary): exactly that row must disagree
  --plant-mem    declares one source byte of one vpdpwssd load row CHANGED: exactly that row must disagree (MEMORY), the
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
import mk_evexa_rows as AV  # noqa: E402  set AV: vpaddd's and vpmaddwd's lane textbook, refereed on silicon

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
KINDS = {"wssd": "vpdpwssd", "busd": "vpdpbusd"}
PLANT_ROW = "n_vpdpbusd_z_r_18_17_19_s0"
PLANT_MEM_ROW = "n_vpdpwssd_z_m_18_17_a0"
ZREQ_ECX7 = 0x800          # AVX512_VNNI, CPUID 07H.0:ECX[11]
ZREQ_NAME = "AVX512_VNNI"  # the name the probe's guard line prints for that bit (selftest: the probe source agrees)


def ops():
    """(function, kind, mnemonic, len, shape, dst, src1, src2, asm). Shape r: three registers; m: src2 the len/8 bytes
    at RBX."""
    out = []
    for k, mn in KINDS.items():
        for ln in (128, 256, 512):
            w = W[ln][1]
            for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3)]:
                out.append(("n_%s_%s_r_%d_%d_%d" % (mn, W[ln][0], d, a, s), k, mn, ln, "r", d, a, s,
                            "%s %%%s%d, %%%s%d, %%%s%d" % (mn, w, s, w, a, w, d)))
            for d, a in [(2, 1), (18, 17)]:
                out.append(("n_%s_%s_m_%d_%d" % (mn, W[ln][0], d, a), k, mn, ln, "m", d, a, None,
                            "%s (%%rbx), %%%s%d, %%%s%d" % (mn, w, a, w, d)))
    # ⭐ D547 (kent's LOW 1 on #266): the destination IS src1, register 2, every kind and length. APPENDED after every
    # earlier form, because `build` draws every row's seeds from ONE stream in OPS order: inserted mid-list they would
    # re-seed every later row, and those rows' silicon readings (P3) would describe rows that no longer exist.
    for k, mn in KINDS.items():
        for ln in (128, 256, 512):
            w = W[ln][1]
            out.append(("n_%s_%s_r_2_2_3" % (mn, W[ln][0]), k, mn, ln, "r", 2, 2, 3,
                        "%s %%%s3, %%%s2, %%%s2" % (mn, w, w, w)))
    return out


OPS = ops()
BYTES = {}
try:
    from evexvnni_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def dwords(b, n, signed=False):
    return [int.from_bytes(b[4 * i:4 * i + 4], "little", signed=signed) for i in range(n)]


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, k, _mn, ln, shape, d, a, s, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off
    src1 = bytes(regs[a - 16 if (defect == "alias-v" and a >= 16) else a][:nb])
    src2 = bytes(regs[s][:nb]) if shape == "r" else bytes(buf[addr:addr + nb])
    acc = bytes(regs[d][:nb])
    if defect == "staged-dst":
        # (i) D547 (kent's LOW 1 on #266): THE COMPOSITION THROUGH THE REGISTER FILE. The first half of each dword's
        # products is added into the destination, which is WRITTEN, and src1 is RE-READ for the second half. Right
        # whenever the destination is not src1 (the sum is the same mod 2^32), wrong when they are one register.
        def prods(s1, i, js):
            if k == "wssd":
                return sum(int.from_bytes(s1[4 * i + 2 * j:4 * i + 2 * j + 2], "little", signed=True)
                           * int.from_bytes(src2[4 * i + 2 * j:4 * i + 2 * j + 2], "little", signed=True) for j in js)
            return sum(s1[4 * i + j] * (src2[4 * i + j] - 256 if src2[4 * i + j] >= 128 else src2[4 * i + j])
                       for j in js)
        j1, j2 = ((0,), (1,)) if k == "wssd" else ((0, 1), (2, 3))
        mid = b"".join(((int.from_bytes(acc[4 * i:4 * i + 4], "little", signed=True) + prods(src1, i, j1))
                        % (1 << 32)).to_bytes(4, "little") for i in range(nb // 4))
        regs[d][:] = mid + bytes(64 - nb)
        src1 = bytes(regs[a][:nb])
        out = b"".join(((int.from_bytes(mid[4 * i:4 * i + 4], "little", signed=True) + prods(src1, i, j2))
                        % (1 << 32)).to_bytes(4, "little") for i in range(nb // 4))
        regs[d][:] = out + bytes(64 - nb)
        return regs, bytearray(buf)
    out = bytearray()
    for i in range(nb // 4):
        if k == "wssd":
            w1 = [int.from_bytes(src1[4 * i + 2 * j:4 * i + 2 * j + 2], "little", signed=True) for j in (0, 1)]
            w2 = [int.from_bytes(src2[4 * i + 2 * j:4 * i + 2 * j + 2], "little", signed=True) for j in (0, 1)]
            p = [w1[j] * w2[j] for j in (0, 1)]
            pair = p[0] + p[1]
            if defect == "maddwd-sat":
                pair = min(pair, 0x7FFFFFFF)
        else:
            b1 = [src1[4 * i + j] for j in range(4)]
            b2 = [src2[4 * i + j] for j in range(4)]
            sx = lambda v: v - 256 if v >= 128 else v
            if defect in ("busd-src1-signed", "busd-swap"):
                b1 = [sx(v) for v in b1]
            if defect == "busd-swap":
                b2 = [v & 0xff for v in b2]
            else:
                b2 = [sx(v) for v in b2]
            p = [b1[j] * b2[j] for j in range(4)]
            if defect == "busd-pair-sat":
                pair = sum(max(-32768, min(32767, p[2 * h] + p[2 * h + 1])) for h in (0, 1))
            else:
                pair = sum(p)
        o = int.from_bytes(acc[4 * i:4 * i + 4], "little", signed=True)
        if defect == "no-acc":
            o = 0
        v = o + pair
        if defect == "wssd-sat" and k == "wssd":
            v = max(-(1 << 31), min((1 << 31) - 1, v))
        out += (v % (1 << 32)).to_bytes(4, "little")
    dd = d - 16 if (defect == "alias-r" and d >= 16) else d
    if defect == "keep-high":
        regs[dd][:nb] = out
    else:
        regs[dd][:] = bytes(out) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: set AV's vpaddd of the accumulator and its vpmaddwd of the sources (VPDPWSSD); 512-bit integers
    (VPDPBUSD)."""
    _fn, k, _mn, ln, shape, d, a, s, _asm = op
    nb = ln // 8
    addr = MID + off
    out = {r: bytes(v) for r, v in regs.items()}
    s2 = bytes(regs[s][:nb]) if shape == "r" else bytes(buf[addr:addr + nb])
    if k == "wssd":
        res = b"".join(AV.KIND["vpaddd"](regs[d][16 * l:16 * l + 16],
                                         AV.KIND["vpmaddwd"](regs[a][16 * l:16 * l + 16], s2[16 * l:16 * l + 16]))
                       for l in range(nb // 16))
    else:
        x, y, z = (int.from_bytes(regs[a][:nb], "little"), int.from_bytes(s2, "little"),
                   int.from_bytes(regs[d][:nb], "little"))
        acc = 0
        for i in range(nb // 4):
            t = (z >> (32 * i)) & 0xFFFFFFFF
            for j in range(4):
                u = (x >> (32 * i + 8 * j)) & 0xFF                     # ZeroExtend(SRC1.byte)
                v = (y >> (32 * i + 8 * j)) & 0xFF
                v = v - ((v & 0x80) << 1)                              # SignExtend(SRC2.byte)
                t = (t + u * v) & 0xFFFFFFFF
            acc |= t << (32 * i)
        res = acc.to_bytes(nb, "little")
    out[d] = res + bytes(64 - nb)
    return out, bytearray(buf)


WRONG = [
    ("(a) vpdpwssd SATURATING its final add (VPDPWSSDS's rule)", "wssd-sat"),
    ("(b) the VPMADDWD pair sum saturated to 7FFFFFFFH before the add", "maddwd-sat"),
    ("(c) vpdpbusd reading src1's bytes SIGNED", "busd-src1-signed"),
    ("(d) vpdpbusd with the roles swapped (src1 signed, src2 unsigned)", "busd-swap"),
    ("(e) vpdpbusd's pairs saturated to 16 bits (VPMADDUBSW's rule)", "busd-pair-sat"),
    ("(f) the accumulator not read (dst := the products alone)", "no-acc"),
    ("(g) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
    ("(h1) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(h2) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(i) the destination WRITTEN between the pair's products, src1 re-read (D547)", "staged-dst"),
]

ROWS = []


def seeds_for(op, tag, rnd):
    """512 random bits a register; the `x` rows plant each overflow case in dword 0 of every lane (so every length
    carries it) — wssd: both sources' words 8000H and the accumulator 7FFFFFF0H; busd: src1's bytes FFH, src2's 7FH,
    7FH, 80H, 80H in lanes 0-1 and all 7FH in lanes 2-3, the accumulator 7FFFFFF0H."""
    z = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
    if tag == "x":
        _fn, k, _mn, _ln, shape, d, a, s, _asm = op
        for l in range(4):
            o = 16 * l
            z[d][o:o + 4] = (0x7FFFFFF0).to_bytes(4, "little")
            if k == "wssd":
                z[a][o:o + 4] = bytes([0x00, 0x80, 0x00, 0x80])
                if s is not None:
                    z[s][o:o + 4] = bytes([0x00, 0x80, 0x00, 0x80])
            else:
                z[a][o:o + 4] = bytes([0xff] * 4)
                if s is not None:
                    z[s][o:o + 4] = bytes([0x7f, 0x7f, 0x80, 0x80] if l < 2 else [0x7f] * 4)
    return {r: bytes(v) for r, v in z.items()}


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    rnd = random.Random(5260)
    for op in OPS:
        offs = [("s0", 0), ("s1", 0), ("x", 0)] if op[4] == "r" else [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            seeds = seeds_for(op, tag, rnd)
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
    out = ["/* hwprobe/evexvnni_ops.S — D526 set BF (Z3-C1): the VNNI dot products in set AT's frame (evexmov_probe.c):",
           "   ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED by",
           "   `mk_evexvnni_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
           "   unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[8], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexvnni_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "#define ZREQ_ECX7 0x%xu  /* D526: %s, CPUID 07H.0:ECX[11], beside set AT's four EBX features */"
        % (ZREQ_ECX7, ZREQ_NAME)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = bytearray(b"".join(bytes(want[0][r]) for r in REGS))
        if plant and name == PLANT_ROW:
            o[64 * REGS.index(op[5]) + 32] ^= 1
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
    got = OA.encode_forms([op[8] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[8]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][8]]))
    return ('"""hwprobe/evexvnni_bytes.py — GENERATED by `mk_evexvnni_rows.py --bytes` (clang, one assembly unit per form).\n'
            'Do not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[8]]) for op in OPS) + "}\n")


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
    with tempfile.TemporaryDirectory(prefix="x86lean-vnni-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_kinds():
    """The mnemonics the MODEL implements, read from X86/Syntax.lean's `EvexDpKind.mnemonic` (so the generator and the
    AST cannot name different sets)."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    m = re.search(r"def EvexDpKind\.mnemonic : EvexDpKind → String\n((?:  \|.*\n)+)", src)
    return set(re.findall(r'=> "([a-z0-9]+)"', m.group(1))) if m else set()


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
    got = OA.encode_forms([op[8] for op in OPS])
    bad = [op[0] for op in OPS if got[op[8]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    ga = gnu_as()
    if ga is None:
        print("  ◌ NOT RUN, declared: no GNU assembler on this box; GNU as's reading of every form is taken in CI's build "
              "job and on hwprobe's ubuntu leg")
    else:
        gg = _gnu_bytes(sorted({op[8] for op in OPS}), ga)
        gdiff = sorted(op[0] for op in OPS if gg[op[8]] != BYTES[op[0]])
        say(not gdiff, "GNU as encodes every form's text to the declared bytes (%d of %d differ%s)"
            % (len(gdiff), len(OPS), (": " + ", ".join(gdiff[:4])) if gdiff else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[3]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62), never AVX-VNNI's VEX, with L'L its function's length (00, 01, 10; %d)" % len(bs))
    op_byte = {"wssd": 0x52, "busd": 0x50}
    say(bs and all(bs[op[0]][4] == op_byte[op[1]] and (bs[op[0]][1] & 3) == 2 and (bs[op[0]][2] & 0x83) == 0x01
                   for op in OPS if op[0] in bs),
        "every encoding is 0F38 (mm 10), pp 66, W0, opcode 52H (vpdpwssd) or 50H (vpdpbusd), never the saturating 53H/51H")
    mns = {o[2] for o in OPS}
    model = model_kinds()
    say(mns == set(KINDS.values()) == model,
        "the 2 mnemonics each have functions, and they are the model's `EvexDpKind.mnemonic` read from X86/Syntax.lean "
        "(%s)" % sorted(model))
    want = {(k, ln, sh) for k in KINDS for ln in (128, 256, 512) for sh in "rm"}
    have = {(o[1], o[3], o[4]) for o in OPS}
    say(have == want, "every (kind, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[1], o[3], o[4]), set()).add(all(r is None or r >= 16 for r in o[5:8]))
    say(all(v == {True, False} for v in banks.values()),
        "every (kind, length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    lone = {(o[1], o[3]) for o in OPS if o[4] == "r" and o[6] >= 16 and o[5] < 16 and o[7] < 16} & \
        {(o[1], o[3]) for o in OPS if o[4] == "r" and o[5] >= 16 and o[6] < 16 and o[7] < 16}
    say(lone == {(k, ln) for k in KINDS for ln in (128, 256, 512)},
        "every (kind, length) has a row with src1 ALONE in 16-31 and one with the destination alone (%d)" % len(lone))
    build()
    say(True, "every row's two derivations agree (the SDM textbook, and set AV's vpaddd∘vpmaddwd or the integer rule): "
              "%d rows" % len(ROWS))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][3] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][5]][r[1][3] // 8:]) and any(r[3][r[1][5]][r[1][3] // 8:])]
    say(wr and len(seen) == len(wr), "every write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    say(all(bytes(r[5][1]) == REF for r in ROWS), "no row writes memory (%d rows; the buffer is compared whole)" % len(ROWS))
    xs = [r for r in ROWS if r[0].endswith("_x")]
    say(len(xs) == sum(o[4] == "r" for o in OPS) == 2 * 3 * 5 and all(r[1][4] == "r" for r in xs),   # 5: D547's alias
        "the overflow rows: one per register function (%d)" % len(xs))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    gn = guard_names()
    say(gn.get(11) == ZREQ_NAME and ZREQ_ECX7 == 1 << 11,
        "the probe's ECX guard line prints bit 11 as %s, the bit this rows header requires (it prints %s)"
        % (ZREQ_NAME, gn))
    say("#define ZREQ_ECX7 0x800u" in header(), "the rows header requires AVX512_VNNI (CPUID 07H.0:ECX[11])")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexvnni_plant.out", PLANT_ROW), ("evexvnni_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (n_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (n_\w+):' evexvnni_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexvnni_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexvnni_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexvnni_ops.S equals `--asm`")
    print("✅ mk_evexvnni_rows selftest" if ok else "⛔ mk_evexvnni_rows selftest FAILED")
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
            print("%-40s %s" % (op[0], op[8]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-75s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-mem" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
