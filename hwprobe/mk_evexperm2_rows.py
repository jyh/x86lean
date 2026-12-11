#!/usr/bin/env python3
"""hwprobe/mk_evexperm2_rows.py — D527 set BG (Z3-C2): the full-width variable permutes at EVEX.128, .256 and .512, at
registers 0-15 and 16-31, register and memory sources, refereed by SILICON alone (x86isa implements no EVEX encoding,
D481 §1). The four `EvexOp` arms D527 §4 added: `permbw`/`permbwm` (VPERMB, VPERMW: one table) and `perm2`/`perm2m`
(VPERMI2B/W/D/Q/PS/PD and VPERMT2B/W/D/Q/PS/PD: two tables).
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexperm2_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register. The rows header defines ZREQ_ECX7 =
CPUID 07H.0:ECX[1] (AVX512_VBMI, which the byte forms need), so a part without it REFUSES by CPUID, exit 3 (D446's arm).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays over the frame, by MODULAR arithmetic on each index element: one table, element
                i := DATA's element (idx_i mod n); two tables, j := idx_i mod 2n, element i := TABLE1's element j if j < n,
                else TABLE2's element j − n; n = len/w; DEST[MAXVL-1:VL] ← 0.
  THE RULE      a second derivation in the SDM's own terms (Vol. 2C VPERMB/VPERMW, VPERMI2*/VPERMT2*), over 512-bit
                INTEGERS: off := w·idx[i+id:i] (the index's low log2(n) bits), and for two tables the bit idx[i+id+1]
                chooses SRC2 over the other table — bit extraction and shifts, never `mod` and never byte arrays.
                VPERMI2*: the index is DEST, the tables SRC1 then SRC2; VPERMT2*: the index is SRC1, the tables DEST then
                SRC2.
No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a 64-byte boundary;
every row is a RUN row. Every value of every arm's parameters runs (D527 §2): all 14 spellings, all three lengths,
registers 0-15 and 16-31 (all three operands in each band, and src1 and the destination each alone in 16-31), VPERMT2's
destination IS its index register (register 2, D547: the forms appended last, so no earlier row's seeds move), register
and memory sources; random indexes set bits above log2(2n) on nearly every element, which the instruction ignores.
NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), an address but the three offsets.

Usage: mk_evexperm2_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes |
                             --selftest]
  --plant        flips bit 256 of one vpermt2b row's expected ZMM18: exactly that row must disagree
  --plant-mem    declares one source byte of one vpermb load row CHANGED: exactly that row must disagree (MEMORY), the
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
ONE = {"vpermb": 8, "vpermw": 16}
TWO = {"b": 8, "w": 16, "d": 32, "q": 64, "ps": 32, "pd": 64}
PLANT_ROW = "g_vpermt2b_z_r_18_17_19_s0"
PLANT_MEM_ROW = "g_vpermb_z_m_18_17_a0"
ZREQ_ECX7 = 0x2            # AVX512_VBMI, CPUID 07H.0:ECX[1]
ZREQ_NAME = "AVX512_VBMI"  # the name the probe's guard line prints for that bit (selftest: the probe source agrees)


def spellings():
    return set(ONE) | {"vperm%s2%s" % (t, k) for t in "it" for k in TWO}


def ops():
    """(function, kind, mnemonic, len, shape, dst, src1, src2, asm, w). kind: 'one', 'i2' or 't2'. Shape r: three
    registers; m: src2 (the data, or table 2) the len/8 bytes at RBX."""
    out = []
    forms = [("one", mn, w) for mn, w in ONE.items()] + \
            [(t + "2", "vperm%s2%s" % (t, k), w) for t in "it" for k, w in TWO.items()]
    for kind, mn, w in forms:
        for ln in (128, 256, 512):
            r = W[ln][1]
            for d, a, s in [(2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 3)]:
                out.append(("g_%s_%s_r_%d_%d_%d" % (mn, W[ln][0], d, a, s), kind, mn, ln, "r", d, a, s,
                            "%s %%%s%d, %%%s%d, %%%s%d" % (mn, r, s, r, a, r, d), w))
            for d, a in [(2, 1), (18, 17)]:
                out.append(("g_%s_%s_m_%d_%d" % (mn, W[ln][0], d, a), kind, mn, ln, "m", d, a, None,
                            "%s (%%rbx), %%%s%d, %%%s%d" % (mn, r, a, r, d), w))
    # ⭐ D547 (kent's LOW 1 on #266): VPERMT2's destination IS its index register (src1), register 2, every width and
    # length. APPENDED after every earlier form, because `build` draws every row's seeds from ONE stream in OPS order:
    # inserted mid-list they would re-seed every later row, and those rows' silicon readings (P3) would describe rows that
    # no longer exist.
    for kind, mn, w in forms:
        if kind != "t2":
            continue
        for ln in (128, 256, 512):
            r = W[ln][1]
            out.append(("g_%s_%s_r_2_2_3" % (mn, W[ln][0]), kind, mn, ln, "r", 2, 2, 3,
                        "%s %%%s3, %%%s2, %%%s2" % (mn, r, r, r), w))
    return out


OPS = ops()
BYTES = {}
try:
    from evexperm2_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def els(b, w, n):
    """the first n elements of w bits of b, unsigned."""
    e = w // 8
    return [int.from_bytes(b[e * i:e * i + e], "little") for i in range(n)]


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays and `mod`. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, kind, mn, ln, shape, d, a, s, _asm, w = op
    nb, e = ln // 8, w // 8
    n = ln // w
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off
    src1 = bytes(regs[a - 16 if (defect == "alias-v" and a >= 16) else a])
    src2 = bytes(regs[s]) if shape == "r" else bytes(buf[addr:addr + nb]) + bytes(64 - nb)
    dst = bytes(regs[d])
    if defect == "staged-dst" and kind == "t2":
        # (i) D547 (kent's LOW 1 on #266): TABLE 1 COPIED OUT, THE DESTINATION WRITTEN (cleared, as a model that
        # initialises its output register does), THEN THE INDEX READ. Right whenever the destination is not the index
        # register (table 1 is the copy), wrong when they are one register (the index then reads 0).
        regs[d][:] = bytes(64)
        src1 = bytes(regs[a])
    if kind == "one":
        idx_w = 8 if (defect == "vpermw-bytes" and mn == "vpermw") else w
        nn = 64 if (defect == "vpermb-count-512" and mn == "vpermb") else n
        idx = els(src1, idx_w, n)
        out = b"".join(src2[e * (j % nn):e * (j % nn) + e] for j in idx)
    else:
        idx_src, t1 = (dst, src1) if kind == "i2" else (src1, dst)
        if defect == "i2-roles" and kind == "i2":
            idx_src, t1 = src1, dst
        if defect == "t2-roles" and kind == "t2":
            idx_src, t1 = dst, src1
        out = b""
        for x in els(idx_src, w, n):
            if defect == "table-bit-high":
                sel, j = (x // (2 * n)) % 2, x % n
            elif defect == "no-reduce":
                sel, j = (1 if x >= n else 0), (x if x < n else x - n)
            else:
                xx = x % (2 * n)
                sel, j = (0, xx) if xx < n else (1, xx - n)
            t = t1 if sel == 0 else src2
            out += t[e * j:e * j + e] if e * j + e <= 64 else bytes(e)
    dd = d - 16 if (defect == "alias-r" and d >= 16) else d
    if defect == "keep-high":
        regs[dd][:nb] = out
    else:
        regs[dd][:] = bytes(out) + bytes(64 - nb)
    return regs, bytearray(buf)


def rule(op, regs, buf, off):
    """THE RULE: the SDM's bit extraction over 512-bit integers."""
    _fn, kind, _mn, ln, shape, d, a, s, _asm, w = op
    nb = ln // 8
    n = ln // w
    idbits = n.bit_length() - 1                  # log2(n): the element field's width; the table bit sits just above
    M = (1 << w) - 1
    addr = MID + off
    I = lambda r: int.from_bytes(regs[r], "little")
    S2 = I(s) if shape == "r" else int.from_bytes(buf[addr:addr + nb], "little")
    D, S1 = I(d), I(a)
    acc = 0
    for i in range(n):
        if kind == "one":
            x = (S1 >> (w * i)) & M
            acc |= ((S2 >> (w * (x & (n - 1)))) & M) << (w * i)
        else:
            x = ((D if kind == "i2" else S1) >> (w * i)) & M
            table = S2 if (x >> idbits) & 1 else (S1 if kind == "i2" else D)
            acc |= ((table >> (w * (x & (n - 1)))) & M) << (w * i)
    out = {r: bytes(v) for r, v in regs.items()}
    out[d] = acc.to_bytes(nb, "little") + bytes(64 - nb)
    return out, bytearray(buf)


WRONG = [
    ("(a) the table bit read one position too high (log2(2n))", "table-bit-high"),
    ("(b) VPERMI2's index taken from SRC1 and table 1 from DEST (T2's roles)", "i2-roles"),
    ("(c) VPERMT2's index taken from DEST and table 1 from SRC1 (I2's roles)", "t2-roles"),
    ("(d) the two-table index not reduced (bits above log2(2n) select)", "no-reduce"),
    ("(e) VPERMB counting n from 512 at every length (64 elements)", "vpermb-count-512"),
    ("(f) VPERMW's index read as bytes", "vpermw-bytes"),
    ("(g) bits 511:len KEPT (no EVEX zeroing)", "keep-high"),
    ("(h1) src1 in 16-31 read from 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(h2) a destination in 16-31 written to 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(i) VPERMT2's destination WRITTEN (cleared) after table 1 is read, before the index (D547)", "staged-dst"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    rnd = random.Random(5270)
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[4] == "r" else [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            if op[1] != "one":
                # BOTH TABLES IN EVERY ROW (the selftest's arm reads it): random indexes miss one table in 47 of 504 rows
                # (two elements a row at q/pd x 128). Element 0 clears the table bit, element 1 sets it; every other bit
                # of the index, the bits above log2(2n) included, stays random.
                _fn, kind, _mn, ln, _sh, d, a, _s, _asm, w = op
                r = d if kind == "i2" else a
                tb = 1 << ((ln // w).bit_length() - 1)
                z = int.from_bytes(seeds[r], "little")
                z &= ~tb
                z |= tb << w
                seeds[r] = z.to_bytes(64, "little")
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
    out = ["/* hwprobe/evexperm2_ops.S — D527 set BG (Z3-C2): the full-width variable permutes in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexperm2_rows.py --asm`; its selftest refuses a committed copy that differs, and the",
           "   probe refuses the run unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[8], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexperm2_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "#define ZREQ_ECX7 0x%xu  /* D527: %s, CPUID 07H.0:ECX[1], beside set AT's four EBX features */"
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
    return ('"""hwprobe/evexperm2_bytes.py — GENERATED by `mk_evexperm2_rows.py --bytes` (clang, one assembly unit per '
            'form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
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
    with tempfile.TemporaryDirectory(prefix="x86lean-perm2-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The 14 spellings the MODEL implements, read from X86/Syntax.lean's `EvexPermBW.mnemonic` and `EvexPerm2.tag`."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    m1 = re.search(r"def EvexPermBW\.mnemonic : EvexPermBW → String\n((?:  \|.*\n)+)", src)
    m2 = re.search(r"def EvexPerm2\.tag : EvexPerm2 → String\n((?:  \|.*\n)+)", src)
    one = set(re.findall(r'=> "([a-z0-9]+)"', m1.group(1))) if m1 else set()
    tags = set(re.findall(r'=> "([a-z0-9]+)"', m2.group(1))) if m2 else set()
    return one | {"vperm%s2%s" % (t, k) for t in "it" for k in tags}


def guard_names():
    """{bit: name} the probe's ECX guard line prints, read from evexmov_probe.c's printf."""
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
        "every encoding is EVEX (62) with L'L its function's length (00, 01, 10; %d)" % len(bs))
    mns = {o[2] for o in OPS}
    model = model_spellings()
    say(len(spellings()) == 14 and mns == spellings() == model,
        "the 14 mnemonics each have functions, and they are the model's spellings read from X86/Syntax.lean (%d, %d)"
        % (len(mns), len(model)))
    want = {(mn, ln, sh) for mn in spellings() for ln in (128, 256, 512) for sh in "rm"}
    have = {(o[2], o[3], o[4]) for o in OPS}
    say(have == want, "every (mnemonic, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[2], o[3], o[4]), set()).add(all(r is None or r >= 16 for r in o[5:8]))
    say(all(v == {True, False} for v in banks.values()),
        "every (mnemonic, length, shape) runs with all its registers in 0-15 AND all in 16-31 (%d)" % len(banks))
    lone = {(o[2], o[3]) for o in OPS if o[4] == "r" and o[6] >= 16 and o[5] < 16 and o[7] < 16} & \
        {(o[2], o[3]) for o in OPS if o[4] == "r" and o[5] >= 16 and o[6] < 16 and o[7] < 16}
    say(lone == {(mn, ln) for mn in spellings() for ln in (128, 256, 512)},
        "every (mnemonic, length) has a row with src1 ALONE in 16-31 and one with the destination alone (%d)" % len(lone))
    build()
    say(True, "every row's two derivations agree (the mod textbook, and the SDM's bit-extraction rule): %d rows" % len(ROWS))
    # what the rows exercise, measured from the rows themselves
    both = high = 0
    two = [r for r in ROWS if r[1][1] != "one"]
    for name, op, off, seeds, _f, _want in two:
        _fn, kind, _mn, ln, _sh, d, a, _s, _asm, w = op
        n = ln // w
        idx = els(seeds[d] if kind == "i2" else seeds[a], w, n)
        both += len({(x % (2 * n)) >= n for x in idx}) == 2
        high += any(x >= 2 * n for x in idx)
    say(two and both == len(two), "every two-table row's index selects BOTH tables (%d of %d)" % (both, len(two)))
    say(two and high == len(two), "every two-table row's index sets a bit above log2(2n) somewhere (%d of %d)"
        % (high, len(two)))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    wr = [r for r in ROWS if r[1][3] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][5]][r[1][3] // 8:]) and any(r[3][r[1][5]][r[1][3] // 8:])]
    say(wr and len(seen) == len(wr), "every write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    say(all(bytes(r[5][1]) == REF for r in ROWS), "no row writes memory (%d rows; the buffer is compared whole)" % len(ROWS))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    gn = guard_names()
    say(gn.get(1) == ZREQ_NAME and ZREQ_ECX7 == 1 << 1,
        "the probe's ECX guard line prints bit 1 as %s, the bit this rows header requires (it prints %s)" % (ZREQ_NAME, gn))
    say("#define ZREQ_ECX7 0x2u" in header(), "the rows header requires AVX512_VBMI (CPUID 07H.0:ECX[1])")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexperm2_plant.out", PLANT_ROW), ("evexperm2_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (g_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (g_\w+):' evexperm2_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexperm2_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexperm2_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexperm2_ops.S equals `--asm`")
    print("✅ mk_evexperm2_rows selftest" if ok else "⛔ mk_evexperm2_rows selftest FAILED")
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
