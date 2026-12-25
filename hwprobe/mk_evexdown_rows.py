#!/usr/bin/env python3
"""hwprobe/mk_evexdown_rows.py — D532 set BJ (Z3-C7): the EVEX down-converts VPMOV{,S,US}{WB,DB,QB,DW,QW,QD} at EVEX.128,
.256 and .512 (the SOURCE's length), at registers 0-15 and 16-31, to a register and to memory, refereed by SILICON alone
(x86isa implements no EVEX encoding, D481 §1). The two `EvexOp` arms D532 adds: `pmovdn` and `pmovdnm`.
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexdown_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared, so a store's bytes AND the bytes beyond it are read. No arm here reads or writes a
general register. No CPUID bit beyond set AT's four (AVX512F, DQ, BW, VL) is needed (BW covers the word-to-byte three), so
the rows header requires none and set AT's line in `legs-ran` covers the set.

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays, ELEMENT BY ELEMENT, the SDM's three conversions (SDM Vol. 2C VPMOVWB/VPMOVSWB/
                VPMOVUSWB and its five siblings): TruncateFToT keeps the low t bits; SaturateSignedFToT reads the element
                SIGNED and clamps it to [-2^(t-1), 2^(t-1)-1]; SaturateUnsignedFToT reads it UNSIGNED and clamps it to
                2^t-1. A register destination gets the n = VL/f results in its low n*t bits and ZERO above; a store
                writes the n*t bits and nothing beyond.
  THE RULE      a second derivation over the whole register as ONE integer, never a byte array: each element shifted
                out, converted by min/max on Python integers, shifted back in.
THE SOURCES (D532 §2): a register function runs a row whose source elements cycle through the EDGES of its (f, t) — 0, 1,
2^(t-1)-1, 2^(t-1), 2^t-1, 2^t, the t-bit minimum and one below it (as f-bit values), and f's own signed maximum, signed
minimum and all-ones — starting at a per-function offset so every edge lands inside VL on some row, and a row of random
elements; a store function the same at offset 0 and at 0x48 past a 64-byte boundary (an unaligned store), and a random
row. NOT READ: the masked and zeroing spellings (wave Z2), an address but the three offsets.

Usage: mk_evexdown_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes |
                            --selftest]
  --plant        flips bit 256 of one vpmovqd row's expected ZMM18 (the first bit above its 256-bit result, which must be
                 ZERO): exactly that row must disagree
  --plant-mem    flips one byte of one vpmovsdw store row's expected bytes: exactly that row must disagree (MEMORY)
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
KINDS = {"wb": (16, 8), "db": (32, 8), "qb": (64, 8), "dw": (32, 16), "qw": (64, 16), "qd": (64, 32)}
SATS = ("", "s", "us")                                    # truncating, signed-saturating, unsigned-saturating
MNS = tuple("vpmov%s%s" % (s, k) for s in SATS for k in KINDS)
OPCODE = {("", k): 0x30 + i for i, k in enumerate(KINDS)}
OPCODE.update({("s", k): 0x20 + i for i, k in enumerate(KINDS)})
OPCODE.update({("us", k): 0x10 + i for i, k in enumerate(KINDS)})
PLANT_ROW = "l_vpmovqd_z_r_18_17_e"
PLANT_MEM_ROW = "l_vpmovsdw_z_s_17_mis"


def split(mn):
    """(sat, kind) of a spelling: '' / 's' / 'us' and the two-letter kind."""
    return mn[5:-2], mn[-2:]


def edges(f, t):
    """The f-bit source values a conversion from f to t bits turns on, each once, in a fixed order."""
    mf = (1 << f) - 1
    vs = [0, 1, (1 << (t - 1)) - 1, 1 << (t - 1), (1 << t) - 1, 1 << t,
          (-(1 << (t - 1))) & mf, (-(1 << (t - 1)) - 1) & mf, (1 << (f - 1)) - 1, 1 << (f - 1), mf]
    out = []
    for v in vs:
        if v not in out:
            out.append(v)
    return out


def ops():
    """(function, mnemonic, len, shape, dst, src, asm, sat, f, t, nb, k). Shape r: to a register; s: a store at RBX.
    nb = the result's bytes (n*t/8); k = the per-mnemonic function index (the edge offset)."""
    out = []
    for mn in MNS:
        sat, kd = split(mn)
        f, t = KINDS[kd]
        k = 0
        for ln in (128, 256, 512):
            nb = ln * t // f // 8
            dr = "xmm" if nb <= 16 else "ymm"
            shapes = [("r", d, s) for d, s in [(2, 1), (18, 17), (2, 17), (18, 1)]] + [("s", None, s) for s in (1, 17)]
            for sh, d, s in shapes:
                regs = "%d_%d" % (d, s) if sh == "r" else "%d" % s
                a = ("%s %%%s%d, %%%s%d" % (mn, W[ln][1], s, dr, d) if sh == "r" else
                     "%s %%%s%d, (%%rbx)" % (mn, W[ln][1], s))
                out.append(("l_%s_%s_%s_%s" % (mn, W[ln][0], sh, regs), mn, ln, sh, d, s, a, sat, f, t, nb, k))
                k += 1
    return out


OPS = ops()
BYTES = {}
try:
    from evexdown_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def conv(sat, f, t, x, defect=None):
    """One element, the textbook's way: x is the f-bit field as an unsigned integer; returns t bits."""
    mt = (1 << t) - 1
    if defect == "sat-swap" and sat:
        sat = "us" if sat == "s" else "s"
    if sat == "":
        return (x >> (f - t)) & mt if defect == "trunc-high" else x & mt
    if sat == "s":
        v = int.from_bytes(x.to_bytes(f // 8, "little"), "little", signed=True)
        hi, lo = (1 << (t - 1)) - 1, -(1 << (t - 1))
        if defect == "ssat-off1":
            hi, lo = hi + 1, lo - 1
        if v > hi:
            v = hi
        elif v < lo:
            v = lo
        return v & mt
    if defect == "usat-signed":
        v = int.from_bytes(x.to_bytes(f // 8, "little"), "little", signed=True)
        return 0 if v < 0 else (mt if v > mt else v)
    return mt if x > mt else x


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays and one element at a time. Returns (regs', buf')."""
    _fn, _mn, ln, shape, d, s, _asm, sat, f, t, nb, _k = op
    regs = {r: bytearray(v) for r, v in regs.items()}
    buf = bytearray(buf)
    src = bytes(regs[s - 16 if (defect == "alias-r" and s >= 16) else s])
    res = bytearray()
    for j in range(ln // f):
        x = int.from_bytes(src[j * f // 8:(j + 1) * f // 8], "little")
        res += conv(sat, f, t, x, defect).to_bytes(t // 8, "little")
    if shape == "r":
        dd = d - 16 if (defect == "alias-x" and d >= 16) else d
        if defect == "keep-above":
            regs[dd][:nb] = res
        else:
            regs[dd][:] = bytes(res) + bytes(64 - nb)
    else:
        a = MID + off
        n = ln // 8 if defect == "store-full" else nb
        buf[a:a + n] = bytes(res) + bytes(n - nb)
    return regs, buf


def rule(op, regs, buf, off):
    """THE RULE: the whole source register as one integer, each element converted by min/max on Python integers."""
    _fn, _mn, ln, shape, d, s, _asm, sat, f, t, nb, _k = op
    S = int.from_bytes(regs[s], "little")
    mf, mt, acc = (1 << f) - 1, (1 << t) - 1, 0
    for i in range(ln // f):
        x = (S >> (i * f)) & mf
        sx = x - (1 << f) if x >> (f - 1) else x
        e = x & mt if sat == "" else (max(-(1 << (t - 1)), min((1 << (t - 1)) - 1, sx)) & mt if sat == "s" else min(x, mt))
        acc |= e << (i * t)
    out = {r: bytes(v) for r, v in regs.items()}
    b = bytearray(buf)
    if shape == "r":
        out[d] = acc.to_bytes(64, "little")
    else:
        b[MID + off:MID + off + nb] = acc.to_bytes(nb, "little")
    return out, b


WRONG = [
    ("(a) the saturations swapped (signed where unsigned, unsigned where signed)", "sat-swap"),
    ("(b) the signed saturation's bounds off by one (2^(t-1) and -2^(t-1)-1)", "ssat-off1"),
    ("(c) VPMOVUS* reading the source SIGNED (packusdw's rule: a negative element gives 0)", "usat-signed"),
    ("(d) truncation keeping the HIGH t bits", "trunc-high"),
    ("(e) the register destination's bits above n*t KEPT", "keep-above"),
    ("(f) a store writing the source's len/8 bytes, not n*t bits", "store-full"),
    ("(g1) a source in 16-31 read from 0-15 (EVEX.R' dropped)", "alias-r"),
    ("(g2) a register destination in 16-31 written to 0-15 (EVEX.X dropped)", "alias-x"),
]

ROWS = []


def seeds_for(op, tag):
    """Six 512-bit registers; the SOURCE's elements cycle through the edges on an edge row, from the function's offset."""
    rnd = random.Random("row_%s_%s" % (op[0], tag))
    sd = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
    if tag in ("e", "mis"):
        f = op[8]
        ed = edges(f, op[9])
        n = 512 // f
        for j in range(n):
            v = ed[(op[11] * 2 + j) % len(ed)]
            sd[op[5]][j * f // 8:(j + 1) * f // 8] = v.to_bytes(f // 8, "little")
    return {r: bytes(v) for r, v in sd.items()}, (0x8d5 if rnd.getrandbits(1) else 0)


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    for op in OPS:
        offs = [("e", 0), ("r", 0)] if op[3] == "r" else [("e", 0), ("r", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
            seeds, f = seeds_for(op, tag)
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


def edges_reached(mn):
    """The edges of a mnemonic's (f, t) that some edge row puts INSIDE its source's VL."""
    sat, kd = split(mn)
    f, t = KINDS[kd]
    ed = set(edges(f, t))
    got = set()
    for name, op, _off, seeds, _f, _w in ROWS:
        if op[1] != mn or not (name.endswith("_e") or name.endswith("_mis")):
            continue
        src = seeds[op[5]]
        for j in range(op[2] // f):
            got.add(int.from_bytes(src[j * f // 8:(j + 1) * f // 8], "little"))
    return ed - got


def asm():
    out = ["/* hwprobe/evexdown_ops.S — D532 set BJ (Z3-C7): the EVEX down-converts in set AT's frame (evexmov_probe.c):",
           "   ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED",
           "   by `mk_evexdown_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the",
           "   run unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[6], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexdown_rows.py%s. Do not edit. */" % "".join(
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
        if op[3] == "s":
            woff, wlen = MID + off, op[10]
            wb = bytearray(bytes(want[1][woff:woff + wlen]) + bytes(64 - wlen))
            if plant_mem and name == PLANT_MEM_ROW:
                wb[0] ^= 1
            wb = bytes(wb)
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
    got = OA.encode_forms([op[6] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[6]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][6]]))
    return ('"""hwprobe/evexdown_bytes.py — GENERATED by `mk_evexdown_rows.py --bytes` (clang, one assembly unit '
            'per form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[6]]) for op in OPS) + "}\n")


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
    with tempfile.TemporaryDirectory(prefix="x86lean-down-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The spellings the MODEL implements, read from X86/Syntax.lean: `vpmov` ++ `EvexSat.tag` ++ `EvexDown.tag`."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    t = re.search(r"def EvexDown\.tag : EvexDown → String\n((?:  \|.*\n)+)", src)
    s = re.search(r"def EvexSat\.tag : EvexSat → String\n((?:  \|.*\n)+)", src)
    p = re.search(r'\| \.pmovdn k sat \.\. \| \.pmovdnm k sat \.\. => "([a-z]+)" \+\+ sat\.tag \+\+ k\.tag', src)
    if not (t and s and p):
        return set()
    return {p.group(1) + st + kt for st in re.findall(r'=> "([a-z]*)"', s.group(1))
            for kt in re.findall(r'=> "([a-z]+)"', t.group(1))}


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
    ga = gnu_as()
    if ga is None:
        print("  ◌ NOT RUN, declared: no GNU assembler on this box; GNU as's reading of every form is taken in CI's build "
              "job and on hwprobe's ubuntu leg")
    else:
        gg = _gnu_bytes(sorted({op[6] for op in OPS}), ga)
        gdiff = sorted(op[0] for op in OPS if gg[op[6]] != BYTES[op[0]])
        say(not gdiff, "GNU as encodes every form's text to the declared bytes (%d of %d differ%s)"
            % (len(gdiff), len(OPS), (": " + ", ".join(gdiff[:4])) if gdiff else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[2]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its SOURCE's length (00, 01, 10; %d)" % len(bs))
    # the SDM's table: map 0F38 (mm = 10), prefix F3 (pp = 10), W0, opcode 30-35 / 20-25 / 10-15 by saturation and kind
    wrong_op = [op[0] for op in OPS if op[0] in bs and (bs[op[0]][1] & 3 != 2 or bs[op[0]][2] & 3 != 2
                                                        or bs[op[0]][2] >> 7 != 0 or bs[op[0]][4] != OPCODE[split(op[1])])]
    say(bs and not wrong_op, "every encoding is F3.0F38.W0 with its spelling's opcode (30-35, 20-25, 10-15; %d%s)"
        % (len(bs), (": %s" % wrong_op[:4]) if wrong_op else ""))
    mns = {o[1] for o in OPS}
    model = model_spellings()
    say(mns == set(MNS) == model, "all eighteen spellings have functions, and they are the model's spellings read from "
        "X86/Syntax.lean (%d: %s…)" % (len(model), sorted(model)[:3]))
    want = {(mn, ln, sh) for mn in MNS for ln in (128, 256, 512) for sh in "rs"}
    have = {(o[1], o[2], o[3]) for o in OPS}
    say(have == want, "every (mnemonic, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    lone = {(o[1], o[2]) for o in OPS if o[3] == "r" and o[5] >= 16 and o[4] < 16} & \
        {(o[1], o[2]) for o in OPS if o[3] == "r" and o[4] >= 16 and o[5] < 16}
    say(lone == {(mn, ln) for mn in MNS for ln in (128, 256, 512)},
        "every (mnemonic, length) has a row with the source ALONE in 16-31 and one with the destination alone (%d)"
        % len(lone))
    build()
    say(True, "every row's two derivations agree (the byte-array textbook, and the whole-register integers): %d rows"
        % len(ROWS))
    miss = {mn: sorted(edges_reached(mn)) for mn in MNS}
    say(not any(miss.values()), "every spelling's edge rows put every edge of its (f, t) inside VL%s"
        % (": missing %s" % {m: v for m, v in miss.items() if v} if any(miss.values()) else ""))
    sat_hit = {mn for _n, op, _o, sd, _f, w in ROWS if op[7] and op[3] == "r"
               and any(conv(op[7], op[8], op[9], int.from_bytes(sd[op[5]][j * op[8] // 8:(j + 1) * op[8] // 8], "little"))
                       != int.from_bytes(sd[op[5]][j * op[8] // 8:(j + 1) * op[8] // 8], "little") & ((1 << op[9]) - 1)
                       for j in range(op[2] // op[8])) for mn in [op[1]]}
    say(sat_hit == {mn for mn in MNS if split(mn)[0]}, "every saturating spelling has a register row where saturation "
        "and truncation DIFFER (%d of 12)" % len(sat_hit))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    rr = [r for r in ROWS if r[1][3] == "r"]
    zero_above = [r for r in rr if not any(r[5][0][r[1][4]][r[1][10]:]) and any(r[3][r[1][4]][r[1][10]:])]
    say(rr and len(zero_above) == len(rr), "every register row reads ZERO above its n*t bits over a non-zero seed (%d of "
        "%d)" % (len(zero_above), len(rr)))
    st = [r for r in ROWS if r[1][3] == "s"]
    exact = [r for r in st if bytes(r[5][1][:MID + r[2]]) == REF[:MID + r[2]]
             and bytes(r[5][1][MID + r[2] + r[1][10]:]) == REF[MID + r[2] + r[1][10]:]]
    say(st and len(exact) == len(st), "every store writes its n*t bytes and NOTHING beyond (%d of %d)"
        % (len(exact), len(st)))
    say(all(bytes(r[5][1]) == REF for r in rr), "no register row writes memory (%d rows)" % len(rr))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    say("ZREQ_ECX7" not in header(), "the rows header requires no CPUID ECX bit (set AT's four EBX features only)")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexdown_plant.out", PLANT_ROW), ("evexdown_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (l_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (l_\w+):' evexdown_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    n_ = re.findall(r"mk_evexdown_rows\.py --summary", wf)
    say(len(n_) == 1, "hwprobe.yml's referee derives its row count from the generator (%d reading)" % len(n_))
    try:
        committed = open(os.path.join(HERE, "evexdown_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexdown_ops.S equals `--asm`")
    print("✅ mk_evexdown_rows selftest" if ok else "⛔ mk_evexdown_rows selftest FAILED")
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
            print("%-84s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-mem" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
