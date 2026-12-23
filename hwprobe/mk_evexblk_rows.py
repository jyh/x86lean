#!/usr/bin/env python3
"""hwprobe/mk_evexblk_rows.py — D525 set BE (Z3-C3): the 128- and 256-bit block moves and the block shuffles at EVEX, at
registers 0-15 and 16-31, refereed by SILICON alone (x86isa implements no EVEX encoding, D481 §1). Twenty-five
mnemonics over the twelve `EvexOp` arms D525 §3 added:
  ins128/ins128m ext128/ext128m bcast128   vinsert/vextract/vbroadcast {f32x4, i64x2, f64x2}   EVEX.256 and .512
  ins256/ins256m ext256/ext256m bcast256   vinsert/vextract/vbroadcast {i32x8, f32x8, i64x4, f64x4}   EVEX.512 only
  shuf128/shuf128m                         vshuf {i32x4, f32x4, i64x2, f64x2}                  EVEX.256 and .512
THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexblk_probe*.c`): ZMM1-3 and
ZMM17-19 seeded with 512 random bits and read back whole, the six flags, RBX into a 4096-byte buffer of set AL's byte
function, the whole buffer compared. No arm here reads or writes a general register (set AU's pattern).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  `step` below, byte arrays over the frame, written from the SDM pages (Vol. 2B VINSERTF128/VINSERTF32x4/
                VINSERTF64x2/VINSERTF32x8/VINSERTF64x4 and their I twins, VEXTRACT*, VBROADCAST*, Vol. 2C VSHUFF32x4/
                VSHUFF64x2/VSHUFI32x4/VSHUFI64x2): an insert copies src1 and replaces one block; an extract takes one
                block into an EVEX.128 (a 128-bit block) or EVEX.256 (a 256-bit half) write or into memory; a broadcast
                repeats 16 or 32 bytes of memory; a shuffle's output lane i is a lane of src1 (the low half of the lanes)
                or of src2 (the high half), named by imm8's field i; every register write zeroes bits 511:len.
  THE RULE      a second derivation in other terms: the 128-bit block arms by SET AU's OWN TEXTBOOK applied to their
                i32x4 twin (`mk_evexb_rows.step`, the rule silicon already refereed for vinserti32x4/vextracti32x4/
                vbroadcasti32x4), and the halves and shuffles over 512-bit INTEGERS (shifts and masks, the SDM's
                Select2/Select4 and TEMP_DEST[255:0] ← SRC2[255:0] transcribed), never over byte arrays.
No form here has an alignment rule, so a memory row runs at two aligned addresses and at 0x48 past a 64-byte boundary;
every row is a RUN row. Every value of every arm's parameters runs (D525 §1): all 25 spellings, every length an arm takes,
every value of every imm8 selector field, registers 0-15 and 16-31, register and memory sources, and an imm8 with bits
above its selector set wherever such bits exist. NOT READ: masked or broadcast ({1toN}) spellings (wave Z2), an address
but the three offsets, EVEX.128 (#UD for every form here; the model halts, D525 §3).

Usage: mk_evexblk_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes |
                           --selftest]
  --plant        flips bit 256 of one vinserti32x8 row's expected ZMM18 (the half boundary): exactly that row must disagree
  --plant-mem    flips the buffer byte just BEYOND one vextracti32x8 store's 32 bytes: exactly that row (the buffer
                 compare's control)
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
import mk_evexb_rows as B  # noqa: E402  set AU: the i32x4 block arms' textbook, refereed on silicon

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {256: ("y", "ymm"), 512: ("z", "zmm")}
BLK128 = ("f32x4", "i64x2", "f64x2")
BLK256 = ("i32x8", "f32x8", "i64x4", "f64x4")
SHUF = ("i32x4", "f32x4", "i64x2", "f64x2")
# every value of every 2-bit field, each imm8 a different permutation of the four lanes (a Latin square over the fields)
SHUF512_IMMS = (0x1b, 0x4e, 0xb1, 0xe4)
PLANT_ROW = "q_vinserti32x8_z_r_18_17_19_i1_s0"
PLANT_MEM_ROW = "q_vextracti32x8_z_m_17_i1_a0"
TWIN = {"ins": "vinserti32x4", "ext": "vextracti32x4", "bcast": "vbroadcasti32x4"}


def spellings():
    """The 25 mnemonics, from the three spelling sets."""
    return ({"vinsert" + t for t in BLK128 + BLK256} | {"vextract" + t for t in BLK128 + BLK256}
            | {"vbroadcast" + t for t in BLK128 + BLK256} | {"vshuf" + t for t in SHUF})


def ops():
    """(function, family, mnemonic, len, shape, dst, src1, src, imm, asm). Shape r: registers; m: the memory form (a
    load for an insert, broadcast or shuffle, a store for an extract)."""
    out = []

    def add(fam, mn, ln, shape, d, a, s, imm, asm, tag):
        out.append(("q_%s_%s_%s_%s" % (mn, W[ln][0], shape, tag), fam, mn, ln, shape, d, a, s, imm, asm))

    for t in BLK128:
        ins, ext, bc = "vinsert" + t, "vextract" + t, "vbroadcast" + t
        for ln in (256, 512):
            w = W[ln][1]
            for i in ((0, 1) if ln == 256 else (0, 1, 2, 3)):
                for d, a, s in [(2, 1, 3), (18, 17, 19)]:
                    add("ins", ins, ln, "r", d, a, s, i, "%s $%d, %%xmm%d, %%%s%d, %%%s%d" % (ins, i, s, w, a, w, d),
                        "%d_%d_%d_i%d" % (d, a, s, i))
                for d, a in [(2, 1), (18, 17)]:
                    add("ins", ins, ln, "m", d, a, None, i, "%s $%d, (%%rbx), %%%s%d, %%%s%d" % (ins, i, w, a, w, d),
                        "%d_%d_i%d" % (d, a, i))
                for d, s in [(2, 1), (18, 17)]:
                    add("ext", ext, ln, "r", d, None, s, i, "%s $%d, %%%s%d, %%xmm%d" % (ext, i, w, s, d),
                        "%d_%d_i%d" % (d, s, i))
                for s in (1, 17):
                    add("ext", ext, ln, "m", None, None, s, i, "%s $%d, %%%s%d, (%%rbx)" % (ext, i, w, s), "%d_i%d" % (s, i))
            for d in (2, 18):
                add("bcast", bc, ln, "m", d, None, None, None, "%s (%%rbx), %%%s%d" % (bc, w, d), "%d" % d)
            # bits above the selector set: 0xfd selects lane 1 at EVEX.256 (imm8[0]) and 0xfe lane 2 at .512 (imm8[1:0])
            hi = 0xfd if ln == 256 else 0xfe
            add("ins", ins, ln, "r", 18, 17, 19, hi, "%s $0x%x, %%xmm19, %%%s17, %%%s18" % (ins, hi, w, w),
                "18_17_19_i%x" % hi)
            add("ext", ext, ln, "r", 18, None, 17, hi, "%s $0x%x, %%%s17, %%xmm18" % (ext, hi, w), "18_17_i%x" % hi)
    for t in BLK256:
        ins, ext, bc = "vinsert" + t, "vextract" + t, "vbroadcast" + t
        for i in (0, 1):
            for d, a, s in [(2, 1, 3), (18, 17, 19)]:
                add("ins256", ins, 512, "r", d, a, s, i, "%s $%d, %%ymm%d, %%zmm%d, %%zmm%d" % (ins, i, s, a, d),
                    "%d_%d_%d_i%d" % (d, a, s, i))
            for d, a in [(2, 1), (18, 17)]:
                add("ins256", ins, 512, "m", d, a, None, i, "%s $%d, (%%rbx), %%zmm%d, %%zmm%d" % (ins, i, a, d),
                    "%d_%d_i%d" % (d, a, i))
            for d, s in [(2, 1), (18, 17)]:
                add("ext256", ext, 512, "r", d, None, s, i, "%s $%d, %%zmm%d, %%ymm%d" % (ext, i, s, d),
                    "%d_%d_i%d" % (d, s, i))
            for s in (1, 17):
                add("ext256", ext, 512, "m", None, None, s, i, "%s $%d, %%zmm%d, (%%rbx)" % (ext, i, s), "%d_i%d" % (s, i))
        for d in (2, 18):
            add("bcast256", bc, 512, "m", d, None, None, None, "%s (%%rbx), %%zmm%d" % (bc, d), "%d" % d)
        # 0xfe: imm8[0] = 0 with every bit above it set (and imm8[1] = 1, which wrong rule (b) reads)
        add("ins256", ins, 512, "r", 18, 17, 19, 0xfe, "%s $0xfe, %%ymm19, %%zmm17, %%zmm18" % ins, "18_17_19_ife")
        add("ext256", ext, 512, "r", 18, None, 17, 0xfe, "%s $0xfe, %%zmm17, %%ymm18" % ext, "18_17_ife")
    for t in SHUF:
        mn = "vshuf" + t
        for ln in (256, 512):
            w = W[ln][1]
            for i in ((0, 1, 2, 3) if ln == 256 else SHUF512_IMMS):
                for d, a, s in [(2, 1, 3), (18, 17, 19)]:
                    add("shuf", mn, ln, "r", d, a, s, i, "%s $0x%x, %%%s%d, %%%s%d, %%%s%d" % (mn, i, w, s, w, a, w, d),
                        "%d_%d_%d_i%x" % (d, a, s, i))
                for d, a in [(2, 1), (18, 17)]:
                    add("shuf", mn, ln, "m", d, a, None, i, "%s $0x%x, (%%rbx), %%%s%d, %%%s%d" % (mn, i, w, a, w, d),
                        "%d_%d_i%x" % (d, a, i))
        # EVEX.256 reads imm8[1:0] only: 0xfe sets every bit above them (lane 0 of src1, lane 1 of src2)
        add("shuf", mn, 256, "r", 18, 17, 19, 0xfe, "%s $0xfe, %%ymm19, %%ymm17, %%ymm18" % mn, "18_17_19_ife")
    # D684 (D684): the bit JUST above the selector at EVEX.256. 0xfd leaves imm8[1] clear, so no row above asks whether it is ignored: with a selector of two bits every one of them
    # reads the same. 0xfe has it set among all the others, 0x02 alone. APPENDED: `build` draws every row's seeds from one stream in OPS order.
    for t in BLK128:
        for i in (0xfe, 0x02):
            add("ins", "vinsert" + t, 256, "r", 18, 17, 19, i, "vinsert%s $0x%x, %%xmm19, %%ymm17, %%ymm18" % (t, i), "18_17_19_i%02x" % i)
            add("ext", "vextract" + t, 256, "r", 18, None, 17, i, "vextract%s $0x%x, %%ymm17, %%xmm18" % (t, i), "18_17_i%02x" % i)
    return out


OPS = ops()
BYTES = {}
try:
    from evexblk_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK, byte arrays. Returns (regs', buf'); nothing here faults."""
    _fn, fam, _mn, ln, shape, d, a, s, imm, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    buf = bytearray(buf)
    addr = MID + off
    rd = lambda r: regs[r - 16 if (defect == "alias-v" and r >= 16 and r == a) else r]

    def write(r, ln2, v):
        n2 = ln2 // 8
        regs[r][:] = bytes(v[:n2]) + bytes(64 - n2)

    if fam == "ins":
        v = bytearray(rd(a)[:nb])
        lane = imm & (1 if ln == 256 and defect != "sel2-256" else 3)
        v[16 * lane:16 * lane + 16] = bytes(regs[s][:16]) if shape == "r" else bytes(buf[addr:addr + 16])
        write(d, ln, v)
    elif fam == "ext":
        lane = imm & (1 if ln == 256 and defect != "sel2-256" else 3)
        x = bytes(regs[s][16 * lane:16 * lane + 16])
        if shape == "r":
            write(d, 128, x)
        else:
            buf[addr:addr + 16] = x
    elif fam == "bcast":
        write(d, ln, bytes(buf[addr:addr + 16]) * (ln // 128))
    elif fam in ("ins256", "ext256"):
        size = 16 if defect == "half-as-lane" else 32
        pos = size * (((imm >> 1) if defect == "half-imm1" else imm) & 1)
        if fam == "ins256":
            v = bytearray(rd(a)[:64])
            v[pos:pos + size] = (bytes(regs[s][:32]) if shape == "r" else bytes(buf[addr:addr + 32]))[:size]
            write(d, 512, v)
        else:
            x = bytes(regs[s][pos:pos + size])
            if shape == "m":
                buf[addr:addr + size] = x
            elif defect == "ext256-keep-high":
                regs[d][:32] = x
            else:
                write(d, 256, x)
    elif fam == "bcast256":
        m = bytes(buf[addr:addr + 16]) * 2 if defect == "bcast256-16" else bytes(buf[addr:addr + 32])
        write(d, 512, m * 2)
    else:  # shuf
        x = bytes(rd(a)[:64])
        y = bytes(regs[s][:64]) if shape == "r" else bytes(buf[addr:addr + nb]) + bytes(64 - nb)
        out = bytearray(nb)
        for i in range(ln // 128):
            if ln == 256:
                src, sel = (x if i == 0 else y), (imm >> i) & 1
            else:
                src, sel = (x if i < 2 else y), (imm >> (2 * i)) & 3
            if defect == "shuf-src1-high":
                src = x
            out[16 * i:16 * i + 16] = src[16 * sel:16 * sel + 16]
        write(d, ln, out)
    return regs, buf


def rule(op, regs, buf, off):
    """THE RULE: set AU's textbook on the i32x4 twin for the 128-bit block arms; 512-bit integers for the rest."""
    _fn, fam, _mn, ln, shape, d, a, s, imm, asm = op
    if fam in TWIN:
        return B.step((op[0], fam, TWIN[fam], ln, shape, d, a, s, imm, asm), regs, buf, off)
    M128, M256 = (1 << 128) - 1, (1 << 256) - 1
    z = {r: int.from_bytes(v, "little") for r, v in regs.items()}
    out = {r: bytes(v) for r, v in regs.items()}
    buf = bytearray(buf)
    addr = MID + off
    mem = lambda n: int.from_bytes(buf[addr:addr + n], "little")
    put = lambda r, v: out.__setitem__(r, v.to_bytes(64, "little"))
    if fam == "ins256":                       # TEMP_DEST ← SRC1; TEMP_DEST[256·imm8[0] + 255 : 256·imm8[0]] ← SRC2[255:0]
        src2 = (z[s] & M256) if shape == "r" else mem(32)
        sh = 256 * (imm & 1)
        put(d, (z[a] & ~(M256 << sh) & ((1 << 512) - 1)) | (src2 << sh))
    elif fam == "ext256":                     # DEST[255:0] ← SRC1[256·imm8[0] + 255 : 256·imm8[0]]; DEST[MAXVL-1:256] ← 0
        v = (z[s] >> (256 * (imm & 1))) & M256
        if shape == "r":
            put(d, v)
        else:
            buf[addr:addr + 32] = v.to_bytes(32, "little")
    elif fam == "bcast256":                   # DEST[255:0] ← SRC[255:0]; DEST[511:256] ← SRC[255:0]
        m = mem(32)
        put(d, m | (m << 256))
    else:                                     # VSHUF*: Select2 at EVEX.256, Select4 at .512, DEST[MAXVL-1:VL] ← 0
        s1, s2 = z[a], (z[s] if shape == "r" else mem(ln // 8))
        sel = lambda src, ctl: (src >> (128 * ctl)) & M128
        if ln == 256:
            put(d, sel(s1, imm & 1) | (sel(s2, (imm >> 1) & 1) << 128))
        else:
            put(d, sel(s1, imm & 3) | (sel(s1, (imm >> 2) & 3) << 128) | (sel(s2, (imm >> 4) & 3) << 256)
                | (sel(s2, (imm >> 6) & 3) << 384))
    return out, buf


WRONG = [
    ("(a) a 256-bit half taken as a 128-bit lane (insert and extract move 16 bytes at 16·imm8[0])", "half-as-lane"),
    ("(b) the 256-bit half selected by imm8[1] instead of imm8[0]", "half-imm1"),
    ("(c) a shuffle drawing the high half of its lanes from src1 too", "shuf-src1-high"),
    ("(d) bits 511:256 KEPT on a register extract of a half (no EVEX.256 zeroing)", "ext256-keep-high"),
    ("(e) the 256-bit broadcast of 16 bytes for 32 (vbroadcasti32x4's operand)", "bcast256-16"),
    ("(f) src1 in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-v"),
    ("(g) imm8[1] read at EVEX.256 too: a selector of two bits, as at EVEX.512 (D684)", "sel2-256"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT; refuses a row whose two
    derivations disagree."""
    ROWS.clear()
    rnd = random.Random(5250)
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[4] == "r" else [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8)]
        for tag, off in offs:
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
    out = ["/* hwprobe/evexblk_ops.S — D525 set BE (Z3-C3): the block moves and block shuffles in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexblk_rows.py --asm`; its selftest refuses a committed copy that differs, and the",
           "   probe refuses the run unless each function's bytes are the ones the generator declares. */", "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[9], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-44s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def store_len(op):
    return 16 if op[1] == "ext" else 32


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexblk_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on)]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = bytearray(b"".join(bytes(want[0][r]) for r in REGS))
        if plant and name == PLANT_ROW:
            k = 64 * REGS.index(op[5]) + 32
            o[k] ^= 1
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = 0, 0, bytes(64)
        if op[1] in ("ext", "ext256") and op[4] == "m":
            woff, wlen = MID + off, store_len(op)
            wb = bytearray(want[1][woff:woff + wlen]) + bytearray(64 - wlen)
            if plant_mem and name == PLANT_MEM_ROW:
                wb[wlen] = want[1][woff + wlen] ^ 1
                wlen += 1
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
    got = OA.encode_forms([op[9] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[9]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][9]]))
    return ('"""hwprobe/evexblk_bytes.py — GENERATED by `mk_evexblk_rows.py --bytes` (clang, one assembly unit per form).\n'
            'Do not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[9]]) for op in OPS) + "}\n")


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
    with tempfile.TemporaryDirectory(prefix="x86lean-blk-") as td:
        for i, a in enumerate(asms):
            src, obj = os.path.join(td, "f%d.s" % i), os.path.join(td, "f%d.o" % i)
            open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
            r = subprocess.run(cmd + [src, "-o", obj], capture_output=True, text=True)
            out[a] = (OA.bytes_of(subprocess.run(["objdump", "-d", obj], capture_output=True, text=True).stdout)
                      if r.returncode == 0 else "REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1])
    return out


def model_spellings():
    """The 25 spellings the MODEL implements, read from X86/Syntax.lean's three `tag` functions (so the generator and
    the AST cannot name different sets)."""
    src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    tags = {}
    for ty in ("EvexBlk128", "EvexBlk256", "EvexShuf128"):
        m = re.search(r"def %s\.tag : %s → String\n((?:  \|.*\n)+)" % (ty, ty), src)
        tags[ty] = set(re.findall(r'=> "([a-z0-9]+)"', m.group(1))) if m else set()
    return ({"vinsert" + t for t in tags["EvexBlk128"] | tags["EvexBlk256"]}
            | {"vextract" + t for t in tags["EvexBlk128"] | tags["EvexBlk256"]}
            | {"vbroadcast" + t for t in tags["EvexBlk128"] | tags["EvexBlk256"]}
            | {"vshuf" + t for t in tags["EvexShuf128"]}), tags


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[9] for op in OPS])
    bad = [op[0] for op in OPS if got[op[9]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    ga = gnu_as()
    if ga is None:
        print("  ◌ NOT RUN, declared: no GNU assembler on this box; GNU as's reading of every form is taken in CI's build "
              "job and on hwprobe's ubuntu leg")
    else:
        gg = _gnu_bytes(sorted({op[9] for op in OPS}), ga)
        gdiff = sorted(op[0] for op in OPS if gg[op[9]] != BYTES[op[0]])
        say(not gdiff, "GNU as encodes every form's text to the declared bytes (%d of %d differ%s)"
            % (len(gdiff), len(OPS), (": " + ", ".join(gdiff[:4])) if gdiff else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[3]] for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its function's length (01 at 256, 10 at 512; %d)" % len(bs))
    mns = {o[2] for o in OPS}
    model, tags = model_spellings()
    say(len(spellings()) == 25 and mns == spellings() == model,
        "the 25 mnemonics each have functions, and they are the model's spellings read from X86/Syntax.lean (%d, %d)"
        % (len(mns), len(model)))
    # every value of every arm's parameters (D525 §1)
    lens = {"ins": (256, 512), "ext": (256, 512), "bcast": (256, 512), "ins256": (512,), "ext256": (512,),
            "bcast256": (512,), "shuf": (256, 512)}
    shapes = {"ins": "rm", "ext": "rm", "bcast": "m", "ins256": "rm", "ext256": "rm", "bcast256": "m", "shuf": "rm"}
    fam_mns = {"ins": BLK128, "ext": BLK128, "bcast": BLK128, "ins256": BLK256, "ext256": BLK256, "bcast256": BLK256,
               "shuf": SHUF}
    pre = {"ins": "vinsert", "ext": "vextract", "bcast": "vbroadcast", "ins256": "vinsert", "ext256": "vextract",
           "bcast256": "vbroadcast", "shuf": "vshuf"}
    want = {(f, pre[f] + t, ln, sh) for f in lens for t in fam_mns[f] for ln in lens[f] for sh in shapes[f]}
    have = {(o[1], o[2], o[3], o[4]) for o in OPS}
    say(have == want, "every (arm, spelling, length, shape) has functions (%d of %d)" % (len(have & want), len(want)))
    banks = {}
    for o in OPS:
        banks.setdefault((o[1], o[2], o[3], o[4]), set()).add(all(r is None or r >= 16 for r in o[5:8]))
    say(all(v == {True, False} for v in banks.values()),
        "every (arm, spelling, length, shape) runs at registers 0-15 AND 16-31 (%d)" % len(banks))
    fields = {}
    for o in OPS:
        if o[8] is None or o[8] >= 0xf0:
            continue
        nf, wd = ((1, 1) if o[3] == 256 else (1, 2)) if o[1] in ("ins", "ext") else \
            (1, 1) if o[1] in ("ins256", "ext256") else ((2, 1) if o[3] == 256 else (4, 2))
        for k in range(nf):
            fields.setdefault((o[1], o[2], o[3], o[4], k), set()).add((o[8] >> (wd * k)) & ((1 << wd) - 1))
    full = all(v == set(range(1 << (1 if (f[0] in ("ins256", "ext256") or f[2] == 256) else 2))) for f, v in fields.items())
    say(full and fields, "every imm8 selector field takes every value at every (arm, spelling, length, shape) (%d fields)"
        % len(fields))
    hi = {(o[1], o[2], o[3]) for o in OPS if o[8] is not None and o[8] >= 0xf0 and o[4] == "r"}
    want_hi = {(o[1], o[2], o[3]) for o in OPS if o[8] is not None and o[4] == "r" and not (o[1] == "shuf" and o[3] == 512)}
    say(hi == want_hi, "every imm8 arm with bits above its selector carries a register row that sets them (%d)" % len(hi))
    build()
    say(True, "every row's two derivations agree (the textbook, and set AU's rule or the integer rule): %d rows" % len(ROWS))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    def wbits(r):
        f, ln = r[1][1], r[1][3]
        return 16 if f == "ext" else 32 if f == "ext256" else ln // 8
    wr = [r for r in ROWS if r[1][5] is not None and wbits(r) < 64]
    seen = [r for r in wr if not any(r[5][0][r[1][5]][wbits(r):]) and any(r[3][r[1][5]][wbits(r):])]
    say(wr and len(seen) == len(wr), "every register write below 512 bits reads its upper bits ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    stores = [r for r in ROWS if r[1][5] is None]
    say(stores and all(r[5][1][:MID + r[2]] == REF[:MID + r[2]] and
                       r[5][1][MID + r[2] + store_len(r[1]):] == REF[MID + r[2] + store_len(r[1]):] for r in stores),
        "every store writes exactly its 16 or 32 bytes (%d rows)" % len(stores))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexblk_plant.out", PLANT_ROW), ("evexblk_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (q_\w+) ' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (q_\w+):' evexblk_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    try:
        committed = open(os.path.join(HERE, "evexblk_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexblk_ops.S equals `--asm`")
    print("✅ mk_evexblk_rows selftest" if ok else "⛔ mk_evexblk_rows selftest FAILED")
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
            print("%-40s %s" % (op[0], op[9]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-90s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-mem" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
