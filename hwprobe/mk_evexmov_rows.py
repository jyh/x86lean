#!/usr/bin/env python3
"""hwprobe/mk_evexmov_rows.py — D483 set AT: the four EVEX integer moves (VMOVDQA32, VMOVDQA64, VMOVDQU32, VMOVDQU64)
at EVEX.128, EVEX.256 and EVEX.512, at registers 0-15 and 16-31, register, load and store forms, refereed by SILICON
alone (x86isa refuses all 24 encodings D483 P1 read). A NEW probe (`evexmov_probe.c`), because no earlier frame holds a
ZMM register or a register 16-31.

The frame: ZMM1, ZMM2, ZMM3 and ZMM17, ZMM18, ZMM19, each seeded with 512 random bits (different per register and per
row), all six read back after the instruction, so a write's zeroing of bits 511:len and an untouched neighbour in each
half are both read. RBX points into a 4096-byte buffer whose byte k is ((k * 0x9E3779B97F4A7C15) mod 2^64) >> 56 (set
AL's function of the OFFSET); a store's bytes are read from the whole buffer.

Every row is derived by `step`, a TEXTBOOK of D483 §2's rule written over byte arrays, independently of the Lean one: a
write of len bits stores len/8 bytes and zeroes the register's other 64 - len/8; a `dqa` memory access at an address that
is not a multiple of len/8 faults (#GP); a `dqu` one never does. Memory rows run at two aligned addresses and at one
MISALIGNED address, aligned to len/16 and not to len/8 (0x8, 0x10, 0x20 past a 64-byte boundary): a FAULT row for `dqa`,
a RUN row for its `dqu` twin. The arms are D483 P2's five wrong rules; each must disagree on at least one named row
(`--reach`, and `--refuse-wrong` names the first).

Usage: mk_evexmov_rows.py [--plant | --plant-fault | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                           --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

M64 = (1 << 64) - 1
MID = 2048
REGS = (1, 2, 3, 17, 18, 19)          # the frame's six registers, in frame order
KINDS = ("dqa32", "dqa64", "dqu32", "dqu64")
LENS = ((128, "x", "xmm"), (256, "y", "ymm"), (512, "z", "zmm"))
PLANT_ROW = "e_dqa32_z_r_18_1_s0"
PLANT_FAULT = ("e_dqa64_y_l_18_mis", "e_dqu32_z_s_17_mis")    # a FAULT row declared RUN, a RUN row declared FAULT


# ⭐ Z1-6 (D488 §2.3): the aligned kinds as a TABLE, so set AX (`mk_evexmova_rows.py`, family A3) imports this textbook
# instead of copying it: `aps` and `ntdq` are aligned at their length, `ups` is not. Set AT's own kinds are unchanged.
ALIGNED_KINDS = ("dqa32", "dqa64", "aps", "ntdq")


def aligned_kind(kind):
    return kind in ALIGNED_KINDS


def ops(kinds=KINDS, pre="e_", store_only=(), evex_pre=False):
    """(function, kind, len, shape, dst, src, asm). Shape r: dst <- src; l: dst <- m(len); s: m(len) <- src. dst and src
    each in either half: the full product D483 §2.5 declares. A kind in `store_only` gets the store shape alone (set AX's
    `ntdq`, D488 §2.1). `evex_pre` writes `{evex}` on an xmm or ymm function whose registers are all in 0-15: set AX's
    mnemonics have VEX forms there, which an assembler would choose (set AT's have none, so it never needs it)."""
    out = []
    for kind in kinds:
        for ln, t, w in LENS:
            lo_mn = ("{evex} vmov" if evex_pre and w != "zmm" else "vmov") + kind
            mn = "vmov" + kind
            if kind not in store_only:
                for d in (2, 18):
                    for s in (1, 17):
                        out.append(("%s%s_%s_r_%d_%d" % (pre, kind, t, d, s), kind, ln, "r", d, s,
                                    "%s %%%s%d, %%%s%d" % (lo_mn if d < 16 and s < 16 else mn, w, s, w, d)))
                for d in (2, 18):
                    out.append(("%s%s_%s_l_%d" % (pre, kind, t, d), kind, ln, "l", d, None,
                                "%s (%%rbx), %%%s%d" % (lo_mn if d < 16 else mn, w, d)))
            for s in (1, 17):
                out.append(("%s%s_%s_s_%d" % (pre, kind, t, s), kind, ln, "s", None, s,
                            "%s %%%s%d, (%%rbx)" % (lo_mn if s < 16 else mn, w, s)))
    return out


OPS = ops()

# The declared encodings, from clang via `oracle_availability.encode_forms` (the selftest re-assembles every one and
# compares, and the probe refuses a run unless each function's bytes at its `_at` label are these).
BYTES = {
    "e_dqa32_x_r_2_1": "62f17d086fd1",
    "e_dqa32_x_r_2_17": "62b17d086fd1",
    "e_dqa32_x_r_18_1": "62e17d086fd1",
    "e_dqa32_x_r_18_17": "62a17d086fd1",
    "e_dqa32_x_l_2": "62f17d086f13",
    "e_dqa32_x_l_18": "62e17d086f13",
    "e_dqa32_x_s_1": "62f17d087f0b",
    "e_dqa32_x_s_17": "62e17d087f0b",
    "e_dqa32_y_r_2_1": "62f17d286fd1",
    "e_dqa32_y_r_2_17": "62b17d286fd1",
    "e_dqa32_y_r_18_1": "62e17d286fd1",
    "e_dqa32_y_r_18_17": "62a17d286fd1",
    "e_dqa32_y_l_2": "62f17d286f13",
    "e_dqa32_y_l_18": "62e17d286f13",
    "e_dqa32_y_s_1": "62f17d287f0b",
    "e_dqa32_y_s_17": "62e17d287f0b",
    "e_dqa32_z_r_2_1": "62f17d486fd1",
    "e_dqa32_z_r_2_17": "62b17d486fd1",
    "e_dqa32_z_r_18_1": "62e17d486fd1",
    "e_dqa32_z_r_18_17": "62a17d486fd1",
    "e_dqa32_z_l_2": "62f17d486f13",
    "e_dqa32_z_l_18": "62e17d486f13",
    "e_dqa32_z_s_1": "62f17d487f0b",
    "e_dqa32_z_s_17": "62e17d487f0b",
    "e_dqa64_x_r_2_1": "62f1fd086fd1",
    "e_dqa64_x_r_2_17": "62b1fd086fd1",
    "e_dqa64_x_r_18_1": "62e1fd086fd1",
    "e_dqa64_x_r_18_17": "62a1fd086fd1",
    "e_dqa64_x_l_2": "62f1fd086f13",
    "e_dqa64_x_l_18": "62e1fd086f13",
    "e_dqa64_x_s_1": "62f1fd087f0b",
    "e_dqa64_x_s_17": "62e1fd087f0b",
    "e_dqa64_y_r_2_1": "62f1fd286fd1",
    "e_dqa64_y_r_2_17": "62b1fd286fd1",
    "e_dqa64_y_r_18_1": "62e1fd286fd1",
    "e_dqa64_y_r_18_17": "62a1fd286fd1",
    "e_dqa64_y_l_2": "62f1fd286f13",
    "e_dqa64_y_l_18": "62e1fd286f13",
    "e_dqa64_y_s_1": "62f1fd287f0b",
    "e_dqa64_y_s_17": "62e1fd287f0b",
    "e_dqa64_z_r_2_1": "62f1fd486fd1",
    "e_dqa64_z_r_2_17": "62b1fd486fd1",
    "e_dqa64_z_r_18_1": "62e1fd486fd1",
    "e_dqa64_z_r_18_17": "62a1fd486fd1",
    "e_dqa64_z_l_2": "62f1fd486f13",
    "e_dqa64_z_l_18": "62e1fd486f13",
    "e_dqa64_z_s_1": "62f1fd487f0b",
    "e_dqa64_z_s_17": "62e1fd487f0b",
    "e_dqu32_x_r_2_1": "62f17e086fd1",
    "e_dqu32_x_r_2_17": "62b17e086fd1",
    "e_dqu32_x_r_18_1": "62e17e086fd1",
    "e_dqu32_x_r_18_17": "62a17e086fd1",
    "e_dqu32_x_l_2": "62f17e086f13",
    "e_dqu32_x_l_18": "62e17e086f13",
    "e_dqu32_x_s_1": "62f17e087f0b",
    "e_dqu32_x_s_17": "62e17e087f0b",
    "e_dqu32_y_r_2_1": "62f17e286fd1",
    "e_dqu32_y_r_2_17": "62b17e286fd1",
    "e_dqu32_y_r_18_1": "62e17e286fd1",
    "e_dqu32_y_r_18_17": "62a17e286fd1",
    "e_dqu32_y_l_2": "62f17e286f13",
    "e_dqu32_y_l_18": "62e17e286f13",
    "e_dqu32_y_s_1": "62f17e287f0b",
    "e_dqu32_y_s_17": "62e17e287f0b",
    "e_dqu32_z_r_2_1": "62f17e486fd1",
    "e_dqu32_z_r_2_17": "62b17e486fd1",
    "e_dqu32_z_r_18_1": "62e17e486fd1",
    "e_dqu32_z_r_18_17": "62a17e486fd1",
    "e_dqu32_z_l_2": "62f17e486f13",
    "e_dqu32_z_l_18": "62e17e486f13",
    "e_dqu32_z_s_1": "62f17e487f0b",
    "e_dqu32_z_s_17": "62e17e487f0b",
    "e_dqu64_x_r_2_1": "62f1fe086fd1",
    "e_dqu64_x_r_2_17": "62b1fe086fd1",
    "e_dqu64_x_r_18_1": "62e1fe086fd1",
    "e_dqu64_x_r_18_17": "62a1fe086fd1",
    "e_dqu64_x_l_2": "62f1fe086f13",
    "e_dqu64_x_l_18": "62e1fe086f13",
    "e_dqu64_x_s_1": "62f1fe087f0b",
    "e_dqu64_x_s_17": "62e1fe087f0b",
    "e_dqu64_y_r_2_1": "62f1fe286fd1",
    "e_dqu64_y_r_2_17": "62b1fe286fd1",
    "e_dqu64_y_r_18_1": "62e1fe286fd1",
    "e_dqu64_y_r_18_17": "62a1fe286fd1",
    "e_dqu64_y_l_2": "62f1fe286f13",
    "e_dqu64_y_l_18": "62e1fe286f13",
    "e_dqu64_y_s_1": "62f1fe287f0b",
    "e_dqu64_y_s_17": "62e1fe287f0b",
    "e_dqu64_z_r_2_1": "62f1fe486fd1",
    "e_dqu64_z_r_2_17": "62b1fe486fd1",
    "e_dqu64_z_r_18_1": "62e1fe486fd1",
    "e_dqu64_z_r_18_17": "62a1fe486fd1",
    "e_dqu64_z_l_2": "62f1fe486f13",
    "e_dqu64_z_l_18": "62e1fe486f13",
    "e_dqu64_z_s_1": "62f1fe487f0b",
    "e_dqu64_z_s_17": "62e1fe487f0b",
}


def byte(k):
    return ((k * 0x9E3779B97F4A7C15) & M64) >> 56


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK. `regs` maps a register number to its 64 bytes, `buf` is the 4096-byte buffer, RBX = buf + MID + off.
    Returns None for a fault (and changes nothing), else (regs', buf')."""
    _fn, kind, ln, shape, d, s, _a = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    buf = bytearray(buf)
    alias = (lambda r: r - 16 if r >= 16 else r) if defect == "alias-hi" else (lambda r: r)
    a = MID + off
    # D488 P2's two wrong rules live here with set AT's, so set AX's arms run through this one textbook; and so does D578
    # P3's sixth (`dqu-aligned`: the byte and word moves read as ALIGNED, the dqa habit), for set BZ.
    al = (aligned_kind(kind) and not (defect == "aps-unaligned" and kind == "aps")) \
        or (defect == "dqu-aligned" and kind in ("dqu8", "dqu16"))
    if shape != "r" and al:
        unit = 32 if (defect == "align512-32" and ln == 512) else nb
        if defect == "ntdq-align16" and kind == "ntdq":
            unit = 16
        if a % unit:
            return None
    def write(r, v):
        r = alias(r)
        if defect == "keep-upper" and ln < 512:
            regs[r][:nb] = v
        elif defect == "l512-low256" and ln == 512:
            regs[r][:] = bytes(v[:32]) + bytes(32)
        else:
            regs[r][:] = bytes(v) + bytes(64 - nb)
    if shape == "r":
        write(d, bytes(regs[alias(s)][:nb]))
    elif shape == "l":
        write(d, bytes(buf[a:a + nb]))
    else:
        n = 32 if (defect == "store512-32" and ln == 512) else nb
        buf[a:a + n] = regs[alias(s)][:n]
    return regs, buf


WRONG = [
    ("(a) EVEX.128/256 PRESERVING bits 511:len (the legacy rule)", "keep-upper"),
    ("(b) EVEX.512 writing bits 255:0 only (VEX.256's function, no lane reuse)", "l512-low256"),
    ("(c) the EVEX.512 dqa alignment taken as 32 bytes (VEX.256's)", "align512-32"),
    ("(d) registers 16-31 aliased onto 0-15 (the fifth register bit dropped)", "alias-hi"),
    ("(e) an EVEX.512 store writing 32 bytes", "store512-32"),
]

ROWS = []
REF = bytes(byte(k) for k in range(4096))


def build(ops_=None, seed=4834, rows=None):
    """(name, op, off, seeds {reg: 64 bytes}, flags, want) with want = None (FAULT) or (regs', buf'). Set AT's by default;
    set AX passes its own functions, seed and list (D488)."""
    ROWS_ = ROWS if rows is None else rows
    ROWS_.clear()
    rnd = random.Random(seed)
    for op in (OPS if ops_ is None else ops_):
        _fn, kind, ln, shape, *_r = op
        if shape == "r":
            offs = [("s0", 0), ("s1", 0)]
        else:
            offs = [("a0", 0), ("a1", 3 * 64), ("mis", 64 + ln // 16)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS_.append(("%s_%s" % (op[0], tag), op, off, seeds, f, step(op, seeds, REF, off)))
    return ROWS_


def disagreements(defect, rows=None):
    out = []
    for name, op, off, seeds, _f, want in (ROWS if rows is None else rows):
        got = step(op, seeds, REF, off, defect)
        if (got is None) != (want is None) or (got is not None and (got[0] != want[0] or got[1] != want[1])):
            out.append(name)
    return out


def q(b):
    return ", ".join("0x%016xULL" % int.from_bytes(b[8 * i:8 * i + 8], "little") for i in range(len(b) // 8))


PRE_POST = r"""#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                             \
        pushq %rbx;                     \
        movq %rsi, %rbx;                \
        vmovdqu64 0(%rdi), %zmm1;       \
        vmovdqu64 64(%rdi), %zmm2;      \
        vmovdqu64 128(%rdi), %zmm3;     \
        vmovdqu64 192(%rdi), %zmm17;    \
        vmovdqu64 256(%rdi), %zmm18;    \
        vmovdqu64 320(%rdi), %zmm19;    \
        pushfq;                         \
        popq %r10;                      \
        andq $-0x8d6, %r10;             \
        movq 768(%rdi), %rcx;           \
        andq $0x8d5, %rcx;              \
        orq %rcx, %r10;                 \
        pushq %r10;                     \
        popfq

#define POST                            \
        pushfq;                         \
        popq %r10;                      \
        movq %r10, 776(%rdi);           \
        vmovdqu64 %zmm1, 384(%rdi);     \
        vmovdqu64 %zmm2, 448(%rdi);     \
        vmovdqu64 %zmm3, 512(%rdi);     \
        vmovdqu64 %zmm17, 576(%rdi);    \
        vmovdqu64 %zmm18, 640(%rdi);    \
        vmovdqu64 %zmm19, 704(%rdi);    \
        vzeroupper;                     \
        popq %rbx;                      \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):
"""


ASM_HEAD = ["/* hwprobe/evexmov_ops.S — D483 set AT: the four EVEX integer moves in evexmov_probe.c's frame: ZMM1-3 and",
            "   ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED by",
            "   `mk_evexmov_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the run",
            "   unless each function's bytes are the ones the generator declares. */"]


def asm(ops_=None, bytes_=None, head=None):
    out = (ASM_HEAD if head is None else head) + ["", PRE_POST]
    for fn, *_r, a in (OPS if ops_ is None else ops_):
        bs = (BYTES if bytes_ is None else bytes_)[fn]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-34s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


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
    cells = {(o[1], o[2], o[3], (o[4] or 0) >= 16, (o[5] or 0) >= 16) for o in OPS}
    want = {(k, ln, sh, dh, sh2) for k in KINDS for ln, _t, _w in LENS for sh, dh, sh2 in
            [("r", a, b) for a in (False, True) for b in (False, True)] + [("l", a, False) for a in (False, True)] +
            [("s", False, b) for b in (False, True)]}
    say(cells == want, "the functions cover the full product: %d of %d (kind x length x shape x register half)"
        % (len(cells & want), len(want)))
    build()
    faults = {r[0] for r in ROWS if r[5] is None}
    want_f = {r[0] for r in ROWS if aligned_kind(r[1][1]) and r[0].endswith("_mis")}
    say(faults == want_f and faults, "%d rows; the FAULT rows are exactly the dqa rows at the misaligned address (%d)"
        % (len(ROWS), len(faults)))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    zr = [r for r in ROWS if r[5] is not None and r[1][3] != "s" and r[1][2] < 512]
    seen = [r for r in zr if not any(r[5][0][r[1][4]][r[1][2] // 8:]) and any(r[3][r[1][4]][r[1][2] // 8:])]
    say(zr and len(seen) == len(zr), "every EVEX.128/256 row that writes a register reads bits 511:len ZERO over a "
        "non-zero seed (%d of %d)" % (len(seen), len(zr)))
    names = {r[0] for r in ROWS}
    say(PLANT_ROW in names and all(p in names for p in PLANT_FAULT), "the plants' rows exist (%s; %s)"
        % (PLANT_ROW, ", ".join(PLANT_FAULT)))
    say(byte(0) == 0 and byte(1) == 0x9E, "the buffer's byte function: byte(0) = 0, byte(1) = 0x9e")
    try:
        committed = open(os.path.join(HERE, "evexmov_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexmov_ops.S equals `--asm`")
    print("✅ mk_evexmov_rows selftest" if ok else "⛔ mk_evexmov_rows selftest FAILED")
    return 0 if ok else 1


def header(plant=False, plant_fault=False, plant_op=False, ops_=None, rows=None, bytes_=None, plant_row=None,
           plant_faults=None, gen="mk_evexmov_rows.py"):
    """Set AT's rows header by default; set AX passes its own functions, rows, bytes, plants and name (D488)."""
    OPS_ = OPS if ops_ is None else ops_
    ROWS_ = ROWS if rows is None else rows
    BYTES_ = BYTES if bytes_ is None else bytes_
    PLANT_ROW_ = PLANT_ROW if plant_row is None else plant_row
    PLANT_FAULT_ = PLANT_FAULT if plant_faults is None else plant_faults
    out = ["/* GENERATED by hwprobe/%s%s. Do not edit. */" % (gen, "".join(
        f for f, on in ((" --plant", plant), (" --plant-fault", plant_fault), (" --plant-op", plant_op)) if on))]
    for op in OPS_:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS_:
        fault = want is None
        if plant_fault and name in PLANT_FAULT_:
            fault = not fault
        regs = want[0] if want is not None else seeds
        o = b"".join(bytes(regs[r]) for r in REGS)
        if plant and name == PLANT_ROW_:
            o = o[:64] + bytes([o[64] ^ 1]) + o[65:]
        z = b"".join(seeds[r] for r in REGS)
        woff, wlen, wb = 0, 0, bytes(64)
        if want is not None and op[3] == "s":
            woff, wlen = MID + off, op[2] // 8
            wb = bytes(want[1][woff:woff + wlen]) + bytes(64 - wlen)
        out.append('  {"%s", %s, %s_at, %d, %d, 0x%03x, {%s}, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], off, int(fault), f, q(z), q(o), woff, wlen, q(wb)))
    out.append("};")
    out.append("static const struct zop ZOPS[] = {")
    for i, op in enumerate(OPS_):
        bb = bytearray.fromhex(BYTES_[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-22s %-34s %d" % (op[0], op[6], sum(1 for r in ROWS if r[1][0] == op[0])))
        print("rows %d functions %d fault %d" % (len(ROWS), len(OPS), sum(1 for r in ROWS if r[5] is None)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-74s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-fault" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
