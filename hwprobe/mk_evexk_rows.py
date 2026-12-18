#!/usr/bin/env python3
"""hwprobe/mk_evexk_rows.py — D571 set BW, part BW-L (Z2-3a step 1b): the opmask's masking LAYER on silicon.

WHAT IT REFEREES. `stepEvexMask` (X86/Semantics.lean, D571 §2.2) is `stepEvex` UNTOUCHED, then a per-element select on
the destination register at the mask width `w`: element i < len/w takes the unmasked result when bit i of the opmask is
set, else the destination's old element (merge) or zero (`{z}`); bits 511:len are zeroed; mask bits at and above len/w
are not read. x86isa refuses every EVEX encoding (D481 §1), so a processor is the only referee.

THE ROWS (BW-L, D571 §6). `vpadd{b,w,d,q}` (mask widths 8, 16, 32, 64, the four an integer EVEX form can have) at
EVEX.512, .256 and .128, merge and zero, under two masks each: ALT (0x5555…) and HIGH (an irregular pattern below len/w
and every bit at and above it set). Registers 18 <- 17, 19, the opmask register rotating through k1-k7 (EVEX.aaa), and
per mnemonic one row whose destination is also its first source (17 <- 17, 19: D571 §2.3, `old` is DEST before the
instruction). Every row runs as a register form, so no row reads or writes memory.

THE EXPECTATION, derived independently of the Lean model: the unmasked result is set AV's TEXTBOOK (`mk_evexa_rows.step`,
written from the SDM's Operation sections), and `select` below is written from the SDM's masking pseudocode (Vol. 1
§15.6.1 and each instruction's `IF k1[j] OR *no writemask* … ELSE IF *merging-masking* … ELSE DEST[i] := 0`). The wrong
models of D571 P3 must each disagree on named rows (`--refuse-wrong`).

THE BYTES have two origins: clang's assembly of each row's text (`--bytes` writes the BYTES block below, re-assembled by
the selftest, never typed), and, for every row whose unmasked twin is in set AV's table, that twin's bytes with EVEX P2's
`z` (bit 7) and `aaa` (bits 2:0) set. The selftest requires the two to agree wherever both exist.

THE FRAME is set AT's (`mk_evexmov_rows.PRE_POST`: ZMM1-3 and ZMM17-19 seeded and read back, the six arithmetic flags, RBX
into the 4096-byte buffer) with k0-k7 seeded from 784 and read back to 848 by `kmovq`, which writes no flag. The selftest
requires `frame()` with its k lines removed to equal set AT's text byte for byte, so the two frames cannot drift.

NOT HERE: the mask width of every other 3a mnemonic (BW-W, D571 §6: the same frame, the next step); a memory operand.

Usage: mk_evexk_rows.py [--plant | --plant-op | --summary | --refuse-wrong | --asm | --bytes | --anchors | --check |
                        --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the frame, the buffer, q()
import mk_evexa_rows as AV  # noqa: E402  set AV: the unmasked textbook and clang's bytes for the unmasked twins

REGS, REF = AT.REGS, AT.REF
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
WIDTH = {"vpaddb": 8, "vpaddw": 16, "vpaddd": 32, "vpaddq": 64}
K_IN, K_OUT = 784, 848
M64 = (1 << 64) - 1


def masks(ln, w):
    """(tag, value): ALT, and HIGH = an irregular pattern on bits n-1:0 (n = len/w) with every bit at and above n set."""
    n = ln // w
    low = 0xC3A5_96E1_4B78_D20F & ((1 << n) - 1)
    return [("alt", 0x5555_5555_5555_5555), ("high", (M64 << n) & M64 | low if n < 64 else low)]


def ops():
    """(fn, mnemonic, len, dst, src1, src2, k, zero, mask tag, mask, asm)."""
    out, i = [], 0
    for mn in WIDTH:
        for ln in (512, 256, 128):
            t, reg = W[ln]
            for z in (False, True):
                for tag, m in masks(ln, WIDTH[mn]):
                    k = 1 + i % 7
                    i += 1
                    out.append(("k_%s_%s_18_17_19_k%d_%s_%s" % (mn, t, k, "z" if z else "m", tag), mn, ln, 18, 17, 19, k,
                                z, tag, m, "%s %%%s19, %%%s17, %%%s18 {%%k%d}%s" % (mn, reg, reg, reg, k,
                                                                                  " {z}" if z else "")))
        k = 1 + i % 7
        i += 1
        out.append(("k_%s_z_17_17_19_k%d_m_alt" % (mn, k), mn, 512, 17, 17, 19, k, False, "alt", 0x5555_5555_5555_5555,
                    "%s %%zmm19, %%zmm17, %%zmm17 {%%k%d}" % (mn, k)))
    return out


OPS = ops()
# the row --plant corrupts: derived from OPS, never typed (its k register follows the rotation).
PLANT_ROW = next(op[0] for op in OPS if op[1] == "vpaddw" and op[2] == 256 and op[7] and op[8] == "high")


def twin(op):
    """set AV's unmasked op tuple for this row, or None when AV has no function with these registers."""
    fn = "a_%s_%s_r_%d_%d_%d" % (op[1], W[op[2]][0], op[3], op[4], op[5])
    return (fn, op[1], op[2], "r", op[3], op[4], op[5], None) if fn in AV.BYTES else None


def evex_masked(hexs, k, z):
    """the unmasked EVEX bytes with P2's z and aaa set (byte 3: z L'L b V' aaa)."""
    b = bytearray.fromhex(hexs)
    if b[0] != 0x62 or b[3] & 0x87:
        raise SystemExit("⛔ not an unmasked EVEX encoding: %s" % hexs)
    b[3] |= (0x80 if z else 0) | k
    return b.hex()


def select(old, new, m, ln, w, z, defect=None):
    """D571 §2.2's select, on 64-byte registers. `defect` names a wrong model of P3."""
    if defect == "w4-no-select":
        return bytes(new)
    if defect == "w1-width":
        w = 2 * w if w < 64 else 32
    nb, eb = ln // 8, w // 8
    n = (512 if defect == "w3-high-bits" else ln) // w
    out = bytearray(64)
    for i in range(n):
        lo, hi = i * eb, (i + 1) * eb
        if (m >> i) & 1:
            out[lo:hi] = new[lo:hi]
        elif z and defect != "w2-zero-as-merge":
            out[lo:hi] = bytes(eb)
        else:
            out[lo:hi] = old[lo:hi]
    if defect != "w3-high-bits":
        out[nb:] = bytes(64 - nb)
    return bytes(out)


WRONG = [
    ("(w1) the select at the wrong element width (twice the table's; 32 for a quadword)", "w1-width"),
    ("(w2) zeroing-masking read as merging", "w2-zero-as-merge"),
    ("(w3) mask bits at and above len/w read: all 512/w elements selected, bits 511:len kept where a bit is clear",
     "w3-high-bits"),
    ("(w4) no select at all (the unmasked result)", "w4-no-select"),
]

ROWS = []


def expect(op, seeds, kseed, defect=None):
    """(the six registers after, the eight k registers after)."""
    _fn, mn, ln, d, a, b, k, z, _tag, _m, _asm = op
    regs, _buf = AV.step(("x", mn, ln, "r", d, a, b, None), seeds, REF, 0)
    v = dict(seeds)
    v[d] = select(seeds[d], regs[d], kseed[k], ln, WIDTH[mn], z, defect)
    return v, list(kseed)


def build():
    """(name, op, seeds, kseed, flags, want)."""
    ROWS.clear()
    rnd = random.Random(5711)
    for op in OPS:
        seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
        kseed = [rnd.getrandbits(64) for _ in range(8)]
        kseed[op[6]] = op[9]
        f = 0x8d5 if rnd.getrandbits(1) else 0
        ROWS.append((op[0], op, seeds, kseed, f, expect(op, seeds, kseed)))


def disagreements(defect):
    return [name for name, op, seeds, kseed, _f, want in ROWS if expect(op, seeds, kseed, defect)[0] != want[0]]


def frame():
    """set AT's PRE/POST with k0-k7 seeded after RBX is set and read back after the flags are stored."""
    out = []
    for line in AT.PRE_POST.split("\n"):
        out.append(line)
        if line.startswith("        movq %rsi, %rbx;"):
            out += ["        kmovq %d(%%rdi), %%k%d;%s\\" % (K_IN + 8 * i, i, " " * (14 - len(str(K_IN + 8 * i))))
                    for i in range(8)]
        if line.startswith("        movq %r10, 776(%rdi);"):
            out += ["        kmovq %%k%d, %d(%%rdi);%s\\" % (i, K_OUT + 8 * i, " " * (13 - len(str(K_OUT + 8 * i))))
                    for i in range(8)]
    return "\n".join(out)


def asm():
    out = ["/* hwprobe/evexk_ops.S — D571 set BW (part BW-L): the opmask's masking layer in set AT's frame with k0-k7",
           "   seeded and read back (evexk_probe.c). GENERATED by `mk_evexk_rows.py --asm`; its selftest refuses a committed",
           "   copy that differs, and the probe refuses the run unless each function's bytes are the ones declared here. */",
           "", frame()]
    for op in OPS:
        bs = BYTES[op[0]]
        out += ["FN(%s)" % op[0], "        PRE", "AT(%s_at)" % op[0],
                "        %-44s/* %s */" % (op[10], " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def structs():
    return ["struct kzio {",
            "  uint64_t z[6][8];  /* the seeds: ZMM1 ZMM2 ZMM3 ZMM17 ZMM18 ZMM19 (offset 0) */",
            "  uint64_t o[6][8];  /* the same six, read back (384) */",
            "  uint64_t f, fo;    /* RFLAGS in (the six arithmetic flags), RFLAGS out (768, 776) */",
            "  uint64_t k[8], ko[8];  /* k0-k7 seeded (784), read back (848) */",
            "} __attribute__((aligned(64)));",
            "typedef void (*kzfn)(struct kzio *, unsigned char *);",
            "struct kzrow { const char *name; kzfn fn; const unsigned char *at; unsigned f;",
            "  uint64_t z[48], w[48], k[8]; };",
            "struct kzop { const char *name; const unsigned char *at; unsigned len; unsigned char bytes[8]; };"]


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexk_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on), "#include <stdint.h>"] + structs()
    for op in OPS:
        out.append("void %s(struct kzio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct kzrow KZROWS[] = {")
    for name, op, seeds, kseed, f, (wr, wk) in ROWS:
        o = b"".join(bytes(wr[r]) for r in REGS)
        if plant and name == PLANT_ROW:
            o = o[:64 * 4] + bytes([o[64 * 4] ^ 1]) + o[64 * 4 + 1:]
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, 0x%03x, {%s}, {%s}, {%s}},'
                   % (name, op[0], op[0], f, AT.q(z), AT.q(o), ", ".join("0x%016xULL" % x for x in wk)))
    out.append("};")
    out.append("static const struct kzop KZOPS[] = {")
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    """The `BYTES = {…}` block below: clang's bytes for every row's text, one assembly unit per form."""
    import oracle_availability as OA
    got = OA.encode_forms([op[10] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[10]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return "\n".join(["BYTES = {"] + ['    "%s": "%s",' % (op[0], got[op[10]]) for op in OPS] + ["}", ""])


# clang's encoding of every row's text, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "k_vpaddb_z_18_17_19_k1_m_alt": "62a17541fcd3",
    "k_vpaddb_z_18_17_19_k2_m_high": "62a17542fcd3",
    "k_vpaddb_z_18_17_19_k3_z_alt": "62a175c3fcd3",
    "k_vpaddb_z_18_17_19_k4_z_high": "62a175c4fcd3",
    "k_vpaddb_y_18_17_19_k5_m_alt": "62a17525fcd3",
    "k_vpaddb_y_18_17_19_k6_m_high": "62a17526fcd3",
    "k_vpaddb_y_18_17_19_k7_z_alt": "62a175a7fcd3",
    "k_vpaddb_y_18_17_19_k1_z_high": "62a175a1fcd3",
    "k_vpaddb_x_18_17_19_k2_m_alt": "62a17502fcd3",
    "k_vpaddb_x_18_17_19_k3_m_high": "62a17503fcd3",
    "k_vpaddb_x_18_17_19_k4_z_alt": "62a17584fcd3",
    "k_vpaddb_x_18_17_19_k5_z_high": "62a17585fcd3",
    "k_vpaddb_z_17_17_19_k6_m_alt": "62a17546fccb",
    "k_vpaddw_z_18_17_19_k7_m_alt": "62a17547fdd3",
    "k_vpaddw_z_18_17_19_k1_m_high": "62a17541fdd3",
    "k_vpaddw_z_18_17_19_k2_z_alt": "62a175c2fdd3",
    "k_vpaddw_z_18_17_19_k3_z_high": "62a175c3fdd3",
    "k_vpaddw_y_18_17_19_k4_m_alt": "62a17524fdd3",
    "k_vpaddw_y_18_17_19_k5_m_high": "62a17525fdd3",
    "k_vpaddw_y_18_17_19_k6_z_alt": "62a175a6fdd3",
    "k_vpaddw_y_18_17_19_k7_z_high": "62a175a7fdd3",
    "k_vpaddw_x_18_17_19_k1_m_alt": "62a17501fdd3",
    "k_vpaddw_x_18_17_19_k2_m_high": "62a17502fdd3",
    "k_vpaddw_x_18_17_19_k3_z_alt": "62a17583fdd3",
    "k_vpaddw_x_18_17_19_k4_z_high": "62a17584fdd3",
    "k_vpaddw_z_17_17_19_k5_m_alt": "62a17545fdcb",
    "k_vpaddd_z_18_17_19_k6_m_alt": "62a17546fed3",
    "k_vpaddd_z_18_17_19_k7_m_high": "62a17547fed3",
    "k_vpaddd_z_18_17_19_k1_z_alt": "62a175c1fed3",
    "k_vpaddd_z_18_17_19_k2_z_high": "62a175c2fed3",
    "k_vpaddd_y_18_17_19_k3_m_alt": "62a17523fed3",
    "k_vpaddd_y_18_17_19_k4_m_high": "62a17524fed3",
    "k_vpaddd_y_18_17_19_k5_z_alt": "62a175a5fed3",
    "k_vpaddd_y_18_17_19_k6_z_high": "62a175a6fed3",
    "k_vpaddd_x_18_17_19_k7_m_alt": "62a17507fed3",
    "k_vpaddd_x_18_17_19_k1_m_high": "62a17501fed3",
    "k_vpaddd_x_18_17_19_k2_z_alt": "62a17582fed3",
    "k_vpaddd_x_18_17_19_k3_z_high": "62a17583fed3",
    "k_vpaddd_z_17_17_19_k4_m_alt": "62a17544fecb",
    "k_vpaddq_z_18_17_19_k5_m_alt": "62a1f545d4d3",
    "k_vpaddq_z_18_17_19_k6_m_high": "62a1f546d4d3",
    "k_vpaddq_z_18_17_19_k7_z_alt": "62a1f5c7d4d3",
    "k_vpaddq_z_18_17_19_k1_z_high": "62a1f5c1d4d3",
    "k_vpaddq_y_18_17_19_k2_m_alt": "62a1f522d4d3",
    "k_vpaddq_y_18_17_19_k3_m_high": "62a1f523d4d3",
    "k_vpaddq_y_18_17_19_k4_z_alt": "62a1f5a4d4d3",
    "k_vpaddq_y_18_17_19_k5_z_high": "62a1f5a5d4d3",
    "k_vpaddq_x_18_17_19_k6_m_alt": "62a1f506d4d3",
    "k_vpaddq_x_18_17_19_k7_m_high": "62a1f507d4d3",
    "k_vpaddq_x_18_17_19_k1_z_alt": "62a1f581d4d3",
    "k_vpaddq_x_18_17_19_k2_z_high": "62a1f582d4d3",
    "k_vpaddq_z_17_17_19_k3_m_alt": "62a1f543d4cb",
}


BEGIN = "-- ⟦D571 SET-BW PINS BEGIN — GENERATED by hwprobe/mk_evexk_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦D571 SET-BW PINS END⟧"
ANCHORS = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsKmask.lean")
TY = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512"] * 2)


def anchors_block():
    """One theorem per row: the model's `step` on `Op.evexk` from set AT's pre-state with k0-k7 written into `kmask` by
    their own field names (never `KMasks.set`), judged by set AT's `emAgrees` and the eight k registers unchanged."""
    import mk_evexa_anchors as AA
    vk = AA.vbin_kinds()
    lines = [BEGIN]
    for name, op, seeds, kseed, f, (wr, _wk) in ROWS:
        _fn, mn, ln, d, a, b, k, z, _tag, _m, text = op
        e = ".bin .%s %s (%s) (%s) (%s)" % (vk[mn], AA.LEN[ln], AA.ZREG[d], AA.ZREG[a], AA.ZREG[b])
        n = len(BYTES[name]) // 2
        regs = ", ".join(AA.hx(seeds[r]) for r in REGS)
        ks = ", ".join("0x%016x" % x for x in kseed)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem d571_%s_pin :" % name[2:],
                  "  ([  -- hwprobe's %s · %s · x86isa refuses it" % (name, text),
                  "    (%s, 0x%03x, %s, %s, %s)" % (regs, f, ks, AA.hx(REF[AT.MID:AT.MID + ln // 8]), AA.hx(wr[d])),
                  "  ] : List (%s)).all" % TY,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s : Cpu := { emPre z1 z2 z3 z17 z18 z19 f 0 %s mi with" % AA.LEN[ln],
                  "        kmask := { k0 := k0, k1 := k1, k2 := k2, k3 := k3, k4 := k4, k5 := k5, k6 := k6, k7 := k7 } }",
                  "      let t := step ⟨.evexk .k%d %s (%s), %d⟩ s" % (k, "true" if z else "false", e, n),
                  "      emAgrees t s %d %s (some (%s)) 0 w false && t.kmask == s.kmask) = true := by decide"
                  % (n, AA.LEN[ln], AA.ZREG[d])]
    return lines + ["", END]


def anchors_check():
    """(ok, message): the committed block equals --anchors' output byte for byte."""
    if not os.path.exists(ANCHORS):
        return False, "Tests/AnchorsKmask.lean is absent"
    t = open(ANCHORS, encoding="utf-8").read()
    if t.count(BEGIN) != 1 or t.count(END) != 1:
        return False, "the markers are not each present once"
    got = t[t.index(BEGIN):t.index(END) + len(END)]
    want = "\n".join(anchors_block())
    return got == want, "the pinned block %s --anchors' output (%d rows)" % ("equals" if got == want else "DIFFERS from",
                                                                         len(ROWS))


def summary():
    n = {}
    for _name, op, *_ in ROWS:
        n[op[1]] = n.get(op[1], 0) + 1
    twins = sum(1 for op in OPS if twin(op))
    return ("rows %d functions %d plant %s plant-op %s\n" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0][0])
            + "set BW part BW-L: %d rows, one function each (%s); %d of them with a set-AV unmasked twin (the bytes' "
            "second origin)" % (len(ROWS), ", ".join("%s %d" % kv for kv in n.items()), twins))


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and cond

    build()
    arm(len(ROWS) == len(OPS) == len({r[0] for r in ROWS}) == 52, "52 rows, one function each, names distinct (%d)" % len(ROWS))
    arm(sorted(BYTES) == sorted(op[0] for op in OPS), "BYTES has exactly one entry per function")
    stripped = "\n".join(x for x in frame().split("\n") if "kmovq" not in x)
    arm(stripped == AT.PRE_POST, "the frame is set AT's PRE/POST plus the k lines, byte for byte")
    arm(frame().count("kmovq") == 16, "the frame seeds and reads back all eight k registers (16 kmovq)")
    tw = [op for op in OPS if twin(op)]
    arm(len(tw) == 48 and all(BYTES[op[0]] == evex_masked(AV.BYTES[twin(op)[0]], op[6], op[7]) for op in tw),
        "clang's bytes equal set AV's unmasked twin with P2's z and aaa set, for all %d rows with a twin" % len(tw))
    arm(all(bytearray.fromhex(BYTES[op[0]])[3] & 7 == op[6] and bool(bytearray.fromhex(BYTES[op[0]])[3] & 0x80) == op[7]
            for op in OPS), "every row's P2 names its own k register and z bit")
    arm({op[6] for op in OPS} == set(range(1, 8)), "the rows use every opmask register k1-k7, and never k0")
    arm(all(r[3][r[1][6]] == r[1][9] == dict(masks(r[1][2], WIDTH[r[1][1]]))[r[1][8]] for r in ROWS),
        "every row's opmask register is seeded with the mask its name declares (ALT or HIGH at its len/w)")
    for label, defect in WRONG:
        dis = disagreements(defect)
        arm(len(dis) > 0, "%s: refused on %d row(s), e.g. %s" % (label, len(dis), dis[0] if dis else "NONE"))
    hi = [r for r in ROWS if r[1][8] == "high" and r[1][2] < 512]
    arm(all(r[5][0][r[1][3]][r[1][2] // 8:] == bytes(64 - r[1][2] // 8) for r in hi),
        "under HIGH at 128 and 256 every destination byte above len is zero (the high mask bits are not read)")
    al = [r for r in ROWS if r[1][1] == "vpaddb" and r[1][2] == 512 and not r[1][7] and r[1][3] == 17]
    arm(len(al) == 1 and al[0][5][0][17] != al[0][2][17], "the dst = src1 row changes its destination (a control)")
    try:
        import oracle_availability as OA
        got = OA.encode_forms([op[10] for op in OPS])
        arm(all(got[op[10]] == BYTES[op[0]] for op in OPS), "clang re-assembles every row's text to its BYTES entry")
    except Exception as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % e)
    h0, hp = header().split("\n")[1:], header(plant=True).split("\n")[1:]  # line 0 names the flag; the rows follow
    diff = [x for x, y in zip(h0, hp) if x != y]
    arm(len(h0) == len(hp) and len(diff) == 1 and PLANT_ROW in diff[0],
        "--plant changes exactly one row's line below the banner, %s's (%d changed)" % (PLANT_ROW, len(diff)))
    hq = header(plant_op=True).split("\n")[1:]
    dq = [x for x, y in zip(h0, hq) if x != y]
    arm(len(dq) == 1 and OPS[0][0] in dq[0] and "KZROWS" not in dq[0],
        "--plant-op changes exactly one declared-bytes line, %s's" % OPS[0][0])
    sp = os.path.join(HERE, "evexk_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n",
        "the committed hwprobe/evexk_ops.S is `--asm`'s output, byte for byte")
    print("mk_evexk_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-op", "--summary", "--refuse-wrong", "--asm", "--bytes", "--selftest", "--anchors", "--check"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_evexk_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
    if "--bytes" in a:
        sys.stdout.write(bytes_module())
        return 0
    build()
    if "--selftest" in a:
        return selftest()
    if "--summary" in a:
        print(summary())
        return 0
    if "--refuse-wrong" in a:
        bad = 0
        for label, defect in WRONG:
            dis = disagreements(defect)
            print("%s: %d row(s) disagree%s" % (label, len(dis), (": " + ", ".join(dis[:3])) if dis else " ⛔ NOT REFUSED"))
            bad += not dis
        return 1 if bad else 0
    if "--anchors" in a:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in a:
        ok, msg = anchors_check()
        print("mk_evexk_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--asm" in a:
        print(asm())
        return 0
    sys.stdout.write(header(plant="--plant" in a, plant_op="--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
