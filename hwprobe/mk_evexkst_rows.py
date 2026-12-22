#!/usr/bin/env python3
"""hwprobe/mk_evexkst_rows.py — D579 set CA (Z2-3b): the MASKED STORES, an opmask on an EVEX move to memory, and the ALIGNMENT
RULE of the masked moves, stores and loads, on silicon.

WHAT IT REFEREES. `stepEvexMask` (X86/Semantics.lean) on `EvexOp.store` and on the aligned `EvexOp.load`s. Element i of the
len/8 bytes at the address is the source register's where bit i of the opmask is set, and memory's own where it is clear.
Mask bits at and above len/w are not read, nothing past len is written, and `{z}` on a store is #UD. An aligned kind at a
misaligned address is #GP exactly when the mask selects at least one element (D579 §7: the rule first sealed, #GP whatever
the mask holds, was refuted by this set's first run on three processors). x86isa refuses every EVEX encoding (D481 §1): a
processor is the only referee.

THE ROWS.
  store  the eight move names with a mask width (`POP`, derived from the model) at EVEX.128/.256/.512, the source in either
         half by turns, the opmask rotating through k1-k7. Five rows a function: ALT (0x5555…) at an aligned address, HIGH
         (an irregular pattern below len/w, every bit at and above it set) at another, an EMPTY mask, ALT at a misaligned
         address, an EMPTY mask at a misaligned address. An aligned kind has two more, both misaligned: HIMIS, a mask with
         only bits at and above len/w set (it selects nothing), and LASTMIS, with only the last element's bit.
  aload  the aligned kinds' masked LOADS, merging at three lengths and zeroing at EVEX.512: ALT at an aligned address, and
         ALT, EMPTY, HIMIS and LASTMIS at a misaligned one.
  ud     `{z}` on a store, one function a name at EVEX.512. No assembler takes the text, so its bytes are the merge form's
         with P2's `z` set, and the .S file carries them as `.byte`.
  guard  `vmovdqu8/16/32/64`, stores and loads, at an address whose low half is on the buffer's last bytes and whose high
         half is on a page with no access: one row whose mask selects only mapped elements (the SDM suppresses the fault of
         a masked-off element, so it RUNS), one whose mask also selects the last element (#PF in the guard page).

THE EXPECTATION is `step` below, a TEXTBOOK written over byte arrays from the SDM's masked-move pseudocode, independently of
the Lean model. The wrong rules of D579 P3 and P9 must each disagree on named rows (`--refuse-wrong`).

THE BYTES have two origins: clang's assembly of each merge form's text (`--bytes` writes the BYTES block below), and the
unmasked twin in set AT's, AX's or BZ's table with EVEX P2's `aaa` set. The selftest requires the two to agree on all.

THE FRAME is set BW's (`mk_evexk_rows.frame()`: set AT's with k0-k7 seeded and read back), run by `evexkst_probe.c`, whose
4096-byte buffer ends where the guard page starts.

THE PINS (`--anchors`, `Tests/AnchorsKstore.lean`): every store, ud and aload row. The guard rows are not pinned: the
model's memory is total, so it has no page fault to state (TRUSTBASE.md).

Usage: mk_evexkst_rows.py [--plant | --plant-fault | --plant-op | --summary | --refuse-wrong | --asm | --bytes |
                           --population | --check-population | --anchors | --check | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the frame, the buffer, q(), the aligned kinds, the unmasked twins
import mk_evexmova_rows as AX  # noqa: E402  set AX: vmovaps and vmovups' unmasked twins
import mk_evexmovb_rows as BZ  # noqa: E402  set BZ: vmovdqu8 and vmovdqu16's
import mk_evexk_rows as BW  # noqa: E402  set BW: k0-k7 in the frame, masks(), evex_masked()

REGS, REF, MID = AT.REGS, AT.REF, AT.MID
BUF = len(REF)                      # the guard page starts at buf + BUF
LENS = ((128, "x", "xmm"), (256, "y", "ymm"), (512, "z", "zmm"))
RUN, GP, UD, PF = 0, 1, 2, 3        # a row's want: it runs, #GP(0), #UD, or #PF in the guard page
FAULT = {RUN: "run", GP: "#GP", UD: "#UD", PF: "#PF"}

# the store kinds with a mask width, and that width, as the MODEL's table gives them: written by `--population` and
# re-derived from the built model in CI (`--check-population`), never typed. The census reads this table (D579 §2.5).
POP = {
    "vmovaps": 32,
    "vmovdqa32": 32,
    "vmovdqa64": 64,
    "vmovdqu16": 16,
    "vmovdqu32": 32,
    "vmovdqu64": 64,
    "vmovdqu8": 8,
    "vmovups": 32,
}
GUARD = ("vmovdqu8", "vmovdqu16", "vmovdqu32", "vmovdqu64")


def population():
    """{mnemonic: mask width} of every `EvexOp.store` the model gives an opmask, that the census credits unmasked."""
    import check_evex_elem as E
    import demand_census as dc
    M = dc.model_mnemonics()
    pop = {}
    for mn, mask, _bc, op, _wm in E.emit():
        if re.match(r"X86\.EvexOp\.store\b", op) and mask not in ("-", "noForm") \
                and dc._decide(mn, dc.AVX512_REG, M)[2] == "silicon-evex":
            pop.setdefault(mn, set()).add(int(mask))
    bad = {k: sorted(v) for k, v in pop.items() if len(v) != 1}
    if bad:
        raise SystemExit("⛔ a store with two mask widths: %s" % bad)
    return {k: next(iter(v)) for k, v in sorted(pop.items())}


def kind(mn):
    return mn[len("vmov"):]


def ops():
    """(fn, class, mnemonic, len, reg, k, text). class: store | ud | load (the guard rows') | aload | aloadz (zeroing)."""
    out, i = [], 0
    for mi, mn in enumerate(sorted(POP)):
        for li, (ln, t, w) in enumerate(LENS):
            k, i = 1 + i % 7, i + 1
            s = 17 if (mi + li) % 2 == 0 else 1
            out.append(("s_%s_%s_%d_k%d" % (kind(mn), t, s, k), "store", mn, ln, s, k,
                        "%s %%%s%d, (%%rbx) {%%k%d}" % (mn, w, s, k)))
    for mn in sorted(POP):
        k, i = 1 + i % 7, i + 1
        out.append(("z_%s_z_17_k%d" % (kind(mn), k), "ud", mn, 512, 17, k, "%s %%zmm17, (%%rbx) {%%k%d}" % (mn, k)))
    for mi, mn in enumerate(GUARD):
        for li, (ln, t, w) in enumerate(LENS):
            k, i = 1 + i % 7, i + 1
            d = 18 if (mi + li) % 2 == 0 else 2
            out.append(("l_%s_%s_%d_k%d" % (kind(mn), t, d, k), "load", mn, ln, d, k,
                        "%s (%%rbx), %%%s%d {%%k%d}" % (mn, w, d, k)))
    for mi, mn in enumerate(x for x in sorted(POP) if AT.aligned_kind(kind(x))):
        for li, (ln, t, w, z) in enumerate([(*x, False) for x in LENS] + [(*LENS[2], True)]):
            k, i = 1 + i % 7, i + 1
            d = 18 if (mi + li) % 2 == 0 else 2
            out.append(("%s_%s_%s_%d_k%d" % ("az" if z else "a", kind(mn), t, d, k), "aloadz" if z else "aload", mn, ln, d, k,
                        "%s (%%rbx), %%%s%d {%%k%d}%s" % (mn, w, d, k, " {z}" if z else "")))
    return out


def is_load(cls):
    return cls in ("load", "aload", "aloadz")


OPS = ops()


def twin(op):
    """the unmasked twin's bytes: sets AT, AX and BZ hold every one of these moves with (%rbx) and registers 1, 2, 17, 18."""
    _fn, cls, mn, ln, r, _k, _t = op
    t = {128: "x", 256: "y", 512: "z"}[ln]
    shape = "l" if is_load(cls) else "s"
    for tab, pre in ((AT.BYTES, "e_"), (AX.BYTES, "m_"), (BZ.BYTES, "n_")):
        key = "%s%s_%s_%s_%d" % (pre, kind(mn), t, shape, r)
        if key in tab:
            return tab[key]
    return None


def code(op):
    """the function's bytes: BYTES' merge encoding, with P2's z set for a `ud` function."""
    b = bytearray.fromhex(BYTES[op[0]])
    if op[1] == "ud":
        b[3] |= 0x80
    return b.hex()


def step(op, regs, kseed, off, defect=None):
    """THE TEXTBOOK: (want, regs', buf') over 64-byte registers and the buffer, RBX = buf + MID + off. A fault changes
    nothing. `defect` names one of D579 P3's or P9's wrong rules."""
    _fn, cls, mn, ln, r, k, _t = op
    w, nb, m = POP[mn], ln // 8, kseed[k]
    same = (regs, REF)
    if cls == "ud" and defect != "w6-z-merges":
        return (UD,) + same
    if defect == "w1-width":
        w = 2 * w if w < 64 else 32
    eb = w // 8
    n = (512 if defect == "w3-high-bits" else ln) // w
    sel = [i for i in range(n) if (m >> i) & 1]
    a = MID + off
    judged = {"w5-align-always": True, "w7-align-whole-k": m != 0, "w8-align-first": bool(m & 1)}.get(defect, bool(sel))
    if AT.aligned_kind(kind(mn)) and a % nb and judged:
        return (GP,) + same
    if defect == "w4-no-select":
        sel = list(range(n))
    if any(a + (i + 1) * eb > BUF for i in sel):
        return (PF,) + same
    if is_load(cls):
        old, out = regs[r], bytearray(64)
        for i in range(min(n, 64 // eb)):
            if i in sel:
                out[i * eb:(i + 1) * eb] = REF[a + i * eb:a + (i + 1) * eb]
            elif cls != "aloadz" or defect == "w9-zero-as-merge":
                out[i * eb:(i + 1) * eb] = old[i * eb:(i + 1) * eb]
        v = dict(regs)
        v[r] = bytes(out)
        return RUN, v, REF
    buf = bytearray(REF)
    for i in range(n):
        lo, hi = i * eb, (i + 1) * eb
        if i in sel:
            buf[a + lo:a + hi] = regs[r][lo:hi]
        elif defect == "w2-zero" and a + hi <= BUF:
            buf[a + lo:a + hi] = bytes(eb)
    return RUN, regs, bytes(buf)


WRONG = [
    ("(w1) the select at another element width (twice the table's; 32 for a quadword)", "w1-width"),
    ("(w2) the unselected bytes written as zero", "w2-zero"),
    ("(w3) mask bits at and above len/w read: a store past len", "w3-high-bits"),
    ("(w4) no select: the unmasked store", "w4-no-select"),
    ("(w5) the alignment judged whatever the mask holds (the rule first sealed, D579 §7)", "w5-align-always"),
    ("(w6) {z} on a store read as merging", "w6-z-merges"),
    ("(w7) the alignment judged unless the whole k register is zero", "w7-align-whole-k"),
    ("(w8) the alignment judged on the first element only", "w8-align-first"),
    ("(w9) {z} on a load read as merging", "w9-zero-as-merge"),
]

ROWS = []


def cases(op):
    """(tag, offset from the buffer's middle, mask) for each of a function's rows."""
    _fn, cls, mn, ln, _r, _k, _t = op
    w, nb = POP[mn], ln // 8
    (_, alt), (_, high) = BW.masks(ln, w)
    mis = 64 + ln // 16                      # aligned to len/16 and not to len/8 (set AT's misaligned address)
    n = ln // w
    low = alt & ((1 << (n // 2)) - 1)
    edge = [("gin", BUF - MID - nb // 2, low), ("gout", BUF - MID - nb // 2, low | 1 << (n - 1))]
    only = [("himis", mis, high >> n << n), ("lastmis", mis, 1 << (n - 1))]
    if cls == "ud":
        return [("ud", 0, alt)]
    if cls == "load":
        return edge
    if is_load(cls):
        return [("alt", 0, alt), ("altmis", mis, alt), ("nonemis", mis, 0)] + only
    return [("alt", 0, alt), ("high", 3 * 64, high), ("none", 0, 0), ("altmis", mis, alt), ("nonemis", mis, 0)] \
        + (only if AT.aligned_kind(kind(mn)) else []) + (edge if mn in GUARD else [])


def build():
    """(name, op, off, seeds, kseed, flags, want, regs', buf')."""
    ROWS.clear()
    rnd = random.Random(5791)
    for op in OPS:
        for tag, off, m in cases(op):
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            kseed = [rnd.getrandbits(64) for _ in range(8)]
            kseed[op[5]] = m
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, kseed, f) + step(op, seeds, kseed, off))


def disagreements(defect):
    return [r[0] for r in ROWS if step(r[1], r[3], r[4], r[2], defect) != (r[6], r[7], r[8])]


# the rows the plants corrupt, found by what they are, never typed (a k register follows the rotation).
def plants():
    data = next(r[0] for r in ROWS if r[1][2] == "vmovdqu16" and r[1][3] == 256 and r[0].endswith("_high"))
    fault = next(r[0] for r in ROWS if r[1][2] == "vmovdqa64" and r[1][3] == 256 and r[0].endswith("_lastmis"))
    return data, fault


def asm():
    out = ["/* hwprobe/evexkst_ops.S — D579 set CA: the masked stores (and the guard rows' masked loads) in set BW's frame, run",
           "   by evexkst_probe.c. GENERATED by `mk_evexkst_rows.py --asm`; its selftest refuses a committed copy that differs,",
           "   and the probe refuses the run unless each function's bytes are the ones declared here. */", "", BW.frame()]
    for op in OPS:
        bs = code(op)
        pair = [bs[i:i + 2] for i in range(0, len(bs), 2)]
        line = ("        .byte %-38s/* %s with {z}: P2.z set, which no assembler takes */"
                % (", ".join("0x" + x for x in pair), op[6])) if op[1] == "ud" else \
            "        %-44s/* %s */" % (op[6], " ".join(pair))
        out += ["FN(%s)" % op[0], "        PRE", "AT(%s_at)" % op[0], line, "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_fault=False, plant_op=False):
    pd, pf = plants()
    out = ["/* GENERATED by hwprobe/mk_evexkst_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-fault", plant_fault), (" --plant-op", plant_op)) if on),
        "#include <stdint.h>"] + [x for x in BW.structs() if not x.startswith(("struct kzrow", "  uint64_t z[48], w[48]"))]
    out += ["/* off: RBX = buf + %d + off. want: 0 RUN, 1 #GP, 2 #UD, 3 #PF in the guard page. The wanted buffer is the seeded" % MID,
            "   one with buf[woff .. woff + wlen) := wb. */",
            "struct kstrow { const char *name; kzfn fn; const unsigned char *at; int off; int want; unsigned f;",
            "  uint64_t z[48], w[48], k[8]; int woff, wlen; uint64_t wb[8]; };"]
    for op in OPS:
        out += ["void %s(struct kzio *, unsigned char *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    out.append("static const struct kstrow KSTROWS[] = {")
    for name, op, off, seeds, kseed, f, want, wr, wbuf in ROWS:
        z = b"".join(seeds[r] for r in REGS)
        o = b"".join(bytes(wr[r]) for r in REGS)
        lo, n = MID + off, (min(op[3] // 8, BUF - MID - off) if want == RUN and not is_load(op[1]) else 0)
        wb = bytearray(wbuf[lo:lo + n] + bytes(64 - n))
        if plant and name == pd:
            wb[0] ^= 1
        if plant_fault and name == pf:
            want = RUN
        out.append('  {"%s", %s, %s_at, %d, %d, 0x%03x, {%s}, {%s}, {%s}, %d, %d, {%s}},' % (
            name, op[0], op[0], off, want, f, AT.q(z), AT.q(o), ", ".join("0x%016xULL" % x for x in kseed), lo, n, AT.q(bytes(wb))))
    out += ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(code(op))
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    """The `BYTES = {…}` block below: clang's bytes for every merge form's text (a `ud` function's text is its merge twin)."""
    import oracle_availability as OA
    got = OA.encode_forms([op[6] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[6]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return "\n".join(["BYTES = {"] + ['    "%s": "%s",' % (op[0], got[op[6]]) for op in OPS] + ["}", ""])


# clang's encoding of every merge form, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "s_aps_x_17_k1": "62e17c09290b",
    "s_aps_y_1_k2": "62f17c2a290b",
    "s_aps_z_17_k3": "62e17c4b290b",
    "s_dqa32_x_1_k4": "62f17d0c7f0b",
    "s_dqa32_y_17_k5": "62e17d2d7f0b",
    "s_dqa32_z_1_k6": "62f17d4e7f0b",
    "s_dqa64_x_17_k7": "62e1fd0f7f0b",
    "s_dqa64_y_1_k1": "62f1fd297f0b",
    "s_dqa64_z_17_k2": "62e1fd4a7f0b",
    "s_dqu16_x_1_k3": "62f1ff0b7f0b",
    "s_dqu16_y_17_k4": "62e1ff2c7f0b",
    "s_dqu16_z_1_k5": "62f1ff4d7f0b",
    "s_dqu32_x_17_k6": "62e17e0e7f0b",
    "s_dqu32_y_1_k7": "62f17e2f7f0b",
    "s_dqu32_z_17_k1": "62e17e497f0b",
    "s_dqu64_x_1_k2": "62f1fe0a7f0b",
    "s_dqu64_y_17_k3": "62e1fe2b7f0b",
    "s_dqu64_z_1_k4": "62f1fe4c7f0b",
    "s_dqu8_x_17_k5": "62e17f0d7f0b",
    "s_dqu8_y_1_k6": "62f17f2e7f0b",
    "s_dqu8_z_17_k7": "62e17f4f7f0b",
    "s_ups_x_1_k1": "62f17c09110b",
    "s_ups_y_17_k2": "62e17c2a110b",
    "s_ups_z_1_k3": "62f17c4b110b",
    "z_aps_z_17_k4": "62e17c4c290b",
    "z_dqa32_z_17_k5": "62e17d4d7f0b",
    "z_dqa64_z_17_k6": "62e1fd4e7f0b",
    "z_dqu16_z_17_k7": "62e1ff4f7f0b",
    "z_dqu32_z_17_k1": "62e17e497f0b",
    "z_dqu64_z_17_k2": "62e1fe4a7f0b",
    "z_dqu8_z_17_k3": "62e17f4b7f0b",
    "z_ups_z_17_k4": "62e17c4c110b",
    "l_dqu8_x_18_k5": "62e17f0d6f13",
    "l_dqu8_y_2_k6": "62f17f2e6f13",
    "l_dqu8_z_18_k7": "62e17f4f6f13",
    "l_dqu16_x_2_k1": "62f1ff096f13",
    "l_dqu16_y_18_k2": "62e1ff2a6f13",
    "l_dqu16_z_2_k3": "62f1ff4b6f13",
    "l_dqu32_x_18_k4": "62e17e0c6f13",
    "l_dqu32_y_2_k5": "62f17e2d6f13",
    "l_dqu32_z_18_k6": "62e17e4e6f13",
    "l_dqu64_x_2_k7": "62f1fe0f6f13",
    "l_dqu64_y_18_k1": "62e1fe296f13",
    "l_dqu64_z_2_k2": "62f1fe4a6f13",
    "a_aps_x_18_k3": "62e17c0b2813",
    "a_aps_y_2_k4": "62f17c2c2813",
    "a_aps_z_18_k5": "62e17c4d2813",
    "az_aps_z_2_k6": "62f17cce2813",
    "a_dqa32_x_2_k7": "62f17d0f6f13",
    "a_dqa32_y_18_k1": "62e17d296f13",
    "a_dqa32_z_2_k2": "62f17d4a6f13",
    "az_dqa32_z_18_k3": "62e17dcb6f13",
    "a_dqa64_x_18_k4": "62e1fd0c6f13",
    "a_dqa64_y_2_k5": "62f1fd2d6f13",
    "a_dqa64_z_18_k6": "62e1fd4e6f13",
    "az_dqa64_z_2_k7": "62f1fdcf6f13",
}


BEGIN = "-- ⟦D579 SET-CA PINS BEGIN — GENERATED by hwprobe/mk_evexkst_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦D579 SET-CA PINS END⟧"
ANCHORS = os.path.join(ROOT, "Tests", "AnchorsKstore.lean")
TY = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["Nat"] + ["BitVec 512"] * 2 + ["Bool"])


def pinned():
    return [r for r in ROWS if not r[0].endswith(("_gin", "_gout"))]


def why(op):
    """The reason the model must stop for on this function's fault rows, as `emAgrees`'s last argument; empty where it is the
    default, set AT's misaligned #GP. A function has one kind of fault (`selftest` holds that), so its theorem names one reason."""
    return ' (.illegalOperands "%s: zeroing-masking on a memory destination (#UD)")' % op[2] if op[1] == "ud" else ""


def anchors_block():
    """One theorem per store, ud or aload function: the model's `step` on `Op.evexk` over `EvexOp.store` or `.load`, from set
    AT's pre-state with k0-k7 written into `kmask` by their own field names, judged by set AT's `emAgrees` and the k
    registers unchanged. A store's want is the len/8 bytes at RBX, a load's its destination register."""
    import mk_evexmov_anchors as AA
    lines = [BEGIN]
    for op in [o for o in OPS if o[1] != "load"]:
        ld = is_load(op[1])
        fn, cls, mn, ln, s, k, text = op
        rows = [r for r in pinned() if r[1] is op]
        n, nb = len(code(op)) // 2, ln // 8
        lines += ["", "set_option maxRecDepth 8000 in", "theorem d579_%s_pins :" % fn,
                  "  ([  -- hwprobe's %s rows (%d) · %s%s · x86isa refuses it" % (fn, len(rows), text, " with {z}" if cls == "ud" else "")]
        for i, (name, _op, off, seeds, kseed, f, want, wr, wbuf) in enumerate(rows):
            lo = MID + off
            got = bytes(wr[s]) if ld else wbuf[lo:lo + nb]
            lines.append("    (%s, 0x%03x, %s, %d, %s, %s, %s)%s  -- %s%s" % (
                ", ".join(AA.hx(seeds[r]) for r in REGS), f, ", ".join("0x%016x" % x for x in kseed), off, AA.hx(REF[lo:lo + nb]),
                AA.hx(got) if want == RUN else AA.hx(b""), "false" if want == RUN else "true",
                "," if i + 1 < len(rows) else "", name, "" if want == RUN else " (%s)" % FAULT[want]))
        e = (".load %s %s (%s) { base := some .rbx }" % (AA.KIND[kind(mn)], AA.LEN[ln], AA.ZREG[s]) if ld else
             ".store %s %s { base := some .rbx } (%s)" % (AA.KIND[kind(mn)], AA.LEN[ln], AA.ZREG[s]))
        lines += ["  ] : List (%s)).all" % TY,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, off, mi, w, flt) =>",
                  "      let s : Cpu := { emPre z1 z2 z3 z17 z18 z19 f off %s mi with" % AA.LEN[ln],
                  "        kmask := { k0 := k0, k1 := k1, k2 := k2, k3 := k3, k4 := k4, k5 := k5, k6 := k6, k7 := k7 } }",
                  "      let t := step ⟨.evexk .k%d %s (%s), %d⟩ s" % (
                      k, "true" if cls in ("ud", "aloadz") else "false", e, n),
                  "      emAgrees t s %d %s %s off w flt%s && t.kmask == s.kmask) = true := by decide" % (
                      n, AA.LEN[ln], "(some (%s))" % AA.ZREG[s] if ld else "none", why(op))]
    return lines + ["", END]


def anchors_check():
    """(ok, message): the committed block equals --anchors' output byte for byte."""
    if not os.path.exists(ANCHORS):
        return False, "Tests/AnchorsKstore.lean is absent"
    t = open(ANCHORS, encoding="utf-8").read()
    if t.count(BEGIN) != 1 or t.count(END) != 1:
        return False, "the markers are not each present once"
    got, want = t[t.index(BEGIN):t.index(END) + len(END)], "\n".join(anchors_block())
    return got == want, "the pinned block %s --anchors' output (%d rows)" % (
        "equals" if got == want else "DIFFERS from", len(pinned()))


def summary():
    c = {v: sum(1 for r in ROWS if r[6] == v) for v in FAULT}
    pd, pf = plants()
    return ("rows %d functions %d gp %d ud %d pf %d plant %s plant-fault %s plant-op %s\n"
            % (len(ROWS), len(OPS), c[GP], c[UD], c[PF], pd, pf, OPS[0][0])
            + "set CA: %d store functions, %d {z} on a store, %d guard loads, %d aligned loads; %d rows pinned in Lean" % (
                sum(o[1] == "store" for o in OPS), sum(o[1] == "ud" for o in OPS), sum(o[1] == "load" for o in OPS),
                sum(o[1] in ("aload", "aloadz") for o in OPS), len(pinned())))


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and bool(cond)

    build()
    by = {r[0]: r for r in ROWS}
    cnt = {v: sum(1 for r in ROWS if r[6] == v) for v in FAULT}
    arm(len(OPS) == 56 and len(ROWS) == len(by) == 254, "56 functions and 254 rows, names distinct (%d, %d)" % (len(OPS), len(ROWS)))
    arm((cnt[GP], cnt[UD], cnt[PF]) == (42, 8, 24), "42 #GP, 8 #UD and 24 #PF rows (%d, %d, %d)" % (cnt[GP], cnt[UD], cnt[PF]))
    arm(len(pinned()) == 206, "206 rows are pinned: every row but the guard rows (%d)" % len(pinned()))
    arm(sorted(BYTES) == sorted(op[0] for op in OPS), "BYTES has exactly one entry per function")
    tw = [(op, twin(op)) for op in OPS]
    arm(all(t and BYTES.get(op[0]) == BW.evex_masked(t, op[5], op[1] == "aloadz") for op, t in tw),
        "clang's bytes equal the unmasked twin's (sets AT, AX, BZ) with P2's aaa set, and z for a zeroing load, for all %d" % len(tw))
    arm(all(bytearray.fromhex(code(op))[3] & 0x87 == (0x80 if op[1] in ("ud", "aloadz") else 0) | op[5] for op in OPS),
        "every function's P2 names its own k register, and `z` exactly where its class is ud or aloadz")
    arm({op[5] for op in OPS} == set(range(1, 8)) and {op[4] for op in OPS if op[1] == "store"} == {1, 17}
        and all({o[4] for o in OPS if o[1] == "store" and o[2] == mn} == {1, 17} for mn in POP),
        "k1-k7 are all used, never k0; every name stores from both register halves")
    arm(all(r[4][r[1][5]] == dict((t, m) for t, _o, m in cases(r[1]))[r[0].rsplit("_", 1)[1]] for r in ROWS),
        "every row's opmask register is seeded with the mask its name declares")
    res = {d: disagreements(d) for _l, d in WRONG}
    for label, d in WRONG:
        arm(len(res[d]) > 0, "%s: refused on %d row(s), e.g. %s" % (label, len(res[d]), res[d][0] if res[d] else "NONE"))
    alt = {r[0] for r in ROWS if r[0].endswith("_alt") and r[1][1] == "store"}
    arm(len(alt) == 24 and alt <= set(res["w1-width"]) and alt <= set(res["w2-zero"]), "(w1) and (w2) are refused on all 24 aligned ALT rows")
    at = {s: {r[0] for r in ROWS if r[0].endswith(s) and AT.aligned_kind(kind(r[1][2]))} for s in ("_nonemis", "_himis", "_lastmis")}
    arm([len(v) for v in at.values()] == [21, 21, 21] and set(res["w5-align-always"]) == at["_nonemis"] | at["_himis"],
        "(w5) is refused on exactly the 42 misaligned rows of the aligned kinds whose mask selects nothing")
    arm(set(res["w7-align-whole-k"]) == at["_himis"], "(w7) is refused on exactly the 21 HIMIS rows")
    arm(set(res["w8-align-first"]) == at["_lastmis"], "(w8) is refused on exactly the 21 LASTMIS rows")
    arm(all(by[x][6] == RUN for x in at["_nonemis"] | at["_himis"]) and all(by[x][6] == GP for x in at["_lastmis"]),
        "a misaligned aligned move runs where nothing is selected, and is #GP where only the last element is")
    arm(set(res["w6-z-merges"]) == {r[0] for r in ROWS if r[1][1] == "ud"}, "(w6) is refused on exactly the 8 #UD rows")
    arm(all(r[8] == REF for r in ROWS if r[0].endswith("_none")), "an empty mask leaves the whole buffer as it was")
    arm(all(r[8][:MID + r[2]] == REF[:MID + r[2]] and r[8][MID + r[2] + r[1][3] // 8:] == REF[MID + r[2] + r[1][3] // 8:] for r in ROWS),
        "no row writes a byte outside its len/8")
    g = [r for r in ROWS if r[0].endswith(("_gin", "_gout"))]
    arm(len(g) == 48 and all(r[6] == (RUN if r[0].endswith("_gin") else PF) for r in g)
        and all(MID + r[2] < BUF < MID + r[2] + r[1][3] // 8 for r in g), "48 guard rows straddle the buffer's end: 24 run, 24 #PF")
    arm(all((r[8] != REF) if not is_load(r[1][1]) else (r[7][r[1][4]] != r[3][r[1][4]]) for r in g if r[6] == RUN),
        "every guard row that runs moves at least one byte (a control: it is not an empty mask)")
    stripped = "\n".join(x for x in BW.frame().split("\n") if "kmovq" not in x)
    arm(stripped == AT.PRE_POST, "the frame is set BW's: set AT's PRE/POST plus the k lines, byte for byte")
    import oracle_availability as OA
    try:
        got = OA.encode_forms([op[6] for op in OPS])
        arm(all(got[op[6]] == BYTES[op[0]] for op in OPS), "clang re-assembles every function's text to its BYTES entry")
    except (Exception, SystemExit) as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % str(e)[:80])
    zt = OPS[0][6].replace("}", "} {z}")
    try:                                # encode_forms exits on a text clang refuses; an encoding here is a red
        enc = OA.encode_forms([zt])[zt]
    except SystemExit as e:
        enc = "refused: %s" % " ".join(str(e).split())[:60]
    arm(not re.fullmatch(r"[0-9a-f]+", enc), "clang takes no `{z}` on a store, so its bytes are built here (%s)" % enc)
    pd, pf = plants()
    h0 = header().split("\n")[1:]
    for kw, nm in (("plant", pd), ("plant_fault", pf), ("plant_op", OPS[0][0])):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        arm(len(h0) == len(hp) and len(diff) == 1 and '"%s"' % nm in diff[0], "--%s changes exactly one line below the banner, %s's" % (
            kw.replace("_", "-"), nm))
    faults = {o[0]: {r[6] for r in pinned() if r[1] is o and r[6] != RUN} for o in OPS if o[1] != "load"}
    arm(all(faults[o[0]] <= {UD if why(o) else GP} for o in OPS if o[0] in faults) and sum(map(len, faults.values())) >= 20,
        "each pinned function has one kind of fault, and `why` names it (#UD for {z} on a store, the default #GP elsewhere)")
    sp = os.path.join(HERE, "evexkst_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexkst_ops.S is `--asm`'s output, byte for byte")
    print("mk_evexkst_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-fault", "--plant-op", "--summary", "--refuse-wrong", "--asm", "--bytes", "--population",
             "--check-population", "--anchors", "--check", "--selftest"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_evexkst_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
    if "--bytes" in a:
        sys.stdout.write(bytes_module())
        return 0
    if "--population" in a:
        print("\n".join(["POP = {"] + ['    "%s": %d,' % kv for kv in population().items()] + ["}"]))
        return 0
    if "--check-population" in a:
        got = population()
        print("mk_evexkst_rows --check-population: %s — %d mnemonics derived from the model, %d committed"
              % ("OK" if got == POP else "FAIL", len(got), len(POP)))
        return 0 if got == POP else 1
    if "--selftest" in a:
        return selftest()
    build()
    if "--summary" in a:
        print(summary())
        return 0
    if "--refuse-wrong" in a:
        bad = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%s: %d row(s) disagree%s" % (label, len(dis), (": " + ", ".join(dis[:3])) if dis else " ⛔ NOT REFUSED"))
            bad += not dis
        return 1 if bad else 0
    if "--anchors" in a:
        print("\n".join(anchors_block()))
        return 0
    if "--check" in a:
        ok, msg = anchors_check()
        print("mk_evexkst_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--asm" in a:
        print(asm())
        return 0
    sys.stdout.write(header("--plant" in a, "--plant-fault" in a, "--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
