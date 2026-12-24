#!/usr/bin/env python3
"""hwprobe/mk_kcmp_rows.py — D573 set BX (Z2-4a step 1b): integer RESULTS INTO A MASK on silicon.

WHAT IT REFEREES. `stepKCmp` (X86/Semantics.lean, D573 §2): VPCMP[U]{B,W,D,Q} with an imm8 predicate, the named VPCMPEQ*
and VPCMPGT*, VPTESTM* and VPTESTNM*, and VPMOV{B,W,D,Q}2M, each writing a k register: bit j, for j < len/w, is the
predicate on element j of the two sources ANDed with bit j of the write mask (all ones when EVEX.aaa = 0), and every bit
at and above len/w is zero (SDM `DEST[MAX_KL-1:KL] := 0`). x86isa refuses every EVEX encoding (D481 §1), so a processor
is the only referee.

THE ROWS (D573 §5, §7 and §8). The eight predicates, signed and unsigned, on each width at EVEX.512 (so every `vpcmp`
mnemonic the model spells has a row of its own: oracle support is per mnemonic); unsigned lt at .128 and .256 on each width; the
named eq and gt on each width at .512 and on bytes at .128 and .256; VPTESTM and VPTESTNM on each width at .512; VPMOV*2M
on each width at each length; write-masked rows under HIGH (an irregular pattern below len/w and every bit at and above
it set), one of them with the write mask also the destination; and memory rows at `(%rbx)` (the named eq at .256 is the
demand's head, D573 §1). The destination is seeded with all 64 bits set (unless it is the write mask), so a write that
keeps any bit at or above len/w reads DIFF; k0 is seeded at random and is never a write mask (aaa = 0 is unmasked).

THE ELEMENTS. The second source (a register, or the buffer's bytes at `(%rbx)`) is drawn first; each element of the first
source is then built against it by a rotating case: equal; less and greater under both orders (the same top bit); a
pair whose top bits differ, so that the signed and the unsigned orders disagree; and a pair with no common bit (the
tests' zero case). A case the second element cannot take (nothing below it with its top bit) is drawn at random. The
selftest reads the coverage back from the rows.

THE NEAR ROWS (D686). The random cases above put two elements ONE APART by chance alone (32 of 2,638 pairs, every one of
them bytes), so a predicate whose limit stood one off agreed with nearly every row. 36 more rows run the functions that
are there already on seeds of their own: lt, le, nlt and nle, signed and unsigned, and the named gt, on each width at .512.
Their elements are x = y + 1, x = y - 1, x = y, and the four pairs that are one apart in one order and the whole range
apart in the other. They stand after every older row, from streams of their own, so no older row moves. D709: four more,
VPMOV*2M at .512 over elements 80..0 and 7F..F alone.

THE HALF ROWS (D748). Equality and the tests read the whole element, and no row above asked it at each width: a pair that
differs did so in many bits of both halves, so a model that compares the low 32 bits of a quadword gave the processor's mask
in every row. 21 more rows, one on each eq, neq, named eq, VPTESTM and VPTESTNM function on words, doublewords and
quadwords at .512: in each lane the two elements differ (for the tests: have a common bit) in ONE bit or in none, and that
bit stands in the low half in some lanes and in the high half in others, the ends of both halves (0, w/2 - 1, w/2, w - 1)
among them. They too stand after every older row, from streams of their own.

THE EXPECTATION, derived independently of the Lean model: `textbook` below is written from the SDM's Operation sections
(VPCMPB/VPCMPUB, VPCMPD/VPCMPUD, VPCMPQ/VPCMPUQ, VPCMPW/VPCMPUW: `CMP := SRC1[i+w-1:i] OP SRC2[i+w-1:i]` under the
predicate table, two's complement for the signed forms; VPCMPEQB/W/D/Q and VPCMPGTB/W/D/Q: `=` and signed `>`;
VPTESTMB/W/D/Q and VPTESTNMB/W/D/Q: `SRC1 BITWISE AND SRC2` nonzero or zero; VPMOVB2M/W2M/D2M/Q2M: `DEST[j] := SRC[i+w-1]`;
each `IF k2[j] OR *no writemask*` else 0). The model's own arithmetic (`cmpPredHolds`'s biased order) is never read. The
wrong models of D573 P3 must each disagree on named rows (`--refuse-wrong`).

THE BYTES have two origins: clang's assembly of each row's text (`--bytes` writes the BYTES block below, re-assembled by
the selftest, never typed); and, read off those bytes against the row, EVEX P2's `aaa` and `L'L`, the predicate's imm8,
the opcode (the SDM's, by width and signedness) and EVEX.W. clang refuses `vpcmpfalse*` and `vpcmptrue*`, so every
predicate row is written in the explicit-imm form; for the predicates clang does spell (eq lt le neq nlt nle) the selftest
assembles the alias and requires the same bytes, except signed eq: clang reads `vpcmpeq{b,w,d,q}` as the NAMED compare,
another opcode, whose bytes must differ from the imm-0 form's (D573 §4; objdump spells both `vpcmpeq*`).

THE FRAME is set BW's (`mk_evexk_rows.frame()`: set AT's six ZMM registers, the flags and the buffer, with k0-k7 seeded and
read back), so no frame is built here. The probe is `kcmp_probe.c`, whose rows carry the k SEEDS and the k WANTS apart
(set BW's rows write no k register, so its probe carries one array).

NOT READ: a fault (`vpmov*2m` under a write mask is #UD in the model, and clang will not assemble it); a broadcast
(`{1toN}`, Z2-4a's scope excludes it); the FP compares (MXCSR, Z2-4c).

Usage: mk_kcmp_rows.py [--plant | --plant-op | --summary | --refuse-wrong | --asm | --bytes | --anchors | --check |
                       --selftest]"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the buffer, q()
import mk_evexk_rows as BW  # noqa: E402  set BW: the k frame, the masks, the struct lines

REGS, REF, MID = AT.REGS, AT.REF, AT.MID
W = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
SZ = {8: "b", 16: "w", 32: "d", 64: "q"}
PRED = ("eq", "lt", "le", "false", "neq", "nlt", "nle", "true")  # imm8[2:0], SDM VPCMPB/VPCMPUB's table
ALIASED = (0, 1, 2, 4, 5, 6)  # the predicates clang spells in a mnemonic (it refuses `false` and `true`)
# SDM opcodes (map 0F3A): VPCMPB/VPCMPW 3F and VPCMPUB/VPCMPUW 3E; VPCMPD/VPCMPQ 1F and VPCMPUD/VPCMPUQ 1E; W1 at w and q.
OPC = {(8, False): 0x3F, (16, False): 0x3F, (8, True): 0x3E, (16, True): 0x3E,
       (32, False): 0x1F, (64, False): 0x1F, (32, True): 0x1E, (64, True): 0x1E}
M64 = (1 << 64) - 1
PAIRS = ((17, 19), (1, 2), (18, 3), (2, 17))  # (src1 = EVEX.vvvv, src2 = ModRM.rm), rotating per row


def mnemonic(fam, pred, u, w):
    """objdump's spelling, which the census joins on."""
    if fam in ("pcmp", "named"):
        p = PRED[pred] if fam == "pcmp" else pred
        return "vpcmp%s%s%s" % (p, "u" if u else "", SZ[w])
    if fam in ("ptestm", "ptestnm"):
        return "v%s%s" % (fam, SZ[w])
    return "vpmov%s2m" % SZ[w]


def ops():
    """(fn, fam, pred, u, w, len, dst, src1, src2 or None, write mask or 0, asm)."""
    plan = []
    for w in (8, 16, 32, 64):  # the whole predicate grid at .512: every vpcmp mnemonic the model spells has a row (§8)
        for u in (False, True):
            for p in range(8):
                plan.append(("pcmp", p, u, w, 512, False, False))
    for ln in (128, 256):
        for w in (8, 16, 32, 64):
            plan.append(("pcmp", 1, True, w, ln, False, False))
    for w in (8, 16, 32, 64):
        for p in ("eq", "gt"):
            plan.append(("named", p, False, w, 512, False, False))
    for ln in (128, 256):
        for p in ("eq", "gt"):
            plan.append(("named", p, False, 8, ln, False, False))
    for w in (8, 16, 32, 64):
        for fam in ("ptestm", "ptestnm"):
            plan.append((fam, None, False, w, 512, False, False))
    for w in (8, 16, 32, 64):
        for ln in (128, 256, 512):
            plan.append(("pmov2m", None, False, w, ln, False, False))
    # write-masked (HIGH); the last is the control whose write mask is also its destination
    plan += [("pcmp", 1, False, 8, 512, True, False), ("pcmp", 6, True, 16, 256, True, False),
             ("pcmp", 0, True, 32, 128, True, False), ("named", "eq", False, 64, 512, True, False),
             ("named", "gt", False, 8, 256, True, False), ("ptestm", None, False, 32, 512, True, False),
             ("ptestnm", None, False, 8, 128, True, False), ("named", "eq", False, 8, 512, "same", False)]
    # memory at (%rbx)
    plan += [("named", "eq", False, 8, 256, False, True), ("named", "eq", False, 8, 256, True, True),
             ("named", "gt", False, 32, 512, False, True), ("pcmp", 1, True, 8, 128, False, True),
             ("pcmp", 6, False, 64, 512, False, True), ("ptestm", None, False, 32, 512, False, True),
             ("ptestnm", None, False, 16, 256, True, True)]
    out = []
    for i, (fam, pred, u, w, ln, masked, mem) in enumerate(plan):
        t, reg = W[ln]
        dst = 1 + i % 7
        wm = dst if masked == "same" else (1 + (i + 3) % 7 if masked else 0)
        s1, s2 = PAIRS[i % len(PAIRS)]
        if mem:
            s2 = None
        mn = mnemonic(fam, pred, u, w)
        src2 = "(%rbx)" if mem else "%%%s%d" % (reg, s2)
        tail = "%%%s%d, %%k%d%s" % (reg, s1, dst, " {%%k%d}" % wm if wm else "")
        if fam == "pcmp":
            text = "vpcmp%s%s $%d, %s, %s" % ("u" if u else "", SZ[w], pred, src2, tail)
        elif fam == "pmov2m":
            text = "%s %%%s%d, %%k%d" % (mn, reg, s1, dst)
        else:
            text = "%s %s, %s" % (mn, src2, tail)
        fn = "c_%s_%s_%s_k%d_%d_%s_k%d" % ("i" if fam == "pcmp" else "n", mn, t, dst, s1, "m" if mem else s2, wm)
        out.append((fn, fam, pred, u, w, ln, dst, s1, s2, wm, text))
    return out


OPS = ops()
# the row --plant corrupts: derived from OPS, never typed.
PLANT_ROW = next(op[0] for op in OPS if op[1] == "pcmp" and op[2] == 1 and op[3] and op[5] == 256)


def elems(v, w, n):
    x = int.from_bytes(bytes(v), "little")
    return [(x >> (j * w)) & ((1 << w) - 1) for j in range(n)]


def put(v, w, j, e):
    x = int.from_bytes(bytes(v), "little")
    x = (x & ~(((1 << w) - 1) << (j * w))) | (e << (j * w))
    return x.to_bytes(64, "little")


def against(b, w, case, rnd):
    """An element for SRC1 against SRC2's element `b` (module docstring, THE ELEMENTS); None if `b` cannot take the case."""
    top, full = 1 << (w - 1), (1 << w) - 1
    if case == 0:
        return b
    if case == 1:
        lo = b & top
        return rnd.randrange(lo, b) if b > lo else None
    if case == 2:
        hi = (b & top) | (top - 1)
        return rnd.randrange(b + 1, hi + 1) if b < hi else None
    if case in (3, 4):
        return (~b & top) | rnd.getrandbits(w - 1)
    return rnd.getrandbits(w) & ~b & full


def sx(x, w):
    return x - (1 << w) if x >> (w - 1) else x


def textbook(op, seeds, kseed, defect=None):
    """The destination's 64 bits, from the SDM's Operation sections (module docstring). `defect` names a wrong model."""
    _fn, fam, pred, u, w, ln, dst, s1, s2, wm, _t = op
    n = ln // w
    a = elems(seeds[s1], w, n)
    b = elems(REF[MID:MID + ln // 8] if s2 is None else seeds[s2], w, n)
    k2 = kseed[wm] if wm else M64
    if defect == "w2-mask-ignored":
        k2 = M64
    if defect == "w1-sign-swapped":
        u = not u
    low = (1 << w // 2) - 1
    part = {"w11-low-half": low, "w12-high-half": low << w // 2}.get(defect, (1 << w) - 1)

    def cut(x):
        return x & part
    res = (kseed[dst] & ~((1 << n) - 1) & M64) if defect == "w3-high-kept" else 0
    for j in range(n):
        if not (k2 >> j) & 1:
            continue  # ELSE DEST[j] := 0 (zeroing-masking only)
        if fam == "pcmp":
            p = (pred + 1) % 8 if defect == "w5-imm-off" else pred
            x, y = (a[j], b[j]) if u else (sx(a[j], w), sx(b[j], w))
            if pred in (0, 4):
                x, y = cut(x), cut(y)
            lt, le = x < y - (defect == "w6-lt-one-lower"), x <= y + (defect == "w7-le-one-higher")
            cmp = {0: x == y, 1: lt, 2: le, 3: False, 4: x != y, 5: not lt, 6: not le, 7: True}[p]
        elif fam == "named":
            x, y = (a[j], b[j]) if u else (sx(a[j], w), sx(b[j], w))
            cmp = cut(x) == cut(y) if pred == "eq" else x > y + (defect == "w8-gt-one-higher")
        elif fam == "ptestm" or (fam == "ptestnm" and defect == "w4-testnm-as-testm"):
            cmp = cut(a[j] & b[j]) != 0
        elif fam == "ptestnm":
            cmp = cut(a[j] & b[j]) == 0
        else:
            top = 1 << (w - 1)
            cmp = a[j] > top if defect == "w9-top-one-higher" else a[j] >= top - (defect == "w10-top-one-lower")
        if cmp:
            res |= 1 << j
    return res


WRONG = [
    ("(w1) signed and unsigned swapped", "w1-sign-swapped"),
    ("(w2) the write mask ignored", "w2-mask-ignored"),
    ("(w3) the destination's bits at and above len/w kept", "w3-high-kept"),
    ("(w4) VPTESTNM read as VPTESTM", "w4-testnm-as-testm"),
    ("(w5) imm8 read one off (lt as le)", "w5-imm-off"),
    ("(w6) lt and nlt with the limit one lower (x < y - 1)", "w6-lt-one-lower"),
    ("(w7) le and nle with the limit one higher (x <= y + 1)", "w7-le-one-higher"),
    ("(w8) gt with the limit one higher (x > y + 1)", "w8-gt-one-higher"),
    ("(w9) vpmov*2m with the limit one higher (80..0 taken as clear)", "w9-top-one-higher"),
    ("(w10) vpmov*2m with the limit one lower (7F..F taken as set)", "w10-top-one-lower"),
    ("(w11) eq, neq and the tests read the low half of an element alone", "w11-low-half"),
    ("(w12) eq, neq and the tests read the high half of an element alone", "w12-high-half"),
]

ROWS = []
NEAR = [op for op in OPS if op[5] == 512 and not op[9] and op[8] is not None
        and (op[1] == "pcmp" and op[2] in (1, 2, 5, 6) or op[1] == "named" and op[2] == "gt")]
NEAR_TOP = [op for op in OPS if op[1] == "pmov2m" and op[5] == 512]
HALF = [op for op in OPS if op[5] == 512 and not op[9] and op[8] is not None and op[4] > 8
        and (op[1] == "pcmp" and op[2] in (0, 4) or op[1] == "named" and op[2] == "eq" or op[1] in ("ptestm", "ptestnm"))]


def near(op):
    """D686's row of one function: elements one apart, on both sides, in both orders (module docstring, THE NEAR ROWS)."""
    fn, _fam, _pred, _u, w, ln, dst, s1, s2, _wm, _t = op
    rnd = random.Random("near_" + fn)
    seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
    top, full = 1 << (w - 1), (1 << w) - 1
    edge = {3: (top, top - 1), 4: (top - 1, top), 5: (0, full), 6: (full, 0)}
    for j in range(ln // w):
        y = rnd.choice((0, top)) + rnd.randrange(1, top - 1)        # y - 1, y and y + 1 have one sign
        x, y = edge.get(j % 8) or (y + {0: 1, 1: -1, 2: 0, 7: 1}[j % 8], y)
        seeds[s1], seeds[s2] = put(seeds[s1], w, j, x), put(seeds[s2], w, j, y)
    kseed = [rnd.getrandbits(64) for _ in range(8)]
    kseed[dst] = M64
    want = list(kseed)
    want[dst] = textbook(op, seeds, kseed)
    return (fn + "_near", op, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0, want)


def near_top(op):
    """D709's row of one VPMOV*2M: each element 80..0 or 7F..F, the two that stand beside the sign bit's limit (D708, site 431)."""
    fn, _fam, _pred, _u, w, ln, dst, s1, _s2, _wm, _t = op
    rnd = random.Random("near_" + fn)
    seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
    n, top, t = ln // w, 1 << (w - 1), 0
    while t in (0, (1 << n) - 1):
        t = rnd.getrandbits(n)
    for j in range(n):
        seeds[s1] = put(seeds[s1], w, j, top if t >> j & 1 else top - 1)
    kseed = [rnd.getrandbits(64) for _ in range(8)]
    kseed[dst] = M64
    want = list(kseed)
    want[dst] = textbook(op, seeds, kseed)
    return (fn + "_near", op, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0, want)


def half(op):
    """D748's row of one function: each lane's two elements differ, or have a common bit, in one bit of one half or in none."""
    fn, fam, _pred, _u, w, ln, dst, s1, s2, _wm, _t = op
    rnd = random.Random("half_" + fn)
    seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
    h, at = w // 2, [0, 0]
    bits = [[0, h - 1] + rnd.sample(range(1, h - 1), h - 2), [h, w - 1] + rnd.sample(range(h + 1, w - 1), h - 2)]
    for j in range(ln // w):
        x = rnd.getrandbits(w)
        if j % 4 == 0:
            one = 0
        else:
            side = j % 8 in (2, 6, 7)                    # lanes 1, 3, 5 the low half and 2, 6, 7 the high half, of each eight
            i = bits[side][at[side] % h]
            at[side] += 1
            one = 1 << i
            x = x & ~one | (one if fam[:5] == "ptest" or at[side] % 2 else 0)  # a compare: the bit stands in x and in y by turns
        y = x ^ one if fam[:5] != "ptest" else ~x & ((1 << w) - 1) | one
        seeds[s1], seeds[s2] = put(seeds[s1], w, j, x), put(seeds[s2], w, j, y)
    kseed = [rnd.getrandbits(64) for _ in range(8)]
    kseed[dst] = M64
    want = list(kseed)
    want[dst] = textbook(op, seeds, kseed)
    return (fn + "_half", op, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0, want)


def build():
    """(name, op, seeds, kseed, flags, want k registers)."""
    ROWS.clear()
    rnd = random.Random(5731)
    for i, op in enumerate(OPS):
        _fn, fam, _pred, _u, w, ln, dst, s1, s2, wm, _t = op
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
        n = ln // w
        if fam == "pmov2m":
            for j in range(n):  # element 0's top bit set and element 1's clear (both occur at n = 2), the rest irregular
                t = 1 if j == 0 else 0 if j == 1 else (0x5E3C_A96B_1D47_0F92 >> ((j + i) % 64)) & 1
                seeds[s1] = put(seeds[s1], w, j, rnd.getrandbits(w - 1) | (t << (w - 1)))
        else:
            b = elems(REF[MID:MID + ln // 8] if s2 is None else seeds[s2], w, n)
            for j in range(n):
                e = against(b[j], w, (j + i) % 6, rnd)
                seeds[s1] = put(seeds[s1], w, j, rnd.getrandbits(w) if e is None else e)
        kseed = [rnd.getrandbits(64) for _ in range(8)]
        if wm:
            kseed[wm] = BW.masks(ln, w)[1][1]
        if dst != wm:
            kseed[dst] = M64
        f = 0x8d5 if rnd.getrandbits(1) else 0
        want = list(kseed)
        want[dst] = textbook(op, seeds, kseed)
        ROWS.append((op[0], op, seeds, kseed, f, want))
    ROWS.extend(near(op) for op in NEAR)
    ROWS.extend(near_top(op) for op in NEAR_TOP)
    ROWS.extend(half(op) for op in HALF)


def disagreements(defect):
    return [name for name, op, seeds, kseed, _f, want in ROWS if textbook(op, seeds, kseed, defect) != want[op[6]]]


def asm():
    out = ["/* hwprobe/kcmp_ops.S — D573 set BX: integer results into a mask in set BW's frame (set AT's with k0-k7 seeded",
           "   and read back; kcmp_probe.c). GENERATED by `mk_kcmp_rows.py --asm`; its selftest refuses a committed copy that",
           "   differs, and the probe refuses the run unless each function's bytes are the ones declared here. */",
           "", BW.frame()]
    for op in OPS:
        bs = BYTES[op[0]]
        out += ["FN(%s)" % op[0], "        PRE", "AT(%s_at)" % op[0],
                "        %-44s/* %s */" % (op[10], " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def structs():
    """set BW's `kzio`, `kzfn` and `kzop` lines (the frame cannot drift), and this set's row with seeds and wants apart."""
    bw = BW.structs()
    io = bw[:bw.index("typedef void (*kzfn)(struct kzio *, unsigned char *);") + 1]
    op = [x for x in bw if x.startswith("struct kzop ")]
    return io + ["struct kcrow { const char *name; kzfn fn; const unsigned char *at; unsigned f, d;",
                 "  uint64_t z[48], k[8], kw[8]; };"] + op


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_kcmp_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on), "#include <stdint.h>"] + structs()
    for op in OPS:
        out.append("void %s(struct kzio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct kcrow KCROWS[] = {")
    for name, op, seeds, kseed, f, want in ROWS:
        kw = list(want)
        if plant and name == PLANT_ROW:
            kw[op[6]] ^= 1
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, 0x%03x, %d, {%s}, {%s}, {%s}},'
                   % (name, op[0], op[0], f, op[6], AT.q(z), ", ".join("0x%016xULL" % x for x in kseed),
                      ", ".join("0x%016xULL" % x for x in kw)))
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


def alias_text(op):
    """The same row spelled with clang's predicate alias (`vpcmpltub …`), for the predicates it spells; else None."""
    _fn, fam, pred, u, w, ln, dst, s1, s2, wm, text = op
    if fam != "pcmp" or pred not in ALIASED or (pred == 0 and not u):
        return None  # clang reads `vpcmpeq{b,w,d,q}` as the NAMED compare (opcode 74/75/76, 0F38 29), not imm 0
    return text.replace("vpcmp%s%s $%d, " % ("u" if u else "", SZ[w], pred), mnemonic(fam, pred, u, w) + " ", 1)


def imm0_text(op):
    """A named eq row spelled as the imm-0 predicate form (another opcode, D573 §4)."""
    return op[10].replace("vpcmpeq%s " % SZ[op[4]], "vpcmp%s $0, " % SZ[op[4]], 1)


# clang's encoding of every row's text, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "c_i_vpcmpeqb_z_k1_17_19_k0": "62b375403fcb00",
    "c_i_vpcmpltb_z_k2_1_2_k0": "62f375483fd201",
    "c_i_vpcmpleb_z_k3_18_3_k0": "62f36d403fdb02",
    "c_i_vpcmpfalseb_z_k4_2_17_k0": "62b36d483fe103",
    "c_i_vpcmpneqb_z_k5_17_19_k0": "62b375403feb04",
    "c_i_vpcmpnltb_z_k6_1_2_k0": "62f375483ff205",
    "c_i_vpcmpnleb_z_k7_18_3_k0": "62f36d403ffb06",
    "c_i_vpcmptrueb_z_k1_2_17_k0": "62b36d483fc907",
    "c_i_vpcmpequb_z_k2_17_19_k0": "62b375403ed300",
    "c_i_vpcmpltub_z_k3_1_2_k0": "62f375483eda01",
    "c_i_vpcmpleub_z_k4_18_3_k0": "62f36d403ee302",
    "c_i_vpcmpfalseub_z_k5_2_17_k0": "62b36d483ee903",
    "c_i_vpcmpnequb_z_k6_17_19_k0": "62b375403ef304",
    "c_i_vpcmpnltub_z_k7_1_2_k0": "62f375483efa05",
    "c_i_vpcmpnleub_z_k1_18_3_k0": "62f36d403ecb06",
    "c_i_vpcmptrueub_z_k2_2_17_k0": "62b36d483ed107",
    "c_i_vpcmpeqw_z_k3_17_19_k0": "62b3f5403fdb00",
    "c_i_vpcmpltw_z_k4_1_2_k0": "62f3f5483fe201",
    "c_i_vpcmplew_z_k5_18_3_k0": "62f3ed403feb02",
    "c_i_vpcmpfalsew_z_k6_2_17_k0": "62b3ed483ff103",
    "c_i_vpcmpneqw_z_k7_17_19_k0": "62b3f5403ffb04",
    "c_i_vpcmpnltw_z_k1_1_2_k0": "62f3f5483fca05",
    "c_i_vpcmpnlew_z_k2_18_3_k0": "62f3ed403fd306",
    "c_i_vpcmptruew_z_k3_2_17_k0": "62b3ed483fd907",
    "c_i_vpcmpequw_z_k4_17_19_k0": "62b3f5403ee300",
    "c_i_vpcmpltuw_z_k5_1_2_k0": "62f3f5483eea01",
    "c_i_vpcmpleuw_z_k6_18_3_k0": "62f3ed403ef302",
    "c_i_vpcmpfalseuw_z_k7_2_17_k0": "62b3ed483ef903",
    "c_i_vpcmpnequw_z_k1_17_19_k0": "62b3f5403ecb04",
    "c_i_vpcmpnltuw_z_k2_1_2_k0": "62f3f5483ed205",
    "c_i_vpcmpnleuw_z_k3_18_3_k0": "62f3ed403edb06",
    "c_i_vpcmptrueuw_z_k4_2_17_k0": "62b3ed483ee107",
    "c_i_vpcmpeqd_z_k5_17_19_k0": "62b375401feb00",
    "c_i_vpcmpltd_z_k6_1_2_k0": "62f375481ff201",
    "c_i_vpcmpled_z_k7_18_3_k0": "62f36d401ffb02",
    "c_i_vpcmpfalsed_z_k1_2_17_k0": "62b36d481fc903",
    "c_i_vpcmpneqd_z_k2_17_19_k0": "62b375401fd304",
    "c_i_vpcmpnltd_z_k3_1_2_k0": "62f375481fda05",
    "c_i_vpcmpnled_z_k4_18_3_k0": "62f36d401fe306",
    "c_i_vpcmptrued_z_k5_2_17_k0": "62b36d481fe907",
    "c_i_vpcmpequd_z_k6_17_19_k0": "62b375401ef300",
    "c_i_vpcmpltud_z_k7_1_2_k0": "62f375481efa01",
    "c_i_vpcmpleud_z_k1_18_3_k0": "62f36d401ecb02",
    "c_i_vpcmpfalseud_z_k2_2_17_k0": "62b36d481ed103",
    "c_i_vpcmpnequd_z_k3_17_19_k0": "62b375401edb04",
    "c_i_vpcmpnltud_z_k4_1_2_k0": "62f375481ee205",
    "c_i_vpcmpnleud_z_k5_18_3_k0": "62f36d401eeb06",
    "c_i_vpcmptrueud_z_k6_2_17_k0": "62b36d481ef107",
    "c_i_vpcmpeqq_z_k7_17_19_k0": "62b3f5401ffb00",
    "c_i_vpcmpltq_z_k1_1_2_k0": "62f3f5481fca01",
    "c_i_vpcmpleq_z_k2_18_3_k0": "62f3ed401fd302",
    "c_i_vpcmpfalseq_z_k3_2_17_k0": "62b3ed481fd903",
    "c_i_vpcmpneqq_z_k4_17_19_k0": "62b3f5401fe304",
    "c_i_vpcmpnltq_z_k5_1_2_k0": "62f3f5481fea05",
    "c_i_vpcmpnleq_z_k6_18_3_k0": "62f3ed401ff306",
    "c_i_vpcmptrueq_z_k7_2_17_k0": "62b3ed481ff907",
    "c_i_vpcmpequq_z_k1_17_19_k0": "62b3f5401ecb00",
    "c_i_vpcmpltuq_z_k2_1_2_k0": "62f3f5481ed201",
    "c_i_vpcmpleuq_z_k3_18_3_k0": "62f3ed401edb02",
    "c_i_vpcmpfalseuq_z_k4_2_17_k0": "62b3ed481ee103",
    "c_i_vpcmpnequq_z_k5_17_19_k0": "62b3f5401eeb04",
    "c_i_vpcmpnltuq_z_k6_1_2_k0": "62f3f5481ef205",
    "c_i_vpcmpnleuq_z_k7_18_3_k0": "62f3ed401efb06",
    "c_i_vpcmptrueuq_z_k1_2_17_k0": "62b3ed481ec907",
    "c_i_vpcmpltub_x_k2_17_19_k0": "62b375003ed301",
    "c_i_vpcmpltuw_x_k3_1_2_k0": "62f3f5083eda01",
    "c_i_vpcmpltud_x_k4_18_3_k0": "62f36d001ee301",
    "c_i_vpcmpltuq_x_k5_2_17_k0": "62b3ed081ee901",
    "c_i_vpcmpltub_y_k6_17_19_k0": "62b375203ef301",
    "c_i_vpcmpltuw_y_k7_1_2_k0": "62f3f5283efa01",
    "c_i_vpcmpltud_y_k1_18_3_k0": "62f36d201ecb01",
    "c_i_vpcmpltuq_y_k2_2_17_k0": "62b3ed281ed101",
    "c_n_vpcmpeqb_z_k3_17_19_k0": "62b1754074db",
    "c_n_vpcmpgtb_z_k4_1_2_k0": "62f1754864e2",
    "c_n_vpcmpeqw_z_k5_18_3_k0": "62f16d4075eb",
    "c_n_vpcmpgtw_z_k6_2_17_k0": "62b16d4865f1",
    "c_n_vpcmpeqd_z_k7_17_19_k0": "62b1754076fb",
    "c_n_vpcmpgtd_z_k1_1_2_k0": "62f1754866ca",
    "c_n_vpcmpeqq_z_k2_18_3_k0": "62f2ed4029d3",
    "c_n_vpcmpgtq_z_k3_2_17_k0": "62b2ed4837d9",
    "c_n_vpcmpeqb_x_k4_17_19_k0": "62b1750074e3",
    "c_n_vpcmpgtb_x_k5_1_2_k0": "62f1750864ea",
    "c_n_vpcmpeqb_y_k6_18_3_k0": "62f16d2074f3",
    "c_n_vpcmpgtb_y_k7_2_17_k0": "62b16d2864f9",
    "c_n_vptestmb_z_k1_17_19_k0": "62b2754026cb",
    "c_n_vptestnmb_z_k2_1_2_k0": "62f2764826d2",
    "c_n_vptestmw_z_k3_18_3_k0": "62f2ed4026db",
    "c_n_vptestnmw_z_k4_2_17_k0": "62b2ee4826e1",
    "c_n_vptestmd_z_k5_17_19_k0": "62b2754027eb",
    "c_n_vptestnmd_z_k6_1_2_k0": "62f2764827f2",
    "c_n_vptestmq_z_k7_18_3_k0": "62f2ed4027fb",
    "c_n_vptestnmq_z_k1_2_17_k0": "62b2ee4827c9",
    "c_n_vpmovb2m_x_k2_17_19_k0": "62b27e0829d1",
    "c_n_vpmovb2m_y_k3_1_2_k0": "62f27e2829d9",
    "c_n_vpmovb2m_z_k4_18_3_k0": "62b27e4829e2",
    "c_n_vpmovw2m_x_k5_2_17_k0": "62f2fe0829ea",
    "c_n_vpmovw2m_y_k6_17_19_k0": "62b2fe2829f1",
    "c_n_vpmovw2m_z_k7_1_2_k0": "62f2fe4829f9",
    "c_n_vpmovd2m_x_k1_18_3_k0": "62b27e0839ca",
    "c_n_vpmovd2m_y_k2_2_17_k0": "62f27e2839d2",
    "c_n_vpmovd2m_z_k3_17_19_k0": "62b27e4839d9",
    "c_n_vpmovq2m_x_k4_1_2_k0": "62f2fe0839e1",
    "c_n_vpmovq2m_y_k5_18_3_k0": "62b2fe2839ea",
    "c_n_vpmovq2m_z_k6_2_17_k0": "62f2fe4839f2",
    "c_i_vpcmpltb_z_k7_17_19_k3": "62b375433ffb01",
    "c_i_vpcmpnleuw_y_k1_1_2_k4": "62f3f52c3eca06",
    "c_i_vpcmpequd_x_k2_18_3_k5": "62f36d051ed300",
    "c_n_vpcmpeqq_z_k3_2_17_k6": "62b2ed4e29d9",
    "c_n_vpcmpgtb_y_k4_17_19_k7": "62b1752764e3",
    "c_n_vptestmd_z_k5_1_2_k1": "62f2754927ea",
    "c_n_vptestnmb_x_k6_18_3_k2": "62f26e0226f3",
    "c_n_vpcmpeqb_z_k7_2_17_k7": "62b16d4f74f9",
    "c_n_vpcmpeqb_y_k1_17_m_k0": "62f17520740b",
    "c_n_vpcmpeqb_y_k2_1_m_k5": "62f1752d7413",
    "c_n_vpcmpgtd_z_k3_18_m_k0": "62f16d40661b",
    "c_i_vpcmpltub_x_k4_2_m_k0": "62f36d083e2301",
    "c_i_vpcmpnleq_z_k5_17_m_k0": "62f3f5401f2b06",
    "c_n_vptestmd_z_k6_1_m_k0": "62f275482733",
    "c_n_vptestnmw_y_k7_18_m_k3": "62f2ee23263b",
}


BEGIN = "-- ⟦D573 SET-BX PINS BEGIN — GENERATED by hwprobe/mk_kcmp_rows.py --anchors; change it and regenerate⟧"
END = "-- ⟦D573 SET-BX PINS END⟧"
ANCHORS = os.path.join(os.path.dirname(HERE), "Tests", "AnchorsKcmp.lean")
TY = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["BitVec 512", "BitVec 64"])
LPRED = {"eq": "eq", "lt": "lt", "le": "le", "false": "fls", "neq": "neq", "nlt": "nlt", "nle": "nle", "true": "tru",
         "gt": "gt"}


def kcmp_term(op):
    """The `KCmp` term of a row, as `X86/Syntax.lean` spells its constructors."""
    import mk_evexa_anchors as AA
    _fn, fam, pred, u, w, ln, dst, s1, s2, _wm, _t = op
    l, sz, d = AA.LEN[ln], SZ[w], ".k%d" % dst
    src2 = AA.EA if s2 is None else "(%s)" % AA.ZREG[s2]
    m = "m" if s2 is None else ""
    if fam in ("pcmp", "named"):
        p = LPRED[PRED[pred] if fam == "pcmp" else pred]
        return ".pcmp%s .%s %s .%s %s %s (%s) %s" % (m, p, "true" if u else "false", sz, l, d, AA.ZREG[s1], src2)
    if fam in ("ptestm", "ptestnm"):
        return ".ptestm%s %s .%s %s %s (%s) %s" % (m, "true" if fam == "ptestnm" else "false", sz, l, d, AA.ZREG[s1], src2)
    return ".pmov2m .%s %s %s (%s)" % (sz, l, d, AA.ZREG[s1])


def anchors_block():
    """One theorem per row: the model's `step` on `Op.kcmp` from set AT's pre-state with k0-k7 written into `kmask` by
    their own field names (never `KMasks.set`), judged by `kcAgrees` (Tests/AnchorsKcmp.lean): no vector register, flag
    or buffer byte moves, RIP advances, and the k registers are the seeds with the destination's want written over."""
    import mk_evexa_anchors as AA
    lines = [BEGIN]
    for name, op, seeds, kseed, f, want in ROWS:
        _fn, fam, pred, u, w, ln, dst, s1, s2, wm, text = op
        n = len(BYTES[_fn]) // 2
        regs = ", ".join(AA.hx(seeds[r]) for r in REGS)
        ks = ", ".join("0x%016x" % x for x in kseed)
        lines += ["", "set_option maxRecDepth 8000 in", "theorem d573_%s_pin :" % name[2:],
                  "  ([  -- hwprobe's %s · %s · x86isa refuses it" % (name, text),
                  "    (%s, 0x%03x, %s, %s, 0x%016x)" % (regs, f, ks, AA.hx(REF[MID:MID + ln // 8]), want[dst]),
                  "  ] : List (%s)).all" % TY,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, mi, w) =>",
                  "      let s : Cpu := { emPre z1 z2 z3 z17 z18 z19 f 0 %s mi with" % AA.LEN[ln],
                  "        kmask := { k0 := k0, k1 := k1, k2 := k2, k3 := k3, k4 := k4, k5 := k5, k6 := k6, k7 := k7 } }",
                  "      let t := step ⟨.kcmp .k%d (%s), %d⟩ s" % (wm, kcmp_term(op), n),
                  "      kcAgrees t s %d { s.kmask with k%d := w }) = true := by decide" % (n, dst)]
    return lines + ["", END]


def anchors_check():
    """(ok, message): the committed block equals --anchors' output byte for byte."""
    if not os.path.exists(ANCHORS):
        return False, "Tests/AnchorsKcmp.lean is absent"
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
    return ("rows %d functions %d plant %s plant-op %s\n" % (len(ROWS), len(OPS), PLANT_ROW, OPS[0][0])
            + "set BX: %d rows (%s), %d of them near and half rows on functions that have a row already; %d write-masked, %d with a memory source"
            % (len(ROWS), ", ".join("%s %d" % kv for kv in n.items()), len(NEAR) + len(NEAR_TOP) + len(HALF), sum(1 for op in OPS if op[9]),
               sum(1 for op in OPS if op[8] is None)))


def relations(op, seeds):
    """The relations SRC1[j] holds to SRC2[j] over the row's len/w elements."""
    _fn, fam, _p, _u, w, ln, _d, s1, s2, _wm, _t = op
    n = ln // w
    a = elems(seeds[s1], w, n)
    b = elems(REF[MID:MID + ln // 8] if s2 is None else seeds[s2], w, n)
    out = set()
    for x, y in zip(a, b):
        sa, sb = sx(x, w), sx(y, w)
        if x == y:
            out.add("eq")
        elif (x < y) == (sa < sb):
            out.add("lt" if x < y else "gt")
        else:
            out.add("split")
        out.add("and0" if x & y == 0 else "and1")
        out.add("top1" if x >> (w - 1) else "top0")
    return out


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and cond

    build()
    arm(len(OPS) == 119 and [r[0] for r in ROWS[:119]] == [op[0] for op in OPS] and len(ROWS) == len({r[0] for r in ROWS}) == 119 + 36 + 4 + 21,
        "119 rows, one function each, then 36 near rows on 36 of them, 4 on the vpmov*2m and 21 half rows, names distinct (%d)" % len(ROWS))
    hr = {op[0] + "_half" for op in HALF}
    arm(len(hr) == 21 and {(op[1], op[2], op[3], op[4]) for op in HALF} == {(f, p, u, w) for w in (16, 32, 64) for f, p, u in (
        ("pcmp", 0, False), ("pcmp", 0, True), ("pcmp", 4, False), ("pcmp", 4, True), ("named", "eq", False), ("ptestm", None, False), ("ptestnm", None, False))},
        "a half row for eq and neq in both orders, the named eq and both tests, on words, doublewords and quadwords (D748)")
    for d in ("w11-low-half", "w12-high-half"):
        old = [x for x in disagreements(d) if x not in hr]
        arm(hr <= set(disagreements(d)), "%s is refused by all 21 half rows; of the 159 older rows, by %d" % (d, len(old)))
    odd = []
    for name, op, sd, _ks, _f, _w in ROWS:
        if name in hr:
            w = op[4]
            e = [x & y if op[1][:5] == "ptest" else x ^ y for x, y in zip(elems(sd[op[7]], w, 512 // w), elems(sd[op[8]], w, 512 // w))]
            on = {x.bit_length() - 1 for x in e if x}
            if any(x & (x - 1) for x in e) or not {0, w // 2 - 1, w // 2, w - 1} <= on or e.count(0) != 512 // w // 4:
                odd.append(name)
    arm(not odd, "in each lane of a half row at most one bit decides, a quarter of the lanes has none, and the ends of both halves are asked %s" % odd[:3])
    for d in ("w9-top-one-higher", "w10-top-one-lower"):
        arm(disagreements(d) == [op[0] + "_near" for op in NEAR_TOP], "%s is refused by the four near rows of vpmov*2m and by no other (D709)" % d)
    lim = {(d, op[1], op[2], op[3], op[4]) for d in ("w6-lt-one-lower", "w7-le-one-higher", "w8-gt-one-higher") for _n, op, sd, ks, _f, wt in ROWS
           if textbook(op, sd, ks, d) != wt[op[6]]}
    need = {(d, "pcmp", p, u, w) for d, ps in (("w6-lt-one-lower", (1, 5)), ("w7-le-one-higher", (2, 6))) for p in ps for u in (False, True) for w in SZ} | {
        ("w8-gt-one-higher", "named", "gt", False, w) for w in SZ}
    arm(need <= lim and len(need) == 36, "each ordered predicate's limit moved by one is refused at each width, signed and unsigned (%d of %d)" % (len(need & lim), len(need)))
    arm(sorted(BYTES) == sorted(op[0] for op in OPS), "BYTES has exactly one entry per function")
    eb = {op[0]: bytearray.fromhex(BYTES.get(op[0], "00" * 8)) for op in OPS}
    arm(all(eb[op[0]][0] == 0x62 for op in OPS), "every row's bytes are an EVEX encoding (0x62)")
    arm(all(eb[op[0]][3] & 7 == op[9] and not eb[op[0]][3] & 0x80 for op in OPS),
        "every row's EVEX P2 names its own write mask in aaa (0 = unmasked), and z is clear (a k destination takes none)")
    arm(all((eb[op[0]][3] >> 5) & 3 == {128: 0, 256: 1, 512: 2}[op[5]] for op in OPS), "every row's P2 L'L is its length")
    pc = [op for op in OPS if op[1] == "pcmp"]
    arm(all(eb[op[0]][4] == OPC[(op[4], op[3])] and eb[op[0]][-1] == op[2]
            and bool(eb[op[0]][2] & 0x80) == (op[4] in (16, 64)) for op in pc),
        "every vpcmp row: its SDM opcode (3F/3E at b and w, 1F/1E at d and q, signed/unsigned), imm8 its predicate,"
        " EVEX.W set exactly at words and quadwords (%d rows)" % len(pc))
    want_mn = ({"vpcmp%s%s%s" % (p, u, z) for p in PRED for u in ("", "u") for z in SZ.values()}
               | {"vpcmpgt%s" % z for z in SZ.values()} | {"vptest%sm%s" % (n, z) for n in ("", "n") for z in SZ.values()}
               | {"vpmov%s2m" % z for z in SZ.values()})
    have_mn = {mnemonic(op[1], op[2], op[3], op[4]) for op in OPS}
    arm(want_mn == have_mn and len(want_mn) == 80,
        "every mnemonic of the SDM's tables (8 predicates x signed/unsigned x 4 widths, the named gt, the tests, the four"
        " vpmov*2m: %d) has a row, and no row has another (%d; missing %s)" % (len(want_mn), len(have_mn),
                                                                          sorted(want_mn - have_mn)[:4]))
    arm({op[6] for op in OPS} == set(range(1, 8)) and {op[9] for op in OPS if op[9]} == set(range(1, 8)),
        "the destinations and the write masks each use every register k1-k7")
    arm(all(r[3][r[1][6]] == M64 for r in ROWS if r[1][6] != r[1][9]),
        "every destination is seeded with all 64 bits set (but the one row whose write mask is its destination)")
    same = [r for r in ROWS if r[1][9] and r[1][6] == r[1][9]]
    arm(len(same) == 1, "one row's write mask is its destination (a control: the mask is read before the write)")
    arm(all(r[3][r[1][9]] == BW.masks(r[1][5], r[1][4])[1][1] for r in ROWS if r[1][9]),
        "every write mask is HIGH at its len/w (bits at and above it set, which no write may keep)")
    arm(all(r[5][r[1][6]] >> (r[1][5] // r[1][4]) == 0 for r in ROWS),
        "every want writes zero at and above len/w (SDM DEST[MAX_KL-1:KL] := 0)")
    arm(all(r[5][k] == r[3][k] for r in ROWS for k in range(8) if k != r[1][6]),
        "every want leaves the seven other k registers as seeded")
    cm = [r for r in ROWS if r[1][1] in ("pcmp", "named") and r[1][5] // r[1][4] >= 6]
    arm(all({"eq", "lt", "gt", "split"} <= relations(r[1], r[2]) for r in cm),
        "every compare row of 6 or more elements holds an equal pair, a less and a greater pair under both orders, and a"
        " pair whose signed and unsigned orders disagree (%d rows)" % len(cm))
    ts = [r for r in ROWS if r[1][1] in ("ptestm", "ptestnm")]
    arm(all({"and0", "and1"} <= relations(r[1], r[2]) for r in ts),
        "every test row holds a pair with a common bit and a pair with none (%d rows)" % len(ts))
    pm = [r for r in ROWS if r[1][1] == "pmov2m"]
    arm(len(pm) == 16 and all({"top0", "top1"} <= relations(r[1], r[2]) for r in pm),
        "every vpmov*2m row (12, and 4 near rows) holds an element with its top bit set and one with it clear")
    arm(all(r[5][r[1][6]] not in (0, (1 << (r[1][5] // r[1][4])) - 1) for r in ROWS if r[1][2] not in (3, 7)),
        "no row's want is all zeros or all ones below len/w, but `false` and `true` (so a constant model fails)")
    for label, defect in WRONG:
        dis = disagreements(defect)
        arm(len(dis) > 0, "%s: refused on %d row(s), e.g. %s" % (label, len(dis), dis[0] if dis else "NONE"))
    try:
        import oracle_availability as OA
        al = [op for op in OPS if alias_text(op)]
        nm = [op for op in OPS if op[1] == "named" and op[2] == "eq"]
        got = OA.encode_forms([op[10] for op in OPS] + [alias_text(op) for op in al] + [imm0_text(op) for op in nm])
        arm(all(got[op[10]] == BYTES[op[0]] for op in OPS), "clang re-assembles every row's text to its BYTES entry")
        arm(len(al) > 0 and all(got[alias_text(op)] == BYTES[op[0]] for op in al),
            "clang's predicate alias assembles to the explicit-imm row's bytes, for all %d rows it spells" % len(al))
        arm(len(nm) > 0 and all(got[imm0_text(op)] != BYTES[op[0]] and got[imm0_text(op)][:2] == "62" for op in nm),
            "the named eq's bytes differ from the imm-0 form's, which clang also encodes (%d rows)" % len(nm))
    except Exception as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % e)
    h0, hp = header().split("\n")[1:], header(plant=True).split("\n")[1:]  # line 0 names the flag; the rows follow
    diff = [x for x, y in zip(h0, hp) if x != y]
    arm(len(h0) == len(hp) and len(diff) == 1 and PLANT_ROW in diff[0],
        "--plant changes exactly one row's line below the banner, %s's (%d changed)" % (PLANT_ROW, len(diff)))
    hq = header(plant_op=True).split("\n")[1:]
    dq = [x for x, y in zip(h0, hq) if x != y]
    arm(len(dq) == 1 and OPS[0][0] in dq[0] and "KCROWS" not in dq[0],
        "--plant-op changes exactly one declared-bytes line, %s's" % OPS[0][0])
    try:
        import demand_census as DC
        tab = DC.evex_attr_order("kcmpTable", "D573")
        arm(len(tab) == len(set(tab)) == 80 and set(tab) == have_mn,
            "X86/Coverage.lean's kcmpTable, read by the census's own reader, is exactly these rows' 80 mnemonics (%d rows)"
            % len(tab))
    except SystemExit as e:
        arm(False, "the census's reader refused kcmpTable (%s)" % e)
    st = structs()
    arm(st[0] == "struct kzio {" and any(x.startswith("struct kzop ") for x in st) and len(st) == 10,
        "the header carries set BW's kzio, kzfn and kzop lines and this set's kcrow (%d lines)" % len(st))
    sp = os.path.join(HERE, "kcmp_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n",
        "the committed hwprobe/kcmp_ops.S is `--asm`'s output, byte for byte")
    print("mk_kcmp_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-op", "--summary", "--refuse-wrong", "--asm", "--bytes", "--selftest", "--anchors", "--check"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_kcmp_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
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
        print("mk_kcmp_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--asm" in a:
        print(asm())
        return 0
    sys.stdout.write(header(plant="--plant" in a, plant_op="--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
