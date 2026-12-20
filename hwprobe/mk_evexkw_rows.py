#!/usr/bin/env python3
"""hwprobe/mk_evexkw_rows.py — D571 set BW, part BW-W (Z2-3a step 1b): the opmask's mask WIDTH, per mnemonic, on silicon.

WHY A SECOND PART. BW-L (`mk_evexk_rows.py`) referees the select on `vpadd{b,w,d,q}`. The census credit of step 2 credits
every 3a mnemonic by its row in the element-width table's MASK column (`X86/EvexElem.lean`), and `check_evex_elem.py`
prints beside its verdict that nothing checks that column: x86isa runs no EVEX form, and LLVM reads `{k1}`'s presence,
not its granularity. The column differs from the element's name exactly where a mistake is easiest (`vpmultishiftqb` and
`vgf2p8affineqb` mask bytes, the packs mask their OUTPUT width). So every credited mnemonic gets rows here.

THE POPULATION (`POP`, written by `--population`, never typed): every mnemonic the census credits whose `EvexOp` arm has
a register destination (`dstZ?` is `some`) and enters no `withSimd` (`mxcsr` is false), each with the mask width the
model's table gives it — read by running `check_evex_elem.py`'s own emitter on the model and `check_evex_mask.py`'s own
parser on the source. `--check-population` re-derives it and refuses a committed table that differs (ci.yml's build
job, where the model is built).

THE CENSUS READS THIS POP (D571 §10). `demand_census.py`'s masked credit is exactly `POP`, parsed from this file as a
literal: a POP edit moves the census's EVEX line, and the census's rules stamp moves with it, so `demand_census.py --check`
reds until the census is regenerated.

THE ROWS. Per mnemonic two, each a PAIR of functions: the UNMASKED text, and the same text with ` {%kN}` (and ` {z}`).
The text is the first one, in file order, of the committed set-AT-frame `.S` files that has a register destination and
only frame vector registers, `(%rbx)` and an immediate as operands (no `{`, so no broadcast or rounding): one at the
largest destination length the files hold (merge, ALT = 0x5555…) and one at the smallest (zero, HIGH = an irregular
pattern below len/w and every bit at and above it set). The opmask register rotates through k1-k7.

THE EXPECTATION IS COMPUTED BY THE PROBE, FROM SILICON: it runs the unmasked function, then the masked one from the same
seeds, and requires the masked destination to equal `select(old, unmasked, k, len, w, z)` at the model's width `w`, every
other register, the flags and the buffer to equal the unmasked run's, and k0-k7 unchanged. So no textbook of 181
instructions is needed, and the claim is exactly the column's: on this processor, masking that mnemonic is the select at
width `w`. A wrong `w` (the `--plant` row carries twice its width) must red exactly its row.

THE BYTES have two origins: each unmasked text's bytes as its source `.S` declares them, with EVEX P2's `z` and `aaa`
set (the masked function), and clang's assembly of the masked text (`--bytes`, re-assembled by the selftest). They must
agree on every row.

Usage: mk_evexkw_rows.py [--plant | --plant-op | --summary | --asm | --bytes | --population | --check-population |
                          --selftest]"""
import glob
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the frame, q()
import mk_evexk_rows as BWL  # noqa: E402  BW-L: the k frame, the masks, the P2 edit, the select
from evex_later import later  # noqa: E402  the names a later set reads (D595)

REGS = AT.REGS
LEN = {"xmm": 128, "ymm": 256, "zmm": 512}
OPND = re.compile(r"^(%[xyz]mm(1|2|3|17|18|19)|\(%rbx\)|\$(0x[0-9a-f]+|[0-9]+))$")
FRAME_MARK = "vmovdqu64 0(%rdi), %zmm1"


def sources():
    """{mnemonic: [(file, function, operand text, unmasked bytes hex)]} from every committed set-AT-frame `.S` file
    except set BW's own, in sorted file order."""
    out = {}
    for f in sorted(glob.glob(os.path.join(HERE, "*_ops.S"))):
        b = os.path.basename(f)
        t = open(f, encoding="utf-8").read()
        if FRAME_MARK not in t or b.startswith("evexk"):
            continue
        L = t.split("\n")
        for i, x in enumerate(L[:-1]):
            m = re.match(r"AT\((\w+)_at\)", x)
            mm = m and re.match(r"(\S+)\s+(.*?)\s*/\*\s*([0-9a-f ]+)\s*\*/", L[i + 1].strip())
            if mm:
                out.setdefault(mm.group(1), []).append((b, m.group(1), mm.group(2), mm.group(3).replace(" ", "")))
    return out


AT_EBX7 = (1 << 16) | (1 << 17) | (1 << 30) | (1 << 31)  # set AT's four: AVX512F, DQ, BW, VL (its probe's guard)


def requires(sfile):
    """(07H.0:EBX, 07H.0:ECX) the source set's own probe requires, read from its generator: a module-level `ZREQ_EBX7 =`
    or `ZREQ_ECX7 =`, or a `#define ZREQ_… 0x…u` its header writes (set AZ's VPCLMULQDQ), beside set AT's four."""
    g = os.path.join(HERE, "mk_%s_rows.py" % sfile[:-len("_ops.S")])
    if not os.path.exists(g):
        raise SystemExit("⛔ mk_evexkw_rows: no generator %s for %s" % (os.path.basename(g), sfile))
    t = open(g, encoding="utf-8").read()
    out = {"EBX7": 0, "ECX7": 0}
    for reg in out:
        m = re.search(r"^ZREQ_%s = ([^#\n]+)" % reg, t, re.M)
        if m:
            out[reg] |= int(eval(m.group(1), {"__builtins__": {}}))  # an integer expression of literals and shifts
        for h in re.findall(r"#define ZREQ_%s 0x([0-9a-f]+)u" % reg, t):
            out[reg] |= int(h, 16)
    return AT_EBX7 | out["EBX7"], out["ECX7"]


def usable(opnds):
    """(dst register number, dst len) when the operand text qualifies, else None."""
    ops = [o.strip() for o in opnds.split(",")]
    if "{" in opnds or not all(OPND.match(o) for o in ops):
        return None
    d = re.match(r"^%([xyz]mm)(\d+)$", ops[-1])
    return (int(d.group(2)), LEN[d.group(1)]) if d else None


def choose(src):
    """(largest-len text, smallest-len text) for one mnemonic, the first of each length in file order."""
    ok = [(s, usable(s[2])) for s in src]
    ok = [(s, u) for s, u in ok if u]
    if not ok:
        return None
    big = max(u[1] for _s, u in ok)
    small = min(u[1] for _s, u in ok)
    first = lambda ln: next((s, u) for s, u in ok if u[1] == ln)  # noqa: E731
    return first(big), first(small)


# the census-credited 3a mnemonics and their model mask widths, written by `--population` (never typed).
POP = {
    "valignq": 64,
    "vandnpd": 64,
    "vandnps": 32,
    "vandpd": 64,
    "vandps": 32,
    "vbroadcastf32x4": 32,
    "vbroadcastf32x8": 32,
    "vbroadcastf64x2": 64,
    "vbroadcastf64x4": 64,
    "vbroadcasti32x4": 32,
    "vbroadcasti32x8": 32,
    "vbroadcasti64x2": 64,
    "vbroadcasti64x4": 64,
    "vbroadcastsd": 64,
    "vbroadcastss": 32,
    "vextractf32x4": 32,
    "vextractf32x8": 32,
    "vextractf64x2": 64,
    "vextractf64x4": 64,
    "vextracti32x4": 32,
    "vextracti32x8": 32,
    "vextracti64x2": 64,
    "vextracti64x4": 64,
    "vgf2p8affineqb": 8,
    "vinsertf32x4": 32,
    "vinsertf32x8": 32,
    "vinsertf64x2": 64,
    "vinsertf64x4": 64,
    "vinserti32x4": 32,
    "vinserti32x8": 32,
    "vinserti64x2": 64,
    "vinserti64x4": 64,
    "vmovaps": 32,
    "vmovddup": 64,
    "vmovdqa32": 32,
    "vmovdqa64": 64,
    "vmovdqu16": 16,
    "vmovdqu32": 32,
    "vmovdqu64": 64,
    "vmovdqu8": 8,
    "vmovshdup": 32,
    "vmovsldup": 32,
    "vmovups": 32,
    "vorpd": 64,
    "vorps": 32,
    "vpabsb": 8,
    "vpabsd": 32,
    "vpabsw": 16,
    "vpackssdw": 16,
    "vpacksswb": 8,
    "vpackusdw": 16,
    "vpackuswb": 8,
    "vpaddb": 8,
    "vpaddd": 32,
    "vpaddq": 64,
    "vpaddsb": 8,
    "vpaddsw": 16,
    "vpaddusb": 8,
    "vpaddusw": 16,
    "vpaddw": 16,
    "vpalignr": 8,
    "vpandd": 32,
    "vpandnd": 32,
    "vpandnq": 64,
    "vpandq": 64,
    "vpavgb": 8,
    "vpavgw": 16,
    "vpbroadcastb": 8,
    "vpbroadcastd": 32,
    "vpbroadcastq": 64,
    "vpbroadcastw": 16,
    "vpconflictd": 32,
    "vpdpbusd": 32,
    "vpdpwssd": 32,
    "vpermb": 8,
    "vpermd": 32,
    "vpermi2b": 8,
    "vpermi2d": 32,
    "vpermi2pd": 64,
    "vpermi2ps": 32,
    "vpermi2q": 64,
    "vpermi2w": 16,
    "vpermpd": 64,
    "vpermps": 32,
    "vpermq": 64,
    "vpermt2b": 8,
    "vpermt2d": 32,
    "vpermt2pd": 64,
    "vpermt2ps": 32,
    "vpermt2q": 64,
    "vpermt2w": 16,
    "vpermw": 16,
    "vplzcntd": 32,
    "vpmaddubsw": 16,
    "vpmaddwd": 32,
    "vpmaxsd": 32,
    "vpmaxsw": 16,
    "vpmaxub": 8,
    "vpmaxuw": 16,
    "vpminsd": 32,
    "vpminsw": 16,
    "vpminub": 8,
    "vpminud": 32,
    "vpminuw": 16,
    "vpmovsxbd": 32,
    "vpmovsxbq": 64,
    "vpmovsxbw": 16,
    "vpmovsxdq": 64,
    "vpmovsxwd": 32,
    "vpmovsxwq": 64,
    "vpmovzxbd": 32,
    "vpmovzxbq": 64,
    "vpmovzxbw": 16,
    "vpmovzxdq": 64,
    "vpmovzxwd": 32,
    "vpmovzxwq": 64,
    "vpmulhrsw": 16,
    "vpmulhuw": 16,
    "vpmulhw": 16,
    "vpmulld": 32,
    "vpmullq": 64,
    "vpmullw": 16,
    "vpmultishiftqb": 8,
    "vpord": 32,
    "vporq": 64,
    "vprold": 32,
    "vprolq": 64,
    "vprord": 32,
    "vprorq": 64,
    "vpshldd": 32,
    "vpshldq": 64,
    "vpshldw": 16,
    "vpshrdd": 32,
    "vpshrdq": 64,
    "vpshrdw": 16,
    "vpshufb": 8,
    "vpshufd": 32,
    "vpshufhw": 16,
    "vpshuflw": 16,
    "vpslld": 32,
    "vpsllq": 64,
    "vpsllvd": 32,
    "vpsllvw": 16,
    "vpsllw": 16,
    "vpsrad": 32,
    "vpsravd": 32,
    "vpsravw": 16,
    "vpsraw": 16,
    "vpsrld": 32,
    "vpsrlq": 64,
    "vpsrlvd": 32,
    "vpsrlvw": 16,
    "vpsrlw": 16,
    "vpsubb": 8,
    "vpsubd": 32,
    "vpsubq": 64,
    "vpsubsb": 8,
    "vpsubsw": 16,
    "vpsubusb": 8,
    "vpsubusw": 16,
    "vpsubw": 16,
    "vpternlogd": 32,
    "vpternlogq": 64,
    "vpunpckhbw": 8,
    "vpunpckhdq": 32,
    "vpunpckhqdq": 64,
    "vpunpckhwd": 16,
    "vpunpcklbw": 8,
    "vpunpckldq": 32,
    "vpunpcklqdq": 64,
    "vpunpcklwd": 16,
    "vpxord": 32,
    "vpxorq": 64,
    "vshuff32x4": 32,
    "vshuff64x2": 64,
    "vshufi32x4": 32,
    "vshufi64x2": 64,
    "vshufpd": 64,
    "vshufps": 32,
    "vxorpd": 64,
    "vxorps": 32,
}


def lane_kinds(src=None):
    """The `VBinKind`s `VBinKind.evexLane` (X86/Syntax.lean) admits. ⭐ D586 §8: `stepEvex` halts on `.bin k` and `.binm k` at every other kind, so the emitter's
    sample of one is no form. No kind read, or no closing catch-all, is refused: a list read short would drop forms in silence."""
    if src is None:
        src = open(os.path.join(ROOT, "X86", "Syntax.lean"), encoding="utf-8").read()
    m = re.search(r"^def VBinKind\.evexLane : VBinKind → Bool\n((?:  \|.*\n)+)", src, re.M)
    t = re.match(r"((?:(?!=>).)*)=> true\n  \| _ => false\n\Z", m.group(1), re.S) if m else None
    kinds = set(re.findall(r"\.(\w+)", t.group(1))) if t else set()
    if not kinds:
        raise SystemExit("⛔ mk_evexkw_rows: `VBinKind.evexLane` is not the one `=> true` list and a catch-all it was (X86/Syntax.lean)")
    return kinds


def is_form(op, kinds):
    """Whether an emitted sample is a form the model steps: not a `.bin`/`.binm` at a kind `evexLane` refuses (D586 §8)."""
    k = re.match(r"X86\.EvexOp\.binm? \(X86\.VBinKind\.(\w+)\) ", op)
    if k is None and re.match(r"X86\.EvexOp\.binm?\b", op):
        raise SystemExit("⛔ mk_evexkw_rows: a `.bin` sample whose kind cannot be read: %s" % op[:80])
    return k is None or k.group(1) in kinds


def population():
    import check_evex_elem as E
    import check_evex_mask as C
    rows = E.emit()
    src = C.strip(open(os.path.join(ROOT, "X86", "EvexElem.lean"), encoding="utf-8").read())
    d = C.table_rows(src, "def EvexOp.dstZ?")
    m = C.table_rows(src, "def EvexOp.mxcsr")
    a3 = {k for k, (_, v) in d.items() if v.strip().startswith("some")} - {k for k, (_, v) in m.items() if v.strip() == "true"}
    import demand_census as dc
    M = dc.model_mnemonics()
    # ⭐ Row 280 (D575): the census-credited mnemonics by the masked credit's own rule (`evex_mask_refusal`: the unmasked
    # register-file decision is the EVEX line's class), asked of `_decide`. It read `check_evex_elem.credited()`, six tables
    # listed by name, which D575 replaced with a derivation; that list also held the 4 EVEX T-bound rows (class `bound`),
    # which the census refuses in this population, and none of which has a 3a arm.
    # ⭐ D595: less the names a later set reads masked (`evex_later.py`): this set is sealed, and its rows are drawn in POP's sorted order.
    cr = {mn for mn, *_r in rows if dc._decide(mn, dc.AVX512_REG, M)[2] == "silicon-evex"} - later("mask")
    pop, kinds = {}, lane_kinds()
    for mn, mask, _bc, op, _wm in rows:
        arm = re.match(r"X86\.EvexOp\.(\w+)", op).group(1)
        if arm in a3 and mn in cr and mask not in ("-", "noForm") and is_form(op, kinds):
            pop.setdefault(mn, set()).add(int(mask))
    bad = {k: sorted(v) for k, v in pop.items() if len(v) != 1}
    if bad:
        raise SystemExit("⛔ a mnemonic with two mask widths in its 3a arms: %s" % bad)
    return {k: next(iter(v)) for k, v in sorted(pop.items())}


def ops():
    """(row name, mnemonic, w, z, k, tag, mask, dst reg, len, unmasked text, masked text, unmasked bytes, source)."""
    src = sources()
    out, i = [], 0
    for mn in sorted(POP):
        ch = choose(src.get(mn, []))
        if not ch:
            raise SystemExit("⛔ mk_evexkw_rows: no usable text for %s" % mn)
        for (s, (d, ln)), z, tagi in ((ch[0], False, 0), (ch[1], True, 1)):
            k = 1 + i % 7
            i += 1
            tag, mval = BWL.masks(ln, POP[mn])[tagi]
            name = "w_%s_%s%d_k%d_%s" % (mn, "xyz"[[128, 256, 512].index(ln)], d, k, "z" if z else "m")
            un = "%s %s" % (mn, s[2])
            out.append((name, mn, POP[mn], z, k, tag, mval, d, ln, un, un + " {%%k%d}%s" % (k, " {z}" if z else ""),
                        s[3], "%s:%s" % (s[0], s[1])))
    return out


OPS = ops() if POP else []
PLANT_ROW = next((op[0] for op in OPS if op[1] == "vpmultishiftqb" and not op[3]), None)
ROWS = []


def build():
    """(op, seeds, kseed, flags)."""
    ROWS.clear()
    rnd = random.Random(5712)
    for op in OPS:
        seeds = {r: bytes(rnd.getrandbits(8) | (1 if j == 0 else 0) for j in range(64)) for r in REGS}
        kseed = [rnd.getrandbits(64) for _ in range(8)]
        kseed[op[4]] = op[6]
        ROWS.append((op, seeds, kseed, 0x8d5 if rnd.getrandbits(1) else 0))


def masked_bytes(op):
    return BWL.evex_masked(op[11], op[4], op[3])


def asm():
    return asm_of(["/* hwprobe/evexkw_ops.S — D571 set BW (part BW-W): every census-credited 3a mnemonic, unmasked and masked, in",
                   "   set BW's frame (set AT's with k0-k7). GENERATED by `mk_evexkw_rows.py --asm`; its selftest refuses a committed",
                   "   copy that differs, and the probe refuses the run unless each function's bytes are the ones declared here. */"], OPS, BYTES)


def asm_of(head, ops_, bytes_):
    """The `.S` text of a set of pairs in this frame (set CP's generator calls it too)."""
    out = head + ["", BWL.frame()]
    for op in ops_:
        for suf, text, bs in (("_u", op[9], op[11]), ("_m", op[10], bytes_[op[0]])):
            out += ["FN(%s%s)" % (op[0], suf), "        PRE", "AT(%s%s_at)" % (op[0], suf),
                    "        %-56s/* %s */" % (text, " ".join(bs[j:j + 2] for j in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    return header_of("evexkw", OPS, ROWS, BYTES, PLANT_ROW, plant, plant_op)


def header_of(stem, ops_, rows, bytes_, plant_row, plant=False, plant_op=False):
    """The rows header of a set of pairs for evexkw_probe.c (set CP's generator calls it too)."""
    out = ["/* GENERATED by hwprobe/mk_%s_rows.py%s. Do not edit. */" % (stem, "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on)), "#include <stdint.h>"] + BWL.structs()
    out += ["struct kwrow { const char *name; kzfn fu, fm; const unsigned char *atu, *atm; unsigned f;",
            "  uint64_t z[48], k[8]; int dst, lenb, w, zero, kreg; unsigned rebx7, recx7; };"]
    for op in ops_:
        for suf in ("_u", "_m"):
            out += ["void %s%s(struct kzio *, unsigned char *);" % (op[0], suf),
                    "extern const unsigned char %s%s_at[];" % (op[0], suf)]
    out.append("static const struct kwrow KWROWS[] = {")
    for op, seeds, kseed, f in rows:
        w = op[2] * 2 if (plant and op[0] == plant_row) else op[2]
        rb, rc = requires(op[12].split(":")[0])
        out.append('  {"%s", %s_u, %s_m, %s_u_at, %s_m_at, 0x%03x, {%s}, {%s}, %d, %d, %d, %d, %d, 0x%08xu, 0x%08xu},'
                   % (op[0], op[0], op[0], op[0], op[0], f, AT.q(b"".join(seeds[r] for r in REGS)),
                      ", ".join("0x%016xULL" % x for x in kseed), REGS.index(op[7]), op[8] // 8, w, int(op[3]), op[4],
                      rb, rc))
    out.append("};")
    out.append("static const struct kzop KZOPS[] = {")
    first = True
    for op in ops_:
        for suf, bs in (("_u", op[11]), ("_m", bytes_[op[0]])):
            bb = bytearray.fromhex(bs)
            if plant_op and first:
                bb[-1] ^= 0x01
                first = False
            out.append('  {"%s%s", %s%s_at, %d, {%s}},' % (op[0], suf, op[0], suf, len(bb),
                                                           ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms([op[10] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[10]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return "\n".join(["BYTES = {"] + ['    "%s": "%s",' % (op[0], got[op[10]]) for op in OPS] + ["}", ""])


# clang's encoding of every row's MASKED text, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "w_valignq_z2_k1_m": "62f3f54903d300",
    "w_valignq_x2_k2_z": "62f3f58a03d300",
    "w_vandnpd_z18_k3_m": "62a1f54355d3",
    "w_vandnpd_x18_k4_z": "62a1f58455d3",
    "w_vandnps_z18_k5_m": "62a1744555d3",
    "w_vandnps_x18_k6_z": "62a1748655d3",
    "w_vandpd_z18_k7_m": "62a1f54754d3",
    "w_vandpd_x18_k1_z": "62a1f58154d3",
    "w_vandps_z18_k2_m": "62a1744254d3",
    "w_vandps_x18_k3_z": "62a1748354d3",
    "w_vbroadcastf32x4_z2_k4_m": "62f27d4c1a13",
    "w_vbroadcastf32x4_y2_k5_z": "62f27dad1a13",
    "w_vbroadcastf32x8_z2_k6_m": "62f27d4e1b13",
    "w_vbroadcastf32x8_z2_k7_z": "62f27dcf1b13",
    "w_vbroadcastf64x2_z2_k1_m": "62f2fd491a13",
    "w_vbroadcastf64x2_y2_k2_z": "62f2fdaa1a13",
    "w_vbroadcastf64x4_z2_k3_m": "62f2fd4b1b13",
    "w_vbroadcastf64x4_z2_k4_z": "62f2fdcc1b13",
    "w_vbroadcasti32x4_z2_k5_m": "62f27d4d5a13",
    "w_vbroadcasti32x4_y2_k6_z": "62f27dae5a13",
    "w_vbroadcasti32x8_z2_k7_m": "62f27d4f5b13",
    "w_vbroadcasti32x8_z2_k1_z": "62f27dc95b13",
    "w_vbroadcasti64x2_z2_k2_m": "62f2fd4a5a13",
    "w_vbroadcasti64x2_y2_k3_z": "62f2fdab5a13",
    "w_vbroadcasti64x4_z2_k4_m": "62f2fd4c5b13",
    "w_vbroadcasti64x4_z2_k5_z": "62f2fdcd5b13",
    "w_vbroadcastsd_z2_k6_m": "62f2fd4e19d1",
    "w_vbroadcastsd_y2_k7_z": "62b2fdaf19d1",
    "w_vbroadcastss_z2_k1_m": "62f27d4918d1",
    "w_vbroadcastss_x2_k2_z": "62b27d8a18d1",
    "w_vextractf32x4_x2_k3_m": "62f37d2b19ca00",
    "w_vextractf32x4_x2_k4_z": "62f37dac19ca00",
    "w_vextractf32x8_y2_k5_m": "62f37d4d1bca00",
    "w_vextractf32x8_y2_k6_z": "62f37dce1bca00",
    "w_vextractf64x2_x2_k7_m": "62f3fd2f19ca00",
    "w_vextractf64x2_x2_k1_z": "62f3fda919ca00",
    "w_vextractf64x4_y2_k2_m": "62f3fd4a1bca00",
    "w_vextractf64x4_y2_k3_z": "62f3fdcb1bca00",
    "w_vextracti32x4_x2_k4_m": "62f37d2c39ca00",
    "w_vextracti32x4_x2_k5_z": "62f37dad39ca00",
    "w_vextracti32x8_y2_k6_m": "62f37d4e3bca00",
    "w_vextracti32x8_y2_k7_z": "62f37dcf3bca00",
    "w_vextracti64x2_x2_k1_m": "62f3fd2939ca00",
    "w_vextracti64x2_x2_k2_z": "62f3fdaa39ca00",
    "w_vextracti64x4_y2_k3_m": "62f3fd4b3bca00",
    "w_vextracti64x4_y2_k4_z": "62f3fdcc3bca00",
    "w_vgf2p8affineqb_z2_k5_m": "62f3f54dced300",
    "w_vgf2p8affineqb_x18_k6_z": "62a3f586ced310",
    "w_vinsertf32x4_z2_k7_m": "62f3754f18d300",
    "w_vinsertf32x4_y2_k1_z": "62f375a918d300",
    "w_vinsertf32x8_z2_k2_m": "62f3754a1ad300",
    "w_vinsertf32x8_z2_k3_z": "62f375cb1ad300",
    "w_vinsertf64x2_z2_k4_m": "62f3f54c18d300",
    "w_vinsertf64x2_y2_k5_z": "62f3f5ad18d300",
    "w_vinsertf64x4_z2_k6_m": "62f3f54e1ad300",
    "w_vinsertf64x4_z2_k7_z": "62f3f5cf1ad300",
    "w_vinserti32x4_z2_k1_m": "62f3754938d300",
    "w_vinserti32x4_y2_k2_z": "62f375aa38d300",
    "w_vinserti32x8_z2_k3_m": "62f3754b3ad300",
    "w_vinserti32x8_z2_k4_z": "62f375cc3ad300",
    "w_vinserti64x2_z2_k5_m": "62f3f54d38d300",
    "w_vinserti64x2_y2_k6_z": "62f3f5ae38d300",
    "w_vinserti64x4_z2_k7_m": "62f3f54f3ad300",
    "w_vinserti64x4_z2_k1_z": "62f3f5c93ad300",
    "w_vmovaps_z2_k2_m": "62f17c4a28d1",
    "w_vmovaps_x2_k3_z": "62b17c8b28d1",
    "w_vmovddup_z17_k4_m": "62a1ff4c12ca",
    "w_vmovddup_x17_k5_z": "62a1ff8d12ca",
    "w_vmovdqa32_z2_k6_m": "62f17d4e6fd1",
    "w_vmovdqa32_x2_k7_z": "62f17d8f6fd1",
    "w_vmovdqa64_z2_k1_m": "62f1fd496fd1",
    "w_vmovdqa64_x2_k2_z": "62f1fd8a6fd1",
    "w_vmovdqu16_z2_k3_m": "62f1ff4b6fd1",
    "w_vmovdqu16_x2_k4_z": "62f1ff8c6fd1",
    "w_vmovdqu32_z2_k5_m": "62f17e4d6fd1",
    "w_vmovdqu32_x2_k6_z": "62f17e8e6fd1",
    "w_vmovdqu64_z2_k7_m": "62f1fe4f6fd1",
    "w_vmovdqu64_x2_k1_z": "62f1fe896fd1",
    "w_vmovdqu8_z2_k2_m": "62f17f4a6fd1",
    "w_vmovdqu8_x2_k3_z": "62f17f8b6fd1",
    "w_vmovshdup_z17_k4_m": "62a17e4c16ca",
    "w_vmovshdup_x17_k5_z": "62a17e8d16ca",
    "w_vmovsldup_z17_k6_m": "62a17e4e12ca",
    "w_vmovsldup_x17_k7_z": "62a17e8f12ca",
    "w_vmovups_z2_k1_m": "62f17c4910d1",
    "w_vmovups_x2_k2_z": "62b17c8a10d1",
    "w_vorpd_z18_k3_m": "62a1f54356d3",
    "w_vorpd_x18_k4_z": "62a1f58456d3",
    "w_vorps_z18_k5_m": "62a1744556d3",
    "w_vorps_x18_k6_z": "62a1748656d3",
    "w_vpabsb_z17_k7_m": "62a27d4f1cca",
    "w_vpabsb_x17_k1_z": "62a27d891cca",
    "w_vpabsd_z17_k2_m": "62a27d4a1eca",
    "w_vpabsd_x17_k3_z": "62a27d8b1eca",
    "w_vpabsw_z17_k4_m": "62a27d4c1dca",
    "w_vpabsw_x17_k5_z": "62a27d8d1dca",
    "w_vpackssdw_z18_k6_m": "62a175466bd3",
    "w_vpackssdw_x18_k7_z": "62a175876bd3",
    "w_vpacksswb_z18_k1_m": "62a1754163d3",
    "w_vpacksswb_x18_k2_z": "62a1758263d3",
    "w_vpackusdw_z18_k3_m": "62a275432bd3",
    "w_vpackusdw_x18_k4_z": "62a275842bd3",
    "w_vpackuswb_z18_k5_m": "62a1754567d3",
    "w_vpackuswb_x18_k6_z": "62a1758667d3",
    "w_vpaddb_z18_k7_m": "62a17547fcd3",
    "w_vpaddb_x18_k1_z": "62a17581fcd3",
    "w_vpaddd_z18_k2_m": "62a17542fed3",
    "w_vpaddd_x18_k3_z": "62a17583fed3",
    "w_vpaddq_z18_k4_m": "62a1f544d4d3",
    "w_vpaddq_x18_k5_z": "62a1f585d4d3",
    "w_vpaddsb_z18_k6_m": "62a17546ecd3",
    "w_vpaddsb_x18_k7_z": "62a17587ecd3",
    "w_vpaddsw_z18_k1_m": "62a17541edd3",
    "w_vpaddsw_x18_k2_z": "62a17582edd3",
    "w_vpaddusb_z18_k3_m": "62a17543dcd3",
    "w_vpaddusb_x18_k4_z": "62a17584dcd3",
    "w_vpaddusw_z18_k5_m": "62a17545ddd3",
    "w_vpaddusw_x18_k6_z": "62a17586ddd3",
    "w_vpaddw_z18_k7_m": "62a17547fdd3",
    "w_vpaddw_x18_k1_z": "62a17581fdd3",
    "w_vpalignr_z17_k2_m": "62a36d420fcb03",
    "w_vpalignr_x17_k3_z": "62a36d830fcb21",
    "w_vpandd_z2_k4_m": "62f1754cdbd3",
    "w_vpandd_x2_k5_z": "62f1758ddbd3",
    "w_vpandnd_z2_k6_m": "62f1754edfd3",
    "w_vpandnd_x2_k7_z": "62f1758fdfd3",
    "w_vpandnq_z18_k1_m": "62a1f541dfd3",
    "w_vpandnq_x18_k2_z": "62a1f582dfd3",
    "w_vpandq_z18_k3_m": "62a1f543dbd3",
    "w_vpandq_x18_k4_z": "62a1f584dbd3",
    "w_vpavgb_z18_k5_m": "62a17545e0d3",
    "w_vpavgb_x18_k6_z": "62a17586e0d3",
    "w_vpavgw_z18_k7_m": "62a17547e3d3",
    "w_vpavgw_x18_k1_z": "62a17581e3d3",
    "w_vpbroadcastb_z2_k2_m": "62f27d4a78d1",
    "w_vpbroadcastb_x2_k3_z": "62b27d8b78d1",
    "w_vpbroadcastd_z2_k4_m": "62f27d4c58d1",
    "w_vpbroadcastd_x2_k5_z": "62b27d8d58d1",
    "w_vpbroadcastq_z2_k6_m": "62f2fd4e59d1",
    "w_vpbroadcastq_x2_k7_z": "62b2fd8f59d1",
    "w_vpbroadcastw_z2_k1_m": "62f27d4979d1",
    "w_vpbroadcastw_x2_k2_z": "62b27d8a79d1",
    "w_vpconflictd_z2_k3_m": "62f27d4bc4d1",
    "w_vpconflictd_x2_k4_z": "62f27d8cc4d1",
    "w_vpdpbusd_z2_k5_m": "62f2754d50d3",
    "w_vpdpbusd_x2_k6_z": "62f2758e50d3",
    "w_vpdpwssd_z2_k7_m": "62f2754f52d3",
    "w_vpdpwssd_x2_k1_z": "62f2758952d3",
    "w_vpermb_z2_k2_m": "62f2754a8dd3",
    "w_vpermb_x2_k3_z": "62f2758b8dd3",
    "w_vpermd_z17_k4_m": "62a26d4436cb",
    "w_vpermd_y17_k5_z": "62a26da536cb",
    "w_vpermi2b_z2_k6_m": "62f2754e75d3",
    "w_vpermi2b_x2_k7_z": "62f2758f75d3",
    "w_vpermi2d_z2_k1_m": "62f2754976d3",
    "w_vpermi2d_x2_k2_z": "62f2758a76d3",
    "w_vpermi2pd_z2_k3_m": "62f2f54b77d3",
    "w_vpermi2pd_x2_k4_z": "62f2f58c77d3",
    "w_vpermi2ps_z2_k5_m": "62f2754d77d3",
    "w_vpermi2ps_x2_k6_z": "62f2758e77d3",
    "w_vpermi2q_z2_k7_m": "62f2f54f76d3",
    "w_vpermi2q_x2_k1_z": "62f2f58976d3",
    "w_vpermi2w_z2_k2_m": "62f2f54a75d3",
    "w_vpermi2w_x2_k3_z": "62f2f58b75d3",
    "w_vpermpd_z17_k4_m": "62a3fd4c01ca1b",
    "w_vpermpd_y17_k5_z": "62a3fdad01ca39",
    "w_vpermps_z17_k6_m": "62a26d4616cb",
    "w_vpermps_y17_k7_z": "62a26da716cb",
    "w_vpermq_z17_k1_m": "62a3fd4900ca1b",
    "w_vpermq_y17_k2_z": "62a3fdaa00ca39",
    "w_vpermt2b_z2_k3_m": "62f2754b7dd3",
    "w_vpermt2b_x2_k4_z": "62f2758c7dd3",
    "w_vpermt2d_z2_k5_m": "62f2754d7ed3",
    "w_vpermt2d_x2_k6_z": "62f2758e7ed3",
    "w_vpermt2pd_z2_k7_m": "62f2f54f7fd3",
    "w_vpermt2pd_x2_k1_z": "62f2f5897fd3",
    "w_vpermt2ps_z2_k2_m": "62f2754a7fd3",
    "w_vpermt2ps_x2_k3_z": "62f2758b7fd3",
    "w_vpermt2q_z2_k4_m": "62f2f54c7ed3",
    "w_vpermt2q_x2_k5_z": "62f2f58d7ed3",
    "w_vpermt2w_z2_k6_m": "62f2f54e7dd3",
    "w_vpermt2w_x2_k7_z": "62f2f58f7dd3",
    "w_vpermw_z2_k1_m": "62f2f5498dd3",
    "w_vpermw_x2_k2_z": "62f2f58a8dd3",
    "w_vplzcntd_z2_k3_m": "62f27d4b44d1",
    "w_vplzcntd_x2_k4_z": "62f27d8c44d1",
    "w_vpmaddubsw_z18_k5_m": "62a2754504d3",
    "w_vpmaddubsw_x18_k6_z": "62a2758604d3",
    "w_vpmaddwd_z18_k7_m": "62a17547f5d3",
    "w_vpmaddwd_x18_k1_z": "62a17581f5d3",
    "w_vpmaxsd_z18_k2_m": "62a275423dd3",
    "w_vpmaxsd_x18_k3_z": "62a275833dd3",
    "w_vpmaxsw_z18_k4_m": "62a17544eed3",
    "w_vpmaxsw_x18_k5_z": "62a17585eed3",
    "w_vpmaxub_z18_k6_m": "62a17546ded3",
    "w_vpmaxub_x18_k7_z": "62a17587ded3",
    "w_vpmaxuw_z18_k1_m": "62a275413ed3",
    "w_vpmaxuw_x18_k2_z": "62a275823ed3",
    "w_vpminsd_z18_k3_m": "62a2754339d3",
    "w_vpminsd_x18_k4_z": "62a2758439d3",
    "w_vpminsw_z18_k5_m": "62a17545ead3",
    "w_vpminsw_x18_k6_z": "62a17586ead3",
    "w_vpminub_z18_k7_m": "62a17547dad3",
    "w_vpminub_x18_k1_z": "62a17581dad3",
    "w_vpminud_z18_k2_m": "62a275423bd3",
    "w_vpminud_x18_k3_z": "62a275833bd3",
    "w_vpminuw_z18_k4_m": "62a275443ad3",
    "w_vpminuw_x18_k5_z": "62a275853ad3",
    "w_vpmovsxbd_z17_k6_m": "62a27d4e21ca",
    "w_vpmovsxbd_x17_k7_z": "62a27d8f21ca",
    "w_vpmovsxbq_z17_k1_m": "62a27d4922ca",
    "w_vpmovsxbq_x17_k2_z": "62a27d8a22ca",
    "w_vpmovsxbw_z17_k3_m": "62a27d4b20ca",
    "w_vpmovsxbw_x17_k4_z": "62a27d8c20ca",
    "w_vpmovsxdq_z17_k5_m": "62a27d4d25ca",
    "w_vpmovsxdq_x17_k6_z": "62a27d8e25ca",
    "w_vpmovsxwd_z17_k7_m": "62a27d4f23ca",
    "w_vpmovsxwd_x17_k1_z": "62a27d8923ca",
    "w_vpmovsxwq_z17_k2_m": "62a27d4a24ca",
    "w_vpmovsxwq_x17_k3_z": "62a27d8b24ca",
    "w_vpmovzxbd_z17_k4_m": "62a27d4c31ca",
    "w_vpmovzxbd_x17_k5_z": "62a27d8d31ca",
    "w_vpmovzxbq_z17_k6_m": "62a27d4e32ca",
    "w_vpmovzxbq_x17_k7_z": "62a27d8f32ca",
    "w_vpmovzxbw_z17_k1_m": "62a27d4930ca",
    "w_vpmovzxbw_x17_k2_z": "62a27d8a30ca",
    "w_vpmovzxdq_z17_k3_m": "62a27d4b35ca",
    "w_vpmovzxdq_x17_k4_z": "62a27d8c35ca",
    "w_vpmovzxwd_z17_k5_m": "62a27d4d33ca",
    "w_vpmovzxwd_x17_k6_z": "62a27d8e33ca",
    "w_vpmovzxwq_z17_k7_m": "62a27d4f34ca",
    "w_vpmovzxwq_x17_k1_z": "62a27d8934ca",
    "w_vpmulhrsw_z18_k2_m": "62a275420bd3",
    "w_vpmulhrsw_x18_k3_z": "62a275830bd3",
    "w_vpmulhuw_z18_k4_m": "62a17544e4d3",
    "w_vpmulhuw_x18_k5_z": "62a17585e4d3",
    "w_vpmulhw_z18_k6_m": "62a17546e5d3",
    "w_vpmulhw_x18_k7_z": "62a17587e5d3",
    "w_vpmulld_z18_k1_m": "62a2754140d3",
    "w_vpmulld_x18_k2_z": "62a2758240d3",
    "w_vpmullq_z2_k3_m": "62f2f54b40d3",
    "w_vpmullq_x2_k4_z": "62f2f58c40d3",
    "w_vpmullw_z18_k5_m": "62a17545d5d3",
    "w_vpmullw_x18_k6_z": "62a17586d5d3",
    "w_vpmultishiftqb_z2_k7_m": "62f2f54f83d3",
    "w_vpmultishiftqb_x2_k1_z": "62f2f58983d3",
    "w_vpord_z2_k2_m": "62f1754aebd3",
    "w_vpord_x2_k3_z": "62f1758bebd3",
    "w_vporq_z18_k4_m": "62a1f544ebd3",
    "w_vporq_x18_k5_z": "62a1f585ebd3",
    "w_vprold_z2_k6_m": "62f16d4e72c91f",
    "w_vprold_x2_k7_z": "62f16d8f72c900",
    "w_vprolq_z2_k1_m": "62f1ed4972c920",
    "w_vprolq_x2_k2_z": "62f1ed8a72c900",
    "w_vprord_z2_k3_m": "62f16d4b72c11f",
    "w_vprord_x2_k4_z": "62f16d8c72c100",
    "w_vprorq_z2_k5_m": "62f1ed4d72c120",
    "w_vprorq_x2_k6_z": "62f1ed8e72c100",
    "w_vpshldd_z2_k7_m": "62f3754f71d308",
    "w_vpshldd_x2_k1_z": "62f3758971d300",
    "w_vpshldq_z2_k2_m": "62f3f54a71d300",
    "w_vpshldq_x2_k3_z": "62f3f58b71d300",
    "w_vpshldw_z2_k4_m": "62f3f54c70d308",
    "w_vpshldw_x2_k5_z": "62f3f58d70d300",
    "w_vpshrdd_z2_k6_m": "62f3754e73d308",
    "w_vpshrdd_x2_k7_z": "62f3758f73d300",
    "w_vpshrdq_z2_k1_m": "62f3f54973d300",
    "w_vpshrdq_x2_k2_z": "62f3f58a73d300",
    "w_vpshrdw_z2_k3_m": "62f3f54b72d308",
    "w_vpshrdw_x2_k4_z": "62f3f58c72d300",
    "w_vpshufb_z18_k5_m": "62a2754500d3",
    "w_vpshufb_x18_k6_z": "62a2758600d3",
    "w_vpshufd_z17_k7_m": "62a17d4f70ca1b",
    "w_vpshufd_x17_k1_z": "62a17d8970ca72",
    "w_vpshufhw_z17_k2_m": "62a17e4a70ca1b",
    "w_vpshufhw_x17_k3_z": "62a17e8b70ca72",
    "w_vpshuflw_z17_k4_m": "62a17f4c70ca1b",
    "w_vpshuflw_x17_k5_z": "62a17f8d70ca72",
    "w_vpslld_z18_k6_m": "62b16d4672f100",
    "w_vpslld_x18_k7_z": "62b16d8772f105",
    "w_vpsllq_z18_k1_m": "62b1ed4173f100",
    "w_vpsllq_x18_k2_z": "62b1ed8273f105",
    "w_vpsllvd_z18_k3_m": "62a2754347d3",
    "w_vpsllvd_x18_k4_z": "62a2758447d3",
    "w_vpsllvw_z2_k5_m": "62f2f54d12d3",
    "w_vpsllvw_x2_k6_z": "62f2f58e12d3",
    "w_vpsllw_z18_k7_m": "62b16d4771f100",
    "w_vpsllw_x18_k1_z": "62b16d8171f105",
    "w_vpsrad_z18_k2_m": "62b16d4272e100",
    "w_vpsrad_x18_k3_z": "62b16d8372e105",
    "w_vpsravd_z18_k4_m": "62a2754446d3",
    "w_vpsravd_x18_k5_z": "62a2758546d3",
    "w_vpsravw_z2_k6_m": "62f2f54e11d3",
    "w_vpsravw_x2_k7_z": "62f2f58f11d3",
    "w_vpsraw_z18_k1_m": "62b16d4171e100",
    "w_vpsraw_x18_k2_z": "62b16d8271e105",
    "w_vpsrld_z18_k3_m": "62b16d4372d100",
    "w_vpsrld_x18_k4_z": "62b16d8472d105",
    "w_vpsrlq_z18_k5_m": "62b1ed4573d100",
    "w_vpsrlq_x18_k6_z": "62b1ed8673d105",
    "w_vpsrlvd_z18_k7_m": "62a2754745d3",
    "w_vpsrlvd_x18_k1_z": "62a2758145d3",
    "w_vpsrlvw_z2_k2_m": "62f2f54a10d3",
    "w_vpsrlvw_x2_k3_z": "62f2f58b10d3",
    "w_vpsrlw_z18_k4_m": "62b16d4471d100",
    "w_vpsrlw_x18_k5_z": "62b16d8571d105",
    "w_vpsubb_z18_k6_m": "62a17546f8d3",
    "w_vpsubb_x18_k7_z": "62a17587f8d3",
    "w_vpsubd_z18_k1_m": "62a17541fad3",
    "w_vpsubd_x18_k2_z": "62a17582fad3",
    "w_vpsubq_z18_k3_m": "62a1f543fbd3",
    "w_vpsubq_x18_k4_z": "62a1f584fbd3",
    "w_vpsubsb_z18_k5_m": "62a17545e8d3",
    "w_vpsubsb_x18_k6_z": "62a17586e8d3",
    "w_vpsubsw_z18_k7_m": "62a17547e9d3",
    "w_vpsubsw_x18_k1_z": "62a17581e9d3",
    "w_vpsubusb_z18_k2_m": "62a17542d8d3",
    "w_vpsubusb_x18_k3_z": "62a17583d8d3",
    "w_vpsubusw_z18_k4_m": "62a17544d9d3",
    "w_vpsubusw_x18_k5_z": "62a17585d9d3",
    "w_vpsubw_z18_k6_m": "62a17546f9d3",
    "w_vpsubw_x18_k7_z": "62a17587f9d3",
    "w_vpternlogd_z2_k1_m": "62f3754925d340",
    "w_vpternlogd_x2_k2_z": "62f3758a25d328",
    "w_vpternlogq_z2_k3_m": "62f3f54b25d340",
    "w_vpternlogq_x2_k4_z": "62f3f58c25d328",
    "w_vpunpckhbw_z18_k5_m": "62a1754568d3",
    "w_vpunpckhbw_x18_k6_z": "62a1758668d3",
    "w_vpunpckhdq_z18_k7_m": "62a175476ad3",
    "w_vpunpckhdq_x18_k1_z": "62a175816ad3",
    "w_vpunpckhqdq_z18_k2_m": "62a1f5426dd3",
    "w_vpunpckhqdq_x18_k3_z": "62a1f5836dd3",
    "w_vpunpckhwd_z18_k4_m": "62a1754469d3",
    "w_vpunpckhwd_x18_k5_z": "62a1758569d3",
    "w_vpunpcklbw_z18_k6_m": "62a1754660d3",
    "w_vpunpcklbw_x18_k7_z": "62a1758760d3",
    "w_vpunpckldq_z18_k1_m": "62a1754162d3",
    "w_vpunpckldq_x18_k2_z": "62a1758262d3",
    "w_vpunpcklqdq_z18_k3_m": "62a1f5436cd3",
    "w_vpunpcklqdq_x18_k4_z": "62a1f5846cd3",
    "w_vpunpcklwd_z18_k5_m": "62a1754561d3",
    "w_vpunpcklwd_x18_k6_z": "62a1758661d3",
    "w_vpxord_z2_k7_m": "62f1754fefd3",
    "w_vpxord_x2_k1_z": "62f17589efd3",
    "w_vpxorq_z18_k2_m": "62a1f542efd3",
    "w_vpxorq_x18_k3_z": "62a1f583efd3",
    "w_vshuff32x4_z2_k4_m": "62f3754c23d31b",
    "w_vshuff32x4_y2_k5_z": "62f375ad23d300",
    "w_vshuff64x2_z2_k6_m": "62f3f54e23d31b",
    "w_vshuff64x2_y2_k7_z": "62f3f5af23d300",
    "w_vshufi32x4_z2_k1_m": "62f3754943d31b",
    "w_vshufi32x4_y2_k2_z": "62f375aa43d300",
    "w_vshufi64x2_z2_k3_m": "62f3f54b43d31b",
    "w_vshufi64x2_y2_k4_z": "62f3f5ac43d300",
    "w_vshufpd_z17_k5_m": "62a1ed45c6cb5a",
    "w_vshufpd_x17_k6_z": "62a1ed86c6cbf0",
    "w_vshufps_z17_k7_m": "62a16c47c6cb1b",
    "w_vshufps_x17_k1_z": "62a16c81c6cb1b",
    "w_vxorpd_z18_k2_m": "62a1f54257d3",
    "w_vxorpd_x18_k3_z": "62a1f58357d3",
    "w_vxorps_z18_k4_m": "62a1744457d3",
    "w_vxorps_x18_k5_z": "62a1748557d3",
}


def summary():
    ws = {}
    for mn, w in POP.items():
        ws[w] = ws.get(w, 0) + 1
    return ("rows %d functions %d plant %s plant-op %s_u\n" % (len(ROWS), 2 * len(OPS), PLANT_ROW, OPS[0][0])
            + "set BW part BW-W: %d mnemonics (mask width %s), %d rows, each an unmasked and a masked function"
            % (len(POP), ", ".join("%d: %d" % kv for kv in sorted(ws.items())), len(ROWS)))


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and cond

    build()
    arm(len(POP) > 0 and len(ROWS) == 2 * len(POP) == len({op[0] for op in OPS}),
        "two rows per mnemonic of POP, names distinct (%d mnemonics, %d rows)" % (len(POP), len(ROWS)))
    arm(sorted(BYTES) == sorted(op[0] for op in OPS), "BYTES has exactly one entry per row")
    arm(all(masked_bytes(op) == BYTES[op[0]] for op in OPS),
        "clang's masked bytes equal the source's unmasked bytes with P2's z and aaa set, on all %d rows" % len(OPS))
    arm({op[4] for op in OPS} == set(range(1, 8)), "the rows use every opmask register k1-k7, and never k0")
    arm(all(r[2][r[0][4]] == r[0][6] == dict(BWL.masks(r[0][8], r[0][2]))[r[0][5]] for r in ROWS),
        "every row's opmask register is seeded with the mask its tag declares at its len/w")
    arm(all(op[2] in (8, 16, 32, 64) and op[8] in (128, 256, 512) and op[8] // op[2] >= 1 for op in OPS),
        "every width is 8-64 and every destination length 128-512")
    arm(PLANT_ROW is not None and POP.get("vpmultishiftqb") == 8,
        "the plant is a vpmultishiftqb row, whose mask width (8) is not its broadcast width (64): %s" % PLANT_ROW)
    kinds, bin_ = lane_kinds(), "X86.EvexOp.%s (X86.VBinKind.%s) (X86.EvexLen.l512) (X86.ZReg.lo"
    arm({"addb", "mulld", "andnpd"} <= kinds and not kinds & {"minps", "maxps", "minpd", "maxpd"}
        and is_form(bin_ % ("bin", "addb"), kinds) and is_form("X86.EvexOp.pminmax true true (X86.EvexLen.l512)", kinds)
        and not is_form(bin_ % ("bin", "minps"), kinds) and not is_form(bin_ % ("binm", "maxpd"), kinds),
        "a `.bin` sample at a kind `evexLane` refuses is no form (VMINPS's, D586 §8), one it admits is, and no other arm is asked (%d kinds)" % len(kinds))
    short = 0
    for bad in ("def VBinKind.evexLane : VBinKind → Bool\n  | .addb => true\n", "def VBinKind.evexLane : VBinKind → Bool\n  | .addb => true\n  | .minps => true\n  | _ => false\n", ""):
        try:
            lane_kinds(bad)
        except SystemExit:
            short += 1
    arm(short == 3, "`evexLane` with no catch-all, in two lists, or absent is refused, never read short (%d of 3)" % short)
    src = sources()
    arm(all(choose(src[op[1]]) is not None and op[12] in {"%s:%s" % (c[0][0], c[0][1]) for c in choose(src[op[1]])}
            for op in OPS), "every row's text is the one the selection rule picks from the committed .S files")
    try:
        import oracle_availability as OA
        got = OA.encode_forms([op[10] for op in OPS])
        arm(all(got[op[10]] == BYTES[op[0]] for op in OPS), "clang re-assembles every masked text to its BYTES entry")
    except Exception as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % e)
    h0, hp = header().split("\n")[1:], header(plant=True).split("\n")[1:]
    diff = [x for x, y in zip(h0, hp) if x != y]
    arm(len(diff) == 1 and PLANT_ROW in diff[0], "--plant changes exactly one row's line (its width), %s's" % PLANT_ROW)
    rq = {op[12].split(":")[0]: requires(op[12].split(":")[0]) for op in OPS}
    arm(rq.get("evexperm2_ops.S", (0, 0))[1] == 0x2 and rq.get("evexsh_ops.S", (0, 0))[1] == 0x400
        and all(rb & AT_EBX7 == AT_EBX7 for rb, _rc in rq.values()),
        "each source set's CPUID requirement is read from its generator (VBMI for mk_evexperm2_rows.py, VPCLMULQDQ from mk_evexsh_rows.py's "
        "header), beside set AT's four: %d source sets" % len(rq))
    sp = os.path.join(HERE, "evexkw_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n",
        "the committed hwprobe/evexkw_ops.S is `--asm`'s output, byte for byte")
    print("mk_evexkw_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-op", "--summary", "--asm", "--bytes", "--population", "--check-population", "--selftest"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_evexkw_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
    if "--population" in a:
        print("POP = {")
        for mn, w in population().items():
            print('    "%s": %d,' % (mn, w))
        print("}")
        return 0
    if "--check-population" in a:
        got = population()
        print("mk_evexkw_rows --check-population: %s — %d mnemonics derived from the model, %d committed"
              % ("OK" if got == POP else "FAIL", len(got), len(POP)))
        return 0 if got == POP else 1
    if "--bytes" in a:
        sys.stdout.write(bytes_module())
        return 0
    build()
    if "--selftest" in a:
        return selftest()
    if "--summary" in a:
        print(summary())
        return 0
    if "--asm" in a:
        print(asm())
        return 0
    sys.stdout.write(header(plant="--plant" in a, plant_op="--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
