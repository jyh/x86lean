#!/usr/bin/env python3
"""hwprobe/mk_evexbcst_rows.py — D556 set BR (Z4-B): EMBEDDED BROADCAST, `{1toN}` on the memory source, for the 20
mnemonics the corpus uses it on unmasked (vpdpwssd 435 · vpmulld 60 · vpaddd 47 · vgf2p8affineqb 34 · vpxord 28 · vpord 18 ·
vpandd 17 · vpsubd 9 · vpternlogd 8 · vpandq 6 · vpminud 5 · vpxorq 3 · vpmaxud 2 · vpaddq · vandpd · vandps · vpminsd ·
vpsllq · vpunpcklqdq · vpdpbusd, 1 each: 679, D555's price page), at EVEX.128, .256 and .512, registers 0-15 and 16-31,
refereed by SILICON alone (x86isa implements no EVEX encoding, D481 §1). The model's form is `Op.evexb` (D556).

EVERY FUNCTION IS ANOTHER SET'S MEMORY FUNCTION WITH `{1toN}` ADDED. Each of the six families already has a set whose
memory rows silicon read (BF VNNI · AV the lane-reuse binaries · AU the logic spellings · BM GF(2) affine · BH ternary
logic · AW the shifts by imm8); this set takes every memory function of those sets for the 20 mnemonics, keeps its
registers, length and imm8, and appends `{1toN}` (N = len / the row's broadcast width, read from the MODEL's table,
`EvexOp.elem`, through `scripts/check_evex_elem.py`'s emitter — never typed here).

EVERY ROW IS DERIVED TWICE, and `build` refuses a row the two derivations disagree on:
  THE TEXTBOOK  the family's own `step`, on a buffer whose len/8 bytes at the address are the ONE element at the address
                replicated (the SDM's `IF (EVEX.b = 1) AND (SRC2 *is memory*) THEN … SRC2[31:0]` for every element).
  THE RULE      the family's own `step` on its REGISTER form, the element replicated in the source REGISTER: a broadcast
                from memory is the register form with that register's every element the element at the address.
                The buffer path and the register path of each family's textbook are different code.
Both lean on each family's arithmetic, which its own set's silicon already referees; what this set adds is the
broadcast, and silicon referees that.

THE FRAME is set AT's (`evexmov_probe.c`, its rows header renamed; the renamed copy is `evexbcst_probe*.c`). Its rows
header defines ZREQ_ECX7 = AVX512_VNNI (ECX[11]) | GFNI (ECX[8]), beside set AT's four EBX features (F, DQ, BW, VL), so a
part without all six REFUSES by CPUID, exit 3 (D446's arm). No form here has an alignment rule; a row runs at two aligned
addresses, at 0x48 past a 64-byte boundary, and with the ELEMENT crossing a 64-byte boundary (0x3E: a dword at bytes
62-65, a qword at 62-69). Every row is a RUN row and no row writes memory (the buffer is compared whole).
NOT READ: masked broadcast (wave Z2), a broadcast on a register source (that EVEX.b is rounding: Z4-R), an address but
the four offsets.

Usage: mk_evexbcst_rows.py [--plant | --plant-mem | --plant-op | --summary | --reach | --refuse-wrong | --asm |
                            --bytes | --widths | --selftest]
  --plant        flips bit 256 of one 512-bit row's expected destination (the lane-2 boundary): exactly that row disagrees
  --plant-mem    declares one byte of the broadcast element CHANGED: exactly that row must disagree (MEMORY)
  --plant-op     declares ONE instruction byte wrong: the probe must refuse to run (exit 2)
  --bytes        prints the BYTES block from clang (one assembly unit per form), for pasting
  --widths       prints the WIDTHS block from the model's table (one routed Lean elaboration), for pasting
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
from legs_ran import SETS  # noqa: E402  the sets that a leg may refuse (D775)
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros
import mk_evexvnni_rows as F_BF  # noqa: E402
import mk_evexa_rows as F_AV  # noqa: E402
import mk_evexb_rows as F_AU  # noqa: E402
import mk_evexgf_rows as F_BM  # noqa: E402
import mk_evexternlog_rows as F_BH  # noqa: E402
import mk_evexs_rows as F_AW  # noqa: E402
from evex_later import later  # noqa: E402  the names a later set reads (D595)

MID, REGS, REF = A.MID, A.REGS, A.REF

# The demand (D555's price page, the corpus's unmasked `{1toN}` instances by mnemonic): the population this set reads.
DEMAND = {"vpdpwssd": 435, "vpmulld": 60, "vpaddd": 47, "vgf2p8affineqb": 34, "vpxord": 28, "vpord": 18, "vpandd": 17,
          "vpsubd": 9, "vpternlogd": 8, "vpandq": 6, "vpminud": 5, "vpxorq": 3, "vpmaxud": 2, "vpaddq": 1, "vandpd": 1,
          "vandps": 1, "vpminsd": 1, "vpsllq": 1, "vpunpcklqdq": 1, "vpdpbusd": 1}

# Each family: (module, set, the op tuple's index of mnemonic, length, shape, the memory shape's value, the register
# shape's value, the source REGISTER's index in the register shape, the asm, how `step` takes memory).
FAMILIES = [
    (F_BF, "BF", 2, 3, 4, "m", "r", 7, 8, "buf"),
    (F_AV, "AV", 1, 2, 3, "m", "r", 6, 7, "buf"),
    (F_AU, "AU", 2, 3, 4, "m", "r", 7, 9, "buf"),
    (F_BM, "BM", 1, 2, 3, "m", "r", 6, 7, "buf"),
    (F_BH, "BH", 1, 2, 3, "m", "r", 6, 7, "buf"),
    (F_AW, "AW", 1, 3, 2, "im", "i", 5, 8, "seed"),
]
OFFS = [("a0", 0), ("a1", 3 * 64), ("mis", 64 + 8), ("x", 62)]
ZREQ_ECX7 = (1 << 11) | (1 << 8)
ZREQ_NAMES = {11: "AVX512_VNNI", 8: "GFNI"}
PLANT_ROW = "o_a_vpaddd_z_m_18_17_a0"
PLANT_MEM_ROW = "o_n_vpdpwssd_z_m_18_17_mis"


def model_widths():
    """{mnemonic: broadcast width} from the MODEL's table (`EvexOp.elem`), through check_evex_elem's emitter (one Lean
    elaboration, routed); a mnemonic whose rows disagree on a width, or have none, is refused."""
    import check_evex_elem as CE
    out = {}
    for mn, _mask, b, _repr, _wm in CE.emit():
        if b not in ("-", "noForm"):
            out.setdefault(mn, set()).add(int(b))
    bad = {m: v for m, v in out.items() if m in DEMAND and len(v) != 1}
    missing = sorted(set(DEMAND) - set(out))
    if bad or missing:
        raise SystemExit("⛔ the model's table gives no single broadcast width for %s %s" % (bad, missing))
    return {m: next(iter(out[m])) for m in DEMAND}


WIDTHS_FILE = os.path.join(HERE, "evexbcst_widths.py")
try:
    from evexbcst_widths import WIDTHS  # noqa: E402  GENERATED by `--widths` from the model; the selftest re-derives it
except ImportError:
    WIDTHS = {}


def credited():
    """The DEMAND mnemonics whose REGISTER-FILE form the census credits on its EVEX line, asked of `_decide` (the rule
    `evex_bcst_refusal` applies, and `mk_evexer_rows.credited`'s form): a broadcast can be credited only where the
    unbroadcast EVEX form is. ⭐ Row 280 (D575): this read four of `demand_census`' EVEX table readers by name, so a new
    register-file credit was invisible here; no DEMAND mnemonic moves (the 4 EVEX T-bound rows it also held are not in it)."""
    import demand_census as dc
    M = dc.model_mnemonics()
    return {m for m in DEMAND if dc._decide(m, dc.AVX512_REG, M)[2] == "silicon-evex"}


# ⭐ D595: a mnemonic whose EVEX credit came after this set was sealed is left out by name and read by the set that brought the credit (`evex_later.py`).
LATER = later("evexBcstTable")
IN = [m for m in DEMAND if m in credited() - LATER]
OUT = {m: "read by a later set (hwprobe/evex_later.py)" if m in LATER else "no EVEX credit unbroadcast (the census credits no EVEX form of it)"
       for m in DEMAND if m not in IN}
LETTER = {128: "x", 256: "y", 512: "z"}


def _relength(op, il, ia, ln):
    """A family memory function moved to another length: the length field, the name's length letter, the registers."""
    o = list(op)
    o[il] = ln
    o[0] = re.sub(r"_[xyz]_m_", "_%s_m_" % LETTER[ln], o[0], count=1)
    o[ia] = re.sub(r"%[xyz]mm(\d+)", lambda m: "%%%smm%s" % (LETTER[ln], m.group(1)), o[ia])
    return tuple(o)


# ⛔ D563 — THE SEALED POPULATION IS NOT RE-DERIVED BY A MERGE. Set AU's D530 (master, #273: "the logic ops' memory form at
# EVERY length the arm takes") APPENDED three memory functions of mnemonics IN at 128 bits with registers 16-31. This set
# already reads those mnemonics at 128 bits, at registers 0-15, by `_relength`. When master merged (5da954f), they entered this
# set's population unasked: 103 functions against the 100 that D556 sealed, declared and HELD on silicon. hwprobe read
# "100 declared, 103 functions", and a KeyError. They join only by a step of their own (declared bytes, the asm, both vendors'
# readings), never by a merge. `ops()` leaves them out BY NAME, and refuses if any of them is no longer derived, so this list
# cannot go stale silently.
AFTER_SEAL = {"o_b_vpandd_x_m_18_17": "AU D530", "o_b_vpord_x_m_18_17": "AU D530", "o_b_vpxord_x_m_18_17": "AU D530"}
AFTER_SEAL_SEEN = set()


def ops():
    """(fn, mnemonic, len, width, family, family op, asm). Every memory function of the family sets for the mnemonics IN;
    a (mnemonic, length) the family read no memory function at is the family's function at another length, moved
    (`_relength`: set AU read its logic memory forms at 256 and 512 only)."""
    out = []
    for M, _set, im, il, ish, mem, _reg, _src, ia, _how in FAMILIES:
        fam = [op for op in M.OPS if op[im] in IN and op[ish] == mem]
        for mn in sorted({op[im] for op in fam}):
            mine = [op for op in fam if op[im] == mn]
            have = {op[il] for op in mine}
            for ln in (128, 256, 512):
                if ln not in have:
                    mine.append(_relength(next(op for op in mine if op[il] == max(have)), il, ia, ln))
            for op in mine:
                w = WIDTHS.get(mn)
                if w is None:
                    continue
                if "o_" + op[0] in AFTER_SEAL:
                    AFTER_SEAL_SEEN.add("o_" + op[0])
                    continue
                ln, a = op[il], op[ia]
                assert a.count("(%rbx)") == 1, a
                out.append(("o_" + op[0], mn, ln, w, _set, op, a.replace("(%rbx)", "(%%rbx){1to%d}" % (ln // w))))
    names = [o[0] for o in out]
    assert len(names) == len(set(names)), "a moved function collides with a family function"
    assert not WIDTHS or AFTER_SEAL_SEEN == set(AFTER_SEAL), (
        "⛔ AFTER_SEAL names a function no family derives any more: %s. Re-read the list (D563)"
        % sorted(set(AFTER_SEAL) - AFTER_SEAL_SEEN))
    return out


OPS = ops()
FAM = {f[1]: f for f in FAMILIES}
BYTES = {}
try:
    from evexbcst_bytes import BYTES  # noqa: E402,F811  GENERATED by `--bytes`; the selftest re-derives it from clang
except ImportError:
    pass


def element(off, w, defect=None):
    """The ONE element the broadcast reads: w/8 bytes at the address (`defect == "low-byte"`: one byte, zero-extended)."""
    e = bytes(REF[MID + off:MID + off + w // 8])
    return e[:1] + bytes(len(e) - 1) if defect == "low-byte" else e


def textbook(op, regs, off, defect=None):
    """THE TEXTBOOK: the family's `step` on a buffer whose len/8 bytes at the address are the element replicated."""
    _fn, _mn, ln, w, fam, fop, _a = op
    M, _set, *_x, how = FAM[fam]
    e = element(off, w, defect)
    rep = (e * (ln // w))[: ln // 8]
    if defect == "no-bcast":
        rep = bytes(REF[MID + off:MID + off + ln // 8])
    if how == "seed":
        got = M.step(fop, regs, off, rep)
    else:
        buf = bytearray(REF)
        buf[MID + off:MID + off + ln // 8] = rep
        got = M.step(fop, regs, buf, off)
    return {r: bytes(v) for r, v in got[0].items()}, bytearray(REF)


def rule(op, regs, off):
    """THE RULE: the family's REGISTER form, the source register holding the element replicated over 512 bits."""
    _fn, _mn, ln, w, fam, fop, _a = op
    M, _set, im, il, ish, _mem, reg, isrc, _ia, how = FAM[fam]
    used = {fop[i] for i in range(len(fop)) if isinstance(fop[i], int) and fop[i] in REGS}
    r = next(x for x in ((3, 19, 1, 17) if all(u < 16 for u in used) else (19, 3, 17, 1)) if x not in used)
    rop = list(fop)
    rop[ish] = reg
    rop[isrc] = r
    seeds = dict(regs)
    seeds[r] = (element(off, w) * (512 // w))[:64]
    got = M.step(tuple(rop), seeds, 0, b"") if how == "seed" else M.step(tuple(rop), seeds, bytearray(REF), 0)
    out = {k: bytes(v) for k, v in got[0].items()}
    out[r] = bytes(regs[r])
    return out, bytearray(REF)


WRONG = [
    ("(a) the source read as a full vector, no broadcast", "no-bcast"),
    ("(b) the element read as its low byte only", "low-byte"),
]
ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')); refuses a row whose two derivations disagree."""
    ROWS.clear()
    for op in OPS:
        for tag, off in OFFS:
            rnd = random.Random("row_%s_%s" % (op[0], tag))
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = textbook(op, seeds, off)
            other = rule(op, seeds, off)
            if want[0] != other[0] or bytes(want[1]) != bytes(other[1]):
                raise SystemExit("⛔ the two derivations disagree on %s_%s" % (op[0], tag))
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, want))


def disagreements(defect):
    return [name for name, op, off, seeds, _f, want in ROWS if textbook(op, seeds, off, defect)[0] != want[0]]


def asm():
    out = ["/* hwprobe/evexbcst_ops.S — D556 set BR (Z4-B): embedded broadcast {1toN} on the memory source of the 20",
           "   mnemonics in demand, in set AT's frame (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read",
           "   back, RBX = an address in the probe's buffer. GENERATED by `mk_evexbcst_rows.py --asm`; its selftest refuses a",
           "   committed copy that differs, and the probe refuses the run unless each function's bytes are the ones declared. */",
           "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[6], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE", "AT(%s_at)" % fn,
                "        %-52s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexbcst_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "#define ZREQ_ECX7 0x%xu  /* D556: AVX512_VNNI ECX[11] and GFNI ECX[8], beside set AT's four EBX features */"
        % ZREQ_ECX7]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    dst = lambda op: op[5][{"BF": 5, "AV": 4, "AU": 5, "BM": 4, "BH": 4, "AW": 4}[op[4]]]
    for name, op, off, seeds, f, want in ROWS:
        o = bytearray(b"".join(bytes(want[0][r]) for r in REGS))
        if plant and name == PLANT_ROW:
            o[64 * REGS.index(dst(op)) + 32] ^= 1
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
    got = OA.encode_forms([op[6] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[6]])]
    if bad:
        raise SystemExit("⛔ the assembler refused %d forms (first: %s: %s)" % (len(bad), bad[0], got[OPS[0][6]]))
    return ('"""hwprobe/evexbcst_bytes.py — GENERATED by `mk_evexbcst_rows.py --bytes` (clang, one assembly unit '
            'per form).\nDo not edit: the selftest re-derives every entry from clang and refuses a difference."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[6]]) for op in OPS) + "}\n")


def widths_module():
    w = model_widths()
    return ('"""hwprobe/evexbcst_widths.py — GENERATED by `mk_evexbcst_rows.py --widths` from the MODEL\'s table\n'
            '(`EvexOp.elem`, Z4-0, through check_evex_elem.py\'s emitter). Do not edit: the selftest re-derives it."""\n'
            "WIDTHS = {\n" + "".join('    "%s": %d,\n' % (m, w[m]) for m in DEMAND) + "}\n")


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    if os.path.isfile(os.path.join(ROOT, ".lake", "build", "lib", "lean", "X86", "EvexElem.olean")):
        try:
            derived = model_widths()
            say(derived == WIDTHS, "the committed widths equal the model's table for all %d mnemonics (%s)"
                % (len(DEMAND), {m: derived[m] for m in list(DEMAND)[:4]}))
        except SystemExit as e:
            say(False, "the model's widths could not be read: %s" % e)
    else:
        print("  ◌ NOT RUN, declared: no built library here (a hwprobe runner builds no Lean); CI's build job compares "
              "the committed widths with the model's table (check_evex_elem.py A9)")
    say(set(IN) == {o[1] for o in OPS}, "every mnemonic in demand that the census credits at EVEX has functions "
        "(%d of %d); OUT, declared: %s" % (len({o[1] for o in OPS} & set(IN)), len(IN), OUT))
    say(sum(DEMAND.values()) == 679 and sum(DEMAND[m] for m in IN) == 677,
        "the demand sums to D555's unmasked broadcast count, 679, and the credited part to the price page's 677 (%d, %d)"
        % (sum(DEMAND.values()), sum(DEMAND[m] for m in IN)))
    # ⭐ D556 §6 (B4): the census's credit is exactly IN, and the typed DEMAND is the committed census's own broadcast bucket.
    import json
    import demand_census as dc
    tab = dc.evex_bcst_mnemonics()
    say(tab - LATER == set(IN) and LATER <= tab, "X86/Coverage.lean's `evexBcstTable` (the census's credit) is exactly IN and the later sets' %s: %d rows; only in the "
        "table %s; only IN %s" % (sorted(LATER), len(tab), sorted(tab - LATER - set(IN)), sorted(set(IN) - tab)))
    js = json.load(open(os.path.join(ROOT, "docs", "DEMAND-CENSUS.md.json"), encoding="utf-8"))
    user = sorted(c for c, k in dc.COLUMN_CLASS.items() if k != "kernel")
    got = {}
    for c in user:
        for mn, by in js[c]["miss_by_ext"].items():
            if by.get(dc.AVX512_BCST):
                got[mn] = got.get(mn, 0) + by[dc.AVX512_BCST]
    say(got == DEMAND, "DEMAND is the committed census's `%s` bucket over its %d userland columns (COLUMN_CLASS less the "
        "kernel): %d mnemonics, %d instances; differ: %s" % (dc.AVX512_BCST, len(user), len(got), sum(got.values()),
                                                           sorted(set(got.items()) ^ set(DEMAND.items()))[:4]))
    have = {(o[1], o[2]) for o in OPS}
    say(have == {(m, ln) for m in IN for ln in (128, 256, 512)},
        "every (mnemonic, length) IN has a function (%d of %d)" % (len(have), 3 * len(IN)))
    say(AFTER_SEAL_SEEN == set(AFTER_SEAL) and not (set(AFTER_SEAL) & {o[0] for o in OPS}),
        "the %d functions appended to a family after this set's seal are derived and left out by name (D563): %s"
        % (len(AFTER_SEAL), sorted(AFTER_SEAL)))
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[6] for op in OPS])
    bad = [op[0] for op in OPS if got[op[6]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    bs = {op[0]: bytes.fromhex(BYTES[op[0]]) for op in OPS if op[0] in BYTES}
    say(all(len(b) <= 8 for b in bs.values()), "every encoding fits the probe's 8-byte op slot")
    ll = {128: 0, 256: 1, 512: 2}
    say(bs and all(bs[op[0]][0] == 0x62 and (bs[op[0]][3] >> 5) & 3 == ll[op[2]] and (bs[op[0]][3] >> 4) & 1
                   for op in OPS if op[0] in bs),
        "every encoding is EVEX (62) with L'L its length and EVEX.b SET (P2 bit 4; %d)" % len(bs))
    # clang's encoding of the same text WITHOUT `{1toN}` differs from ours in EVEX.b alone (a moved function included)
    plain = {op[0]: re.sub(r"\{1to\d+\}", "", op[6]) for op in OPS}
    pg = OA.encode_forms(sorted(set(plain.values())))
    onlyb = [op[0] for op in OPS if op[0] in bs and all(c in "0123456789abcdef" for c in pg[plain[op[0]]])
             and (lambda x, y: len(x) == len(y) and x[:3] == y[:3] and x[3] ^ y[3] == 0x10 and x[4:] == y[4:])(
                 bs[op[0]], bytes.fromhex(pg[plain[op[0]]]))]
    say(len(onlyb) == len(OPS), "each function's bytes are its own text's without `{1toN}` with EVEX.b set and nothing "
        "else (%d of %d)" % (len(onlyb), len(OPS)))
    build()
    say(True, "every row's two derivations agree (the family textbook on a replicated buffer, and on its register form "
        "with the element in the register): %d rows" % len(ROWS))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    say(all(bytes(r[5][1]) == REF for r in ROWS), "no row writes memory (%d rows; the buffer is compared whole)" % len(ROWS))
    xs = [r for r in ROWS if r[2] == 62]
    say(xs and all((MID + 62) // 64 != (MID + 62 + r[1][3] // 8 - 1) // 64 for r in xs),
        "every `x` row's element crosses a 64-byte boundary (%d rows)" % len(xs))
    for p in (PLANT_ROW, PLANT_MEM_ROW):
        say(any(r[0] == p for r in ROWS), "the plant row %s exists" % p)
    gn = F_BM.guard_names()
    say(all(gn.get(b) == n for b, n in ZREQ_NAMES.items()) and ZREQ_ECX7 == sum(1 << b for b in ZREQ_NAMES),
        "the probe's ECX guard line prints bits 11 and 8 as AVX512_VNNI and GFNI (it prints %s)" % gn)
    try:
        committed = open(os.path.join(HERE, "evexbcst_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexbcst_ops.S equals `--asm`")
    wf = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    for out_, p in (("evexbcst_plant.out", PLANT_ROW), ("evexbcst_plant-mem.out", PLANT_MEM_ROW)):
        d_ = re.findall(r"grep -q '\^DIFF (o_\w+) [^']*' %s" % re.escape(out_), wf)
        say(d_ == [p], "hwprobe.yml's %s step names the plant row %s (it names %s)" % (out_, p, d_))
    r_ = re.findall(r"grep -q '\^REFUSED (o_\w+):' evexbcst_plant-op\.out", wf)
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    say(len(re.findall(r"mk_evexbcst_rows\.py --summary", wf)) == 1,
        "hwprobe.yml's referee derives its row count from the generator")
    say("legs-ran:" in wf and "evexbcst" in SETS, "hwprobe.yml carries the `legs-ran` job, and it asks this set (a run where every leg refused gives a notice)")
    print("✅ mk_evexbcst_rows selftest" if ok else "⛔ mk_evexbcst_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--widths" in sys.argv:
        sys.stdout.write(widths_module())
        return 0
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-44s %s" % (op[0], op[6]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-60s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-mem" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
