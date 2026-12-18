#!/usr/bin/env python3
"""hwprobe/mk_evexlo_rows.py — D580 set CB: the EVEX forms at registers 0-15, refereed as RENAMINGS of forms already refereed
at 16-31.

WHAT IT REFEREES. The model names a register by its half (`ZReg`), and every `EvexOp` arm reads and writes both halves the
same way, so a form at registers 1, 2 and 3 is its form at 17, 18 and 19 with the halves swapped. For a mnemonic no
committed function runs at registers 0-15, this asks a processor: the SOURCE, a committed xmm or ymm function at 16-31 that
its own set referees, and its TWIN, the same text with 17, 18 and 19 renamed to 1, 2 and 3 and encoded in EVEX, run on the
same seeds with the halves swapped. The twin's six registers, halves swapped back, its flags and its buffer must equal the
source's. No textbook is involved. x86isa refuses every EVEX encoding (D481 §1).

THE POPULATION (`POP`, written by `--population`, never typed): the mnemonics the census credits `silicon-evex` at the register
file that no committed function OUTSIDE this set runs in `AVX-512 (EVEX, no new state)`, judged by the census's own bucket
function, and that have a source. `--check-population` re-derives it. Nothing here needs a built model.

THE BYTES have two origins: clang's assembly of the twin's text (`{evex}`), and the source's committed bytes with the register
bits of the renaming cleared (`renamed`). The selftest requires the two to agree on every row.

Usage: mk_evexlo_rows.py [--plant | --plant-op | --summary | --asm | --bytes | --population | --check-population | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the frame, q()
import mk_evexk_rows as BWL  # noqa: E402  set BW: the k frame and its structs
import mk_evexkw_rows as KW  # noqa: E402  set BW-W: sources(), requires()
from evex_later import UNREAD_LOW  # noqa: E402  (D596 §6)

REGS = AT.REGS                                           # 1 2 3 17 18 19, in frame order
SWAP = {1: 17, 2: 18, 3: 19, 17: 1, 18: 2, 19: 3}

POP = (
    "vandnpd",
    "vandnps",
    "vandpd",
    "vandps",
    "vcvtpd2ps",
    "vcvttpd2dq",
    "vgf2p8affineqb",
    "vorpd",
    "vorps",
    "vpackssdw",
    "vpacksswb",
    "vpackusdw",
    "vpackuswb",
    "vpaddb",
    "vpaddd",
    "vpaddq",
    "vpaddsb",
    "vpaddsw",
    "vpaddusb",
    "vpaddusw",
    "vpaddw",
    "vpandnq",
    "vpandq",
    "vpavgb",
    "vpavgw",
    "vpmaddubsw",
    "vpmaddwd",
    "vpmaxsd",
    "vpmaxsw",
    "vpmaxub",
    "vpmaxuw",
    "vpminsd",
    "vpminsw",
    "vpminub",
    "vpminud",
    "vpminuw",
    "vpmulhrsw",
    "vpmulhuw",
    "vpmulhw",
    "vpmulld",
    "vpmullw",
    "vporq",
    "vpsadbw",
    "vpshufb",
    "vpslld",
    "vpslldq",
    "vpsllq",
    "vpsllvd",
    "vpsllw",
    "vpsrad",
    "vpsravd",
    "vpsraw",
    "vpsrld",
    "vpsrldq",
    "vpsrlq",
    "vpsrlvd",
    "vpsrlw",
    "vpsubb",
    "vpsubd",
    "vpsubq",
    "vpsubsb",
    "vpsubsw",
    "vpsubusb",
    "vpsubusw",
    "vpsubw",
    "vpunpckhbw",
    "vpunpckhdq",
    "vpunpckhqdq",
    "vpunpckhwd",
    "vpunpcklbw",
    "vpunpckldq",
    "vpunpcklqdq",
    "vpunpcklwd",
    "vpxorq",
    "vxorpd",
    "vxorps",
)


def low_bucket(mn, opnds):
    """is this text, encoded in EVEX, filed by the census in `AVX-512 (EVEX, no new state)`?"""
    import demand_census as dc
    return dc.isa_bucket(mn, opnds, evex=True) == dc.AVX512_NONEW


def committed_low():
    """the mnemonics some committed `.S` file OUTSIDE this set runs in that bucket (the census's own reader)."""
    import demand_census as dc
    return dc.evex_low_functions(exclude=("evexlo_ops.S",))


def dc_low(names):
    """the names the census credits in that bucket"""
    import demand_census as dc
    M = dc.model_mnemonics()
    return [m for m in names if dc._decide(m, dc.AVX512_NONEW, M)[2] == "silicon-evex"]


def pick(src):
    """[(shape, source)]: the first register form and the first memory form, in file order, whose vector registers are all
    xmm or ymm and all 17-19."""
    out = {}
    for s in src:
        regs = re.findall(r"%([a-z]+)(\d*)", s[2].replace("(%rbx)", ""))
        if not KW.usable(s[2]) or not regs or any(c not in ("xmm", "ymm") or int(n) < 16 for c, n in regs):
            continue
        out.setdefault("m" if "(%rbx)" in s[2] else "r", s)
    return sorted(out.items(), reverse=True)


def population(unread=frozenset(UNREAD_LOW)):
    """The sealed population: credited, run there by no other set, and not declared unread (`evex_later.UNREAD_LOW`, D596 §6)."""
    import demand_census as dc
    M = dc.model_mnemonics()
    cred = {m for m, v in dc.evex_credits(M).items() if any(e == dc.AVX512_REG and c == "silicon-evex" for e, c, _r in v)}
    src = KW.sources()
    return tuple(sorted(m for m in cred - committed_low() - set(unread) if pick(src.get(m, []))))


def rename(text):
    return re.sub(r"%([xy]mm)(1[789])", lambda m: "%%%s%d" % (m.group(1), int(m.group(2)) - 16), text)


def renamed(hexs):
    """the source's bytes with every vector register's bit 4 cleared: P0's inverted R' and X, and P2's inverted V', set."""
    b = bytearray.fromhex(hexs)
    if b[0] != 0x62:
        raise SystemExit("⛔ not an EVEX encoding: %s" % hexs)
    b[1] |= 0x50
    b[3] |= 0x08
    return b.hex()


def ops():
    """(row name, mnemonic, shape, source text, source bytes, twin text, source file:function)."""
    src, out = KW.sources(), []
    for mn in POP:
        for shape, s in pick(src.get(mn, [])):
            out.append(("lo_%s_%s" % (mn, shape), mn, shape, "%s %s" % (mn, s[2]), s[3], "%s %s" % (mn, rename(s[2])),
                        "%s:%s" % (s[0], s[1])))
    return out


OPS = ops()
PLANT_ROW = next((o[0] for o in OPS if o[1] == "vpmulhrsw" and o[2] == "r"), None)
ROWS = []


def build():
    """(op, source seeds, twin seeds, kseed, flags): the twin's seeds are the source's with the halves swapped."""
    ROWS.clear()
    rnd = random.Random(5801)
    for op in OPS:
        z = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
        ROWS.append((op, z, {r: z[SWAP[r]] for r in REGS}, [rnd.getrandbits(64) for _ in range(8)], 0x8d5 if rnd.getrandbits(1) else 0))


def asm():
    out = ["/* hwprobe/evexlo_ops.S — D580 set CB: for each mnemonic no other committed function runs at registers 0-15, a form at",
           "   16-31 that its own set referees (_h) and its renaming to 1, 2 and 3 (_l), in set BW's frame, run by",
           "   evexlo_probe.c. GENERATED by `mk_evexlo_rows.py --asm`; its selftest refuses a committed copy that differs, and the",
           "   probe refuses the run unless each function's bytes are the ones declared here. */", "", BWL.frame()]
    for op in OPS:
        for suf, text, bs in (("_h", op[3], op[4]), ("_l", "{evex} " + op[5], BYTES[op[0]])):
            out += ["FN(%s%s)" % (op[0], suf), "        PRE", "AT(%s%s_at)" % (op[0], suf),
                    "        %-52s/* %s */" % (text, " ".join(bs[j:j + 2] for j in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexlo_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on), "#include <stdint.h>"] + BWL.structs()
    out += ["struct lorow { const char *name; kzfn fh, fl; unsigned f; uint64_t zh[48], zl[48], k[8]; unsigned rebx7, recx7; };"]
    for op in OPS:
        for suf in ("_h", "_l"):
            out += ["void %s%s(struct kzio *, unsigned char *);" % (op[0], suf), "extern const unsigned char %s%s_at[];" % (op[0], suf)]
    out.append("static const struct lorow LOROWS[] = {")
    for op, zh, zl, k, f in ROWS:
        rb, rc = KW.requires(op[6].split(":")[0])
        z2 = zh if plant and op[0] == PLANT_ROW else zl          # the plant: the twin on UNSWAPPED seeds
        out.append('  {"%s", %s_h, %s_l, 0x%03x, {%s}, {%s}, {%s}, 0x%08xu, 0x%08xu},' % (
            op[0], op[0], op[0], f, AT.q(b"".join(zh[r] for r in REGS)), AT.q(b"".join(z2[r] for r in REGS)),
            ", ".join("0x%016xULL" % x for x in k), rb, rc))
    out += ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(OPS):
        for suf, bs in (("_h", op[4]), ("_l", BYTES[op[0]])):
            bb = bytearray.fromhex(bs)
            if plant_op and i == 0 and suf == "_l":
                bb[-1] ^= 1
            out.append('  {"%s%s", %s%s_at, %d, {%s}},' % (op[0], suf, op[0], suf, len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(out + ["};"]) + "\n"


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms(["{evex} " + op[5] for op in OPS])
    return "\n".join(["BYTES = {"] + ['    "%s": "%s",' % (op[0], got["{evex} " + op[5]]) for op in OPS] + ["}", ""])


# clang's encoding of every twin's text, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "lo_vandnpd_r": "62f1f52855d3",
    "lo_vandnpd_m": "62f1f5285513",
    "lo_vandnps_r": "62f1742855d3",
    "lo_vandnps_m": "62f174285513",
    "lo_vandpd_r": "62f1f52854d3",
    "lo_vandpd_m": "62f1f5285413",
    "lo_vandps_r": "62f1742854d3",
    "lo_vandps_m": "62f174285413",
    "lo_vcvtpd2ps_r": "62f1fd285aca",
    "lo_vcvtpd2ps_m": "62f1fd485a0b",
    "lo_vcvttpd2dq_r": "62f1fd28e6ca",
    "lo_vcvttpd2dq_m": "62f1fd48e60b",
    "lo_vgf2p8affineqb_r": "62f3f508ced310",
    "lo_vgf2p8affineqb_m": "62f3f508ce1300",
    "lo_vorpd_r": "62f1f52856d3",
    "lo_vorpd_m": "62f1f5285613",
    "lo_vorps_r": "62f1742856d3",
    "lo_vorps_m": "62f174285613",
    "lo_vpackssdw_r": "62f175286bd3",
    "lo_vpackssdw_m": "62f175286b13",
    "lo_vpacksswb_r": "62f1752863d3",
    "lo_vpacksswb_m": "62f175286313",
    "lo_vpackusdw_r": "62f275282bd3",
    "lo_vpackusdw_m": "62f275282b13",
    "lo_vpackuswb_r": "62f1752867d3",
    "lo_vpackuswb_m": "62f175286713",
    "lo_vpaddb_r": "62f17528fcd3",
    "lo_vpaddb_m": "62f17528fc13",
    "lo_vpaddd_r": "62f17528fed3",
    "lo_vpaddd_m": "62f17528fe13",
    "lo_vpaddq_r": "62f1f528d4d3",
    "lo_vpaddq_m": "62f1f528d413",
    "lo_vpaddsb_r": "62f17528ecd3",
    "lo_vpaddsb_m": "62f17528ec13",
    "lo_vpaddsw_r": "62f17528edd3",
    "lo_vpaddsw_m": "62f17528ed13",
    "lo_vpaddusb_r": "62f17528dcd3",
    "lo_vpaddusb_m": "62f17528dc13",
    "lo_vpaddusw_r": "62f17528ddd3",
    "lo_vpaddusw_m": "62f17528dd13",
    "lo_vpaddw_r": "62f17528fdd3",
    "lo_vpaddw_m": "62f17528fd13",
    "lo_vpandnq_r": "62f1f508dfd3",
    "lo_vpandnq_m": "62f1f508df13",
    "lo_vpandq_r": "62f1f508dbd3",
    "lo_vpandq_m": "62f1f508db13",
    "lo_vpavgb_r": "62f17528e0d3",
    "lo_vpavgb_m": "62f17528e013",
    "lo_vpavgw_r": "62f17528e3d3",
    "lo_vpavgw_m": "62f17528e313",
    "lo_vpmaddubsw_r": "62f2752804d3",
    "lo_vpmaddubsw_m": "62f275280413",
    "lo_vpmaddwd_r": "62f17528f5d3",
    "lo_vpmaddwd_m": "62f17528f513",
    "lo_vpmaxsd_r": "62f275283dd3",
    "lo_vpmaxsd_m": "62f275283d13",
    "lo_vpmaxsw_r": "62f17528eed3",
    "lo_vpmaxsw_m": "62f17528ee13",
    "lo_vpmaxub_r": "62f17528ded3",
    "lo_vpmaxub_m": "62f17528de13",
    "lo_vpmaxuw_r": "62f275283ed3",
    "lo_vpmaxuw_m": "62f275283e13",
    "lo_vpminsd_r": "62f2752839d3",
    "lo_vpminsd_m": "62f275283913",
    "lo_vpminsw_r": "62f17528ead3",
    "lo_vpminsw_m": "62f17528ea13",
    "lo_vpminub_r": "62f17528dad3",
    "lo_vpminub_m": "62f17528da13",
    "lo_vpminud_r": "62f275283bd3",
    "lo_vpminud_m": "62f275283b13",
    "lo_vpminuw_r": "62f275283ad3",
    "lo_vpminuw_m": "62f275283a13",
    "lo_vpmulhrsw_r": "62f275280bd3",
    "lo_vpmulhrsw_m": "62f275280b13",
    "lo_vpmulhuw_r": "62f17528e4d3",
    "lo_vpmulhuw_m": "62f17528e413",
    "lo_vpmulhw_r": "62f17528e5d3",
    "lo_vpmulhw_m": "62f17528e513",
    "lo_vpmulld_r": "62f2752840d3",
    "lo_vpmulld_m": "62f275284013",
    "lo_vpmullw_r": "62f17528d5d3",
    "lo_vpmullw_m": "62f17528d513",
    "lo_vporq_r": "62f1f508ebd3",
    "lo_vporq_m": "62f1f508eb13",
    "lo_vpsadbw_r": "62f17528f6d3",
    "lo_vpsadbw_m": "62f17528f613",
    "lo_vpshufb_r": "62f2752800d3",
    "lo_vpshufb_m": "62f275280013",
    "lo_vpslld_r": "62f16d2872f105",
    "lo_vpslld_m": "62f16d28723305",
    "lo_vpslldq_r": "62f16d2873f905",
    "lo_vpslldq_m": "62f16d28733b05",
    "lo_vpsllq_r": "62f1ed2873f105",
    "lo_vpsllq_m": "62f1ed28733305",
    "lo_vpsllvd_r": "62f2752847d3",
    "lo_vpsllw_r": "62f16d2871f105",
    "lo_vpsllw_m": "62f16d28713305",
    "lo_vpsrad_r": "62f16d2872e105",
    "lo_vpsrad_m": "62f16d28722305",
    "lo_vpsravd_r": "62f2752846d3",
    "lo_vpsraw_r": "62f16d2871e105",
    "lo_vpsraw_m": "62f16d28712305",
    "lo_vpsrld_r": "62f16d2872d105",
    "lo_vpsrld_m": "62f16d28721305",
    "lo_vpsrldq_r": "62f16d2873d905",
    "lo_vpsrldq_m": "62f16d28731b05",
    "lo_vpsrlq_r": "62f1ed2873d105",
    "lo_vpsrlq_m": "62f1ed28731305",
    "lo_vpsrlvd_r": "62f2752845d3",
    "lo_vpsrlw_r": "62f16d2871d105",
    "lo_vpsrlw_m": "62f16d28711305",
    "lo_vpsubb_r": "62f17528f8d3",
    "lo_vpsubb_m": "62f17528f813",
    "lo_vpsubd_r": "62f17528fad3",
    "lo_vpsubd_m": "62f17528fa13",
    "lo_vpsubq_r": "62f1f528fbd3",
    "lo_vpsubq_m": "62f1f528fb13",
    "lo_vpsubsb_r": "62f17528e8d3",
    "lo_vpsubsb_m": "62f17528e813",
    "lo_vpsubsw_r": "62f17528e9d3",
    "lo_vpsubsw_m": "62f17528e913",
    "lo_vpsubusb_r": "62f17528d8d3",
    "lo_vpsubusb_m": "62f17528d813",
    "lo_vpsubusw_r": "62f17528d9d3",
    "lo_vpsubusw_m": "62f17528d913",
    "lo_vpsubw_r": "62f17528f9d3",
    "lo_vpsubw_m": "62f17528f913",
    "lo_vpunpckhbw_r": "62f1752868d3",
    "lo_vpunpckhbw_m": "62f175286813",
    "lo_vpunpckhdq_r": "62f175286ad3",
    "lo_vpunpckhdq_m": "62f175286a13",
    "lo_vpunpckhqdq_r": "62f1f5286dd3",
    "lo_vpunpckhqdq_m": "62f1f5286d13",
    "lo_vpunpckhwd_r": "62f1752869d3",
    "lo_vpunpckhwd_m": "62f175286913",
    "lo_vpunpcklbw_r": "62f1752860d3",
    "lo_vpunpcklbw_m": "62f175286013",
    "lo_vpunpckldq_r": "62f1752862d3",
    "lo_vpunpckldq_m": "62f175286213",
    "lo_vpunpcklqdq_r": "62f1f5286cd3",
    "lo_vpunpcklqdq_m": "62f1f5286c13",
    "lo_vpunpcklwd_r": "62f1752861d3",
    "lo_vpunpcklwd_m": "62f175286113",
    "lo_vpxorq_r": "62f1f508efd3",
    "lo_vpxorq_m": "62f1f508ef13",
    "lo_vxorpd_r": "62f1f52857d3",
    "lo_vxorpd_m": "62f1f5285713",
    "lo_vxorps_r": "62f1742857d3",
    "lo_vxorps_m": "62f174285713",
}


def summary():
    return ("rows %d functions %d plant %s plant-op %s_l\n" % (len(ROWS), 2 * len(OPS), PLANT_ROW, OPS[0][0])
            + "set CB: %d mnemonics, %d register and %d memory forms, each beside its source at registers 16-31"
            % (len(POP), sum(o[2] == "r" for o in OPS), sum(o[2] == "m" for o in OPS)))


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and bool(cond)

    build()
    arm(len(POP) > 0 and {o[1] for o in OPS} == set(POP) and len({o[0] for o in OPS}) == len(OPS) == len(ROWS),
        "every mnemonic of POP has a row, names distinct (%d mnemonics, %d rows)" % (len(POP), len(ROWS)))
    arm(POP == population(), "POP is what the census and the committed .S files derive today")
    arm(set(population(())) - set(POP) == set(UNREAD_LOW) and not dc_low(UNREAD_LOW), "the names declared unread at registers 0-15 are exactly the ones a later credit "
        "would add here, and the census credits none of them there (%s)" % ", ".join(sorted(UNREAD_LOW)))
    arm(sorted(BYTES) == sorted(o[0] for o in OPS), "BYTES has exactly one entry per row")
    arm(all(renamed(o[4]) == BYTES.get(o[0]) for o in OPS),
        "clang's twin bytes equal the source's with every register's bit 4 cleared, on all %d rows" % len(OPS))
    arm(all(low_bucket(o[1], o[5]) and not low_bucket(o[1], o[3]) for o in OPS),
        "the census files every twin in `EVEX, no new state`, and no source")
    arm(all(zl[r] == zh[SWAP[r]] and zh[r] != zl[r] for _o, zh, zl, _k, _f in ROWS for r in REGS),
        "every twin's seeds are its source's with the halves swapped, and the two halves differ")
    arm(PLANT_ROW is not None, "the plant is a vpmulhrsw row (%s), the one with demand here" % PLANT_ROW)
    import oracle_availability as OA
    try:
        got = OA.encode_forms(["{evex} " + o[5] for o in OPS])
        arm(all(got["{evex} " + o[5]] == BYTES[o[0]] for o in OPS), "clang re-assembles every twin's text to its BYTES entry")
    except (Exception, SystemExit) as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % str(e)[:80])
    h0 = header().split("\n")[1:]
    for kw, nm in (("plant", PLANT_ROW), ("plant_op", OPS[0][0] + "_l")):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        arm(len(h0) == len(hp) and len(diff) == 1 and '"%s"' % nm in diff[0], "--%s changes exactly one line, %s's" % (kw.replace("_", "-"), nm))
    sp = os.path.join(HERE, "evexlo_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexlo_ops.S is `--asm`'s output, byte for byte")
    print("mk_evexlo_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-op", "--summary", "--asm", "--bytes", "--population", "--check-population", "--selftest"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_evexlo_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
    if "--population" in a:
        print("\n".join(["POP = ("] + ['    "%s",' % m for m in population()] + [")"]))
        return 0
    if "--check-population" in a:
        got = population()
        print("mk_evexlo_rows --check-population: %s — %d derived, %d committed" % ("OK" if got == POP else "FAIL", len(got), len(POP)))
        return 0 if got == POP else 1
    if "--bytes" in a:
        sys.stdout.write(bytes_module())
        return 0
    if "--selftest" in a:
        return selftest()
    build()
    if "--summary" in a:
        print(summary())
    elif "--asm" in a:
        print(asm())
    else:
        sys.stdout.write(header("--plant" in a, "--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
