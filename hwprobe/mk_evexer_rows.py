#!/usr/bin/env python3
"""hwprobe/mk_evexer_rows.py — D557 set BS (Z4-R): EMBEDDED ROUNDING, `{er}` (`{rn-sae}`, `{rd-sae}`, `{ru-sae}`,
`{rz-sae}`) on the REGISTER forms of the 20 FP mnemonics in demand that the census credits at EVEX, at EVEX.512, registers
0-15 and 16-31, refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1). Every function is set BC's
(D494, `mk_evexfp_rows.py`) EVEX.512 register function with the rounding token inserted; nothing else in its bytes moves
but EVEX.b and EVEX.L'L, which the selftest reads on every function. The probe is set BC's (`evexfp_probe.c`, MXCSR in
and MXCSR expected), its rows header renamed and SIGFPE added to its fault handler, so an #XM would be a FAULT row and
never a dead run.

WHAT IS WRITTEN HERE, from the SDM's EVEX.b-on-register rule and independently of the model, is what `{er}` adds: the
rounding control is the instruction's (MXCSR.RC is ignored), and every exception is SUPPRESSED (no flag written, no #XM,
the masked response). Each ELEMENT is computed by set BC's lane rule at that rounding control (set AF's, AG's and AI's
rules, refereed at VEX), and `build` refuses a row on which any element differs from that set's SECOND derivation
(`tb_lane`'s exact rounding, `lane_textbook`). ⚠️ The same independence limit as set BC: the lane rules share their
provenance with the model, and every row runs on a processor.

Per function, three rows. Each row's expected MXCSR is its INPUT MXCSR:
  m  moderate values that round inexactly (so the four modes differ), MXCSR.RC set to ANOTHER mode;
  x  set BC's designed specials in the top 128-bit lane (an SNaN or an inexact-integer element that raises a flag), with
     EVERY exception UNMASKED in MXCSR (without SAE this is #XM) and MXCSR.RC another mode;
  k  moderate inexact values, the six sticky flags PRE-SET in MXCSR (SAE keeps them), MXCSR.RC another mode.
The wrong models (D557 §3): w1 MXCSR.RC rounds; w2 the flags are written; w3 an unmasked exception raises #XM; w4 always
nearest; w5 the sticky flags are cleared. Each must disagree on rows it names, and only within its declared reach.

Usage: mk_evexer_rows.py [--plant | --plant-op | --asm | --bytes | --summary | --refuse-wrong | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexfp_rows as BC  # noqa: E402  set BC: the functions, the lane rules, both derivations, the frame
from evex_later import later  # noqa: E402  the names a later set reads (D595)

MID, REGS, REF = BC.MID, BC.REGS, BC.REF
# The demand: the corpus's unmasked `{r?-sae}` uses through the census pipeline (D557 §1; 797 over 24 mnemonics), every
# name listed. The selftest checks its sum, that IN's part is 783, and that the committed census's rounding bucket
# (D557 §7) equals it name by name.
DEMAND = {"vfmadd213pd": 184, "vfmadd231pd": 87, "vfmadd213ps": 82, "vmulpd": 71, "vmulps": 56, "vsubps": 47,
          "vaddpd": 41, "vsubpd": 41, "vaddps": 37, "vfmadd231ps": 34, "vfnmadd231pd": 20, "vfnmadd231ps": 19,
          "vfmsub213pd": 14, "vfnmadd213ps": 12, "vfnmadd213pd": 11, "vfmsub213ps": 10, "vfmsub231pd": 6, "vscalefpd": 6,
          "vfmsub231ps": 5, "vscalefps": 5, "vcvtdq2ps": 4, "vcvtpd2ps": 2, "vdivps": 2, "vdivpd": 1}
RCS = (("rn", 0), ("rd", 1), ("ru", 2), ("rz", 3))     # MXCSR.RC's encoding, which EVEX.L'L carries for {er}
REGSETS = ((17, 18, 19), (1, 2, 3))
PLANT_ROW = "er_vfmadd213pd_z_17_18_19_rn_m"
ALL_UNMASKED = 0x0000                                   # masks 12:7 clear
STICKY = 0x003f


def credited():
    """The mnemonics whose REGISTER-FILE form the census credits on its EVEX line (`_decide`'s own reading, D556 §6)."""
    import demand_census as dc
    M = dc.model_mnemonics()
    return {m for m in DEMAND if dc._decide(m, dc.AVX512_REG, M)[2] == "silicon-evex"}


IN = [m for m in DEMAND if m in credited() - later("evexRndTable")]
OUT = {m: "no EVEX credit at the register file (vscalef*: no row; vdiv*: A8 does not take VDIV, D494 §2.1)"
       for m in DEMAND if m not in IN}


def ops():
    """(fn, mnemonic, 512, "r", regs, asm, rc name, rc, base) — `base` is set BC's function, whose first six fields these
    repeat, so set BC's textbook steps it unchanged."""
    out = []
    for mn in IN:
        for base in BC.OPS:
            _bfn, bmn, ln, src, regs, a = base
            if bmn != mn or ln != 512 or src != "r" or tuple(regs) not in [rs[:len(regs)] for rs in REGSETS]:
                continue
            m = re.fullmatch(r"(\S+) (.*)", a)
            for rcn, rc in RCS:
                fn = "er_%s_z_%s_%s" % (mn, "_".join(str(x) for x in regs), rcn)
                out.append((fn, mn, ln, src, regs, "%s {%s-sae}, %s" % (m.group(1), rcn, m.group(2)), rcn, rc, base))
    return out


OPS = ops()
try:
    from evexer_bytes import BYTES  # noqa: E402  GENERATED by `--bytes` (clang); the selftest re-assembles every form
except ImportError:
    BYTES = {}


def view(mx, rc):
    """The MXCSR the plain form runs under: RC := rc, every mask set, every other bit kept (D557 §2)."""
    return (mx & ~0x6000 & 0xffff) | (rc << 13) | 0x1f80


ROWS = []   # (name, op, seeds, f, mx, want=(regs', wmx), plain flags)
SECOND = {"checked": 0, "silent": 0}


def textbook(op, seeds, mx, defect=None):
    """THE TEXTBOOK of one {er} row: (regs', MXCSR') or "FAULT". Set BC's step of the base function on the view, its
    flags discarded (SAE). `defect` is a wrong model's name."""
    base, rc = op[8], op[7]
    use = (mx >> 13) & 3 if defect == "w1" else (0 if defect == "w4" else rc)
    regs, mxo = BC.step(base, seeds, bytearray(REF), 0, view(mx, use))
    fl = mxo & STICKY
    if defect == "w3" and fl & ~(mx >> 7) & STICKY:
        return "FAULT"
    if defect == "w2":
        return regs, mx | fl
    if defect == "w5":
        return regs, mx & ~STICKY
    return regs, mx


def build():
    ROWS.clear()
    SECOND.update(checked=0, silent=0)
    rnd = random.Random(5570)
    for fidx, op in enumerate(OPS):
        _fn, mn, ln, src, rr, _a, _rcn, rc, base = op
        fam, det, w = BC.parse(mn)
        sw, dw, n, sbits, _rb = BC.geom(mn, ln)
        ntop = max(1, n * 128 // ln)
        other = [(rc + 1) % 4, (rc + 2) % 4, (rc + 3) % 4]
        for tag, mx in (("m", 0x1f80 | (other[0] << 13)), ("x", ALL_UNMASKED | (other[1] << 13)),
                        ("k", 0x1f80 | STICKY | (other[2] << 13))):
            seeds = {r: bytearray(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            nops = 1 if fam == "cv" else (2 if fam == "ar" else 3)
            key = det if fam == "cv" else w
            vals = [BC.designed(mn, rnd, n, ntop, k == 0) if tag == "x" else
                    [BC.moderate(rnd, key, inexact=True) for _ in range(n)] for k in range(nops)]
            places = [rr[1]] if fam == "cv" else ([rr[1], rr[2]] if fam == "ar" else [rr[0], rr[1], rr[2]])
            for where, xs in zip(places, vals):
                nb = sbits if fam == "cv" else ln
                hi = BC.ival(seeds[where]) & ~((1 << nb) - 1)
                seeds[where][:] = (hi | BC.pack(xs, sw)).to_bytes(64, "little")
            seeds = {r: bytes(v) for r, v in seeds.items()}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            want = textbook(op, seeds, mx)
            plain = BC.step(base, seeds, bytearray(REF), 0, view(mx, rc))[1] & STICKY
            for i, a in enumerate(BC.operands(base, seeds, bytearray(REF), 0)):
                v, g = BC.lane(mn, rc, i, a)
                tv, tg = BC.second(mn, rc, i, a)
                if tv is None and tg is None:
                    SECOND["silent"] += 1
                    continue
                SECOND["checked"] += 1
                if (tv is not None and tv != v & ((1 << dw) - 1)) or (tg is not None and tg != g):
                    raise SystemExit("⛔ build REFUSES %s_%s element %d: the rule gives (%x, %x), its set's second "
                                     "derivation (%s, %s)" % (op[0], tag, i, v, g, tv, tg))
            ROWS.append(("%s_%s" % (op[0], tag), op, seeds, f, mx, want, plain))


def disagreements(defect):
    return [name for name, op, seeds, _f, mx, want, _p in ROWS if textbook(op, seeds, mx, defect) != want]


WRONG = [  # (name, what, the rows it may reach: a predicate on (row tag, rc, plain flags))
    ("w1", "MXCSR.RC rounds, not the instruction's", lambda t, rc, fl: True),
    ("w2", "the flags are written (no SAE)", lambda t, rc, fl: fl != 0),
    ("w3", "an unmasked exception raises #XM (no SAE)", lambda t, rc, fl: t == "x" and fl != 0),
    ("w4", "always nearest", lambda t, rc, fl: rc != 0),
    ("w5", "the sticky flags are cleared", lambda t, rc, fl: t == "k"),
]


def asm():
    out = ["/* hwprobe/evexer_ops.S — D557 set BS (Z4-R): embedded rounding {er} on set BC's EVEX.512 register functions,",
           "   in evexfp_probe.c's frame (set BC's: MXCSR loaded from the frame just before the instruction, stored just",
           "   after it, restored to 0x1F80). GENERATED by `mk_evexer_rows.py --asm`; its selftest refuses a committed copy",
           "   that differs, and the probe refuses the run unless each function's bytes are the declared ones. */",
           "", BC.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[5], BYTES.get(op[0], "")
        out += ["FN(%s)" % fn, "        PRE",
                "AT(%s_at)" % fn, "        %-50s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))),
                "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexer_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on),
        "/* D557: no ZREQ_ECX7 -- set BS needs only set AT's four EBX features (AVX512F + VL) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, seeds, f, mx, want, _p in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            k = 64 * REGS.index(op[4][0])
            o = o[:k] + bytes([o[k] ^ 1]) + o[k + 1:]
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, 0x%04x, 0x%04x, {%s}, {%s}, 0, 0, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], 0, f, mx, want[1], BC.A.q(z), BC.A.q(o), BC.A.q(bytes(64)), MID, 0,
                      BC.A.q(bytes(64))))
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
    got = OA.encode_forms([op[5] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[5]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    lines = ['"""hwprobe/evexer_bytes.py — GENERATED by `mk_evexer_rows.py --bytes` (clang, one unit per form). Do not edit."""',
             "BYTES = {"]
    lines += ['    "%s": "%s",' % (op[0], got[op[5]]) for op in OPS]
    return "\n".join(lines + ["}", ""])


def p2(hexs):
    """EVEX's third payload byte (z L'L b V' aaa) and every other byte of an encoding."""
    b = bytes.fromhex(hexs)
    i = b.index(0x62)
    return b[i + 3], b[:i + 3] + b[i + 4:]


def selftest():
    import oracle_availability as OA
    build()
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ✖ ") + what)
        ok = ok and bool(good)
    say(sum(DEMAND.values()) == 797 and sum(DEMAND[m] for m in IN) == 783 and len(IN) == 20,
        "the demand sums to D557 §1's 797 over %d mnemonics, and the part the census credits at EVEX to 783 over 20 "
        "(%d, %d over %d); OUT, declared: %s" % (len(DEMAND), sum(DEMAND.values()), sum(DEMAND[m] for m in IN), len(IN),
                                                sorted(OUT)))
    # ⭐ D557 §7: the census's credit is exactly IN, and the typed DEMAND is the committed census's rounding bucket.
    import json
    import demand_census as dc
    tab = dc.evex_rnd_mnemonics()
    tab -= later("evexRndTable")                    # a later set reads them (D595)
    say(tab == set(IN), "X86/Coverage.lean's `evexRndTable` (the census's credit) is exactly IN: %d rows; only in the "
        "table %s; only IN %s" % (len(tab), sorted(tab - set(IN)), sorted(set(IN) - tab)))
    js = json.load(open(os.path.join(ROOT, "docs", "DEMAND-CENSUS.md.json"), encoding="utf-8"))
    user = sorted(c for c, k in dc.COLUMN_CLASS.items() if k != "kernel")
    got = {}
    for c in user:
        for mn, by in js[c]["miss_by_ext"].items():
            if by.get(dc.AVX512_RND):
                got[mn] = got.get(mn, 0) + by[dc.AVX512_RND]
    say(got == DEMAND, "DEMAND is the committed census's `%s` bucket over its %d userland columns (COLUMN_CLASS less the "
        "kernel): %d mnemonics, %d instances; differ: %s" % (dc.AVX512_RND, len(user), len(got), sum(got.values()),
                                                           sorted(set(got.items()) ^ set(DEMAND.items()))[:4]))
    have = {(o[1], o[6], tuple(o[4])) for o in OPS}
    want_fns = {(m, rcn, rs[:2 if BC.parse(m)[0] == "cv" else 3]) for m in IN for rcn, _ in RCS for rs in REGSETS}
    say(have == want_fns, "every IN mnemonic has a function at each of the 4 rounding controls and both register sets "
        "(%d functions)" % len(OPS))
    say(len(ROWS) == 3 * len(OPS), "three rows a function: %d" % len(ROWS))
    say(SECOND["checked"] > 0, "set BC's second derivation agrees with the lane rule on every element where it has a say "
        "(%d checked, %d silent)" % (SECOND["checked"], SECOND["silent"]))
    say(all(want[1] == mx for _n, _o, _s, _f, mx, want, _p in ROWS), "every row's expected MXCSR is its input MXCSR (SAE)")
    xs = [r for r in ROWS if r[0].endswith("_x")]
    say(all(r[4] & 0x1f80 == 0 and r[6] != 0 for r in xs),
        "every x row runs with every exception UNMASKED and the plain form would raise a flag there (%d of %d)"
        % (sum(1 for r in xs if r[6] != 0), len(xs)))
    say(all((r[4] >> 13) & 3 != r[1][7] for r in ROWS), "on every row MXCSR.RC is a mode OTHER than the instruction's")
    diffm = sum(1 for op in OPS if op[6] == "rn" and any(
        r[5][0] != textbook(op2, r[2], r[4])[0] for r in ROWS if r[1] is op
        for op2 in OPS if op2[1] == op[1] and op2[4] == op[4] and op2[6] == "rz"))
    say(diffm > 0, "the modes are told apart: %d functions read differently at rz than at rn on the same rows" % diffm)
    for name, what, reach in WRONG:
        d = disagreements(name)
        bad = [r for r in ROWS if r[0] in d and not reach(r[0].rsplit("_", 1)[1], r[1][7], r[6])]
        say(d and not bad, "%s (%s) disagrees on %d of %d rows, first %s; outside its reach: %d"
            % (name, what, len(d), len(ROWS), d[0] if d else "-", len(bad)))
    say(PLANT_ROW in [r[0] for r in ROWS], "the plant row %s exists" % PLANT_ROW)
    if BYTES:
        got = OA.encode_forms([op[5] for op in OPS])
        bad = [op[0] for op in OPS if got[op[5]] != BYTES.get(op[0])]
        say(not bad and len(BYTES) == len(OPS), "the declared bytes equal clang's for all %d functions%s"
            % (len(OPS), (": %s" % bad[:4]) if bad else ""))
        base = OA.encode_forms(sorted({op[8][5] for op in OPS}))
        moved = []
        for op in OPS:
            pb, rest = p2(BYTES[op[0]])
            qb, qrest = p2(base[op[8][5]])
            if not (rest == qrest and pb & 0x10 and not qb & 0x10 and (pb >> 5) & 3 == op[7]
                    and (qb >> 5) & 3 == 2 and pb & 0x8f == qb & 0x8f):
                moved.append(op[0])
        say(not moved, "each function's bytes are its set BC base's with EVEX.b set and EVEX.L'L = its rounding "
            "control, and nothing else changed (%d of %d)%s" % (len(OPS) - len(moved), len(OPS),
                                                                (": %s" % moved[:3]) if moved else ""))
        refused = OA.encode_forms(["%s {rn-sae}, %s" % tuple(re.fullmatch(r"(\S+) (.*)", op[5]).groups())
                                   for op in BC.OPS if op[2] == 512 and op[3] == "r"
                                   and BC.parse(op[1])[0] == "cv" and BC.CV_KIND[op[1]] in ("tps2dq", "tpd2dq", "ps2pd", "dq2pd")][:4])
        say(all(not all(c in "0123456789abcdef" for c in v) or not v for v in refused.values()),
            "control: clang REFUSES {rn-sae} on a conversion that takes no embedded rounding (%d forms)" % len(refused))
        try:
            committed = open(os.path.join(HERE, "evexer_ops.S"), encoding="utf-8").read()
        except OSError:
            committed = ""
        say(committed == asm() + "\n", "the committed evexer_ops.S equals `--asm`")
    else:
        say(False, "no declared bytes: run `--bytes > hwprobe/evexer_bytes.py`")
    try:
        yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    except OSError:
        yml = ""
    say(("DIFF %s " % PLANT_ROW) in yml and "mk_evexer_rows.py --refuse-wrong" in yml and "SIGFPE" in yml,
        "hwprobe.yml runs set BS: the plant row named, the wrong models refused, SIGFPE in the probe's handler")
    print("✅ mk_evexer_rows selftest" if ok else "⛔ mk_evexer_rows selftest FAILED")
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--bytes" in argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--asm" in argv:
        print(asm())
        return 0
    build()
    if "--summary" in argv:
        print("rows %d functions %d mnemonics %d" % (len(ROWS), len(OPS), len(IN)))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what, _reach in WRONG:
            d = disagreements(name)
            print("%-3s %-45s refused on %3d of %d rows; first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
            bad += 0 if d else 1
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
