#!/usr/bin/env python3
"""hwprobe/mk_evexkm_rows.py — D589 set CH (row 286): embedded rounding, `{sae}` and an embedded broadcast UNDER A WRITE MASK, merge and
zero, refereed by SILICON alone (x86isa refuses every EVEX encoding, D481 §1). The probe is set CE's (`evexkf_probe.c` with -DKF_ZOUT
-DKF_ECX7): k0-k7, MXCSR and the six ZMM registers in and out, RBX at the row's offset, a fault handler.

THE FUNCTIONS are other sets' functions with `{%k}` or `{%k} {z}` written after the destination: set BS's `{er}` (D557), sets CD's and CF's `{sae}`
(D584, D586) and set BR's broadcasts (D556), at registers 0-15 and 16-31. EVERY mnemonic of evexRndTable (20), evexSaeTable (9) and evexBcstTable
(19) is here, merge and zero, because the census credits each; a broadcast also at .256 (merge) and .128 (zero).

THE ROWS are those sets' rows: their seeds, MXCSR and unmasked result, which silicon has read. What is new is the mask and the SELECT, derived twice:
by masks over 512-bit integers (`select_int`) and element by element over bytes (`select_bytes`). A row that runs with every exception UNMASKED
over an element that would raise one runs twice, under a mask and under its complement, so that element is once selected and once masked off.
The mask's bits at and above len/w are random and never all equal. `WIDTH` is the SDM's element of each mnemonic's `k1[j]` loop, which is not always
the modifier's: VGF2P8AFFINEQB broadcasts quadwords and masks bytes.
⛔ VPDPWSSD and VPDPBUSD need AVX512_VNNI and VGF2P8AFFINEQB GFNI: each row names the 07H.0:ECX bits it needs and is SKIPPED without them.
NOT READ: a plain (no modifier) FP form under a mask, and an FP broadcast under one (the model halts, D589 §2).

Usage: mk_evexkm_rows.py [--plant | --plant-op | --asm | --bytes | --summary | --refuse-wrong | --selftest]"""
import os
import random
import re
import sys
from collections import namedtuple

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexkf_rows as CE  # noqa: E402  the frame and its offsets
import mk_evexfp_rows as BC  # noqa: E402  set BC: the lanes' flags
import mk_evexer_rows as BS  # noqa: E402
import mk_evexsae_rows as CD  # noqa: E402
import mk_evexmm_rows as CF  # noqa: E402
import mk_evexbcst_rows as BR  # noqa: E402
from evex_later import later  # noqa: E402  the names a later set reads (D595)

MID, REGS, REF, q = CE.MID, CE.REGS, CE.REF, CE.q
STICKY = 0x3f
DEMAND = {"vaddpd": 8, "vaddps": 5, "vmulps": 4, "vmulpd": 2, "vsubpd": 2, "vsubps": 2, "vminpd": 1, "vminps": 1, "vpunpcklqdq": 8, "vpaddd": 1}
EXTRA = {"er": [], "sae": ["vcvttpd2dq", "vcvttps2dq"], "bcst": []}      # set CD reads them; `EvexOp.saeOk` takes them
NEEDS = {"vpdpwssd": 1 << 11, "vpdpbusd": 1 << 11, "vgf2p8affineqb": 1 << 8}
PLANT_ROW = "km_er_vaddpd_z_17_18_19_rn_m_x"
LEN = {"x": 128, "y": 256, "z": 512}

# kind er, sae or bcst; mn; w the mask's element; ln the DESTINATION's length; d, a the destination and the first source (the asm's last and
# last but one registers); k the write mask; z zeroing; base the other set's op; asm
Op = namedtuple("Op", "fn kind mn w ln d a k z base asm")


def width(mn):
    """The element of the SDM's `k1[j]` loop."""
    if mn == "vgf2p8affineqb":
        return 8
    if mn in ("vpdpwssd", "vpdpbusd", "vcvtdq2ps", "vcvtpd2ps", "vcvttps2dq", "vcvttpd2dq"):
        return 32
    if mn == "vcvtps2pd":
        return 64
    return {"pd": 64, "ps": 32}.get(mn[-2:]) or {"d": 32, "q": 64}[mn[-1]]


def ops():
    out = []

    def add(kind, mn, base, fn, text, z):
        i = len(out)
        regs = re.findall(r"%([xyz])mm(\d+)", text)
        (c, d), a = regs[-1], int(regs[-2][1]) if len(regs) > 1 else None        # a shift by imm8 has one register
        k = 1 + (i + i // 7) % 7
        out.append(Op("km_%s_%s" % (fn, "z" if z else "m"), kind, mn, width(mn), LEN[c], int(d), a, k, z, base,
                      "%s {%%k%d}%s" % (text, k, " {z}" if z else "")))
    by = {}
    for op in BS.OPS:
        by.setdefault(op[1], []).append(op)
    for j, (mn, fs) in enumerate(by.items()):       # the rounding walks; merge and zero take different registers and different modes
        regsets = list(dict.fromkeys(tuple(f[4]) for f in fs))
        for z in (0, 1):
            f = next(f for f in fs if tuple(f[4]) == regsets[(j + z) % len(regsets)] and f[7] == (j + 2 * z) % 4)
            add("er", mn, f, f[0], f[5], z)
    for S, imn, isae, iasm in ((CD, 1, 7, 6), (CF, 1, 9, 8)):
        by = {}
        for op in S.OPS:
            if op[isae]:
                by.setdefault(op[imn], []).append(op)
        for j, (mn, fs) in enumerate(by.items()):
            for z in (0, 1):
                f = fs[(j + z) % len(fs)]
                add("sae", mn, f, f[0], f[iasm], z)
    by = {}
    for op in BR.OPS:
        by.setdefault((op[1], op[2]), []).append(op)
    for j, mn in enumerate(dict.fromkeys(op[1] for op in BR.OPS)):
        for ln, z in ((512, 0), (512, 1), (256, 0), (128, 1)):
            fs = by[mn, ln]
            f = fs[(j + z) % len(fs)]
            add("bcst", mn, f, f[0], f[6], z)
    # ⛔ clang's assembler takes `{%k}` on every one of these; the {er} plant's row is named here so that a moved walk cannot lose it
    f = next(f for f in BS.OPS if f[0] == "er_vaddpd_z_17_18_19_rn")
    if not any(o.base is f and not o.z for o in out):
        add("er", "vaddpd", f, f[0], f[5], 0)
    return out


OPS = ops()
try:
    from evexkm_bytes import BYTES  # noqa: E402  GENERATED by `--bytes` (clang); the selftest re-assembles every form
except ImportError:
    BYTES = {}


# ── THE SELECT, TWICE ────────────────────────────────────────────────────────────────────────────────────────────────
def select_int(w, ln, m, z, old, new, defect=None):
    if defect == "half-width" and w > 8:
        w //= 2
    if defect == "double-width" and w < 64:
        w *= 2
    n = ln // w
    if defect == "high-bits":
        m >>= n
    e = (1 << w) - 1
    on = sum(e << (w * i) for i in range(n) if m >> i & 1)
    if defect == "no-mask":
        on = (1 << ln) - 1
    keep = 0 if (z and defect != "zero-as-merge") or defect == "merge-as-zero" else old
    return (new & on) | (keep & ((1 << ln) - 1) & ~on)


def select_bytes(w, ln, m, z, old, new):
    b, out = w // 8, b""
    o, n = old.to_bytes(64, "little"), new.to_bytes(64, "little")
    for i, at in enumerate(range(0, ln // 8, b)):
        out += n[at:at + b] if (m >> i) % 2 else bytes(b) if z else o[at:at + b]
    return int.from_bytes(out, "little")


# ── THE BASE SETS' ROWS ──────────────────────────────────────────────────────────────────────────────────────────────
def base_rows():
    """{base fn: {tag: (offset, seeds, f, mx, the unmasked registers', the flags each element would raise without SAE)}}"""
    out = {}
    BS.build(), CD.build(), CF.build(), BR.build()
    for name, op, seeds, f, mx, want, _p in BS.ROWS:
        fl = [BC.lane(op[1], op[7], i, a)[1] & STICKY for i, a in enumerate(BC.operands(op[8], seeds, bytearray(REF), 0))]
        out.setdefault(op[0], {})[name.rsplit("_", 1)[1]] = (0, seeds, f, mx, want[0], fl)
    for name, op, off, seeds, f, mx, _sb, want, _p in CD.ROWS:
        if op[7]:
            if op[8] is not None:
                fl = [BC.lane(op[1], mx >> 13 & 3, i, a)[1] & STICKY for i, a in enumerate(BC.operands(op[8], seeds, bytearray(REF), 0))]
            else:
                w = CD.GX[op[1]]
                fl = [CD.lane_frexp(w, v)[1] for v in CE.lanes(int.from_bytes(seeds[op[5]], "little"), w, 512 // w)]
            out.setdefault(op[0], {})[name.rsplit("_", 1)[1]] = (off, seeds, f, mx, want[0], fl)
    for name, op, seeds, f, mx, _sb, want, _p in CF.ROWS:
        if op[9]:
            xs, ys = CF.vec(op, seeds, bytearray(REF))
            w = CF.WIDTH[op[1]]
            fl = [(CF.gm_frexp(w, op[7], y) if xs is None else CF.mm_lane(op[1], w, xs[j], y))[1] for j, y in enumerate(ys)]
            out.setdefault(op[0], {})[name.rsplit("_", 1)[1]] = (0, seeds, f, mx, want[0], fl)
    for name, op, off, seeds, f, want in BR.ROWS:
        out.setdefault(op[0], {})[name.rsplit("_", 1)[1]] = (off, seeds, f, 0x1f80, want[0], [0] * (op[2] // op[3]))
    return out


# (the row's tag, the base row's tag, the mask: r random, p the pattern of the loud row, c its complement)
PLAN = {"er": (("m", "m", "r"), ("x", "x", "p"), ("y", "x", "c"), ("k", "k", "r")),
        "sae": (("m", "m", "r"), ("x", "x", "p"), ("y", "x", "c"), ("k", "k", "r")),
        "mm": (("m", "c", "r"), ("x", "a", "p"), ("y", "a", "c"), ("d", "d", "p"), ("e", "d", "c"), ("k", "b", "r")),
        "bcst": (("m", "a0", "r"), ("u", "mis", "p"), ("v", "mis", "c"), ("w", "x", "r"))}
ROWS = []       # (name, op, off, seeds, kseed, f, mx, the unmasked registers', the elements' flags, want=(regs', mx'))


def step(op, seeds, m, mx, plain, fl, off, defect=None, select=select_int):
    """THE TEXTBOOK of a row: (the six registers, MXCSR') or "FAULT". `plain` is the base set's unmasked result."""
    new = plain
    if defect == "rc-mxcsr" and op.kind == "er":
        new = BS.textbook(op.base, seeds, mx, "w1")[0]
    if defect == "no-bcast" and op.kind == "bcst":
        new = BR.textbook(op.base, seeds, off, "no-bcast")[0]
    old = int.from_bytes(seeds[op.a if defect == "old-is-src1" and op.a is not None else op.d], "little")
    got = int.from_bytes(new[op.d], "little")
    args = (op.w, op.ln, m, op.z, old, got)
    res = select(*args) if defect is None or select is not select_int else select_int(*args, defect)
    if defect == "keep-upper":
        res |= int.from_bytes(seeds[op.d], "little") & ~((1 << op.ln) - 1)
    out = dict(seeds)
    out[op.d] = res.to_bytes(64, "little")
    on = [g for i, g in enumerate(fl) if m >> i & 1]
    off_ = [g for i, g in enumerate(fl) if not m >> i & 1]
    any_ = lambda gs: next((1 for g in gs if g & ~(mx >> 7) & STICKY), 0)  # noqa: E731
    if (defect == "xm-selected" and any_(on)) or (defect == "xm-masked" and any_(off_)):
        return "FAULT"
    if defect == "flags":
        for g in on:
            mx |= g
    return out, mx


WRONG = [("no-mask", "the write mask ignored"), ("zero-as-merge", "{z} read as merge"), ("merge-as-zero", "merge read as {z}"),
         ("half-width", "a mask bit for half an element"), ("double-width", "a mask bit for two elements"),
         ("high-bits", "the mask's bits at and above len/w read"), ("old-is-src1", "the kept element taken from the first source"),
         ("keep-upper", "bits 511:len kept"), ("rc-mxcsr", "MXCSR.RC rounds, not the instruction's"), ("flags", "a selected element's flags written"),
         ("xm-selected", "an #XM for a selected element"), ("xm-masked", "an #XM for an element masked off"),
         ("no-bcast", "the broadcast dropped")]


def build():
    ROWS.clear()
    base = base_rows()
    for op in OPS:
        n = op.ln // op.w
        full = (1 << n) - 1
        plan = PLAN["mm" if op.kind == "sae" and op.base in CF.OPS else op.kind]
        pat = None
        for tag, btag, how in plan:
            off, seeds, f, mx, plain, fl = base[op.base[0]][btag]
            rnd = random.Random("row_%s_%s" % (op.fn, tag if how == "r" else btag))
            kseed = [rnd.getrandbits(64) for _ in range(8)]
            m = rnd.getrandbits(64)
            while m & full in (0, full) or (n < 64 and m >> n in (0, (1 << (64 - n)) - 1)):
                m = rnd.getrandbits(64)
            if how == "c":
                m ^= (1 << 64) - 1
            kseed[op.k] = m
            want = step(op, seeds, m, mx, plain, fl, off)
            if want != step(op, seeds, m, mx, plain, fl, off, select=lambda *a: select_bytes(*a)):
                raise SystemExit("⛔ the two selects disagree on %s_%s" % (op.fn, tag))
            changed = [r for r in REGS if r != op.d and plain[r] != seeds[r]]
            if changed or len(fl) != n and op.kind != "bcst":
                raise SystemExit("⛔ %s_%s: the base row writes %s, or has %d flags for %d elements" % (op.fn, tag, changed, len(fl), n))
            ROWS.append(("%s_%s" % (op.fn, tag), op, off, seeds, kseed, f, mx, plain, fl, want))
    return pat


def disagreements(defect):
    return [r[0] for r in ROWS if step(r[1], r[3], r[4][r[1].k], r[6], r[7], r[8], r[2], defect) != r[9]]


def asm():
    out = ["/* hwprobe/evexkm_ops.S — D589 set CH: embedded rounding, {sae} and an embedded broadcast under a write mask, in set CE's frame",
           "   (evexkf_probe.c, built with -DKF_ZOUT -DKF_ECX7). GENERATED by `mk_evexkm_rows.py --asm`; its selftest refuses a committed copy",
           "   that differs, and the probe refuses the run unless each function's bytes are the declared ones. */", "", CE.frame()]
    for op in OPS:
        bs = BYTES.get(op.fn, "")
        out += ["FN(%s)" % op.fn, "        PRE", "AT(%s_at)" % op.fn,
                "        %-64s/* %s */" % (op.asm, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexkm_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on),
        "#if !defined KF_ECX7 || !defined KF_ZOUT", '#error "set CH rows expect registers and name CPUID bits: -DKF_ZOUT -DKF_ECX7"', "#endif"]
    for op in OPS:
        out += ["void %s(struct kfio *, unsigned char *);" % op.fn, "extern const unsigned char %s_at[];" % op.fn]
    ks = ", ".join
    out.append("static const struct kfrow KFROWS[] = {")
    for name, op, off, seeds, kseed, f, mx, _pl, _fl, want in ROWS:
        wz = bytearray(b"".join(want[0][r] for r in REGS))
        if plant and name == PLANT_ROW:
            wz[64 * REGS.index(op.d)] ^= 1
        kk = ks("0x%016xULL" % x for x in kseed)
        out.append('  {"%s", %s, 0x%03x, %d, 0x%04x, 0x%04x, {%s}, {%s}, {%s}, 0, 0, {0}, {%s}, %d, 0x%08xu},' % (
            name, op.fn, f, op.k, mx, want[1], q(b"".join(seeds[r] for r in REGS)), kk, kk, q(bytes(wz)), off, NEEDS.get(op.mn, 0)))
    out += ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op.fn])
        if plant_op and i == 0:
            bb[-1] ^= 1
        out.append('  {"%s", %s_at, %d, {%s}},' % (op.fn, op.fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(out + ["};"]) + "\n"


def bytes_module():
    import oracle_availability as OA
    got = OA.encode_forms([op.asm for op in OPS])
    bad = [op.fn for op in OPS if not all(c in "0123456789abcdef" for c in got[op.asm])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return ('"""hwprobe/evexkm_bytes.py — GENERATED by `mk_evexkm_rows.py --bytes` (clang, one unit per form). Do not edit."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op.fn, got[op.asm]) for op in OPS) + "}\n")


def only_the_mask(op, b, base):
    """Do the bytes differ from the base set's in EVEX.aaa and EVEX.z alone, and are those the function's?"""
    want = bytearray(base)
    want[3] |= op.k | (0x80 if op.z else 0)
    return base[3] & 0x87 == 0 and bytes(want) == b


def selftest():
    import demand_census as DC
    import oracle_availability as OA
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    kinds = {k: [o for o in OPS if o.kind == k] for k in ("er", "sae", "bcst")}
    say(len({r[0] for r in ROWS}) == len(ROWS) and len({o.fn for o in OPS}) == len(OPS), "%d rows, %d functions (%s), every name its own; every "
        "select derived twice, equal" % (len(ROWS), len(OPS), ", ".join("%s %d" % (k, len(v)) for k, v in kinds.items())))
    say(sum(DEMAND.values()) == 34 and set(DEMAND) <= {o.mn for o in OPS}, "the demand is D589's 34, each mnemonic read")
    for k, t, d in (("er", "evexRndTable", "D557"), ("sae", "evexSaeTable", "D584"), ("bcst", "evexBcstTable", "D556")):
        have = {(o.mn, o.z) for o in kinds[k]}
        table = [m for m in DC.evex_attr_order(t, d) if m not in later(t)]       # a later set reads the rest (D595)
        more = sorted({m for m, _z in have} - set(table))
        say(have == {(m, z) for m in table + more for z in (0, 1)} and more == EXTRA[k], "%s: every one of %s's %d mnemonics, merge and zero%s" % (
            k, t, len(table), "; and %s, which the model takes and no table credits" % ", ".join(more) if more else ", and no other"))
    say({o.base[7] for o in kinds["er"]} == {0, 1, 2, 3}, "{er}: the four rounding modes")
    say({(o.ln, o.z) for o in kinds["bcst"]} == {(512, 0), (512, 1), (256, 0), (128, 1)}, "the broadcasts: .512 both ways, .256 merge, .128 zero")
    say({o.k for o in OPS} == set(range(1, 8)) and {o.d >= 16 for o in OPS} == {False, True}, "k1-k7 each a write mask; the destination in 0-15 and 16-31")
    say(all(r[9] != "FAULT" and r[9][1] == r[6] for r in ROWS), "no row writes MXCSR or faults")
    loud = {}
    for r in ROWS:
        if r[6] & 0x1f80 == 0 and any(r[8]):
            m = r[4][r[1].k]
            loud.setdefault(r[1].fn, set()).update(bool(m >> i & 1) for i, g in enumerate(r[8]) if g)
    say(all(loud.get(o.fn) == {False, True} for o in kinds["er"] + kinds["sae"]), "every {er} and {sae} function runs with every exception UNMASKED over an "
        "element that raises one, once selected and once masked off (%d functions)" % len(loud))
    for name, what in WRONG:
        d = disagreements(name)
        say(d, "%s (%s) disagrees on %d of %d rows, first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
    half = set(disagreements("half-width")) | set(disagreements("double-width"))
    say(all(any(r[0] in half for r in ROWS if r[1].mn == m) for m in {o.mn for o in OPS}), "each mnemonic's element width is read: half or double of "
        "it disagrees on a row of every mnemonic")
    say(PLANT_ROW in {r[0] for r in ROWS}, "the plant row exists")
    got = OA.encode_forms([op.asm for op in OPS])
    say(len(BYTES) == len(OPS) and all(got[op.asm] == BYTES.get(op.fn) for op in OPS), "the declared bytes equal clang's for all %d functions" % len(OPS))
    theirs = {**BS.BYTES, **CD.BYTES, **CF.BYTES, **BR.BYTES}
    say(BYTES and all(only_the_mask(op, bytes.fromhex(BYTES[op.fn]), bytes.fromhex(theirs[op.base[0]])) for op in OPS),
        "every encoding is its base function's with EVEX.aaa and EVEX.z set, and nothing else")
    try:
        committed = open(os.path.join(HERE, "evexkm_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexkm_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "mk_evexkm_rows.py --refuse-wrong" in yml and "^REFUSED %s:" % OPS[0].fn in yml and "-DKF_ZOUT" in yml,
        "hwprobe.yml runs set CH: the plant named, the wrong models refused, the op plant named, the probe's switches on")
    print("✅ mk_evexkm_rows selftest" if ok else "⛔ mk_evexkm_rows selftest FAILED")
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
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what in WRONG:
            d = disagreements(name)
            print("%-14s %-48s refused on %3d of %d rows; first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
            bad += not d
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
