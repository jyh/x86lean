#!/usr/bin/env python3
"""hwprobe/mk_evexmm_rows.py — D586 set CF (row 295): VMINPS/PD, VMAXPS/PD and VGETMANTPS/PD at EVEX.128, .256 and .512 (register and
memory sources), and with `{sae}` at EVEX.512, registers 0-15 and 16-31, refereed by SILICON alone (x86isa refuses every EVEX encoding,
D481 §1). The probe is set BC's (`evexfp_probe.c`) with set BS's two edits, as set CD runs it: an #XM is a FAULT row, never a dead run.

THE DEMAND (D586): 32 uses, all glibc, zmm, `{sae}`, a register source, unmasked: min and max 21, getmant 11 (imm8 0x00, 0x08, 0x0b).

EVERY ELEMENT IS DERIVED TWICE, and `build` refuses a row the two disagree on:
  min, max  set AK2's two (`mk_resfp_rows.py`): `lane_rule` (the fields' order) and `tb_lane` (exact rationals), the value; the flags are
            the rule's.
  getmant   `gm_frexp`: the element as a Python float, `math.frexp` for mantissa and exponent, `struct` to pack the answer. `gm_bits`:
            integers only, the fields assembled; a denormal is normalised by its bit length. No float is made.

FOUR ROWS A FUNCTION. a, b, c walk the designed list, so each function at EVEX.512 meets all of it. Row d has ONE element that can raise a
flag (or a special case) and every other element quiet: MXCSR's flags are OR-ed over the elements, so a row that holds an SNaN beside a
denormal shows no wrong rule about either one's flags. MXCSR.RC cycles: no result may depend on it. `{sae}`: rows a and d run with EVERY
exception UNMASKED, row b with the six sticky flags PRE-SET.
NOT READ: MXCSR.DAZ and FTZ (the model refuses, D432), masked and broadcast spellings, the scalar forms, imm8[7:4] of VGETMANT (reserved).

THE NEAR ROWS (D718). No row above has an SNaN whose HIGHEST payload bit is set, the bit under the quiet bit. One row more for each VGETMANT at EVEX.512,
after every older row, on streams of their own.

Usage: mk_evexmm_rows.py [--plant | --plant-mem | --plant-op | --asm | --bytes | --summary | --refuse-wrong | --selftest]"""
import math
import os
import random
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_cmp_rows as AJ  # noqa: E402  set AJ: the designed pairs
import mk_evexfp_rows as BC  # noqa: E402  set BC: the frame with MXCSR
import mk_resfp_rows as AK  # noqa: E402  set AK2: both min/max derivations

MID, REGS, REF, q = BC.MID, BC.REGS, BC.REF, BC.A.q
MM = {"vminps": 32, "vminpd": 64, "vmaxps": 32, "vmaxpd": 64}
GM = {"vgetmantps": 32, "vgetmantpd": 64}
WIDTH = {**MM, **GM}
FMT = {32: ("<f", "<I", 8, 23, 127), 64: ("<d", "<Q", 11, 52, 1023)}
LEN = {128: ("x", "xmm"), 256: ("y", "ymm"), 512: ("z", "zmm")}
BANKS = ((2, 1, 3), (18, 17, 19), (2, 17, 3), (18, 1, 19))         # dst, SRC1, SRC2 (getmant reads the last as its source)
DEMAND = (0x0, 0x8, 0xb)
SHORT = DEMAND + (0x2,)
MASKED, STICKY, IE, DE = 0x1f80, 0x003f, 1, 2
TAGS = "abcd"
PLANT_ROW = "sae_vgetmantpd_z_8_18_19_b"
PLANT_MEM_ROW = "g_vminpd_z_m_18_a"


def ops():
    """(fn, mnemonic, len, shape, dst, SRC1 or None, source or None, imm or None, asm, sae). Shape r or m (RBX)."""
    out = []

    def add(mn, ln, d, a, b, imm, sae=False):
        c, r = LEN[ln]
        head = "sae" if sae else "g"
        regs = "%d_%d" % (d, b) if imm is not None and b is not None else "%d_%d_%d" % (d, a, b) if b is not None else "m_%d" % d
        name = "%s_%s_%s_%s%s" % (head, mn, c, "" if imm is None else "%x_" % imm, regs)
        src = "(%rbx)" if b is None else "%%%s%d" % (r, b)
        mid = ("$%d, " % imm if imm is not None else "") + ("{sae}, " if sae else "") + src
        tail = "" if imm is not None else ", %%%s%d" % (r, a)
        low = imm is None and ln < 512 and max(x for x in (d, a, b) if x is not None) < 16      # clang would pick the VEX form
        out.append((name, mn, ln, "m" if b is None else "r", d, None if imm is not None else a, b, imm,
                    "%s%s %s%s, %%%s%d" % ("{evex} " if low else "", mn, mid, tail, r, d), sae))
    for mn in MM:
        for ln in LEN:
            for d, a, b in BANKS:
                add(mn, ln, d, a, b, None)
            for d, a, _b in BANKS[:2]:
                add(mn, ln, d, a, None, None)
        for d, a, b in BANKS:
            add(mn, 512, d, a, b, None, True)
    for mn in GM:
        for imm in range(16):
            d, _a, b = BANKS[(imm + imm // 4) % 4]
            add(mn, 512, d, None, b, imm)
        for i, imm in enumerate(SHORT):
            for j, ln in enumerate((128, 256)):
                d, _a, b = BANKS[(i + 2 * j) % 4]
                add(mn, ln, d, None, b, imm)
            add(mn, 512, BANKS[i % 2][0], None, None, imm)
            for k in (1, 2):
                d, _a, b = BANKS[(i % 2 + k) % 4] if k == 2 else BANKS[1]
                add(mn, 512, d, None, b, imm, True)
        for i, ln in enumerate((128, 256)):
            add(mn, ln, BANKS[i][0], None, None, DEMAND[i])
    seen, uniq = set(), []
    for o in out:
        if o[0] not in seen:
            seen.add(o[0])
            uniq.append(o)
    return uniq


OPS = ops()
try:
    from evexmm_bytes import BYTES  # noqa: E402  GENERATED by `--bytes` (clang); the selftest re-assembles every form
except ImportError:
    BYTES = {}


def fbits(w, x):
    return struct.unpack(FMT[w][1], struct.pack(FMT[w][0], x))[0]


def indefinite(w):
    _f, _i, ew, mw, _b = FMT[w]
    return ((1 << (ew + 2)) - 1) << (mw - 1)


def gm_frexp(w, imm, v, defect=None):
    """THE TEXTBOOK of one VGETMANT element: (bits, flags). `defect` is a wrong model's name."""
    mw = FMT[w][3]
    x = struct.unpack(FMT[w][0], struct.pack(FMT[w][1], v))[0]
    neg, iv, sc = v >> (w - 1) & 1, imm & 3, imm >> 2
    sc0, sc1 = sc & 1 and defect != "sc0-ignored", sc & 2 and defect != "sc1-ignored"
    if math.isnan(x):
        keep = v & ~(1 << (w - 1)) if defect == "nan-abs" else v
        if v >> (mw - 1) & 1 or defect == "snan-kept" or defect == "quiet-bit-low" and v >> (mw - 2) & 1:
            return keep, 0
        return keep | 1 << (mw - 1), IE
    sign = 1.0 if sc0 or not neg else -1.0
    tiny = x != 0 and abs(x) < math.ldexp(1.0, 2 - (1 << (FMT[w][2] - 1)))
    if tiny and defect == "denormal-zero":
        return fbits(w, sign), 0
    if neg and sc1 and (x != 0 or defect == "negzero-invalid"):
        return indefinite(w), IE | (DE if tiny and defect == "negden-de" else 0)
    if x == 0 or math.isinf(x):
        return fbits(w, sign * (0.5 if iv == 2 and defect == "special-scaled" else 1.0)), 0
    m, e = math.frexp(abs(x))               # m in [1/2, 1): the interval [1, 2) is 2m, its exponent e - 1
    e -= 1
    half = {0: False, 1: e % 2 == 1 and defect != "parity", 2: True, 3: m >= 0.75 and defect != "no-split"}[iv]
    if defect == "interval":
        half = False
    return fbits(w, sign * (m if half else 2 * m)), DE if tiny and defect != "no-de" else 0


def gm_bits(w, imm, v):
    """THE RULE of one VGETMANT element, by integers: (bits, flags)."""
    _f, _i, ew, mw, bias = FMT[w]
    top = 1 << (w - 1)
    s, mag, inf = v & top, v & (top - 1), ((1 << ew) - 1) << mw
    if mag > inf:
        qb = 1 << (mw - 1)
        return v | qb, 0 if v & qb else IE
    if s and imm & 8 and mag:
        return inf | 1 << (mw - 1) | top, IE
    s = 0 if imm & 4 else s
    if mag == 0 or mag == inf:
        return s | bias << mw, 0
    e, f = mag >> mw, mag & ((1 << mw) - 1)
    fl = 0
    if e == 0:
        sh = mw + 1 - f.bit_length()
        e, f, fl = 1 - sh, (f << sh) & ((1 << mw) - 1), DE
    down = ((0, (e - bias) & 1, 1, f >> (mw - 1))[imm & 3])
    return s | (bias - down) << mw | f, fl


def mm_lane(mn, w, a, b, defect=None):
    """One min/max element by set AK2's rule: (bits, flags)."""
    if defect == "swapped":
        a, b = b, a
    name = "vmin" + mn[4:] if defect == "max-as-min" else mn
    r, fl = AK.lane_rule(name, w, 0, a, b)
    na, nb = AK.is_nan(w, a), AK.is_nan(w, b)
    if defect == "src1-special" and (na or nb or not (a | b) << 1 & ((1 << w) - 1)):
        r = a
    if defect == "snan-only" and not any(n and not x >> (FMT[w][3] - 1) & 1 for n, x in ((na, a), (nb, b))):
        fl &= ~IE
    return r, fl & ~DE if defect == "no-de" else fl


def _bank(r, on):
    return r - 16 if on and r is not None and r >= 16 else r


def vec(op, regs, buf, defect=None):
    """The two source vectors' elements: SRC1's (or None for getmant) and the source's."""
    _fn, mn, ln, shape, _d, a, b, _imm, _a, _sae = op
    w, n = WIDTH[mn], ln // WIDTH[mn]

    def cut(x):
        return [x >> (w * j) & ((1 << w) - 1) for j in range(n)]
    src = int.from_bytes(regs[_bank(b, defect == "alias-src")] if shape == "r" else bytes(buf[MID:MID + ln // 8]), "little")
    return None if a is None else cut(int.from_bytes(regs[_bank(a, defect == "alias-src1")], "little")), cut(src)


def step(op, regs, buf, mx, defect=None):
    """THE TEXTBOOK of a row: (regs', MXCSR') or "FAULT"."""
    _fn, mn, ln, _shape, d, _a, _b, imm, _asm, sae = op
    w = WIDTH[mn]
    xs, ys = vec(op, regs, buf, defect)
    res, fl, n = 0, 0, len(ys)
    for j, y in enumerate(ys):
        r, g = gm_frexp(w, imm, y, defect) if xs is None else mm_lane(mn, w, xs[j], y, defect)
        res |= r << (w * j)
        fl |= 0 if defect == "flags-low" and j >= n // 2 else g
    out = {r: bytes(x) for r, x in regs.items()}
    dd = _bank(d, defect == "alias-dst")
    if defect == "keep-high":
        res |= int.from_bytes(out[dd], "little") & ~((1 << ln) - 1)
    out[dd] = res.to_bytes(64, "little")
    if not sae:
        return out, mx | fl
    if defect == "sae-faults" and fl & ~(mx >> 7) & STICKY:
        return "FAULT"
    return out, mx | fl if defect == "sae-flags" else mx & ~STICKY if defect == "sae-clears" else mx


WRONG = [("src1-special", "min/max: SRC1 returned on a NaN or two zeros"), ("max-as-min", "VMAX computed as VMIN"),
         ("swapped", "min/max: SRC1 and SRC2 swapped"), ("snan-only", "min/max: IE on an SNaN only"), ("no-de", "DE not raised on a denormal"),
         ("interval", "getmant: the interval ignored"), ("parity", "getmant: interval 1 without the exponent's parity"),
         ("no-split", "getmant: interval 3 never halved"), ("special-scaled", "getmant: a zero or infinity scaled by interval 2"),
         ("sc0-ignored", "getmant: imm8[2] ignored"), ("sc1-ignored", "getmant: imm8[3] ignored"),
         ("negzero-invalid", "getmant: -0 taken as a negative source"), ("negden-de", "getmant: DE beside IE for a negative denormal"),
         ("denormal-zero", "getmant: a denormal read as zero"), ("nan-abs", "getmant: a NaN's sign cleared"),
         ("snan-kept", "getmant: an SNaN not quieted, no IE"), ("flags-low", "the flags of the low half only"),
         ("sae-flags", "{sae} writing the flags"), ("sae-faults", "{sae} taking an unmasked #XM"), ("sae-clears", "{sae} clearing the sticky flags"),
         ("alias-src1", "SRC1 in 16-31 read from 0-15"), ("alias-src", "the source in 16-31 read from 0-15"),
         ("alias-dst", "the destination in 16-31 written to 0-15"), ("keep-high", "bits 511:VL kept"),
         ("quiet-bit-low", "getmant: a NaN quiet by the bit UNDER it too (D718)")]


def gm_designed(w):
    """VGETMANT's 24 designed sources: both signs of zero, infinity, each NaN kind and a denormal of each shape; and normals of both signs
    at an odd and an even exponent, below and from 1.5 up."""
    _f, _i, ew, mw, bias = FMT[w]
    s, inf, half = 1 << (w - 1), ((1 << ew) - 1) << mw, 1 << (mw - 1)
    den = (1, half | 5, half >> 1 | half >> 2, half >> 3 | 9)       # exponents of both parities, below and from 1.5 up
    nor = [(bias + e) << mw | f for e in (4, -3) for f in (7, half | 3)]
    return [0, s, inf, s | inf, inf | half | 0x123, s | inf | half | 0x45, inf | 0x789, s | inf | 0x456,
            den[0], s | den[0], den[1], s | den[1], den[2], s | den[2], den[3], s | den[3],
            nor[0], s | nor[0], nor[1], s | nor[1], nor[2], s | nor[2], nor[3], s | nor[3]]


def gm_hot(w, imm):
    """Row d's one loud source. Under SC[1] it is the open question, a negative denormal."""
    z = gm_designed(w)
    return z[9] if imm & 8 else (z[6], z[7], z[8], z[1])[(imm + w // 64) % 4]


def mm_hot(w, i):
    """Row d's one loud pair: each NaN kind in each operand, a denormal in each, a denormal beside a QNaN, two zeros."""
    _f, _i, ew, mw, bias = FMT[w]
    s, inf, half, one = 1 << (w - 1), ((1 << ew) - 1) << mw, 1 << (mw - 1), bias << mw
    qn, sn = inf | half | 0x77, inf | 0x66
    return ((qn, one), (one, qn), (sn, one), (one, sn), (5, one), (one, s | 5), (5, qn), (qn, 5), (0, s), (s, 0))[i % 10]


def quiet(rnd, w):
    """A normal, positive, finite element: it raises nothing in any form here."""
    _f, _i, ew, mw, _b = FMT[w]
    return rnd.randint(1, (1 << ew) - 2) << mw | rnd.getrandbits(mw)


ROWS = []       # (name, op, seeds, f, mx, seed_bytes, want=(regs', mx'), the flags the form raises without SAE)
NEAR = [next(o for o in OPS if o[1] == mn and o[2] == 512 and o[3] == "r" and not o[9]) for mn in GM]


def snan_high(w, rnd, j):
    """An SNaN with its highest payload bit set: the sign alternates, and the first of each sign has no other bit of the payload."""
    _f, _i, ew, mw, _b = FMT[w]
    return (j & 1) << (w - 1) | ((1 << ew) - 1) << mw | 1 << (mw - 2) | (rnd.getrandbits(mw - 2) if j > 1 else 0)


def build():
    ROWS.clear()
    count = {}
    for op in OPS:
        fn, mn, ln, shape, _d, a, b, imm, _asm, sae = op
        w, n = WIDTH[mn], ln // WIDTH[mn]
        i = count[mn] = count.get(mn, -1) + 1
        pool = [(0, x) for x in gm_designed(w)] if a is None else AJ.designed(w)
        for t, tag in enumerate(TAGS):
            rnd = random.Random("row_%s_%s" % (fn, tag))
            if tag == "d":
                ps = [(quiet(rnd, w), quiet(rnd, w)) for _ in range(n)]
                ps[(i * 3 + 1) % n] = (0, gm_hot(w, imm)) if a is None else mm_hot(w, i)
            else:
                first = (8 if sae else 0) + t * n + (i * n if ln < 512 else 0)        # row a of {sae}: the NaNs and denormals
                ps = [pool[(first + j) % len(pool)] for j in range(n)]
            for u, v in ps:
                if a is None:
                    good = gm_frexp(w, imm, v) == gm_bits(w, imm, v)
                else:
                    good = AK.lane_rule(mn, w, 0, u, v)[0] == AK.tb_lane(mn, w, 0, u, v)
                if not good:
                    raise SystemExit("⛔ the two derivations disagree on %s_%s at %x, %x" % (fn, tag, u, v))
            seeds = {r: bytearray(rnd.getrandbits(8) | (1 if k == 0 else 0) for k in range(64)) for r in REGS}
            x, y = (sum(z[m] << (w * j) for j, z in enumerate(ps)) for m in (0, 1))
            if a is not None:
                seeds[a][:ln // 8] = x.to_bytes(ln // 8, "little")
            seedb = y.to_bytes(ln // 8, "little") if shape == "m" else b""
            if shape == "r":
                seeds[b][:ln // 8] = y.to_bytes(ln // 8, "little")
            seeds = {r: bytes(z) for r, z in seeds.items()}
            rc = ((i + t) % 4) << 13
            mx = {"a": rc, "b": MASKED | STICKY | rc, "c": MASKED | rc, "d": rc}[tag] if sae else MASKED | rc
            buf = bytearray(REF)
            buf[MID:MID + len(seedb)] = seedb
            plain = step(op[:9] + (False,), seeds, buf, MASKED)[1] & STICKY
            ROWS.append(("%s_%s" % (fn, tag), op, seeds, 0x8d5 if rnd.getrandbits(1) else 0, mx, seedb, step(op, seeds, buf, mx), plain))
    for op in NEAR:                                                 # after every older row
        w, rnd = WIDTH[op[1]], random.Random("row_%s_near" % op[0])
        vs = [snan_high(w, rnd, j // 2) if j % 2 else quiet(rnd, w) for j in range(512 // w)]
        if any(gm_frexp(w, op[7], v) != gm_bits(w, op[7], v) for v in vs):
            raise SystemExit("⛔ the two derivations disagree on %s_near" % op[0])
        seeds = {r: bytes(rnd.getrandbits(8) for _ in range(64)) for r in REGS}
        seeds[op[6]] = sum(v << (w * j) for j, v in enumerate(vs)).to_bytes(64, "little")
        want = step(op, seeds, bytearray(REF), MASKED)
        ROWS.append((op[0] + "_near", op, seeds, 0, MASKED, b"", want, want[1] & STICKY))


def _buf(seedb):
    buf = bytearray(REF)
    buf[MID:MID + len(seedb)] = seedb
    return buf


def disagreements(defect):
    return [r[0] for r in ROWS if step(r[1], r[2], _buf(r[5]), r[4], defect) != r[6]]


def asm():
    out = ["/* hwprobe/evexmm_ops.S — D586 set CF: VMINPS/PD, VMAXPS/PD and VGETMANTPS/PD, plain and {sae}, in evexfp_probe.c's frame",
           "   (set BC's: MXCSR loaded from the frame just before the instruction, stored just after it, restored to 0x1F80).",
           "   GENERATED by `mk_evexmm_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe",
           "   refuses the run unless each function's bytes are the declared ones. */", "", BC.PRE_POST]
    for op in OPS:
        bs = BYTES.get(op[0], "")
        out += ["FN(%s)" % op[0], "        PRE", "AT(%s_at)" % op[0],
                "        %-44s/* %s */" % (op[8], " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_mem=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexmm_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-mem", plant_mem), (" --plant-op", plant_op)) if on),
        "/* D586: no CPUID guard of its own: set CF needs only set AT's four EBX features (AVX512F + VL) */"]
    for op in OPS:
        out += ["void %s(struct zio *, unsigned char *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, seeds, f, mx, seedb, want, _p in ROWS:
        o = bytearray(b"".join(want[0][r] for r in REGS))
        if plant and name == PLANT_ROW:
            o[64 * REGS.index(op[4])] ^= 1
        woff, wlen, wb = 0, 0, bytes(64)
        if plant_mem and name == PLANT_MEM_ROW:
            woff, wlen, wb = MID, 1, bytes([seedb[0] ^ 1]) + bytes(63)
        out.append('  {"%s", %s, %s_at, 0, 0, 0x%03x, 0x%04x, 0x%04x, {%s}, {%s}, %d, %d, {%s}, %d, %d, {%s}},'
                   % (name, op[0], op[0], f, mx, want[1], q(b"".join(seeds[r] for r in REGS)), q(bytes(o)), woff, wlen,
                      q(wb), MID, len(seedb), q(seedb + bytes(64 - len(seedb)))))
    out += ["};", "static const struct zop ZOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(BYTES[op[0]])
        if plant_op and i == 0:
            bb[-1] ^= 1
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    return "\n".join(out + ["};"]) + "\n"


def encode():
    """{asm: clang's bytes} over every function, `encode_forms` in four chunks at once (it is one process a form)."""
    import oracle_availability as OA
    from concurrent.futures import ThreadPoolExecutor
    forms, got = [op[8] for op in OPS], {}
    with ThreadPoolExecutor(4) as ex:
        for part in ex.map(OA.encode_forms, [forms[i::4] for i in range(4)]):
            got.update(part)
    return got


def bytes_module():
    got = encode()
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[8]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return ('"""hwprobe/evexmm_bytes.py — GENERATED by `mk_evexmm_rows.py --bytes` (clang, one unit per form). Do not edit."""\n'
            "BYTES = {\n" + "".join('    "%s": "%s",\n' % (op[0], got[op[8]]) for op in OPS) + "}\n")


def selftest():
    ok = True

    def say(good, what):
        nonlocal ok
        print(("  ✔ " if good else "  ⛔ ") + what)
        ok = ok and bool(good)
    build()
    say(len(NEAR) == 2 and len(ROWS) == 4 * len(OPS) + 2 and len({r[0] for r in ROWS}) == len(ROWS), "four rows a function and two near ones, every name its own: %d rows, %d "
        "functions; every element derived twice, equal" % (len(ROWS), len(OPS)))
    off = 0
    for w in (32, 64):
        rnd = random.Random(586 + w)
        xs = gm_designed(w) + [rnd.getrandbits(w) for _ in range(4000)] + [rnd.getrandbits(1) << (w - 1) | rnd.getrandbits(FMT[w][3])
                                                                          for _ in range(1500)] + [1 << i for i in range(w)]
        off += sum(gm_frexp(w, imm, x) != gm_bits(w, imm, x) for imm in range(16) for x in xs)
        ps = [(rnd.choice(xs), rnd.choice(xs)) for _ in range(6000)]
        off += sum(AK.lane_rule(mn, w, 0, a, b)[0] != AK.tb_lane(mn, w, 0, a, b) for mn in MM if MM[mn] == w for a, b in ps)
    say(off == 0, "the two derivations agree on 170,000 further getmant cases and 24,000 min/max pairs (off by %d)" % off)
    one = fbits(64, 1.0)
    say(gm_bits(64, 0, fbits(64, 10.0)) == (fbits(64, 1.25), 0) and gm_bits(64, 1, fbits(64, 10.0)) == (fbits(64, 0.625), 0)
        and gm_bits(64, 1, fbits(64, 5.0)) == (fbits(64, 1.25), 0) and gm_bits(64, 0xb, fbits(64, 7.0)) == (fbits(64, 0.875), 0)
        and gm_bits(64, 0xb, fbits(64, -7.0)) == (0xfff8 << 48, IE) and gm_bits(64, 8, 1 << 63) == (1 << 63 | one, 0)
        and gm_bits(32, 4, 0x80000001) == (fbits(32, 1.0), DE), "by hand: 10 = 1.25 x 2^3 gives 1.25 at interval 0 and 0.625 at 1; 5 = 1.25 x "
        "2^2 gives 1.25 at 1; 7 gives 0.875 at imm 0x0b and -7 the indefinite with IE; -0 at imm 0x08 gives -1.0 with no flag; -2^-149 at "
        "imm 0x04 gives +1.0 with DE")
    sv = [r for r in ROWS if r[1][9]]
    say(sv and all(r[6][1] == r[4] for r in sv), "every {sae} row's expected MXCSR is its input MXCSR (%d)" % len(sv))
    xs = [r for r in sv if r[0][-1] in "ad" and r[4] & MASKED == 0]
    say(len(xs) == len(sv) // 2 and sum(1 for r in xs if r[7]) >= len(xs) * 3 // 4, "half the {sae} rows run every exception UNMASKED, and "
        "in %d of those %d the plain form raises a flag" % (sum(1 for r in xs if r[7]), len(xs)))
    met = {}
    for r in ROWS:
        if r[0][-1] != "d":
            u, v = vec(r[1], r[2], _buf(r[5]))
            met.setdefault(r[1][0], (r[1], set()))[1].update(v if u is None else zip(u, v))
    z = [(o, m) for o, m in met.values() if o[2] == 512]
    say(all(m >= set(gm_designed(WIDTH[o[1]]) if o[5] is None else AJ.designed(WIDTH[o[1]])) for o, m in z),
        "every function at EVEX.512 meets the whole designed list in rows a to c (%d functions)" % len(z))
    solo = [r for r in ROWS if r[0][-1] == "d"]

    def loud(r):
        u, v = vec(r[1], r[2], _buf(r[5]))
        w = WIDTH[r[1][1]]
        return sum(1 for j, y in enumerate(v) if (gm_bits(w, r[1][7], y) if u is None else mm_lane(r[1][1], w, u[j], y))[1])
    say(all(loud(r) <= 1 for r in solo), "every d row has at most one element that raises a flag (%d rows)" % len(solo))
    say({(r[1][1], r[1][7]) for r in solo if r[1][7] is not None and r[1][7] & 8 and r[7] == IE} == {(m, i) for m in GM for i in range(8, 16)},
        "the open question is asked alone: a negative denormal is the only loud element at every imm8 with SC[1], both widths")
    say({o[7] for o in OPS if o[1] == "vgetmantpd" and o[2] == 512 and not o[9]} == set(range(16)), "all 16 values of imm8[3:0] run at EVEX.512")
    for mn in MM:
        for pos, what in ((4, "destination"), (5, "SRC1"), (6, "SRC2")):
            say({o[pos] >= 16 for o in OPS if o[1] == mn and o[pos] is not None} == {False, True}, "%s: the %s is in 0-15 and in 16-31" % (mn, what))
    for name, what in WRONG:
        d = disagreements(name)
        say(d, "%s (%s) disagrees on %d of %d rows, first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
    say(disagreements("quiet-bit-low") == [o[0] + "_near" for o in NEAR], "quiet-bit-low is refused by the two near rows and by no other (D718)")
    short = [r for r in ROWS if r[1][2] < 512]
    say(short and all(not any(r[6][0][r[1][4]][r[1][2] // 8:]) and any(r[2][r[1][4]][r[1][2] // 8:]) for r in short),
        "every write below 512 bits expects zero over a non-zero seed (%d)" % len(short))
    say({PLANT_ROW, PLANT_MEM_ROW} <= {r[0] for r in ROWS}, "the plant rows exist")
    got = encode()
    say(len(BYTES) == len(OPS) and all(got[op[8]] == BYTES.get(op[0]) for op in OPS), "the declared bytes equal clang's for all %d functions" % len(OPS))
    bs = {op[0]: bytes.fromhex(BYTES.get(op[0], "00" * 7)) for op in OPS}
    code = {"vmin": 0x5d, "vmax": 0x5f, "vget": 0x26}
    say(all(b[0] == 0x62 and len(b) <= 8 and bool(b[3] & 0x10) == op[9] and (op[9] or (b[3] >> 5) & 3 == {128: 0, 256: 1, 512: 2}[op[2]])
            and b[4] == code[op[1][:4]] and b[1] & 3 == (3 if op[1] in GM else 1) and b[2] >> 7 == (WIDTH[op[1]] == 64) and b[3] & 0x87 == 0
            and (op[7] is None or b[-1] == op[7]) for op in OPS for b in [bs[op[0]]]),
        "every encoding is EVEX, fits the probe's slot, carries its opcode (0F 5D, 0F 5F, 0F3A 26), W by width, its imm8, no write mask, "
        "EVEX.b on exactly the {sae} functions and L'L the length on the others")
    try:
        committed = open(os.path.join(HERE, "evexmm_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = ""
    say(committed == asm() + "\n", "the committed evexmm_ops.S equals `--asm`")
    yml = open(os.path.join(ROOT, ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    say("DIFF %s " % PLANT_ROW in yml and "DIFF %s " % PLANT_MEM_ROW in yml and "mk_evexmm_rows.py --refuse-wrong" in yml
        and "^REFUSED %s:" % OPS[0][0] in yml, "hwprobe.yml runs set CF: both plants named, the wrong models refused, the op plant named")
    print("✅ mk_evexmm_rows selftest" if ok else "⛔ mk_evexmm_rows selftest FAILED")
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
        print("rows %d functions %d mnemonics %d" % (len(ROWS), len(OPS), len({o[1] for o in OPS})))
        return 0
    if "--refuse-wrong" in argv:
        bad = 0
        for name, what in WRONG:
            d = disagreements(name)
            print("%-16s %-50s refused on %3d of %d rows; first %s" % (name, what, len(d), len(ROWS), d[0] if d else "-"))
            bad += not d
        return 1 if bad else 0
    sys.stdout.write(header("--plant" in argv, "--plant-mem" in argv, "--plant-op" in argv))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
