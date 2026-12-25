#!/usr/bin/env python3
"""hwprobe/mk_evexvs_rows.py — D581 set CC (Z2-7): the EVEX GATHERS and SCATTERS (a vector of addresses under an opmask), on
silicon.

WHAT IT REFEREES. n = the vector length over the wider of the data and index widths. For each element j < n whose opmask bit
is set, from the lowest, the address is base + sign_extend(index_j) × scale + disp, mod 2^64:
  gather   data element j becomes the element at that address; an unselected one keeps its old value; every bit of the
           destination at and above n × the data width is zeroed, whatever the mask holds.
  scatter  data element j is written there, in element order, so where two overlap the HIGHER element's bytes remain.
At completion the whole opmask register is zero. No flag moves and no alignment rule applies. #UD: a gather whose destination
is its index register, `{z}`, no opmask (EVEX.aaa = 0), and EVEX.b. x86isa refuses every EVEX encoding (D481 §1): a processor
is the only referee.

THE ROWS.
  run    the eight names of each operation (index d/q × data d/q, integer and FP spellings) at EVEX.128/.256/.512, the data
         and index registers, the opmask, the scale and the displacement rotating. Rows: ALL (every element), HIGH (the odd
         elements, and every opmask bit at and above n set), NONE (only bits at and above n: nothing is selected), ZERO (the
         opmask is zero), WILD (the even elements; every other index points far outside), DUP (every element, at addresses
         that coincide and overlap), WRAP (a qword index whose scaled value passes 2^64).
         NONE, ZERO and WILD carry indices no mapped page answers: an unselected element is not accessed.
  same   a scatter whose source IS its index register (it runs).
  ud     a gather whose destination IS its index (with every element selected, and with an empty opmask); `{z}`, EVEX.aaa = 0
         and EVEX.b on each name. No assembler takes the last three, so their bytes are the run form's with one field set.
  order  two selected elements on a page with no access, the earlier element at the HIGHER address: #PF, and the address
         reported lies inside the earlier element.
  resume the same two, and where the scale allows a third that straddles the page's start. The fault handler opens the page
         and returns: the instruction, restarted by the processor, must end in the state of one uninterrupted step.

THE EXPECTATION is `step` below, a TEXTBOOK written over byte arrays from the SDM's pseudocode (Vol. 2C, VPGATHERDD/VPGATHERDQ
and VPSCATTERDD/VPSCATTERDQ/VPSCATTERQD/VPSCATTERQQ), independently of the Lean model. Each wrong rule of D581 P3 must
disagree on at least one row (`--refuse-wrong`).

THE BYTES have two origins: clang's assembly of each text (`--bytes` writes the BYTES block below) and `encode` below, the SDM's
EVEX and VSIB layout. The selftest requires the two to agree on all.

THE FRAME is set BW's (`mk_evexk_rows.frame()`), run by `evexvs_probe.c`.

THE PINS (`Tests/AnchorsEvexGather.lean`, `Tests/AnchorsEvexScatter.lean`): every run, same and ud row but EVEX.b's, which no
`Op` spells beside an opmask. ORDER and RESUME are not pinned: the model's memory is total, so it has no page fault to state.

Usage: mk_evexvs_rows.py [--plant | --plant-k | --plant-order | --plant-op | --summary | --refuse-wrong | --asm | --bytes |
                          --anchors-gather | --anchors-scatter | --check |
                          --check-population | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_rows as AT  # noqa: E402  set AT: the frame's registers, the buffer's byte function, q()
import mk_evexk_rows as BW  # noqa: E402  set BW: k0-k7 in the frame

REGS, MID = AT.REGS, AT.MID
BUF = len(AT.REF)                   # the guard page starts at buf + BUF
GL = 256                            # the bytes of the guard page a row may reach, seeded as the buffer is
MEM = bytes(AT.byte(k) for k in range(BUF + GL))
M64 = (1 << 64) - 1
LENS = ((128, "x"), (256, "y"), (512, "z"))
RUN, UD, PF, RES = 0, 2, 3, 4       # a row's want (set CA's numbers): it runs, #UD, #PF, or #PF then restarted to the end
WILD_D = (0x7FFFFFF0, -0x7FFFFFF0, 0x40000000)
WILD_Q = (0x0123456789ABCDE8, -0x0123456789ABCDE8, 0x0055555555555550)

# kind -> (index is 64-bit, data is 64-bit, the FP spelling)
KINDS = {"dd": (0, 0, 0), "dq": (0, 1, 0), "qd": (1, 0, 0), "qq": (1, 1, 0),
         "dps": (0, 0, 1), "dpd": (0, 1, 1), "qps": (1, 0, 1), "qpd": (1, 1, 1)}
PAIRS = ((17, 1), (1, 17), (18, 3), (2, 19), (3, 2), (19, 18))    # (data, index): the first two share their low four bits


def mnemonic(gs, kind):
    return "v%s%s%s" % ("" if KINDS[kind][2] else "p", "gather" if gs == "g" else "scatter", kind)


def dims(op):
    """(element bytes, index bytes, n)"""
    iq, dq, _fp = KINDS[op[3]]
    eb, ib = 8 if dq else 4, 8 if iq else 4
    return eb, ib, op[4] // 8 // max(eb, ib)


def reg(bits, r):
    return "%%%smm%d" % ("x" if bits <= 128 else "y" if bits == 256 else "z", r)


def text(gs, kind, ln, d, x, k, scale, disp):
    iq, dq, _fp = KINDS[kind]
    wd, wi = 64 if dq else 32, 64 if iq else 32
    n = ln // max(wd, wi)
    mem = "%s(%%rbx,%s,%d)" % (("-0x%x" % -disp if disp < 0 else "0x%x" % disp) if disp else "", reg(n * wi, x), scale)
    dr = reg(n * wd, d)
    return "%s %s" % (mnemonic(gs, kind), "%s, %s {%%k%d}" % (mem, dr, k) if gs == "g" else "%s, %s {%%k%d}" % (dr, mem, k))


def ops():
    """(fn, class, g|s, kind, VEX length, data reg, index reg, k, scale, disp, text)"""
    out, i = [], 0
    for gs in "gs":
        for ki, kind in enumerate(KINDS):
            for li, (ln, t) in enumerate(LENS):
                (d, x), k, scale = PAIRS[i % 6], 1 + i % 7, (1, 2, 4, 8)[(ki + li) % 4]
                eb = 8 if KINDS[kind][1] else 4
                disp = (0, 16 * eb, -3 * eb, 0x123)[(ki // 4 + li + (gs == "s")) % 4]
                i += 1
                out.append(("v%s_%s_%s_%d_%d_k%d" % (gs, kind, t, d, x, k), "run", gs, kind, ln, d, x, k, scale, disp))
    for cls, gs in (("di", "g"), ("si", "s"), ("z", "g"), ("z", "s"), ("k0", "g"), ("k0", "s"), ("b", "g"), ("b", "s")):
        for ki, kind in enumerate(KINDS):
            d, x = ((17, 1), (2, 18))[ki % 2] if cls not in ("di", "si") else ((17, 17), (2, 2))[ki % 2]
            k, scale = 1 + i % 7, (1, 2, 4, 8)[ki % 4]
            i += 1
            out.append(("v%s_%s_%s" % (gs, kind, cls), cls, gs, kind, 512, d, x, k, scale, 0))
    return [o + (text(*o[2:]),) for o in out]


OPS = ops()


def encode(op):
    """The SDM's layout: 62 P0 P1 P2 opcode ModRM SIB [disp8*N | disp32], the index's bit 3 in X and bit 4 in V′."""
    _fn, cls, gs, kind, ln, d, x, k, scale, disp, _t = op
    iq, dq, fp = KINDS[kind]
    eb = 8 if dq else 4
    p0 = (~d >> 3 & 1) << 7 | (~x >> 3 & 1) << 6 | 1 << 5 | (~d >> 4 & 1) << 4 | 2
    p1 = dq << 7 | 0xF << 3 | 1 << 2 | 1
    p2 = (cls == "z") << 7 | {128: 0, 256: 1, 512: 2}[ln] << 5 | (cls == "b") << 4 | (~x >> 4 & 1) << 3 | (0 if cls == "k0" else k)
    if disp == 0:
        mod, db = 0, b""
    elif disp % eb == 0 and -128 <= disp // eb < 128:
        mod, db = 1, (disp // eb & 0xFF).to_bytes(1, "little")
    else:
        mod, db = 2, (disp & 0xFFFFFFFF).to_bytes(4, "little")
    sib = {1: 0, 2: 1, 4: 2, 8: 3}[scale] << 6 | (x & 7) << 3 | 3
    return (bytes([0x62, p0, p1, p2, (0x90 if gs == "g" else 0xA0) | fp << 1 | iq, mod << 6 | (d & 7) << 3 | 4, sib]) + db).hex()


def code(op):
    """the function's bytes: clang's, with P2's z set, aaa cleared or b set for the three classes no assembler takes."""
    b = bytearray.fromhex(BYTES[op[0]])
    if op[1] == "z":
        b[3] |= 0x80
    elif op[1] == "k0":
        b[3] &= 0xF8
    elif op[1] == "b":
        b[3] |= 0x10
    return b.hex()


def sext(v, w):
    return v - (1 << w) if v >> (w - 1) else v


def addresses(op, regs, defect=None):
    """each element's byte offset in MEM (any integer: one outside is an address no row's page answers)."""
    _eb, ib, n = dims(op)
    x, scale, disp = op[6], op[8], op[9]
    out = []
    for j in range(64 // ib):
        raw = int.from_bytes(regs[x][j * ib:(j + 1) * ib], "little")
        a = (raw if defect == "w1-index-zext" else sext(raw, 8 * ib)) * scale
        if defect != "w9-no-wrap":
            a = sext(a & M64, 64)
        out.append(MID + a + disp)
    return out[:n] if defect != "w8-n-by-data" else out


def step(op, regs, ks, defect=None, resume=False):
    """THE TEXTBOOK: (want, regs', k', memory', the offsets [lo, hi) a reported fault address lies in)."""
    _fn, cls, gs, kind, ln, d, x, k = op[:8]
    eb, _ib, n = dims(op)
    same = (regs, ks, MEM)
    if cls == "b" or (cls == "z" and defect != "w12-z-merges") or (cls == "k0" and defect != "w13-k0-all"):
        return (UD,) + same + (None,)
    clash = d % 16 == x % 16 if defect == "w15-low-four" else d == x
    if clash and (gs == "g" and defect != "w10-dst-index-runs" or gs == "s" and defect == "w11-src-index-ud"):
        return (UD,) + same + (None,)
    m = M64 if cls == "k0" else ks[k]
    ad = addresses(op, regs, defect)
    if defect == "w8-n-by-data":
        n = min(ln // 8 // eb, len(ad))
    sel = [j for j in range(n) if m >> j & 1]
    hit = [j for j in sel if ad[j] + eb > BUF]
    if hit and not resume:
        j = min(hit, key=lambda j: ad[j]) if defect == "w14-order-by-address" else hit[0]
        if not 0 <= ad[j] < BUF + GL:
            return (-1,) + same + (None,)               # an address no page of the probe answers: only a wrong rule gets here
        return (PF,) + same + ((max(ad[j], BUF), ad[j] + eb),)
    if any(not 0 <= ad[j] <= BUF + GL - eb for j in sel):
        return (-1,) + same + (None,)
    v, kk, mem = dict(regs), list(ks), bytearray(MEM)
    if gs == "g":
        keep = 64 if defect == "w5-upper-kept" or (defect == "w6-empty-untouched" and not sel) else n * eb
        out = bytearray(regs[d][:keep] + bytes(64 - keep))
        for j in range(n):
            if j in sel:
                out[j * eb:(j + 1) * eb] = MEM[ad[j]:ad[j] + eb]
            elif defect == "w16-unselected-zero":
                out[j * eb:(j + 1) * eb] = bytes(eb)
        v[d] = bytes(out)
    else:
        for j in reversed(sel) if defect == "w7-first-wins" else sel:
            mem[ad[j]:ad[j] + eb] = regs[d][j * eb:(j + 1) * eb]
    if cls != "k0" and defect != "w2-k-kept" and not (defect == "w4-empty-k-kept" and not sel):
        kk[k] = ks[k] & ~((1 << n) - 1) & M64 if defect == "w3-k-high-kept" else 0
    return (RES if hit else RUN), v, kk, bytes(mem), None


WRONG = [
    ("(w1) the index zero-extended", "w1-index-zext"),
    ("(w2) the opmask left as it was", "w2-k-kept"),
    ("(w3) only the n bits that were read are cleared", "w3-k-high-kept"),
    ("(w4) the opmask left as it was when nothing is selected", "w4-empty-k-kept"),
    ("(w5) a gather's bits at and above n × the data width kept", "w5-upper-kept"),
    ("(w6) a gather that selects nothing leaves its destination whole", "w6-empty-untouched"),
    ("(w7) overlapping scatter elements: the LOWER element's bytes remain", "w7-first-wins"),
    ("(w8) n by the data width alone", "w8-n-by-data"),
    ("(w9) the scaled index not reduced mod 2^64", "w9-no-wrap"),
    ("(w10) a gather onto its own index runs", "w10-dst-index-runs"),
    ("(w11) a scatter of its own index is #UD", "w11-src-index-ud"),
    ("(w12) {z} read as merging", "w12-z-merges"),
    ("(w13) EVEX.aaa = 0 read as every element selected", "w13-k0-all"),
    ("(w14) the fault reported is the one at the lowest address", "w14-order-by-address"),
    ("(w15) the destination and the index compared on their low four bits", "w15-low-four"),
    ("(w16) a gather's unselected elements zeroed", "w16-unselected-zero"),
]

ROWS = []
NROWS = 416


def index_for(op, off):
    """the index value whose address is buffer offset `off`, or None where the scale does not reach it."""
    t = off - MID - op[9]
    return t // op[8] if t % op[8] == 0 else None


def reach(op, lo, hi):
    """the first offset in [lo, hi) the scale reaches."""
    return next((o for o in range(lo, hi) if index_for(op, o) is not None), None)


def cases(op, rnd):
    """(tag, opmask value, the n index values, resume?)"""
    _fn, cls, gs, kind, ln, _d, _x, _k, scale, disp = op[:10]
    eb, ib, n = dims(op)
    full, odd, even = (1 << n) - 1, 0xAAAA & (1 << n) - 1, 0x5555 & (1 << n) - 1
    above = M64 & ~full

    def near():
        lo, hi = -((MID - 128 + disp) // scale), (BUF - MID - 128 - disp) // scale
        return rnd.randrange(lo, hi)

    def wild():
        return rnd.choice(WILD_Q if ib == 8 else WILD_D)
    if cls in ("z", "k0", "b"):
        return [(cls, full, [near() for _ in range(n)], False)]
    if cls == "di":
        return [("all", full, [near() for _ in range(n)], False), ("empty", 0, [near() for _ in range(n)], False)]
    if cls == "si":
        return [("all", full, [near() for _ in range(n)], False), ("high", odd | above, [near() for _ in range(n)], False)]
    c = near()
    out = [("all", full, [near() for _ in range(n)], False),
           ("high", odd | above, [near() for _ in range(n)], False),
           ("none", above, [wild() for _ in range(n)], False),
           ("zero", 0, [wild() for _ in range(n)], False),
           ("wild", even, [near() if j % 2 == 0 else wild() for j in range(n)], False),
           ("dup", full, [c if j < 2 else c + rnd.randrange(3) for j in range(n)], False)]
    if ib == 8 and scale > 1:
        out.append(("wrap", full, [near() + (1 << 64) // scale * rnd.randrange(1, scale) for _ in range(n)], False))
    if ln == 512:
        p = [near() for _ in range(n)]
        p[2] = index_for(op, reach(op, BUF + 128 + 8 * rnd.randrange(8), BUF + GL - eb))
        p[5] = index_for(op, reach(op, BUF + 16 + 8 * rnd.randrange(8), BUF + 128))
        out.append(("order", full, list(p), False))
        s = reach(op, BUF - eb + 1, BUF)
        if s is not None:
            p[6] = index_for(op, s)
        out.append(("resume", full, p, True))
    return out


def build():
    """(name, op, seeds, kseed, flags, want, regs', k', memory', fault range)"""
    ROWS.clear()
    rnd = random.Random(5811)
    for op in OPS:
        eb, ib, n = dims(op)
        for tag, m, idx, resume in cases(op, rnd):
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            low = b"".join((v & ((1 << 8 * ib) - 1)).to_bytes(ib, "little") for v in idx)
            seeds[op[6]] = low + seeds[op[6]][len(low):]
            ks = [rnd.getrandbits(64) for _ in range(8)]
            ks[op[7]] = m
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS.append(("%s_%s" % (op[0], tag), op, seeds, ks, f) + step(op, seeds, ks, None, resume))


def disagreements(defect):
    return [r[0] for r in ROWS if step(r[1], r[2], r[3], defect, r[0].endswith("_resume")) != tuple(r[5:10])]


def plants():
    """the rows the plants corrupt, found by what they are: a scatter's memory, a gather's opmask, the order of two faults."""
    data = next(r[0] for r in ROWS if r[1][2] == "s" and r[1][3] == "dq" and r[1][4] == 512 and r[0].endswith("_dup"))
    kk = next(r[0] for r in ROWS if r[1][2] == "g" and r[1][3] == "dd" and r[1][4] == 256 and r[0].endswith("_none"))
    order = next(r[0] for r in ROWS if r[1][2] == "g" and r[1][3] == "qq" and r[0].endswith("_order"))
    return data, kk, order


def asm():
    out = ["/* hwprobe/evexvs_ops.S — D581 set CC: the EVEX gathers and scatters in set BW's frame, run by evexvs_probe.c.",
           "   GENERATED by `mk_evexvs_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe",
           "   refuses the run unless each function's bytes are the ones declared here. Every instruction is carried as its",
           "   bytes: an assembler warns on a gather onto its own index and takes none of the `{z}`, aaa = 0 and b forms. */",
           "",
           "/* UDAT labels an encoding that does not exist: AT's expansion, under a name the census's forms reader leaves out. */",
           "#define UDAT(name) AT(name)", "", BW.frame()]
    note = {"z": " with {z}", "k0": " with EVEX.aaa = 0", "b": " with EVEX.b"}
    for op in OPS:
        bs = code(op)
        pair = [bs[i:i + 2] for i in range(0, len(bs), 2)]
        out += ["FN(%s)" % op[0], "        PRE", "%s(%s_at)" % ("UDAT" if op[1] in note else "AT", op[0]),
                "        .byte %s  /* %s%s */" % (", ".join("0x" + x for x in pair), op[10], note.get(op[1], "")), "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_k=False, plant_order=False, plant_op=False):
    pd, pk, po = plants()
    out = ["/* GENERATED by hwprobe/mk_evexvs_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-k", plant_k), (" --plant-order", plant_order), (" --plant-op", plant_op)) if on),
        "#include <stdint.h>"] + [x.replace("bytes[8]", "bytes[12]") for x in BW.structs()
                                  if not x.startswith(("struct kzrow", "  uint64_t z[48], w[48]"))]
    out += ["/* want: 0 RUN, 2 #UD, 3 #PF at an address in guard + [flo, fhi), 4 #PF, the page opened, and run to the end. k and kw:",
            "   the opmasks before and after. The wanted memory is the seeded one with each patch's byte at its offset. */",
            "struct vspatch { unsigned short off; unsigned char b; };",
            "struct vsrow { const char *name; kzfn fn; const unsigned char *at; int want; unsigned f;",
            "  uint64_t z[48], w[48], k[8], kw[8]; int flo, fhi; int np; const struct vspatch *p; };",
            "#define VS_GUARD_LEN %d" % GL]
    for op in OPS:
        out += ["void %s(struct kzio *, unsigned char *);" % op[0], "extern const unsigned char %s_at[];" % op[0]]
    body = []
    for i, (name, op, seeds, ks, f, want, wr, kk, wmem, fr) in enumerate(ROWS):
        z, o = b"".join(seeds[r] for r in REGS), b"".join(bytes(wr[r]) for r in REGS)
        patch = [[p, wmem[p]] for p in range(len(MEM)) if wmem[p] != MEM[p]]
        kk = list(kk)
        lo, hi = (fr[0] - BUF, fr[1] - BUF) if fr else (0, 0)
        if plant and name == pd:
            patch[0][1] ^= 1
        if plant_k and name == pk:
            kk[op[7]] ^= 1 << 63
        if plant_order and name == po:
            lo, hi = (x - BUF for x in step(op, seeds, ks, "w14-order-by-address")[4])
        if patch:
            out.append("static const struct vspatch P%d[] = {%s};" % (i, ", ".join("{%d, 0x%02x}" % (a, b) for a, b in patch)))
        body.append('  {"%s", %s, %s_at, %d, 0x%03x, {%s}, {%s}, {%s}, {%s}, %d, %d, %d, %s},' % (
            name, op[0], op[0], want, f, AT.q(z), AT.q(o), ", ".join("0x%016xULL" % x for x in ks),
            ", ".join("0x%016xULL" % x for x in kk), lo, hi, len(patch), "P%d" % i if patch else "0"))
    out += ["static const struct vsrow VSROWS[] = {"] + body + ["};", "static const struct kzop KZOPS[] = {"]
    for i, op in enumerate(OPS):
        bb = bytearray.fromhex(code(op))
        if plant_op and i == 0:
            bb[-1] ^= 0x01
        out.append('  {"%s", %s_at, %d, {%s}},' % (op[0], op[0], len(bb), ", ".join("0x%02x" % x for x in bb)))
    out.append("};")
    return "\n".join(out) + "\n"


def bytes_module():
    """The `BYTES = {…}` block below: clang's bytes for every text (a z, k0 or b function's text is its run form)."""
    import oracle_availability as OA
    got = OA.encode_forms([op[10] for op in OPS])
    bad = [(op[0], got[op[10]]) for op in OPS if not re.fullmatch("[0-9a-f]+", got[op[10]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    return "\n".join(["BYTES = {"] + ['    "%s": "%s",' % (op[0], got[op[10]]) for op in OPS] + ["}", ""])


# clang's encoding of every text, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "vg_dd_x_17_1_k1": "62e27d09900c0b",
    "vg_dd_y_1_17_k2": "62f27d22904c4b10",
    "vg_dd_z_18_3_k3": "62e27d4b90549bfd",
    "vg_dq_x_2_19_k4": "62f2fd0490145b",
    "vg_dq_y_3_2_k5": "62f2fd2d905c9310",
    "vg_dq_z_19_18_k6": "62e2fd46905cd3fd",
    "vg_qd_x_17_1_k7": "62e27d0f910c8b",
    "vg_qd_y_1_17_k1": "62f27d21914ccb10",
    "vg_qd_z_18_3_k2": "62e27d4a91541bfd",
    "vg_qq_x_2_19_k3": "62f2fd039114db",
    "vg_qq_y_3_2_k4": "62f2fd2c915c1310",
    "vg_qq_z_19_18_k5": "62e2fd45915c53fd",
    "vg_dps_x_17_1_k6": "62e27d0e924c0b10",
    "vg_dps_y_1_17_k7": "62f27d27924c4bfd",
    "vg_dps_z_18_3_k1": "62e27d4992949b23010000",
    "vg_dpd_x_2_19_k2": "62f2fd0292545b10",
    "vg_dpd_y_3_2_k3": "62f2fd2b925c93fd",
    "vg_dpd_z_19_18_k4": "62e2fd44929cd323010000",
    "vg_qps_x_17_1_k5": "62e27d0d934c8b10",
    "vg_qps_y_1_17_k6": "62f27d26934ccbfd",
    "vg_qps_z_18_3_k7": "62e27d4f93941b23010000",
    "vg_qpd_x_2_19_k1": "62f2fd019354db10",
    "vg_qpd_y_3_2_k2": "62f2fd2a935c13fd",
    "vg_qpd_z_19_18_k3": "62e2fd43939c5323010000",
    "vs_dd_x_17_1_k4": "62e27d0ca04c0b10",
    "vs_dd_y_1_17_k5": "62f27d25a04c4bfd",
    "vs_dd_z_18_3_k6": "62e27d4ea0949b23010000",
    "vs_dq_x_2_19_k7": "62f2fd07a0545b10",
    "vs_dq_y_3_2_k1": "62f2fd29a05c93fd",
    "vs_dq_z_19_18_k2": "62e2fd42a09cd323010000",
    "vs_qd_x_17_1_k3": "62e27d0ba14c8b10",
    "vs_qd_y_1_17_k4": "62f27d24a14ccbfd",
    "vs_qd_z_18_3_k5": "62e27d4da1941b23010000",
    "vs_qq_x_2_19_k6": "62f2fd06a154db10",
    "vs_qq_y_3_2_k7": "62f2fd2fa15c13fd",
    "vs_qq_z_19_18_k1": "62e2fd41a19c5323010000",
    "vs_dps_x_17_1_k2": "62e27d0aa24c0bfd",
    "vs_dps_y_1_17_k3": "62f27d23a28c4b23010000",
    "vs_dps_z_18_3_k4": "62e27d4ca2149b",
    "vs_dpd_x_2_19_k5": "62f2fd05a2545bfd",
    "vs_dpd_y_3_2_k6": "62f2fd2ea29c9323010000",
    "vs_dpd_z_19_18_k7": "62e2fd47a21cd3",
    "vs_qps_x_17_1_k1": "62e27d09a34c8bfd",
    "vs_qps_y_1_17_k2": "62f27d22a38ccb23010000",
    "vs_qps_z_18_3_k3": "62e27d4ba3141b",
    "vs_qpd_x_2_19_k4": "62f2fd04a354dbfd",
    "vs_qpd_y_3_2_k5": "62f2fd2da39c1323010000",
    "vs_qpd_z_19_18_k6": "62e2fd46a31c53",
    "vg_dd_di": "62e27d47900c0b",
    "vg_dq_di": "62f2fd49901453",
    "vg_qd_di": "62e27d42910c8b",
    "vg_qq_di": "62f2fd4b9114d3",
    "vg_dps_di": "62e27d44920c0b",
    "vg_dpd_di": "62f2fd4d921453",
    "vg_qps_di": "62e27d46930c8b",
    "vg_qpd_di": "62f2fd4f9314d3",
    "vs_dd_si": "62e27d41a00c0b",
    "vs_dq_si": "62f2fd4aa01453",
    "vs_qd_si": "62e27d43a10c8b",
    "vs_qq_si": "62f2fd4ca114d3",
    "vs_dps_si": "62e27d45a20c0b",
    "vs_dpd_si": "62f2fd4ea21453",
    "vs_qps_si": "62e27d47a30c8b",
    "vs_qpd_si": "62f2fd49a314d3",
    "vg_dd_z": "62e27d4a900c0b",
    "vg_dq_z": "62f2fd43901453",
    "vg_qd_z": "62e27d4c910c8b",
    "vg_qq_z": "62f2fd459114d3",
    "vg_dps_z": "62e27d4e920c0b",
    "vg_dpd_z": "62f2fd47921453",
    "vg_qps_z": "62e27d49930c8b",
    "vg_qpd_z": "62f2fd429314d3",
    "vs_dd_z": "62e27d4ba00c0b",
    "vs_dq_z": "62f2fd44a01453",
    "vs_qd_z": "62e27d4da10c8b",
    "vs_qq_z": "62f2fd46a114d3",
    "vs_dps_z": "62e27d4fa20c0b",
    "vs_dpd_z": "62f2fd41a21453",
    "vs_qps_z": "62e27d4aa30c8b",
    "vs_qpd_z": "62f2fd43a314d3",
    "vg_dd_k0": "62e27d4c900c0b",
    "vg_dq_k0": "62f2fd45901453",
    "vg_qd_k0": "62e27d4e910c8b",
    "vg_qq_k0": "62f2fd479114d3",
    "vg_dps_k0": "62e27d49920c0b",
    "vg_dpd_k0": "62f2fd42921453",
    "vg_qps_k0": "62e27d4b930c8b",
    "vg_qpd_k0": "62f2fd449314d3",
    "vs_dd_k0": "62e27d4da00c0b",
    "vs_dq_k0": "62f2fd46a01453",
    "vs_qd_k0": "62e27d4fa10c8b",
    "vs_qq_k0": "62f2fd41a114d3",
    "vs_dps_k0": "62e27d4aa20c0b",
    "vs_dpd_k0": "62f2fd43a21453",
    "vs_qps_k0": "62e27d4ca30c8b",
    "vs_qpd_k0": "62f2fd45a314d3",
    "vg_dd_b": "62e27d4e900c0b",
    "vg_dq_b": "62f2fd47901453",
    "vg_qd_b": "62e27d49910c8b",
    "vg_qq_b": "62f2fd429114d3",
    "vg_dps_b": "62e27d4b920c0b",
    "vg_dpd_b": "62f2fd44921453",
    "vg_qps_b": "62e27d4d930c8b",
    "vg_qpd_b": "62f2fd469314d3",
    "vs_dd_b": "62e27d4fa00c0b",
    "vs_dq_b": "62f2fd41a01453",
    "vs_qd_b": "62e27d4aa10c8b",
    "vs_qq_b": "62f2fd43a114d3",
    "vs_dps_b": "62e27d4ca20c0b",
    "vs_dpd_b": "62f2fd45a21453",
    "vs_qps_b": "62e27d4ea30c8b",
    "vs_qpd_b": "62f2fd47a314d3",
}


UNITS = {"g": os.path.join(ROOT, "Tests", "AnchorsEvexGather.lean"), "s": os.path.join(ROOT, "Tests", "AnchorsEvexScatter.lean")}
BEGIN = "-- ⟦D581 SET-CC PINS BEGIN — GENERATED by hwprobe/mk_evexvs_rows.py --anchors-%s; change it and regenerate⟧"
END = "-- ⟦D581 SET-CC PINS END⟧"
TY = " × ".join(["BitVec 512"] * 6 + ["BitVec 64"] * 9 + ["List (Nat × BitVec 64)", "BitVec 512", "Bool"])


def pinned(gs):
    """every row of one operation but ORDER, RESUME (no page of the model can fault) and EVEX.b (`Op.evexkm`, D589, spells it beside an opmask, and halts these forms)."""
    return [r for r in ROWS if r[1][2] == gs and r[5] in (RUN, UD) and r[1][1] != "b"]


def instr(op):
    """(the model's instruction, its length): `.evexk` over the operation, or `.evex` where EVEX.aaa = 0."""
    _fn, cls, gs, kind, ln, d, x, k, scale, disp = op[:10]
    import mk_evexmov_anchors as AA
    iq, dq, fp = ("true" if b else "false" for b in KINDS[kind])
    ea = "{ base := .rbx, index := %s, scale := .s%d, disp := 0x%016x }" % (AA.ZREG[x], scale, disp & M64)
    body = "(.%s %s %s %s %s %s)" % ("gather" if gs == "g" else "scatter", fp, iq, dq, AA.LEN[ln],
                                    "(%s) %s" % (AA.ZREG[d], ea) if gs == "g" else "%s (%s)" % (ea, AA.ZREG[d]))
    n = len(code(op)) // 2
    return "⟨%s, %d⟩" % (".evex " + body if cls == "k0" else ".evexk .k%d %s %s" % (k, "true" if cls == "z" else "false", body), n), n


def memory_list(op, regs, ks, want, wmem):
    """gather: (offset, value) of each SELECTED element, what the model's memory must hold. scatter: (offset, the 8 bytes there
    at the end) of each selected element, over a memory that starts at zero: the bytes no element writes are the frame theorem's."""
    if want != RUN:
        return []
    eb, _ib, n = dims(op)
    ad = addresses(op, regs)
    sel = [ad[j] for j in range(n) if ks[op[7]] >> j & 1]
    if op[2] == "g":
        return [(a, int.from_bytes(MEM[a:a + eb], "little")) for a in sel]
    written = {a + i for a in sel for i in range(eb)}
    return [(a, sum(wmem[p] << 8 * i for i, p in enumerate(range(a, a + 8)) if p in written)) for a in sel]


WHY = {("g", "z"): "an EVEX gather with zeroing-masking (#UD)", ("s", "z"): "a scatter with zeroing-masking (#UD)",
       ("g", "k0"): "an EVEX gather or scatter with no opmask, EVEX.aaa = 0 (#UD)",
       ("s", "k0"): "an EVEX gather or scatter with no opmask, EVEX.aaa = 0 (#UD)",
       ("g", "di"): "an EVEX gather whose destination is its index register (#UD)"}


def why(op, rows):
    """The reason the model must stop for on this function's fault rows, as `vsAgrees`'s last argument; empty where no row faults.
    A class with a fault row and no reason here is refused, and so is a function with rows of both kinds."""
    ran = {r[5] == RUN for r in rows}
    if ran == {True}:
        return ""
    if ran != {False} or (op[2], op[1]) not in WHY:
        raise SystemExit("⛔ mk_evexvs_rows: %s has fault rows and no single reason (class %s)" % (op[0], op[1]))
    return ' (.illegalOperands "%s")' % WHY[op[2], op[1]]


def anchors_block(gs):
    """One theorem per function of one operation, over its pinned rows."""
    import mk_evexmov_anchors as AA
    rows_ = pinned(gs)
    lines = [BEGIN % ("gather" if gs == "g" else "scatter")]
    for op in [o for o in OPS if o[2] == gs and o[1] != "b"]:
        ins, n = instr(op)
        rows = [r for r in rows_ if r[1] is op]
        lines += ["", "set_option maxRecDepth 8000 in", "theorem d581_%s_pins :" % op[0],
                  "  ([  -- hwprobe's %s rows (%d) · %s%s · x86isa refuses it" % (
                      op[0], len(rows), op[10], {"z": " with {z}", "k0": " with EVEX.aaa = 0"}.get(op[1], ""))]
        for i, (name, _op, seeds, ks, f, want, wr, _kk, wmem, _fr) in enumerate(rows):
            ml = memory_list(op, seeds, ks, want, wmem)
            lines.append("    (%s, 0x%03x, %s, [%s], %s, %s)%s  -- %s%s" % (
                ", ".join(AA.hx(seeds[r]) for r in REGS), f, ", ".join("0x%016x" % x for x in ks),
                ", ".join("(%d, 0x%x)" % av for av in ml), AA.hx(wr[op[5]]) if gs == "g" and want == RUN else "0",
                "false" if want == RUN else "true", "," if i + 1 < len(rows) else "", name, "" if want == RUN else " (#UD)"))
        kw = "{ s.kmask with k%d := 0 }" % op[7]
        lines += ["  ] : List (%s)).all" % TY,
                  "    (fun (z1, z2, z3, z17, z18, z19, f, k0, k1, k2, k3, k4, k5, k6, k7, ml, %s, flt) =>" % ("w" if gs == "g" else "_w"),
                  "      let s := vsPre z1 z2 z3 z17 z18 z19 f ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ %s" % (
                      "%s ml" % (".q" if dims(op)[0] == 8 else ".d") if gs == "g" else ".q []"),
                  "      let t := step %s s" % ins,
                  "      vsAgrees t s %d %s %s %s flt%s) = true := by decide" % (
                      n, kw, "(some (%s, w))" % AA.ZREG[op[5]] if gs == "g" else "none", "[]" if gs == "g" else "ml", why(op, rows))]
    return lines + ["", END]


def anchors_check(gs):
    """(ok, message): the committed block equals --anchors-*'s output byte for byte."""
    path = UNITS[gs]
    if not os.path.exists(path):
        return False, "%s is absent" % os.path.basename(path)
    t, begin = open(path, encoding="utf-8").read(), BEGIN % ("gather" if gs == "g" else "scatter")
    if t.count(begin) != 1 or t.count(END) != 1:
        return False, "%s: the markers are not each present once" % os.path.basename(path)
    got, want = t[t.index(begin):t.index(END) + len(END)], "\n".join(anchors_block(gs))
    return got == want, "%s: the pinned block %s the generator's output (%d rows)" % (
        os.path.basename(path), "equals" if got == want else "DIFFERS from", len(pinned(gs)))


def check_population():
    """(ok, message): the names this set runs, the mnemonics of every `EvexOp.gather` and `.scatter` the BUILT model emits (with
    their mask widths), and the census's credit (`vsibTable`) are one set (D581 §2.5)."""
    import check_evex_elem as E
    import demand_census as dc
    mine = {mnemonic(gs, k): 64 if KINDS[k][1] else 32 for gs in "gs" for k in KINDS}
    model, bad = {}, []
    for mn, mask, bc, op, _wm in E.emit():
        if re.match(r"X86\.EvexOp\.(gather|scatter)\b", op):
            model[mn] = int(mask) if mask.isdigit() else mask
            bad += [mn] if bc != "-" else []
    table = dc.vsib_mnemonics()
    ok = mine == model and set(mine) == set(table) and not bad
    return ok, "%d names run here, %d in the model's two constructors, %d in vsibTable; broadcast widths declared: %s" % (
        len(mine), len(model), len(table), bad or "none")


def summary():
    c = {v: sum(1 for r in ROWS if r[5] == v) for v in (RUN, UD, PF, RES)}
    pd, pk, po = plants()
    return ("rows %d functions %d ud %d pf %d resume %d plant %s plant-k %s plant-order %s plant-op %s\n"
            % (len(ROWS), len(OPS), c[UD], c[PF], c[RES], pd, pk, po, OPS[0][0])
            + "set CC: %d gather and %d scatter functions at three lengths; %d functions on a #UD or register-clash question" % (
                sum(o[1] == "run" and o[2] == "g" for o in OPS), sum(o[1] == "run" and o[2] == "s" for o in OPS),
                sum(o[1] != "run" for o in OPS)))


def selftest():
    ok = True

    def arm(cond, what):
        nonlocal ok
        print("  %s %s" % ("✔" if cond else "✘", what))
        ok = ok and bool(cond)

    build()
    runs = [o for o in OPS if o[1] == "run"]
    cnt = {v: sum(1 for r in ROWS if r[5] == v) for v in (RUN, UD, PF, RES)}
    tag = {r[0]: r[0].rsplit("_", 1)[1] for r in ROWS}
    # reader-gemini on 7e913242 (LOW-4): `why` refused two things and no arm asked it
    def refuses(op, verdicts):
        try:
            why(op, [(None,) * 5 + (v,) for v in verdicts])
            return False
        except SystemExit:
            return True
    z = next(o for o in OPS if (o[2], o[1]) == ("g", "z"))
    arm(why(z, [(None,) * 5 + (UD,)]) == ' (.illegalOperands "%s")' % WHY["g", "z"] and why(runs[0], [(None,) * 5 + (RUN,)]) == "",
        "a function's fault rows name its class's reason, and one that runs names none")
    arm(refuses(z, [RUN, UD]) and refuses(runs[0], [UD]), "a function with rows of both kinds refuses, and so does a fault of a class with no reason")
    arm(len(OPS) == len({o[0] for o in OPS}) == 112 and len(ROWS) == len(tag) == NROWS,
        "112 functions and %d rows, names distinct (%d, %d)" % (NROWS, len(OPS), len(ROWS)))
    arm(sum(cnt.values()) == len(ROWS) and (cnt[UD], cnt[PF], cnt[RES]) == (64, 16, 16),
        "every row has a want the probe knows: 64 #UD, 16 #PF, 16 restarted (%d, %d, %d)" % (cnt[UD], cnt[PF], cnt[RES]))
    arm((len(pinned("g")), len(pinned("s"))) == (184, 184), "368 rows are pinned, 184 an operation (%d, %d)" % (len(pinned("g")), len(pinned("s"))))
    arm(sorted(BYTES) == sorted(op[0] for op in OPS), "BYTES has exactly one entry per function")
    base = {o[0]: encode(("", "run") + o[2:]) for o in OPS}
    arm(all(BYTES[o[0]] == base[o[0]] for o in OPS), "clang's bytes equal `encode`'s, the SDM's layout written out, for all %d" % len(OPS))
    arm(all(code(o) == encode(o) for o in OPS), "and so do the bytes run, with z set, aaa cleared or b set where the class says so")
    for gs, nm in (("g", "gathers"), ("s", "scatters")):
        rs = [o for o in runs if o[2] == gs]
        arm({(o[3], o[4]) for o in rs} == {(k, ln) for k in KINDS for ln, _t in LENS} and {o[8] for o in rs} == {1, 2, 4, 8}
            and {o[7] for o in rs} == set(range(1, 8)) and {(o[5], o[6]) for o in rs} == set(PAIRS)
            and len({(o[9] > 0) - (o[9] < 0) for o in rs}) == 3 and any(o[9] == 0x123 for o in rs),
            "the %s cover 8 names at 3 lengths, 4 scales, k1-k7, 6 register pairs, and no, positive, negative and 32-bit displacements" % nm)
    arm(all(r[2][r[1][6]] == r[2][r[1][5]] for r in ROWS if r[1][1] in ("di", "si")) and
        all(o[5] == o[6] for o in OPS if o[1] in ("di", "si")) and all(o[5] != o[6] for o in OPS if o[1] not in ("di", "si")),
        "the data register is the index exactly in the two clash classes")
    res = {d: disagreements(d) for _l, d in WRONG}
    for label, d in WRONG:
        arm(len(res[d]) > 0, "%s: refused on %d row(s), e.g. %s" % (label, len(res[d]), res[d][0] if res[d] else "NONE"))

    def named(*tags, cls=None, gs=None):
        return {r[0] for r in ROWS if tag[r[0]] in tags and (cls is None or r[1][1] == cls) and (gs is None or r[1][2] == gs)}
    arm(set(res["w4-empty-k-kept"]) == named("none"), "(w4) is refused on exactly the 48 NONE rows (%d)" % len(named("none")))
    arm(set(res["w6-empty-untouched"]) <= named("none", "zero", gs="g") and len(res["w6-empty-untouched"]) > 20,
        "(w6) is refused only on gathers that select nothing")
    arm(set(res["w9-no-wrap"]) == named("wrap") != set(), "(w9) is refused on exactly the %d WRAP rows" % len(named("wrap")))
    arm(set(res["w10-dst-index-runs"]) == {r[0] for r in ROWS if r[1][1] == "di"}, "(w10) is refused on exactly the 16 gathers onto their index")
    arm(set(res["w11-src-index-ud"]) == {r[0] for r in ROWS if r[1][1] == "si"}, "(w11) is refused on exactly the 16 scatters of their index")
    arm(set(res["w14-order-by-address"]) == named("order"), "(w14) is refused on exactly the 16 ORDER rows")
    arm({r[0] for r in ROWS if r[0] in res["w7-first-wins"]} <= {r[0] for r in ROWS if r[1][2] == "s"}
        and named("dup", gs="s") <= set(res["w7-first-wins"]), "(w7) is refused on all 24 scatter DUP rows, and on no gather")
    un = [r for r in ROWS if tag[r[0]] in ("none", "zero", "wild")]
    arm(all(not -(1 << 20) < a < (1 << 20) for r in un for j, a in enumerate(addresses(r[1], r[2])) if not r[3][r[1][7]] >> j & 1),
        "every unselected element of NONE, ZERO and WILD points at least 1 MiB outside the buffer")
    arm(all(r[8] == MEM for r in ROWS if r[1][2] == "g" or tag[r[0]] in ("none", "zero")), "no gather, and no scatter that selects nothing, writes memory")
    arm(all(r[8] != MEM for r in ROWS if r[1][2] == "s" and r[5] in (RUN, RES) and tag[r[0]] not in ("none", "zero")), "every other scatter that runs does")
    gd = [r for r in ROWS if r[5] == RES]
    st = sum(any(BUF - 8 < a < BUF and a + dims(r[1])[0] > BUF for a in addresses(r[1], r[2])) for r in gd)
    arm(st >= 6, "%d of the %d restarted rows have an element that straddles the page's start" % (st, len(gd)))
    arm(all(r[6] == r[2] or r[1][2] == "g" for r in ROWS) and all(r[7][r[1][7]] == 0 for r in ROWS if r[5] in (RUN, RES)),
        "a scatter moves no vector register, and every opmask that was used ends at zero")
    import oracle_availability as OA
    try:
        got = OA.encode_forms([op[10] for op in OPS])
        arm(all(got[op[10]] == BYTES[op[0]] for op in OPS), "clang re-assembles every function's text to its BYTES entry")
        z = [OPS[0][10] + " {z}", next(o[10] for o in OPS if o[2] == "s") + " {z}"]
        enc = OA.encode_forms(z)
        arm(not any(re.fullmatch("[0-9a-f]+", enc[t]) for t in z), "clang takes no `{z}` on either, so those bytes are built here")
    except (Exception, SystemExit) as e:  # noqa: BLE001
        arm(False, "clang re-assembly ran (%s)" % str(e)[:80])
    pd, pk, po = plants()
    h0 = header().split("\n")[1:]
    for kw, nm in (("plant", "P%d[]" % [r[0] for r in ROWS].index(pd)), ("plant_k", pk), ("plant_order", po), ("plant_op", OPS[0][0])):
        hp = header(**{kw: True}).split("\n")[1:]
        diff = [y for x, y in zip(h0, hp) if x != y]
        arm(len(h0) == len(hp) and len(diff) == 1 and nm in diff[0], "--%s changes exactly one line below the banner, %s's" % (kw.replace("_", "-"), nm))
    sp = os.path.join(HERE, "evexvs_ops.S")
    arm(os.path.exists(sp) and open(sp, encoding="utf-8").read() == asm() + "\n", "the committed evexvs_ops.S is `--asm`'s output, byte for byte")
    print("mk_evexvs_rows selftest: %s" % ("OK" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    import portable
    portable.strict_flags(__file__)  # the one refusal check_flag_strictness reads; `known` below is exact
    a = sys.argv[1:]
    known = {"--plant", "--plant-k", "--plant-order", "--plant-op", "--summary", "--refuse-wrong", "--asm", "--bytes",
             "--anchors-gather", "--anchors-scatter", "--check", "--check-population", "--selftest"}
    if any(x not in known for x in a):
        sys.exit("⛔ mk_evexvs_rows.py: unknown flag(s) %s; known: %s" % ([x for x in a if x not in known], sorted(known)))
    if "--bytes" in a:
        sys.stdout.write(bytes_module())
        return 0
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
    if "--asm" in a:
        print(asm())
        return 0
    for flag, gs in (("--anchors-gather", "g"), ("--anchors-scatter", "s")):
        if flag in a:
            print("\n".join(anchors_block(gs)))
            return 0
    if "--check-population" in a:
        ok, msg = check_population()
        print("mk_evexvs_rows --check-population: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if ok else 1
    if "--check" in a:
        got = [anchors_check(gs) for gs in "gs"]
        for ok, msg in got:
            print("mk_evexvs_rows --check: %s — %s" % ("OK" if ok else "FAIL", msg))
        return 0 if all(ok for ok, _m in got) else 1
    sys.stdout.write(header("--plant" in a, "--plant-k" in a, "--plant-order" in a, "--plant-op" in a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
