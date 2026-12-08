#!/usr/bin/env python3
"""hwprobe/mk_evexperm_rows.py — D492 set BA: class A's family A6, the cross-lane permutes (VPERMQ and VPERMPD by imm8 and
by a variable index, VPERMD, VPERMPS) at EVEX.256 and EVEX.512, registers 0-31, a register or a memory source, refereed by
SILICON alone (x86isa refuses all 48 encodings D492 P1 read). Set AT's probe (`evexmov_probe.c`, its rows header renamed)
and frame (ZMM1-3 and ZMM17-19 seeded with 512 random bits and read back whole, RBX into a 4096-byte buffer of set AL's
byte function). No A6 form needs a CPUID bit beyond set AT's four (AVX512F + VL; DQ and BW ride in the shared guard), so
the rows header defines no `ZREQ_ECX7` and the probe's default (0) stands.

Every row is derived by `step`, a TEXTBOOK over byte arrays written from the SDM's Operation sections (Vol. 2C VPERMQ,
VPERMPD, VPERMD, VPERMPS), independently of the Lean model and of the older sets' generators:
  - the imm8 forms: output qword j of each 256-bit half := that half's qword imm8[2j+1:2j] (an output qword never leaves
    its half; at EVEX.512 the ONE imm8 is applied to each half);
  - the variable forms: output element i := the DATA's element (INDEX.elem[i] mod n), n = len/w, w = 4 bytes (VPERMD,
    VPERMPS) or 8 (VPERMQ, VPERMPD). The INDEX is EVEX.vvvv (with V'), the DATA is ModRM.rm or the len/8 bytes at RBX.
Bits 511:len are zeroed. No form has an alignment rule. EVEX.128 has no form (#UD), so no row reads it.
Per imm8 mnemonic, 10 functions: EVEX.512 register at (dst, src) = (17, 18), (1, 2), (1, 18), (17, 2); EVEX.256 register
at (17, 18) and, `{evex}`, at (1, 2); a memory source at each width into 17 and into 1. Per variable mnemonic, 11: EVEX.512
register at (dst, idx, src) = (17, 18, 19), (1, 2, 3), (1, 18, 19), (1, 18, 3), (1, 2, 19); EVEX.256 register at (17, 18,
19) and at (1, 2, 3) (`{evex}` for VPERMD and VPERMPS, which have a VEX spelling; the variable VPERMQ/VPERMPD are EVEX-only);
a memory source at each width with (dst, idx) = (17, 18) and (1, 2). 2 x 10 + 4 x 11 = 64 functions; each runs twice (two
seeds; a memory source at offset 0 and at an ODD offset), 128 rows. The arms are D492 P2's ten wrong rules; each must
disagree on at least one named row, and only within its declared reach.

Usage: mk_evexperm_rows.py [--plant | --plant-op | --summary | --reach | --refuse-wrong | --asm | --bytes | --selftest]"""
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import portable as P  # noqa: E402
import mk_evexmov_rows as A  # noqa: E402  set AT: the frame, the buffer, the asm macros

MID, REGS, REF = A.MID, A.REGS, A.REF
W = {256: ("y", "ymm"), 512: ("z", "zmm")}
# (mnemonic, form): "i" the imm8 control form, "v" the variable (vector control) form. The variable VPERMQ/VPERMPD are
# EVEX-only; every other (mnemonic, form) has a VEX.256 spelling, so its low-register EVEX.256 functions carry `{evex}`.
IMM = ("vpermq", "vpermpd")
VAR = ("vpermq", "vpermpd", "vpermd", "vpermps")
EW = {"vpermq": 8, "vpermpd": 8, "vpermd": 4, "vpermps": 4}
EVEX_ONLY = {("vpermq", "v"), ("vpermpd", "v")}
# The imm8 of each function, cycled per mnemonic in function order: none is the identity (0xe4), and each moves at least
# one qword across the 128-bit lane boundary of its half, so an in-lane rule cannot pass.
IMMS = (0x1b, 0x4e, 0xb1, 0x93, 0x39, 0xd8, 0x72, 0x8d, 0x27, 0xc6)
ODD = 3 * 64 + 5
PLANT_ROW = "r_vpermq_i_z_r_17_18_s0"


def ops():
    """(function, mnemonic, form, len, src, dst, idx, s, imm, asm). src r: a register (s, the ModRM.rm operand); m: the
    bytes at RBX. idx is EVEX.vvvv (a variable form only, else None); imm the imm8 (an imm8 form only, else None)."""
    out = []
    for form, mns in (("i", IMM), ("v", VAR)):
        for mn in mns:
            fns = []
            for ln in (512, 256):
                if form == "v":
                    regs = ([(17, 18, 19), (1, 2, 3), (1, 18, 19), (1, 18, 3), (1, 2, 19)] if ln == 512
                            else [(17, 18, 19), (1, 2, 3)])
                    fns += [(ln, "r", d, x, s) for d, x, s in regs]
                else:
                    regs = [(17, 18), (1, 2), (1, 18), (17, 2)] if ln == 512 else [(17, 18), (1, 2)]
                    fns += [(ln, "r", d, None, s) for d, s in regs]
            for ln in (512, 256):
                fns += ([(ln, "m", d, x, None) for d, x in ((17, 18), (1, 2))] if form == "v" else
                        [(ln, "m", d, None, None) for d in (17, 1)])
            for i, (ln, src, d, x, s) in enumerate(fns):
                t, w = W[ln]
                imm = IMMS[i % len(IMMS)] if form == "i" else None
                used = [r for r in (d, x, s) if r is not None]
                pre = ("{evex} " if (ln == 256 and (mn, form) not in EVEX_ONLY and all(r < 16 for r in used))
                       else "")
                ims = "$0x%x, " % imm if imm is not None else ""
                rm = "(%rbx)" if src == "m" else "%%%s%d" % (w, s)
                mid = ", %%%s%d" % (w, x) if form == "v" else ""
                name = "r_%s_%s_%s_%s_%s" % (mn, form, t, src, "_".join(str(r) for r in used))
                out.append((name, mn, form, ln, src, d, x, s, imm,
                            "%s%s %s%s%s, %%%s%d" % (pre, mn, ims, rm, mid, w, d)))
    return out


OPS = ops()
# clang's encoding of every function, generated by `--bytes` and re-assembled by the selftest (never typed).
BYTES = {
    "r_vpermq_i_z_r_17_18": "62a3fd4800ca1b",
    "r_vpermq_i_z_r_1_2": "62f3fd4800ca4e",
    "r_vpermq_i_z_r_1_18": "62b3fd4800cab1",
    "r_vpermq_i_z_r_17_2": "62e3fd4800ca93",
    "r_vpermq_i_y_r_17_18": "62a3fd2800ca39",
    "r_vpermq_i_y_r_1_2": "62f3fd2800cad8",
    "r_vpermq_i_z_m_17": "62e3fd48000b72",
    "r_vpermq_i_z_m_1": "62f3fd48000b8d",
    "r_vpermq_i_y_m_17": "62e3fd28000b27",
    "r_vpermq_i_y_m_1": "62f3fd28000bc6",
    "r_vpermpd_i_z_r_17_18": "62a3fd4801ca1b",
    "r_vpermpd_i_z_r_1_2": "62f3fd4801ca4e",
    "r_vpermpd_i_z_r_1_18": "62b3fd4801cab1",
    "r_vpermpd_i_z_r_17_2": "62e3fd4801ca93",
    "r_vpermpd_i_y_r_17_18": "62a3fd2801ca39",
    "r_vpermpd_i_y_r_1_2": "62f3fd2801cad8",
    "r_vpermpd_i_z_m_17": "62e3fd48010b72",
    "r_vpermpd_i_z_m_1": "62f3fd48010b8d",
    "r_vpermpd_i_y_m_17": "62e3fd28010b27",
    "r_vpermpd_i_y_m_1": "62f3fd28010bc6",
    "r_vpermq_v_z_r_17_18_19": "62a2ed4036cb",
    "r_vpermq_v_z_r_1_2_3": "62f2ed4836cb",
    "r_vpermq_v_z_r_1_18_19": "62b2ed4036cb",
    "r_vpermq_v_z_r_1_18_3": "62f2ed4036cb",
    "r_vpermq_v_z_r_1_2_19": "62b2ed4836cb",
    "r_vpermq_v_y_r_17_18_19": "62a2ed2036cb",
    "r_vpermq_v_y_r_1_2_3": "62f2ed2836cb",
    "r_vpermq_v_z_m_17_18": "62e2ed40360b",
    "r_vpermq_v_z_m_1_2": "62f2ed48360b",
    "r_vpermq_v_y_m_17_18": "62e2ed20360b",
    "r_vpermq_v_y_m_1_2": "62f2ed28360b",
    "r_vpermpd_v_z_r_17_18_19": "62a2ed4016cb",
    "r_vpermpd_v_z_r_1_2_3": "62f2ed4816cb",
    "r_vpermpd_v_z_r_1_18_19": "62b2ed4016cb",
    "r_vpermpd_v_z_r_1_18_3": "62f2ed4016cb",
    "r_vpermpd_v_z_r_1_2_19": "62b2ed4816cb",
    "r_vpermpd_v_y_r_17_18_19": "62a2ed2016cb",
    "r_vpermpd_v_y_r_1_2_3": "62f2ed2816cb",
    "r_vpermpd_v_z_m_17_18": "62e2ed40160b",
    "r_vpermpd_v_z_m_1_2": "62f2ed48160b",
    "r_vpermpd_v_y_m_17_18": "62e2ed20160b",
    "r_vpermpd_v_y_m_1_2": "62f2ed28160b",
    "r_vpermd_v_z_r_17_18_19": "62a26d4036cb",
    "r_vpermd_v_z_r_1_2_3": "62f26d4836cb",
    "r_vpermd_v_z_r_1_18_19": "62b26d4036cb",
    "r_vpermd_v_z_r_1_18_3": "62f26d4036cb",
    "r_vpermd_v_z_r_1_2_19": "62b26d4836cb",
    "r_vpermd_v_y_r_17_18_19": "62a26d2036cb",
    "r_vpermd_v_y_r_1_2_3": "62f26d2836cb",
    "r_vpermd_v_z_m_17_18": "62e26d40360b",
    "r_vpermd_v_z_m_1_2": "62f26d48360b",
    "r_vpermd_v_y_m_17_18": "62e26d20360b",
    "r_vpermd_v_y_m_1_2": "62f26d28360b",
    "r_vpermps_v_z_r_17_18_19": "62a26d4016cb",
    "r_vpermps_v_z_r_1_2_3": "62f26d4816cb",
    "r_vpermps_v_z_r_1_18_19": "62b26d4016cb",
    "r_vpermps_v_z_r_1_18_3": "62f26d4016cb",
    "r_vpermps_v_z_r_1_2_19": "62b26d4816cb",
    "r_vpermps_v_y_r_17_18_19": "62a26d2016cb",
    "r_vpermps_v_y_r_1_2_3": "62f26d2816cb",
    "r_vpermps_v_z_m_17_18": "62e26d40160b",
    "r_vpermps_v_z_m_1_2": "62f26d48160b",
    "r_vpermps_v_y_m_17_18": "62e26d20160b",
    "r_vpermps_v_y_m_1_2": "62f26d28160b",
}


def perm_imm(imm, half):
    """The imm8 control form on ONE 256-bit half (32 bytes): output qword j := qword imm8[2j+1:2j]."""
    return b"".join(half[8 * ((imm >> 2 * j) & 3):][:8] for j in range(4))


def perm_var(w, n, mask, idx, data):
    """The variable form over n elements of w bytes: output element i := data element (idx.elem[i] & mask). The SDM
    reads the low log2(n) bits of each index element (mask = n - 1); a wrong rule passes another mask."""
    out = b""
    for i in range(n):
        k = int.from_bytes(idx[w * i:w * i + w], "little") & mask
        out += data[w * k:w * k + w]
    return out


def step(op, regs, buf, off, defect=None):
    """THE TEXTBOOK. Returns (regs', buf'); nothing here faults or writes memory."""
    _fn, mn, form, ln, src, d, x, s, imm, _asm = op
    nb = ln // 8
    regs = {r: bytearray(v) for r, v in regs.items()}
    addr = MID + off

    def reg(r, which):
        return r - 16 if (defect == which and r >= 16) else r
    if src == "m":
        m = bytes(buf[addr:addr + nb])
        if defect == "mem32" and ln == 512:
            m = m[:32] * 2
        rmb = m
    else:
        rmb = bytes(regs[reg(s, "alias-src")][:nb])
    if form == "i":
        halves = [rmb[32 * h:32 * h + 32] for h in range(nb // 32)]
        z = b"".join(perm_imm(imm, hb) for hb in halves)
        if defect == "imm-lowhalf" and ln == 512:
            z = z[:32] * 2
    else:
        vb = bytes(regs[reg(x, "alias-idx")][:nb])
        idx, data = (rmb, vb) if defect == "swap-roles" else (vb, rmb)
        w = EW[mn]
        n = nb // w
        mask = n - 1
        if ln == 512 and w == 4 and defect == "permd-mask7":
            mask = 7
        if ln == 512 and w == 8 and defect == "permq-mask3":
            mask = 3
        z = perm_var(w, n, mask, idx, data)
    if defect == "z-low256" and ln == 512:
        z = z[:32] + bytes(regs[d][32:64])
    dd = reg(d, "alias-dst")
    upper = bytes(regs[dd][nb:64]) if defect == "keep-upper" else bytes(64 - nb)
    regs[dd][:] = z + upper
    return regs, bytearray(buf)


WRONG = [
    ("(a) the EVEX.512 form leaving lanes 3:2 unwritten", "z-low256"),
    ("(b) EVEX.256 preserving bits 511:256 (the legacy rule)", "keep-upper"),
    ("(c) the ModRM.rm source in 16-31 aliased onto 0-15", "alias-src"),
    ("(d) the index (EVEX.vvvv) in 16-31 aliased onto 0-15 (EVEX.V' dropped)", "alias-idx"),
    ("(e) a destination in 16-31 aliased onto 0-15", "alias-dst"),
    ("(f) the imm8 form at EVEX.512 permuting the low half only and repeating it in the high half", "imm-lowhalf"),
    ("(g) VPERMD/VPERMPS at EVEX.512 masking each index with 7 (VEX.256's rule) instead of 15", "permd-mask7"),
    ("(h) the variable VPERMQ/VPERMPD at EVEX.512 masking each index with 3 instead of 7", "permq-mask3"),
    ("(i) the variable forms taking the index from ModRM.rm and the data from EVEX.vvvv", "swap-roles"),
    ("(j) the EVEX.512 memory form reading 32 bytes and reusing them for lanes 3:2", "mem32"),
]

ROWS = []


def build():
    """(name, op, off, seeds, flags, want=(regs', buf')), the frame and row shape of set AT."""
    ROWS.clear()
    rnd = random.Random(4922)
    for op in OPS:
        offs = [("s0", 0), ("s1", 0)] if op[4] == "r" else [("a0", 0), ("odd", ODD)]
        for tag, off in offs:
            seeds = {r: bytes(rnd.getrandbits(8) | (1 if i == 0 else 0) for i in range(64)) for r in REGS}
            f = 0x8d5 if rnd.getrandbits(1) else 0
            ROWS.append(("%s_%s" % (op[0], tag), op, off, seeds, f, step(op, seeds, REF, off)))


def disagreements(defect):
    out = []
    for name, op, off, seeds, _f, want in ROWS:
        got = step(op, seeds, REF, off, defect)
        if got[0] != want[0]:
            out.append(name)
    return out


def asm():
    out = ["/* hwprobe/evexperm_ops.S — D492 set BA: class A's family A6 (the cross-lane permutes) in set AT's frame",
           "   (evexmov_probe.c): ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's",
           "   buffer. GENERATED by `mk_evexperm_rows.py --asm`; its selftest refuses a committed copy that differs, and the",
           "   probe refuses the run unless each function's bytes are the declared ones. */",
           "", A.PRE_POST]
    for op in OPS:
        fn, a, bs = op[0], op[9], BYTES[op[0]]
        out += ["FN(%s)" % fn, "        PRE",
                "AT(%s_at)" % fn, "        %-50s/* %s */" % (a, " ".join(bs[i:i + 2] for i in range(0, len(bs), 2))),
                "        POST", ""]
    return "\n".join(out)


def header(plant=False, plant_op=False):
    out = ["/* GENERATED by hwprobe/mk_evexperm_rows.py%s. Do not edit. */" % "".join(
        f for f, on in ((" --plant", plant), (" --plant-op", plant_op)) if on),
        "/* D492: no ZREQ_ECX7 -- set BA needs only set AT's four EBX features (VPERMQ/VPERMPD/VPERMD/VPERMPS: AVX512F + VL) */"]
    for op in OPS:
        out.append("void %s(struct zio *, unsigned char *);" % op[0])
        out.append("extern const unsigned char %s_at[];" % op[0])
    out.append("static const struct zrow ZROWS[] = {")
    for name, op, off, seeds, f, want in ROWS:
        o = b"".join(bytes(want[0][r]) for r in REGS)
        if plant and name == PLANT_ROW:
            k = 64 * REGS.index(op[5])
            o = o[:k] + bytes([o[k] ^ 1]) + o[k + 1:]
        z = b"".join(seeds[r] for r in REGS)
        out.append('  {"%s", %s, %s_at, %d, 0, 0x%03x, {%s}, {%s}, 0, 0, {%s}},'
                   % (name, op[0], op[0], off, f, A.q(z), A.q(o), A.q(bytes(64))))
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
    """The `BYTES = {…}` block above: clang's bytes for every function, one assembly unit per form (OA.encode_forms)."""
    import oracle_availability as OA
    got = OA.encode_forms([op[9] for op in OPS])
    bad = [op[0] for op in OPS if not all(c in "0123456789abcdef" for c in got[op[9]])]
    if bad:
        raise SystemExit("⛔ clang refused or misread: %s" % bad[:4])
    lines = ["BYTES = {"]
    lines += ['    "%s": "%s",' % (op[0], got[op[9]]) for op in OPS]
    return "\n".join(lines + ["}", ""])


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    import oracle_availability as OA
    say(len(OPS) == 64, "64 functions, as D492 §2.3 seals (%d)" % len(OPS))
    say(len({o[0] for o in OPS}) == len(OPS), "every function name is distinct")
    nfn = {(mn, f): sum(1 for o in OPS if (o[1], o[2]) == (mn, f)) for f, mns in (("i", IMM), ("v", VAR)) for mn in mns}
    say(all(v == (10 if f == "i" else 11) for (_mn, f), v in nfn.items()),
        "10 functions per imm8 mnemonic and 11 per variable mnemonic (%s)" % sorted(nfn.items()))
    say(not any(o[3] == 128 for o in OPS), "no function at EVEX.128 (none of the four has an EVEX.128 form)")
    say(len(BYTES) == len(OPS) and set(BYTES) == {o[0] for o in OPS},
        "a declared encoding for every function (%d declared, %d functions)" % (len(BYTES), len(OPS)))
    got = OA.encode_forms([op[9] for op in OPS])
    bad = [op[0] for op in OPS if got[op[9]] != BYTES.get(op[0])]
    say(not bad, "the declared bytes equal clang's for all %d functions%s" % (len(OPS), (": %s" % bad[:4]) if bad else ""))
    say(all(len(bytes.fromhex(b)) <= 8 for b in BYTES.values()), "every encoding fits the probe's 8-byte op slot")
    say(all(b.startswith("62") for b in BYTES.values()), "every encoding is EVEX (62), `{evex}` included")
    nev = sum(1 for o in OPS if o[9].startswith("{evex}"))
    say(nev == 8, "8 functions carry `{evex}`: the low-register EVEX.256 rows of the four forms with a VEX spelling (%d)"
        % nev)
    build()
    say(len(ROWS) == 128, "128 rows, as sealed (%d)" % len(ROWS))
    for label, d in WRONG:
        dis = disagreements(d)
        say(len(dis) > 0, "%s disagrees on %d rows (first: %s)" % (label, len(dis), dis[0] if dis else "-"))
    byname = {r[0]: r[1] for r in ROWS}

    def only(defect, pred, what):
        dis = disagreements(defect)
        say(dis and all(pred(byname[n]) for n in dis), "%s disagrees only on %s (%d)" % (defect, what, len(dis)))
    only("alias-idx", lambda o: o[2] == "v" and o[6] >= 16, "variable rows whose index is in 16-31")
    only("imm-lowhalf", lambda o: o[2] == "i" and o[3] == 512, "the imm8 forms' EVEX.512 rows")
    only("permd-mask7", lambda o: o[1] in ("vpermd", "vpermps") and o[3] == 512, "VPERMD/VPERMPS's EVEX.512 rows")
    only("permq-mask3", lambda o: o[2] == "v" and o[1] in ("vpermq", "vpermpd") and o[3] == 512,
         "the variable VPERMQ/VPERMPD's EVEX.512 rows")
    only("swap-roles", lambda o: o[2] == "v", "variable rows")
    only("mem32", lambda o: o[4] == "m" and o[3] == 512, "EVEX.512 memory rows")
    only("keep-upper", lambda o: o[3] == 256, "EVEX.256 rows")
    seen_k = {(byname[n][1], byname[n][2]) for n in disagreements("z-low256")}
    say(len(seen_k) == 6, "(a) is seen on every one of the 6 (mnemonic, form) kinds (%d)" % len(seen_k))
    seen_g = {byname[n][1] for n in disagreements("permd-mask7")}
    seen_h = {byname[n][1] for n in disagreements("permq-mask3")}
    say(seen_g == {"vpermd", "vpermps"} and seen_h == {"vpermq", "vpermpd"},
        "(g) is seen on both of VPERMD/VPERMPS and (h) on both variable VPERMQ/VPERMPD (%s; %s)"
        % (sorted(seen_g), sorted(seen_h)))
    wr = [r for r in ROWS if r[1][3] < 512]
    seen = [r for r in wr if not any(r[5][0][r[1][5]][r[1][3] // 8:]) and any(r[3][r[1][5]][r[1][3] // 8:])]
    say(wr and len(seen) == len(wr), "every EVEX.256 write reads bits 511:256 ZERO over a non-zero seed "
        "(%d of %d)" % (len(seen), len(wr)))
    # The index bits: over the variable rows' seeds, the bit the mask reads last and the first bit it must ignore each
    # take both values, per (element width, element count) class, so a mask one bit too narrow or too wide can be seen.
    cls = {}
    for _n, op, _off, seeds, _f, _w in ROWS:
        if op[2] != "v":
            continue
        w, nb = EW[op[1]], op[3] // 8
        n = nb // w
        idx = seeds[op[6]]
        vals = [int.from_bytes(idx[w * i:w * i + w], "little") for i in range(n)]
        lo, hi = (n.bit_length() - 2), (n.bit_length() - 1)
        c = cls.setdefault((w, n), [set(), set()])
        c[0].update((v >> lo) & 1 for v in vals)
        c[1].update((v >> hi) & 1 for v in vals)
    say(len(cls) == 4 and all(c[0] == {0, 1} and c[1] == {0, 1} for c in cls.values()),
        "every index bit the masks read last, and the first they must ignore, varies (classes %s)" % sorted(cls))
    # textbook controls (typed ONLY to check the textbook's own arithmetic, never as row expectations)
    h = bytes(range(32))
    q = [h[8 * k:8 * k + 8] for k in range(4)]
    say(perm_imm(0x1b, h) == q[3] + q[2] + q[1] + q[0] and perm_imm(0xe4, h) == h,
        "textbook: vpermq $0x1b reverses a half's qwords and $0xe4 is the identity")
    zop = next(o for o in OPS if o[0] == "r_vpermq_i_z_r_17_18")
    src = bytes(range(64))
    r_, _ = step(zop, {r: src if r == 18 else bytes(64) for r in REGS}, REF, 0)
    say(bytes(r_[17]) == perm_imm(zop[8], src[:32]) + perm_imm(zop[8], src[32:]),
        "textbook: the imm8 form at EVEX.512 applies the one imm8 to each 256-bit half")
    ident16 = b"".join((k + 16).to_bytes(4, "little") for k in range(16))
    say(perm_var(4, 16, 15, ident16, src) == src, "textbook: vpermd at 512 with index k + 16 reads element k (mod 16)")
    ident8 = b"".join((k + 4).to_bytes(8, "little") for k in range(4))
    say(perm_var(8, 4, 3, ident8, src[:32]) == src[:32], "textbook: vpermq at 256 with index k + 4 reads element k (mod 4)")
    rev = b"".join((7 - k).to_bytes(8, "little") for k in range(8))
    say(perm_var(8, 8, 7, rev, src) == b"".join(src[8 * (7 - k):8 * (8 - k)] for k in range(8)),
        "textbook: vpermq at 512 with index 7 - k reverses the eight qwords")
    vop = next(o for o in OPS if o[0] == "r_vpermd_v_z_r_17_18_19")
    r_, _ = step(vop, {18: ident16, 19: src, 1: bytes(64), 2: bytes(64), 3: bytes(64), 17: bytes(64)}, REF, 0)
    say(bytes(r_[17]) == src, "textbook: the variable form reads the index from EVEX.vvvv (18) and the data from "
        "ModRM.rm (19)")
    say(any(r[0] == PLANT_ROW for r in ROWS), "--plant's row %s exists" % PLANT_ROW)
    say("ZREQ_ECX7" not in header().replace("no ZREQ_ECX7", ""),
        "the rows header defines no ZREQ_ECX7 (set BA needs only set AT's four features)")
    try:
        wf = open(os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml"), encoding="utf-8").read()
    except OSError:
        wf = ""
    d_ = re.findall(r"grep -q '\^DIFF (\S+) ' evexperm_plant\.out", wf)
    r_ = re.findall(r"grep -q '\^REFUSED (\S+):' evexperm_plant-op\.out", wf)
    say(d_ == [PLANT_ROW], "hwprobe.yml's plant step names the plant row %s (it names %s)" % (PLANT_ROW, d_))
    say(r_ == [OPS[0][0]], "hwprobe.yml's plant-op step names the first function %s (it names %s)" % (OPS[0][0], r_))
    try:
        committed = open(os.path.join(HERE, "evexperm_ops.S"), encoding="utf-8").read()
    except OSError:
        committed = None
    say(committed == asm(), "the committed evexperm_ops.S equals `--asm`")
    print("✅ mk_evexperm_rows selftest" if ok else "⛔ mk_evexperm_rows selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--bytes" in sys.argv:
        sys.stdout.write(bytes_module())
        return 0
    if "--selftest" in sys.argv:
        return selftest()
    if "--asm" in sys.argv:
        sys.stdout.write(asm())
        return 0
    build()
    if "--summary" in sys.argv:
        for op in OPS:
            print("%-34s %s" % (op[0], op[9]))
        print("rows %d functions %d" % (len(ROWS), len(OPS)))
        return 0
    if "--reach" in sys.argv or "--refuse-wrong" in sys.argv:
        zero = 0
        for label, d in WRONG:
            dis = disagreements(d)
            print("%-96s disagrees on %3d of %d rows%s" % (label, len(dis), len(ROWS),
                                                          ("; refused on %s" % dis[0]) if dis else "  ⛔ NOT REFUSED"))
            zero += not dis
        return 1 if zero else 0
    sys.stdout.write(header("--plant" in sys.argv, "--plant-op" in sys.argv))
    return 0


if __name__ == "__main__":
    sys.exit(main())
