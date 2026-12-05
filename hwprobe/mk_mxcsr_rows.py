#!/usr/bin/env python3
"""hwprobe/mk_mxcsr_rows.py — D432 step (c), set AD: the rows of `mxcsr_probe.c`, derived from the SDM's rule (never typed).

The question. LDMXCSR / VLDMXCSR (SDM Vol. 2B) load MXCSR from an m32 and raise #GP(0) when the value sets a bit MXCSR_MASK
does not allow; on Intel with DAZ, MXCSR_MASK (FXSAVE image bytes 28-31) is 0x0000FFFF, so the reserved bits are 31:16 there.
STMXCSR / VSTMXCSR store MXCSR's four bytes. ACL2 x86isa (`instructions/fp/mxcsr.lisp:54` at c8897a34) loads with
`(!mxcsr mem x86)`, all 32 bits and no #GP, and refuses both VEX forms. So this set is the only referee for the reserved-bit
#GP (both encodings) and for the VEX forms at all.

⭐ D432 §9: THE MASK IS A VENDOR FACT, AND BIT 17 IS THE ONE BIT THE VENDORS SPLIT ON. The first run (hwprobe 46783105279)
read MXCSR_MASK 0x0000FFFF on Intel and 0x0002FFFF on AMD: AMD's APM gives bit 17 as MM, the misaligned-exception mask,
present iff CPUID 8000_0001h ECX[7] (MisAlignSse). So a load of a value whose only reserved bit is 17 is a VENDOR row: it
faults iff the processor's FXSAVE mask lacks bit 17, and the probe REFUSES a mask that is neither 0x0000FFFF nor 0x0002FFFF
or whose bit 17 disagrees with CPUID. Every other reserved bit (16, 31:18) faults on both. That rule comes from the APM,
a second source; it was not written to fit the reading.

Eight functions: {vldmxcsr, vstmxcsr} in `mxcsr_ops.S` (the census reads those as the VEX rows' probed shapes) and {ldmxcsr,
stmxcsr} in `mxcsr_main.S` (main-table forms, refereed by the differential; deliberately NOT a `*_ops.S` file, so the census
does not read them as silicon probe forms; D409's inline precedent), each at `(%rbx)` and `4(%rbx)`.

Each expectation is computed twice, by `rule` (bit masks) and by `textbook` (integer comparisons and byte lists), and `build`
REFUSES a row on which the two differ. Each wrong rule D432 names must be refused that way (`--refuse-wrong`) and must
disagree with the rule on at least one row (`--reach`).

Usage: mk_mxcsr_rows.py [--plant | --plant-vendor | --plant-op | --plant-count | --plant-vendor-count | --summary |
                         --reach | --refuse-wrong | --selftest]
  (none)          the rows header on stdout
  --plant         x86isa's reading (load all 32 bits, no #GP) on every row that faults on both vendors: on silicon each
                  of those rows must DIFF, by a fault, and nothing else
  --plant-vendor  the vendor rule INVERTED (fault iff the mask HAS bit 17): every vendor row must DIFF, on either vendor
  --plant-count   how many rows --plant changes (the workflow compares the probe's DIFF count against it)
  --plant-vendor-count  how many rows --plant-vendor changes
  --plant-op      the first function's declared bytes with one bit flipped: the probe must REFUSE (exit 2)
  --summary       rows per function, fault rows
  --reach         per wrong rule, how many rows it disagrees on
  --refuse-wrong  builds the rows under each wrong rule and shows `build` REFUSE it
  --selftest      hand cases, both derivations on every row, the refusals, the reach, the plant's count
"""
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
import portable as P  # noqa: E402

# The bytes each function's `_at` label must hold. Declared, and checked against the assembler's output by the probe at
# run time (exit 2 on a mismatch) and by `encode_forms` (clang) when the set was written (D432 §1's step (i) encodings).
ENC = {
    "x_vldmxcsr_r": "c5f8ae13",   "x_vldmxcsr_d": "c5f8ae5304",
    "x_vstmxcsr_r": "c5f8ae1b",   "x_vstmxcsr_d": "c5f8ae5b04",
    "x_ldmxcsr_r":  "0fae13",     "x_ldmxcsr_d":  "0fae5304",
    "x_stmxcsr_r":  "0fae1b",     "x_stmxcsr_d":  "0fae5b04",
}
OPS = []   # (fn, mnemonic, store, disp)
for _m in ("vldmxcsr", "vstmxcsr", "ldmxcsr", "stmxcsr"):
    for _sh, _d in (("r", 0), ("d", 4)):
        OPS.append(("x_%s_%s" % (_m, _sh), _m, "st" in _m, _d))

MASK = 0x0000FFFF      # MXCSR_MASK on Intel with DAZ (SDM); the probe reads it by FXSAVE
VENDOR_BIT = 1 << 17   # AMD's MM (APM): in the mask iff CPUID 8000_0001h ECX[7] MisAlignSse; reserved on Intel
F_RUN, F_FAULT, F_VENDOR, F_VENDOR_INV = 0, 1, 2, 3   # the probe's `fault` field; F_VENDOR_INV is --plant-vendor's
POWER_UP = 0x1F80
# Legal values: the power-up value; RC 1-3 with every mask set; three masks clear with three flags set at RC 2; DAZ alone;
# FTZ alone; every bit of 15:0 at once; zero; and each bit of 15:0 alone.
LEGAL = sorted({0x0000, POWER_UP, 0x3F80, 0x5F80, 0x7F80, 0x4A95, 0x1FC0, 0x9F80, 0xFFFF} | {1 << i for i in range(16)})
# Reserved: each bit of 31:16 alone over the power-up value, and all 32 bits.
RESERVED = sorted({POWER_UP | (1 << i) for i in range(16, 32)} | {0xFFFFFFFF})
OFFS = (0, 3)          # RBX = &mem[off]: an m32 has no alignment rule, so a misaligned base must load the same
PLANT_OP = 0           # --plant-op flips a bit of OPS[PLANT_OP]'s declared bytes
PRESTATES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mxcsr_prestates.txt")
N_PRESTATES = 88       # the differential's pre-state count (`preStates preStateSeed 8`; D283 §3: n = 4 gives a different set)


def read_prestates(path=PRESTATES):
    """[(i, rbx, m32, hi, mxcsr)] from the committed `#eval` output; REFUSES (SystemExit) a file that is not whole."""
    states, count = [], None
    for ln in open(path, encoding="utf-8"):
        if ln.startswith("D432PRE count="):
            count = int(ln.split("=", 1)[1])
        elif ln.startswith("D432PRE i="):
            kv = dict(t.split("=", 1) for t in ln.split()[1:])
            states.append(tuple(int(kv[k]) for k in ("i", "rbx", "m32", "hi", "mxcsr")))
    if count != N_PRESTATES or len(states) != N_PRESTATES or [s[0] for s in states] != list(range(N_PRESTATES)):
        raise SystemExit("REFUSED %s: count line %r and %d state lines, want %d of each in order"
                         % (path, count, len(states), N_PRESTATES))
    if any(s[1] != 0x2000 for s in states):
        raise SystemExit("REFUSED %s: a state with RBX != 0x2000" % path)
    return states


_PS = read_prestates()
DERIVED_LOAD = sorted({s[2] for s in _PS} | {s[3] for s in _PS})   # every m32 a differential ldmxcsr vector loads
DERIVED_STORE = sorted({s[4] for s in _PS})                          # every MXCSR a differential stmxcsr vector stores


def values(store):
    return sorted(set(LEGAL) | set(DERIVED_STORE)) if store else sorted(set(LEGAL) | set(RESERVED) | set(DERIVED_LOAD))


def base_mem():
    return [0xA0 + i for i in range(64)]


def put32(mem, at, v):
    m = list(mem)
    for k in range(4):
        m[at + k] = (v >> (8 * k)) & 0xFF
    return m


# ── THE RULE ─────────────────────────────────────────────────────────────────────────────────────────────────────
def rule(store, v):
    """(fault, MXCSR after, the stored dword or None). A load faults iff v sets a bit outside MXCSR_MASK | VENDOR_BIT; a
    value whose ONLY reserved bit is 17 is a VENDOR row (it loads where the mask has bit 17, else faults)."""
    if store:
        return F_RUN, v, v
    if v & ~(MASK | VENDOR_BIT) & 0xFFFFFFFF:
        return F_FAULT, None, None
    if v & VENDOR_BIT:
        return F_VENDOR, v, None
    return F_RUN, v, None


def textbook(store, v):
    """The same, by integer division: the value's high half is 0 (loads), exactly 2 (bit 17 alone: vendor), or else
    (faults); a store's dword is v itself."""
    if store:
        return F_RUN, v, v
    hi = v // 65536
    if hi == 0:
        return F_RUN, v, None
    return (F_VENDOR, v, None) if hi == 2 else (F_FAULT, None, None)


# ── WRONG RULES (each must be refused by `build`, and must reach a row) ───────────────────────────────────────────
def w_no_gp(store, v):          # x86isa's reading: all 32 bits load, no #GP
    return (False, v, v) if store else (False, v, None)


def w_mask_ffbf(store, v):      # a processor without DAZ: bit 6 is reserved too
    if store:
        return False, v, v
    return (True, None, None) if v & ~0xFFBF & 0xFFFFFFFF else (False, v, None)


def w_drop_rc(store, v):        # the load clears RC
    f, mx, st = rule(store, v)
    return (f, mx & ~0x6000, st) if (not store and not f) else (f, mx, st)


def w_flags_only(store, v):     # the load keeps the power-up control half and takes the flags
    f, mx, st = rule(store, v)
    return (f, (POWER_UP & ~0x3F) | (v & 0x3F), st) if (not store and not f) else (f, mx, st)


def w_no_dazftz(store, v):      # the load drops DAZ and FTZ
    f, mx, st = rule(store, v)
    return (f, mx & ~0x8040, st) if (not store and not f) else (f, mx, st)


def w_store8(store, v):         # the store writes eight bytes (the upper four zero): marked by a negative dword
    return (False, v, -1 - v) if store else rule(store, v)


def w_intel_mask(store, v):     # the first run's rule: bit 17 faults on every processor (Intel's mask, D432 §4 F2)
    f, mx, st = rule(store, v)
    return (F_FAULT, None, None) if f == F_VENDOR else (f, mx, st)


def w_amd_mask(store, v):       # bit 17 loads on every processor (AMD's mask with MisAlignSse)
    f, mx, st = rule(store, v)
    return (F_RUN, mx, st) if f == F_VENDOR else (f, mx, st)


WRONG = [("w_no_gp", "load: no #GP (x86isa's reading)", w_no_gp),
         ("w_mask_ffbf", "load: MXCSR_MASK 0xFFBF (no DAZ)", w_mask_ffbf),
         ("w_drop_rc", "load: RC cleared", w_drop_rc),
         ("w_flags_only", "load: control half kept, flags taken", w_flags_only),
         ("w_no_dazftz", "load: DAZ and FTZ dropped", w_no_dazftz),
         ("w_store8", "store: eight bytes", w_store8),
         ("w_intel_mask", "load: bit 17 faults everywhere (Intel's mask)", w_intel_mask),
         ("w_amd_mask", "load: bit 17 loads everywhere (AMD's mask)", w_amd_mask)]

ROWS = []   # (name, fn, mx_pre, mem, off, fault, mx_want, wmem)


def row_of(fn, store, disp, v, off, rl):
    mem0 = base_mem()
    ea = off + disp
    f, mx, st = rl(store, v)
    if store:
        mx_pre = v
        if st is not None and st < 0:              # w_store8's marker: eight bytes, the upper four zero
            w = put32(put32(mem0, ea, -1 - st), ea + 4, 0)
        else:
            w = put32(mem0, ea, st)
        return (mx_pre, mem0, f, mx, w)
    mem = put32(mem0, ea, v)
    return (POWER_UP, mem, f, mx if mx is not None else POWER_UP, mem)


def build(rl=None):
    """Every row, by `rl` (default `rule`) and by `textbook`; REFUSES (SystemExit) a row on which they differ."""
    rl = rl or rule
    out = []
    for fn, mn, store, disp in OPS:
        for v in values(store):
            for off in OFFS:
                name = "%s_%08x_o%d" % (fn[2:], v, off)
                a = row_of(fn, store, disp, v, off, rl)
                b = row_of(fn, store, disp, v, off, textbook)
                if a != b:
                    raise SystemExit("REFUSED %s: the rule and the textbook differ (%r vs %r)" % (name, a[2:4], b[2:4]))
                mx_pre, mem, f, mx, w = a
                out.append((name, fn, mx_pre, mem, off, f, mx, w))
    ROWS[:] = out
    return out


def rows_under(rl):
    """The rows a wrong rule would produce, WITHOUT the textbook cross-check (for --reach)."""
    out = []
    for fn, mn, store, disp in OPS:
        for v in values(store):
            for off in OFFS:
                out.append(row_of(fn, store, disp, v, off, rl))
    return out


def disagreements(rl):
    good = rows_under(rule)
    return [i for i, (x, y) in enumerate(zip(good, rows_under(rl))) if x != y]


def refusals():
    missed = 0
    for key, label, fn in WRONG:
        try:
            build(fn)
            print("⛔ NOT refused: %s (%s)" % (key, label))
            missed += 1
        except SystemExit as e:
            print("refused: %-14s %s" % (key, str(e).split(":")[0]))
    build()
    return missed


def plant_rows():
    """The names --plant changes: every load row that faults on both vendors."""
    return [r[0] for r in ROWS if r[5] == F_FAULT]


def vendor_rows():
    """The names --plant-vendor changes: every vendor row (bit 17 the only reserved bit)."""
    return [r[0] for r in ROWS if r[5] == F_VENDOR]


def q8(mem):
    return ", ".join("0x%016xULL" % int.from_bytes(bytes(mem[8 * k:8 * k + 8]), "little") for k in range(8))


def selftest():
    bad = 0

    def say(ok, what):
        nonlocal bad
        print(("ok   " if ok else "FAIL ") + what)
        bad += 0 if ok else 1
    say(rule(False, 0x1F80) == (F_RUN, 0x1F80, None), "the power-up value loads")
    say(rule(False, 0x00011F80)[0] == rule(False, 0x80001F80)[0] == F_FAULT, "bits 16 and 31 fault")
    say(rule(False, 0xFFFF)[0] == F_RUN and rule(False, 0x10000)[0] == F_FAULT, "the boundary is at 65,536")
    say(rule(False, 0x00021F80) == (F_VENDOR, 0x00021F80, None) and rule(False, 0x00031F80)[0] == F_FAULT
        and rule(False, 0xFFFFFFFF)[0] == F_FAULT, "bit 17 alone is a vendor row; with any other reserved bit it faults")
    say(rule(True, 0x9F80) == (F_RUN, 0x9F80, 0x9F80), "a store writes MXCSR's dword")
    rows = build()
    say(len(rows) == sum(len(values(s)) * len(OFFS) for _f, _m, s, _d in OPS),
        "%d rows: every (function, value, offset)" % len(rows))
    n_res = sum(1 for v in values(False) if v >> 16 and v >> 16 != 2)
    n_ven = sum(1 for v in values(False) if v >> 16 == 2)
    say(set(DERIVED_LOAD) <= set(values(False)) and set(DERIVED_STORE) <= set(values(True)),
        "the 88 pre-states' %d load values (%d reserved) and %d store values are rows of every function"
        % (len(DERIVED_LOAD), sum(1 for v in DERIVED_LOAD if v >> 16), len(DERIVED_STORE)))
    print("     (states whose m32 sets a reserved bit: %d at RBX, %d at RBX+4)"
          % (sum(1 for x in _PS if x[2] >> 16), sum(1 for x in _PS if x[3] >> 16)))
    say(all(v <= 0xFFFF for v in values(True)), "every store value is legal (PRE loads it with ldmxcsr)")
    import tempfile
    fd, fx = tempfile.mkstemp(suffix=".txt")
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.writelines(open(PRESTATES, encoding="utf-8").readlines()[:-1])
    try:
        read_prestates(fx)
        say(False, "a pre-state file missing its last line is refused")
    except SystemExit as e:
        say("REFUSED" in str(e), "a pre-state file missing its last line is refused")
    finally:
        os.unlink(fx)
    say(all(len(bytes.fromhex(ENC[f])) in (3, 4, 5) for f, *_ in OPS) and len(ENC) == len(OPS),
        "every function declares its bytes")
    say(all(r[3] == r[7] for r in rows if "st" not in r[1]), "a load row writes no memory")
    vof = lambda r: int(r[0].split("_")[2], 16)
    say(sum(1 for r in rows if r[5] == F_FAULT) == 4 * n_res * len(OFFS)
        and all((r[5] == F_FAULT) == ("st" not in r[1] and vof(r) >> 16 not in (0, 2)) for r in rows),
        "every load row with a reserved bit other than 17, and only those, faults (%d)" % (4 * n_res * len(OFFS)))
    say(n_ven >= 1 and sum(1 for r in rows if r[5] == F_VENDOR) == 4 * n_ven * len(OFFS)
        and all((r[5] == F_VENDOR) == ("st" not in r[1] and vof(r) >> 16 == 2) for r in rows)
        and all(r[6] == vof(r) for r in rows if r[5] == F_VENDOR),
        "every load row whose only reserved bit is 17, and only those, is a vendor row that loads the value (%d)"
        % (4 * n_ven * len(OFFS)))
    say(all(1 <= len(disagreements(fn)) for _k, _l, fn in WRONG), "every wrong rule reaches a row")
    say(refusals() == 0, "every wrong rule is refused by build")
    say(len(plant_rows()) == 4 * n_res * len(OFFS), "the plant changes %d rows" % len(plant_rows()))
    say(len(vendor_rows()) == 4 * n_ven * len(OFFS), "the vendor plant changes %d rows" % len(vendor_rows()))
    print("✅ mk_mxcsr_rows selftest" if not bad else "⛔ mk_mxcsr_rows selftest FAILED")
    return 1 if bad else 0


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--refuse-wrong" in sys.argv:
        m = refusals()
        print("wrong rules refused %d of %d" % (len(WRONG) - m, len(WRONG)))
        return 1 if m else 0
    build()
    if "--reach" in sys.argv:
        for key, label, fn in WRONG:
            print("%-40s disagrees on %3d rows" % (label, len(disagreements(fn))))
        return 0
    if "--summary" in sys.argv:
        for fn, *_ in OPS:
            print("%-16s %3d (fault rows %d)" % (fn, sum(1 for r in ROWS if r[1] == fn),
                                                sum(1 for r in ROWS if r[1] == fn and r[5] == F_FAULT)))
        print("rows %d fault-rows %d vendor-rows %d functions %d" % (len(ROWS), sum(1 for r in ROWS if r[5] == F_FAULT),
                                                                     len(vendor_rows()), len(OPS)))
        return 0
    if "--plant-count" in sys.argv:
        print(len(plant_rows()))
        return 0
    if "--plant-vendor-count" in sys.argv:
        print(len(vendor_rows()))
        return 0
    plant = set(plant_rows()) if "--plant" in sys.argv else set()
    pven = set(vendor_rows()) if "--plant-vendor" in sys.argv else set()
    print("/* GENERATED by hwprobe/mk_mxcsr_rows.py %s. Do not edit. */" % " ".join(sys.argv[1:]))
    print("#define MXMASK_BASE 0x%08xu" % MASK)
    print("#define MXMASK_VENDOR_BIT 0x%08xu" % VENDOR_BIT)
    for fn, *_ in OPS:
        print("void %s(struct mio *);" % fn)
        print("extern const unsigned char %s_at[];" % fn)
    print("static const struct mrow MROWS[] = {")
    for name, fn, mx_pre, mem, off, f, mx, w in ROWS:
        if name in plant:            # x86isa's reading: the reserved value loads, no #GP
            v = int.from_bytes(bytes(mem[off + (4 if fn.endswith("_d") else 0):][:4]), "little")
            f, mx = F_RUN, v
        if name in pven:             # the vendor rule inverted
            f = F_VENDOR_INV
        print('  {"%s", %s, 0x%08xu, {%s}, %d, %d, 0x%08xu, {%s}},' % (
            name, fn, mx_pre, q8(mem), off, int(f), mx, q8(w)))
    print("};")
    print("static const struct mop MOPS[] = {")
    for i, (fn, *_r) in enumerate(OPS):
        bb = bytearray.fromhex(ENC[fn])
        if "--plant-op" in sys.argv and i == PLANT_OP:
            bb[-1] ^= 0x01
        print('  {"%s", %s_at, %d, {%s}},' % (fn, fn, len(bb), ", ".join("0x%02x" % x for x in bb)))
    print("};")
    return 0


if __name__ == "__main__":
    sys.exit(main())
