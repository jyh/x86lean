#!/usr/bin/env python3
"""hwprobe/mk_evexmd_anchors.py — D595's kernel pins for set CM (VPMAXUD at EVEX), as Lean rows DERIVED from mk_evexmd_rows.py by `evexpins.Pins`. EVERY row silicon reads is
pinned, one theorem a function. The tail ties the census's credit: vpmaxud is `evexMinMaxTable`'s row after D586's four and `evexBcstTable`'s after set BR's nineteen.

    python3 hwprobe/mk_evexmd_anchors.py            print the generated pins
    python3 hwprobe/mk_evexmd_anchors.py --check    exit 1 unless Tests/AnchorsEvexMd.lean carries them byte for byte
    python3 hwprobe/mk_evexmd_anchors.py --selftest the check refuses a planted row, a dropped row and a lost marker"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_anchors as AA  # noqa: E402
import mk_evexmd_rows as M  # noqa: E402
from evexpins import Pins  # noqa: E402
from portable import strict_flags  # noqa: E402


def wraps(op):
    """The `Op` constructor with its mask, zeroing bit and modifier."""
    z = "true" if op.z else "false"
    if op.fam == "b":
        return ".evexkm .k%d %s .bcst (" % (op.k, z) if op.k else ".evexb ("
    return ".evexk .k%d %s (" % (op.k, z) if op.k else ".evex ("


def term(op):
    src = "(%s)" % AA.ZREG[op.b] if op.fam == "r" else "{ base := some .rbx }"
    return "%s.bin%s .maxud %s (%s) (%s) %s)" % (wraps(op), "" if op.fam == "r" else "m", AA.LEN[op.ln], AA.ZREG[op.d], AA.ZREG[op.a], src)


def tail():
    pick = lambda fam, k, z: next(op for op in M.OPS if op.fam == fam and bool(op.k) == k and op.z == z)  # noqa: E731
    lines = ["", "/-- D595: the census credits vpmaxud by `evexMinMaxTable` (its fifth row) and, from a broadcast, by `evexBcstTable` (its last), and masked by",
             "`mk_evexmd_rows.POP`. Each is the mnemonic of forms pinned above: from a register and memory, merged, zeroed; from a broadcast, plain, merged, zeroed. -/",
             "theorem d595_every_credit_is_pinned :"]
    for table, fs in (("((evexMinMaxTable.drop 4).take 1)", [("r", False, 0)]), ("((evexMinMaxTable.drop 4).take 1)", [("m", False, 0)]), ("((evexMinMaxTable.drop 4).take 1)", [("r", True, 0)]),
                      ("((evexMinMaxTable.drop 4).take 1)", [("m", True, 1)]), ("(evexBcstTable.drop 19)", [("b", False, 0)]), ("(evexBcstTable.drop 19)", [("b", True, 0)]),
                      ("(evexBcstTable.drop 19)", [("b", True, 1)])):
        got = PINS.ops_equal([pick(*f) for f in fs], table)
        got[-1] += " ∧"
        lines += got
    lines[-1] = lines[-1][:-2] + " := by decide"
    lines += ["", "/-- D595 §2: `.maxud` is a kind `VBinKind.evexLane` admits, and no float minimum or maximum, so no arm over it reads or writes MXCSR. -/",
              "theorem d595_maxud_is_a_lane_kind : VBinKind.maxud.evexLane = true ∧ VBinKind.maxud.isMinMax = false := by decide"]
    return lines


FLAGS = ("--check", "--selftest")       # `evexpins.Pins.main` dispatches on them; named here because `strict_flags` reads this file
PINS = Pins(__file__, M, "D595", ("CM", "EvexMd"), "mk_evexmd_rows.py", term, tail, wraps)

if __name__ == "__main__":
    strict_flags(__file__)       # a static gate reads this call here; `Pins.main` refuses too
    sys.exit(PINS.main(sys.argv[1:]))
