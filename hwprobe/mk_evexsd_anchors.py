#!/usr/bin/env python3
"""hwprobe/mk_evexsd_anchors.py — D597's kernel pins for set CO (VSCALEF and VDIV), as Lean rows DERIVED from mk_evexsd_rows.py by `evexpins.Pins`. EVERY row silicon reads is pinned,
one theorem a function. The tail ties the census's credit: the rows D597 added to `evexRndTable` and to the tables of the plain forms.

    python3 hwprobe/mk_evexsd_anchors.py            print the generated pins
    python3 hwprobe/mk_evexsd_anchors.py --check    exit 1 unless Tests/AnchorsEvexSd.lean carries them byte for byte
    python3 hwprobe/mk_evexsd_anchors.py --selftest the check refuses a planted row, a dropped row and a lost marker"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_anchors as AA  # noqa: E402
import mk_evexsd_rows as M  # noqa: E402
from evexpins import Pins  # noqa: E402
from portable import strict_flags  # noqa: E402

RND = ("vscalefpd", "vscalefps", "vdivps", "vdivpd")        # evexRndTable's rows after its first twenty, in order


def wraps(op):
    """The `Op` constructor with its mask, zeroing bit and modifier."""
    if op.k:
        return ".evexkm .k%d %s (.er %d) (" % (op.k, "true" if op.z else "false", op.er)
    return ".evexr %d (" % op.er if op.er is not None else ".evex ("


def term(op):
    m, dbl = "" if op.fam == "r" else "m", "true" if op.w == 64 else "false"
    src = "(%s)" % AA.ZREG[op.b] if op.fam == "r" else "{ base := some .rbx }"
    head = ".pscalef%s %s" % (m, dbl) if op.mn.startswith("vscalef") else ".parith%s .div %s" % (m, dbl)
    return "%s%s %s (%s) (%s) %s)" % (wraps(op), head, AA.LEN[op.ln], AA.ZREG[op.d], AA.ZREG[op.a], src)


def tail():
    pick = lambda mn, er, k, z, fam="r": next(op for op in M.OPS if op.mn == mn and (op.er is not None) == er and bool(op.k) == k and op.z == z and op.fam == fam)  # noqa: E731
    lines = ["", "set_option maxRecDepth 8000 in", "/-- D597: the rows of `evexRndTable` after set BS's twenty, the census's credit for `{er}`, are, in order, the mnemonics of the `{er}` forms pinned above, and of the merge",
             "forms and the zero forms, so no credit reaches a spelling no pin holds; and each plain form pinned, from a register and from memory, is a row of the table that credits it. -/",
             "theorem d597_every_credit_is_pinned :"]
    for k, z in ((False, 0), (True, 0), (True, 1)):
        got = PINS.ops_equal([pick(mn, True, k, z) for mn in RND], "(evexRndTable.drop 20)")
        got[-1] += " ∧"
        lines += got
    plain = [pick(mn, False, False, 0, fam) for mn in RND for fam in "rm"]
    lines += ["    %s%s%s" % ("([" if i == 0 else "  ", term(op), "," if i + 1 < len(plain) else "] : List Op).all") for i, op in enumerate(plain)]
    lines.append("      (fun o => (siliconTable ++ evexMinMaxTable.drop 5).any (fun r => r.mnemonic == o.mnemonic)) = true := by decide")
    return lines + PINS.modifiers()


FLAGS = ("--check", "--selftest")       # `evexpins.Pins.main` dispatches on them; named here because `strict_flags` reads this file
PINS = Pins(__file__, M, "D597", ("CO", "EvexSd"), "mk_evexsd_rows.py", term, tail, wraps)

if __name__ == "__main__":
    strict_flags(__file__)       # a static gate reads this call here; `Pins.main` refuses too
    sys.exit(PINS.main(sys.argv[1:]))
