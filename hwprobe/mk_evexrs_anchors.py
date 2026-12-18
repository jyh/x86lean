#!/usr/bin/env python3
"""hwprobe/mk_evexrs_anchors.py — D596's kernel pins for set CN (VRNDSCALE at every scale, VREDUCE and VRANGE), as Lean rows DERIVED from mk_evexrs_rows.py by `evexpins.Pins`.
EVERY row silicon reads is pinned, one theorem a function. The tail ties the census's credit: the rows D596 added to `siliconTable` and `evexSaeTable`.

    python3 hwprobe/mk_evexrs_anchors.py            print the generated pins
    python3 hwprobe/mk_evexrs_anchors.py --check    exit 1 unless Tests/AnchorsEvexRs.lean carries them byte for byte
    python3 hwprobe/mk_evexrs_anchors.py --selftest the check refuses a planted row, a dropped row and a lost marker"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
sys.path.insert(0, HERE)
import mk_evexmov_anchors as AA  # noqa: E402
import mk_evexrs_rows as M  # noqa: E402
from evexpins import Pins  # noqa: E402
from portable import strict_flags  # noqa: E402

SAE = ("vreducepd", "vreduceps", "vrndscalepd", "vrndscaleps", "vrangepd", "vrangeps")        # evexSaeTable's rows after its first nine, in order


def wraps(op):
    """The `Op` constructor with its mask, zeroing bit and modifier."""
    if op.k:
        return ".evexkm .k%d %s .sae (" % (op.k, "true" if op.z else "false")
    return ".evexs (" if op.sae else ".evex ("


def term(op):
    m, dbl = "" if op.fam == "r" else "m", "true" if op.w == 64 else "false"
    d, src = "(%s)" % AA.ZREG[op.d], "(%s)" % AA.ZREG[op.b] if op.fam == "r" else "{ base := some .rbx }"
    if op.kind == "rng":
        e = ".prange%s %s %s %s (%s) %s 0x%x" % (m, dbl, AA.LEN[op.ln], d, AA.ZREG[op.a], src, op.imm)
    elif op.kind == "red":
        e = ".preduce%s %s %s %s %s 0x%02x" % (m, dbl, AA.LEN[op.ln], d, src, op.imm)
    else:
        e = ".prndscale%s%s %s %s %s 0x%02x" % ("" if op.w == 64 else "ps", m, AA.LEN[op.ln], d, src, op.imm)
    return "%s%s)" % (wraps(op), e)


def tail():
    pick = lambda mn, sae, k, z: next(op for op in M.OPS if op.mn == mn and op.sae == sae and bool(op.k) == k and op.z == z)  # noqa: E731
    lines = ["", "set_option maxRecDepth 8000 in", "/-- D596: the rows of `evexSaeTable` after set CD's and CF's nine, the census's credit for `{sae}`, are, in order, the mnemonics of the `{sae}` forms pinned above, and of",
             "the merge forms and the zero forms, so no credit reaches a spelling no pin holds; and each is a `siliconTable` row declaring EVEX, as the plain forms pinned are. -/",
             "theorem d596_every_credit_is_pinned :"]
    for k, z in ((False, 0), (True, 0), (True, 1)):
        got = PINS.ops_equal([pick(mn, True, k, z) for mn in SAE], "((evexSaeTable.drop 9).take %d)" % len(SAE))
        got[-1] += " ∧"
        lines += got
    plain = [pick(mn, False, False, 0) for mn in SAE]
    lines += ["    %s%s%s" % ("([" if i == 0 else "  ", term(op), "," if i + 1 < len(plain) else "] : List Op).all") for i, op in enumerate(plain)]
    lines.append("      (fun o => siliconTable.any (fun r => r.mnemonic == o.mnemonic)) = true := by decide")
    return lines + PINS.modifiers()


FLAGS = ("--check", "--selftest")       # `evexpins.Pins.main` dispatches on them; named here because `strict_flags` reads this file
PINS = Pins(__file__, M, "D596", ("CN", "EvexRs"), "mk_evexrs_rows.py", term, tail, wraps)

if __name__ == "__main__":
    strict_flags(__file__)       # a static gate reads this call here; `Pins.main` refuses too
    sys.exit(PINS.main(sys.argv[1:]))
