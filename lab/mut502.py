"""mut502.py NAME: one wrong model of row 502, written into X86/. Each old text must stand as often as it is said to."""
import sys
SEM, SYN = "X86/Semantics.lean", "X86/Syntax.lean"
M = {
 "real": [],
 # the count of the elements alone: VCMPPD from memory over 16
 "fcmpm-count": [(SEM, "let r := fcmpMask dbl p (len.bits / (if dbl then 64 else 32)) (s.getZmm src1) (s.readEvex len (ea.addr s nr))", 1, 0, "let r := fcmpMask dbl p (len.bits / 32) (s.getZmm src1) (s.readEvex len (ea.addr s nr))")],
 # both, for one form: VFPCLASSPD from memory at 32 bits
 "fpclassm-width": [(SEM, "go (if dbl then .q else .d) len dst", 2, 1, "go .d len dst")],
 # VPTESTM and VPTESTNM from memory by bytes at every width
 "ptestmm-bytes": [(SEM, "go ew len dst (fun _ x y => (x &&& y != 0) != n)", 2, 1, "go .b len dst (fun _ x y => (x &&& y != 0) != n)")],
 # the right count over the wrong elements: the integer compares read them from the top down
 "order": [(SEM, "m fun j => f ew.bits (kcElem ew.bits j a) (kcElem ew.bits j b))", 1, 0, "m fun j => f ew.bits (kcElem ew.bits (len.bits / ew.bits - 1 - j) a) (kcElem ew.bits (len.bits / ew.bits - 1 - j) b))")],
 # the names of two forms exchanged
 "names": [(SYN, 'if dbl then "vfpclasspd" else "vfpclassps"', 1, 0, 'if dbl then "vfpclassps" else "vfpclasspd"')],
 # VPCMPGT read unsigned runs, from memory
 "gt-unsigned": [(SEM, "if p = .gt ∧ u = true then", 2, 1, "if p = .gt ∧ u = true ∧ len = .l128 then")],
}
for f, a, n, k, b in M[sys.argv[1]]:
    s = open(f, encoding="utf-8").read(); p = s.split(a)
    assert len(p) == n + 1, (f, a, len(p) - 1)
    open(f, "w", encoding="utf-8").write(a.join(p[:k + 1]) + b + a.join(p[k + 1:]))
    print("planted", sys.argv[1], f)
