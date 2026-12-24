"""mut508.py NAME: one wrong model of row 508, written into X86/Semantics.lean: the elements that every integer compare and test reads, short by a part of a byte."""
import sys
F = "X86/Semantics.lean"
A = "f ew.bits (kcElem ew.bits j a) (kcElem ew.bits j b)"
M = {
 "real": None,
 "notop": "f ew.bits (kcElem ew.bits j a % 2 ^ (ew.bits - 1)) (kcElem ew.bits j b % 2 ^ (ew.bits - 1))",
 "notop-src2": "f ew.bits (kcElem ew.bits j a) (kcElem ew.bits j b % 2 ^ (ew.bits - 1))",
 "low7off": "f ew.bits (kcElem ew.bits j a % 2 ^ (ew.bits - 7)) (kcElem ew.bits j b % 2 ^ (ew.bits - 7))",
}
b = M[sys.argv[1]]
if b:
    s = open(F, encoding="utf-8").read()
    assert s.count(A) == 1, s.count(A)
    open(F, "w", encoding="utf-8").write(s.replace(A, b)); print("planted", sys.argv[1])
