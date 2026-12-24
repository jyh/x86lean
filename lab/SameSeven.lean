import X86
open X86
def Out {w : Nat} (a : BitVec w) : BitVec w := a ^^^ BitVec.twoPow w (w - 1)
-- Row 504 (d), D746: the default arm of `mmxApply` with the top bit of its widened operands turned (line 973, out), at seven kinds that `mmxTaken` does not have.
def moved (k : VBinKind) (a b : BitVec 64) : BitVec 64 :=
  (vbinApply k (Out (a.setWidth 128)) (Out (b.setWidth 128))).setWidth 64
theorem h1 : mmxApply .haddw 0 0 ≠ moved .haddw 0 0 := by decide
theorem h2 : mmxApply .haddd 0 0 ≠ moved .haddd 0 0 := by decide
theorem h3 : mmxApply .haddsw 0 0 ≠ moved .haddsw 0 0 := by decide
theorem h4 : mmxApply .unpckhq 0 0 ≠ moved .unpckhq 0 0 := by decide
theorem h5 : mmxApply .unpckhpd 0 0 ≠ moved .unpckhpd 0 0 := by decide
theorem h6 : mmxApply .shufb 0 0x0F ≠ moved .shufb 0 0x0F := by decide
theorem h7 : mmxApply .permilps 0 0x03 ≠ moved .permilps 0 0x03 := by decide
-- the controls: a kind that `mmxTaken` has, and that it has none of the seven
theorem c1 : mmxApply .addw 0 0 = moved .addw 0 0 := by decide
theorem c2 : [VBinKind.haddw, .haddd, .haddsw, .unpckhq, .unpckhpd, .shufb, .permilps].all (fun k => !k.mmxTaken) = true := by decide
#print axioms h1
#print axioms h7
#print axioms Lean.reduceBool
