import Moved.Prove
import RoundRows
/-! Row 504 (a), its second half: the 14 rows of rule STICKY, each as a theorem of D727's program: the moved definition = the definition, at every format, mode and argument.
`at whole` puts the question to the whole body, for the reason stands in the operands and not at the number. The first arms are the same on both sides; the last one is a `…Tail` of `RoundRows`. The numbers are those of this build, as in same-a.txt; the line above each names the row of D713. -/
open X86 X86.SoftFloat Moved.Static D742
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## `fdiv`: the working bits of the quotient, 2 * mw + 4 -/
-- site 2041 of D713's table: 2 in 2 * f.mw
same_row 2029 in' at whole by
  iterate 5 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact divTail_same f rc _ _ ha hb (k := 3 * f.mw + 4) (k' := 2 * f.mw + 4) (by omega) (by omega)
-- site 2043 of D713's table: 4 in 2 * f.mw + 4
same_row 2031 in' at whole by
  iterate 5 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact divTail_same f rc _ _ ha hb (k := 2 * f.mw + 5) (k' := 2 * f.mw + 4) (by omega) (by omega)
-- site 2043 of D713's table: 4 in 2 * f.mw + 4
same_row 2031 out at whole by
  iterate 5 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact divTail_same f rc _ _ ha hb (k := 2 * f.mw + 3) (k' := 2 * f.mw + 4) (by omega) (by omega)

/-! ## `faddsub`: the threshold, mw + 3, and the two stand-ins -/
-- site 2207 of D713's table: 3 in f.mw + 3
same_row 2195 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact addTail_same f rc _ _ _ _ ha hb (k := f.mw + 4) (k' := f.mw + 3) (c1 := 1) (c2 := 1) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 2207 of D713's table: 3 in f.mw + 3
same_row 2195 out at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact addTail_same f rc _ _ _ _ ha hb (k := f.mw + 2) (k' := f.mw + 3) (c1 := 1) (c2 := 1) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 2211 of D713's table: 1 in (1, ea - 3)
same_row 2199 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact addTail_same f rc _ _ _ _ ha hb (k := f.mw + 3) (k' := f.mw + 3) (c1 := 2) (c2 := 1) (by omega) (by omega) (Or.inr rfl) (Or.inl rfl)
-- site 2215 of D713's table: 1 in (1, mb <<< 3, eb - 3)
same_row 2203 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hb => else_same fun ha => ?_
  exact addTail_same f rc _ _ _ _ ha hb (k := f.mw + 3) (k' := f.mw + 3) (c1 := 1) (c2 := 2) (by omega) (by omega) (Or.inl rfl) (Or.inr rfl)

/-! ## `ffma`: the two thresholds, mw + 4 and 2 * mw + 5, and the two stand-ins -/
-- site 4823 of D713's table: 4 in f.mw + 4
same_row 4783 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 5) (k2 := 2 * f.mw + 5) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 4823 of D713's table: 4 in f.mw + 4
same_row 4783 out at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 3) (k2 := 2 * f.mw + 5) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 4827 of D713's table: 1 in (1, ep - 3)
same_row 4787 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 4) (k2 := 2 * f.mw + 5) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 2) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (Or.inl rfl)
-- site 4831 of D713's table: 2 in 2 * f.mw
same_row 4791 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 4) (k2 := 3 * f.mw + 5) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 4833 of D713's table: 5 in 2 * f.mw + 5
same_row 4793 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 4) (k2 := 2 * f.mw + 6) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 4833 of D713's table: 5 in 2 * f.mw + 5
same_row 4793 out at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 4) (k2 := 2 * f.mw + 4) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 1) (c2 := 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
-- site 4835 of D713's table: 1 in (1, mz <<< 3, ez - 3)
same_row 4795 in' at whole by
  iterate 6 refine else_same fun _ => ?_
  refine else_same fun hxy => ?_
  exact fmaTail_same f rc _ _ _ _ z hxy (k1 := f.mw + 4) (k2 := 2 * f.mw + 5) (k1' := f.mw + 4) (k2' := 2 * f.mw + 5) (c1 := 1) (c2 := 2) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr rfl)

same_axioms
same_every "lab/same-round.txt"
