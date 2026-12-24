import Moved.Prove
/-! Row 474, third part: `a - b` on naturals stops at 0, and no instruction reads it there: at each of the 146 places b ≤ a, under the `if`s on the way. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

theorem sub_in (a b : Nat) (h : b ≤ a) : numSub.In a b = a - b := if_neg (by omega)
theorem sub_out (a b : Nat) (h : b ≤ a) : numSub.Out a b = a - b := if_neg (by omega)
macro "le_here" : tactic => `(tactic| first | assumption | decide | omega | (split <;> decide))
same_many "lab/same-sub.txt" by first | exact sub_in _ _ (by le_here) | exact sub_out _ _ (by le_here)
