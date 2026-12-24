import Moved.Prove
/-! Row 474, third part: `a - b` on naturals stops at 0, and no instruction reads it there: at each of the 146 places b ≤ a, under the `if`s on the way. -/
open X86 Moved.Static
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

theorem sub_in (a b : Nat) (h : b ≤ a) : numSub.In a b = a - b := if_neg (by omega)
theorem sub_out (a b : Nat) (h : b ≤ a) : numSub.Out a b = a - b := if_neg (by omega)
theorem bits_pos (sz : Size) : 1 ≤ sz.bits := by cases sz <;> decide
theorem clzN_le (v : Val) (n : Nat) : Value.clzN v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Value.clzN]; split <;> omega
/-- What a subtraction asks, by what stands around it. -/
macro "le_here" : tactic => `(tactic| first
  | assumption | decide | omega | (split <;> decide) | exact bits_pos _
  | exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  | exact Nat.le_of_lt (Nat.mod_lt _ (by first | decide | omega | exact bits_pos _))
  | exact Nat.one_le_two_pow
  | (rw [Nat.one_shiftLeft]; exact Nat.one_le_two_pow))
same_many "lab/same-sub.txt" by first
  | exact sub_in _ _ (by le_here) | exact sub_out _ _ (by le_here)
  | exact sub_in _ _ (by first | (cases sz <;> decide) | (cases k <;> decide) | (cases dbl <;> decide) | (cases w <;> decide))
  | exact sub_out _ _ (by first | (cases sz <;> decide) | (cases k <;> decide) | (cases dbl <;> decide) | (cases w <;> decide))
