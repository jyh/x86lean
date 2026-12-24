import EveryLemmas
/-! Row 504 (d), rule FUEL: a search with more steps than it wants ends at the same root. NOT BUILT YET. -/
open X86
namespace Moved.Static
theorem root_le_of {n r s : Nat} (a : r * r ≤ n) (b : n < (s + 1) * (s + 1)) : r ≤ s := by
  apply Decidable.byContradiction
  intro c
  have := Nat.mul_le_mul (show s + 1 ≤ r by omega) (show s + 1 ≤ r by omega)
  omega
/-- sites 1657 (both ways) and 1661 of D713's table -/
theorem bsqrt_fuel (n f hi : Nat) (h1 : n < hi) (h2 : hi ≤ f + 1) : Bound.bsqrtGo f n 0 hi = Bound.bsqrt n := by
  have a := Bound.bsqrtGo_spec n f 0 hi (by simp) (Nat.lt_of_lt_of_le h1 (Nat.le_mul_self hi)) (by omega) (by omega)
  have b := Bound.bsqrt_spec n
  exact Nat.le_antisymm (root_le_of a.1 b.2) (root_le_of b.1 a.2)
theorem isqrt_more (n k : Nat) (h : n < 2 ^ k * 2 ^ k) : SoftFloat.isqrtGo (k + 1) n 0 = SoftFloat.isqrtGo k n 0 := by
  have c : ¬((0 ||| 1 <<< k) * (0 ||| 1 <<< k) ≤ n) := by rw [Nat.zero_or, Nat.one_shiftLeft]; omega
  show SoftFloat.isqrtGo k n (if (0 ||| 1 <<< k) * (0 ||| 1 <<< k) ≤ n then (0 ||| 1 <<< k) else 0) = _
  rw [if_neg c]
/-- sites 2577 and 2579: `log2 n / 2 + 1` steps are enough, and more change nothing. -/
theorem isqrt_any (n j : Nat) : SoftFloat.isqrtGo (n.log2 / 2 + 1 + j) n 0 = SoftFloat.isqrtGo (n.log2 / 2 + 1) n 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine (isqrt_more n (n.log2 / 2 + 1 + j) ?_).trans ih
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
end Moved.Static
