import Moved.Prove
/-! Row 504 (d): what the 240 rows "the same at every argument" rest on. A top bit that is lost (`numTop.In`) or turned (`numTop.Out`) moves nothing below it. -/
open Lean Meta Elab Tactic
namespace Moved.Static

theorem in_bit {w : Nat} (a : BitVec w) (i : Nat) (h : i < w - 1) : (numTop.In a).getLsbD i = a.getLsbD i := by
  rw [numTop.In, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  have : 1 + i < w := by omega
  simp [this]
theorem out_bit {w : Nat} (a : BitVec w) (i : Nat) (h : i ≠ w - 1) : (numTop.Out a).getLsbD i = a.getLsbD i := by
  rw [numTop.Out, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
  have : ¬(w - 1 = i) := fun e => h e.symm
  simp [this]
theorem in_low {w n : Nat} (a : BitVec w) (h : n < w) : (numTop.In a).setWidth n = a.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, in_bit _ _ (by omega)]
theorem out_low {w n : Nat} (a : BitVec w) (h : n < w) : (numTop.Out a).setWidth n = a.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, out_bit _ _ (by omega)]
theorem out_shl {w k : Nat} (a : BitVec w) (h : 0 < k) : numTop.Out a <<< k = a <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases c : i < k
  · simp [c]
  · rw [out_bit _ _ (by omega)]
/-- Two values with the same low bits; a function that reads no more than those can not tell them apart. -/
theorem low_shr {w n k : Nat} {a b : BitVec w} (h : a.setWidth (k + n) = b.setWidth (k + n)) : (a >>> k).setWidth n = (b >>> k).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun x => x.getLsbD (k + i)) h
  simp only [BitVec.getLsbD_setWidth] at e
  have c : k + i < k + n := by omega
  simp only [c, decide_true, Bool.true_and] at e
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, e]
theorem shl_gone {w m k : Nat} (x : BitVec m) (h : w ≤ k) : x.setWidth w <<< k = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_shiftLeft]
  have : i < k := by omega
  simp [this]
theorem or_gone {w m k : Nat} (a : BitVec w) (x : BitVec m) (h : w ≤ k) : a ||| (x.setWidth w <<< k) = a := by rw [shl_gone x h]; simp
/-- One step more of a fold that adds nothing. -/
theorem fold_more {α : Type} (n : Nat) (f : α → Nat → α) (a : α) (h : ∀ b, f b n = b) : (List.range (n + 1)).foldl f a = (List.range n).foldl f a := by
  rw [List.range_succ, List.foldl_append]; exact h _
theorem or_zero_step {w m k : Nat} (a : BitVec w) (x : BitVec m) (h : x = 0#m) : a ||| (x.setWidth w <<< k) = a := by subst h; simp
/-- A lane above the source is 0. -/
theorem lane_gone {w m k : Nat} (v : BitVec w) (h : w ≤ k) : (v >>> k).setWidth m = 0#m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]; simp

/-- `cases_fin`: every Boolean and every value of a type whose constructors take nothing, that stands in the goal, one after another. -/
partial def casesFin (g : MVarId) (fuel : Nat := 6) : MetaM (List MVarId) := g.withContext do
  if fuel == 0 then return [g]
  let t ← instantiateMVars (← g.getType)
  for l in ← getLCtx do
    if l.isImplementationDetail || l.isLet then continue
    unless t.containsFVar l.fvarId do continue
    let .const n _ := (← whnf l.type).getAppFn | continue
    let some (.inductInfo i) := (← getEnv).find? n | continue
    unless i.numIndices == 0 && i.numParams == 0 && !i.isRec do continue
    let mut flat : Bool := decide (i.ctors.length > 1)
    for c in i.ctors do if let some (.ctorInfo k) := (← getEnv).find? c then if k.numFields > 0 then flat := false
    unless flat do continue
    let gs ← g.cases l.fvarId
    return (← gs.toList.mapM fun s => casesFin s.mvarId (fuel - 1)).flatten
  return [g]
elab "cases_fin" : tactic => do
  let g ← getMainGoal
  let gs ← casesFin g
  if gs.length ≤ 1 then throwError "nothing finite here"
  replaceMainGoal gs

macro "bits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [numTop.In, numTop.Out, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  first
    | (have h1 : ¬(w - 1 = i) := by omega
       simp [h1])
    | (simp; omega)
    | (simp <;> omega)))

/-- What a row at every argument is closed by, most of the time. -/
macro "every" : tactic => `(tactic| first
  | with_reducible rfl
  | exact in_low _ (by omega) | exact out_low _ (by omega) | exact out_shl _ (by omega)
  | decide
  | (cases_fin <;> first | with_reducible rfl | decide)
  | omega
  | (split <;> first | with_reducible rfl | decide | omega)
  | (refine fold_more _ _ _ (fun b => ?_); first
      | exact or_gone _ _ (by decide)
      | exact or_zero_step _ _ (lane_gone _ (by decide))
      | (simp only [lane_gone _ (by decide : 128 ≤ 128)]; simp; done)
      | (simp; done))
  | exact or_gone _ _ (by decide)
  | bits
  | rfl)
end Moved.Static
