/-
# X86.Vsib — what an EVEX gather and a scatter leave alone (Z2-7, D581)

`stepEvexGather` and `stepEvexScatter` (`X86/Semantics.lean`) are folds over elements, each with an address of its own. The
pins in `Tests/AnchorsEvexGather.lean` and `Tests/AnchorsEvexScatter.lean` check the elements against a processor's rows. The
theorems here say what no element touches, for every state: the whole of memory for a gather; every byte outside the
selected elements, and every register but the opmask, for a scatter.

⭐ A NEW MODULE, for `X86/Evex.lean`'s reason: new lemmas are priced as a new unit.

LANE. Personal lane, public sources only.  See CLAUDE.md.
-/
import X86.Effects

namespace X86

/-- Z2-7 (D581): a gather writes no memory, at any opmask, halted or not. -/
theorem stepEvexGather_mem (k : KReg) (z idxQ dataQ : Bool) (len : EvexLen) (dst : ZReg) (a : ZVEa) (s : Cpu)
    (nr : BitVec 64) : (stepEvexGather k z idxQ dataQ len dst a s nr).mem = s.mem := by
  unfold stepEvexGather
  split
  · unfold Cpu.halt; split <;> rfl
  · split
    · unfold Cpu.halt; split <;> rfl
    · cases dst <;> cases len <;> rfl

/-- Z2-7 (D581): a gather that is not #UD leaves its opmask register at zero, whatever was selected. -/
theorem stepEvexGather_k (k : KReg) (idxQ dataQ : Bool) (len : EvexLen) (dst : ZReg) (a : ZVEa) (s : Cpu)
    (nr : BitVec 64) (h : dst ≠ a.index) : (stepEvexGather k false idxQ dataQ len dst a s nr).getK k = 0 := by
  unfold stepEvexGather
  rw [if_neg (by simp), if_neg h]
  cases k <;> rfl

/-- One element's store, or nothing: what a scatter folds over its elements. -/
theorem scatterFold_frame (sz : Size) (p : Nat → Bool) (ad : Nat → BitVec 64) (v : Nat → Val) (b : BitVec 64) :
    ∀ (l : List Nat) (t : Cpu), (∀ j ∈ l, p j = true → ∀ i : Nat, i < sz.bytes → ad j + BitVec.ofNat 64 i ≠ b) →
      (l.foldl (fun t j => if p j then t.writeMem sz (ad j) (v j) else t) t).mem.read b = t.mem.read b
  | [], _, _ => rfl
  | j :: l, t, h => by
    rw [List.foldl_cons, scatterFold_frame sz p ad v b l _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    split
    · next hp => exact writeN_frame _ _ _ _ _ (h j List.mem_cons_self hp)
    · rfl

/-- ⭐ Z2-7 (D581): A SCATTER'S MEMORY FRAME. A byte outside every SELECTED element is as it was. Nothing is asked of an
unselected element's address. -/
theorem stepEvexScatter_frame (k : KReg) (z idxQ dataQ : Bool) (len : EvexLen) (a : ZVEa) (src : ZReg) (s : Cpu)
    (nr b : BitVec 64)
    (h : ∀ j < vsibCount idxQ dataQ len, (s.getK k).getLsbD j = true →
      ∀ i : Nat, i < (if dataQ then Size.q else .d).bytes → a.addr idxQ s j + BitVec.ofNat 64 i ≠ b) :
    (stepEvexScatter k z idxQ dataQ len a src s nr).mem.read b = s.mem.read b := by
  unfold stepEvexScatter
  split
  · unfold Cpu.halt; split <;> rfl
  · exact scatterFold_frame _ _ _ _ b _ s (fun j hj => h j (List.mem_range.mp hj))

/-- A fold of stores moves nothing but memory. -/
theorem scatterFold_rest (sz : Size) (p : Nat → Bool) (ad : Nat → BitVec 64) (v : Nat → Val) :
    ∀ (l : List Nat) (t : Cpu), ∃ m : Mem,
      l.foldl (fun t j => if p j then t.writeMem sz (ad j) (v j) else t) t = { t with mem := m }
  | [], t => ⟨t.mem, rfl⟩
  | j :: l, t => by
    obtain ⟨m, hm⟩ := scatterFold_rest sz p ad v l (if p j then t.writeMem sz (ad j) (v j) else t)
    refine ⟨m, ?_⟩
    rw [List.foldl_cons, hm]
    split <;> rfl

/-- ⭐ Z2-7 (D581): a scatter that is not #UD is its stores, its opmask register at zero, and RIP. No vector register, general
register, flag or MXCSR bit moves. -/
theorem stepEvexScatter_rest (k : KReg) (idxQ dataQ : Bool) (len : EvexLen) (a : ZVEa) (src : ZReg) (s : Cpu)
    (nr : BitVec 64) : ∃ m : Mem,
      stepEvexScatter k false idxQ dataQ len a src s nr = (({ s with mem := m } : Cpu).setK k 0).setRip nr := by
  unfold stepEvexScatter
  rw [if_neg (by simp)]
  obtain ⟨m, hm⟩ := scatterFold_rest (if dataQ then Size.q else .d) (fun j => (s.getK k).getLsbD j) (a.addr idxQ s)
    (fun j => ((s.getZmm src) >>> ((if dataQ then 64 else 32) * j)).setWidth 64) (List.range (vsibCount idxQ dataQ len)) s
  exact ⟨m, congrArg (fun t : Cpu => (t.setK k 0).setRip nr) hm⟩

end X86
