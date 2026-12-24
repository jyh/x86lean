/-
# Tests.LeakParts — D723 (row 469): the leak check compares every field, and each of its parts is seen to fire

`undefinedLeakedBy` (`X86/Serialize.lean`) runs a step under the all-zero and the all-one oracle and asks that the two
runs agree wherever the model does not declare a bit undefined. Until D723 it left out the opmask registers and the two
segment bases, and one of its nine parts had a wrong step that showed it firing.

`silent_check_fixes_the_state` is the population: it names no field that is compared, so a field that joins `Cpu` and
not the check turns it red. The registers and the watched bytes, which the check compares by name and by text, have the two
theorems after it. The plants are the other half: the differential only ever sees the check silent, and each
plant is a wrong step on which one part, and no other, makes it speak.

Not asked here: which FLAGS differ (they are derived, and swept by `x86lean-diff undefined-column`), and memory outside
the watched windows.

LANE. Personal lane, public sources only.
-/
import X86.Serialize

namespace X86.Tests.LeakParts
open X86

-- `==` on these is the derived one; the theorem below needs that it means equality.
deriving instance ReflBEq, LawfulBEq for YmmHi, ZmmHi, ZmmExt, Xmms, Mmxs, Sys, KMasks, MsErr

/-! ### The population -/

/-- ⭐ When the check is silent, the two runs are ONE state but for the general registers, the flags, the memory and the
oracle's bits. The first and the third have a part of the check each, and a theorem each below (D726); the flags are derived. -/
theorem silent_check_fixes_the_state (f : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (ws : List Window)
    (h : undefinedLeakedBy f i s ws = false) :
    let a := f i { s with oracle := zeroOracle }
    let b := f i { s with oracle := onesOracle }
    a = { b with regs := a.regs, flags := a.flags, mem := a.mem, oracle := { b.oracle with bits := a.oracle.bits } } := by
  intro a b
  have h' : undefinedLeakedBy f i s ws = false := h
  simp only [undefinedLeakedBy, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h'
  -- each part by what it says and not by its place, so that a part taken out breaks only what rests on it
  have hx : a.xmm = b.xmm := by simp only [a, b, h']
  have hc : a.mxcsr = b.mxcsr := by simp only [a, b, h']
  have hm : a.mmx = b.mmx := by simp only [a, b, h']
  have hy : a.sys = b.sys := by simp only [a, b, h']
  have hk : a.kmask = b.kmask := by simp only [a, b, h']
  have hf : a.fsBase = b.fsBase := by simp only [a, b, h']
  have hg : a.gsBase = b.gsBase := by simp only [a, b, h']
  have hr : a.rip = b.rip := by simp only [a, b, h']
  have ho : a.oracle.cursor = b.oracle.cursor := by simp only [a, b, h']
  have hs' : a.ms = b.ms := by
    cases ha : a.ms <;> cases hb : b.ms <;> simp only [a, b] at ha hb <;> simp_all
  have ho' : a.oracle = { b.oracle with bits := a.oracle.bits } := by
    show Oracle.mk a.oracle.bits a.oracle.cursor = Oracle.mk a.oracle.bits b.oracle.cursor
    exact congrArg _ ho
  show Cpu.mk a.regs a.rip a.flags a.mem a.fsBase a.gsBase a.xmm a.mxcsr a.mmx a.kmask a.sys a.oracle a.ms
    = Cpu.mk a.regs b.rip a.flags a.mem b.fsBase b.gsBase b.xmm b.mxcsr b.mmx b.kmask b.sys { b.oracle with bits := a.oracle.bits } b.ms
  rw [← ho', ← hs', ← hr, ← hf, ← hg, ← hx, ← hc, ← hm, ← hk, ← hy]

/-! ### The two parts that compare names and text -/

/-- What stands before the point of a register's name. -/
def stem (s : String) : List Char := s.toList.takeWhile (· != '.')

theorem stem_of_a_name (r : GPR) : stem (r.name .q) = (r.name .q).toList := by cases r <;> decide

theorem stem_of_a_part (r : GPR) (n : Nat) : stem (partName r n) = (r.name .q).toList := by
  unfold partName
  split
  · exact stem_of_a_name r
  · have h : (s!"{r.name .q}.lo{n}").toList = (r.name .q).toList ++ '.' :: ('l' :: 'o' :: (toString n).toList) := by
      simp [String.toList_append, toString]
    have hn : ∀ c ∈ (r.name .q).toList, (c != '.') = true := by cases r <;> decide
    unfold stem
    rw [h, List.takeWhile_append_of_pos hn]
    exact List.append_nil _

theorem part_toList (r : GPR) : (s!"{r.name .q}.part").toList = (r.name .q).toList ++ ['.', 'p', 'a', 'r', 't'] := by
  simp [String.toList_append, toString]

theorem stem_of_the_rest (r : GPR) : stem (s!"{r.name .q}.part") = (r.name .q).toList := by
  have hn : ∀ c ∈ (r.name .q).toList, (c != '.') = true := by cases r <;> decide
  unfold stem
  rw [part_toList, List.takeWhile_append_of_pos hn]
  exact List.append_nil _

/-- What a register is called when it moved otherwise than declared is no declared name. -/
theorem the_rest_is_no_part (r : GPR) (n : Nat) : s!"{r.name .q}.part" ≠ partName r n := by
  intro h
  have h := congrArg String.toList h
  rw [part_toList] at h
  unfold partName at h
  split at h
  · have := congrArg List.length h; simp at this
  · have e : (s!"{r.name .q}.lo{n}").toList = (r.name .q).toList ++ '.' :: ('l' :: 'o' :: (toString n).toList) := by
      simp [String.toList_append, toString]
    rw [e] at h
    have := List.append_cancel_left h
    simp at this

theorem a_name_has_one_register (r r' : GPR) (h : (r.name .q).toList = (r'.name .q).toList) : r = r' := by
  revert h; cases r <;> cases r' <;> decide

/-- Two lists of names drawn from one list, each name saying whom it came from: equal lists, equal functions. -/
theorem filterMap_eq_of_owner {α β γ : Type} (own : β → γ) (key : α → γ) (hk : ∀ a a', key a = key a' → a = a')
    (l : List α) (f g : α → Option β) (hf : ∀ a b, f a = some b → own b = key a) (hg : ∀ a b, g a = some b → own b = key a)
    (h : l.filterMap f = l.filterMap g) (a : α) (ha : a ∈ l) : f a = g a := by
  have go : ∀ (f g : α → Option β), (∀ a b, f a = some b → own b = key a) → (∀ a b, g a = some b → own b = key a) →
      l.filterMap f = l.filterMap g → ∀ b, f a = some b → g a = some b := by
    intro f g hf hg h b hb
    have hm : b ∈ l.filterMap g := h ▸ List.mem_filterMap.mpr ⟨a, ha, hb⟩
    obtain ⟨a', _, hb'⟩ := List.mem_filterMap.mp hm
    have : a' = a := hk _ _ ((hg _ _ hb').symm.trans (hf _ _ hb))
    exact this ▸ hb'
  cases hfa : f a with
  | some b => exact (go f g hf hg h b hfa).symm
  | none =>
    cases hga : g a with
    | none => rfl
    | some b => rw [go g f hg hf h.symm b hga] at hfa; cases hfa

theorem mem_all (r : GPR) : r ∈ GPR.all := by cases r <;> simp [GPR.all]

/-- ⭐ When the check is silent, a register that the instruction does not declare is the same in both runs, and one that it
declares with `n` low bits differs in those bits, in every one of them, and in no other (D728). -/
theorem silent_check_fixes_the_registers (f : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (ws : List Window)
    (h : undefinedLeakedBy f i s ws = false) (r : GPR) :
    let x := (f i { s with oracle := zeroOracle }).regs.get r
    let y := (f i { s with oracle := onesOracle }).regs.get r
    match (declaredUndefParts i s).lookup r with
    | none => x = y
    | some n => x ^^^ y = lowOnes n := by
  intro x y
  simp only [undefinedLeakedBy, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
  have hr : movedRegs (declaredUndefParts i s) (f i { s with oracle := zeroOracle }) (f i { s with oracle := onesOracle })
      = declaredUndefRegs i s := by simp only [h]
  unfold movedRegs declaredUndefRegs at hr
  have e := filterMap_eq_of_owner stem (fun r : GPR => (r.name .q).toList) a_name_has_one_register GPR.all _ _ ?_ ?_ hr r (mem_all r)
  rotate_left
  · intro r b hb
    simp only at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
        split
        · exact stem_of_a_part r _
        · exact stem_of_the_rest r
      · cases hb; exact stem_of_a_name r
  · intro r b hb
    cases hl : (declaredUndefParts i s).lookup r with
    | none => rw [hl] at hb; cases hb
    | some n => rw [hl] at hb; cases hb; exact stem_of_a_part r n
  change (if (x == y) = true then none else _) = _ at e
  cases hl : (declaredUndefParts i s).lookup r with
  | none =>
    show x = y
    by_cases hxy : (x == y) = true
    · simpa using hxy
    · rw [if_neg hxy, hl] at e; simp at e
  | some n =>
    show x ^^^ y = lowOnes n
    by_cases hxy : (x == y) = true
    · rw [if_pos hxy, hl] at e; simp at e
    · rw [if_neg hxy, hl] at e
      simp only [Option.map_some, Option.some.injEq] at e
      by_cases hs : (x ^^^ y == lowOnes n) = true
      · simpa using hs
      · change (if (x ^^^ y == lowOnes n) = true then partName r n else s!"{r.name .q}.part") = _ at e
        rw [if_neg hs] at e
        exact absurd e (the_rest_is_no_part r n)

/-- The text of a byte, and what a digit of it is worth. -/
def digits (v : BitVec 8) : List Char := (hex8 v).toList
def undigit (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

/-- Every byte has two digits, and they say the byte. One sweep of the 256 answers both. -/
theorem two_digits_say_the_byte : ∀ v : BitVec 8,
    (digits v).length = 2 ∧ ((digits v).map undigit).foldl (fun a d => 16 * a + d) 0 = v.toNat := by decide +kernel

theorem digits_inj (v w : BitVec 8) (h : digits v = digits w) : v = w :=
  BitVec.eq_of_toNat_eq (by rw [← (two_digits_say_the_byte v).2, ← (two_digits_say_the_byte w).2, h])

theorem flatten_with_nothing_between {α : Type} : ∀ l : List (List α), (l.intersperse []).flatten = l.flatten
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := flatten_with_nothing_between (b :: l)
    simp only [List.intersperse, List.flatten_cons, List.nil_append] at this ⊢
    rw [this]

theorem join_toList (l : List String) : (String.intercalate "" l).toList = (l.map String.toList).flatten := by
  simp [String.toList_intercalate, List.intercalate, flatten_with_nothing_between]

theorem bytes_of_text (l : List Nat) (p q : Nat → BitVec 8)
    (h : (l.map fun j => digits (p j)).flatten = (l.map fun j => digits (q j)).flatten) : ∀ j ∈ l, p j = q j := by
  induction l with
  | nil => intro j hj; cases hj
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h ((two_digits_say_the_byte _).1.trans (two_digits_say_the_byte _).1.symm)
    intro j hj
    cases hj with
    | head => exact digits_inj _ _ h1
    | tail _ hj => exact ih h2 j hj

theorem window_text_says_its_bytes (m m' : Mem) (w : Window) (h : renderWindow m w = renderWindow m' w) (j : Nat) (hj : j < w.len) :
    m.read (w.base + BitVec.ofNat 64 j) = m'.read (w.base + BitVec.ofNat 64 j) := by
  have h' := congrArg String.toList h
  simp only [renderWindow, String.toList_append, toString, List.append_assoc, List.append_cancel_left_eq, join_toList, List.map_map] at h'
  exact bytes_of_text (List.range w.len) (fun j => m.read (w.base + BitVec.ofNat 64 j)) (fun j => m'.read (w.base + BitVec.ofNat 64 j))
    (by simpa [digits, Function.comp_def] using h') j (List.mem_range.mpr hj)

/-- ⭐ When the check is silent, every byte of every watched window is the same in both runs. -/
theorem silent_check_fixes_the_windows (f : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (ws : List Window)
    (h : undefinedLeakedBy f i s ws = false) (w : Window) (hw : w ∈ ws) (j : Nat) (hj : j < w.len) :
    (f i { s with oracle := zeroOracle }).mem.read (w.base + BitVec.ofNat 64 j)
      = (f i { s with oracle := onesOracle }).mem.read (w.base + BitVec.ofNat 64 j) := by
  simp only [undefinedLeakedBy, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
  have hm : ws.map (renderWindow (f i { s with oracle := zeroOracle }).mem)
      = ws.map (renderWindow (f i { s with oracle := onesOracle }).mem) := by simp only [h]
  exact window_text_says_its_bytes _ _ w (List.map_inj_left.mp hm w hw) j hj

/-! ### A plant for each part -/

/-- `step`, and then `w` if the next oracle bit is 1: one drawn bit reaches whatever `w` writes. -/
def leakInto (w : Cpu → Cpu) (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  if s.oracle.bits s.oracle.cursor then w t else t

/-- The check over NOP, from the zero state, with one watched byte. NOP draws nothing and declares nothing. -/
def fires (w : Cpu → Cpu) : Bool := undefinedLeakedBy (leakInto w) ⟨.nop none, 1⟩ {} [⟨0x100, 1⟩]

/-- The control: the same step with no change is not reported. -/
theorem no_change_is_silent : fires id = false := by decide +kernel

theorem leak_into_xmm_fires : fires (fun t => { t with xmm := { t.xmm with xmm15 := 1 } }) = true := by decide +kernel
theorem leak_into_mxcsr_fires : fires (fun t => { t with mxcsr := t.mxcsr ^^^ 1 }) = true := by decide +kernel
theorem leak_into_mmx_fires : fires (fun t => { t with mmx := { t.mmx with mm7 := 1 } }) = true := by decide +kernel
theorem leak_into_sys_fires : fires (fun t => { t with sys := { t.sys with id := true } }) = true := by decide +kernel
theorem leak_into_kmask_fires : fires (fun t => { t with kmask := { t.kmask with k7 := 1 } }) = true := by decide +kernel
theorem leak_into_fsBase_fires : fires (fun t => { t with fsBase := 1 }) = true := by decide +kernel
theorem leak_into_gsBase_fires : fires (fun t => { t with gsBase := 1 }) = true := by decide +kernel
theorem leak_into_a_register_fires : fires (fun t => { t with regs := { t.regs with r15 := 1 } }) = true := by decide +kernel
theorem leak_into_rip_fires : fires (fun t => { t with rip := t.rip + 1 }) = true := by decide +kernel
theorem leak_into_the_cursor_fires :
    fires (fun t => { t with oracle := { t.oracle with cursor := t.oracle.cursor + 1 } }) = true := by decide +kernel
theorem leak_into_the_stop_fires : fires (fun t => { t with ms := some (.unimplemented "") }) = true := by decide +kernel
theorem leak_into_memory_fires : fires (fun t => { t with mem := t.mem.write 0x100 1 }) = true := by decide +kernel

/-- The registers, the other way round: RDTSC declares the low halves of RAX and RDX, and a step that leaves both alone is
reported. -/
theorem a_declared_register_that_stays_is_reported :
    undefinedLeakedBy (fun _ s => s) ⟨.env .rdtsc, 2⟩ {} [] = true := by decide +kernel

/-- `step`, of which only the bits of `m` reach register `r`. -/
def halfDrawn (r : GPR) (m : BitVec 64) (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  { t with regs := t.regs.set r (t.regs.get r &&& m) }

/-- D728: a declared part of which half is drawn is reported, and so is a whole register: until then neither was. -/
theorem half_of_a_declared_part_is_reported :
    undefinedLeakedBy (halfDrawn .rax 0xFFFF) ⟨.env .rdtsc, 2⟩ {} [] = true := by decide +kernel
theorem half_of_a_declared_register_is_reported :
    undefinedLeakedBy (halfDrawn .r8 0xFFFFFFFF) ⟨.env (.rdrand .q .r8), 4⟩ {} [] = true := by decide +kernel
/-- The control: all of the bits, and nothing is reported. -/
theorem the_whole_of_a_part_is_silent :
    undefinedLeakedBy (halfDrawn .rax 0xFFFFFFFF) ⟨.env .rdtsc, 2⟩ {} [] = false := by decide +kernel

/-! ### D720's two gaps -/

/-- A register that is drawn whole goes by its own name. -/
theorem a_whole_register_has_its_own_name (r : GPR) : partName r 64 = r.name .q := by
  simp [partName]

theorem rdrand_and_rdseed_name_the_whole_register (r : GPR) (len : Nat) (s : Cpu) :
    declaredUndefRegs ⟨.env (.rdrand .q r), len⟩ s = [r.name .q]
      ∧ declaredUndefRegs ⟨.env (.rdseed .q r), len⟩ s = [r.name .q] := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- XGETBV declares the low halves of RAX and RDX where RCX leaves 0 by 2^32, and nothing elsewhere. -/
theorem xgetbv_declares_at_ecx_zero (len : Nat) (s : Cpu) :
    declaredUndefRegs ⟨.env .xgetbv, len⟩ s = if (s.regs.get .rcx).toNat % 2 ^ 32 = 0 then ["rax.lo32", "rdx.lo32"] else [] := by
  have e : ((s.regs.get .rcx).setWidth 32 = (0 : BitVec 32)) ↔ (s.regs.get .rcx).toNat % 2 ^ 32 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth]; rfl
  by_cases h : (s.regs.get .rcx).toNat % 2 ^ 32 = 0
  · rw [if_pos h]
    simp only [declaredUndefRegs, declaredUndefParts, if_pos (e.mpr h)]
    decide
  · rw [if_neg h]
    simp only [declaredUndefRegs, declaredUndefParts, if_neg (fun k => h (e.mp k))]
    decide

/-- XGETBV declares registers exactly where it does not stop, from every live state: the statement has no number of either side. -/
theorem xgetbv_declares_where_it_does_not_stop (len : Nat) (s : Cpu) :
    declaredUndefRegs ⟨.env .xgetbv, len⟩ { s with ms := none } ≠ []
      ↔ (step ⟨.env .xgetbv, len⟩ { s with ms := none }).ms = none := by
  rw [xgetbv_declares_at_ecx_zero]
  have e : ((s.regs.get .rcx).setWidth 32 = (0 : BitVec 32)) ↔ (s.regs.get .rcx).toNat % 2 ^ 32 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth]; rfl
  by_cases h : (s.regs.get .rcx).toNat % 2 ^ 32 = 0
  · have h2 := e.mpr h
    simp [h, step, stepEnv, Cpu.stopped, h2, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.draw32, Cpu.setRip]
  · have h2 : ¬ (s.regs.get .rcx).setWidth 32 = 0#32 := fun k => h (e.mp k)
    by_cases h1 : (s.regs.get .rcx).setWidth 32 = 1#32 <;>
      simp [h, step, stepEnv, Cpu.stopped, h2, h1, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.halt]

end X86.Tests.LeakParts
