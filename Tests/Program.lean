/-
# Tests.Program — the P2 proof interface, worked end to end on a routine with a LOOP

Council 2026-09-10 ruling ⑧: *"the proof interface that makes a twenty-instruction
routine provable in tens of lines, not thousands."*  This file is the measurement
of that claim on the first routine, and the nonvacuity evidence that the routine
it is about really executes.

⛔ **WHY THE NONVACUITY SECTION IS NOT OPTIONAL HERE.** A safety theorem of the
form "for all fuel `n`, nothing bad happens" is TRUE AND WORTHLESS about a
program that halts on step one — and the whole reason this file exists is that
the previous driver silently did the wrong thing.  So the trace is pinned by
kernel-checked theorems BEFORE the safety theorem is believed:
`X86.run` gives ONE pass and `X86.runP` gives THREE.

LANE. Personal lane, public sources only.
-/
import X86

namespace Tests
open X86

/-! ## The routine

```
  0x1000:  mov  ecx, 3      ; 5 bytes
  0x1005:  L: dec ecx       ; 2 bytes
  0x1007:  jne  L           ; 2 bytes, rel8 = -4  (next_rip 0x1009, 0x1009-4 = 0x1005)
  0x1009:  (outside the program — the routine's exit)
```
-/

def countdown : Program := { code := [
  (0x1000, ⟨.mov .d (.reg .rcx) (.imm 3), 5⟩),
  (0x1005, ⟨.un .dec .d (.reg .rcx), 2⟩),
  (0x1007, ⟨.jcc .ne (BitVec.ofInt 64 (-4)), 2⟩)] }

def start : Cpu := { rip := 0x1000 }

/-! ## ⭐⭐⭐ NONVACUITY — the loop LOOPS, and the old driver did not

These are the two numbers from the measurement that opened `X86/Program.lean`,
frozen as theorems so a regression in `stepP` cannot quietly restore the old
behaviour while the safety theorem above stays green. -/

/-- ⛔ THE OLD DRIVER: `run` folds the list and takes ONE pass — `ecx = 2`. -/
theorem run_fold_does_not_loop :
    ((run [⟨.mov .d (.reg .rcx) (.imm 3), 5⟩, ⟨.un .dec .d (.reg .rcx), 2⟩,
           ⟨.jcc .ne (BitVec.ofInt 64 (-4)), 2⟩] start).regs.get .rcx) = 2 := by
  decide

/-- ✅ THE PROGRAM-INDEXED RELATION: three passes — `ecx = 0`. -/
theorem runP_loops : ((runP countdown 7 start).regs.get .rcx) = 0 := by decide

/-- The branch is taken at step 3: `rip` goes BACK to `L`.  This is the single
step the fold could not take, stated on its own so a failure names the step. -/
theorem runP_branches_backward : (runP countdown 3 start).rip = 0x1005 := by decide

/-- The routine EXITS: `rip` leaves the code and the model stops.  This is what
makes "for all `n`" a claim about a finished routine rather than a running one. -/
theorem runP_exits : (runP countdown 8 start).stopped = true := by decide

/-- …and stays exited, so more fuel adds nothing.  ⭐ NOTE THE PROOF: this is
`runP_stopped` applied, not a computation — so it holds for **every** `k`,
where a `decide` could only ever have pinned one number. -/
theorem runP_exit_is_stable (k : Nat) :
    runP countdown k (runP countdown 8 start) = runP countdown 8 start :=
  runP_stopped countdown k _ runP_exits

/-! ## ⭐⭐⭐ THE SAFETY THEOREM — thirteen lines, a loop, all fuel, all start states

The property is a FRAME claim ("this routine writes no memory"), so it goes to
the frame tier and mentions no label and no branch.  Note what is quantified:
**every** start state `s`, **every** amount of fuel `n`. -/

theorem countdown_writes_no_memory (n : Nat) (s : Cpu) :
    (runP countdown n s).mem = s.mem := by
  refine runP_invariant_instrs countdown (fun t => t.mem = s.mem) ?_ ?_ n s rfl
  · intro t e ht; unfold Cpu.halt; split <;> exact ht
  · intro b i t hb ht
    by_cases hl : Live t
    · simp only [countdown, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hb
      rcases hb with ⟨_, h⟩|⟨_, h⟩|⟨_, h⟩ <;> subst h
      · rw [step_mov_reg_imm_mem _ _ _ hl]; exact ht
      · rw [step_dec_reg_mem _ _ hl]; exact ht
      · rw [step_jcc_mem _ _ hl]; exact ht
    · rw [step_stopped]; exact ht
      simpa [Cpu.stopped, Live, Option.isSome_iff_ne_none] using hl

/-- ⚠️ AND THE CONTROL THAT STOPS THE ABOVE BEING VACUOUS BY CONSTRUCTION: the
routine's run really does move the machine, so "memory is unchanged" is a claim
about seven executed instructions and not about a machine that never started. -/
theorem countdown_really_ran : (runP countdown 7 start).rip ≠ start.rip := by decide

/-! # ⚖️ PROBLEM 1 OF FIVE — the `memset` fill: proven, and it MEASURED what to build next

`docs/P2-PROOF-INTERFACE.md` names five problems that SIZE this interface. This is the first,
and the first real memory-safety property in the campaign: **the routine writes only inside its
destination buffer**, ∀ fuel, ∀ initial memory, on the three standard axioms.

## ⛔ IT IS NOT A FRAME-TIER PROBLEM, AND THE DESIGN DOC SAID IT WAS
The frame tier needs every instruction to preserve the invariant **from ANY state satisfying
it**, and `mov rcx, 4` does not: it *re-establishes* the pointer/counter relation the loop body
maintains, so from an arbitrary mid-loop state it breaks it. ⇒ **This routine's safety genuinely
depends on WHERE the machine is.** The two-tier split is sound; **the assignment of a problem to
a tier was not, and writing the proof is what found out.**

## ⭐⭐⭐ THE MEASUREMENT, PRE-REGISTERED AND THEN CONFIRMED
The first proof was **152 lines, 64 of them (42%) label dispatch** — and that split was recorded
*before* anything was built, together with the warning that removing all of it **would still
leave 88**. The combinators went into `X86/Program.lean`; the proof was re-run:
```
  first proof .................................. 152 lines   ≈ 25 / label
  + stepP_at / stepP_off / atTable .............  88          ≈ 12 / label   ⇐ the 64 predicted
  + runP_code (dispatch done ONCE, once proved)   67          ≈ 9.6 / label
  invariant (one `Loop` for four arms) ......... 14 → 10
```
⇒ 🔑 ***THE PREDICTION HELD TO THE LINE, INCLUDING ITS OWN WARNING*** — which is the only reason
the 42% win cannot be read as reaching the target.

## ⛔⛔ AND THE TARGET IS STILL MISSED, FOR THE CASE THE CAPTAIN ACTUALLY NAMED
His criterion is a **twenty-instruction routine**. This routine has FIVE labels. Decomposed:
```
  lines ≈ 19 fixed + ~9.6 per LABEL         (measured: blocks of 4, 7, 8, 12, 17)
     5 labels →   67
    10 labels →  115
    20 labels →  211        ⛔ not "tens of lines"
```
⇒ 🔑 ***THE COST IS LINEAR IN LABELS, AND LEMMA ENGINEERING IS ASYMPTOTING NEAR ~9-10 LINES
EACH.*** Three measured points — 25, then 12, then 9.6 — and the prediction written before the
third round, *"a second round would move it less"*, held: the constant fell **13**, then **2.4**.
⛔ **THAT SETTLES THE FEASIBILITY QUESTION FOR A LEMMA LIBRARY.** Reaching "tens" at twenty
instructions needs ~2-3 lines per label. **No arrangement of lemmas gets there from 9.6 — it
needs a TACTIC or a VC generator**, and that is now named on evidence rather than on taste.
⚠️ **NOT CLAIMED:** that ~12 is the floor for a lemma-based approach, or that the extrapolation
holds exactly — it is linear in the four blocks measured, and a routine with harder branch
structure would cost more per label, not less.

⚠️ **`dec rcx` RATHER THAN `dec ecx`, DELIBERATELY.** Both are real x86; the 32-bit spelling adds
zero-extension reasoning orthogonal to the memory-safety content. -/

/-- The routine, at 0x1000:
```
  0x1000  mov  rcx, 4        (7)
  0x1007  L: mov [rdi], al   (2)
  0x1009  inc  rdi           (3)
  0x100C  dec  rcx           (3)
  0x100F  jne  L             (2)   next = 0x1011, disp = 0x1007-0x1011 = -10
  0x1011  (exit — outside the program)
```
-/
def fill : Program := { code := [
  (0x1000, ⟨.mov .q (.reg .rcx) (.imm 4), 7⟩),
  (0x1007, ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩),
  (0x1009, ⟨.un .inc .q (.reg .rdi), 3⟩),
  (0x100C, ⟨.un .dec .q (.reg .rcx), 3⟩),
  (0x100F, ⟨.jcc .ne (BitVec.ofInt 64 (-10)), 2⟩)] }

def entry (d0 : BitVec 64) (m0 : Mem) : Cpu :=
  { rip := 0x1000, mem := m0, regs := Regs.set default .rdi d0 }

/-- The loop assertion: the pointer has advanced `k` and the counter holds the rest. -/
def Loop (d0 : BitVec 64) (o c : Nat) (s : Cpu) : Prop :=
  ∃ k : Nat, k < 4 ∧ s.regs.get .rdi = d0 + BitVec.ofNat 64 (k + o)
           ∧ s.regs.get .rcx = BitVec.ofNat 64 (c - k)
           ∧ (c = 3 → s.flags.zf = decide (k = 3))

def FillInv (d0 : BitVec 64) (m0 : Mem) (a : BitVec 64) (s : Cpu) : Prop :=
  AgreeOutside (Region d0 4) m0 s.mem ∧ atTable
    [(0x1000, fun s => s.regs.get .rdi = d0),
     (0x1007, Loop d0 0 4), (0x1009, Loop d0 0 4),
     (0x100C, Loop d0 1 4), (0x100F, Loop d0 1 3)] a s

set_option maxHeartbeats 1000000 in
theorem fill_safe (d0 : BitVec 64) (m0 : Mem) (n : Nat) :
    AgreeOutside (Region d0 4) m0 (runP fill n (entry d0 m0)).mem :=
  (runP_code fill (FillInv d0 m0)
    (fun s e hl h => by
      have hh : s.halt e = { s with ms := some e } := by simp only [Cpu.halt, hl]
      rw [hh]
      exact ⟨h.1, atTable_of_congr (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl <;> exact id) h.2⟩)
    (by
      intro a i s hmem hrip hl hI
      simp only [fill, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      obtain ⟨ha, hr⟩ := hI
      rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [step_mov_reg_imm .q .rcx 4 hl, hrip]
        have hr0 : s.regs.get .rdi = d0 := hr
        exact ⟨ha, show Loop d0 0 4 _ from ⟨0, by decide, by simpa using hr0, by simp, by simp⟩⟩
      · obtain ⟨k, hk, hd, hc, _⟩ := (hr : Loop d0 0 4 s)
        rw [step_mov_mem_reg .b { base := some .rdi } .rax hl rfl,
            show s.rip + BitVec.ofNat 64 2 = (0x1009 : BitVec 64) by rw [hrip]; rfl]
        refine ⟨?_, show Loop d0 0 4 _ from ⟨k, hk, hd, hc, by simp⟩⟩
        simp only [Ea.addr, show (({ base := some .rdi } : Ea)).offset s (0x1009 : BitVec 64)
          = s.regs.get .rdi by simp [Ea.offset], Mem.writeSize, Mem.writeN, Size.bytes]
        exact agreeOutside_write ha ⟨k, hk, by simpa using hd⟩
      · obtain ⟨k, hk, hd, hc, _⟩ := (hr : Loop d0 0 4 s)
        rw [step_inc_reg .q .rdi hl, hrip]
        refine ⟨ha, show Loop d0 1 4 _ from ⟨k, hk, ?_,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hc, by simp⟩⟩
        regcalc [Flags.addResult, hd, Nat.add_zero]
        rw [ofNat_succ_64, BitVec.add_assoc]
      · obtain ⟨k, hk, hd, hc, _⟩ := (hr : Loop d0 1 4 s)
        have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rw [step_dec_reg .q .rcx hl, hrip]
        refine ⟨ha, show Loop d0 1 3 _ from ⟨k, hk,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hd, ?_, fun _ => ?_⟩⟩
        · regcalc [Flags.subResult, hc]
          rcases h4 with rfl|rfl|rfl|rfl <;> decide
        · regcalc [Flags.dec, Flags.fromResult, hc]
          rcases h4 with rfl|rfl|rfl|rfl <;> decide
      · obtain ⟨k, hk, hd, hc, hz⟩ := (hr : Loop d0 1 3 s)
        have hzf := hz rfl
        rw [step_jcc .ne (BitVec.ofInt 64 (-10)) hl (by intro _; rw [hrip]; decide)]
        by_cases hb : s.flags.zf = true
        · rw [show Cc.eval .ne s.flags = false by simp [Cc.eval, hb], if_neg (by simp), hrip]
          exact ⟨ha, trivial⟩
        · have hbf : s.flags.zf = false := by
            cases hq : s.flags.zf with | true => exact absurd hq hb | false => rfl
          have hk3 : k < 3 := by
            rw [hbf] at hzf
            have : ¬ (k = 3) := fun hh => by rw [hh] at hzf; simp at hzf
            omega
          rw [if_pos (by simp [Cc.eval, hbf]), hrip]
          exact ⟨ha, show Loop d0 0 4 _ from
            ⟨k + 1, by omega, by simpa using hd, by rw [hc]; congr 1; omega, by simp⟩⟩)
    n (entry d0 m0) ⟨fun _ _ => rfl, show (entry d0 m0).regs.get .rdi = d0 by
      simp [entry, Regs.get, Regs.set]⟩).1

/-- The name the rest of the campaign cites. -/
theorem fill_writes_only_in_buffer (d0 : BitVec 64) (m0 : Mem) (n : Nat) :
    AgreeOutside (Region d0 4) m0 (runP fill n (entry d0 m0)).mem := fill_safe d0 m0 n

-- ⭐ NONVACUITY, SEEDED RATHER THAN EMPTY. On a zero background a "the neighbour is
-- still 0" control cannot tell PRESERVED from NEVER-WRITTEN: it would pass against a
-- model whose stores all vanished.
def seeded : Mem := { bytes := [(0x1FFF, 0x5A), (0x2004, 0x5A)] }
def s0 : Cpu := entry 0x2000 seeded
def ran : Cpu := runP fill 20 (Cpu.setReg s0 .q .rax 0xAB)

theorem fill_really_wrote : ran.mem.read 0x2000 = 0xAB := by decide
theorem fill_wrote_the_last_byte : ran.mem.read 0x2003 = 0xAB := by decide
theorem fill_left_the_right_neighbour_alone : ran.mem.read 0x2004 = 0x5A := by decide
theorem fill_left_the_left_neighbour_alone : ran.mem.read 0x1FFF = 0x5A := by decide
theorem fill_exits : ran.stopped = true := by decide

/-- ⭐⭐ AND THE BOUND IS TIGHT: it really writes the FOURTH byte, so the theorem's region
cannot be narrowed to three without becoming false. **A safety bound that is loose is
satisfied by a routine that writes less than it claims.** -/
theorem fill_bound_is_tight :
    ¬ AgreeOutside (Region 0x2000 3) seeded ran.mem := by
  intro hcon
  have h3 : ¬ Region (0x2000 : BitVec 64) 3 0x2003 := by
    rintro ⟨i, hi, he⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp at he
  have := hcon 0x2003 h3
  revert this
  decide

/-! ## ⭐⭐⭐ THE DISJOINTNESS CHAIN, EXERCISED END TO END FOR THE FIRST TIME

Design decision (b) chose REGIONS over separation logic, and deferred the question of whether
the region vocabulary could actually carry a DISJOINTNESS argument. Nothing had exercised it:
every disjointness lemma in `X86/Program.lean` took disjointness as a HYPOTHESIS.

This is the first theorem in the campaign that runs the whole chain — a proved frame, an
INTRODUCED disjointness, and the multi-byte read rule — and it is what decision (b) was chosen
for. It is deliberately stated over the `fill` routine already proved, rather than waiting on
`memcpy`'s seven-label frame: **the composition is what was untested, not the frame.**

⚠️ **WHAT IT IS NOT.** This is not `memcpy` and does not claim to be. `memcpy`'s own frame proof
is still owed; what is settled here is that a caller's buffer provably survives a callee's
writes, which is the property the whole two-region design exists to deliver. -/

/-- A buffer that lies entirely ABOVE the fill's destination is unchanged by the fill —
for any operand size, at any address whose bytes all lie in that buffer, ∀ fuel, ∀ memory.

The disjointness is **derived** from address arithmetic (`region_disjoint_of_le`), not assumed,
and the no-wrap side conditions are the ones `region_wrap_defeats_order` proves necessary. -/
theorem fill_preserves_disjoint_buffer
    (d0 : BitVec 64) (m0 : Mem) (n : Nat) (b : BitVec 64) (len : Nat)
    (hwd : d0.toNat + 4 ≤ 2^64) (hwb : b.toNat + len ≤ 2^64)
    (hafter : d0.toNat + 4 ≤ b.toNat)
    (sz : Size) (a : BitVec 64)
    (hin : ∀ i, i < sz.bytes → Region b len (a + BitVec.ofNat 64 i)) :
    m0.readSize sz a = (runP fill n (entry d0 m0)).mem.readSize sz a :=
  readSize_of_agreeOutside_disjoint (fill_safe d0 m0 n)
    (region_disjoint_of_le hwd hwb hafter) sz a hin

/-- ⛔ **NONVACUITY: THE HYPOTHESIS SET IS SATISFIABLE.** A theorem whose side conditions
cannot all hold at once is vacuously true and says nothing. Instantiated at concrete
addresses — destination `0x100` (4 bytes), preserved buffer `0x200` (8 bytes) — every
arithmetic hypothesis discharges, so the statement above has real instances. -/
theorem fill_preserves_disjoint_nonvacuous (m0 : Mem) (n : Nat) (a : BitVec 64)
    (hin : ∀ i, i < Size.b.bytes → Region 0x200 8 (a + BitVec.ofNat 64 i)) :
    m0.readSize .b a = (runP fill n (entry 0x100 m0)).mem.readSize .b a :=
  fill_preserves_disjoint_buffer 0x100 m0 n 0x200 8
    (by simp) (by simp) (by simp) .b a hin

/-! ## ⭐⭐⭐ PROBLEM 2 — `memcpy`, AND A SECOND POINT FOR THE LINE-COUNT MODEL

The cost model in `docs/P2-PROOF-INTERFACE.md` — `19 fixed + ~7.6 per LABEL` — was fitted on
ONE routine with FIVE labels, and the extrapolation to twenty rests on its linearity. **This
routine has SEVEN**, so it is the first test of that linearity at a different label count.

It also differs from `fill` in the way that matters for decision (b): TWO pointers advancing
at different points in the loop, so the invariant carries a separate offset for each. -/

/-- The routine, at 0x2000 — a four-byte copy:
```
  0x2000  mov  rcx, 4        (7)
  0x2007  L: mov al, [rsi]   (2)
  0x2009     mov [rdi], al   (2)
  0x200B     inc rsi         (3)
  0x200E     inc rdi         (3)
  0x2011     dec rcx         (3)
  0x2014     jne L           (2)   next = 0x2016, disp = 0x2007-0x2016 = -15
  0x2016  (exit)
``` -/
def memcpy : Program := { code := [
  (0x2000, ⟨.mov .q (.reg .rcx) (.imm 4), 7⟩),
  (0x2007, ⟨.mov .b (.reg .rax) (.mem { base := some .rsi }), 2⟩),
  (0x2009, ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩),
  (0x200B, ⟨.un .inc .q (.reg .rsi), 3⟩),
  (0x200E, ⟨.un .inc .q (.reg .rdi), 3⟩),
  (0x2011, ⟨.un .dec .q (.reg .rcx), 3⟩),
  (0x2014, ⟨.jcc .ne (BitVec.ofInt 64 (-15)), 2⟩)] }

def cpyEntry (s0 d0 : BitVec 64) (m0 : Mem) : Cpu :=
  { rip := 0x2000, mem := m0,
    regs := Regs.set (Regs.set default .rdi d0) .rsi s0 }

/-- Two pointers, advanced at DIFFERENT points of the loop body, so each carries its own
offset — the structural difference from `fill`'s single `Loop`. -/
def CpyLoop (s0 d0 : BitVec 64) (os od c : Nat) (s : Cpu) : Prop :=
  ∃ k : Nat, k < 4 ∧ s.regs.get .rsi = s0 + BitVec.ofNat 64 (k + os)
           ∧ s.regs.get .rdi = d0 + BitVec.ofNat 64 (k + od)
           ∧ s.regs.get .rcx = BitVec.ofNat 64 (c - k)
           ∧ (c = 3 → s.flags.zf = decide (k = 3))

def CpyInv (s0 d0 : BitVec 64) (m0 : Mem) (a : BitVec 64) (s : Cpu) : Prop :=
  AgreeOutside (Region d0 4) m0 s.mem ∧ atTable
    [(0x2000, fun s => s.regs.get .rdi = d0 ∧ s.regs.get .rsi = s0),
     (0x2007, CpyLoop s0 d0 0 0 4), (0x2009, CpyLoop s0 d0 0 0 4),
     (0x200B, CpyLoop s0 d0 0 0 4), (0x200E, CpyLoop s0 d0 1 0 4),
     (0x2011, CpyLoop s0 d0 1 1 4), (0x2014, CpyLoop s0 d0 1 1 3)] a s

set_option maxHeartbeats 1000000 in
theorem memcpy_safe (s0 d0 : BitVec 64) (m0 : Mem) (n : Nat) :
    AgreeOutside (Region d0 4) m0 (runP memcpy n (cpyEntry s0 d0 m0)).mem :=
  (runP_code memcpy (CpyInv s0 d0 m0)
    (fun s e hl h => by
      have hh : s.halt e = { s with ms := some e } := by simp only [Cpu.halt, hl]
      rw [hh]
      exact ⟨h.1, atTable_of_congr (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact id) h.2⟩)
    (by
      intro a i s hmem hrip hl hI
      simp only [memcpy, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      obtain ⟨ha, hr⟩ := hI
      rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [step_mov_reg_imm .q .rcx 4 hl, hrip]
        obtain ⟨hd0, hs0⟩ := hr
        exact ⟨ha, show CpyLoop s0 d0 0 0 4 _ from
          ⟨0, by decide, by simpa using hs0, by simpa using hd0, by simp, by simp⟩⟩
      · obtain ⟨k, hk, hs, hd, hc, _⟩ := (hr : CpyLoop s0 d0 0 0 4 s)
        rw [step_mov_reg_mem .b .rax { base := some .rsi } hl rfl,
            show s.rip + BitVec.ofNat 64 2 = (0x2009 : BitVec 64) by rw [hrip]; rfl]
        exact ⟨ha, show CpyLoop s0 d0 0 0 4 _ from ⟨k, hk,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hd,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hc, by simp⟩⟩
      · obtain ⟨k, hk, hs, hd, hc, _⟩ := (hr : CpyLoop s0 d0 0 0 4 s)
        rw [step_mov_mem_reg .b { base := some .rdi } .rax hl rfl,
            show s.rip + BitVec.ofNat 64 2 = (0x200B : BitVec 64) by rw [hrip]; rfl]
        refine ⟨?_, show CpyLoop s0 d0 0 0 4 _ from ⟨k, hk, hs, hd, hc, by simp⟩⟩
        simp only [Ea.addr, show (({ base := some .rdi } : Ea)).offset s (0x200B : BitVec 64)
          = s.regs.get .rdi by simp [Ea.offset], Mem.writeSize, Mem.writeN, Size.bytes]
        exact agreeOutside_write ha ⟨k, hk, by simpa using hd⟩
      · obtain ⟨k, hk, hs, hd, hc, _⟩ := (hr : CpyLoop s0 d0 0 0 4 s)
        rw [step_inc_reg .q .rsi hl, hrip]
        refine ⟨ha, show CpyLoop s0 d0 1 0 4 _ from ⟨k, hk, ?_,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hd,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hc, by simp⟩⟩
        regcalc [Flags.addResult, hs, Nat.add_zero]
        rw [ofNat_succ_64, BitVec.add_assoc]
      · obtain ⟨k, hk, hs, hd, hc, _⟩ := (hr : CpyLoop s0 d0 1 0 4 s)
        rw [step_inc_reg .q .rdi hl, hrip]
        refine ⟨ha, show CpyLoop s0 d0 1 1 4 _ from ⟨k, hk,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs, ?_,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hc, by simp⟩⟩
        regcalc [Flags.addResult, hd, Nat.add_zero]
        rw [ofNat_succ_64, BitVec.add_assoc]
      · obtain ⟨k, hk, hs, hd, hc, _⟩ := (hr : CpyLoop s0 d0 1 1 4 s)
        have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rw [step_dec_reg .q .rcx hl, hrip]
        refine ⟨ha, show CpyLoop s0 d0 1 1 3 _ from ⟨k, hk,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs,
          by rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hd, ?_, fun _ => ?_⟩⟩
        · regcalc [Flags.subResult, hc]
          rcases h4 with rfl|rfl|rfl|rfl <;> decide
        · regcalc [Flags.dec, Flags.fromResult, hc]
          rcases h4 with rfl|rfl|rfl|rfl <;> decide
      · obtain ⟨k, hk, hs, hd, hc, hz⟩ := (hr : CpyLoop s0 d0 1 1 3 s)
        have hzf := hz rfl
        rw [step_jcc .ne (BitVec.ofInt 64 (-15)) hl (by intro _; rw [hrip]; decide)]
        by_cases hb : s.flags.zf = true
        · rw [show Cc.eval .ne s.flags = false by simp [Cc.eval, hb], if_neg (by simp), hrip]
          exact ⟨ha, trivial⟩
        · have hbf : s.flags.zf = false := by
            cases hq : s.flags.zf with | true => exact absurd hq hb | false => rfl
          have hk3 : k < 3 := by
            rw [hbf] at hzf
            have : ¬ (k = 3) := fun hh => by rw [hh] at hzf; simp at hzf
            omega
          rw [if_pos (by simp [Cc.eval, hbf]), hrip]
          exact ⟨ha, show CpyLoop s0 d0 0 0 4 _ from
            ⟨k + 1, by omega, by simpa using hs, by simpa using hd,
             by rw [hc]; congr 1; omega, by simp⟩⟩)
    n (cpyEntry s0 d0 m0) ⟨fun _ _ => rfl, show (cpyEntry s0 d0 m0).regs.get .rdi = d0
      ∧ (cpyEntry s0 d0 m0).regs.get .rsi = s0 by
        constructor <;> simp [cpyEntry, Regs.get_set_same, Regs.get_set_ne]⟩).1

/-! ### ⛔ NONVACUITY FOR `memcpy_safe`, FROZEN AS THEOREMS

`memcpy_safe` says the routine writes only inside `Region d0 4`. That is satisfied by a
routine that writes NOTHING, and by a machine that halts on its first instruction. The
theorems below are the ones that make the frame claim mean something, and they are
theorems rather than `#eval`s so a regression in `stepP` cannot quietly restore the empty
behaviour while the safety theorem stays green.

⚠️ **The source memory is SEEDED, not empty** — a zero background cannot tell COPIED from
NEVER-WRITTEN, which is the same trap problem 1 recorded. -/

-- ⚠️ `decide` reduces these in the KERNEL, which needs a deeper recursion budget than
-- the default; `#eval` compiles and does not. Raised for the group rather than per
-- theorem, because `set_option ... in` cannot sit between a doc comment and its
-- declaration.
set_option maxRecDepth 100000

/-- A seeded source: `0xAA 0xBB 0xCC 0xDD` at 0x3000. -/
def cpySeeded : Mem :=
  Mem.write (Mem.write (Mem.write (Mem.write default 0x3000 0xAA) 0x3001 0xBB)
    0x3002 0xCC) 0x3003 0xDD

/-- The loop really runs to completion: the counter reaches zero. -/
theorem memcpy_loops : ((runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).regs.get .rcx) = 0 := by
  decide

/-- …and leaves at the exit address, stopped. -/
theorem memcpy_exits :
    (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).rip = 0x2016
    ∧ (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).stopped = true := by decide

/-- ⭐ THE BYTES ACTUALLY MOVE. Without this the frame theorem is satisfied by a no-op. -/
theorem memcpy_really_copies :
    (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).mem.read 0x4000 = 0xAA
    ∧ (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).mem.read 0x4001 = 0xBB
    ∧ (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).mem.read 0x4002 = 0xCC
    ∧ (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).mem.read 0x4003 = 0xDD := by decide

/-- ⛔⛔ **THE BOUND IS TIGHT.** The fourth byte IS written, so `Region d0 4` cannot be
narrowed to three — a frame theorem with a region larger than the routine's real footprint
is weaker than it looks, and this is what says the 4 is not slack. -/
theorem memcpy_bound_is_tight :
    (runP memcpy 40 (cpyEntry 0x3000 0x4000 cpySeeded)).mem.read 0x4003
      ≠ (default : Mem).read 0x4003 := by decide

/-! ## ⭐⭐⭐ PROBLEM 3 — THE FRAME TIER AT A SECOND INSTRUCTION COUNT, AND THE HALF THAT IS NOT STATABLE

Problem 3 is the `strlen`-style scan: *"reads stay inside the buffer; writes nothing."*
**Its two halves land in completely different places, and that is the finding.** -/

/-- A scan loop, at 0x5000 — load, advance, count down, repeat. Four instructions where
`countdown` has three, which is what makes it a second point for the frame tier's cost. -/
def scan : Program := { code := [
  (0x5000, ⟨.mov .b (.reg .rax) (.mem { base := some .rsi }), 2⟩),
  (0x5002, ⟨.un .inc .q (.reg .rsi), 3⟩),
  (0x5005, ⟨.un .dec .q (.reg .rcx), 3⟩),
  (0x5008, ⟨.jcc .ne (BitVec.ofInt 64 (-10)), 2⟩)] }

/-- **The scan writes no memory** — ∀ fuel, ∀ start state. A FRAME claim, so it goes to the
frame tier and mentions no label and no branch, exactly like `countdown_writes_no_memory`. -/
theorem scan_writes_no_memory (n : Nat) (s : Cpu) :
    (runP scan n s).mem = s.mem := by
  refine runP_invariant_instrs scan (fun t => t.mem = s.mem) ?_ ?_ n s rfl
  · intro t e ht; unfold Cpu.halt; split <;> exact ht
  · intro b i t hb ht
    by_cases hl : Live t
    · simp only [scan, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨_, h⟩|⟨_, h⟩|⟨_, h⟩|⟨_, h⟩ <;> subst h
      · rw [step_mov_reg_mem_mem _ _ _ hl rfl]; exact ht
      · rw [step_inc_reg_mem _ _ hl]; exact ht
      · rw [step_dec_reg_mem _ _ hl]; exact ht
      · rw [step_jcc_mem _ _ hl]; exact ht
    · rw [step_stopped]; exact ht
      simpa [Cpu.stopped, Live, Option.isSome_iff_ne_none] using hl

/-- ⚠️ AND THE CONTROL: the scan really moves, so the frame claim is about executed
instructions and not about a machine that never started. -/
theorem scan_really_ran :
    (runP scan 12 { rip := 0x5000, regs := Regs.set default .rcx 3 }).rip ≠ 0x5000 := by decide

/-! ## ⭐⭐⭐ PROBLEM 5 — THE CALLER'S FRAME, AND A THIRD POINT FOR THE LABELLED MODEL

*"push/pop balance; the caller's frame above RSP untouched."* The five-problem table filed this as
**frame tier**. ⛔ **It is not**, and the reason is the same kind that moved problem 1: the frame tier
must hold from ANY state satisfying the invariant, and a `pop` from an arbitrary such state raises
`rsp` — possibly above `rsp₀`. **Where the machine is in the routine is exactly what makes the claim
true**, so it is LABELLED. ⇒ **Four of the five have now moved tier or shape from the table's
original assignment.**

With TWO labels it is also the low end of the labelled model, which had only been measured at 5 and 7. -/

def prologue : Program := { code := [
  (0x6000, ⟨.push .q (.reg .rbp), 1⟩),
  (0x6001, ⟨.pop .q (.reg .rbp), 1⟩)] }

def frameEntry (rsp0 : BitVec 64) (m0 : Mem) : Cpu :=
  { rip := 0x6000, mem := m0, regs := Regs.set default .rsp rsp0 }

/-- ⚠️ The per-label assertions are NAMED, not anonymous lambdas in the table. `fill`'s `Loop` is
named for the same reason and it is not cosmetic: `show P … from …` drives the `atTable` lookup by
DEFEQ only when the predicate has a name to show against. With a lambda the `show` pattern simply
fails to match — which cost two builds here before I saw why. -/
def AtEntry (rsp0 : BitVec 64) (s : Cpu) : Prop := s.regs.get .rsp = rsp0

def AtPushed (rsp0 : BitVec 64) (s : Cpu) : Prop :=
  s.regs.get .rsp = rsp0 - BitVec.ofNat 64 8

def FrameInv (rsp0 : BitVec 64) (m0 : Mem) (a : BitVec 64) (s : Cpu) : Prop :=
  AgreeOutside (Below rsp0) m0 s.mem ∧ atTable
    [(0x6000, AtEntry rsp0), (0x6001, AtPushed rsp0)] a s

set_option maxHeartbeats 1000000 in
/-- **The routine writes nothing at or above the caller's entry `rsp`** — ∀ fuel, ∀ initial memory.
`hrsp` excludes a stack wrapping past address 0, and `below_wrap_defeats_order` is the witness that
that hypothesis is load-bearing rather than decorative. -/
theorem prologue_preserves_caller_frame (rsp0 : BitVec 64) (m0 : Mem) (n : Nat)
    (hrsp : 8 ≤ rsp0.toNat) :
    AgreeOutside (Below rsp0) m0 (runP prologue n (frameEntry rsp0 m0)).mem :=
  (runP_code prologue (FrameInv rsp0 m0)
    (fun s e hl h => by
      have hh : s.halt e = { s with ms := some e } := by simp only [Cpu.halt, hl]
      rw [hh]
      exact ⟨h.1, atTable_of_congr (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl <;> exact id) h.2⟩)
    (by
      intro a i s hmem hrip hl hI
      simp only [prologue, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      obtain ⟨ha, hr⟩ := hI
      rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [step_push_reg .q .rbp hl,
            show s.rip + BitVec.ofNat 64 1 = (0x6001 : BitVec 64) by rw [hrip]; rfl]
        have hsp : s.regs.get .rsp = rsp0 := (hr : AtEntry rsp0 s)
        refine ⟨?_, ?_⟩
        · refine agreeOutside_writeSize ha .q _ _ (fun j hj => ?_)
          rw [hsp]
          exact below_span (rsp0 := rsp0) (sp := rsp0 - BitVec.ofNat 64 8) (n := 8)
            (by bv_omega) (by bv_omega) j (by simpa [Size.bytes] using hj)
        · show AtPushed rsp0 _
          unfold AtPushed
          rw [Regs.get_set_same, hsp]
          rfl
      · obtain hsp := (hr : AtPushed rsp0 s)
        rw [step_pop_reg .q .rbp hl (by decide), hrip]
        exact ⟨ha, trivial⟩)
    n (frameEntry rsp0 m0) ⟨fun _ _ => rfl,
      show AtEntry rsp0 (frameEntry rsp0 m0) by
        unfold AtEntry; simp [frameEntry, Regs.get_set_same]⟩).1

/-! ### ⛔ THE OTHER HALF OF THE STATED PROPERTY, AND THE NONVACUITY

The table's problem 5 is *"push/pop **balance**; the caller's frame above RSP untouched."* The
theorem above is the second half only. **The balance is a separate claim and is proved separately**
rather than left implied — and the frame claim is satisfied by a routine that writes NOTHING, so the
push is shown to really write. -/

/-- A concrete start: `rsp₀ = 0x7000`, with a marker byte already at `0x6FF8` so the push's write is
distinguishable from an untouched background. -/
def frameStart : Cpu := frameEntry 0x7000 (Mem.write default 0x6FF8 0x11)

/-- ⭐ **THE BALANCE**: `rsp` comes back to its entry value. -/
theorem prologue_balances :
    (runP prologue 6 frameStart).regs.get .rsp = 0x7000 := by decide

/-- ⭐ **AND THE PUSH REALLY WRITES** — one step in, the marker byte at `rsp₀ - 8` is gone. Without
this, `prologue_preserves_caller_frame` would be satisfied by a routine that never stored. -/
theorem prologue_really_pushed :
    (runP prologue 1 frameStart).mem.read 0x6FF8 ≠ frameStart.mem.read 0x6FF8 := by decide

/-- ⚠️ …and it writes BELOW the line, which is what makes the frame claim non-trivial rather than
vacuous: the byte it changed is one the theorem's region explicitly permits. -/
theorem prologue_wrote_below : Below 0x7000 (0x6FF8 : BitVec 64) := by
  unfold Below; decide

/-! ## ⭐⭐⭐ PROBLEM 4 — THE GUARDED STORE: SAFETY THAT IS TRUE ONLY ON ONE BRANCH

The last of the five, and the only one whose safety property is CONDITIONAL: the store is in range
*because the check passed*. That is what the labelled tier is for — **the guarded fact is recorded at
the label reached only when the guard falls through**, and the `jae` arm that skips the store carries
no obligation at all.

It is also the point the labelled model had not measured: FOUR labels, between `prologue`'s 2 and
`fill`'s 5. -/

def guarded : Program := { code := [
  (0x7000, ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩),
  (0x7003, ⟨.jcc .ae (BitVec.ofInt 64 3), 2⟩),
  (0x7005, ⟨.mov .b (.mem { base := some .rdi, index := some .rcx }) (.reg .rax), 3⟩)] }

def guardEntry (d0 : BitVec 64) (m0 : Mem) : Cpu :=
  { rip := 0x7000, mem := m0,
    regs := Regs.set (Regs.set default .rdi d0) .rdx 4 }

/-- At the compare, nothing is known about `rcx` yet — only where the buffer is and that the
limit register still holds 4. -/
def AtCheck (d0 : BitVec 64) (s : Cpu) : Prop :=
  s.regs.get .rdi = d0 ∧ Value.uval .q (s.regs.get .rdx) = 4

/-- At the branch, the flags now CARRY the comparison — this is the guard bridge's whole purpose. -/
def AtBranch (d0 : BitVec 64) (s : Cpu) : Prop :=
  s.regs.get .rdi = d0 ∧ (s.flags.cf = true → Value.uval .q (s.regs.get .rcx) < 4)

/-- ⭐ At the store, the guarded fact is IN THE INVARIANT: the index is in bounds. This label is
reachable only by the branch NOT being taken. -/
def AtStore (d0 : BitVec 64) (s : Cpu) : Prop :=
  s.regs.get .rdi = d0 ∧ Value.uval .q (s.regs.get .rcx) < 4

def GuardInv (d0 : BitVec 64) (m0 : Mem) (a : BitVec 64) (s : Cpu) : Prop :=
  AgreeOutside (Region d0 4) m0 s.mem ∧ atTable
    [(0x7000, AtCheck d0), (0x7003, AtBranch d0), (0x7005, AtStore d0)] a s

set_option maxHeartbeats 1000000 in
/-- **The guarded store writes only inside the buffer** — ∀ fuel, ∀ initial memory, from an entry whose
index is 0 (`guardEntry` leaves `rcx` at zero). The invariant at the entry (`AtCheck`) says nothing about
`rcx`, and the proof's only source of the bound is the branch it did not take, so the same proof would do
for any index; the theorem does not state it for one. `guarded_stores_in_bounds` and
`guarded_out_of_bounds_ran` run the routine at two others. -/
theorem guarded_writes_only_in_buffer (d0 : BitVec 64) (m0 : Mem) (n : Nat) :
    AgreeOutside (Region d0 4) m0 (runP guarded n (guardEntry d0 m0)).mem :=
  (runP_code guarded (GuardInv d0 m0)
    (fun s e hl h => by
      have hh : s.halt e = { s with ms := some e } := by simp only [Cpu.halt, hl]
      rw [hh]
      exact ⟨h.1, atTable_of_congr (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl|rfl|rfl <;> exact id) h.2⟩)
    (by
      intro a i s hmem hrip hl hI
      simp only [guarded, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      obtain ⟨ha, hr⟩ := hI
      rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨hdi, hdx⟩ := (hr : AtCheck d0 s)
        rw [step_cmp_reg_reg .q .rcx .rdx hl, hrip]
        refine ⟨ha, show AtBranch d0 _ from ⟨hdi, fun hcf => ?_⟩⟩
        have hcf' : Flags.subCF .q (s.getReg .q .rcx) (s.getReg .q .rdx) = true := hcf
        unfold Flags.subCF at hcf'
        simp only [Cpu.getReg, Bool.false_eq_true, if_false, decide_eq_true_eq] at hcf'
        simp only [Value.uval, Value.trunc, BitVec.and_assoc, BitVec.and_self] at hcf' hdx ⊢
        omega
      · obtain ⟨hdi, hcf⟩ := (hr : AtBranch d0 s)
        rw [step_jcc .ae (BitVec.ofInt 64 3) hl (by intro _; rw [hrip]; decide)]
        by_cases hb : s.flags.cf = true
        · rw [show Cc.eval .ae s.flags = false by simp [Cc.eval, hb], if_neg (by simp), hrip]
          exact ⟨ha, show AtStore d0 _ from ⟨hdi, hcf hb⟩⟩
        · have hbf : s.flags.cf = false := by
            cases hq : s.flags.cf with | true => exact absurd hq hb | false => rfl
          rw [if_pos (by simp [Cc.eval, hbf]),
              show s.rip + BitVec.ofNat 64 2 + BitVec.ofInt 64 3 = (0x7008 : BitVec 64) by
                rw [hrip]; rfl]
          exact ⟨ha, trivial⟩
      · obtain ⟨hdi, hlt⟩ := (hr : AtStore d0 s)
        rw [step_mov_mem_reg .b { base := some .rdi, index := some .rcx } .rax hl rfl, hrip]
        refine ⟨?_, trivial⟩
        simp only [Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Size.bytes]
        refine agreeOutside_write ha ⟨Value.uval .q (s.regs.get .rcx), hlt, ?_⟩
        simp only [Scale.toVal, hdi, Bool.false_eq_true, if_false]
        have hrcx : s.regs.get .rcx = BitVec.ofNat 64 (Value.uval .q (s.regs.get .rcx)) := by
          unfold Value.uval
          rw [Value.trunc_q]
          simp
        rw [← hrcx]
        bv_omega)
    n (guardEntry d0 m0) ⟨fun _ _ => rfl,
      show AtCheck d0 (guardEntry d0 m0) by
        refine ⟨by simp [guardEntry, Regs.get_set_ne], ?_⟩
        simp [guardEntry, Regs.get_set_same, Value.uval, Value.trunc_q]⟩).1

/-! ### ⛔⛔ NONVACUITY FOR A **GUARDED** ROUTINE — THE STRONGEST CASE FOR IT IN THE FIVE

`guarded_writes_only_in_buffer` is satisfied by a routine that never writes at all — and here that
is not a far-fetched worry, because **the guard's whole job is to sometimes not write.** A model in
which the branch always skipped would satisfy the safety theorem perfectly. So both sides are pinned:
the store HAPPENS in bounds, and is genuinely SKIPPED out of bounds. -/

def guardStart (ix : BitVec 64) : Cpu :=
  { guardEntry 0x8000 (Mem.write default 0x8002 0x77) with
    regs := Regs.set (Regs.set (Regs.set default .rdi 0x8000) .rdx 4) .rcx ix }

/-- ⭐ IN BOUNds (`rcx = 2`): the store really happens — the marker at `0x8002` is overwritten. -/
theorem guarded_stores_in_bounds :
    (runP guarded 8 (guardStart 2)).mem.read 0x8002 ≠ (guardStart 2).mem.read 0x8002 := by
  decide

/-- ⭐⭐ OUT OF BOUNDS (`rcx = 9`): the store is SKIPPED — memory is untouched at the address the
unguarded routine would have written (`0x8000 + 9`). **This is the guard working, and without it the
safety theorem above would be true of a routine that simply never stored.** -/
theorem guarded_skips_out_of_bounds :
    (runP guarded 8 (guardStart 9)).mem.read 0x8009 = (guardStart 9).mem.read 0x8009 := by
  decide

/-- …and the out-of-bounds run really did EXECUTE — it is not a machine that halted at the entry. -/
theorem guarded_out_of_bounds_ran :
    (runP guarded 8 (guardStart 9)).rip ≠ (guardStart 9).rip := by decide

/-! ### D382 — a RIP-relative `Ea` names no base and no index, and the TYPE now says so.
Before D382, `{ ripRel := true, base := some .rdx, index := some .rcx, scale := .s8, disp := 0x2000 }` elaborated, and
`Ea.offset` read it as RIP+disp, silently dropping both registers. ModR/M mod=00 r/m=101 has no SIB byte, so no encoding
produces that shape. The `ripWf` field makes it unrepresentable. -/

/-- RED ARM: the unencodable shape does NOT elaborate (with a base and an index, with an index alone, with a base alone). -/
example : True := by
  fail_if_success (have _ : Ea := { ripRel := true, base := some .rdx, index := some .rcx, scale := .s8, disp := 0x2000 })
  fail_if_success (have _ : Ea := { ripRel := true, index := some .rcx, scale := .s8, disp := 0x2000 })
  fail_if_success (have _ : Ea := { ripRel := true, base := some .rdx, disp := 0x2000 })
  trivial

/-- CONTROL: the encodable shapes still elaborate — a bare RIP-relative `Ea`, and a base+index one built from variables. -/
example (b i : GPR) : True := by
  have _ : Ea := { ripRel := true, disp := 0x2000 }
  have _ : Ea := { base := some b, index := some i, scale := .s8, disp := 0x2000 }
  trivial

/-- The default `Ea` is the old derived one: not RIP-relative, no base, no index (the hand `Inhabited`). -/
example : (default : Ea).ripRel = false ∧ (default : Ea).base = none ∧ (default : Ea).index = none := ⟨rfl, rfl, rfl⟩

/-- And the invariant is USABLE: on every RIP-relative `Ea` the offset is RIP+disp because there is nothing else. -/
theorem riprel_offset (e : Ea) (h : e.ripRel = true) (s : Cpu) (nr : BitVec 64) :
    e.offset s nr = nr + e.disp ∧ e.base = none ∧ e.index = none :=
  ⟨by simp [Ea.offset, h], e.ripWf h⟩

end Tests
