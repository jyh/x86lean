/-
# X86.Program — the PROGRAM-INDEXED execution relation, and the proof interface over it

**Council 2026-09-10, ruling ⑧, the Captain's words:** *"a semantics sufficient
for proving safety properties (at least)"* — *"the proof interface that makes a
twenty-instruction routine provable in tens of lines, not thousands."*

## ⛔⛔ WHY THIS FILE EXISTS: `run` COULD NOT EXPRESS A LOOP, AND SAID SO IN NO WAY

`X86.run` is `List.foldl step` over a list of decoded instructions.  The branch
forms are modelled correctly — `jcc` evaluates its condition and calls
`setRipChecked` — but the DRIVER never reads `rip` back, so it takes the next
list element regardless.  Measured at the object 2026-09-10, on the three
instructions `mov ecx,3` / `L: dec ecx` / `jne L`:

```
  ecx after run [mov, dec, jne]   = 2      (0 if the loop had run; 2 is ONE pass)
  rip after the same             = 0x1005  (= L: the branch WAS taken)
  ms.isSome                      = false   (the model did NOT stop)
```

⇒ 🔑 ***THE BRANCH IS TAKEN IN THE SEMANTICS AND IGNORED BY THE DRIVER, AND THE
RESULT IS A WELL-FORMED `Cpu` WITH `ms = none`.*** It does not fault, refuse, or
flag; it returns the straight-line answer, which is a perfectly good answer to a
question nobody asked.  That is the shape this campaign has recorded repeatedly
under [[a tool has no concept of "not applicable"]]: an instrument that ANSWERS
where it should REFUSE.

⚠️ **`run` IS NOT THEREBY WRONG AND IS NOT REPLACED.** It is the shape the
differential harness drives (one decoded instruction, or a short straight-line
list, against ACL2 x86isa) and it is correct for that.  What it is not is an
execution relation over a PROGRAM, and no safety property of a routine with a
taken branch can even be STATED through it.  Both files stay.

## THE DESIGN DECISION THIS FILE RECORDS (docs/P2-PROOF-INTERFACE.md, D190)

The council named two design questions as this seat's first.  On (a) —
*a logic over labelled basic blocks, or an inductive invariant over the
reachable-state relation* — the measured answer is that **they are the same
theorem seen from two sides, and the fork is not between them but over WHO PAYS
THE INDUCTION.**  `runP_invariant` below does the reachability induction ONCE,
in four lines, for every program and every property.  `atLabels` is then a
DEFINITIONAL abbreviation — `I s.rip s` — that makes the user's obligation
per-label without introducing a second logic, a VC generator, or a soundness
gap.  A labelled-block logic built as its own layer would need its own soundness
theorem against exactly this relation; building the relation first makes that
theorem `rfl`.

⛔ **THE COST IS NAMED, NOT HIDDEN:** this gives no procedure-modular frame rule.
A routine that CALLS another routine must, today, be reasoned about as one
program.  That is the right bill for five leaf routines and the wrong one for a
call graph; see the doc's "what this defers".

LANE. Personal lane, public sources only.  No mathlib (D1); Lean core only.
-/
import X86.Theorems

namespace X86

/-! ## The program

⚠️ **THE REPRESENTATION MIRRORS `Mem` ON PURPOSE, AND FOR THE SAME REASON.**
`X86.Mem` is a TOTAL function in the semantics with a finite association list as
its representation, because the differential harness has to enumerate it.  A
program has the same two needs — a total `at?` for the theorems, an enumerable
list for any future harness that ships one — so it gets the same shape and the
same seam.  A later swap to a tree or an array leaves every proof below
untouched. -/
structure Program where
  /-- The instruction at each address it defines, most-recent-first. -/
  code : List (BitVec 64 × Instr) := []
  deriving Repr, Inhabited

namespace Program

/-- The instruction at `a`, if this program defines one. -/
def at? (p : Program) (a : BitVec 64) : Option Instr :=
  (p.code.find? (fun q => q.1 == a)).map (·.2)

/-- Does the program define an instruction at `a`? -/
def Defined (p : Program) (a : BitVec 64) : Prop := (p.at? a).isSome = true

@[simp] theorem at?_empty (a : BitVec 64) : (({} : Program)).at? a = none := rfl

end Program

/-! ## The program-indexed small step

The one difference from `X86.step`: the instruction is FETCHED AT `rip` rather
than handed in.  Everything else — the stopped check, the semantics, the flags,
the oracle draws — is `step` unchanged.  This is deliberately a thin wrapper and
not a second semantics: a second semantics would need a theorem saying the two
agree, and the theorem would be the only thing keeping them honest. -/

/-- One step of `p` from `s`: fetch at `rip`, then `step`.

**Running off the code STOPS the model** (`MsErr.outsideProgram`), which is how a
routine returns here.  Because `step_stopped` pins a stopped state, "the routine
has finished" is stable under more fuel — the property that makes a fuel-indexed
run usable for a proof about a routine whose length you do not want to count. -/
def stepP (p : Program) (s : Cpu) : Cpu :=
  if s.stopped then s else
  match p.at? s.rip with
  | some i => step i s
  | none => s.halt (.outsideProgram "no instruction at RIP")

/-- Run `n` steps of `p`.  Fuel, not a partial function: the model is total and
stays total, and a `Nat` bound is what lets the invariant principle below be an
ordinary induction with no well-founded recursion and no termination side
condition. -/
def runP (p : Program) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => runP p n (stepP p s)

@[simp] theorem runP_zero (p : Program) (s : Cpu) : runP p 0 s = s := rfl

@[simp] theorem runP_succ (p : Program) (n : Nat) (s : Cpu) :
    runP p (n + 1) s = runP p n (stepP p s) := rfl

/-- A stopped model does not move, program or no program.  The `stepP` half of
`step_stopped`, and what makes a finished routine stay finished. -/
@[simp] theorem stepP_stopped (p : Program) (s : Cpu) (h : s.stopped = true) :
    stepP p s = s := by simp [stepP, h]

/-- …and therefore for any amount of fuel. -/
@[simp] theorem runP_stopped (p : Program) (n : Nat) (s : Cpu) (h : s.stopped = true) :
    runP p n s = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [runP, stepP_stopped p s h, ih s h]

/-- ⭐⭐ S1 (desk `PE`, the CRC-32 fire): RUNS COMPOSE.

`docs/P2-PROOF-INTERFACE.md` listed this as the second of its three open items —
*"No `runP_add` (`runP p (m+n) = runP p n ∘ runP p m`), which is what lets a proof be
composed out of per-block runs. Cheap; not yet needed."*  CRC-32 is the routine that
needs it: R1 proves the ENTRY (3 steps), ONE LOOP PASS (7 steps) and the EXIT (2 steps)
as separate block runs and glues them, and without this the glue cannot even be STATED.

⚠️ The argument order is the one a block proof wants — `m` first, then `n` — so it reads
left to right in the same direction the program executes. -/
theorem runP_add (p : Program) (m n : Nat) (s : Cpu) :
    runP p (m + n) s = runP p n (runP p m s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, runP_succ, runP_succ, ih]

/-! ## ⭐⭐⭐ THE INVARIANT PRINCIPLE — the whole proof interface, proved once

This is the "inductive invariant over the reachable-state relation" arm of the
council's design question (a), and it is four lines.  Every proof about every
program in this repository goes through it, so the induction over execution is
paid exactly once, here, rather than once per routine. -/

/-- If `I` survives one program step, it survives any number of them. -/
theorem runP_invariant (p : Program) (I : Cpu → Prop)
    (hstep : ∀ s, I s → I (stepP p s)) :
    ∀ (n : Nat) (s : Cpu), I s → I (runP p n s) := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih _ (hstep s h)

/-- A safety property is an invariant plus an implication: if `I` is preserved
and `I` implies `Good`, then every state the routine can reach is `Good`. -/
theorem runP_safe (p : Program) (I Good : Cpu → Prop)
    (hstep : ∀ s, I s → I (stepP p s)) (himp : ∀ s, I s → Good s)
    (n : Nat) (s : Cpu) (h0 : I s) : Good (runP p n s) :=
  himp _ (runP_invariant p I hstep n s h0)

/-! ## ⭐⭐⭐ THE FRAME TIER — an invariant with NO control-flow reasoning at all

⭐ **THE MEASUREMENT THAT PUT THIS TIER HERE.** The first proof written against
`runP_invariant` alone got stuck in the obvious place: to know what
`p.at? s.rip` returns you must know `s.rip`, so even *"this routine writes no
memory"* — a property with nothing whatever to do with control flow — was
dragging in a case analysis over every label.

⇒ 🔑 ***A PROPERTY PRESERVED BY EVERY INSTRUCTION OF A PROGRAM IS AN INVARIANT
OF THAT PROGRAM, AND KNOWING WHICH INSTRUCTION IS NEXT IS IRRELEVANT TO IT.***
That is most of what "safety" means for a leaf routine — a frame claim: this
register is untouched, this memory region is untouched, the model never stops.
This tier discharges those with **no labels, no invariant per program point, and
no reasoning about branches**, which is where the "tens of lines, not thousands"
target is actually won.

⚠️ **IT IS STRICTLY WEAKER AND THAT IS THE TRADE.** It cannot prove anything
that depends on WHERE you are — "rdi is inside the buffer" is true at the loop
head and false nowhere else expressible without the label. Those go to
`runP_labels` below. **Two tiers, and the user picks by whether the property
mentions the program counter.** -/

/-- An instruction fetched from `p` is one of `p`'s instructions. -/
theorem Program.at?_mem {p : Program} {a : BitVec 64} {i : Instr}
    (h : p.at? a = some i) : ∃ b, (b, i) ∈ p.code := by
  unfold Program.at? at h
  cases hf : p.code.find? (fun q => q.1 == a) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some q =>
      rw [hf] at h
      simp only [Option.map_some] at h
      obtain ⟨b, j⟩ := q
      cases h
      exact ⟨b, List.mem_of_find?_eq_some hf⟩

/-- ⭐ THE FRAME-TIER PRINCIPLE: a property preserved by every instruction the
program contains, and by halting, is preserved by the whole run — with no
reference to `rip` anywhere in the obligation. -/
theorem runP_invariant_instrs (p : Program) (I : Cpu → Prop)
    (hhalt : ∀ s e, I s → I (s.halt e))
    (hinstr : ∀ b i s, (b, i) ∈ p.code → I s → I (step i s)) :
    ∀ (n : Nat) (s : Cpu), I s → I (runP p n s) := by
  refine runP_invariant p I (fun s hs => ?_)
  unfold stepP
  split
  · exact hs
  · cases hf : p.at? s.rip with
    | none => simpa [hf] using hhalt s _ hs
    | some i =>
        obtain ⟨b, hb⟩ := Program.at?_mem hf
        simpa [hf] using hinstr b i s hb hs

/-! ## ⭐⭐ THE LABELLED-BLOCK INTERFACE — arm (a)'s other side, as an abbreviation

`atLabels I` is `fun s => I s.rip s`: an assertion attached to each ADDRESS,
which is what a label IS in a machine-code program.  ⛔ **IT IS A DEFINITION AND
NOT A NEW LOGIC**, so `runP_labels` below is `runP_invariant` applied — the two
arms of design question (a) are related by `rfl`, and there is no soundness
theorem to owe because there is no second system.

**How the user writes an invariant.** For a routine with labels `L0 L1 L2`,
`I a s` is a `match a with | L0 => … | L1 => … | _ => True`-shaped function.
The `_ => True` arm is what makes the obligation FINITE: every address outside
the routine carries the trivial assertion, so the VC there is discharged by
`trivial` and the user writes one case per label, not one per address. -/

/-- An address-indexed assertion, read at the current `rip`. -/
def atLabels (I : BitVec 64 → Cpu → Prop) (s : Cpu) : Prop := I s.rip s

/-- The labelled-block principle.  Note the proof: the labelled form IS the
invariant form, so this is application and not translation. -/
theorem runP_labels (p : Program) (I : BitVec 64 → Cpu → Prop)
    (hstep : ∀ s, I s.rip s → I (stepP p s).rip (stepP p s)) :
    ∀ (n : Nat) (s : Cpu), I s.rip s → I (runP p n s).rip (runP p n s) :=
  runP_invariant p (atLabels I) hstep

/-! ## ⛔⛔ THE MEMORY FRAME LEMMAS THE FRAME PACK DOES NOT CARRY

**FOUND BY WRITING THE PROOF, NOT BY READING THE LIBRARY.** The first safety
theorem attempted against this interface — *"this routine never writes memory"*,
about a three-instruction countdown loop — could not be finished, because none
of its three forms has a `.mem` frame lemma.

**MEASURED at the object 2026-09-10:**
```
  step_ effect theorems in X86/Theorems.lean ....  92 forms
  carrying a `.flags` frame lemma ...............  17
  carrying a `.mem`   frame lemma ...............  17   ← and NOT these three
```
⇒ 🔑 ***THE FRAME PACK WAS BUILT FOR THE DIFFERENTIAL HARNESS, AND IT FRAMES
WHAT THE COMPARATOR WATCHES.*** Flags and the oracle cursor are what a
differential run can disagree about, so those are the frames that got written.
A MEMORY-SAFETY proof needs the frame nobody had needed yet. The pack is not
wrong; it is complete for the question it was built for, and this is a different
question. **No blame and no rewrite — 75 forms are simply unstated.**

⚠️ **THESE THREE ARE HERE AND NOT IN `X86/Theorems.lean` DELIBERATELY.** That
module is the kernel-cost barrier (plan v1 §3.7) and carries per-declaration
ceilings; three lemmas added to the P2 interface cost nothing there, and the
question of whether all 75 belong in the pack is a sizing decision for the five
problems, not a thing to answer by reflex. **Filed, with its number, rather than
churned.** -/

theorem step_mov_reg_imm_mem (sz : Size) (r : GPR) (v : Val) {s : Cpu} {len : Nat}
    (h : Live s) : (step ⟨.mov sz (.reg r) (.imm v), len⟩ s).mem = s.mem := by
  rw [step_mov_reg_imm sz r v h]

theorem step_dec_reg_mem (sz : Size) (r : GPR) {s : Cpu} {len : Nat} (h : Live s) :
    (step ⟨.un .dec sz (.reg r), len⟩ s).mem = s.mem := by
  rw [step_dec_reg sz r h]

/-- ⭐ NOTE WHAT THIS ONE DOES **NOT** ASSUME: `step_jcc` carries a canonicality
hypothesis, because the equation for the branch depends on whether the target is
canonical.  The MEMORY frame does not — a non-canonical target halts the model,
and halting leaves memory alone — so this lemma is stated with no side
condition at all and is usable at a branch whose target the caller has not
characterised. **A frame is often provable under weaker hypotheses than the
equation it comes from, and taking the equation's hypotheses by habit would
have put a canonicality obligation into every memory-safety proof in the
campaign.** -/
theorem step_jcc_mem (c : Cc) (d : Val) {s : Cpu} {len : Nat} (h : Live s) :
    (step ⟨.jcc c d, len⟩ s).mem = s.mem := by
  simp only [step, h, Cpu.setRipChecked, Cpu.setRip, Cpu.halt, Cpu.stopped,
    Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- ⛔ THE LOAD'S MEMORY FRAME. A load writes no memory, and like `step_jcc_mem` this
needs no side condition beyond liveness — the effective address is irrelevant to the
frame, however wild it is. **That is the read-safety gap in one lemma: this model records
WHAT WAS READ nowhere, so a load is indistinguishable from a no-op to any single-run
memory invariant.** -/
theorem step_mov_reg_mem_mem (sz : Size) (r : GPR) (ea : Ea) {s : Cpu} {len : Nat}
    (h : Live s) (hl : ea.lock = false) :
    (step ⟨.mov sz (.reg r) (.mem ea), len⟩ s).mem = s.mem := by
  rw [step_mov_reg_mem sz r ea h hl]

/-- The increment's memory frame — the sibling of `step_dec_reg_mem`, which shipped
without it because the first routine that needed a frame used `dec` and not `inc`. -/
theorem step_inc_reg_mem (sz : Size) (r : GPR) {s : Cpu} {len : Nat} (h : Live s) :
    (step ⟨.un .inc sz (.reg r), len⟩ s).mem = s.mem := by
  rw [step_inc_reg sz r h]

/-! ## ⭐⭐ MEMORY SAFETY BY REGIONS — the council's design question (b)

The council asked: explicit region invariants, or separation logic.  **The model
decides it, not taste.** `X86.Mem.read` is TOTAL — every one of the 2^64
addresses is defined, with an implicit zero background — and that is a recorded,
argued design decision (the differential harness must enumerate a memory to ship
it to ACL2 x86isa).  Separation logic's `P * Q` means *the heap SPLITS into two
disjoint parts*, and **a total memory has nothing to split**: doing separation
logic here means first adding a footprint or permission structure to `Cpu.mem`,
which changes the type that **52 of this library's 298 theorems** (at 2026-09-10) state
something about, and every load/store arm of `step`.

⇒ **Regions cost nothing new and reuse what is already proven.** `Mem.span` is
already "the addresses this access touches", and `Mem.readN_congr` is already
the frame lemma — *a read of `n` bytes is determined by the bytes in its own
span*.  What is missing is only the vocabulary below.

⛔ **WHAT THIS DEFERS, SAID NOW RATHER THAN DISCOVERED LATER:** regions give no
FRAME RULE, so a proof does not automatically forget the memory it does not
touch — the user carries `AgreeOutside` explicitly.  For five leaf routines that
is a small, honest cost.  At a call graph it is the wrong bill, and that is the
condition under which this decision should be reopened, stated as a condition
rather than as a worry. -/

/-- The addresses `[base, base + len)`, as a predicate. -/
def Region (base : BitVec 64) (len : Nat) (a : BitVec 64) : Prop :=
  ∃ i, i < len ∧ a = base + BitVec.ofNat 64 i

/-- Two memories that agree everywhere OUTSIDE `R`.  This is the frame
assertion: "the routine wrote only inside `R`". -/
def AgreeOutside (R : BitVec 64 → Prop) (m m' : Mem) : Prop :=
  ∀ a, ¬ R a → m.read a = m'.read a

/-- `AgreeOutside` is reflexive — a step that writes nothing frames trivially. -/
@[simp] theorem agreeOutside_rfl (R : BitVec 64 → Prop) (m : Mem) :
    AgreeOutside R m m := fun _ _ => rfl

/-- …and transitive, which is what makes it compose along a run. -/
theorem agreeOutside_trans {R : BitVec 64 → Prop} {m₁ m₂ m₃ : Mem}
    (h₁ : AgreeOutside R m₁ m₂) (h₂ : AgreeOutside R m₂ m₃) :
    AgreeOutside R m₁ m₃ := fun a ha => (h₁ a ha).trans (h₂ a ha)

/-- ⭐ THE COMPOSITION RULE THE FIVE PROBLEMS NEED: if a routine wrote only
inside `R`, then anything a DISJOINT region `R'` holds is unchanged — so a
caller's buffer survives a callee's scribbling, provided the two are disjoint.
This is what separation logic's frame rule buys, stated for two named regions
instead of for an arbitrary heap split. -/
theorem read_of_agreeOutside_disjoint {R R' : BitVec 64 → Prop} {m m' : Mem}
    (hfr : AgreeOutside R m m') (hdisj : ∀ a, R' a → ¬ R a)
    (a : BitVec 64) (ha : R' a) : m.read a = m'.read a :=
  hfr a (hdisj a ha)

/-- The same, lifted to a multi-byte read: a whole `sz`-wide operand inside a
disjoint region reads unchanged.  Proved through `Mem.readN_congr`, the frame
lemma the memory model already carried. -/
theorem readSize_of_agreeOutside_disjoint {R R' : BitVec 64 → Prop} {m m' : Mem}
    (hfr : AgreeOutside R m m') (hdisj : ∀ a, R' a → ¬ R a)
    (sz : Size) (a : BitVec 64)
    (hin : ∀ i, i < sz.bytes → R' (a + BitVec.ofNat 64 i)) :
    m.readSize sz a = m'.readSize sz a :=
  Mem.readN_congr m m' a sz.bytes
    (fun i hi => hfr _ (hdisj _ (hin i hi)))

/-! ## ⭐⭐⭐ THE VOCABULARY PROBLEM 2 NEEDS, AND DID NOT FIND HERE EITHER — AND THE PATTERN

`read_of_agreeOutside_disjoint` and `readSize_of_agreeOutside_disjoint` above both take
disjointness **as a hypothesis** (`hdisj : ∀ a, R' a → ¬ R a`). Nothing in this file
DERIVES that hypothesis for two concrete regions, and a `memcpy` cannot be stated without
it: its whole safety claim is that the source buffer survives writes to the destination.

⇒ 🔑 ***THE LIBRARY SHIPPED THE ELIMINATION RULES AND NOT THE INTRODUCTION RULE — FOR THE
SECOND TIME.*** Problem 1 found `agreeOutside_write` missing (how a store ESTABLISHES the
frame) while the frame's consumers were all present; problem 2 finds the same shape one
level up. **A vocabulary written by asking "what will the proof USE?" captures eliminations.
What the proof must first ESTABLISH is the half that goes missing**, and it goes missing
silently, because every lemma that consumes it type-checks perfectly without it. -/

/-- ⭐ DISJOINTNESS, DERIVED: two regions are disjoint when the first ENDS at or before the
second BEGINS, and neither wraps. This is the introduction rule the two lemmas above consume.

⚠️ **THE NO-WRAP HYPOTHESES ARE LOAD-BEARING, NOT DECORATION** — `region_wrap_defeats_order`
below is a kernel-checked witness that dropping `hw2` makes this statement FALSE. `Region`
is built on `BitVec 64` addition, which WRAPS, so "ends before it begins" is not an ordering
fact about addresses until wraparound is excluded. -/
theorem region_disjoint_of_le {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (hw1 : b1.toNat + n1 ≤ 2^64) (hw2 : b2.toNat + n2 ≤ 2^64)
    (h : b1.toNat + n1 ≤ b2.toNat) :
    ∀ a, Region b2 n2 a → ¬ Region b1 n1 a := by
  rintro a ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
  have e2 : (b2 + BitVec.ofNat 64 i).toNat = b2.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have e1 : (b1 + BitVec.ofNat 64 j).toNat = b1.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have := congrArg BitVec.toNat hji
  rw [e2, e1] at this
  omega

/-- The same fact in the orientation `AgreeOutside`'s consumers usually want: the region
written to is the SECOND one. -/
theorem region_disjoint_of_le' {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (hw1 : b1.toNat + n1 ≤ 2^64) (hw2 : b2.toNat + n2 ≤ 2^64)
    (h : b1.toNat + n1 ≤ b2.toNat) :
    ∀ a, Region b1 n1 a → ¬ Region b2 n2 a :=
  fun a ha hb => region_disjoint_of_le hw1 hw2 h a hb ha

/-- ⛔ **THE NECESSITY WITNESS.** With `b1 = 0` (4 bytes) and `b2 = 2^64 - 2` (4 bytes) the
ORDERING hypothesis holds — `b1.toNat + 4 = 4 ≤ b2.toNat` — and the regions nevertheless
SHARE address 0, because `b2`'s region wraps. So `region_disjoint_of_le` without `hw2` would
be false, and this is the counterexample that says so rather than a comment claiming it. -/
theorem region_wrap_defeats_order :
    Region (BitVec.ofNat 64 (2^64 - 2)) 4 (0 : BitVec 64)
    ∧ Region (0 : BitVec 64) 4 (0 : BitVec 64) :=
  ⟨⟨2, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩

/-! ## ⭐⭐⭐ THE GUARD BRIDGE — SIXTH INSTANCE, AND THE ONE WITH THE WIDEST REACH

A guarded routine's whole safety argument is *"the store is in range BECAUSE the check passed"*, and
that step needs a lemma connecting a CONDITION CODE to the ARITHMETIC FACT it encodes. The library
had both ends and **not the bridge**: `step_cmp_reg_reg` says what `cmp` does to the flags, `Cc.eval`
says which flag a condition reads, and **nothing related `Cc.eval c (Flags.sub …)` to a comparison
of the operands.** Measured: zero matches for a lemma of that shape.

⇒ **Sixth instance of the same pattern, and the widest** — `agreeOutside_write`,
`region_disjoint_of_le`, the load/`inc` frame lemmas, the half-line, the n-byte write, now this.
**Guards are ubiquitous**, so this one is not specific to problem 4: any routine with a bounds check
needs it. ⚠️ Written for the UNSIGNED pair only (`.b`/`.ae`), which is what a bounds check uses; the
signed conditions rest on `sf`/`of` and are a different lemma, deliberately not invented here. -/

/-- After `cmp a b`, the BELOW condition is exactly the unsigned comparison. -/
@[simp] theorem cc_b_of_sub (sz : Size) (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub sz a b f) = decide (Value.uval sz a < Value.uval sz b) := rfl

/-- …and ABOVE-OR-EQUAL is its negation, stated as the `≤` a caller actually wants. -/
@[simp] theorem cc_ae_of_sub (sz : Size) (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub sz a b f) = decide (Value.uval sz b ≤ Value.uval sz a) := by
  show (!(Flags.subCF sz a b)) = _
  unfold Flags.subCF
  cases h : decide (Value.uval sz a < Value.uval sz b) <;>
    simp_all <;> omega

/-- ⚠️ **THE DIRECTION, PINNED CONCRETELY.** Both lemmas above are definitional, so they cannot be
vacuous — but they CAN be stated with the comparison backwards and still typecheck, because the
model would simply be reflected wrongly into my own words. This fixes which way round it goes:
`cmp 3, 5` sets BELOW (3 < 5) and clears ABOVE-OR-EQUAL. -/
theorem cc_direction_pinned (f : Flags) :
    Cc.eval .b (Flags.sub .q 3 5 f) = true ∧ Cc.eval .ae (Flags.sub .q 3 5 f) = false := by
  rw [cc_b_of_sub, cc_ae_of_sub]
  exact ⟨by decide, by decide⟩

/-! ## ⭐⭐⭐ THE ZF BRIDGE — S1 (desk `PE`), AND IT IS THE SEVENTH INSTANCE

`cc_b_of_sub`/`cc_ae_of_sub` above are the UNSIGNED pair, and their own docstring says so
deliberately: *"the signed conditions rest on `sf`/`of` and are a different lemma, deliberately
not invented here."*  CRC-32 is the routine that needs the OTHER one, and it needs it TWICE —
the loop turns on ZF at both ends, once through the LOGICAL group (`test`/`and`) and once
through the COUNTER (`dec`).  Neither bridge existed: `Flags.logic` and `Flags.dec` say what
the flags become, `Cc.eval` says which flag a condition reads, and nothing joined them.

⚠️ **SEVENTH INSTANCE** of the pattern this file already records six times — `agreeOutside_write`,
`region_disjoint_of_le`, the load/`inc` frame lemmas, the half-line, the n-byte write, the guard
bridge. ⇒ A LIBRARY GROWN ONE PROOF AT A TIME CONTAINS EXACTLY WHAT THE LAST PROOF NEEDED. -/

/-- After any LOGICAL instruction (`and`/`or`/`xor`/`test`), EQUAL is exactly "the result is zero".
`Flags.logic` forces CF and OF to `false` and leaves AF to the caller's undefined-bit oracle, but
ZF comes from `fromResult`, so the condition is a statement about the RESULT alone. -/
@[simp] theorem cc_e_of_logic (sz : Size) (res : Val) (afUndef : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic sz res afUndef f) = Value.isZero sz res := rfl

/-- …and after `dec a`, NOT-EQUAL is exactly "a − 1 is not zero" — the loop-counter guard, which
is the form `jne` at the bottom of a counted loop actually reads. -/
@[simp] theorem cc_ne_of_dec (sz : Size) (a : Val) (f : Flags) :
    Cc.eval .ne (Flags.dec sz a f) = !Value.isZero sz (Flags.subResult sz a 1) := rfl

/-- ⚠️ **THE DIRECTION, PINNED CONCRETELY**, for exactly the reason `cc_direction_pinned` exists:
both lemmas above are DEFINITIONAL, so they cannot be vacuous — and they would typecheck just as
well stated with the sense INVERTED, because the model would simply be reflected wrongly into my
own words.  A `rfl` proof cannot catch that; only a concrete instance can.
`and`-ing to 0 SETS equal, a non-zero result CLEARS it; `dec 1` reaches zero and CLEARS not-equal,
`dec 5` does not and SETS it. -/
theorem cc_zf_direction_pinned (f : Flags) :
    Cc.eval .e (Flags.logic .q 0 false f) = true
    ∧ Cc.eval .e (Flags.logic .q 7 false f) = false
    ∧ Cc.eval .ne (Flags.dec .q 1 f) = false
    ∧ Cc.eval .ne (Flags.dec .q 5 f) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- ⭐ AND THE TWO `isZero` LEMMAS THE BRIDGES HAND THEIR CALLER.  `Value.isZero` is a bare `def`
(`X86/Value.lean:133`) with no lemmas at all, so a proof that reaches one of the bridges above
lands on a `Bool` and has to unfold a model definition to go anywhere.  These are the two
directions a guard actually uses. -/
theorem isZero_iff (sz : Size) (v : Val) :
    Value.isZero sz v = true ↔ Value.trunc sz v = 0 := by
  simp [Value.isZero]

theorem not_isZero_iff (sz : Size) (v : Val) :
    Value.isZero sz v = false ↔ Value.trunc sz v ≠ 0 := by
  simp [Value.isZero]

/-- ⭐⭐ S1 (desk `PE`): THE BYTE-INDEX BOUND — the INTRODUCTION rule the table-read lemma needs.

The CRC-32 table walk indexes a 256-entry table with the low byte of the running value
(`movzbl` after `xor cl, al`), and the table-read lemma's side condition is `i < 256`.  v1 §1.6
recorded that nothing in the library could DISCHARGE it: the literal `256` occurred zero times.
Every rule in the model ELIMINATES a bound; this is the one that introduces one.

⚠️ **THE BOUND IS TIGHT AND WAS CHECKED TO BE.** Stated at `< 255` it is FALSE (at `v = 255`) and
the build refuses it — driven, so the `256` is the real supremum and not a comfortable over-estimate
that happens to typecheck. -/
theorem trunc_b_toNat_lt (v : Val) : (Value.trunc .b v).toNat < 256 := by
  have h : (Value.trunc .b v).toNat = v.toNat &&& 255 := by
    simp [Value.trunc, Size.mask]
  rw [h]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- ⭐⭐ S1 (desk `PE`): THE TABLE-READ MEMBERSHIP RULE — the second half of the pair, and the
consumer of the bound above.

CRC-32 reads a 4-byte table entry at `T + 4*i` with `i < 256`, and `readSize_of_agreeOutside_disjoint`
asks for `∀ j < sz.bytes, R′ (a + j)` — that EVERY BYTE of the read lies in the region the caller is
framing against.  This supplies exactly that for a 256-entry table of 32-bit words, so the two
lemmas compose: `trunc_b_toNat_lt` INTRODUCES `i < 256` from the `movzbl`, and this turns it into
the membership the frame rule consumes.

⚠️ **THE LENGTH IS 1024 AND NOT 1023, AND THAT IS DRIVEN, NOT ASSERTED.** The last byte read is
`4*255 + 3 = 1023`, so the region must have length 1024.  Stated at 1023 the lemma is FALSE at
exactly one index and the build refuses it (`omega could not prove the goal`) — an off-by-one here
is the kind that typechecks everywhere except the one place it matters. -/
theorem table_entry_in_region (T : BitVec 64) (i : Nat) (hi : i < 256) (j : Nat) (hj : j < 4) :
    Region T 1024 (T + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
  refine ⟨4 * i + j, by omega, ?_⟩
  rw [BitVec.add_assoc]
  congr 1
  simp [BitVec.ofNat_add]

/-! ## ⭐⭐⭐ THE HALF-LINE, WHICH PROBLEM 5 NEEDS AND `Region` CANNOT BUILD

`Region base len` is a bounded interval and every lemma above is stated for two of them. A
prologue/epilogue's frame claim is not an interval: *"the caller's frame at or above `rsp₀` is
untouched"* is UNBOUNDED on each side of the line.

⇒ **Fourth instance of the same shape** (`agreeOutside_write`, `region_disjoint_of_le`, the load and
`inc` frame lemmas, now this): **a library grown one proof at a time contains exactly what the last
proof needed.** ⚠️ These come from the problem-5 PROBE, not from a proof — **problem 5 is not built**,
and that is stated here rather than left for a reader to assume otherwise. -/

/-- The addresses strictly BELOW `b` — where a push writes. Stated on `toNat` rather than on
`BitVec`'s own `<` so the wraparound obligations stay explicit instead of hiding in the ordering. -/
def Below (b : BitVec 64) (a : BitVec 64) : Prop := a.toNat < b.toNat

/-- ⭐ THE CONTAINMENT RULE A PUSH NEEDS: every byte of an `n`-byte write at `sp` lies below `rsp₀`,
provided the write does not wrap and ends at or before `rsp₀`. The half-line's analogue of
`region_disjoint_of_le`, and what lets `agreeOutside_write` — generic in `R` — discharge a push. -/
theorem below_span {rsp0 sp : BitVec 64} {n : Nat}
    (hw : sp.toNat + n ≤ 2^64) (h : sp.toNat + n ≤ rsp0.toNat) :
    ∀ i, i < n → Below rsp0 (sp + BitVec.ofNat 64 i) := by
  intro i hi
  have e : (sp + BitVec.ofNat 64 i).toNat = sp.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  unfold Below
  omega

/-- ⭐ AND THE DISJOINTNESS A CALLER'S BUFFER NEEDS: a `Region` at or above `rsp₀` is disjoint from
everything written below `rsp₀`, so it survives the callee — the half-line counterpart of
`region_disjoint_of_le`, feeding the same two consumers. -/
theorem region_disjoint_below {rsp0 b : BitVec 64} {len : Nat}
    (hw : b.toNat + len ≤ 2^64) (h : rsp0.toNat ≤ b.toNat) :
    ∀ a, Region b len a → ¬ Below rsp0 a := by
  rintro a ⟨i, hi, rfl⟩
  have e : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  unfold Below
  omega

/-- ⛔ **THE NECESSITY WITNESS, AND IT BITES HARDER HERE THAN FOR `Region`.** A stack near address 0
wraps, and then "ends at or before `rsp₀`" stops being an ordering fact about addresses: at
`sp = 2^64 - 2` a two-byte write reaches address 0, which is below no `rsp₀` of 0 at all. So
`below_span` without `hw` would be false, and this says so instead of a comment claiming it. -/
theorem below_wrap_defeats_order :
    (BitVec.ofNat 64 (2^64 - 2)) + BitVec.ofNat 64 2 = (0 : BitVec 64)
    ∧ ¬ Below 0 (0 : BitVec 64) := by
  refine ⟨by decide, ?_⟩
  unfold Below
  omega

/-! ## ⭐⭐ THE VOCABULARY PROBLEM 1 NEEDED, AND DID NOT FIND HERE

Every lemma below was written while proving `Tests.fill_writes_only_in_buffer` — the
`memset`-style fill, problem 1 of the five — and every one is general.  They are here
rather than in that test because **the second problem will need all seven**, and
discovering them one at a time in each proof is how a "proof interface" turns out to be
a pile of per-proof scaffolding.

⚠️ **`agreeOutside_write` IS THE ONE THAT MATTERS**: it is the whole memory-safety
argument for a store — *a write inside the region preserves the frame* — and the region
vocabulary shipped without it, which is exactly the gap the sizing exercise existed to
find. -/

/-- A write INSIDE the region preserves the frame. -/
theorem agreeOutside_write {R : BitVec 64 → Prop} {m0 m : Mem} (h : AgreeOutside R m0 m)
    {a : BitVec 64} {v : BitVec 8} (hin : R a) : AgreeOutside R m0 (m.write a v) := by
  intro x hx
  have hne : x ≠ a := fun hh => hx (hh ▸ hin)
  rw [Mem.read_write_ne _ _ _ _ hne]
  exact h x hx

@[simp] theorem halt_mem (s : Cpu) (e : MsErr) : (s.halt e).mem = s.mem := by
  unfold Cpu.halt; split <;> rfl

@[simp] theorem halt_rip (s : Cpu) (e : MsErr) : (s.halt e).rip = s.rip := by
  unfold Cpu.halt; split <;> rfl

@[simp] theorem halt_regs (s : Cpu) (e : MsErr) : (s.halt e).regs = s.regs := by
  unfold Cpu.halt; split <;> rfl

@[simp] theorem halt_flags (s : Cpu) (e : MsErr) : (s.halt e).flags = s.flags := by
  unfold Cpu.halt; split <;> rfl

theorem ofNat_succ_64 (k : Nat) :
    BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

/-- ⭐⭐ THE **n-BYTE** WRITE'S FRAME — the fifth instance of the same gap, and this one was
PREDICTED before it was found.

`agreeOutside_write` covers a ONE-byte store, because `fill` and `memcpy` both store `.b`. A `push`
writes **eight**. So the frame pack carried the single-byte rule and not the general one, exactly as
it carried the elimination rules and not the introduction rule, and the interval rules and not the
half-line ones.
⇒ 🔑 ***A LIBRARY GROWN ONE PROOF AT A TIME CONTAINS EXACTLY WHAT THE LAST PROOF NEEDED*** — stated
three times before this and now used as a PREDICTION: I looked for the multi-byte rule before
needing it, and it was absent. -/
theorem agreeOutside_writeN {R : BitVec 64 → Prop} {m0 : Mem} :
    ∀ (n : Nat) (a : BitVec 64) (v : Val) (m : Mem), AgreeOutside R m0 m →
      (∀ i, i < n → R (a + BitVec.ofNat 64 i)) → AgreeOutside R m0 (m.writeN a v n)
  | 0, _, _, _, h, _ => h
  | n + 1, a, v, m, h, hin => by
      rw [Mem.writeN]
      refine agreeOutside_writeN n (a + 1) (v >>> 8) _ (agreeOutside_write h ?_) ?_
      · simpa using hin 0 (Nat.succ_pos n)
      · intro i hi
        have key : a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i := by
          rw [ofNat_succ_64]; bv_omega
        rw [← key]
        exact hin (i + 1) (by omega)

/-- The same, for a whole `sz`-wide operand — the form a `push` actually presents. -/
theorem agreeOutside_writeSize {R : BitVec 64 → Prop} {m0 m : Mem} (h : AgreeOutside R m0 m)
    (sz : Size) (a : BitVec 64) (v : Val)
    (hin : ∀ i, i < sz.bytes → R (a + BitVec.ofNat 64 i)) :
    AgreeOutside R m0 (m.writeSize sz a v) :=
  agreeOutside_writeN sz.bytes a v m h hin


theorem live_of_not_stopped {s : Cpu} (h : ¬ s.stopped = true) : Live s := by
  unfold Cpu.stopped at h
  cases hm : s.ms with
  | none => exact hm
  | some e => rw [hm] at h; simp at h

/-! ## ⭐⭐⭐ THE LABEL-DISPATCH COMBINATORS — built because problem 1 MEASURED their absence

Problem 1's first proof was **152 lines, 64 of them (42%) label-dispatch boilerplate**: the same
twenty lines five times, deriving *"at this `rip` the instruction is X"* and reducing the
invariant to this label's arm. **The number was measured, then these three were written, then
the proof was re-run: 152 → 88 — exactly the 64 predicted.**

⇒ 🔑 ***THE PREDICTION WAS PRE-REGISTERED AND CONFIRMED TO THE LINE***, including its warning
that removing the dispatch **still leaves 88** — so the win could not be read as reaching the
target. `Tests/Program.lean` carries what 88 does and does not buy.

⚠️ **`atTable` DOES MOST OF THE WORK.** An invariant written as a nested `if`-chain over
addresses needs a `show (0x1007 = 0x1000) = False from by decide` at every label at every use
site; written as a TABLE it reduces at a concrete label **by `rfl`**. Same information — the
difference is whether the reduction is free. -/

/-- Dispatch: at a defined address, `stepP` is `step` of the instruction there. -/
theorem stepP_at {p : Program} {s : Cpu} {i : Instr}
    (hst : ¬ s.stopped = true) (h : p.at? s.rip = some i) : stepP p s = step i s := by
  simp [stepP, hst, h]

/-- Dispatch: off the program, `stepP` halts. -/
theorem stepP_off {p : Program} {s : Cpu}
    (hst : ¬ s.stopped = true) (h : p.at? s.rip = none) :
    stepP p s = s.halt (.outsideProgram "no instruction at RIP") := by
  simp [stepP, hst, h]

/-- ⭐ THE INVARIANT AS A TABLE rather than an `if`-chain: a per-label assertion with
`True` off the table.  At a CONCRETE label this reduces by `rfl`, where an `if`-chain
needed a `show (0x1007 = 0x1000) = False from by decide` per label per use site. -/
def atTable (tbl : List (BitVec 64 × (Cpu → Prop))) (a : BitVec 64) (s : Cpu) : Prop :=
  match tbl.find? (fun q => q.1 == a) with
  | some q => q.2 s
  | none => True

/-! ## ⭐⭐⭐ `runP_code` — THE DISPATCH DONE ONCE, AND THE THIRD POINT ON A MEASURED CURVE

Problem 1's preservation proof has now been written three ways, and the per-label cost is the
number that matters, because **the cost is linear in labels**:
```
  naive (if-chain invariant, by_cases per label) ....  152 lines   ≈ 25 / label
  + stepP_at / stepP_off / atTable ..................   88         ≈ 12 / label
  + runP_code (this) ................................   67         ≈  9.6 / label
```
⇒ 🔑 ***LEMMA ENGINEERING IS ASYMPTOTING NEAR ~9-10 LINES PER LABEL***, and the prediction that
*"a second round would move it less"* was written before this round and held: the constant fell
13 then 2.4.

⛔ **THAT SETTLES THE COMMISSION'S FEASIBILITY QUESTION.** The Captain's target is a
TWENTY-instruction routine in "tens of lines". At 9.6/label that is **~211 lines**, and reaching
"tens" needs ~2-3 per label. **No lemma library gets there from here — it needs a tactic or a VC
generator.** Named on evidence rather than on taste.

**What `runP_code` removes, versus what the user still writes.** Gone entirely: the `by_cases` on
`rip`, the `at? L = some i` derivation, the `stepP` unfolding, and **the whole off-program case**.
What remains is one `rcases` over the code list — which substitutes each address and instruction
concretely — and then, per label, the effect theorem and the invariant arm. **That residue is the
real content, and it is why the curve is flattening.** -/

/-- The instruction fetched at `a` sits AT `a` in the code list. -/
theorem at?_mem_at {p : Program} {a : BitVec 64} {i : Instr}
    (h : p.at? a = some i) : (a, i) ∈ p.code := by
  unfold Program.at? at h
  cases hf : p.code.find? (fun q => q.1 == a) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some q =>
      rw [hf] at h
      simp only [Option.map_some] at h
      have hq : (q.1 == a) = true := List.find?_some (p := fun r : BitVec 64 × Instr => r.1 == a) hf
      have : q.1 = a := by simpa using hq
      obtain ⟨b, j⟩ := q
      cases h
      simp only at this
      cases this
      exact List.mem_of_find?_eq_some hf

/-- Transport a table assertion to another state, entry by entry.  The per-entry
obligation is what makes this sound: a general `q.2 s → q.2 t` is false, and for a
CONCRETE table each entry is discharged by `id` whenever it reads only fields the two
states share. -/
theorem atTable_of_congr {tbl : List (BitVec 64 × (Cpu → Prop))} {a : BitVec 64} {s t : Cpu}
    (hs : ∀ q ∈ tbl, q.2 s → q.2 t) (h : atTable tbl a s) : atTable tbl a t := by
  unfold atTable at h ⊢
  cases hf : tbl.find? (fun q => q.1 == a) with
  | none => trivial
  | some q =>
      rw [hf] at h
      exact hs q (List.mem_of_find?_eq_some hf) h

/-- ⭐ THE PER-INSTRUCTION REGISTER/FLAG UNFOLDING, PACKAGED ONCE (round 4, 2026-09-10).

Every arithmetic instruction's invariant arm re-derives the same six-way unfolding —
`Regs.get_set_same`, the write view, `Cpu.getReg`, the truncation, and the two `if_false`
steps — and differs only in WHICH `Flags.*` lemma and WHICH hypothesis it carries. Those
were spelled out at each site, costing two lines apiece.

⚠️ **IT IS A MACRO, NOT A LEMMA, AND THAT IS THE FINDING.** The repetition is in the
TACTIC SCRIPT, not in the mathematics: there is no proposition here to state, only a
normalisation to re-run. A lemma cannot capture it, which is the same wall the line-count
curve keeps hitting from the other side. -/
syntax "regcalc" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| regcalc [$xs,*]) =>
    `(tactic| simp only [Regs.get_set_same, Value.writeView_q, Cpu.getReg, Value.trunc_q,
        Bool.false_eq_true, if_false, $xs,*])

/-- ⭐⭐⭐ THE DISPATCH, DONE ONCE. To preserve `I` it is enough to preserve it across
each instruction the program CONTAINS, knowing the address it sits at — so the user
never writes a `by_cases` on `rip`, never derives `at? L = some I`, and never handles
the off-program case at all. -/

theorem runP_code (p : Program) (I : BitVec 64 → Cpu → Prop)
    (hhalt : ∀ (s : Cpu) (e : MsErr), Live s → I s.rip s → I s.rip (s.halt e))
    (hstep : ∀ (a : BitVec 64) (i : Instr) (s : Cpu), (a, i) ∈ p.code → s.rip = a →
       Live s → I a s → I (step i s).rip (step i s)) :
    ∀ (n : Nat) (s : Cpu), I s.rip s → I (runP p n s).rip (runP p n s) := by
  refine runP_labels p I (fun s hs => ?_)
  by_cases hst : s.stopped = true
  · rw [stepP_stopped p s hst]; exact hs
  have hl : Live s := by
    unfold Cpu.stopped at hst
    cases hm : s.ms with
    | none => exact hm
    | some e => rw [hm] at hst; simp at hst
  cases hf : p.at? s.rip with
  | none =>
      rw [stepP_off hst hf, halt_rip]
      exact hhalt s _ hl hs
  | some i =>
      rw [stepP_at hst hf]
      exact hstep s.rip i s (at?_mem_at hf) rfl hl hs

/-! ## ⭐⭐⭐ S2/B1 — THE LOADING AND ABI VOCABULARY `crc32_x86_correct` IS STATED OVER

PROPOSAL v1 §3.3 freezes the CRC-32 statement. **Nine of its names existed nowhere in this
repository**, the perturbation lemma stated beside it adds two more (`InImage`, `Hyps`), and its
stack band is built from a constant `K` that §3.3 calls *"a declared constant"* and never declares.
Censused over all 24 tracked `.lean` files — population taken from `git ls-files`, not a glob — on
three axes (literal case-sensitive, case-insensitive, and a definition-site regex over
`def|structure|abbrev|inductive|class`), each with a firing control.

⛔⛔ **THE HAND-OVER SAID SIX OF THEM "NEED NOTHING FROM THE OTHER LANE", AND THAT IS FALSE FOR
THREE OF THE SIX.** Read from the SIGNATURES rather than from the names: `Loaded` and `Separated`
take an `Image` **as a parameter type**, and `SysVCall`'s BODY names `Submission.prog`. A head
building "the six" in the order given meets the wall on the second one.

✅ **AND THE WALL IS NOT WHERE IT LOOKED, WHICH IS WHY THIS SECTION PARAMETERISES RATHER THAN
STUBS.** `Image` is not submission vocabulary at all: the only thing §3.3 ever asks of it is
`∀ p ∈ img.data, m.read p.1 = p.2` — *a list of (address, byte) pairs*, which is a claim about THIS
model's memory and nothing else. What belongs to the other lane is the particular INSTANCE
(`Submission`), never the TYPE. Likewise `SysVCall`'s one submission-shaped clause says only *the
return address is not inside the program*, which is a fact about **a** program.

⇒ 🔑 ***A STUB IS SWAPPED LATER AND EVERY PROOF WRITTEN AGAINST IT CHURNS; A PARAMETER IS PERMANENT
AND IS THE HONEST STATEMENT OF WHAT THE PREDICATE ACTUALLY DEPENDS ON.*** The submission lane
supplies an `Image`, a `Program` and a band size, and nothing in this file moves.

⚠️ **`K` IS A PARAMETER HERE FOR THE SAME REASON, AND THAT IS A REFUSAL TO GUESS.** §3.3 wants a
single declared constant; the size of a stack band is a fact about the ROUTINE being verified, and
this file cannot see one. Fixing a number here would put an unmeasured constant into the statement
every later proof is written against — the expensive direction to be wrong in. -/

/-- A loaded image: the bytes that sit at fixed addresses. **This is x86lean vocabulary, not the
submission's** — it says only which byte is at which address. -/
structure Image where
  data : List (BitVec 64 × BitVec 8)

/-- The image's data bytes at their fixed addresses — region-local by construction. -/
def Loaded (img : Image) (m : Mem) : Prop := ∀ p ∈ img.data, m.read p.1 = p.2

/-- An address the image claims. The perturbation lemma's `¬ InImage a` side condition. -/
def InImage (img : Image) (a : BitVec 64) : Prop := ∃ p ∈ img.data, p.1 = a

/-- `bs` sits at `base` — a claim about THOSE addresses only. -/
def HoldsBytes (m : Mem) (base : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i, (h : i < bs.length) → m.read (base + BitVec.ofNat 64 i) = (bs.get ⟨i, h⟩).toBitVec

/-- The SysV AMD64 callee-saved set (§3.2: `rbx rbp r12-r15`), preserved across the call.
⛔ `rsp` is NOT in this list: it is restored by `ret`, and the statement asserts its value
separately. Folding it in here would make the predicate true of a routine that never returned. -/
def CalleeSaved (s t : Cpu) : Prop :=
  ∀ r ∈ [GPR.rbx, GPR.rbp, GPR.r12, GPR.r13, GPR.r14, GPR.r15],
    t.getReg .q r = s.getReg .q r

/-- The stack BAND a routine may write: `[rsp0 - K, rsp0)`, with `K` supplied by the caller. -/
def StackBand (K : Nat) (rsp0 : BitVec 64) : BitVec 64 → Prop :=
  Region (rsp0 - BitVec.ofNat 64 K) K

/-- The call, over an arbitrary program. `canonical ret` is REQUIRED: without it
`step_ret_refused_frame` halts at the `ret` instruction's own address and the conclusion is
false. `prog.at? ret = none` is the "returns OUTSIDE the routine" clause. -/
def SysVCall (prog : Program) (s : Cpu) (entry buf : BitVec 64) (len : Nat)
    (ret : BitVec 64) : Prop :=
  s.rip = entry
  ∧ s.getReg .q .rdi = buf
  ∧ s.getReg .q .rsi = BitVec.ofNat 64 len
  ∧ s.readMem .q (s.getReg .q .rsp) = ret
  ∧ canonical ret = true
  ∧ prog.at? ret = none

/-! ### The non-vacuity witnesses, beside the definitions in this file's own idiom

⛔ **A PREDICATE THAT IS ALWAYS TRUE WOULD SATISFY EVERY THEOREM STATED OVER IT AND MEAN NOTHING**,
and nothing in a build complains about that. `agreeOutside_rfl` sits beside `AgreeOutside` for the
same reason; these sit beside theirs. The reflexivity lemmas are what a proof USES; the refutation
below it is the half a vocabulary written from "what will the proof need?" leaves out. -/

/-- A routine that changes nothing preserves the callee-saved set. -/
@[simp] theorem calleeSaved_rfl (s : Cpu) : CalleeSaved s s := fun _ _ => rfl

/-- ⭐ ...and `CalleeSaved` is NOT trivially true: clobbering `rbx` REFUTES it. Without this
witness the predicate could be `True` and every theorem above would still hold. -/
theorem calleeSaved_not_trivial : ¬ CalleeSaved (Cpu.setReg {} .q .rbx 1) {} := by
  intro h
  have := h GPR.rbx (by simp)
  simp [Cpu.getReg, Cpu.setReg] at this
  exact absurd this (by decide)

/-- The empty image is loaded in any memory — the base case a loader induction needs. -/
@[simp] theorem loaded_empty (m : Mem) : Loaded ⟨[]⟩ m := fun _ hp => nomatch hp

/-- No address belongs to the empty image. -/
@[simp] theorem inImage_empty (a : BitVec 64) : ¬ InImage ⟨[]⟩ a := fun ⟨_, hp, _⟩ => nomatch hp

/-- The empty byte list is held anywhere — the base case for a buffer induction. -/
@[simp] theorem holdsBytes_nil (m : Mem) (b : BitVec 64) : HoldsBytes m b [] :=
  fun _ h => absurd h (by simp)

/-! ### `Separated` and `Hyps` — the remaining two, and why the THEOREM is not here

§3.3 elides `Separated`'s body (`:= …`, "written in B1"). It names four objects — image data, the
buffer, the band, the return slot — and asks for PAIRWISE disjointness with no wrapping. Four
objects is SIX pairs, and writing them out is the point: an elided conjunction is where a missing
pair hides, and a missing pair is invisible in every proof that does not happen to need it.

⛔ **THE IMAGE IS TREATED POINTWISE, NOT AS A REGION, AND THAT IS FORCED BY ITS TYPE.** `Image.data`
is a LIST of (address, byte) pairs — it need not be contiguous, so `Region` cannot describe it and
`∀ p ∈ img.data, ¬ R p.1` is the honest form.

📌 **WHAT IS DELIBERATELY NOT IN THIS FILE: `crc32_x86_correct` ITSELF.** Its conclusion names
`Crc32.Bits.crc32BitSerial` — the mathematical CRC-32 the routine must equal. That is the
SPECIFICATION: it DEFINES the problem rather than varying per submission, so it is PINNED and not
parameterised. ⇒ **PARAMETERISE WHAT VARIES (`Image`, `Program`, `K`); PIN WHAT DEFINES THE PROBLEM.**

⚠️ **THIS PARAGRAPH CARRIED TWO ERRORS UNTIL D280 AND THEY ARE NAMED RATHER THAN QUIETLY DELETED,
because a reader of THIS FILE met them while the correction lived only in `docs/DECISIONS.md`.**
(a) It said parameterising the spec gives *"a schema satisfiable by any function"*. **Wrong, and
wrong in the direction that sounds more rigorous:** `∀ spec, … → rax = spec msg` is UNPROVABLE — the
routine computes exactly ONE function — not vacuous. Opposite failures, and it named the wrong one.
(b) It said *"x86lean owes the VOCABULARY; the CARD owns the STATEMENT."* **Too wide:** the
proposal's own step table reads S2 = *"B1 reference proof (R1) + the perturbation lemma — paris"*, so
paris owes a reference proof, and a reference proof needs the concrete spec.
⇒ **WHERE THE SPEC LIVES IS SETTLED IN D280 AND NOT HERE:** it is PINNED to the object that already
exists (`Crc32.Bits.crc32BitSerial`, identical at both v2 rungs), and R1 lives WITHHELD beside that
reference — **never in this file**, because this repo is public and is vendored into every cell, so a
spec defined here would reach the `none` arm and collapse the `none`/`statement` contrast in silence.
⇒ 🔑 ***A SUPERSEDED SENTENCE IN THE CODE OUTRANKS ITS CORRECTION IN A DECISION LOG, BECAUSE THE
READER OF THE CODE NEVER OPENS THE LOG.*** -/

/-- Image data, the buffer, the band and the return slot are pairwise disjoint, and none wraps.
All six pairs are written out; `rsp` is read once and shared. -/
def Separated (K : Nat) (img : Image) (buf : BitVec 64) (len : Nat) (s : Cpu) : Prop :=
  let rsp := s.getReg .q .rsp
  -- neither sized region wraps: `Region` is built on BitVec addition, which does
  (buf.toNat + len ≤ 2^64)
  ∧ ((rsp - BitVec.ofNat 64 K).toNat + K ≤ 2^64)
  -- image vs the other three
  ∧ (∀ p ∈ img.data, ¬ Region buf len p.1)
  ∧ (∀ p ∈ img.data, ¬ StackBand K rsp p.1)
  ∧ (∀ p ∈ img.data, p.1 ∉ Mem.span .q rsp)
  -- buffer vs the remaining two
  ∧ (∀ a, Region buf len a → ¬ StackBand K rsp a)
  ∧ (∀ a ∈ Mem.span .q rsp, ¬ Region buf len a)
  -- band vs the return slot
  ∧ (∀ a ∈ Mem.span .q rsp, ¬ StackBand K rsp a)

/-- The four call hypotheses bundled, as the perturbation lemma takes them. -/
def Hyps (prog : Program) (K : Nat) (img : Image) (msg : List UInt8)
    (entry buf ret : BitVec 64) (s : Cpu) : Prop :=
  Loaded img s.mem
  ∧ SysVCall prog s entry buf msg.length ret
  ∧ HoldsBytes s.mem buf msg
  ∧ Separated K img buf msg.length s

/-- ⭐ `Separated` IS SATISFIABLE — an empty image, an empty buffer and a zero band meet all eight
conjuncts. Without this the definition could be unsatisfiable and every theorem taking it as a
hypothesis would be VACUOUSLY true, which no build would report. -/
theorem separated_trivial (s : Cpu) : Separated 0 ⟨[]⟩ 0 0 s := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [BitVec.toNat_sub]; omega
  · intro p hp; cases hp
  · intro p hp; cases hp
  · intro p hp; cases hp
  · rintro a ⟨i, hi, rfl⟩; omega
  · rintro a _ ⟨i, hi, rfl⟩; omega
  · rintro a _ ⟨i, hi, rfl⟩; omega

/-- ⭐ ...and `Separated` is NOT trivially true: a one-byte buffer sitting ON the return slot
REFUTES it, through the buffer-vs-return-slot pair. **Satisfiability alone would leave
`Separated := True` indistinguishable from this definition**, and every theorem taking it as a
hypothesis would be weaker than it reads while every proof still went through. -/
theorem separated_not_trivial (K : Nat) : ¬ Separated K ⟨[]⟩ 0 1 {} := by
  intro h
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h
  exact h7 0 (by decide) ⟨0, by omega, by simp⟩

/-! ### The perturbation lemma — §3.3 calls it "required, proved in B1" -/

/-- **THE PERTURBATION LEMMA.** The four call hypotheses pin memory only on their OWN regions, so a
byte written anywhere outside the image, the buffer and the return slot leaves all four standing.

⛔ **WHY IT IS REQUIRED RATHER THAN A CONVENIENCE.** The draft of §3.3 claimed *"the `∀` over `Cpu`
ALREADY forces independence"*, and that sentence is struck. The `∀` forces it **provided the
hypotheses pin memory only on their own regions** — and this lemma is that proviso, stated and
proved. Under the `none` treatment, where a model writes its own hypotheses, a submission whose
hypotheses pinned memory GLOBALLY would be strictly weaker while reading identically.

⛔ **THE THREE SIDE CONDITIONS ARE EACH LOAD-BEARING** and the witnesses below drop them one at a
time. A perturbation lemma with a side condition that is not needed is a lemma about a smaller set
of writes than it appears to cover. -/
theorem hyps_local (prog : Program) (K : Nat) (img : Image) (msg : List UInt8)
    (entry buf ret a : BitVec 64) (v : BitVec 8) (s : Cpu)
    (h : Hyps prog K img msg entry buf ret s)
    (hi : ¬ InImage img a)
    (hb : ¬ Region buf msg.length a)
    (hr : a ∉ Mem.span .q (s.getReg .q .rsp)) :
    Hyps prog K img msg entry buf ret { s with mem := s.mem.write a v } := by
  obtain ⟨hload, hcall, hbuf, hsep⟩ := h
  refine ⟨?_, ?_, ?_, hsep⟩
  · -- `Loaded`: every image address differs from `a`, or `a` would be InImage.
    intro p hp
    have hne : p.1 ≠ a := fun e => hi ⟨p, hp, e⟩
    show (s.mem.write a v).read p.1 = p.2
    rw [Mem.read_write_ne _ _ _ _ hne]
    exact hload p hp
  · -- `SysVCall`: rip and the registers are untouched by a memory write; the return slot is
    -- untouched because `a` is outside its span.
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcall
    refine ⟨h1, h2, h3, ?_, h5, h6⟩
    show (s.mem.write a v).readN (s.getReg .q .rsp) (Size.q.bytes) = ret
    rw [Mem.readN_congr (s.mem.write a v) s.mem _ _ ?_]
    · exact h4
    · intro i hlt
      refine Mem.read_write_ne _ _ _ _ (fun e => hr ?_)
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, e⟩
  · -- `HoldsBytes`: every buffer address is in `Region buf msg.length`, which excludes `a`.
    intro i hlt
    have hne : buf + BitVec.ofNat 64 i ≠ a := fun e => hb ⟨i, hlt, e.symm⟩
    show (s.mem.write a v).read (buf + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne _ _ _ _ hne]
    exact hbuf i hlt

/-! ### ...and each side condition is LOAD-BEARING, refuted one at a time

⛔ A perturbation lemma carrying a side condition it does not need covers a SMALLER set of writes
than it appears to, and every proof built on it still goes through. These three say the conditions
cannot be dropped, each by exhibiting the write that breaks the conjunct it guards. -/

/-- ⭐ `¬ InImage img a` is load-bearing: writing a different byte AT an image address refutes
`Loaded`. -/
theorem loaded_write_needs_notInImage :
    ¬ ∀ (img : Image) (m : Mem) (a : BitVec 64) (v : BitVec 8),
        Loaded img m → Loaded img (m.write a v) := by
  intro h
  have hl : Loaded ⟨[(0, 0)]⟩ Mem.empty := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp; rfl
  have hbad := h ⟨[(0, 0)]⟩ Mem.empty 0 1 hl (0, 0) (by simp)
  rw [Mem.read_write_same] at hbad
  exact absurd hbad (by decide)

/-- ⭐ `¬ Region buf msg.length a` is load-bearing: writing INTO the buffer refutes `HoldsBytes`. -/
theorem holdsBytes_write_needs_notRegion :
    ¬ ∀ (m : Mem) (base : BitVec 64) (bs : List UInt8) (a : BitVec 64) (v : BitVec 8),
        HoldsBytes m base bs → HoldsBytes (m.write a v) base bs := by
  intro h
  have hb : HoldsBytes Mem.empty 0 [0] := by
    intro i hlt
    simp only [List.length_singleton] at hlt
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  have hbad := h Mem.empty 0 [0] 0 1 hb 0 (by simp)
  simp [Mem.empty, Mem.read, Mem.lookup, Mem.write] at hbad

/-- ⭐ `a ∉ Mem.span .q rsp` is load-bearing: writing INSIDE the return slot's span changes the
`readMem` that `SysVCall` pins. -/
theorem readSize_write_needs_notSpan :
    ¬ ∀ (m : Mem) (rsp a : BitVec 64) (v : BitVec 8),
        (m.write a v).readSize .q rsp = m.readSize .q rsp := by
  intro h
  have hbad := h Mem.empty 0 0 1
  simp [Mem.readSize, Mem.readN, Mem.empty, Mem.read, Mem.lookup, Mem.write] at hbad

end X86
