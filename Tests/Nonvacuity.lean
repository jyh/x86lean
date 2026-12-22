/-
# Tests.Nonvacuity — the undefined bits are REALLY undefined, and the defined
# ones are REALLY defined

Plan v1 §4.5: "for every oracle-assigned bit, two oracles giving different
results."

WHY THIS FILE EXISTS.  A model could satisfy every word of the undefined-bit
discipline by carrying an oracle it never reads, and every characterization
theorem would still be true.  "Undefined" would then be a LABEL rather than a
claim.  The test is behavioural: run the SAME instruction from the SAME state
under two different oracles and require the results to DIFFER.

⭐ AND THE OTHER HALF, WHICH IS THE HALF THAT USUALLY GOES UNTESTED.  A model
could also read the oracle where the SDM is perfectly definite — leaking an
adversarial bit into a flag the manual pins down.  That defect makes theorems
WEAKER without making anything fail, so nothing complains.  The second section
below requires the two oracles to AGREE everywhere the SDM commits.  The two
sections together say: this model declines exactly where Intel declines, no
more and no less.

All of it by `decide`: kernel-checked, allowlist-clean.

LANE. Personal lane, public sources only.
-/
import X86
import Tests.Anchors

namespace X86.Tests
open X86

/-- The same state under the all-zero and the all-ones oracle. -/
private def s0 (r : Regs) (f : Flags := {}) : Cpu :=
  { regs := r, flags := f, oracle := Oracle.zero }
private def s1 (r : Regs) (f : Flags := {}) : Cpu :=
  { regs := r, flags := f, oracle := oneOracle }

/-! ## §1 — Where the SDM says UNDEFINED, the two oracles must DISAGREE -/

/-- AND: "The state of the AF flag is undefined." -/
theorem and_af_undefined :
    (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 0xF0, rcx := 0x3C })).flags.af
      ≠ (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 0xF0, rcx := 0x3C })).flags.af := by
  decide

/-- OR: same sentence in the SDM, same obligation here. -/
theorem or_af_undefined :
    (step ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 0xF0, rcx := 0x3C })).flags.af
      ≠ (step ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 0xF0, rcx := 0x3C })).flags.af := by
  decide

theorem xor_af_undefined :
    (step ⟨.bin .xor .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 0xF0, rcx := 0x3C })).flags.af
      ≠ (step ⟨.bin .xor .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 0xF0, rcx := 0x3C })).flags.af := by
  decide

theorem test_af_undefined :
    (step ⟨.bin .test .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 0xF0, rcx := 0x3C })).flags.af
      ≠ (step ⟨.bin .test .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 0xF0, rcx := 0x3C })).flags.af := by
  decide

/-- SHIFT, undefined region 1: "the CF flag is undefined for SHL and SHR
instructions where the count is greater than or equal to the size in bits of the
destination operand."  At 8-bit width a masked count of 9 is such a count. -/
theorem shl_cf_undefined_when_count_ge_width :
    (step ⟨.shift .shl .b (.reg .rax) (.imm8 9), 3⟩ (s0 { rax := 0xFF })).flags.cf
      ≠ (step ⟨.shift .shl .b (.reg .rax) (.imm8 9), 3⟩ (s1 { rax := 0xFF })).flags.cf := by
  decide

/-- SHIFT, undefined region 2: "the OF flag is affected only on 1-bit shifts;
otherwise it is undefined."  Count 2 at 64-bit width is defined for CF and
undefined for OF, so this isolates the second region from the first. -/
theorem shl_of_undefined_when_count_ne_one :
    (step ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩ (s0 { rax := 0xFF })).flags.of
      ≠ (step ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩ (s1 { rax := 0xFF })).flags.of := by
  decide

theorem shr_of_undefined_when_count_ne_one :
    (step ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩ (s0 { rax := 0xFF })).flags.of
      ≠ (step ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩ (s1 { rax := 0xFF })).flags.of := by
  decide

/-- SHIFT, undefined region 3: AF, for any non-zero count. -/
theorem shl_af_undefined :
    (step ⟨.shift .shl .q (.reg .rax) (.imm8 1), 3⟩ (s0 { rax := 0xFF })).flags.af
      ≠ (step ⟨.shift .shl .q (.reg .rax) (.imm8 1), 3⟩ (s1 { rax := 0xFF })).flags.af := by
  decide

/-! ## §2 — Where the SDM COMMITS, the two oracles must AGREE

This is the half that catches a leak.  Each of these would still be TRUE of a
model that read an oracle bit into the flag — no, it would not: that is exactly
what these reject.  A model contaminating a defined flag fails here and nowhere
else, because contamination weakens theorems without breaking any of them. -/

/-- ADD commits to all six status flags: the oracle cannot reach any of them. -/
theorem add_flags_oracle_independent :
    (step ⟨.bin .add .b (.reg .rax) (.reg .rcx), 2⟩ (s0 { rax := 0x7F, rcx := 0x01 })).flags
      = (step ⟨.bin .add .b (.reg .rax) (.reg .rcx), 2⟩ (s1 { rax := 0x7F, rcx := 0x01 })).flags := by
  decide

theorem sub_flags_oracle_independent :
    (step ⟨.bin .sub .b (.reg .rax) (.reg .rcx), 2⟩ (s0 { rax := 0x00, rcx := 0x01 })).flags
      = (step ⟨.bin .sub .b (.reg .rax) (.reg .rcx), 2⟩ (s1 { rax := 0x00, rcx := 0x01 })).flags := by
  decide

theorem cmp_flags_oracle_independent :
    (step ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 5, rcx := 9 })).flags
      = (step ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 5, rcx := 9 })).flags := by
  decide

theorem inc_flags_oracle_independent :
    (step ⟨.un .inc .b (.reg .rax), 2⟩ (s0 { rax := 0xFF })).flags
      = (step ⟨.un .inc .b (.reg .rax), 2⟩ (s1 { rax := 0xFF })).flags := by decide

theorem neg_flags_oracle_independent :
    (step ⟨.un .neg .q (.reg .rax), 3⟩ (s0 { rax := 7 })).flags
      = (step ⟨.un .neg .q (.reg .rax), 3⟩ (s1 { rax := 7 })).flags := by decide

/-- The RESULT of a logic instruction is fully defined even though its AF is
not: the oracle reaches the flag and NOT the register.  This is the precise
statement of what `T-frame` means for this form. -/
theorem and_result_oracle_independent :
    (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 0xF0, rcx := 0x3C })).regs
      = (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 0xF0, rcx := 0x3C })).regs := by
  decide

/-- And so are the DEFINED flags of that same instruction: only AF moves. -/
theorem and_defined_flags_oracle_independent :
    (let a := (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 0xF0, rcx := 0x3C })).flags
     let b := (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s1 { rax := 0xF0, rcx := 0x3C })).flags
     (a.cf, a.of, a.sf, a.zf, a.pf) = (b.cf, b.of, b.sf, b.zf, b.pf)) := by decide

/-- A shift with a MASKED COUNT OF ZERO touches no flag, so it must be oracle-
independent even though a non-zero count of the same instruction is not.  A
model that drew its three bits unconditionally would fail exactly here. -/
theorem shift_count_zero_oracle_independent :
    (step ⟨.shift .shl .q (.reg .rax) (.imm8 64), 4⟩ (s0 { rax := 0xFF } { cf := true })).flags
      = (step ⟨.shift .shl .q (.reg .rax) (.imm8 64), 4⟩ (s1 { rax := 0xFF } { cf := true })).flags := by
  decide

/-- CF at a shift count BELOW the width is defined (it is the last bit shifted
out), so it must not move with the oracle — the companion to
`shl_cf_undefined_when_count_ge_width`, isolating the boundary. -/
theorem shl_cf_defined_when_count_lt_width :
    (step ⟨.shift .shl .b (.reg .rax) (.imm8 1), 3⟩ (s0 { rax := 0x80 })).flags.cf
      = (step ⟨.shift .shl .b (.reg .rax) (.imm8 1), 3⟩ (s1 { rax := 0x80 })).flags.cf := by
  decide

/-- MOV, LEA, NOT, PUSH/POP and the branches commit to everything they write. -/
theorem mov_oracle_independent :
    (step ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩ (s0 { rax := 0xFF, rcx := 0x1234 })).regs
      = (step ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩ (s1 { rax := 0xFF, rcx := 0x1234 })).regs := by
  decide

theorem not_oracle_independent :
    (step ⟨.un .not .q (.reg .rax), 3⟩ (s0 { rax := 0xFF } { af := false })).flags
      = (step ⟨.un .not .q (.reg .rax), 3⟩ (s1 { rax := 0xFF } { af := false })).flags := by
  decide

/-! ## §3 — Per instruction, the oracle CURSOR does not depend on the oracle's bits

Fixing the draw COUNT once the branch is decided (not only the order) means that
after one instruction from one pre-state the cursor is where the model says it
is, regardless of what the bits were — which is what keeps the two opposite-
oracle runs of the undefined-set derivation on the same branch.  The count still
depends on OPERANDS through the branch (a masked count of zero draws nothing).
*(This heading said "a deterministic function of the instruction stream" until
2026-09-12; false across a stream, since a later branch can read a register an
earlier draw wrote. D213.)* -/

theorem cursor_add_spends_nothing :
    (step ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 1, rcx := 2 })).oracle.cursor
      = 0 := by decide

theorem cursor_and_spends_one :
    (step ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ (s0 { rax := 1, rcx := 2 })).oracle.cursor
      = 1 := by decide

theorem cursor_shift_nonzero_spends_three :
    (step ⟨.shift .shl .q (.reg .rax) (.imm8 1), 3⟩ (s0 { rax := 1 })).oracle.cursor = 3 := by
  decide

theorem cursor_shift_zero_spends_nothing :
    (step ⟨.shift .shl .q (.reg .rax) (.imm8 64), 4⟩ (s0 { rax := 1 })).oracle.cursor = 0 := by
  decide

/-- And the cursor does not depend on the BITS: the same instruction from the
same state advances the cursor identically under both oracles. -/
theorem cursor_independent_of_bits :
    (step ⟨.shift .shl .q (.reg .rax) (.imm8 1), 3⟩ (s0 { rax := 1 })).oracle.cursor
      = (step ⟨.shift .shl .q (.reg .rax) (.imm8 1), 3⟩ (s1 { rax := 1 })).oracle.cursor := by
  decide

/-! ## §3 — P1 BATCH 14: the first UNDEFINED REGISTER, and the flags around it

⛔ D346 (2026-10-17): THE UNDEFINED REGISTER THIS SECTION WAS WRITTEN FOR IS GONE.  SDM 093US, AMD and x86isa leave the
destination UNMODIFIED at a zero source, and the model now writes nothing there; the first pair below says so.  The prose
that follows is batch 14's, kept as the record of why the section exists; SHLD/SHRD (batch 18) is now the register-undefined
form `undefinedLeaked` exercises.

⭐⭐ THE OBLIGATION IN THIS SECTION IS NEW IN KIND.  Every theorem above is about
a FLAG: the oracle may reach it, or must not.  `bsf`/`bsr` at a zero source leave
the DESTINATION REGISTER undefined (SDM Vol. 2A), so for the first time the
oracle must be shown to reach a REGISTER — and, just as importantly, to reach it
ONLY at a zero source.

⛔ THE SECOND HALF IS THE ONE THAT WOULD OTHERWISE GO UNTESTED, and it is what
`X86.undefinedLeaked` enforces on every differential case: at a NON-zero source
the destination is an ordinary computed index and the two oracles must AGREE on
it.  A model that drew the destination unconditionally would satisfy §1 here and
be wrong about every `bsf` in the world.

⚠️ `maxRecDepth` is raised for this section alone.  An undefined DESTINATION is
`sz.bits` oracle draws — sixty-four of them at `.q`, where an undefined FLAG is
one — so `Oracle.drawVal` recurses sixty-four deep inside a `decide` that the
elaborator must evaluate.  Nothing about the proofs is heavier; the recursion is
simply deeper than the default allows. -/

set_option maxRecDepth 8000

/-- ⭐ D346: BSF/BSR at a zero source leave the destination UNMODIFIED (SDM 253666-093US, AMD APM, x86isa), so under
BOTH oracles it is the pre-state's value.  Until D346 this pair asserted the two oracles DIFFER here (D40's undefined
destination); the region is gone, and these are its replacement. -/
theorem bsf_dest_unmodified_at_zero_source :
    (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s0 { rax := 0xDEAD, rcx := 0 })).regs.get .rax = 0xDEAD
      ∧ (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s1 { rax := 0xDEAD, rcx := 0 })).regs.get .rax = 0xDEAD := by
  decide

theorem bsr_dest_unmodified_at_zero_source :
    (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s0 { rax := 0xDEAD, rcx := 0 })).regs.get .rax = 0xDEAD
      ∧ (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s1 { rax := 0xDEAD, rcx := 0 })).regs.get .rax = 0xDEAD := by
  decide

/-- ⭐ D346 prediction 2: at operand size `.d` NOTHING is written, so bits 63:32 survive — no zero-extension (x86isa
writes no register; Intel's footnote assigns the clearing to "some older processors"). -/
theorem bsf_dest_upper_kept_at_zero_source_d :
    (step ⟨.bitcnt .bsf .d .rax (.reg .rcx), 3⟩ (s0 { rax := 0x123456780000DEAD, rcx := 0 })).regs.get .rax
      = 0x123456780000DEAD := by
  decide

theorem bsr_dest_upper_kept_at_zero_source_d :
    (step ⟨.bitcnt .bsr .d .rax (.reg .rcx), 3⟩ (s1 { rax := 0x123456780000DEAD, rcx := 0 })).regs.get .rax
      = 0x123456780000DEAD := by
  decide

/-- ⭐ D346 prediction 3, BOTH DIRECTIONS OF THE REGISTER DECLARATION, on concrete cases.  `undefinedLeaked` requires the
registers the two opposite oracles MOVE to equal the registers the AST DECLARES.  At a zero source BSF now declares none
and moves none; SHLD at `.w` with a count of 20 declares its destination and moves exactly it.  (Until D346 no planted arm
asked either direction: a comment cited "the `bsf`/`bsr` arms of `scripts/axiom_gate_selftest.sh`", which has none.) -/
theorem bsf_zero_source_declares_and_moves_no_register :
    declaredUndefRegs ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s0 { rax := 0xDEAD, rcx := 0 }) = []
      ∧ undefinedRegs ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s0 { rax := 0xDEAD, rcx := 0 }) = [] := by
  decide

theorem shld_w_bad_count_declares_and_moves_its_destination :
    declaredUndefRegs ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 20), 5⟩ (s0 { rax := 0xABCD, rcx := 0x1234 }) = ["rax"]
      ∧ undefinedRegs ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 20), 5⟩ (s0 { rax := 0xABCD, rcx := 0x1234 })
        = ["rax"] := by
  decide

/-! ### T2 of system mode (D637): the draws, by two oracles, and the names their records carry -/

/-- ⭐ `rdtsc` declares the low halves of RAX and RDX and moves exactly those, from a state whose upper halves are ones. -/
theorem rdtsc_draws_two_low_halves :
    let i : Instr := ⟨.env .rdtsc, 2⟩
    let s := s0 { rax := 0xFFFFFFFFFFFFFFFF, rdx := 0xFFFFFFFFFFFFFFFF }
    declaredUndefRegs i s = ["rax.lo32", "rdx.lo32"] ∧ undefinedRegs i s = ["rax.lo32", "rdx.lo32"] := by decide

theorem rdtscp_draws_three_low_halves :
    undefinedRegs ⟨.env .rdtscp, 3⟩ (s0 { rcx := 0xFFFFFFFFFFFFFFFF }) = ["rax.lo32", "rcx.lo32", "rdx.lo32"] := by decide

theorem cpuid_draws_four_low_halves :
    undefinedRegs ⟨.env .cpuid, 2⟩ (s0 { rbx := 0xFFFFFFFFFFFFFFFF }) = ["rax.lo32", "rcx.lo32", "rdx.lo32", "rbx.lo32"] := by
  decide

/-- ⭐ `xgetbv` reads ECX and not RCX: with bits 63:32 set and ECX 0 it draws; at ECX 1 it is refused, and at 2 it faults. -/
theorem xgetbv_reads_ecx :
    undefinedRegs ⟨.env .xgetbv, 3⟩ (s0 { rcx := 0xFFFFFFFF00000000 }) = ["rax.lo32", "rdx.lo32"]
      ∧ (step ⟨.env .xgetbv, 3⟩ (s0 { rcx := 1 })).ms = some (.unimplemented "xgetbv at ECX = 1 (XGETBV1)")
      ∧ (step ⟨.env .xgetbv, 3⟩ (s0 { rcx := 2 })).ms = some (.byDesign "XGETBV of a register that does not exist (#GP(0))") := by
  decide

/-- ⭐ `rdrand` at 16 bits draws 16, at 32 bits 32, and CF. Under the all-zero oracle CF is 0 and so is the value; under the
all-ones one CF is 1 and the value is all ones. -/
theorem rdrand_draws_its_width :
    undefinedRegs ⟨.env (.rdrand .w .rsi), 4⟩ (s0 { rsi := 0xFFFFFFFFFFFFFFFF }) = ["rsi.lo16"]
      ∧ undefinedRegs ⟨.env (.rdseed .d .r9), 4⟩ (s0 { r9 := 0xFFFFFFFFFFFFFFFF }) = ["r9.lo32"]
      ∧ (step ⟨.env (.rdrand .w .rsi), 4⟩ (s0 { rsi := 0xFFFFFFFFFFFFFFFF })).regs.rsi = 0xFFFFFFFFFFFF0000
      ∧ (step ⟨.env (.rdrand .d .rsi), 3⟩ (s1 { rsi := 0xFFFFFFFFFFFFFFFF })).regs.rsi = 0xFFFFFFFF := by decide

/-- ⭐ The five flags beside CF are cleared, and DF is not among them. -/
theorem rdrand_clears_five_flags :
    (step ⟨.env (.rdrand .d .rax), 3⟩ { s0 {} with flags := ⟨true, true, true, true, true, true, true⟩ }).flags
      = ⟨false, false, false, false, false, false, true⟩ := by decide

/-- ⛔ AND AT A NON-ZERO SOURCE IT IS NOT.  This is the half that says the
undefined region is a REGION and not the whole instruction. -/
theorem bsf_dest_defined_at_nonzero_source :
    (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s0 { rax := 0xDEAD, rcx := 0x120 })).regs.get .rax
      = (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s1 { rax := 0xDEAD, rcx := 0x120 })).regs.get .rax := by
  decide

theorem bsr_dest_defined_at_nonzero_source :
    (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s0 { rax := 0xDEAD, rcx := 0x120 })).regs.get .rax
      = (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s1 { rax := 0xDEAD, rcx := 0x120 })).regs.get .rax := by
  decide

/-- BSF/BSR: five undefined flags.  ZF is NOT among them and is checked below. -/
theorem bsf_cf_undefined :
    (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s0 { rcx := 0x120 })).flags.cf
      ≠ (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s1 { rcx := 0x120 })).flags.cf := by
  decide

theorem bsr_of_undefined :
    (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s0 { rcx := 0x120 })).flags.of
      ≠ (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s1 { rcx := 0x120 })).flags.of := by
  decide

/-- ⭐ AND ZF IS COMMITTED, at a zero source and a non-zero one alike — the one
promise `bsf`/`bsr` make about their flags.  A model that drew ZF from the
oracle along with the other five would pass every §1 theorem in this file. -/
theorem bsf_zf_committed_at_zero_source :
    (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s0 { rcx := 0 })).flags.zf
      = (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ (s1 { rcx := 0 })).flags.zf := by
  decide

theorem bsr_zf_committed_at_nonzero_source :
    (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s0 { rcx := 0x120 })).flags.zf
      = (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ (s1 { rcx := 0x120 })).flags.zf := by
  decide

/-- LZCNT and TZCNT: PF, AF, SF and OF undefined; CF and ZF committed. -/
theorem lzcnt_sf_undefined :
    (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s0 { rcx := 0x120 })).flags.sf
      ≠ (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s1 { rcx := 0x120 })).flags.sf := by
  decide

theorem tzcnt_pf_undefined :
    (step ⟨.bitcnt .tzcnt .q .rax (.reg .rcx), 5⟩ (s0 { rcx := 0x120 })).flags.pf
      ≠ (step ⟨.bitcnt .tzcnt .q .rax (.reg .rcx), 5⟩ (s1 { rcx := 0x120 })).flags.pf := by
  decide

theorem lzcnt_cf_and_zf_committed :
    (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s0 { rcx := 0 })).flags.cf
      = (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s1 { rcx := 0 })).flags.cf
    ∧ (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s0 { rcx := 0 })).flags.zf
      = (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s1 { rcx := 0 })).flags.zf := by
  decide

/-- ⭐ AND LZCNT'S DESTINATION IS NEVER UNDEFINED, not even at a zero source —
where it is the WIDTH.  This is the theorem that separates the two opcode pairs:
`bsr` and `lzcnt` are one prefix byte apart and answer a zero source in
completely different currencies. -/
theorem lzcnt_dest_defined_at_zero_source :
    (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s0 { rax := 0xDEAD, rcx := 0 })).regs.get .rax
      = (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ (s1 { rax := 0xDEAD, rcx := 0 })).regs.get .rax := by
  decide

/-- BLSI: PF and AF undefined, SF/ZF/CF/OF committed. -/
theorem blsi_af_undefined :
    (step ⟨.bitcnt .blsi .q .rax (.reg .rcx), 5⟩ (s0 { rcx := 0x120 })).flags.af
      ≠ (step ⟨.bitcnt .blsi .q .rax (.reg .rcx), 5⟩ (s1 { rcx := 0x120 })).flags.af := by
  decide

/-- ⭐ POPCNT LEAVES NOTHING UNDEFINED — the only member of the group at
`T-exact`, and the tier is a behavioural claim rather than a label. -/
theorem popcnt_fully_committed :
    (step ⟨.bitcnt .popcnt .q .rax (.reg .rcx), 5⟩ (s0 { rax := 0xDEAD, rcx := 0x120 })).flags
      = (step ⟨.bitcnt .popcnt .q .rax (.reg .rcx), 5⟩ (s1 { rax := 0xDEAD, rcx := 0x120 })).flags
    ∧ (step ⟨.bitcnt .popcnt .q .rax (.reg .rcx), 5⟩ (s0 { rax := 0xDEAD, rcx := 0x120 })).regs.get .rax
      = (step ⟨.bitcnt .popcnt .q .rax (.reg .rcx), 5⟩ (s1 { rax := 0xDEAD, rcx := 0x120 })).regs.get .rax := by
  decide
  -- ⚠️ NOT `... s0 = ... s1` ON THE WHOLE `Cpu`.  `Cpu` carries the `Oracle`,
  -- whose `bits` is a FUNCTION FIELD with no `DecidableEq` — by design, since a
  -- decidable oracle is one a theorem could learn a bit of.  So the two states
  -- are compared component by component, and the components are whole RECORDS
  -- (`flags`) rather than seven projections, which is D30 one level down.

/-! ## §4 — P1 BATCH 17: the flags a division promises nothing about, and the
FAULT that must be reachable in both directions

⭐⭐ THIS SECTION CARRIES AN OBLIGATION THE OTHERS DO NOT: a REACHABILITY claim
about the model's own refusal.  `div` and `idiv` fault on their OPERANDS, and a
form that refused in every state would agree with x86isa on every case it was
shown — the oracle refuses there too — while testing nothing about the quotient.
So both branches are asserted to be reachable, by exhibiting a state on each
side, and the `divPairU`/`divPairS` half of the claim is checked by `decide`
rather than by a comment reporting what a probe once printed.

⚠️ THE TWO REFUSAL CAUSES ARE ASSERTED SEPARATELY.  A zero divisor and an
over-wide quotient are different sentences of the SDM, and a model implementing
only the first is `wrongDivNoQuotientOverflow` — which is caught by the
differential run, but only because a pre-state reaches the second cause.  These
theorems are what keep that true if `adversarial` is ever reordered: batch 2's
`carryBoundary` lesson, applied to a fault instead of a carry. -/

/-- `div` REFUSES on a zero divisor. -/
theorem div_refuses_on_zero_divisor :
    (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s0 { rax := 7, rdx := 0, rcx := 0 })).stopped
      = true := by decide

/-- `div` REFUSES when the quotient is too wide — a NON-zero divisor, so this is
the second sentence and not the first one again. -/
theorem div_refuses_on_quotient_overflow :
    (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s0 { rax := 0, rdx := 5, rcx := 2 })).stopped
      = true := by decide

/-- ⭐ AND IT COMPUTES — the arm without which the two above would be satisfied
by a `div` that never divides.  `10 / 3 = 3` remainder `1`. -/
theorem div_computes_and_writes_the_pair :
    (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s0 { rax := 10, rdx := 0, rcx := 3 })).stopped
      = false
  ∧ (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s0 { rax := 10, rdx := 0, rcx := 3 })).regs.get .rax
      = 3
  ∧ (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s0 { rax := 10, rdx := 0, rcx := 3 })).regs.get .rdx
      = 1 := by decide

/-- ⭐⭐ IDIV TRUNCATES TOWARD ZERO, AND THE REMAINDER TAKES THE DIVIDEND'S SIGN.
`-7 / 2` is `-3` remainder `-1` on the machine; Lean's `Int` division would give
`-4` remainder `1`.  This is the one substitution `wrongIdivFloorDivision` and
`wrongIdivRemainderSign` make, stated where a reader can check it by eye. -/
theorem idiv_truncates_toward_zero :
    (step ⟨.muldiv .idiv .q (.reg .rcx), 3⟩
        (s0 { rax := 0xFFFFFFFFFFFFFFF9, rdx := 0xFFFFFFFFFFFFFFFF, rcx := 2 })).regs.get .rax
      = 0xFFFFFFFFFFFFFFFD
  ∧ (step ⟨.muldiv .idiv .q (.reg .rcx), 3⟩
        (s0 { rax := 0xFFFFFFFFFFFFFFF9, rdx := 0xFFFFFFFFFFFFFFFF, rcx := 2 })).regs.get .rdx
      = 0xFFFFFFFFFFFFFFFF := by decide

/-- ⭐ THE BYTE MULTIPLY WRITES `AH:AL` AND LEAVES RDX ALONE.  `200 * 3 = 600 =
0x258`, so AL is `0x58` and AH is `0x02` — one register — and RDX keeps the
marker it was given.  `wrongMulBytePairInRdx` is the model this refutes. -/
theorem mul_byte_writes_ah_al_not_rdx :
    (step ⟨.muldiv .mul .b (.reg .rcx), 2⟩
        (s0 { rax := 200, rcx := 3, rdx := 0xDEAD })).regs.get .rax = 0x0258
  ∧ (step ⟨.muldiv .mul .b (.reg .rcx), 2⟩
        (s0 { rax := 200, rcx := 3, rdx := 0xDEAD })).regs.get .rdx = 0xDEAD := by decide

/-- `div` and `idiv`: all six arithmetic flags undefined.  Two of the six are
exhibited; the undefined-column gate (CI's build job, D226 — not the
differential run) checks all six against what the model draws, in both
directions. -/
theorem div_cf_undefined :
    (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s0 { rax := 10, rdx := 0, rcx := 3 })).flags.cf
      ≠ (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (s1 { rax := 10, rdx := 0, rcx := 3 })).flags.cf := by
  decide

theorem idiv_zf_undefined :
    (step ⟨.muldiv .idiv .q (.reg .rcx), 3⟩ (s0 { rax := 10, rdx := 0, rcx := 3 })).flags.zf
      ≠ (step ⟨.muldiv .idiv .q (.reg .rcx), 3⟩ (s1 { rax := 10, rdx := 0, rcx := 3 })).flags.zf := by
  decide

/-- ⭐ AND MUL's CF AND OF ARE COMMITTED — the two bits the multiply group
PROMISES, against four it does not.  A model that drew all six, as the divisions
do, would satisfy every `≠` theorem in this file and be wrong about the only
flag `mul` is for. -/
theorem mul_cf_and_of_committed :
    (step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (s0 { rax := 0x100000000, rcx := 0x100000000 })).flags.cf
      = (step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (s1 { rax := 0x100000000, rcx := 0x100000000 })).flags.cf
  ∧ (step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (s0 { rax := 0x100000000, rcx := 0x100000000 })).flags.of
      = (step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (s1 { rax := 0x100000000, rcx := 0x100000000 })).flags.of := by
  decide

theorem mul_af_undefined :
    (step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (s0 { rax := 3, rcx := 5 })).flags.af
      ≠ (step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (s1 { rax := 3, rcx := 5 })).flags.af := by
  decide

/-- ⛔ IMUL's OVERFLOW RULE IS NOT MUL's, exhibited at a state where the two
answers DIFFER: `0xFF * 0xFF` at `.b` is `-1 * -1 = 1` signed — no overflow —
and `255 * 255 = 65025` unsigned, which does not fit a byte.  ⚠️ THE STATE WAS
CHOSEN A SECOND TIME.  The first version used `rax := 0xFF, rcx := 1`, where
both rules answer `false`: the theorem was true, green, and proved nothing about
the difference it is named for.  This is the model `wrongImulUsesMulOverflow`
gets wrong, and now the theorem sees it. -/
theorem imul_overflow_is_not_mul_overflow :
    (step ⟨.muldiv .imul .b (.reg .rcx), 2⟩ (s0 { rax := 0xFF, rcx := 0xFF })).flags.cf = false
  ∧ (step ⟨.muldiv .mul .b (.reg .rcx), 2⟩ (s0 { rax := 0xFF, rcx := 0xFF })).flags.cf = true
  ∧ Value.mulOverflow .b 0xFF 0xFF = true
  ∧ Value.imulOverflow .b 0xFF 0xFF = false := by decide

/-! ## P1 BATCH 18 — the double shifts' three branches, and the two forms that
draw nothing

⭐ THIS GROUP NEEDS THE `≠` AND THE `=` DIRECTION IN THE SAME PLACE, because its
undefined set is a function of the COUNT: the same instruction at the same width
commits to every flag at one count, draws two at another, and draws six and the
destination at a third.  A file of `≠` theorems alone would be satisfied by a
model that drew all six everywhere. -/

/-- ⭐⭐ THE UNDEFINED DESTINATION — the SECOND in this model, and the first whose
undefinedness comes from an operand OTHER than the one it overwrites.  `.w` with
a count of 20: above the operand size, so the SDM stops defining the result. -/
theorem shld_w_bad_count_dest_undefined :
    (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 20), 5⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).regs.get .rax
      ≠ (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 20), 5⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).regs.get .rax := by decide

/-- …and ALL SIX FLAGS with it.  CF is exhibited; the undefined-column gate
(CI's build job, D226) checks the whole set against what the model draws, in
both directions. -/
theorem shld_w_bad_count_cf_undefined :
    (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 20), 5⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).flags.cf
      ≠ (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 20), 5⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).flags.cf := by decide

/-- ⛔ AND ONE COUNT LOWER THE SAME INSTRUCTION COMMITS TO ITS DESTINATION AND TO
CF.  `.w` with a count of 16 is the boundary: legal, so the answer is computed
and the oracle is not consulted for it.  ⚠️ THIS IS THE THEOREM THAT MAKES THE
TWO ABOVE MEAN SOMETHING — without it a model that drew the destination at every
count would satisfy both and be wrong about twenty-four of the harness's
eighty-two pre-states. -/
theorem shld_w_boundary_count_is_committed :
    (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 16), 5⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).regs.get .rax
      = (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 16), 5⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).regs.get .rax
  ∧ (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 16), 5⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).flags.cf
      = (step ⟨.dshift .shld .w (.reg .rax) .rcx (.imm8 16), 5⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).flags.cf := by decide

/-- AF is undefined at every non-zero count, and OF at every non-zero count but
one — so at a count of 5 both are drawn. -/
theorem shld_af_and_of_undefined_at_five :
    (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 5), 5⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).flags.af
      ≠ (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 5), 5⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).flags.af
  ∧ (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 5), 5⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).flags.of
      ≠ (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 5), 5⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).flags.of := by decide

/-- ⭐ AND AT A COUNT OF ONE, OF IS COMMITTED — the one count where the SDM
defines it, as a sign change.  CF is committed at every legal count. -/
theorem shld_of_committed_at_one :
    (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 1), 4⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).flags.of
      = (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 1), 4⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).flags.of := by decide

/-- ⭐ A COUNT OF ZERO DRAWS NOTHING AT ALL — no flag moves between the two
oracles, because none is written.  Distinguishes "undefined" from "unwritten",
which the `≠` theorems above cannot. -/
theorem shld_zero_count_draws_nothing :
    (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 0), 4⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).flags
      = (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 0), 4⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).flags
  ∧ (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 0), 4⟩
      (s0 { rax := 0xABCD, rcx := 0x1234 })).regs.get .rax
      = (step ⟨.dshift .shld .q (.reg .rax) .rcx (.imm8 0), 4⟩
      (s1 { rax := 0xABCD, rcx := 0x1234 })).regs.get .rax := by decide

/-- ⭐ CMPXCHG AND XADD DRAW NOTHING, ON EITHER BRANCH.  Both are `T-exact` with
an EMPTY undefined column, and this is the theorem that holds that column up:
the two opposite oracles give the identical post-state, so no bit of either
answer comes from the oracle.  ⚠️ BOTH CMPXCHG BRANCHES ARE EXHIBITED — a model
that drew a flag on the branch nobody tested would satisfy a one-branch version
of this. -/
theorem cmpxchg_and_xadd_draw_nothing :
    (step ⟨.cmpxchg .d (.reg .rcx) .rdx, 3⟩ (s0 { rax := 7, rcx := 9, rdx := 5 })).flags
      = (step ⟨.cmpxchg .d (.reg .rcx) .rdx, 3⟩ (s1 { rax := 7, rcx := 9, rdx := 5 })).flags
  ∧ (step ⟨.cmpxchg .d (.reg .rcx) .rdx, 3⟩ (s0 { rax := 9, rcx := 9, rdx := 5 })).flags
      = (step ⟨.cmpxchg .d (.reg .rcx) .rdx, 3⟩ (s1 { rax := 9, rcx := 9, rdx := 5 })).flags
  ∧ (step ⟨.xadd .q (.reg .rax) .rcx, 4⟩ (s0 { rax := 9, rcx := 4 })).flags
      = (step ⟨.xadd .q (.reg .rax) .rcx, 4⟩ (s1 { rax := 9, rcx := 4 })).flags := by decide

/-! ## Each hypothesis of a wave-Z3 theorem CAN hold: one use at a concrete point (D519 §4)

The vacuity census (`scripts/vacuity_census.py`, D518) asks every theorem that carries a hypothesis to be USED by another
declaration: a theorem whose hypotheses can never all hold is accepted by the kernel like any other. These twenty-two are
the ones D518 §6 found with no use. Each witness applies its theorem at one concrete point with the hypotheses DISCHARGED,
so it shows they can hold together there. It says nothing about any other point.

The shared points: registers 1, 2 and 3; the default state; `1.0` in each binary format (`0x3F800000`, `0x3FF0000000000000`); and
for the halting case a binary32 denormal above 2^-128 (`0x00400000`), which `rcp14Lane32` declines. Every other argument (an
immediate, a count, a lane value) is written in its witness's own statement. -/

namespace Z3Witness
open X86.Bound X86.Bound14

private abbrev z1 : ZReg := .lo .x1
private abbrev z2 : ZReg := .lo .x2
private abbrev z3 : ZReg := .lo .x3
private abbrev s : Cpu := {}

theorem permv_eq_witness :
    stepEvex (.permv .d .l256 z1 z2 z3) s 0 =
      (s.setZmmEvex .l256 z1 (vpermvAux EvexPermV.d.width (EvexLen.l256.bits / EvexPermV.d.width) (s.getZmm z3) (s.getZmm z2)
        (EvexLen.l256.bits / EvexPermV.d.width))).setRip 0 :=
  C2.permv_eq .d .l256 (by decide) z1 z2 z3 s 0

theorem ins128_eq_witness :
    stepEvex (.ins128 .f64x2 .l256 z1 z2 z3 1) s 0 = stepEvex (.ins32x4 .l256 z1 z2 z3 1) s 0 :=
  C3.ins128_eq .f64x2 .l256 (by decide) z1 z2 z3 1 s 0

theorem ins128m_eq_witness :
    stepEvex (.ins128m .f64x2 .l256 z1 z2 {} 1) s 0 = stepEvex (.ins32x4m .l256 z1 z2 {} 1) s 0 :=
  C3.ins128m_eq .f64x2 .l256 (by decide) z1 z2 {} 1 s 0

theorem ext128_eq_witness :
    stepEvex (.ext128 .f64x2 .l256 z1 z2 1) s 0 = stepEvex (.ext32x4 .l256 z1 z2 1) s 0 :=
  C3.ext128_eq .f64x2 .l256 (by decide) z1 z2 1 s 0

theorem ext128m_eq_witness :
    stepEvex (.ext128m .f64x2 .l256 {} z2 1) s 0 = stepEvex (.ext32x4m .l256 {} z2 1) s 0 :=
  C3.ext128m_eq .f64x2 .l256 (by decide) {} z2 1 s 0

theorem bcast128_eq_witness :
    stepEvex (.bcast128 .f64x2 .l256 z1 {}) s 0 = stepEvex (.bcast32x4 .l256 z1 {}) s 0 :=
  C3.bcast128_eq .f64x2 .l256 (by decide) z1 {} s 0

theorem ternlogAux_getLsbD_witness :
    (ternlogAux 0x96 5 3 6).getLsbD 1 =
      (0x96 : BitVec 8).getLsbD ((if (5 : BitVec 512).getLsbD 1 then 4 else 0) + (if (3 : BitVec 512).getLsbD 1 then 2 else 0)
        + (if (6 : BitVec 512).getLsbD 1 then 1 else 0)) :=
  C5.ternlogAux_getLsbD 0x96 5 3 6 1 (by decide)

theorem shdLane_left_witness :
    shdLane true 16 3 0xABCD 0x1234 = ((0xABCD : BitVec 16) <<< 3) ||| ((0x1234 : BitVec 16) >>> (16 - 3)) :=
  C6.shdLane_left 16 3 (by decide) 0xABCD 0x1234

theorem shdLane_right_witness :
    shdLane false 16 3 0xABCD 0x1234 = ((0xABCD : BitVec 16) >>> 3) ||| ((0x1234 : BitVec 16) <<< (16 - 3)) :=
  C6.shdLane_right 16 3 (by decide) 0xABCD 0x1234

theorem mshiftByte_bit_witness :
    (mshiftByte 60 0x8000000000000001).getLsbD 4 = (0x8000000000000001 : BitVec 64).getLsbD ((60 % 64 + 4) % 64) :=
  C11a.mshiftByte_bit 60 4 (by decide) 0x8000000000000001

theorem lzcnt32_pow_witness : lzcnt32 (1#32 <<< 5) = BitVec.ofNat 32 (31 - 5) :=
  C11c.lzcnt32_pow 5 (by decide)

/-- Lanes 0 and 1 hold 1 and 2: distinct, so no lane below another repeats it. -/
theorem conflictVec_distinct_witness : conflictVec 2 0x200000001#512 = 0#512 :=
  C11c.conflictVec_distinct 2 0x200000001#512 (by
    intro i j hi hj
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by omega
    decide)

theorem alignqVec_zero_witness : qwordAt (alignqVec 4 0 7 9) 0 = if 0 < 4 then qwordAt 9 0 else 0#64 :=
  C9.alignqVec_zero 4 (by decide) 7 9 0

theorem alignqVec_full_witness :
    qwordAt (alignqVec 4 (4 - 1) 7 9) 1 = if 1 = 0 then qwordAt 9 (4 - 1) else qwordAt 7 (1 - 1) :=
  C9.alignqVec_full 4 (by decide) (by decide) 7 9 1 (by decide)

theorem evexs_refused_halts_witness : (stepEvexSae (.pgetexp true .l256 z1 z2) s 0).stopped = true :=
  Z28.evexs_refused_halts (.pgetexp true .l256 z1 z2) s 0 (by decide)

theorem fcmp_masked_halts_witness : (stepKCmp .k1 (.fcmp true 0x15 true .l512 .k2 z1 z2) s 0).stopped = true :=
  Z29.fcmp_masked_halts .k1 true 0x15 true .l512 .k2 z1 z2 s 0 (by decide)

theorem fcmpm_masked_halts_witness : (stepKCmp .k1 (.fcmpm true 0x15 .l512 .k2 z1 {}) s 0).stopped = true :=
  Z29.fcmpm_masked_halts .k1 true 0x15 .l512 .k2 z1 {} s 0 (by decide)

theorem fcmp_sae_short_halts_witness : (stepKCmp .k0 (.fcmp true 0x15 true .l256 .k2 z1 z2) s 0).stopped = true :=
  Z29.fcmp_sae_short_halts true 0x15 .l256 .k2 z1 z2 s 0 (by decide)

theorem pcmp_gt_unsigned_halts_witness : (stepKCmp .k1 (.pcmp .gt true .b .l512 .k2 z1 z2) s 0).stopped = true :=
  Z29.pcmp_gt_unsigned_halts .k1 .b .l512 .k2 z1 z2 s 0

theorem pcmpm_gt_unsigned_halts_witness : (stepKCmp .k0 (.pcmpm .gt true .q .l128 .k2 z1 {}) s 0).stopped = true :=
  Z29.pcmpm_gt_unsigned_halts .k0 .q .l128 .k2 z1 {} s 0

theorem mod_mxcsr_witness : (stepEvexMod (.er 1) (.parith .add true .l512 z1 z2 z1) s 0).mxcsr = s.mxcsr :=
  Z31.mod_mxcsr (.er 1) (.parith .add true .l512 z1 z2 z1) s 0 (by decide)

theorem evexkm_mxcsr_witness : (stepEvexMaskMod .k1 false .sae (.pgetexp true .l512 z1 z2) s 0).mxcsr = s.mxcsr :=
  Z31.evexkm_mxcsr .k1 false .sae (.pgetexp true .l512 z1 z2) s 0 (by decide)

theorem evexkm_flagged_bcst_halts_witness :
    (stepEvexMaskMod .k1 true .bcst (.parithm .mul false .l512 z1 z2 {}) s 0).stopped = true :=
  Z31.evexkm_flagged_bcst_halts .k1 true (.parithm .mul false .l512 z1 z2 {}) s 0 (by decide)

/-- The default state with the denormal `0x00400000` in lane 0 of register 2. -/
private abbrev sDen : Cpu := s.setZmmEvex .l512 z2 0x00400000

theorem bound14_halts_witness : (stepEvex (.pbound14 false false .l128 z1 z2) sDen 0).stopped = true :=
  C10b.bound14_halts false false .l128 z1 z2 sDen 0 (by decide)

/-- Two binary32 lanes, each `1.0`. -/
theorem bound14Vec_lanes_witness :
    0x3F8000003F800000 < 2 ^ ((if false then 64 else 32) * 2) ∧ ∀ j, j < 2 →
      lane14 false false (0x3F8000003F800000 / 2 ^ ((if false then 64 else 32) * j) % 2 ^ (if false then 64 else 32))
        = some (0x3F8000003F800000 / 2 ^ ((if false then 64 else 32) * j) % 2 ^ (if false then 64 else 32)) :=
  bound14Vec_lanes false false 0x3F8000003F800000 2 0x3F8000003F800000 (by decide)

theorem rcp14Canon32_within_witness : rcp14Within32 0x3F800000 (rcpCanon 0x3F800000) = true :=
  rcp14Canon32_within 0x3F800000 (by decide) (by decide) (by decide)

theorem rcp14Canon64_within_witness : rcp14Within64 0x3FF0000000000000 (rcp14Canon64 0x3FF0000000000000) = true :=
  rcp14Canon64_within 0x3FF0000000000000 (by decide) (by decide) (by decide)

theorem rsqrt14Canon32_within_witness : rsqrt14Within32 0x3F800000 (rsqrtCanon 0x3F800000) = true :=
  rsqrt14Canon32_within 0x3F800000 (by decide) (by decide)

theorem rsqrt14Canon64_within_witness : rsqrt14Within64 0x3FF0000000000000 (rsqrt14Canon64 0x3FF0000000000000) = true :=
  rsqrt14Canon64_within 0x3FF0000000000000 (by decide) (by decide)

end Z3Witness

/-- D651: two flag records that differ in AF and DF alone give every condition one value. -/
theorem cc_eval_reads_five_witness (c : Cc) (f : Flags) : c.eval f = c.eval { f with af := !f.af, df := !f.df } :=
  cc_eval_reads_five c f _ rfl rfl rfl rfl rfl

/-! ### D638 — the alignment statements that no set AS row applies: a state where every hypothesis of each holds. -/

/-- RBX is 0 in the default state, so `[RBX + 8]` is unaligned at every EVEX length. -/
private def ea8 : Ea := { base := some .rbx, disp := 8 }

theorem evexload_unaligned_faults_witness :
    step ⟨.evex (.load .dqa64 .l512 (.hi .x1) ea8), 7⟩ {} = ({} : Cpu).halt (.byDesign
      "an aligned EVEX move at an address that is not a multiple of its length (#GP(0))") :=
  evexload_unaligned_faults .dqa64 .l512 (.hi .x1) ea8 rfl rfl rfl rfl (by decide)

theorem evexstore_unaligned_faults_witness :
    step ⟨.evex (.store .ntdq .l128 ea8 (.hi .x1)), 7⟩ {} = ({} : Cpu).halt (.byDesign
      "an aligned EVEX move at an address that is not a multiple of its length (#GP(0))") :=
  evexstore_unaligned_faults .ntdq .l128 (.hi .x1) ea8 rfl rfl rfl (by decide)

theorem vload_store_only_other_reason_witness :
    step ⟨.vload .ntdq .x1 ea8, 5⟩ {} = ({} : Cpu).halt (.illegalOperands s!"{VMovKind.ntdq.mnemonic} has no load form") :=
  vload_store_only_other_reason .x1 ea8 rfl rfl

theorem vbinm_not_taken_other_reason_witness :
    step ⟨.vbinm .shufb .x1 ea8, 5⟩ {} = ({} : Cpu).halt (.illegalOperands s!"xmm {VBinKind.shufb.mnemonic}") :=
  Batch15.vbinm_not_taken_other_reason .shufb .x1 ea8 rfl rfl rfl

/-! ### T1 and T2 of system mode, and row 384 (D636, D637, D652): each general theorem applied at a state that meets its hypotheses. -/

/-- T1: a user process (`{}`), and the same at ring 0. -/
theorem system_mode_witnesses :
    (step ⟨.sysflag .pushfq, 1⟩ {}).flags = {}
      ∧ (step ⟨.sysflag .popfq, 1⟩ {}).rip = 1
      ∧ (step ⟨.sysflag .popfq, 1⟩ { mem := Mem.empty.writeSize .q 0 0x100 }).rip = 0
      ∧ (step ⟨.sysflag .cli, 1⟩ { sys := { cpl := 0 } }).sys.if_ = false
      ∧ (step ⟨.sysflag .sti, 1⟩ { sys := { cpl := 0, if_ := false } }).sys.if_ = true
      ∧ (step ⟨.sysflag .cli, 1⟩ {}).rip = 0
      ∧ (step ⟨.sysflag .sti, 1⟩ {}).rip = 0
      ∧ (step ⟨.hlt, 1⟩ {}).rip = 0
      ∧ (step ⟨.hlt, 1⟩ { sys := { cpl := 0 } }).rip = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step_pushfq rfl]
  · rw [step_popfq rfl (by decide) (by decide)]; rfl
  · rw [step_popfq_refuses rfl (Or.inl (by decide))]
  · rw [step_cli rfl (by decide)]
  · rw [step_sti rfl (by decide)]
  · rw [step_cli_faults rfl (by decide)]
  · rw [step_sti_faults rfl (by decide)]
  · rw [step_hlt_faults rfl (by decide)]
  · rw [step_hlt_waits rfl rfl]; rfl

/-- The image and the record: the round trips, and what ring 3 keeps. -/
theorem flags_image_witnesses (v : BitVec 64) :
    Flags.ofImage (rflagsImage { cf := true, of := true } {}) = { cf := true, of := true }
      ∧ ({ cpl := 0 } : Sys).popf (rflagsImage {} ⟨0, 2, false, true, false⟩) = ⟨0, 2, false, true, false⟩
      ∧ (({} : Sys).popf v).if_ = true :=
  ⟨Flags.ofImage_rflagsImage _ _, Sys.popf_rflagsImage _ _ _ rfl rfl, (Sys.popf_keeps {} v (by decide)).2 (by decide)⟩

/-- T2: no draw moves a flag but `rdrand`'s and `rdseed`'s, and those leave DF. -/
theorem draw_witnesses :
    (step ⟨.env .rdtsc, 2⟩ {}).flags = {}
      ∧ (step ⟨.env .rdtscp, 3⟩ {}).flags = {}
      ∧ (step ⟨.env .cpuid, 2⟩ {}).flags = {}
      ∧ (step ⟨.env .xgetbv, 3⟩ {}).flags = {}
      ∧ (step ⟨.env (.rdrand .q .rax), 4⟩ { flags := { df := true } }).flags.df = true
      ∧ (step ⟨.env (.rdseed .q .rax), 4⟩ { flags := { df := true } }).flags.df = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step_rdtsc rfl]; rfl
  · rw [step_rdtscp rfl]; rfl
  · rw [step_cpuid rfl]; rfl
  · rw [step_xgetbv rfl (by decide)]; rfl
  · rw [step_rdrand .q .rax rfl (by decide)]; rfl
  · rw [step_rdseed .q .rax rfl (by decide)]; rfl

theorem draw32_witnesses (s : Cpu) :
    (s.draw32 .rax).mem = s.mem ∧ ((s.draw32 .rax).regs.get .rax).getLsbD 40 = false
      ∧ (s.draw32 .rax).regs.get .rbx = s.regs.get .rbx
      ∧ (({} : Cpu).drawFlagged .w .rsi).regs = ({} : Cpu).regs.set .rsi (Value.writeView .w 0 0) :=
  ⟨by rw [draw32_frame], draw32_high s .rax 40 (by decide), draw32_other s (by decide), drawFlagged_no_carry {} .w .rsi rfl⟩

theorem mm_writes_touch_x87_witness : (step ⟨.mmabs .m0 .m1, 3⟩ {}).mmx.fpTag = 0 :=
  (mm_writes_touch_x87 .m0 .m1 .rax { base := some .rbx } 0 rfl rfl _ (by simp)).1

/-! ## D642 (row 309, Stage 3a): x87 X1 undefined condition codes C0, C2, C3 (Fork 1)

SDM Vol. 1 Table 8-1 leaves C0 (bit 8), C2 (bit 10), and C3 (bit 14) undefined after X1 forms
such as `fld st(0)`, while C1 (bit 9) and the pushed 80-bit register value are defined. -/

/-- `fld st(0)`: C0 (bit 8 of `fswFull`) differs under `Oracle.zero` vs `oneOracle`. -/
theorem x87_fld_c0_undefined :
    let pre (o : Oracle) : Cpu :=
      { mmx := { mm0 := 0x8000000000000000, fpTag := 0xFFFC, fpTop := 0 },
        x87 := { hi0 := 0x3FFF, fcw := 0x037F, fsw := 0 },
        oracle := o }
    ((step ⟨.x87 (.fldSt 0), 2⟩ (pre Oracle.zero)).fswFull.getLsbD 8) ≠
    ((step ⟨.x87 (.fldSt 0), 2⟩ (pre oneOracle)).fswFull.getLsbD 8) := by
  decide

/-- `fld st(0)`: C1 (bit 9), the pushed 80-bit value at R7, and TOP are oracle-independent. -/
theorem x87_fld_defined_oracle_independent :
    let pre (o : Oracle) : Cpu :=
      { mmx := { mm0 := 0x8000000000000000, fpTag := 0xFFFC, fpTop := 0 },
        x87 := { hi0 := 0x3FFF, fcw := 0x037F, fsw := 0x0200 },
        oracle := o }
    let a := step ⟨.x87 (.fldSt 0), 2⟩ (pre Oracle.zero)
    let b := step ⟨.x87 (.fldSt 0), 2⟩ (pre oneOracle)
    (a.fswFull.getLsbD 9, a.mmx.mm7, a.x87.hi7, a.mmx.fpTop) =
    (b.fswFull.getLsbD 9, b.mmx.mm7, b.x87.hi7, b.mmx.fpTop) := by
  decide

/-- D643 / Fork 3 nonvacuity: `fnstenv` bytes 12..27 (FIP/FCS/FOP/FDP/FDS) come from the oracle
(this is the one place in x86lean where the oracle reaches memory), while bytes 0..11 (pre-masking
FCW, full FSW, recomputed 16-bit FTW, and their `0xFFFF` upper halves) are oracle-independent. -/
theorem x87_fnstenv_ptr_undefined :
    let ea : Ea := { base := some .rbx }
    let pre (o : Oracle) : Cpu :=
      { regs := ({} : Regs).set .rbx 0x1000,
        mmx := { mm0 := 0x8000000000000000, fpTag := 0xFFFC, fpTop := 0 },
        x87 := { hi0 := 0x3FFF, fcw := 0x037D, fsw := 0x0002 },
        oracle := o }
    let a := step ⟨.x87 (.fnstenv ea), 2⟩ (pre Oracle.zero)
    let b := step ⟨.x87 (.fnstenv ea), 2⟩ (pre oneOracle)
    a.readMem .q 0x100c ≠ b.readMem .q 0x100c ∧
    a.readMem .d 0x1000 = b.readMem .d 0x1000 ∧
    a.readMem .d 0x1004 = b.readMem .d 0x1004 ∧
    a.readMem .d 0x1008 = b.readMem .d 0x1008 := by
  decide

end X86.Tests
