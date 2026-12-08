/-
# Tests.CoverageVex — V3 (D341): the VEX.128 twins' table, held against its vectors and the main table

`X86.vexTable` is a third population beside `tableP0` and `siliconTable`, in a module of its own so
its kernel cost is a NEW unit (`scripts/kernel_ceilings.txt`): as rows of `tableP0` the 33 twins
moved `Tests.Coverage`, whose table theorems are quadratic in the row count, by +5,300 ms (D341).

The checks, each linear in the main table or confined to the 33:
1. the VEX rows are distinct;
2. no VEX mnemonic is a mnemonic of `tableP0` or of `siliconTable`;
3. every VEX row names its legacy TWIN, the twin is a row of `tableP0`, and the VEX mnemonic is
   the twin's spelling with a `v` in front;
4. every VEX row has a vector in `vexVectors`, and every `vexVectors` mnemonic is a VEX row;
5. no `vexVectors` mnemonic is a mnemonic of `vectors` (so the main table's figures are untouched).

LANE. Personal lane, public sources only.
-/
import X86
import Tests.Vectors

namespace X86.Tests.CoverageVex
open X86 X86.Tests

def vexMnemonics : List String := vexTable.map (·.row.mnemonic)

/-- The VEX table has 35 rows: the 33 twins x86isa executes, as D339 measured, (D369) `vzeroupper`, the one VEX-only
row (`vexNoTwin`), and (D441 §13) `vpcmpeqq`, whose legacy twin x86isa refuses (`vexTwinRefused`). -/
theorem vex_table_size : vexTable.length = 35 := by decide

/-- 1. The rows are distinct. -/
theorem vex_rows_distinct : vexMnemonics.eraseDups.length = vexTable.length := by decide

-- ⭐ D428: `siliconTable` passed the default recursion depth for this `decide` at its 11 rows (D428 §8); scoped here, as
-- `Tests.Coverage`'s file-wide value is.
set_option maxRecDepth 4000 in
/-- 2. No VEX row is a row of either other table. -/
theorem vex_rows_not_in_other_tables :
    (vexMnemonics.all fun m =>
      !(tableP0.any (·.mnemonic == m)) && !(siliconTable.any (·.mnemonic == m))) = true := by
  decide

-- ⭐ D432: `tableP0` passed the default recursion depth for this `decide` at its 202 rows (ldmxcsr and stmxcsr, D432 §12);
-- scoped here at D428's value for its sibling above.
set_option maxRecDepth 4000 in
/-- 3. Every VEX row names its legacy twin; the twin is a row of `tableP0`; and the VEX mnemonic is
the twin's spelling with a `v` in front — OR (D369) the row is declared VEX-only in `vexNoTwin` and names no
twin — OR (D441 §13) the row is declared in `vexTwinRefused`, names its twin with the `v` rule, and that twin is NOT a
row of `tableP0` (so the declaration goes red the day the twin gains a row).  An unlisted row with no twin still fails. -/
theorem vex_twins_are_main_rows :
    (vexTable.all fun r =>
      (tableP0.any (·.mnemonic == r.twin) && r.row.mnemonic == "v" ++ r.twin)
      || (vexNoTwin.contains r.row.mnemonic && r.twin == "")
      || (vexTwinRefused.contains r.row.mnemonic && r.row.mnemonic == "v" ++ r.twin
          && !(tableP0.any (·.mnemonic == r.twin)))) = true := by
  decide

/-- 4. Every VEX row has a vector, and every VEX vector's mnemonic is a VEX row. -/
theorem vex_rows_have_vectors :
    (vexMnemonics.all fun m => vexVectors.any (·.mnemonic == m)) = true := by decide

theorem vex_vectors_have_rows :
    (vexVectors.all fun v => vexMnemonics.contains v.mnemonic) = true := by decide

-- ⚠️ D369: at 41 VEX vectors this `decide` builds at the default depth but FAILS ("maximum recursion depth")
-- under `ku_delta`'s instrumented wrapper (`hb_count … in`), measured on katmai 2026-10-29 (K2 A′, base 87de9ad,
-- head 85a40c5). The repo's idiom for a `decide` at the limit is a raised depth on the one declaration (D-notes
-- on maxRecDepth); 8000 is the value the Anchors files use.
set_option maxRecDepth 8000 in
/-- 5. No VEX vector shares a mnemonic with the main vector table. -/
theorem vex_vectors_not_in_main :
    (vexVectors.all fun v => !(tableP0.any (·.mnemonic == v.mnemonic))) = true := by decide

/-! ### Z1-0 (D481): the two rules that reset ZMM state keep ZMM16-31

x86isa refuses `vzeroall` (D437 §1), so no differential case can see what it does to ZMM16-31, and Z1-0's record
carries no ZMM16-31 channel (D481 §5). These two are the check instead: SDM Vol. 2C, VZEROALL and VZEROUPPER, leave
ZMM16-31 unmodified. A `vzeroall` that rebuilt `xmm` from `{}` (the rule before Z1-0) fails the first. -/
theorem z1_vzeroall_keeps_zext (s : Cpu) (len : Nat) :
    (step ⟨.vex .vzeroall, len⟩ s).xmm.zext = s.xmm.zext := by
  simp [step, Op.lockIllegal, Op.anyLocked, VexOp.anyLocked, Cpu.setRip]
  split <;> rfl

theorem z1_vzeroupper_keeps_zext (s : Cpu) (len : Nat) :
    (step ⟨.vex .vexzeroupper, len⟩ s).xmm.zext = s.xmm.zext := by
  simp [step, Op.lockIllegal, Op.anyLocked, VexOp.anyLocked, Cpu.setRip]
  split <;> rfl

end X86.Tests.CoverageVex
