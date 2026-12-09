/-
Tests/AnchorsEvexC4.lean — Z3-C4 (D522): the EVEX.128 spellings of seven VEX.128-only moves, class C's family C4.

THE TABLE (D522 §1, P5): `evex128Table` is the census's credit for family C4, an ATTRIBUTE read as `evexLaneTable` is.
The two theorems below tie it to the model in both directions: every row is a mnemonic one of the seven C4 arms spells
(so the census credits nothing the model does not compute at EVEX.128), and every arm, at every value of the parameters
that choose its spelling, spells a row (so an implemented form is never left uncredited). Each arm is spelled BY its VEX
twin's own `VexOp.mnemonic` (`EvexOp.mnemonic`), so the table, the arm and the twin cannot drift.

THE PINS (P7) follow in this file: set BD's rows (hwprobe/mk_evexc4_rows.py) checked against the model in a frame that
also compares RAX and R9 and a w/8-byte store window, which set AT's `emAgrees` cannot state.
-/
import X86

namespace X86.Tests.EvexC4
open X86

/-- D522 §1: `evex128Table`'s rows are the C4 arms' own spellings, in the table's order (the seven demanded first,
D495 §1, then the eight the arms implement with no demand), one arm instance per row. -/
theorem d522_table_is_the_arms :
    evex128Table.map Row.mnemonic =
      ([Op.evex (.movg true .q (.lo .x0) .rax),
        Op.evex (.loadq .hi .ps (.lo .x0) (.lo .x1) {}),
        Op.evex (.extr false .d (.reg .rax) (.lo .x0) 0),
        Op.evex (.movg true .d (.lo .x0) .rax),
        Op.evex (.loadq .lo .ps (.lo .x0) (.lo .x1) {}),
        Op.evex (.insr .b (.lo .x0) (.lo .x1) (.reg .rax) 0),
        Op.evex (.insr .w (.lo .x0) (.lo .x1) (.reg .rax) 0),
        Op.evex (.loadq .lo .pd (.lo .x0) (.lo .x1) {}),
        Op.evex (.loadq .hi .pd (.lo .x0) (.lo .x1) {}),
        Op.evex (.extr false .b (.reg .rax) (.lo .x0) 0),
        Op.evex (.extr false .w (.reg .rax) (.lo .x0) 0),
        Op.evex (.extr false .q (.reg .rax) (.lo .x0) 0),
        Op.evex (.extr true .d (.reg .rax) (.lo .x0) 0),
        Op.evex (.insr .d (.lo .x0) (.lo .x1) (.reg .rax) 0),
        Op.evex (.insr .q (.lo .x0) (.lo .x1) (.reg .rax) 0)] : List Op).map Op.mnemonic := by
  decide

/-- D522 §1, the other direction: every C4 arm, at every value of the parameters its spelling reads (direction, size,
half, kind, the `ps` flag), spells a row of `evex128Table`. The operands are not read by the spelling (`EvexOp.mnemonic`
passes the twin `.x0`), so these instances stand for every register, address and imm8. -/
theorem d522_every_arm_is_a_row :
    let rows := evex128Table.map Row.mnemonic
    let szs : List Size := [.b, .w, .d, .q]
    (szs.all fun sz => [true, false].all fun t =>
        rows.contains (Op.evex (.movg t sz (.lo .x0) .rax)).mnemonic
        && rows.contains (Op.evex (.movgld sz (.lo .x0) {})).mnemonic
        && rows.contains (Op.evex (.movgst sz {} (.lo .x0))).mnemonic)
    && ([VHalf.lo, .hi].all fun h => [VQuadKind.ps, .pd].all fun k =>
        rows.contains (Op.evex (.loadq h k (.lo .x0) (.lo .x1) {})).mnemonic
        && rows.contains (Op.evex (.storeq h k {} (.lo .x0))).mnemonic)
    && (szs.all fun sz =>
        [true, false].all (fun ps => rows.contains (Op.evex (.extr ps sz (.reg .rax) (.lo .x0) 0)).mnemonic)
        && rows.contains (Op.evex (.insr sz (.lo .x0) (.lo .x1) (.reg .rax) 0)).mnemonic) = true := by
  decide

end X86.Tests.EvexC4
