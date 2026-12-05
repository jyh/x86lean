/-
# Tests.CoverageMmx — the MMX twins of processor-refereed rows (D405)

`X86.mmxTwinTable` is a population beside `tableP0`, `siliconTable` and `vexTable`, in a module of its own as
`Tests.CoverageVex` is, so the main table's theorems and figures do not move. The statements below are the table's
bookkeeping: its size, distinct rows, that each row's XMM form is a `siliconTable` row and not a main-table row, and that
the rows and `mmxTwinVectors` name each other exactly.
-/
import X86
import Tests.Vectors

namespace X86.Tests.CoverageMmx
open X86 X86.Tests

def twinMnemonics : List String := mmxTwinTable.map (·.mnemonic)

theorem mmx_twin_table_size : mmxTwinTable.length = 13 := by decide

theorem mmx_twin_rows_distinct : twinMnemonics.eraseDups.length = mmxTwinTable.length := by decide

-- ⭐ D436: `tableP0` passed the default recursion depth for this `decide` at its 235 rows (D436 §19); scoped here at
-- D428's value, as its siblings are.
set_option maxRecDepth 4000 in
/-- No twin's mnemonic is a main-table row: a main-table mnemonic's MMX form is `mmxTable`'s. -/
theorem mmx_twins_are_not_main_rows :
    (twinMnemonics.all fun m => !(tableP0.any (·.mnemonic == m))) = true := by
  decide

-- ⭐ D428: the same `siliconTable` scan as `mmx_rows_are_main_rows`, which EXCEEDED the default depth at D428's rows; this
-- one had not yet, and is scoped in the same act (D428 §8).
set_option maxRecDepth 4000 in
/-- Each twin's mnemonic is a processor-refereed row (the D405 split). D409's five MMX-only mnemonics were the exception
(no XMM row in any table, twins BY NAME, D409 §2) until D419 gave each an XMM row on a processor's word, so the exception
list is now EMPTY. It stays an equation over the table, so a twin added without a silicon row reds it. -/
theorem mmx_twins_are_silicon_rows :
    twinMnemonics.filter (fun m => !(siliconTable.any (·.mnemonic == m))) = [] := by
  decide

/-- ⭐ D409 — THE XMM GATE AND THE MMX GATE, on the six: all six are taken at `%mm`, and (⭐ D419) all six at `%xmm`, the
five D409 refused there now processor-refereed rows beside packssdw's. -/
theorem d409_gates :
    [VBinKind.packssdw, .packsswb, .addusb, .addusw, .addsb, .subsb].all (·.mmxTaken)
      && [VBinKind.packssdw, .packsswb, .addusb, .addusw, .addsb, .subsb].all (·.xmmTaken) := by
  decide

theorem mmx_twin_rows_have_vectors :
    (twinMnemonics.all fun m => mmxTwinVectors.any (·.mnemonic == m)) = true := by decide

theorem mmx_twin_vectors_have_rows :
    (mmxTwinVectors.all fun v => twinMnemonics.contains v.mnemonic) = true := by decide

/-! ## D405 §6 — the MMX forms of main-table mnemonics (`X86.mmxTable`)

The 23 rows D404 d1 and d2 had written into `tableP0`'s shapes column, moved to a table of their own so that
`Tests.Coverage`'s `memDestSweep`, which reads that column character by character, returns to its base cost. -/

def mmxMnemonics : List String := mmxTable.map (·.mnemonic)

theorem mmx_table_size : mmxTable.length = 31 := by decide

theorem mmx_rows_distinct : mmxMnemonics.eraseDups.length = mmxTable.length := by decide

-- ⭐ D428: `siliconTable` passed the default recursion depth for this `decide` at its 11 rows (D428 §8); scoped here.
set_option maxRecDepth 4000 in
/-- Each row's mnemonic is a main-table row and not a processor-refereed one: the row is the MMX form of a differential
mnemonic, and the twins of the processor-refereed ones are `mmxTwinTable`'s. -/
theorem mmx_rows_are_main_rows :
    (mmxMnemonics.all fun m => tableP0.any (·.mnemonic == m) && !(siliconTable.any (·.mnemonic == m))) = true := by
  decide

set_option maxRecDepth 40000 in  -- `Tests.Coverage`'s file-wide value, scoped here
/-- ⭐ D406 K1: the mnemonics of the packed MMX vectors of `vectors` (`mmbin`, `mmbinm`, `mmshifti`, and D416's `mmshiftx`,
`mmshiftm`), read ONCE. The two
theorems below used to scan `vectors` themselves, and `mmx_rows_have_vectors` did it once PER ROW (rows × vectors), so
D406's 8 rows and 16 vectors cost the unit +1,505 ms against a 310 ms budget on katmai (K1, 6a12679 → ce83341): +35 %,
the rows × vectors ratio. Both now read this one linear pass. -/
def mmxVectorMnemonics : List String :=
  vectors.filterMap (fun v => match v.instr.op with
    | .mmbin .. | .mmbinm .. | .mmshifti .. | .mmshiftx .. | .mmshiftm .. => some v.mnemonic
    | _ => none)

set_option maxRecDepth 40000 in  -- the same scoped value
/-- Every packed MMX vector of `vectors` names a row of this table. -/
theorem mmx_vectors_have_rows :
    mmxVectorMnemonics.all (fun m => mmxMnemonics.contains m) = true := by decide

set_option maxRecDepth 40000 in  -- the same scoped value
/-- …and every row has a packed MMX vector in `vectors`. -/
theorem mmx_rows_have_vectors :
    mmxMnemonics.all (fun m => mmxVectorMnemonics.contains m) = true := by decide

/-! ## D407 — the MMX forms refereed by a processor (`X86.mmxSilTable`)

Neither reference model executes these NP forms, so no `vectors` entry carries them; their rows are `Tests.AnchorsMmxSil`'s. -/

def mmxSilMnemonics : List String := mmxSilTable.map (·.mnemonic)

theorem mmx_sil_table_size : mmxSilTable.length = 22 := by decide

theorem mmx_sil_rows_distinct : mmxSilMnemonics.eraseDups.length = mmxSilTable.length := by decide

-- ⭐ D436: the same `tableP0` scan, past the default depth at 235 rows (D436 §19); scoped at D428's value.
set_option maxRecDepth 4000 in
/-- No D407 row is one of D404's or D405's MMX rows: one referee per MMX row. And the main table shares a mnemonic with
exactly ONE of them, `pmovmskb` (D411): its XMM form is differential (P2 batch 23) and its MMX form is processor-refereed. Two
rows, two referees, one per row. The census files the MMX form under its own name `mm:pmovmskb`, so the XMM row stays covered.
Stated as an equation, so a second overlap reds here before the census meets it. -/
theorem mmx_sil_rows_are_not_differential :
    (mmxSilMnemonics.all fun m => !(mmxMnemonics.contains m) && !(twinMnemonics.contains m)) = true
      ∧ mmxSilMnemonics.filter (fun m => tableP0.any (·.mnemonic == m)) = ["pmovmskb"] := by decide

/-- ⭐ D410 — the `emms` anchor: from a TOUCHED state (tag 0, all valid) with TOP 3 and a value in mm0, `emms` gives the all-empty
tag word and TOP 0, and keeps the register. A touching model reads tag 0 here; a model that kept TOP (x86isa's handler, and
D410 §1's first reading) reads TOP 3. -/
theorem emms_anchor :
    let s : Cpu := { mmx := { mm0 := 0x0123456789abcdef, fpTag := 0, fpTop := 3 } }
    let t := step ⟨.emms, 2⟩ s
    t.mmx.fpTag = 0xFFFF ∧ t.mmx.fpTop = 0 ∧ t.getMm .m0 = 0x0123456789abcdef ∧ t.stopped = false := by
  decide

/-! ## D416 — the MMX shifts by a register count, pinned at counts no pre-state reaches

D416 §7 prediction 4′: `mmxPattern` gives no MMX register an in-range count, so x86isa referees the register form only at
saturating counts (and 0). These pin the in-range lanes and the whole-64-bit count by the SDM rule (COUNT := SRC), by `decide`. -/

/-- psrad mm0, mm1 at count 3: each dword shifts in its own sign bit. -/
theorem d416_psrad_reg_count3 :
    let s : Cpu := { mmx := { mm0 := 0x800000007FFFFFFF, mm1 := 3 } }
    (step ⟨.mmshiftx .sra .w32 .m0 .m1, 3⟩ s).getMm .m0 = 0xF00000000FFFFFFF := by
  decide

/-- psrlw at count 15 keeps each word's top bit; at 16 (= w) every word is zero. -/
theorem d416_psrlw_reg_count15_16 :
    let s15 : Cpu := { mmx := { mm0 := 0xFFFF8000FFFF0001, mm1 := 15 } }
    let s16 : Cpu := { mmx := { mm0 := 0xFFFF8000FFFF0001, mm1 := 16 } }
    (step ⟨.mmshiftx .srl .w16 .m0 .m1, 3⟩ s15).getMm .m0 = 0x0001000100010000 ∧
    (step ⟨.mmshiftx .srl .w16 .m0 .m1, 3⟩ s16).getMm .m0 = 0 := by
  decide

/-- psllq at count 63 moves bit 0 to bit 63; at 64 the quadword is zero. -/
theorem d416_psllq_reg_count63_64 :
    let s63 : Cpu := { mmx := { mm0 := 1, mm1 := 63 } }
    let s64 : Cpu := { mmx := { mm0 := 1, mm1 := 64 } }
    (step ⟨.mmshiftx .sll .w64 .m0 .m1, 3⟩ s63).getMm .m0 = 0x8000000000000000 ∧
    (step ⟨.mmshiftx .sll .w64 .m0 .m1, 3⟩ s64).getMm .m0 = 0 := by
  decide

/-- The count is the WHOLE 64-bit source: 0x0000000100000003 saturates pslld, where a low-byte or a low-32-bit reading would
shift by 3 (D416 arms (a) and (f)). -/
theorem d416_pslld_reg_count_high_bits :
    let s : Cpu := { mmx := { mm0 := 0x0000000100000001, mm1 := 0x0000000100000003 } }
    (step ⟨.mmshiftx .sll .w32 .m0 .m1, 3⟩ s).getMm .m0 = 0 := by
  decide

end X86.Tests.CoverageMmx
