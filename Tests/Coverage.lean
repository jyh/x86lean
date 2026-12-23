/-
# Tests.Coverage — the coverage table cannot drift from the model

Plan v1 §3.2: coverage is "a generated table, never prose".  A generated table
can still LIE, in two directions, and both are checked here:

* a row for a form the model no longer has (the table over-claims);
* a form the model has with no row (the table under-reports, which sounds
  harmless and is not — it means the tier and the decode-trust columns are
  silent about a form somebody may be relying on).

The usual coverage-claim failure is the first, and the usual test only catches
the second.  Both directions are `decide`d below.

A THIRD check, which is the one that would actually have caught a real drift:
every mnemonic in the table must appear in the DIFFERENTIAL VECTOR TABLE.  A row
claiming `T-exact` for a form that no vector ever executes is a claim backed by
nothing.

LANE. Personal lane, public sources only.
-/
import X86
import Tests.Vectors
import Tests.VectorRuns

namespace X86.Tests
open X86

/-! ⚠️ `maxRecDepth` bounds the ELABORATOR's own recursion, and the checks in
this file walk the whole vector table — 260 entries at batch 5 and growing every
batch — so the default is exceeded by the honest checks rather than by anything
clever.  It changes NOTHING about what is proved and nothing about the axioms a
proof rests on: `scripts/axiom_gate.sh` runs over this development unchanged and
still reports exactly `propext`, `Classical.choice` and `Quot.sound`.

It is set once here rather than sprinkled per theorem, because a limit that has
to be raised again at every batch is a property of the file, not of a line. -/
set_option maxRecDepth 40000

/-! ### Names compared as numbers (D626)

The theorems below ask, of every name of one table, whether it is in another. By strings that was 72 s of this module's 108: the kernel compares two
strings character by character, and one theorem alone asks 298,656 pairs. `findName` gives the same answer and asks a bit of one big number first. -/

/-- A number for a name: its bytes. Nothing below needs two names to have different numbers. -/
def nameKey (s : String) : Nat := s.toUTF8.data.toList.foldl (fun k c => k * 256 + c.toNat) 0
def nameSlot (s : String) : Nat := nameKey s % 1000003
/-- One number with a bit set for every name of the list. -/
def nameBits (l : List String) : Nat := l.foldr (fun s b => b ||| (1 <<< nameSlot s)) 0
/-- Is `m` in `l`: no if its bit is not set; else by the strings, at the names whose number is `m`'s. -/
def findName (l : List String) (m : String) : Bool :=
  (nameBits l).testBit (nameSlot m) && l.any fun a => bif Nat.beq (nameKey a) (nameKey m) then a == m else false

theorem nameBits_of_mem {l : List String} {m : String} (h : m ∈ l) : (nameBits l).testBit (nameSlot m) = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [nameBits, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with e | e
    · right; subst e; simp [Nat.testBit_shiftLeft]
    · left; exact ih e

/-- ⭐ For every list and every name. -/
theorem contains_eq_findName (l : List String) (m : String) : l.contains m = findName l m := by
  by_cases h : m ∈ l
  · have hc : l.contains m = true := by simpa using h
    have hf : (l.any fun a => bif Nat.beq (nameKey a) (nameKey m) then a == m else false) = true :=
      List.any_eq_true.mpr ⟨m, h, by simp⟩
    rw [hc, findName, nameBits_of_mem h, hf]; rfl
  · have hc : l.contains m = false := by simpa using h
    have hf : (l.any fun a => bif Nat.beq (nameKey a) (nameKey m) then a == m else false) = false := by
      rw [List.any_eq_false]; intro a ha
      have hne : a ≠ m := fun e => h (e ▸ ha)
      cases Nat.beq (nameKey a) (nameKey m) <;> simp [hne]
    rw [hc, findName, hf, Bool.and_false]

theorem anyRow_eq_findName (T : List Row) (m : String) : (T.any (·.mnemonic == m)) = findName (T.map Row.mnemonic) m := by
  rw [← contains_eq_findName]
  induction T with
  | nil => rfl
  | cons r t ih => rw [List.any_cons, ih, List.map_cons, List.contains_cons, Bool.beq_comm]

/-- No name of the list is found in what follows it. -/
def distinctNames : List String → Bool
  | [] => true
  | a :: t => !findName t a && distinctNames t

theorem eraseDups_of_distinctNames {l : List String} (h : distinctNames l = true) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [distinctNames, Bool.and_eq_true] at h
    have ha : a ∉ t := by simpa [← contains_eq_findName] using h.1
    have hf : t.filter (fun b => !b == a) = t :=
      List.filter_eq_self.mpr fun b hb => by
        have hne : b ≠ a := fun e => ha (by rw [← e]; exact hb)
        simp [hne]
    rw [List.eraseDups_cons, hf, ih h.2]

/-- Every mnemonic the coverage table names is one the AST roster names. -/
theorem table_mnemonics_subset_roster :
    (tableP0.map Row.mnemonic).all (fun m => rosterP0.contains m) = true := by
  simp only [contains_eq_findName]; decide +kernel

/-- And every mnemonic in the roster has a row: no silent omission. -/
theorem roster_covered_by_table :
    rosterP0.all (fun m => (tableP0.map Row.mnemonic).contains m) = true := by
  simp only [contains_eq_findName]; decide +kernel

/-- The table has exactly one row per implemented mnemonic, and no duplicates.
The count is `rosterSize` rather than a literal, so this theorem and
`roster_size_matches` below cannot drift apart (twenty-two when P1 batch 2
added `adc` and `sbb`; `rosterSize` is the count now). -/
theorem table_row_count : tableP0.length = rosterSize := by decide

theorem table_rows_distinct :
    (tableP0.map Row.mnemonic).eraseDups.length = tableP0.length := by
  rw [eraseDups_of_distinctNames (by decide +kernel), List.length_map]

theorem roster_size_matches : rosterP0.length = rosterSize := by decide

/-- ⭐ D330 (W1b): a form refereed by a PROCESSOR is never also claimed as
differentially tested.  `siliconTable`'s mnemonics are in neither `tableP0` nor
`rosterP0`, and every one of them is a mnemonic `step` implements (the one-row
list is checked against a constructor below, so a row for a form the AST cannot
produce fails here). -/
theorem silicon_rows_are_not_differential_rows :
    siliconTable.all (fun r => !(tableP0.map Row.mnemonic).contains r.mnemonic
      && !rosterP0.contains r.mnemonic) = true := by
  simp only [contains_eq_findName]; decide +kernel

theorem silicon_rows_name_ast_mnemonics :
    siliconTable.map Row.mnemonic = [(Op.mulx .q .rdx .rax (.reg .rcx)).mnemonic,
      -- D334 (W1c): one AST constructor (or constructor and key) per row.
      (Op.andn .q .rax .rdx (.reg .rcx)).mnemonic, (Op.bextr .q .rax (.reg .rcx) .rdx).mnemonic,
      (Op.blsx true .q .rax (.reg .rcx)).mnemonic, (Op.blsx false .q .rax (.reg .rcx)).mnemonic,
      (Op.bzhi .q .rax (.reg .rcx) .rdx).mnemonic, (Op.pbits false .q .rax .rdx (.reg .rcx)).mnemonic,
      (Op.pbits true .q .rax .rdx (.reg .rcx)).mnemonic, (Op.rorx .q .rax (.reg .rcx) 0).mnemonic,
      (Op.movnti .q (.mem { base := some .rbx }) .rax).mnemonic,
      -- D336 (V1b): PSHUFB, PALIGNR, and PINSR/PEXTR at each width (one row per mnemonic).
      (Op.vshufb .x0 .x1).mnemonic, (Op.valignr .x0 .x1 0).mnemonic,
      (Op.vinsr .d .x0 (.reg .rcx) 0).mnemonic, (Op.vinsr .q .x0 (.reg .rcx) 0).mnemonic,
      (Op.vextr false .d (.reg .rax) .x1 0).mnemonic, (Op.vextr false .q (.reg .rax) .x1 0).mnemonic,
      -- D335 (V1a): one `VBinKind` kind per row, on `Op.vbin`.
      (Op.vbin .maddwd .x0 .x1).mnemonic, (Op.vbin .maddubsw .x0 .x1).mnemonic,
      (Op.vbin .mullw .x0 .x1).mnemonic, (Op.vbin .mulhrsw .x0 .x1).mnemonic,
      (Op.vbin .muludq .x0 .x1).mnemonic, (Op.vbin .addsw .x0 .x1).mnemonic,
      (Op.vbin .subusw .x0 .x1).mnemonic, (Op.vbin .subusb .x0 .x1).mnemonic,
      (Op.vbin .maxsw .x0 .x1).mnemonic, (Op.vbin .sadbw .x0 .x1).mnemonic,
      (Op.vbin .packssdw .x0 .x1).mnemonic,
      -- D373: four more `VBinKind` kinds.
      (Op.vbin .minsw .x0 .x1).mnemonic, (Op.vbin .mulhw .x0 .x1).mnemonic,
      (Op.vbin .mulhuw .x0 .x1).mnemonic, (Op.vbin .avgb .x0 .x1).mnemonic,
      -- D338 (V2): one `ShaKind` kind per row, on `Op.vsha`.
      (Op.vsha .msg1 .x1 .x2).mnemonic, (Op.vsha .msg2 .x1 .x2).mnemonic,
      (Op.vsha .rnds2 .x1 .x2).mnemonic,
      -- D342 (V4): AES-NI (legacy and VEX), VPCLMULQDQ and the VEX shuffles.
      (Op.vaes .enc .x1 .x2).mnemonic, (Op.vaes .enclast .x1 .x2).mnemonic,
      (Op.vex (.vexaes .enc .x3 .x1 .x2)).mnemonic, (Op.vex (.vexaes .enclast .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexclmul .x3 .x1 .x2 0)).mnemonic, (Op.vex (.vexshufb .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexalignr .x3 .x1 .x2 0)).mnemonic, (Op.vex (.vexshiftdq true .x3 .x1 0)).mnemonic,
      (Op.vex (.vexshiftdq false .x3 .x1 0)).mnemonic,
      -- D345 (V7): the silicon-refereed VEX twins, one row per mnemonic.
      (Op.vex (.vexshufp .ps .x3 .x1 .x2 0)).mnemonic, (Op.vex (.vexshiftx .sra .w32 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexshiftx .sra .w16 .x3 .x1 .x2)).mnemonic,
      -- D417: the VEX logical shifts, in the table's order (vpsrlw vpsrld vpsrlq vpsllw vpslld vpsllq).
      (Op.vex (.vexshiftx .srl .w16 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexshiftx .srl .w32 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexshiftx .srl .w64 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexshiftx .sll .w16 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexshiftx .sll .w32 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexshiftx .sll .w64 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexparith .add false .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexparith .sub false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexparith .mul false .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .unpcklw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .unpckhw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .unpcklb .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .packuswb .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexmovmskb .b .rax .x1)).mnemonic,
      -- D371: VEX vmovd/vmovq, one row per mnemonic (the table's order).
      (Op.vex (.vexmovg true .d .x3 .rax)).mnemonic, (Op.vex (.vexmovg true .q .x3 .rax)).mnemonic,
      -- D348 (V8b): four D335 kinds' VEX twins, one row per mnemonic.
      (Op.vex (.vexbin .maddwd .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .mulhrsw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .maddubsw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .packssdw .x3 .x1 .x2)).mnemonic,
      -- D350 (V8c): VPBROADCASTD.
      (Op.vex (.vexbcast false .d .x3 .x2)).mnemonic,
      -- D374: the VEX twins of eleven modelled kinds.
      (Op.vex (.vexbin .addsw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .maxsw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .minsw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .subusb .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .sadbw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .mullw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .avgb .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .subusw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .mulhw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .mulhuw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .muludq .x3 .x1 .x2)).mnemonic,
      -- D375: the lane insert and extract, one row per mnemonic.
      (Op.vex (.vexins128 false .x3 .x1 .x2 0)).mnemonic, (Op.vex (.vexins128 true .x3 .x1 .x2 0)).mnemonic,
      (Op.vex (.vexext128 false .x3 .x1 0)).mnemonic, (Op.vex (.vexext128 true .x3 .x1 0)).mnemonic,
      -- D376: movntdqa and the VEX half-moves, one row per mnemonic.
      (Op.vloadnt .x3 { base := some .rbx }).mnemonic,
      (Op.vex (.vexloadq .hi .ps .x3 .x1 { base := some .rbx })).mnemonic,
      (Op.vex (.vexloadq .hi .pd .x3 .x1 { base := some .rbx })).mnemonic,
      (Op.vex (.vexloadq .lo .ps .x3 .x1 { base := some .rbx })).mnemonic,
      (Op.vex (.vexloadq .lo .pd .x3 .x1 { base := some .rbx })).mnemonic,
      -- D379: pabs and pmulld, legacy then VEX, one row per mnemonic.
      (Op.vabs .b .x3 .x1).mnemonic, (Op.vabs .w .x3 .x1).mnemonic, (Op.vabs .d .x3 .x1).mnemonic,
      (Op.vbin .mulld .x3 .x1).mnemonic,
      (Op.vex (.vexabs .b .x3 .x1)).mnemonic, (Op.vex (.vexabs .w .x3 .x1)).mnemonic,
      (Op.vex (.vexabs .d .x3 .x1)).mnemonic, (Op.vex (.vexbin .mulld .x3 .x1 .x2)).mnemonic,
      -- D384: wave E, legacy then VEX, one row per mnemonic.
      (Op.vbin .subsw .x3 .x1).mnemonic, (Op.vbin .avgw .x3 .x1).mnemonic, (Op.vbin .muldq .x3 .x1).mnemonic,
      (Op.vex (.vexbin .subsw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .avgw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .muldq .x3 .x1 .x2)).mnemonic,
      -- D393: wave F, the five VEX unpacks, one row per mnemonic.
      (Op.vex (.vexbin .unpckld .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .unpcklq .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .unpckhb .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .unpckhd .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .unpckhq .x3 .x1 .x2)).mnemonic,
      -- D394: wave G, the VEX scalar floating-point forms, one row per mnemonic.
      (Op.vex (.vexarith .add .d .x3 .x1 .x2)).mnemonic, (Op.vex (.vexarith .add .q .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexarith .sub .d .x3 .x1 .x2)).mnemonic, (Op.vex (.vexarith .sub .q .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexarith .mul .d .x3 .x1 .x2)).mnemonic, (Op.vex (.vexarith .mul .q .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexarith .div .d .x3 .x1 .x2)).mnemonic, (Op.vex (.vexarith .div .q .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexmovs .d .x3 .x1 .x2)).mnemonic, (Op.vex (.vexmovs .q .x3 .x1 .x2)).mnemonic,
      -- D414: part C at xmm, one row per mnemonic.
      (Op.vbin .minub .x0 .x1).mnemonic, (Op.vbin .maxub .x0 .x1).mnemonic, (Op.vbin .minuw .x0 .x1).mnemonic,
      (Op.vbin .maxuw .x0 .x1).mnemonic, (Op.vbin .minsd .x0 .x1).mnemonic, (Op.vbin .maxsd .x0 .x1).mnemonic,
      (Op.vbin .minud .x0 .x1).mnemonic, (Op.vbin .maxud .x0 .x1).mnemonic, (Op.vbin .signb .x0 .x1).mnemonic,
      (Op.vbin .signw .x0 .x1).mnemonic, (Op.vbin .signd .x0 .x1).mnemonic,
      -- D414: set D's VEX twins, one row per mnemonic.
      (Op.vex (.vexbin .minub .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .maxub .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .minuw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .maxuw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .minsd .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .maxsd .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .minud .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .maxud .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .signb .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .signw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .signd .x3 .x1 .x2)).mnemonic,
      -- D415: part D, the legacy narrow widths, then the VEX.128 twins at all four widths, one row per mnemonic.
      (Op.vinsr .b .x0 (.reg .rcx) 0).mnemonic, (Op.vinsr .w .x0 (.reg .rcx) 0).mnemonic,
      (Op.vextr false .b (.reg .rax) .x1 0).mnemonic, (Op.vextr false .w (.reg .rax) .x1 0).mnemonic,
      (Op.vex (.vexinsr .b .x3 .x2 (.reg .rax) 0)).mnemonic, (Op.vex (.vexinsr .w .x3 .x2 (.reg .rax) 0)).mnemonic,
      (Op.vex (.vexinsr .d .x3 .x2 (.reg .rax) 0)).mnemonic, (Op.vex (.vexinsr .q .x3 .x2 (.reg .rax) 0)).mnemonic,
      (Op.vex (.vexextr false .b (.reg .rax) .x1 0)).mnemonic, (Op.vex (.vexextr false .w (.reg .rax) .x1 0)).mnemonic,
      (Op.vex (.vexextr false .d (.reg .rax) .x1 0)).mnemonic, (Op.vex (.vexextr false .q (.reg .rax) .x1 0)).mnemonic,
      -- D419: D409's five at xmm, one row per mnemonic.
      (Op.vbin .addsb .x0 .x1).mnemonic, (Op.vbin .addusb .x0 .x1).mnemonic, (Op.vbin .addusw .x0 .x1).mnemonic,
      (Op.vbin .subsb .x0 .x1).mnemonic, (Op.vbin .packsswb .x0 .x1).mnemonic,
      -- D420: PHADDW/PHADDD at xmm, then their VEX twins, one row per mnemonic.
      (Op.vbin .haddw .x0 .x1).mnemonic, (Op.vbin .haddd .x0 .x1).mnemonic,
      (Op.vex (.vexbin .haddw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .haddd .x3 .x1 .x2)).mnemonic,
      -- D421: the non-temporal stores, legacy then VEX, one row per mnemonic.
      (Op.vstore .ntdq { base := some .rbx } .x1).mnemonic, (Op.vstore .ntps { base := some .rbx } .x1).mnemonic,
      (Op.vex (.vexstore .ntdq { base := some .rbx } .x1)).mnemonic,
      (Op.vex (.vexstore .ntps { base := some .rbx } .x1)).mnemonic,
      -- D422: the VEX twins of D419's five, one row per mnemonic.
      (Op.vex (.vexbin .addsb .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .addusb .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .addusw .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .subsb .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .packsswb .x3 .x1 .x2)).mnemonic,
      -- D423: the `0F 70` group at VEX, one row per mnemonic (vpshufb's row is V4's, its note widened).
      (Op.vex (.vexshuf .d .x3 .x2 0)).mnemonic, (Op.vex (.vexshuf .lw .x3 .x2 0)).mnemonic,
      (Op.vex (.vexshuf .hw .x3 .x2 0)).mnemonic,
      -- D424: vpermq and the two immediate blends, one row per mnemonic.
      (Op.vex (.vexpermq false .x3 .x2 0)).mnemonic, (Op.vex (.vexblend .d .x3 .x1 .x2 0)).mnemonic,
      (Op.vex (.vexblend .w .x3 .x1 .x2 0)).mnemonic,
      -- D425: the broadcasts, one row per mnemonic (`vexbcast` widened by `Size`; the two 128-bit spellings by `fp`).
      (Op.vex (.vexbcast false .b .x3 .x2)).mnemonic, (Op.vex (.vexbcast false .w .x3 .x2)).mnemonic,
      (Op.vex (.vexbcast false .q .x3 .x2)).mnemonic,
      (Op.vex (.vexbcast128m false .x3 { base := some .rbx })).mnemonic,
      (Op.vex (.vexbcast128m true .x3 { base := some .rbx })).mnemonic,
      -- D426: the two lane selects, one row per mnemonic (`fp` chooses the spelling).
      (Op.vex (.vexperm2 false .x3 .x1 .x2 0)).mnemonic, (Op.vex (.vexperm2 true .x3 .x1 .x2 0)).mnemonic,
      -- D427: the extension moves, legacy then VEX, one row per mnemonic.
      (Op.pmovx false .bw .x3 .x2).mnemonic, (Op.pmovx false .bd .x3 .x2).mnemonic,
      (Op.pmovx false .bq .x3 .x2).mnemonic, (Op.pmovx false .wd .x3 .x2).mnemonic,
      (Op.pmovx false .wq .x3 .x2).mnemonic, (Op.pmovx false .dq .x3 .x2).mnemonic,
      (Op.pmovx true .bw .x3 .x2).mnemonic, (Op.pmovx true .bd .x3 .x2).mnemonic,
      (Op.pmovx true .bq .x3 .x2).mnemonic, (Op.pmovx true .wd .x3 .x2).mnemonic,
      (Op.pmovx true .wq .x3 .x2).mnemonic, (Op.pmovx true .dq .x3 .x2).mnemonic,
      (Op.vex (.vexpmovx false .bw .x3 .x2)).mnemonic, (Op.vex (.vexpmovx false .bd .x3 .x2)).mnemonic,
      (Op.vex (.vexpmovx false .bq .x3 .x2)).mnemonic, (Op.vex (.vexpmovx false .wd .x3 .x2)).mnemonic,
      (Op.vex (.vexpmovx false .wq .x3 .x2)).mnemonic, (Op.vex (.vexpmovx false .dq .x3 .x2)).mnemonic,
      (Op.vex (.vexpmovx true .bw .x3 .x2)).mnemonic, (Op.vex (.vexpmovx true .bd .x3 .x2)).mnemonic,
      (Op.vex (.vexpmovx true .bq .x3 .x2)).mnemonic, (Op.vex (.vexpmovx true .wd .x3 .x2)).mnemonic,
      (Op.vex (.vexpmovx true .wq .x3 .x2)).mnemonic, (Op.vex (.vexpmovx true .dq .x3 .x2)).mnemonic,
      -- D428: the cheap remainder, one row per mnemonic.
      (Op.vex (.vexshufp .pd .x3 .x1 .x2 0)).mnemonic, (Op.vex (.vexbin .unpcklps .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .unpckhps .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .unpcklpd .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .unpckhpd .x3 .x1 .x2)).mnemonic, (Op.vex (.vexshuf .shdup .x3 .x2 0)).mnemonic,
      (Op.vex (.vexshuf .sldup .x3 .x2 0)).mnemonic, (Op.vshuf .shdup .x3 .x2 0).mnemonic,
      (Op.vshuf .sldup .x3 .x2 0).mnemonic, (Op.vload .lddqu .x3 { base := some .rbx }).mnemonic,
      (Op.vex (.vexload .lddqu .x3 { base := some .rbx })).mnemonic,
      -- D429: the variable blends, one row per mnemonic.
      (Op.vex (.vexblendv .b .x3 .x1 .x2 .x3)).mnemonic, (Op.vex (.vexblendv .ps .x3 .x1 .x2 .x3)).mnemonic,
      (Op.vex (.vexblendv .pd .x3 .x1 .x2 .x3)).mnemonic,
      -- D430 part A: the FP broadcasts (`fp` on D425's constructors), the legacy PBLENDW and VBLENDPS (a kind).
      (Op.vex (.vexbcast true .d .x3 .x2)).mnemonic, (Op.vex (.vexbcast256 true .q .x3 .x2)).mnemonic,
      (Op.pblendw .x3 .x2 0).mnemonic, (Op.vex (.vexblend .ps .x3 .x1 .x2 0)).mnemonic,
      -- D431 part B: VPERMD/VPERMPS (`fp`), and two `VBinKind` kinds through `vexbin` and the legacy `vbin`.
      (Op.vex (.vexpermd false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexpermd true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .permilps .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .packusdw .x3 .x1 .x2)).mnemonic,
      (Op.vbin .packusdw .x3 .x2).mnemonic,
      -- D432 part A: VLDMXCSR / VSTMXCSR (`store`).
      (Op.vex (.vmxcsr false { base := some .rbx })).mnemonic, (Op.vex (.vmxcsr true { base := some .rbx })).mnemonic,
      -- D433: two `VMovMskKind` kinds on the legacy `vmovmsk`, and the same two on the widened VEX constructor.
      (Op.vmovmsk .ps .rax .x1).mnemonic, (Op.vmovmsk .pd .rax .x1).mnemonic,
      (Op.vex (.vexmovmskb .ps .rax .x1)).mnemonic, (Op.vex (.vexmovmskb .pd .rax .x1)).mnemonic,
      -- D434: addsub (legacy and VEX, one Bool), the VEX COMIS twins (two fields), and `vexparith` at `dbl`.
      (Op.vaddsub false .x0 .x1).mnemonic, (Op.vaddsub true .x0 .x1).mnemonic,
      (Op.vex (.vexaddsub false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexaddsub true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcomis true .d .x0 .x1)).mnemonic, (Op.vex (.vexcomis true .q .x0 .x1)).mnemonic,
      (Op.vex (.vexcomis false .d .x0 .x1)).mnemonic, (Op.vex (.vexcomis false .q .x0 .x1)).mnemonic,
      (Op.vex (.vexparith .add true .x3 .x1 .x2)).mnemonic, (Op.vex (.vexparith .sub true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexparith .mul true .x3 .x1 .x2)).mnemonic,
      -- D435: FMA3, one constructor per mnemonic (`vexfma` packed, `vexfmas` scalar), kind x order x format.
      (Op.vex (.vexfma .madd .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .madd .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .madd .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .madd .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .madd .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .madd .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .madd .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .madd .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .madd .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .madd .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .madd .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .madd .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .msub .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .msub .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .msub .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .msub .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .msub .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .msub .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .msub .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .msub .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .msub .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .msub .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .msub .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .msub .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .nmadd .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .nmadd .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .nmadd .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .nmadd .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .nmadd .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .nmadd .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .nmadd .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .nmadd .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .nmadd .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .nmadd .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .nmadd .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .nmadd .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .nmsub .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .nmsub .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .nmsub .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .nmsub .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .nmsub .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .nmsub .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .nmsub .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .nmsub .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .nmsub .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .nmsub .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfmas .nmsub .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfmas .nmsub .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .maddsub .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .maddsub .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .maddsub .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .maddsub .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .maddsub .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .maddsub .o231 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .msubadd .o132 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .msubadd .o132 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .msubadd .o213 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .msubadd .o213 true .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexfma .msubadd .o231 false .x3 .x1 .x2)).mnemonic, (Op.vex (.vexfma .msubadd .o231 true .x3 .x1 .x2)).mnemonic,
      -- D436: the VEX compares at all 32 predicates (ps pd ss sd), the refused legacy and the VEX packed conversions, the VEX
      -- scalar twins (VCVTSI2S? width-keyed), one constructor per row.
      (Op.vex (.vexcmp false 0 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 0 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 0 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 0 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 1 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 1 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 1 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 1 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 2 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 2 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 2 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 2 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 3 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 3 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 3 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 3 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 4 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 4 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 4 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 4 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 5 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 5 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 5 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 5 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 6 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 6 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 6 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 6 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 7 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 7 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 7 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 7 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 8 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 8 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 8 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 8 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 9 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 9 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 9 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 9 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 10 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 10 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 10 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 10 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 11 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 11 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 11 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 11 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 12 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 12 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 12 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 12 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 13 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 13 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 13 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 13 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 14 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 14 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 14 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 14 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 15 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 15 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 15 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 15 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 16 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 16 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 16 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 16 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 17 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 17 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 17 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 17 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 18 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 18 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 18 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 18 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 19 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 19 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 19 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 19 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 20 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 20 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 20 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 20 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 21 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 21 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 21 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 21 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 22 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 22 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 22 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 22 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 23 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 23 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 23 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 23 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 24 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 24 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 24 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 24 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 25 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 25 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 25 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 25 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 26 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 26 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 26 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 26 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 27 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 27 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 27 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 27 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 28 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 28 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 28 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 28 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 29 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 29 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 29 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 29 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 30 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 30 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 30 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 30 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmp false 31 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmp true 31 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcmps false 31 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcmps true 31 .x3 .x1 .x2)).mnemonic,
      (Op.vcvtpk .dq2ps .x3 .x2).mnemonic, (Op.vcvtpk .ps2dq .x3 .x2).mnemonic,
      (Op.vcvtpk .tps2dq .x3 .x2).mnemonic, (Op.vcvtpk .dq2pd .x3 .x2).mnemonic,
      (Op.vcvtpk .tpd2dq .x3 .x2).mnemonic, (Op.vex (.vexcvtpk .dq2ps .x3 .x2)).mnemonic,
      (Op.vex (.vexcvtpk .ps2dq .x3 .x2)).mnemonic, (Op.vex (.vexcvtpk .tps2dq .x3 .x2)).mnemonic,
      (Op.vex (.vexcvtpk .dq2pd .x3 .x2)).mnemonic, (Op.vex (.vexcvtpk .tpd2dq .x3 .x2)).mnemonic,
      (Op.vex (.vexcvtpk .ps2pd .x3 .x2)).mnemonic, (Op.vex (.vexcvtpk .pd2ps .x3 .x2)).mnemonic,
      (Op.vex (.vexcvtsi2 true false .x3 .x1 .rax)).mnemonic, (Op.vex (.vexcvtsi2 true true .x3 .x1 .rax)).mnemonic,
      (Op.vex (.vexcvtsi2 false false .x3 .x1 .rax)).mnemonic, (Op.vex (.vexcvtsi2 false true .x3 .x1 .rax)).mnemonic,
      (Op.vex (.vexcvtsd2ss .x3 .x1 .x2)).mnemonic, (Op.vex (.vexcvtss2sd .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexcvtt2si true false .rax .x2)).mnemonic, (Op.vex (.vexcvtt2si false false .rax .x2)).mnemonic,
      -- D437 part B: one constructor (and spelling) per row, in the table's order.
      (Op.vex (.vexpermq true .x3 .x2 0)).mnemonic, (Op.vex .vzeroall).mnemonic,
      (Op.vex (.vexmovhl .lo .x3 .x1 .x2)).mnemonic, (Op.vex (.vexextr true .d (.reg .rax) .x3 0)).mnemonic,
      (Op.vex (.vexmovhl .hi .x3 .x1 .x2)).mnemonic, (Op.vex (.vexptest .x3 .x2)).mnemonic,
      (Op.vex (.vexhaddps .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .minps .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .minpd .x3 .x1 .x2)).mnemonic, (Op.vex (.vexshiftv .sra .x3 .x1 .x2)).mnemonic,
      (Op.ptest .x3 .x2).mnemonic, (Op.vhaddps .x3 .x2).mnemonic,
      (Op.hintop .mfence).mnemonic, (Op.vex (.vexbin .maxps .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexshiftv .srl .x3 .x1 .x2)).mnemonic, (Op.vex (.vexparith .div false .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .maxpd .x3 .x1 .x2)).mnemonic, (Op.vex (.vexparith .div true .x3 .x1 .x2)).mnemonic,
      (Op.vextr true .d (.reg .rax) .x3 0).mnemonic, (Op.vex (.vexshiftv .sll .x3 .x1 .x2)).mnemonic,
      -- D438: the three string compares, in the table's order.
      (Op.pcmpstr .istri 0x1a .x1 .x2).mnemonic, (Op.pcmpstr .estri 0 .x1 .x2).mnemonic,
      (Op.pcmpstr .istrm 2 .x1 .x2).mnemonic,
      -- D438: the five gathers, in the table's order (`fp idxQ dataQ`).
      (Op.vex (.vgather256 false false false .x0 .x2 { base := .rbx, index := .x1 })).mnemonic,
      (Op.vex (.vgather256 true false true .x0 .x2 { base := .rbx, index := .x1 })).mnemonic,
      (Op.vex (.vgather256 false false true .x0 .x2 { base := .rbx, index := .x1 })).mnemonic,
      (Op.vex (.vgather256 true true true .x0 .x2 { base := .rbx, index := .x1 })).mnemonic,
      (Op.vex (.vgather256 true false false .x0 .x2 { base := .rbx, index := .x1 })).mnemonic,
      -- D441 (b1): the VBinKind half, in the table's order.
      (Op.vbin .haddsw .x0 .x1).mnemonic, (Op.vex (.vexbin .haddsw .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexbin .cmpgtq .x3 .x1 .x2)).mnemonic, (Op.vex (.vexbin .maxsb .x3 .x1 .x2)).mnemonic,
      -- D441 (b2): ROUND*, in the table's order.
      (Op.vround true false 9 .x3 .x2).mnemonic, (Op.vround false false 9 .x3 .x2).mnemonic,
      (Op.vround true true 0 .x3 .x2).mnemonic, (Op.vex (.vexrounds true 9 .x3 .x1 .x2)).mnemonic,
      (Op.vex (.vexrounds false 9 .x3 .x1 .x2)).mnemonic, (Op.vex (.vexround256 true 0 .x3 .x2)).mnemonic,
      (Op.vex (.vexround256 false 0 .x3 .x2)).mnemonic,
      -- D441 (b3): in the table's order.
      (Op.mpsadbw 0 .x3 .x2).mnemonic, (Op.vex (.vexmpsadbw 0 .x3 .x1 .x2)).mnemonic,
      (Op.phminposuw .x3 .x2).mnemonic, (Op.vex (.vexphminposuw .x3 .x2)).mnemonic,
      (Op.vblendvx .b .x3 .x2).mnemonic, (Op.vblendvx .ps .x3 .x2).mnemonic,
      (Op.vex (.vexpermilpdi 1 .x3 .x2)).mnemonic, Op.xlat.mnemonic,
      -- D444: HLT at CPL 3, #GP(0) (set AO).
      Op.hlt.mnemonic,
      -- D448: the CET pair with shadow stacks off (set AQ).
      (Op.rdssp .rax).mnemonic, (Op.incssp .rax).mnemonic,
      -- D637: the three draws that x86isa refuses, in the table's order.
      (Op.env .rdtscp).mnemonic, (Op.env (.rdseed .q .rax)).mnemonic, (Op.env .xgetbv).mnemonic,
      -- D483: the four EVEX integer moves (set AT), one constructor and kind per row.
      (Op.evex (.mov .dqa32 .l512 (.lo .x0) (.hi .x1))).mnemonic, (Op.evex (.mov .dqa64 .l512 (.lo .x0) (.hi .x1))).mnemonic,
      (Op.evex (.mov .dqu32 .l512 (.lo .x0) (.hi .x1))).mnemonic, (Op.evex (.mov .dqu64 .l512 (.lo .x0) (.hi .x1))).mnemonic,
      -- D578: the byte and word moves (set BZ), the same arm at two more kinds.
      (Op.evex (.mov .dqu8 .l512 (.lo .x0) (.hi .x1))).mnemonic, (Op.evex (.mov .dqu16 .l512 (.lo .x0) (.hi .x1))).mnemonic,
      -- D484: the rest of class B (set AU), in the table's order.
      (Op.evex (.logic .xord .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.logic .xorq .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.logic .ord .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.logic .orq .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.logic .andd .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.logic .andq .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.logic .andnd .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.logic .andnq .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.ins32x4 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic, (Op.evex (.ext32x4 .l512 (.lo .x0) (.hi .x1) 0)).mnemonic,
      (Op.evex (.bcast32x4 .l512 (.lo .x0) { base := some .rbx })).mnemonic,
      -- D525: class C's family C3 (set BE), in the table's order.
      (Op.evex (.ins128 .f32x4 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic, (Op.evex (.ext128 .f32x4 .l512 (.lo .x0) (.hi .x1) 0)).mnemonic,
      (Op.evex (.bcast128 .f32x4 .l512 (.lo .x0) { base := some .rbx })).mnemonic, (Op.evex (.ins128 .i64x2 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      (Op.evex (.ext128 .i64x2 .l512 (.lo .x0) (.hi .x1) 0)).mnemonic, (Op.evex (.bcast128 .i64x2 .l512 (.lo .x0) { base := some .rbx })).mnemonic,
      (Op.evex (.ins128 .f64x2 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic, (Op.evex (.ext128 .f64x2 .l512 (.lo .x0) (.hi .x1) 0)).mnemonic,
      (Op.evex (.bcast128 .f64x2 .l512 (.lo .x0) { base := some .rbx })).mnemonic, (Op.evex (.ins256 .i32x8 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      (Op.evex (.ext256 .i32x8 (.lo .x0) (.hi .x1) 0)).mnemonic, (Op.evex (.bcast256 .i32x8 (.lo .x0) { base := some .rbx })).mnemonic,
      (Op.evex (.ins256 .f32x8 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic, (Op.evex (.ext256 .f32x8 (.lo .x0) (.hi .x1) 0)).mnemonic,
      (Op.evex (.bcast256 .f32x8 (.lo .x0) { base := some .rbx })).mnemonic, (Op.evex (.ins256 .i64x4 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      (Op.evex (.ext256 .i64x4 (.lo .x0) (.hi .x1) 0)).mnemonic, (Op.evex (.bcast256 .i64x4 (.lo .x0) { base := some .rbx })).mnemonic,
      (Op.evex (.ins256 .f64x4 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic, (Op.evex (.ext256 .f64x4 (.lo .x0) (.hi .x1) 0)).mnemonic,
      (Op.evex (.bcast256 .f64x4 (.lo .x0) { base := some .rbx })).mnemonic, (Op.evex (.shuf128 .i32x4 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      (Op.evex (.shuf128 .f32x4 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic, (Op.evex (.shuf128 .i64x2 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      (Op.evex (.shuf128 .f64x2 .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      -- D526: class C's family C1 (set BF), in the table's order.
      (Op.evex (.dp .wssd .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.dp .busd .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      -- D527: class C's family C2 (set BG), in the table's order.
      (Op.evex (.permbw .b .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.permbw .w .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.perm2 .b false .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.perm2 .w false .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.perm2 .d false .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.perm2 .q false .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.perm2 .ps false .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.perm2 .pd false .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.perm2 .b true .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.perm2 .w true .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.perm2 .d true .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.perm2 .q true .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      (Op.evex (.perm2 .ps true .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.perm2 .pd true .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      -- D529: class C's family C5 (set BH), in the table's order.
      (Op.evex (.ternlog .d .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x96)).mnemonic, (Op.evex (.ternlog .q .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x96)).mnemonic,
      -- D531: class C's family C6 (set BI), in the table's order.
      (Op.evex (.shd .w true .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x8)).mnemonic, (Op.evex (.shd .d true .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x8)).mnemonic, (Op.evex (.shd .q true .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x8)).mnemonic, (Op.evex (.shd .w false .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x8)).mnemonic, (Op.evex (.shd .d false .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x8)).mnemonic, (Op.evex (.shd .q false .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0x8)).mnemonic,
      -- D532: class C's family C7 (set BJ), in the table's order.
      (Op.evex (.pmovdn .wb .trunc .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .db .trunc .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qb .trunc .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .dw .trunc .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qw .trunc .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qd .trunc .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .wb .ssat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .db .ssat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qb .ssat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .dw .ssat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qw .ssat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qd .ssat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .wb .usat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .db .usat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qb .usat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .dw .usat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qw .usat .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pmovdn .qd .usat .l512 (.lo .x0) (.lo .x1))).mnemonic,
      -- D534: class C's family C8 (set BK), in the table's order.
      (Op.evex (.shiftvw .srl .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.shiftvw .sra .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.shiftvw .sll .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.prot .d true .l512 (.lo .x0) (.lo .x1) 0x10)).mnemonic, (Op.evex (.prot .d false .l512 (.lo .x0) (.lo .x1) 0x10)).mnemonic, (Op.evex (.prot .q true .l512 (.lo .x0) (.lo .x1) 0x10)).mnemonic, (Op.evex (.prot .q false .l512 (.lo .x0) (.lo .x1) 0x10)).mnemonic,
      -- D536: class C's family C11a (set BL), in the table's order.
      (Op.evex (.mullq .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic, (Op.evex (.mshift .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic,
      -- D537: class C's family C11b (set BM), in the table's order.
      (Op.evex (.gfaff .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      -- D538: class C's family C11c (set BN), in the table's order.
      (Op.evex (.pconflict .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.plzcnt .l512 (.lo .x0) (.lo .x1))).mnemonic,
      -- D540: class C's family C9 (set BO), in the table's order.
      (Op.evex (.palignq .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic,
      -- D542: class C's family C10a (set BP), in the table's order.
      (Op.evex (.prndscale .l512 (.lo .x0) (.lo .x1) 8)).mnemonic,
      -- D584: the exponent extracts (set CD), in the table's order.
      (Op.evex (.pgetexp false .l512 (.lo .x0) (.lo .x1))).mnemonic, (Op.evex (.pgetexp true .l512 (.lo .x0) (.lo .x1))).mnemonic,
      -- D586: the mantissas (set CF), in the table's order.
      (Op.evex (.pgetmant false .l512 (.lo .x0) (.lo .x1) 0)).mnemonic, (Op.evex (.pgetmant true .l512 (.lo .x0) (.lo .x1) 0)).mnemonic,
      -- D596: the round to scale, the reduction and the range (set CN), in the table's order.
      (Op.evex (.prndscaleps .l512 (.lo .x0) (.lo .x1) 0)).mnemonic,
      (Op.evex (.preduce true .l512 (.lo .x0) (.lo .x1) 0)).mnemonic, (Op.evex (.preduce false .l512 (.lo .x0) (.lo .x1) 0)).mnemonic,
      (Op.evex (.prange true .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic, (Op.evex (.prange false .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic,
      -- D597: scaling by a power of two (set CO), in the table's order.
      (Op.evex (.pscalef true .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic, (Op.evex (.pscalef false .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic,
      -- D640–D643 (row 309): x87 X1 + X2 (36 mnemonics, in the table's order).
      (Op.x87 (.fldSt 0)).mnemonic, (Op.x87 (.fldMem .f32 {})).mnemonic, (Op.x87 (.fldMem .f64 {})).mnemonic, (Op.x87 (.fldMem .f80 {})).mnemonic,
      (Op.x87 (.fstpSt 0)).mnemonic, (Op.x87 (.fstpMem80 {})).mnemonic,
      (Op.x87 (.fild .i16 {})).mnemonic, (Op.x87 (.fild .i32 {})).mnemonic, (Op.x87 (.fild .i64 {})).mnemonic,
      (Op.x87 (.fldConst .one)).mnemonic, (Op.x87 (.fldConst .zero)).mnemonic, (Op.x87 (.fldConst .pi)).mnemonic,
      (Op.x87 (.fldConst .l2t)).mnemonic, (Op.x87 (.fldConst .l2e)).mnemonic, (Op.x87 (.fldConst .lg2)).mnemonic, (Op.x87 (.fldConst .ln2)).mnemonic,
      (Op.x87 (.fxch 1)).mnemonic,
      (Op.x87 (.fcmov .b 1)).mnemonic, (Op.x87 (.fcmov .e 1)).mnemonic, (Op.x87 (.fcmov .be 1)).mnemonic, (Op.x87 (.fcmov .u 1)).mnemonic,
      (Op.x87 (.fcmov .nb 1)).mnemonic, (Op.x87 (.fcmov .ne 1)).mnemonic, (Op.x87 (.fcmov .nbe 1)).mnemonic, (Op.x87 (.fcmov .nu 1)).mnemonic,
      (Op.x87 .fabs).mnemonic, (Op.x87 .fchs).mnemonic,
      (Op.x87 (.fldcw {})).mnemonic, (Op.x87 (.fnstcw {})).mnemonic, (Op.x87 .fnstswAx).mnemonic, (Op.x87 .fxam).mnemonic,
      (Op.x87 (.fnstenv {})).mnemonic, (Op.x87 (.fldenv {})).mnemonic, (Op.x87 .fwait).mnemonic, (Op.x87 .fnclex).mnemonic, (Op.x87 .fninit).mnemonic]
      := by decide

/-- ⭐ Z3-C3 (D525 §7): every C3 arm, at EVERY value of its spelling parameter, spells a `siliconTable` row
(`EvexBlk128.all`, `EvexBlk256.all`, `EvexShuf128.all`, so a spelling added to a type without its row fails here). The
register, length and imm8 are read by no arm's `mnemonic`. Each row's census token (`EVEX.128/256/512`) is the census's to
read: `scripts/demand_census.py`'s `evex-reader` arm requires exactly class B's 15 and C3's 25 (`String.splitOn` does not
reduce under `decide`). -/
theorem d525_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (EvexBlk128.all.all fun sp =>
      row (Op.evex (.ins128 sp .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic
      && row (Op.evex (.ins128m sp .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic
      && row (Op.evex (.ext128 sp .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
      && row (Op.evex (.ext128m sp .l512 {} (.lo .x1) 0)).mnemonic
      && row (Op.evex (.bcast128 sp .l512 (.lo .x0) {})).mnemonic)
    && (EvexBlk256.all.all fun sp =>
      row (Op.evex (.ins256 sp (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic
      && row (Op.evex (.ins256m sp (.lo .x0) (.lo .x1) {} 0)).mnemonic
      && row (Op.evex (.ext256 sp (.lo .x0) (.lo .x1) 0)).mnemonic
      && row (Op.evex (.ext256m sp {} (.lo .x1) 0)).mnemonic
      && row (Op.evex (.bcast256 sp (.lo .x0) {})).mnemonic)
    && (EvexShuf128.all.all fun sp =>
      row (Op.evex (.shuf128 sp .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic
      && row (Op.evex (.shuf128m sp .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic) = true := by
  simp only [anyRow_eq_findName]; decide +kernel

/-- ⭐ Z3-C1 (D526 §7): both C1 arms, at EVERY value of their kind (`EvexDpKind.all`, so a kind added without its row
fails here), spell a `siliconTable` row. The register and length are read by no arm's `mnemonic`. The census token is the
census's to read (`evex-reader` requires class B's 15, C3's 25 and C1's 2). -/
theorem d526_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    EvexDpKind.all.all (fun k =>
      row (Op.evex (.dp k .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
      && row (Op.evex (.dpm k .l512 (.lo .x0) (.lo .x1) {})).mnemonic) = true := by decide

/-- ⭐ Z3-C2 (D527 §7): every C2 arm, at EVERY value of its kind and of `t2` (`EvexPermBW.all`, `EvexPerm2.all`, so a kind
added without its row fails here), spells a `siliconTable` row. The census token is the census's to read (`evex-reader`
requires class B's 15, C3's 25, C1's 2 and C2's 14). -/
theorem d527_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (EvexPermBW.all.all fun k =>
      row (Op.evex (.permbw k .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
      && row (Op.evex (.permbwm k .l512 (.lo .x0) (.lo .x1) {})).mnemonic)
    && (EvexPerm2.all.all fun k => [false, true].all fun t2 =>
      row (Op.evex (.perm2 k t2 .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
      && row (Op.evex (.perm2m k t2 .l512 (.lo .x0) (.lo .x1) {})).mnemonic) = true := by
  simp only [anyRow_eq_findName]; decide +kernel

/-- ⭐ Z3-C5 (D529 §8): both C5 arms, at EVERY value of the kind (`EvexTernKind.all`, so a kind added without its row
fails here), spell a `siliconTable` row. The census token is the census's to read (`evex-reader` requires class B's 15,
C3's 25, C1's 2, C2's 14 and C5's 2). -/
theorem d529_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (EvexTernKind.all.all fun k =>
      row (Op.evex (.ternlog k .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic
      && row (Op.evex (.ternlogm k .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic) = true := by decide

/-- ⭐ Z3-C6 (D531 §8): both C6 arms, at EVERY width (`EvexShd.all`, so a width added without its row fails here) and
both directions, spell a `siliconTable` row. The census token is the census's to read (`evex-reader` requires class
B's 15, C3's 25, C1's 2, C2's 14, C5's 2 and C6's 6). -/
theorem d531_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (EvexShd.all.all fun k => [true, false].all fun left =>
      row (Op.evex (.shd k left .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic
      && row (Op.evex (.shdm k left .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic) = true := by decide

/-- ⭐ Z3-C7 (D532 §8): both C7 arms, at EVERY kind and EVERY saturation (`EvexDown.all`, `EvexSat.all`, so a value
added without its row fails here), spell a `siliconTable` row. The census token is the census's to read (`evex-reader`
requires class B's 15, C3's 25, C1's 2, C2's 14, C5's 2, C6's 6 and C7's 18). -/
theorem d532_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (EvexDown.all.all fun k => EvexSat.all.all fun sat =>
      row (Op.evex (.pmovdn k sat .l512 (.lo .x0) (.lo .x1))).mnemonic
      && row (Op.evex (.pmovdnm k sat .l512 {} (.lo .x1))).mnemonic) = true := by
  simp only [anyRow_eq_findName]; decide +kernel

/-- ⭐ Z3-C8 (D534 §8): all three C8 arms, at EVERY shift kind, EVERY rotate width and BOTH directions (`EvexRot.all`,
so a width added without its row fails here), spell a `siliconTable` row. The census token is the census's to read
(`evex-reader` requires class B's 15, C3's 25, C1's 2, C2's 14, C5's 2, C6's 6, C7's 18 and C8's 7). -/
theorem d534_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (([VShiftOp.sll, .srl, .sra].all fun op => row (Op.evex (.shiftvw op .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic)
      && EvexRot.all.all fun k => [true, false].all fun left =>
        row (Op.evex (.prot k left .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
        && row (Op.evex (.protm k left .l512 (.lo .x0) {} 0)).mnemonic) = true := by
  simp only [anyRow_eq_findName]; decide +kernel

/-- ⭐ Z3-C11a (D536 §8): all four C11a arms spell a `siliconTable` row (`evex-reader` requires class B's 15, C3's 25,
C1's 2, C2's 14, C5's 2, C6's 6, C7's 18, C8's 7 and C11a's 2). -/
theorem d536_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (row (Op.evex (.mullq .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic
      && row (Op.evex (.mullqm .l512 (.lo .x0) (.lo .x1) {})).mnemonic
      && row (Op.evex (.mshift .l512 (.lo .x0) (.lo .x1) (.hi .x2))).mnemonic
      && row (Op.evex (.mshiftm .l512 (.lo .x0) (.lo .x1) {})).mnemonic) = true := by decide

/-- ⭐ Z3-C11b (D537 §8): both C11b arms spell a `siliconTable` row (`evex-reader` requires class B's 15, C3's 25,
C1's 2, C2's 14, C5's 2, C6's 6, C7's 18, C8's 7, C11a's 2 and C11b's 1). -/
theorem d537_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (row (Op.evex (.gfaff .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic
      && row (Op.evex (.gfaffm .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic) = true := by decide

/-- ⭐ Z3-C11c (D538 §8): all four C11c arms spell a `siliconTable` row (`evex-reader` requires class B's 15, C3's 25,
C1's 2, C2's 14, C5's 2, C6's 6, C7's 18, C8's 7, C11a's 2, C11b's 1 and C11c's 2). -/
theorem d538_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (row (Op.evex (.pconflict .l512 (.lo .x0) (.lo .x1))).mnemonic
      && row (Op.evex (.pconflictm .l512 (.lo .x0) {})).mnemonic
      && row (Op.evex (.plzcnt .l512 (.lo .x0) (.lo .x1))).mnemonic
      && row (Op.evex (.plzcntm .l512 (.lo .x0) {})).mnemonic) = true := by decide

/-- ⭐ Z3-C9 (D540 §8): both C9 arms spell a `siliconTable` row (`evex-reader` requires class B's 15, C3's 25, C1's 2,
C2's 14, C5's 2, C6's 6, C7's 18, C8's 7, C11a's 2, C11b's 1, C11c's 2 and C9's 1). -/
theorem d540_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (row (Op.evex (.palignq .l512 (.lo .x0) (.lo .x1) (.hi .x2) 0)).mnemonic
      && row (Op.evex (.palignqm .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic) = true := by decide

/-- ⭐ Z3-C10a (D542 §8): both C10a arms spell a `siliconTable` row (`evex-reader` requires class B's 15, C3's 25, C1's 2,
C2's 14, C5's 2, C6's 6, C7's 18, C8's 7, C11a's 2, C11b's 1, C11c's 2, C9's 1 and C10a's 1). -/
theorem d542_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    (row (Op.evex (.prndscale .l512 (.lo .x0) (.lo .x1) 8)).mnemonic
      && row (Op.evex (.prndscalem .l512 (.lo .x0) {} 8)).mnemonic) = true := by decide

/-- ⭐ Z2-8 (D584): every `pgetexp` arm, at both widths, spells a `siliconTable` row (`evex-reader` requires D584's 2 too). -/
theorem d584_every_arm_is_a_row :
    let row := fun (m : String) => siliconTable.any (·.mnemonic == m)
    ([true, false].all fun dbl => row (Op.evex (.pgetexp dbl .l512 (.lo .x0) (.lo .x1))).mnemonic
      && row (Op.evex (.pgetexpm dbl .l512 (.lo .x0) {})).mnemonic) = true := by decide

/-- ⭐ D596: every `prndscaleps`, `preduce` and `prange` arm spells a `siliconTable` row, at both widths, and each register form at EVEX.512 an `evexSaeTable` row. -/
theorem d596_every_arm_is_a_row :
    let row := fun (t : List Row) (m : String) => t.any (·.mnemonic == m)
    (row siliconTable (Op.evex (.prndscaleps .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
      && row siliconTable (Op.evex (.prndscalepsm .l512 (.lo .x0) {} 0)).mnemonic
      && row evexSaeTable (Op.evexs (.prndscaleps .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
      && row evexSaeTable (Op.evexs (.prndscale .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
      && [true, false].all fun dbl => row siliconTable (Op.evex (.preduce dbl .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
        && row siliconTable (Op.evex (.preducem dbl .l512 (.lo .x0) {} 0)).mnemonic
        && row siliconTable (Op.evex (.prange dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic
        && row siliconTable (Op.evex (.prangem dbl .l512 (.lo .x0) (.lo .x1) {} 0)).mnemonic
        && row evexSaeTable (Op.evexs (.preduce dbl .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
        && row evexSaeTable (Op.evexs (.prange dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2) 0)).mnemonic) = true := by decide

/-- ⭐ D597: every `pscalef` arm spells a `siliconTable` row and both arms of `div` an `evexMinMaxTable` row, at both widths, and each register form at EVEX.512 an `evexRndTable` row. -/
theorem d597_every_arm_is_a_row :
    let row := fun (t : List Row) (m : String) => t.any (·.mnemonic == m)
    ([true, false].all fun dbl => row siliconTable (Op.evex (.pscalef dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
      && row siliconTable (Op.evex (.pscalefm dbl .l512 (.lo .x0) (.lo .x1) {})).mnemonic
      && row evexMinMaxTable (Op.evex (.parith .div dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
      && row evexMinMaxTable (Op.evex (.parithm .div dbl .l512 (.lo .x0) (.lo .x1) {})).mnemonic
      && row evexRndTable (Op.evexr 0 (.pscalef dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
      && row evexRndTable (Op.evexr 0 (.parith .div dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic) = true := by decide

/-- ⭐ Z2-10 (D586): every `pgetmant` arm spells a `siliconTable` row and every `pminmax` arm an `evexMinMaxTable` row, at both widths, and
each of the six is an `evexSaeTable` row. -/
theorem d586_every_arm_is_a_row :
    let row := fun (t : List Row) (m : String) => t.any (·.mnemonic == m)
    ([true, false].all fun dbl => row siliconTable (Op.evex (.pgetmant dbl .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
      && row siliconTable (Op.evex (.pgetmantm dbl .l512 (.lo .x0) {} 0)).mnemonic
      && row evexSaeTable (Op.evexs (.pgetmant dbl .l512 (.lo .x0) (.lo .x1) 0)).mnemonic
      && [true, false].all fun mx => row evexMinMaxTable (Op.evex (.pminmax mx dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic
        && row evexMinMaxTable (Op.evex (.pminmaxm mx dbl .l512 (.lo .x0) (.lo .x1) {})).mnemonic
        && row evexSaeTable (Op.evexs (.pminmax mx dbl .l512 (.lo .x0) (.lo .x1) (.lo .x2))).mnemonic) = true := by decide

/-! ### ⭐⭐⭐ THE GATE THE ROSTER'S DOCSTRING CLAIMED AND DID NOT HAVE (2026-09-06)

`rosterP0`'s docstring said `Tests/Coverage.lean` *"checks that this list and the
set of `Op.mnemonic` values agree, so the coverage table cannot drift from the
AST"*.  The two theorems above check it against `tableP0` — a second
hand-maintained list — and **nothing quantified over what `Op.mnemonic` can
produce**.

⛔ AND THE CLAIM COULD NOT HAVE BEEN TRUE.  The condition families are
deliberately abstracted: the roster names `jcc`, `setcc` and `cmovcc` as FORMS,
while `Op.mnemonic` yields the ~48 spellings (`je`, `sete`, `cmovne`, …).  A gate
written to those words reports forty-eight mismatches on its first run, every one
of them intended.
⇒ 🔑 **A CLAIM FALSIFIED IN BULK BY DESIGN IS A CLAIM NOBODY WILL EVER TEST, AND
THE ONE REAL VIOLATION HIDES INSIDE THE NOISE OF THE INTENDED ONES.**

⭐ SO THIS GATE IS STATED WHERE THE CLAIM IS ACTUALLY MEANT: over the kind enums
whose KINDS ARE THEMSELVES ROSTER ENTRIES.  Measured over every such enum with an
`all` list, all are clean but one:
```
   VMovKind [] · VShufpKind [] · RepPrefix [] · MulDivKind [] · DShiftKind []
   VMovMskKind ["movmskps"]        <- the gap
```
`VMovMskKind` has two kinds; its sibling `pmovmskb` IS a roster entry and
`movmskps` is not — so ONE constructor is both named-per-kind and not.  The model
can express and print a form the coverage table does not name and no vector
exercises, and the direction is the unpoliced one: the AST is WIDER than the
claim, which looks like modesty.

⛔ CARRIED AS A DECLARED EXCEPTION WITH ITS DATE, NEVER AS AN ABSENCE, because an
absence is what let it sit here.  Claiming `movmskps` is a batch (a roster entry,
a coverage row, a vector, a differential run); the day it lands, this list
empties and `unclaimed_kind_mnemonics_are_exactly_the_declared_ones` fails until
the entry is deleted — which is the point.  -/
def declaredUnclaimedKindMnemonics : List String :=
  -- 2026-09-06: `movmskps` was implemented as a `VMovMskKind` kind (the batch-36 field change) and never claimed.
  -- ⭐ 2026-12-01, D433: claimed as a `siliconTable` row (set AE's processors; x86isa stalls on it), so the entry is
  -- deleted, and the orphan gate below now reads BOTH tables: it read `rosterP0` alone, so a silicon claim left the
  -- entry standing green, and D433 §3 F3's "the orphan gate then requires the list to shrink" was false until then.
  []

/-- Every mnemonic the roster-bearing kind enums can produce is either NAMED by
the roster or DECLARED above with a reason.  No wildcard: a new kind is in
neither list and fails here. -/
theorem kind_mnemonics_are_named_or_declared :
    ((VMovKind.all.map VMovKind.mnemonic
      ++ VShufpKind.all.map VShufpKind.mnemonic
      ++ VMovMskKind.all.map VMovMskKind.mnemonic
      ++ RepPrefix.all.map RepPrefix.mnemonic
      ++ MulDivKind.all.map MulDivKind.mnemonic
      ++ DShiftKind.all.map DShiftKind.mnemonic).all (fun m =>
        rosterP0.contains m || siliconTable.any (·.mnemonic == m)
          || declaredUnclaimedKindMnemonics.contains m)) = true := by
  decide

/-- ⭐ AND THE DECLARED LIST IS EXACTLY THE UNCLAIMED ONES — gated for ORPHANS in
the other direction, so an entry left behind after its batch lands is a RED and
not a comment nobody re-reads.  This is the half that makes the exception list
shrink on its own. -/
theorem unclaimed_kind_mnemonics_are_exactly_the_declared_ones :
    (declaredUnclaimedKindMnemonics.all (fun m => !(rosterP0.contains m)
      && !(siliconTable.any (·.mnemonic == m)))) = true := by
  decide

/-! ⚠️ AND ITS VACUITY IS THE RIGHT VACUITY, which is worth saying because the
usual instinct is to guard against it.  A first draft of this block also asserted
`declaredUnclaimedKindMnemonics.length = 1` — a non-vacuity guard — and that
theorem FIRES ON ITS OWN REPAIR: claiming `movmskps` empties the list, which is
the good event, and the guard would have gone red for it.
⇒ 🔑 A NON-VACUITY GUARD OVER A BACKLOG CONVICTS WHOEVER CLEARS THE BACKLOG.
Here the emptiness IS the success condition, so the theorem above is allowed to
become vacuous — and when it does, `kind_mnemonics_are_named_or_declared` is
carrying the whole claim on its own, which is exactly what should happen.
[[feedback-an-arm-whose-fixture-is-the-backlog]] -/


/-- And the literal, stated ONCE, so that growing the roster is a visible
one-line change rather than a silent one.  P0 left here with twenty; batch 2
added `adc`/`sbb`, batch 5 `jrcxz`/`jecxz`, batch 6 `setcc`/`cmovcc`, batch 7 `sar`, batch 8 the four rotates, batch 9 the four bit-tests, batch 10 `movzx`/`movsx`, the six accumulator sign-extensions, `xchg` and `bswap`, batch 11 the three loop predicates and the five flag-control singles, batch 12 `nop`/`ud2`/`retq`/`leaveq`, batch 13 `sarx`/`shlx`/`shrx`/`movbe`, batch 14 the bit-counting six, batch 15 the string five (`movs`/`stos`/`lods`/`cmps`/`scas`), batch 16 the three repeat prefixes (`rep`/`repe`/`repne`, standing for the roster's five prefix spellings by `repSpellings`), batch 17 the multiply-divide four (`mul`/`imul`/`div`/`idiv`, `imul` being the only mnemonic here spread over TWO constructors), batch 18 `cmpxchg`, `xadd` and the double-shift pair `shld`/`shrd` (two names for ONE constructor, as `shl`/`shr`/`sar` are).

P2's vector wave then added the rows its own batches name, and **P2 batch 13 adds
TEN**: the eight encodable lane-wise packed shifts (`psllw`/`pslld`/`psllq`,
`psrlw`/`psrld`/`psrlq`, `psraw`/`psrad`) and the two whole-register byte shifts
(`pslldq`/`psrldq`).  ⚠️ EIGHT AND NOT TWELVE, and the missing four are an
encoding fact rather than a stopping point: there is no packed byte shift at any
operation, and no `psraq` outside AVX-512.  `vshiftEncodable` is where that is
written and `vshift_declined_pairs_are_exactly_the_unencodable_ones` is what
holds this literal and that table together.

**P2 batch 14 adds THREE**: `pshufd`, `pshuflw` and `pshufhw` — one opcode
(`0F 70 /r ib`) under three mandatory prefixes, and three rows because the roster
counts what a disassembler PRINTS.  ⛔ `pshufw` is the same opcode's FOURTH
prefix (none) and is NOT a row: it takes MMX operands and this model has no MMX
register file, so a row for it would claim a form the model cannot execute. -/
-- ⭐⭐ P2 BATCH 37 ADDS FIVE: `unpcklps`, `unpckhps`, `unpcklpd`, `unpckhpd` and
-- `movmskps`.  152 → 157.  ⛔ The four unpacks are five rows and not one note on
-- their siblings' rows because the roster counts what a disassembler PRINTS, and
-- the semantics being shared is a DIFFERENT claim (proved in `X86.Theorems`).
-- ⛔ `movmskps` is ONE row, not two: its r32 and r64 spellings assemble to the
-- identical `0f50c1`, measured on this mnemonic rather than inherited.
-- P2 BATCH 37 adds SEVEN in total: the five above plus `shufps` and `shufpd`.
-- ⭐ P2 BATCH 32 (D140), landed after 37 because the drift ledger held it, adds FOUR:
-- `comiss`, `comisd`, `ucomiss`, `ucomisd`.  158 → 162.
-- ⭐ P2 BATCH 38 (D253) adds SIX: `minss`, `minsd`, `maxss`, `maxsd`, `minps`, `maxps`.
-- ⭐ P2 BATCH 39 (D258) adds TWO: `cvtss2sd`, `cvtsi2sdl`.
-- ⭐ P2 BATCH 40 (D261) adds TWO: `cvttsd2si`, `cvttss2si`.
-- P2 BATCH 41 (sub-group B0, D267) adds none.
-- ⭐ SUB-GROUP B1 (D268) adds TWO: `mulss`, `mulsd`.
-- ⭐ SUB-GROUP B2 (D271) adds SIX: `addss`, `addsd`, `subss`, `subsd`, `divss`, `divsd`.
-- ⭐ SUB-GROUP B3 (D273) adds ONE: `cvtsd2ss`.
-- ⭐ SUB-GROUP B4 (D276) adds THREE: `cvtsi2sdq`, `cvtsi2ssl`, `cvtsi2ssq` — the three
--   pairings the fold made statable and explicitly did NOT claim, now spelled by vectors.
-- ⭐ SUB-GROUP B5 (D283) adds EIGHT: the packed arithmetic, `mulps` `mulpd` `addps` `addpd` `subps` `subpd`
--   `divps` `divpd`, through `vparith`/`vparithm` (D282).
-- ⭐ SUB-GROUP B6a (D289) adds TWO: `cvtsd2si`, `cvtss2si`, through `vcvt2si`/`vcvt2sim` (D288).
-- ⭐ SUB-GROUP B6b (D292) adds TWO: `sqrtsd`, `sqrtss`, through `vsqrt`/`vsqrtm` (D291).
-- ⭐ SUB-GROUP B7 (D295) adds ONE: `cvtpd2ps`, through `vcvtpd2ps`/`vcvtpd2psm`.
-- ⭐ D330 (W1b) adds TWO: `adcx`, `adox`, through `.adx`.  ⚠️ `mulx` (`.mulx`) is implemented
--   and is NOT counted here: x86isa refuses it, so it has no vector; it is `siliconTable`'s row.
-- ⭐ V8a (D347) adds ONE: `endbr64`, a NOP on this model's state, refereed differentially.
-- ⭐ D432 adds TWO: `ldmxcsr`, `stmxcsr`, through `.mxcsr` (the reserved-bit #GP refereed by set AD's processors).
-- ⭐ D436 part A adds 33: the 32 legacy compares at predicates 0-7 (`.vcmp`/`.vcmpm`) and `cvtps2pd` (`.vcvtpk .ps2pd`).
-- ⭐ D437 part A adds 7: `minpd`, `maxpd` (`.vbin`/`.vbinm`), `prefetcht1`, `prefetcht2` (`.prefetch`), `sfence`,
--   `lfence`, `pause` (`.hintop`). `mfence` is `siliconTable`'s row (x86isa refuses it).
-- ⭐ D441 §13 adds 2: `sqrtps` (`.vsqrtps`, since D295) and `sqrtpd` (`.vsqrtpd`), register forms.
-- ⭐ D635 (T0 of system mode) adds 2: `int3` (a trap) and `ud1` (a fault), `ud2`'s class.
-- ⭐ D636 (T1 of system mode) adds 4: `pushfq`, `popfq`, `cli` and `sti`.
-- ⭐ D637 (T2) adds 3: `rdtsc`, `cpuid` and `rdrand`.
theorem roster_size_is_253 : rosterSize = 253 := by decide

/-- ⭐⭐ P1 BATCH 20 — THE VECTOR COUNT, PINNED IN THE KERNEL, so that
`scripts/kernel_cost.py` can divide by it.

Batch 17 wrote that this denominator "could be pinned the same way" as
`rosterSize` and did not pin it, because the unit it wanted also needed an
ASSERTION count, which cannot be pinned — an assertion count is a property of
this file's TEXT and of no term in it.  Both halves of that were true, and
together they blocked ONE DESIGN rather than the goal: a gate on each
DECLARATION needs no assertion count at all, because dividing by the number of
declarations is the only thing an assertion count was ever for.  See D62.

⚠️ THE LITERAL IS THE POINT, exactly as it is for `roster_size_is_84`.  Growing
the vector table is a visible one-line change here, and `kernel_cost.py` reads
THIS literal — a number Lean proves equal to `vectors.length` — rather than
counting the table itself and possibly getting it wrong. -/
def vectorCount : Nat := vectors.length

-- ⭐ P2 BATCH 37 adds TEN: four unpack spellings at BOTH operand shapes (`x,x`
-- and `x,m`, which `Op.vbin`/`Op.vbinm` carry for free) plus two `movmskps`.
-- ⚠️ THE LITERAL IS THE HAND COUNT, NOT A NUMBER READ BACK OFF THE TABLE: 1000 +
-- 10 was written from what the batch INTENDED to add, and `decide` checking it
-- against `vectors.length` is what makes the two sources agree.  Deriving it from
-- the table would have made the gate confirm whatever the table happened to hold.
-- [[feedback-widening-a-gate-needs-a-second-source]]
-- ...and FOURTEEN vectors: the ten above plus the two shuffles at both shapes.
-- ⭐ P2 BATCH 32 (D140) adds EIGHT: each of the four compares at two register pairs.
-- ⭐ P2 BATCH 38 (D253) adds FIFTEEN: ten scalar (two register pairs, one memory
-- source) and five packed.
-- ⭐ P2 BATCH 39 (D258) adds TEN: five per conversion, three register and two
-- memory shapes each.
-- ⭐ P2 BATCH 40 (D261) adds THIRTEEN: seven binary32 and six binary64, at
-- both destination widths and both source shapes.
-- ⭐ SUB-GROUP B1 (D268) adds ELEVEN: five `mulsd` and six `mulss`, two register
-- pairs and three or four memory offsets each, all writing xmm0.
-- ⭐ SUB-GROUP B2 (D271) adds TWENTY-NINE: 4 addsd · 6 subsd · 4 divsd · 5 addss · 6 subss ·
-- 4 divss, each form's greedy cover over the 88 pre-states, all writing xmm0.
-- ⭐ SUB-GROUP B3 (D273) adds THREE `cvtsd2ss`: one register pair and two memory offsets, the
-- greedy cover over the zero-free sources, all writing xmm0.
-- ⭐ SUB-GROUP B4 (D276) adds SIX: three pairings x {register, memory}, all writing xmm0.
-- ⭐ S1 (desk `PE`, the CRC-32 v1 fire) adds FIVE: the four forms the CRC-32
-- routine executes that had no differential vector (`mov .d` reg<-imm, `not .d` at a
-- REGISTER, a base-less scaled-index LOAD, a POSITIVE rip-relative `lea`) plus the
-- matching base-less scaled-index STORE.  Measured at the object before they were
-- written: 0, 0, 0 and 1 existing entries respectively, the one being `cmp_rip_q`,
-- whose displacement is NEGATIVE.  They add five RUNS and no new coverage ROW --
-- every mnemonic was already carried, which is v1 §1.3's point: this table binds at
-- the MNEMONIC, so a full row set is not per-form evidence.
-- ⭐ SUB-GROUP B5 (D283) adds 19, chosen by a reach census over the 88 pre-states (D283 §1).
-- ⭐ SUB-GROUP B6a (D289) adds 12, three sources per form from a reach census (D289 §1).
-- ⭐ SUB-GROUP B6b (D292) adds 6, three sources per format from a reach census (D292 §1).
-- ⭐ SUB-GROUP B7 (D295) adds 3.
-- ⭐ THE WIDTH SIBLINGS (D327) add SIX, named by `scripts/primitive_census.py` as the forms
-- that complete the most public primitives: `cmovb`/`cmovae` at `.q`, `add`/`sub` reg-reg,
-- `neg` and the by-one `shr` at `.d`.  Each is a form this table already tested at another
-- width, so they add RUNS and no new coverage ROW.
-- ⭐ THE FOUR REMAINING WIDTH SIBLINGS (D329) add FOUR, the census's last † forms:
-- `mov imm,r` at `.b`, the by-one `rol` at `.d`, three-operand `imul` with a memory
-- source at `.d`, and `cmovns` at `.q`.  Runs, no new coverage ROW.
-- ⭐ D330 (W1b) adds EIGHT: `adcx` and `adox` at `.q` and `.d`, register and memory source.
-- ⭐ THE BIT STRING (D331) adds 28: the four `m,r` rows D23 declined, at w/l/q with RCX and
-- RDX offsets, three fixed far offsets, and one LOCK form.
-- ⭐ V8a (D347) adds ONE: `endbr64`, the census's largest uncovered row.
-- ⭐ D355 adds 23: `sub` `cmp` `xchg` `test` and the kernel's per-CPU forms through `%fs:`/`%gs:`.
-- ⭐ D356 adds 8: `movd`/`movq` between an XMM register and memory, both directions.
-- ⭐ D357 adds 8: `comis*`/`ucomis*` with a memory source, at `%xmm1` and `%xmm9`.
-- ⭐ D358 adds 3: `%xmm9` twins of the scalar stores whose `%xmm0` rows cannot see a dropped write.
-- ⭐ D402 adds 11: the MMX `movd`/`movq` forms, both directions, a low and a high register.
-- ⭐ D404 d1 adds 38: nineteen packed MMX binary operations, register and memory source.
-- ⭐ D404 d2 adds 8: the three high unpacks and packuswb.
-- ⭐ D406 adds 16: the eight MMX shifts by immediate, at an in-range count and at the lane width.
-- ⭐ D416 adds 16: the eight MMX shifts by a register count (mm1) and by an m64 count ((%rbx)).
-- ⭐ D432 adds 4: `ldmxcsr` and `stmxcsr` at `(%rbx)` and `0x4(%rbx)`.
-- ⭐ D436 part A adds 130: the 32 legacy compares at four shapes each, and `cvtps2pd` from x2 and x9.
-- ⭐ D437 part A adds 12: minpd at three shapes, maxpd at two, the two hints at a base and a displacement, and the
--   three no-operand forms.
-- ⭐ D441 §13 adds 4: sqrtps at `%xmm0, %xmm1` and `%xmm0, %xmm0`, sqrtpd at `%xmm0, %xmm1` and `%xmm10, %xmm13`.
-- ⭐ D413 adds 59: vir's S3 forms at rbp/rsi/rdi and r8–r15, setcc into the REX byte registers,
-- jcc rel32 backward, and mov at -8(%rsp) and disp(%rbx). Runs, no new coverage ROW.
-- ⭐ D478 adds 6: addps, addpd, sqrtps, cmpeqps, cmpeqpd and cvtpd2ps at the unaligned 0x8(%rbx), each refused on
-- both sides and priced by a plant. Runs, no new coverage ROW.
-- ⭐ D600 adds 100: one for each operand shape docs/FORM-COVERAGE.md counted with no vector (86), twelve LEAs for the address kinds, and two loads through FS with no displacement. Runs, no new coverage ROW.
-- ⭐ D619 adds 31: the locked forms of the corpus that only an unlocked vector had, 15 of user space and 16 of the kernel. Runs, no new coverage ROW.
-- ⭐ D635 adds 3: `int3` and `ud1` at a register and a memory form. Both models refuse each, so they say "it stops";
--   the kind and the RIP are silicon's (`hwprobe/t0_probe.c`).
-- ⭐ D636 adds 4, one for each of the four forms, on states of their own at CPL 0.
-- ⭐ D637 adds 5: `rdtsc`, `cpuid`, and `rdrand` of `%si`, `%esi` and `%rsi`.
-- ⭐ D653 adds 10: a count from CL at the ten pairs of operation and width that had none. Runs, no new coverage ROW.
theorem vector_count_is_1698 : vectorCount = 1698 := by decide

/-- ⭐⭐ THE CLAIM THAT `movdqa` AND `movdqu` ARE ONE OPERATION BETWEEN REGISTERS,
AS A THEOREM RATHER THAN THE COMMENT THAT FIRST STATED IT.

`Op.vmov` carries `aligned` because the two are different OPCODES (`66 0f 6f`
against `f3 0f 6f`) and the model must not print one name for the other. What it
must ALSO not do is let that flag change the state transition, because the rule
that separates the two mnemonics is stated of a MEMORY operand (SDM Vol. 2B,
MOVDQA: "the operand must be aligned on a 16-byte boundary") and between two
registers there is no address to align.

⚠️ THIS IS THE KIND OF SENTENCE THIS REPOSITORY HAS TWICE FOUND TO BE UNGATED
PROSE (D65). It is cheap to state as a theorem over both flag values and every
register pair, so it is stated. On the day the memory forms land, this theorem
is the one that must GAIN a hypothesis — and it will fail loudly rather than
quietly licence a wrong `movdqa`. -/
theorem vmov_kind_irrelevant (k k' : VMovKind) (d s' : XmmReg) (n : Nat) (c : Cpu)
    (hk : k.storeOnly = false) (hk' : k'.storeOnly = false) (ho : k.loadOnly = false) (ho' : k'.loadOnly = false) :
    step ⟨.vmov k d s', n⟩ c = step ⟨.vmov k' d s', n⟩ c := by
  -- ⭐ D421: over the kinds that HAVE a register form; the store-only two halt there (`step_vmov_store_only`).
  -- ⭐ D428: and the load-only one (`lddqu`) too.
  simp [step, hk, hk', ho, ho']

/-- ⭐⭐ THE ENUMERATION IS COMPLETE BY CONSTRUCTION. `cases` is exhaustive, so a
new `VMovKind` constructor makes THIS fail to compile — which is what lets the
theorem below quantify over `VMovKind.all` and mean "every kind". -/
theorem vmov_kinds_are_all_listed : ∀ k : VMovKind, VMovKind.all.contains k = true := by
  intro k; cases k <;> decide

/-- ⭐ AND THE OTHER HALF, STATED WHERE IT BITES: at MEMORY the kinds are NOT one
operation, and the partition that separates them is `VMovKind.aligned`.

⛔⛔ THIS THEOREM USED TO BE FOUR LITERALS AND ITS DOCSTRING CLAIMED OTHERWISE —
*"written as a claim about the derived flag rather than as four separate cases,
so a fifth mnemonic cannot be added without answering the question."* P2 batch 35
added a FIFTH and a SIXTH (`movapd`, `movupd`) and this theorem stayed TRUE,
GREEN and SILENT about both. The sentence described the theorem its author meant
to write, and a reader checking whether the rule was gated would have read the
sentence. ⇒ 🔑 **prose asserting that a check is exhaustive reads AS the
exhaustiveness check.** It is now quantified over `VMovKind.all`, which
`vmov_kinds_are_all_listed` holds to the TYPE, so the aligned/unaligned split is
a claim about every kind there is and a new one cannot pass unanswered.
[[feedback-a-citation-is-an-ungated-claim]] [[feedback-under-claims-are-unpoliced]] -/
theorem vhalf_are_all_listed : ∀ h : VHalf, VHalf.all.contains h = true := by
  intro h; cases h <;> decide

theorem vquad_are_all_listed : ∀ k : VQuadKind, VQuadKind.all.contains k = true := by
  intro k; cases k <;> decide

/-- ⭐⭐ P2 BATCH 36 — THE FOUR HALF-MOVE SPELLINGS ARE FOUR DISTINCT NAMES, stated
over the TYPES rather than over four literals someone remembered to write.  With
`vhalf_are_all_listed` and `vquad_are_all_listed` above, a new half or a new
spelling cannot be added without answering this. -/
theorem quad_mnemonics_are_distinct :
    ((VHalf.all.flatMap fun h => VQuadKind.all.map (quadMnemonic h)).eraseDups.length == 4)
      = true := by decide

/-- ⭐⭐⭐ P2 BATCH 36 — THE CLAIM THE DIFFERENTIAL CANNOT MAKE: the spelling is
ARCHITECTURALLY INERT.  `VQuadKind` is the mandatory prefix, the prefix selects
only the MNEMONIC, and so `step` must give the same answer for both members of a
pair at every state.

⛔⛔ NO VECTOR CAN WITNESS THIS, and that is why it is a theorem.  No differential
vector tests a spelling against its sibling, so a model that decoded `66 0f 12` as
`movlps` would score IDENTICALLY on every case in the table — the same hole batch
35 recorded for `movapd`, and batch 19's reason for proving the `andps`/`pand`
identity rather than testing it.  The bytes are held apart by
`scripts/check_encodings.py`; the SEMANTICS is held together here.

⚠️ MEASURED ON K BEFORE IT WAS WRITTEN, not derived from the prefix rule:
`movlps`/`movlpd` and `movhps`/`movhpd` are bit-identical in all four positions of
`vendor/k-x86-64`'s rules (D160). -/
theorem quad_spelling_is_inert (h : VHalf) (k k' : VQuadKind)
    (d : XmmReg) (ea : Ea) (len : Nat) (s : Cpu) :
    step ⟨.vloadq h k d ea, len⟩ s = step ⟨.vloadq h k' d ea, len⟩ s := by
  cases h <;> rfl

theorem quad_store_spelling_is_inert (h : VHalf) (k k' : VQuadKind)
    (ea : Ea) (r : XmmReg) (len : Nat) (s : Cpu) :
    step ⟨.vstoreq h k ea r, len⟩ s = step ⟨.vstoreq h k' ea r, len⟩ s := by
  cases h <;> rfl

theorem vmov_alignment_is_by_kind :
    (VMovKind.all.filter VMovKind.aligned == [.dqa, .aps, .apd, .ntdq, .ntps]
     && VMovKind.all.filter (fun k => !k.aligned) == [.dqu, .ups, .upd, .lddqu]
     && VMovKind.all.length == 9) = true := by decide

/-- ⭐ D421 — THE STORE-ONLY PARTITION, over the type (`vmov_kinds_are_all_listed`): exactly `movntdq` and `movntps` are
store-only, and every store-only kind is aligned, so the unaligned kinds are all load-and-store kinds. -/
theorem vmov_store_only_is_by_kind :
    (VMovKind.all.filter VMovKind.storeOnly == [.ntdq, .ntps]
     && (VMovKind.all.filter VMovKind.storeOnly).all VMovKind.aligned) = true := by decide

/-- ⭐ D428 — THE LOAD-ONLY PARTITION, over the type: exactly `lddqu` is load-only, it is not also store-only, and every
load-only kind is UNALIGNED, which is what lets a store arm test `loadOnly` after the alignment check. -/
theorem vmov_load_only_is_by_kind :
    (VMovKind.all.filter VMovKind.loadOnly == [.lddqu]
     && (VMovKind.all.filter VMovKind.loadOnly).all (fun k => !k.aligned && !k.storeOnly)) = true := by decide

/-! ### ⛔ THE PRODUCT THAT WAS GROWING, AND WHAT IT ACTUALLY WAS

P1 batch 9 handed on a scaling problem with a diagnosis: this module's kernel
time ran 378 → 1960 → 3130 → 6520 ms across batches 3, 5, 7 and 9, and the cause
was recorded as (assertions × vectors × PRE-STATES).

⭐ BATCH 10 MEASURED IT INSTEAD OF INHERITING IT, AND THE PRE-STATES ARE NOT IN
IT.  Adding batch 10's eight new theorems — three of them over (vector ×
pre-state) — cost **720 ms**.  Adding batch 10's THIRTY-THREE VECTORS, with no
new theorem at all, cost **2400 ms**.  The vector table grew 7% and the module
grew 37%.

So the growing factor is the VECTOR TABLE, and a batch multiplies it against
the table rows as well: 35 → 45 rows is +29%, 474 → 507 vectors is +7%.  Three
theorems here were each a (rows × vectors) sweep of STRING equalities — 22 815
of them at batch 10's 45 × 507, on `List Char` — and `hasMemDestVector` re-swept
the WHOLE vector table once per claiming row.

⚠️ The two figures above are batch 10's and are left at batch 10's values on
purpose: they are the MEASUREMENT that motivated the collapse, and a measurement
re-typed at each batch stops being one.  The shapes below are stated without
counts for the opposite reason — they describe what the code does, and a count
in that sentence is prose no gate reads, drifting one batch after it is written.

Collapsing the inner factor once instead of per row (`vectorMnemonics`,
`memDestMnemonics`) and hoisting the pre-states' 80-byte background pattern to a
closed constant (`Tests/Vectors.lean`, `baseMem`) takes the module 9640 → 8250
ms.  None of it weakens anything: `List.contains` and `List.all` cannot tell a
list from its duplicate-free image, and the hoisted bytes are identical.

⛔ AND THE HONEST PART: THAT RECOVERED 1390 OF THIS BATCH'S OWN 2400 ms, SO 1010
ms OF THE GROWTH IS STILL UNACCOUNTED FOR.  The three collapses were aimed at
the products that were easiest to SEE, and between them they explain a little
over half of what the vectors cost.  The remainder is somewhere in the ~20 other
theorems that scan the table, and the next head should measure per theorem
rather than reason about shapes — which is the mistake this note is correcting
in its own inherited diagnosis.  The ceiling is untouched at 19560 with 2.4×
headroom, so there is room to do that properly rather than under pressure.

⚠️ STAMP, P2 BATCH 12 (D105): everything above is batch 10's, and one sentence of
it is no longer true of the code below it.  `vectorCoverage` is no longer a
(rows × vectors) sweep of string equalities at all — it CHECKS a generated
certificate (`Tests/VectorRuns.lean`) and works in `Nat`, 2 250 → 990 ms — and the
per-theorem measurement this note asked the next head for is in D105 §1.  The
note is kept because the measurement that motivated it is still the honest
record of how the cost was found; it is stamped because a description of a shape
the file no longer has reads, to the next head, exactly like a description of the
shape it does. -/

/-- Adjacent equal mnemonics collapsed to one: the vector table's RUNS, in the
table's own order.  One comparison per vector and no search — this is the only
pass over the 854 vectors that `vectorCoverage` makes. -/
def collapseAdjacent : List String → List String
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a == b then collapseAdjacent (b :: t) else a :: collapseAdjacent (b :: t)

/-- The mnemonics the differential vector table exercises, run by run. -/
def mnemonicRuns : List String := collapseAdjacent (vectors.map Vec.mnemonic)

/-- The coverage table's mnemonics, in the table's order. -/
def tableMnemonics : List String := tableP0.map Row.mnemonic

/-- ⭐⭐⭐ P2 BATCH 12 (D105) — THE SAME FOUR FACTS, CHECKED AGAINST A CERTIFICATE
INSTEAD OF SEARCHED FOR.  The previous spelling deduplicated the 854 vector
mnemonics and swept the table against the result: 2 250 ms, against a ceiling of
2 320 that the next batch crossed on its own.  Four cheaper spellings were
measured and REFUTED first, and each refutation is worth more than the shape it
killed (D105): hoisting the table's map out of the lambda changed NOTHING (the
map is under 50 ms); dropping the dedup and sweeping raw lists was 2.7x WORSE
(6.1 s); collapsing duplicate runs before the dedup — the route the previous
head reverted on a module-level reading — is 8% measured DECLARATION to
declaration, because the dedup's cost is the DISTINCT-against-distinct
comparisons (801 ms for 111 alone) that no de-duplication of the input can
remove; and `mergeSort` does not reduce in the kernel at all.

⭐ WHAT MAKES IT CHEAP IS THAT THE KERNEL STOPS SEARCHING.  `Tests/VectorRuns.lean`
is GENERATED (`lake exe x86lean-diff runs`, gated byte-for-byte in CI exactly as
`docs/COVERAGE.md` is) and names, for each run of equal mnemonics, the INDEX of
the row that run exercises.  The kernel then only compares lists element by
element and works in `Nat`:

* conjunct 1 — every run's mnemonic IS the mnemonic of the row its index names.
  ⛔ THIS IS THE CONJUNCT THAT GIVES THE OTHER THREE THEIR MEANING: without it
  the index list is arbitrary numbers, and a certificate that lied about a run
  would make the coverage facts below true of nothing.  It is also the arm that
  fails first when either table changes without the other.
* conjunct 2 — every row index 0..rosterSize-1 is named by some run: every row
  is exercised by a vector.
* conjunct 3 — no run names an index outside the table.  Without it a mnemonic
  ABSENT from the table would take `List.idxOf`'s out-of-range answer and
  conjunct 1's `getD` default would be free to agree with it.
* conjunct 4 — the runs name exactly `rosterSize` distinct rows.

`decide`, one declaration, so the reduction is shared: 990 ms for the four. -/
theorem vectorCoverage :
    (mnemonicRuns == vectorRunIdx.map (fun i => tableMnemonics.getD i "")
     && (List.range rosterSize).all (fun i => vectorRunIdx.contains i)
     && vectorRunIdx.all (fun i => i < rosterSize)
     && (vectorRunIdx.eraseDups.length == rosterSize)) = true := by decide

/-- ⛔ THE BRIDGE, STATED SEPARATELY BECAUSE EVERYTHING BELOW LEANS ON IT: the
generated run-index is not data anyone trusts, it is a claim the kernel checks
against BOTH tables at once. -/
theorem vector_runs_name_their_rows :
    (mnemonicRuns == vectorRunIdx.map (fun i => tableMnemonics.getD i "")) = true := by
  have h := vectorCoverage; simp only [Bool.and_eq_true] at h; exact h.1.1.1

/-- ⭐ EVERY ROW IS BACKED BY AT LEAST ONE DIFFERENTIAL VECTOR.  A tier claim for
a form nothing executes is a claim backed by nothing.  Read WITH
`vector_runs_name_their_rows`: this says every row index is named by a run, and
that says the run naming it really does exercise that row's mnemonic. -/
theorem every_row_has_a_vector :
    ((List.range rosterSize).all (fun i => vectorRunIdx.contains i)) = true := by
  have h := vectorCoverage; simp only [Bool.and_eq_true] at h; exact h.1.1.2

/-- And every vector's mnemonic is one the table knows about, so a form cannot
be tested while being absent from the published coverage: no run names a row
that is not there.  ⚠️ Read as a claim about VECTORS this is the index half only;
`every_vector_mnemonic_is_in_the_table` below is the whole statement, and it is
what this theorem existed to say before batch 12 changed the vocabulary. -/
theorem every_vector_has_a_row :
    (vectorRunIdx.all (fun i => i < rosterSize)) = true := by
  have h := vectorCoverage; simp only [Bool.and_eq_true] at h; exact h.1.2

/-- ⛔⛔ THE HOLE THE RUN LIST COULD HAVE OPENED, CLOSED BY PROOF RATHER THAN BY
COMMENT.  Every theorem above speaks about the RUNS, and the runs are produced by
`collapseAdjacent`.  If that function ever dropped a mnemonic instead of merely
collapsing repeats of it, every claim above would go on holding about a list that
had quietly stopped mentioning some vector — the exact failure this repository
keeps finding in ITS OWN gates (an observation narrower than the thing it
reports on).  The previous spelling could not have this defect because it swept
every vector's mnemonic directly.  So the property is proved, once, for all
lists: collapsing loses no member.  ⚠️ No `decide` here — it is a proof about the
function, not a computation over the table, and it therefore costs the kernel
nothing that grows. -/
theorem mem_collapseAdjacent :
    ∀ (l : List String) (x : String), x ∈ l → x ∈ collapseAdjacent l := by
  intro l
  induction l using collapseAdjacent.induct with
  | case1 => intro x h; cases h
  | case2 a => intro x h; simpa [collapseAdjacent] using h
  | case3 a b t hab ih =>
      intro x h
      rw [collapseAdjacent, if_pos hab]
      have hab' : a = b := by simpa using hab
      cases h with
      | head => exact ih _ (by simp [hab'])
      | tail _ h' => exact ih x h'
  | case4 a b t hab ih =>
      intro x h
      rw [collapseAdjacent, if_neg hab]
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem _ (ih x h')

/-- ⭐ AND THE PUBLISHED FACT, IN THE VOCABULARY IT WAS ALWAYS IN: every mnemonic
the differential vectors exercise is one the coverage table names.  This is the
statement `every_vector_has_a_row` used to make directly, reassembled from the
four conjuncts and the lemma above — the certificate's indices are in range, the
row each index names carries the run's own mnemonic, and no vector was lost on
the way into a run. -/
theorem every_vector_mnemonic_is_in_the_table (m : String)
    (h : m ∈ vectors.map Vec.mnemonic) : m ∈ tableMnemonics := by
  have hm : m ∈ mnemonicRuns := mem_collapseAdjacent _ m h
  have hb : mnemonicRuns = vectorRunIdx.map (fun i => tableMnemonics.getD i "") :=
    eq_of_beq vector_runs_name_their_rows
  rw [hb, List.mem_map] at hm
  obtain ⟨i, hi, heq⟩ := hm
  have hlt : i < rosterSize := by
    have := List.all_eq_true.mp every_vector_has_a_row i hi
    simpa using this
  have hlen : tableMnemonics.length = rosterSize := by
    simp [tableMnemonics, table_row_count]
  have hidx : i < tableMnemonics.length := by omega
  have hget : tableMnemonics.getD i "" = tableMnemonics[i] := by
    simp [List.getD, List.getElem?_eq_getElem hidx]
  rw [hget] at heq
  exact heq ▸ List.getElem_mem hidx

/-- Every implemented mnemonic is exercised by at least one differential vector
— the count above is matched by the vector table, not merely by the roster. -/
theorem vectors_cover_the_roster :
    vectorRunIdx.eraseDups.length = rosterSize := by
  have h := vectorCoverage
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-- No form is in the `T-absent` tier: every roster form is modelled.
When P1 adds a refused form this theorem is the one that must change, and
changing it is a deliberate act rather than a silent drift. -/
theorem no_absent_forms_at_p0 :
    (tableP0.filter (fun r => r.tier == Tier.absent)).length = 0 := by decide

/-- Every form's decode trust is `xed` at P0 — nothing here is proved-decoded.
This theorem is what makes the decode-trust column an ASSERTION rather than a
decoration: when P4 lands a proved decoder, this fails and must be updated. -/
theorem all_decode_trust_is_xed_at_p0 :
    tableP0.all (fun r => r.decode == DecodeTrust.xed) = true := by decide

/-- The forms that draw from the undefined-bit oracle are EXACTLY the ones the
table marks `T-frame`.  This is the table's tier column checked against its own
undefined column — an internal consistency the reader would otherwise have to
verify by eye across twenty rows. -/
theorem frame_tier_iff_undefined_bits :
    tableP0.all (fun r => (r.tier == Tier.frame) == !r.undefined.isEmpty) = true := by decide

/-! ## The pre-state set's own coverage

⭐ THESE ASSERT PROPERTIES OF THE PRE-STATES, NOT OF THE MODEL, and that is the
gap they close.  Every other check here asks whether the table matches the AST.
None of them can see that a rule's boundary has stopped being crossed — the
coverage table would read exactly the same, every vector would still run, and
the differential run would still come back clean, because a rule nothing
exercises cannot disagree with anything.

The carry boundary was crossed by ACCIDENT before P1 batch 2 noticed
(`Tests/Vectors.lean`, `carryBoundary`): two adjacent constants in `adversarial`
happen to be complements. An accident is not a gate. -/

/-- Some pre-state puts `adc` exactly on the carry boundary at width q: the two
operands sum to `2^64 - 1`, so the carry-in ALONE decides the carry-out. -/
theorem pre_states_cross_the_carry_boundary_q :
    (preStates 1 8).any (fun s =>
      s.flags.cf && (s.regs.rax + s.regs.rcx == 0xFFFFFFFFFFFFFFFF)) = true := by decide

/-- And at width b, where the operands are truncated to a byte. -/
theorem pre_states_cross_the_carry_boundary_b :
    (preStates 1 8).any (fun s =>
      s.flags.cf && ((s.regs.rax &&& 0xFF) + (s.regs.rcx &&& 0xFF) == 0xFF)) = true := by decide

/-- The borrow boundary for `sbb`: minuend equals subtrahend with CF set, so the
borrow comes only from the carry-in. -/
theorem pre_states_cross_the_borrow_boundary :
    (preStates 1 8).any (fun s =>
      s.flags.cf && (s.regs.rax == s.regs.rcx)) = true := by decide

/-- ⚠️ AND BOTH VALUES OF CF ARE PRESENT.  A pre-state set in which CF is always
set, or never, makes every carry-reading form a constant function of its
operands and the differential run cannot tell `adc` from `add`. -/
theorem pre_states_sweep_cf :
    ((preStates 1 8).any (fun s => s.flags.cf)
      && (preStates 1 8).any (fun s => !s.flags.cf)) = true := by decide

/-! ### P1 BATCH 14 — the zero source, and the encodings that do not exist

⭐ THE ZERO SOURCE IS THE ONLY STATE IN WHICH FOUR OF THIS BATCH'S SIX FORMS SAY
ANYTHING UNUSUAL: `bsf`/`bsr` leave the destination undefined there, and
`lzcnt`/`tzcnt` answer the operand width and set CF there.  Batch 14 claimed it
needed no new pre-state because `preStates`' diagonal arm already reaches it.
⛔ THAT CLAIM IS ASSERTED HERE RATHER THAN BELIEVED — it is exactly the shape of
claim D14, D26 and D27 each caught being false after the fact, and each time the
run had been green. -/

/-- A pre-state in which the REGISTER source of an `r,r` form is zero. -/
theorem bit_counting_reaches_a_zero_register_source :
    (preStates 1 8).any (fun s => s.regs.rcx == 0) = true := by decide

/-- ⭐ AND ONE IN WHICH THE MEMORY SOURCE IS ZERO TOO, which is a separate fact:
the `r,m` vectors read the eight bytes at RBX, not RCX, and a batch that checked
only the register shape would have left half its forms never reaching their
interesting state.  `mkPre` writes `c` to that span, so this asks whether some
pre-state has BOTH the pointer and zero bytes behind it. -/
theorem bit_counting_reaches_a_zero_memory_source :
    (preStates 1 8).any (fun s =>
      s.regs.rbx == 0x2000 && s.readMem .q 0x2000 == 0) = true := by decide

/-- ⚠️ AND A NON-ZERO SOURCE IS REACHED AS WELL, in both shapes.  Without this
the two theorems above would be satisfied by a pre-state set that was ALL zeros,
in which `bsf` is undefined everywhere and nothing is tested. -/
theorem bit_counting_reaches_a_nonzero_source :
    ((preStates 1 8).any (fun s => s.regs.rcx != 0)
      && (preStates 1 8).any (fun s => s.regs.rbx == 0x2000 && s.readMem .q 0x2000 != 0)) = true := by
  decide

/-- ⭐ THE FORMS THIS MODEL DECLINES, STATED AS THE EXACT LIST.  Six (kind,
width) pairs have no encoding: none of the six mnemonics has an 8-bit form, and
`blsi` is VEX-encoded with VEX.W selecting 32 or 64, so it has no 16-bit one.

⛔ STATED AS THE PAIRS AND NOT AS A COUNT, for the reason
`mem_dest_rewrite_changed_exactly_the_three_operand_rows` is: a count of seven
is satisfied by any seven pairs changing hands, and the pair that would actually
go wrong here — `blsi` at `.w` — is the one a reader is most likely to forget. -/
theorem bitcnt_declined_forms_are_exactly_the_unencodable_ones :
    (([BitCntKind.popcnt, .lzcnt, .tzcnt, .bsf, .bsr, .blsi].flatMap (fun k =>
        [Size.b, .w, .d, .q].filterMap (fun sz =>
          if bitcntEncodable k sz then none else some (k, sz))))
      = [(.popcnt, .b), (.lzcnt, .b), (.tzcnt, .b), (.bsf, .b), (.bsr, .b),
         (.blsi, .b), (.blsi, .w)]) := by decide

/-- And every (kind, width) pair the model DOES accept has a differential vector
at both operand shapes — so `r,r · r,m` in the coverage table is backed rather
than asserted. -/
theorem bitcnt_encodable_forms_all_have_both_shapes :
    ([BitCntKind.popcnt, .lzcnt, .tzcnt, .bsf, .bsr, .blsi].all (fun k =>
      [Size.b, .w, .d, .q].all (fun sz =>
        !bitcntEncodable k sz ||
          (vectors.any (fun v => match v.instr.op with
             | .bitcnt k' sz' _ (.reg _ _) => k' == k && sz' == sz
             | _ => false)
           && vectors.any (fun v => match v.instr.op with
             | .bitcnt k' sz' _ (.mem _) => k' == k && sz' == sz
             | _ => false))))) = true := by decide

/-! ### P1 BATCH 17 — the multiply-divide group's own claims

⚠️ THE FIRST OF THESE IS THE ONE BATCH 16 WOULD HAVE WANTED.  `imulrEncodable`
looks exactly like `bitcntEncodable` and this time the resemblance is honest —
both record forms with NO ENCODING — so the theorem is written in the same
shape, and the difference from batch 16's `repApplies` (a roster PARTITION,
whose rejected pairs all assemble) is left stated in the AST rather than
rediscovered here. -/

theorem imulr_declined_widths_are_exactly_the_byte :
    ([Size.b, .w, .d, .q].filter (fun sz => !imulrEncodable sz)) = [.b] := by decide

/-- ⭐ EVERY ONE-OPERAND MEMBER OF THE GROUP HAS A VECTOR AT EVERY WIDTH.  The
coverage row says `r — b/w/l/q`, and this is what backs it: four kinds times
four widths, all sixteen present with a register source. -/
theorem muldiv_all_kinds_and_widths_have_a_register_vector :
    (MulDivKind.all.all (fun k =>
      [Size.b, .w, .d, .q].all (fun sz =>
        vectors.any (fun v => match v.instr.op with
          | .muldiv k' sz' (.reg _ _) => k' == k && sz' == sz
          | _ => false)))) = true := by decide

/-- ⭐⭐ AND THE MEMORY CLAIM IS BACKED AT EXACTLY THE WIDTHS IT NAMES — `b` and
`q` for `mul` and `imul`, all four for `div` and `b`, `l` and `q` for `idiv` (D600), no more and no less.

⛔ THIS IS THE GATE THE `shapes` COLUMN NEEDED AND `mem_dest_claims_are_backed`
CANNOT GIVE: a memory operand that is a SOURCE is invisible to every
memory-DESTINATION gate in this file, so `mul`'s `m` claim had nothing reading
it.  Writing `m — b/w/l/q` would have been an over-claim no gate could see,
which is D47's shape in the column beside the one D47 was about.  Stated as an
EQUALITY so it fails in both directions: adding a `.w` memory vector without
widening the row breaks it too. -/
theorem muldiv_memory_vectors_are_exactly_the_rows :
    (MulDivKind.all.map (fun k =>
      [Size.b, .w, .d, .q].filter (fun sz =>
        vectors.any (fun v => match v.instr.op with
          | .muldiv k' sz' (.mem _) => k' == k && sz' == sz
          | _ => false))))
      = [[.b, .q], [.b, .q], [.b, .w, .d, .q], [.b, .d, .q]] := by decide

/-- `imul`'s two- and three-operand forms have a vector at each ENCODABLE width,
and none at `.b` — the other direction of `imulr_declined_widths_are_exactly_
the_byte`, over the vector table rather than over the table of encodings. -/
theorem imulr_vectors_exist_exactly_where_encodable :
    ([Size.b, .w, .d, .q].all (fun sz =>
      (vectors.any (fun v => match v.instr.op with
        | .imulr sz' _ _ none => sz' == sz
        | _ => false) == imulrEncodable sz)
      && (vectors.any (fun v => match v.instr.op with
        | .imulr sz' _ _ (some _) => sz' == sz
        | _ => false) == imulrEncodable sz))) = true := by decide

/-! ### P1 BATCH 18 — the three claims this batch would otherwise have made only
in prose

⛔ EACH OF THESE IS A SENTENCE A COMMENT ALREADY SAYS, TURNED INTO SOMETHING THAT
FAILS.  The repository's own law: a column — or a sentence — no gate reads is
wrong wherever nobody looked, and a TRUE disclaimer is worse than none, because
it reassures. -/

/-- ⛔⛔ NO `cmpxchg` VECTOR NAMES THE ACCUMULATOR AS ITS DESTINATION, and the
whole batch rests on it.  `cmpxchg` compares AL/AX/EAX/RAX — not an operand —
with the destination, so a vector whose destination is RAX compares the
accumulator with itself, ZF is 1 in every pre-state, and the branch that writes
the accumulator is UNREACHABLE.  Both observation arms would then agree with the
model everywhere and report a pass while measuring half an instruction.

⚠️ It is stated as an ALL over the vector table rather than as a note beside the
seven vectors, because the failure it guards against is a vector added LATER by
someone who read the seven and copied the shape without the reason. -/
theorem cmpxchg_vectors_never_target_the_accumulator :
    vectors.all (fun v => match v.instr.op with
      | .cmpxchg _ (.reg r _) _ => r != .rax
      | _ => true) = true := by decide

/-- ⛔⛔ D52, FROM THE VECTOR SIDE: at `.w` the double shifts have MEMORY vectors
with an IMMEDIATE count and none with CL — because `step` refuses that
combination and the oracle does not, so a vector there would be a refusal
disagreement rather than a test.

⚠️ IT IS AN EQUALITY AND SO FAILS IN BOTH DIRECTIONS.  A CL vector appearing at
`.w` in memory is the over-claim; the immediate vectors QUIETLY DISAPPEARING is
the under-claim, and that half is the one nobody looks for — it would leave the
refusal looking like a decision to skip the width entirely. -/
theorem dshift_memory_vectors_at_w_are_immediate_only :
    ((vectors.any (fun v => match v.instr.op with
        | .dshift _ .w (.mem _) _ (.imm8 _) => true
        | _ => false))
    , (vectors.any (fun v => match v.instr.op with
        | .dshift _ .w (.mem _) _ .cl => true
        | _ => false))) = (true, false) := by decide

/-- ⭐ THE FIVE IMMEDIATES ARE THE FIVE BRANCHES, AS A SET.  `$0` is the
no-operation, `$1` the one count at which OF is defined, `$5` the ordinary case,
`$16` the exact boundary at `.w` where the answer is the source, and `$20` past
it, where the destination is undefined.  Written as an equality on the sorted set
so that losing one — the cheapest way for this batch's coverage to rot — is a
failure rather than a smaller number nobody notices.

⚠️ Stated as TWO `all`s rather than as a sorted list, because `List.mergeSort`
is defined by well-founded recursion and the kernel does not unfold it — the
`String.splitOn` trap of `memDestHere`, in a different function.  Both directions
are here for the reason the equality was wanted: one says no branch is missing,
the other says no immediate is present that is not one of the five. -/
theorem dshift_immediates_are_the_five_branches :
    (([0, 1, 5, 16, 20] : List Nat).all (fun c =>
        vectors.any (fun v => match v.instr.op with
          | .dshift _ _ _ _ (.imm8 i) => i.toNat == c
          | _ => false))
     && vectors.all (fun v => match v.instr.op with
          | .dshift _ _ _ _ (.imm8 i) => ([0, 1, 5, 16, 20] : List Nat).contains i.toNat
          | _ => true)) = true := by decide

/-! ### P1 BATCH 3 — the MEMORY OPERAND's own coverage

⛔ THE HOLE THESE CLOSE WAS FOUND BY LOOKING, NOT BY A FAILURE.  Until batch 3
`mkPre` wrote the SAME 32-byte pattern into the data window in every pre-state,
so every `_rm_` form shipped by batches 1 and 2 — twenty vectors — read one
single source value seventy-four times.  Nothing was wrong: the runs were green
and the green was real.  But a form whose source operand never moves is ONE test
reported as seventy-four, and no gate in this repository could see the
difference, because the coverage table counts FORMS and the differential run
counts CASES and neither counts VALUES.

The window's operand span now carries RCX, so a memory operand sweeps exactly as
a register one does.  These three theorems are what stop it silently reverting:
the first states the invariant, the second states that the invariant has TEETH
(a constant window satisfies the first only if RCX is also constant, and it is
not), the third states the margin still is not swept, so an over-wide access
remains visible. -/

/-- The memory operand every vector addresses IS the value RCX carries. -/
theorem memory_operand_mirrors_rcx :
    (preStates 1 8).all (fun s => s.mem.readSize .q 0x2000 == s.regs.rcx) = true := by decide

/-- ⚠️ AND IT REALLY SWEEPS.  Twenty distinct values at least — the whole
adversarial list — so a memory operand is a peer of a register operand and not a
constant wearing its shape. -/
theorem memory_operand_sweeps :
    20 ≤ ((preStates 1 8).map (fun s => s.mem.readSize .q 0x2000)).eraseDups.length := by
  decide

/-- The MARGIN on either side of the operand span keeps its fixed pattern, which
is what makes a store that ran off the end of its width visible as a difference
OUTSIDE the span rather than not at all. -/
theorem memory_window_margin_is_fixed :
    (preStates 1 8).all (fun s =>
      s.mem.read 0x1ff0 == 0xA0 && s.mem.read 0x2008 == 0xB8) = true := by decide

/-! ### ⭐⭐ THE PRE-STATE'S FIXED ADDRESSES, MADE CHECKABLE (2026-09-06, row ES item 3)

These four registers and two segment bases are the only addresses `mkPre` fixes,
and until now every claim about them was a COMMENT: *"RBX and RSP are fixed so
the memory windows mean the same thing in every vector"*, *"`fsBase + 0x28 =
0x2000`"*, *"forty bytes apart, so no width overlaps the other, and one step in
EITHER direction stays inside the watched window"*.

⛔ THE REASON TO CONVERT THEM NOW IS NOT TIDINESS.  The hardware co-simulation
fork (`docs/COSIM-DESIGN.md` §7.2) turns on whether these addresses can be MOVED:
both `0x1fe0` and `0x7fe0` are below the 0x10000 floor that Linux AND Windows put
under a user mapping, so a hardware runner either lowers a sysctl (Linux only) or
relocates — and relocation is a rewrite of ~200 literal sites in which `0x8000`
is BOTH the stack pointer AND the 16-bit sign boundary of the `adversarial`
sweep.  A blind rename would silently change WHAT IS TESTED while appearing to
change only WHERE IT RUNS.

⇒ ⭐ AND MY OWN FIRST ANSWER WAS THE MORE EXPENSIVE HALF.  §7.7 recommended
NAMING the anchors — turning the literals into `def`s — and naming is not what
buys the safety, because a renamed constant is still one edit away from a wrong
relocation and nothing would say so.  What buys it is a THEOREM that reads the
anchors OUT OF THE PRE-STATES and states their relationship to `windows`: get a
relocation wrong afterwards and the KERNEL says so, whether the addresses are
literals or names.  The names cost kernel time in a `decide`-hot fold; the
theorems cost none of the hot path and are strictly stronger.
⇒ 🔑 A REFACTOR AND AN ASSERTION ARE NOT TWO ROUTES TO THE SAME PLACE — the
assertion is what makes the refactor SAFE, so it is the half to buy first, and
the half to buy if only one is bought.

⚠️ Every one of these reads the anchors from `preStates`.  A list of the six
addresses written out here would be a COPY of `mkPre`, not a reading of it, and
two copies of one fact agree exactly when both are wrong. -/

/-- ⭐⭐ EVERY ADDRESS `mkPre` FIXES LANDS IN A WATCHED WINDOW, with its widest
access fitting.  `segmentedAddressesLandInAWatchedWindow` says this of the eight
SEGMENTED vectors' computed addresses; nothing said it of the anchors themselves,
so `rsi`, `rdi` and the two segment bases were resting on a comment.

⚠️ Eight bytes for every anchor, which is STRICTER than the truth for the narrow
accesses — the direction a bound may err in. -/
theorem anchors_land_in_a_watched_window :
    ((preStates 1 8).all (fun s =>
      [s.regs.rsi, s.regs.rbx, s.regs.rdi, s.regs.rsp,
       s.fsBase + 0x28, s.gsBase + 0x28].all (fun a =>
        windows.any (fun w =>
          w.base ≤ a && a + 8 ≤ w.base + BitVec.ofNat 64 w.len)))) = true := by
  decide

/-- ⭐⭐⭐ AND EACH ANCHOR SITS AT A DECLARED OFFSET FROM ITS WINDOW'S BASE — OR
AT A DECLARED DEPARTURE FROM ONE.  This is the theorem that makes a relocation
two numbers: change the two `windows` bases and every fixed address must follow
by exactly these offsets, or this goes red.

⛔⛔ MY FIRST VERSION OF THIS THEOREM WAS FALSE AND THE KERNEL SAID SO, which is
the whole reason it is worth having.  I wrote it as a property of `mkPre` and
then quantified it over `preStates` — **a superset**.  Four of these states are
built by `mkStringPtr` and deliberately put RSI and RDI at width boundaries
(`0x1fff`/`0x7fff`, `0x2000`/`0x8000`), because P1 batch 15 needed a string
pointer that CROSSES one.
⇒ 🔑 A CLAIM ABOUT ONE CONSTRUCTOR, ASSERTED OVER A LIST THAT SEVERAL
CONSTRUCTORS FEED, IS A CLAIM ABOUT THE WRONG SUBJECT — and the direction it
fails in is the loud one only because a kernel was checking.  Written as prose it
would have read as true, because `mkPre` really does fix those registers.

⭐ AND THE REPAIR IS STRONGER THAN THE CLAIM I MEANT TO MAKE.  Rather than
narrowing the subject back to `mkPre`, the departures are NAMED: RSI and RDI may
be the anchor **or** one of the two boundary values, each written as an offset
from a window base so it relocates with everything else.  A NEW constructor that
quietly moves an anchor to some fourth value now goes red here, which the
`mkPre`-only version would have permitted in silence.

⛔ THE `| _ => false` ARM IS LOAD-BEARING.  A wildcard returning `true` would
make the whole claim vacuous the day `windows` grows a third entry — the shape
whose gaps all fall the silent way — so a changed window COUNT fails here rather
than passing by not applying. -/
theorem anchors_are_declared_offsets_or_declared_departures :
    ((preStates 1 8).all (fun s =>
      match windows with
      | [d, k] =>
          -- Never moved by any constructor in this file.
          s.regs.rbx == d.base + 0x20 && s.regs.rsp == k.base + 0x20
            && s.fsBase == d.base - 0x08 && s.gsBase == d.base + 0x08
          -- Moved, deliberately, by `mkStringPtr` and to exactly these two
          -- width boundaries — one in each window.
            && (s.regs.rsi == d.base + 0x08
                || s.regs.rsi == d.base + 0x1f || s.regs.rsi == d.base + 0x20)
            && (s.regs.rdi == d.base + 0x30
                || s.regs.rdi == k.base + 0x1f || s.regs.rdi == k.base + 0x20)
      | _ => false)) = true := by
  decide

/-- ⭐ AND THE TWO SEGMENT BASES REACH THE OPERANDS THEY WERE CHOSEN TO REACH.
`mkPre`'s note says *"`fsBase + 0x28 = 0x2000` and `gsBase + 0x28 = 0x2010` — the
two swept operands in the data window"*, and that sentence is the entire reason
the FS and GS cases address anything meaningful.  A base edited to a plausible
neighbour would leave both segment vectors reading margin bytes, which both
models would render identically.

⚠️ THE GS HALF IS STATED ABOUT THE ADDRESS, NOT ABOUT RDI, and that is the same
correction as above rather than a stylistic choice: `0x2010` is where the swept
operand LIVES, and RDI merely points there in the states `mkPre` builds.  My
first version compared `gsBase + 0x28` to `s.regs.rdi` and the kernel refuted it
on the two string-boundary states — where RDI is somewhere else on purpose and
the operand has not moved at all. -/
theorem segment_bases_reach_their_declared_operands :
    ((preStates 1 8).all (fun s =>
      match windows with
      | [d, _] => s.fsBase + 0x28 == d.base + 0x20 && s.gsBase + 0x28 == d.base + 0x30
      | _ => false)) = true := by
  decide

/-- ⚠️ AND THE TWO BASES DIFFER, which is what makes FS and GS distinguishable at
all.  `mkPre`'s note argues it — *"with one base for both, a model that read GS's
base for an FS access would agree in every case"* — and an argument is not a
gate. -/
theorem segment_bases_are_distinct :
    ((preStates 1 8).all (fun s => s.fsBase != s.gsBase)) = true := by decide

/-- ⭐ SOME VECTOR PUTS A MEMORY OPERAND IN A `cmp` DESTINATION.  This is the
shape a `cmp` that writes its result back is invisible without — the harness
selftest's hard arm was run with these vectors deleted and caught NOTHING
(docs/DIFFERENTIAL-P1-BATCH3.md), so this theorem is the standing statement of
a fact that was measured rather than assumed. -/
theorem vectors_have_a_memory_destination :
    vectors.any (fun v => match v.instr.op with
      | .bin .cmp _ d _ => d.isMem
      | _ => false) = true := by decide

/-- ⭐ AND SOME VECTOR IS RIP-RELATIVE.  `Ea.addr`'s `ripRel` branch existed from
P0 and until batch 3 no differential vector executed it: the only evidence was a
`lea` anchor, i.e. this model checked against itself. -/
theorem vectors_exercise_rip_relative :
    vectors.any (fun v => match v.instr.op with
      | .bin _ _ (.mem ea) _ => ea.ripRel
      | _ => false) = true := by decide

/-! ### The SHAPES column, which is prose, and prose overclaims

⛔ FOUND IN BATCH 3 BY READING THE TABLE INSTEAD OF THE MODEL.  The row for
`and`/`or`/`xor` claimed the operand shape `m,r (q)` — a memory DESTINATION —
and no such vector has ever existed: batch 1 shipped `and_rm_*` (a memory
SOURCE with a register destination) and the shapes string transposed it.  The
memory-destination logic forms are roster family 4, a batch that has not been
run yet.

Every theorem above is about MNEMONICS, so not one of them could see it: `and`
has a row, `and` has vectors, `and` is in the roster, and the table's most
detailed column was still describing coverage the repository does not have.
That is the over-claim direction this file's own header names FIRST and then
checks only at the granularity of the mnemonic.

The check below closes it at the granularity that failed.  It is deliberately
narrow — one shape, the one that was wrong — because a check that tried to parse
the whole prose column would be a parser, and a parser is a second thing to get
wrong.  ⭐ IT WAS DRIVEN RED: with the `m,r (q)` still in `logicShapes` this
theorem does not compile, which is how it is known to have teeth. -/

/-- Does this row's shapes column claim a memory DESTINATION?  The table writes
shapes destination-first, so `m,r` is "memory destination, register source" —
the transposition of `r,m`, and the reason the claim was easy to get backwards.

⚠️ The substring test is written on CHARACTER LISTS rather than with
`String.splitOn`, and not for taste: `splitOn` is defined by well-founded
recursion, the kernel does not unfold it, and `decide` fails on a proposition
that is TRUE — a gate that cannot be evaluated is not a weaker gate, it is a
build error wearing a gate's clothes. `isInfixOfChars` recurses structurally and
reduces. -/
private def isInfixOfChars (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | c :: rest => pat.isPrefixOf (c :: rest) || isInfixOfChars pat rest

/-- ⭐⭐ P1 BATCH 13 REWROTE THIS PREDICATE, AND THE REASON IS THE THIRD
INSTANCE OF D16/D32: **a check cannot be more precise than the notation it
reads**, and this one had become LESS precise than the notation it reads.

The old predicate was two independent substring tests — the literal `m,r`
anywhere in the column, OR an `m` + optional width + `(` anywhere in it.  Both
were written when every shape in the table had TWO operands, where a substring
`m,r` can only be "memory destination, register source".

⛔ BATCH 13's `sarx`/`shlx`/`shrx` HAVE THREE OPERANDS. Their shapes read
`r,r,r · r,m,r` — destination, source, count — and `r,m,r` CONTAINS `m,r`, whose
`m` is the SOURCE. The old predicate read a memory-destination claim out of a
row for a form that cannot write memory at all, `mem_dest_claims_are_backed`
went RED on a TRUE claim, and the cheap way out would have been to respell the
shapes column until the pattern stopped firing — notation bent to fit its own
gate, which is precisely the failure this gate exists to catch one level up.

⇒ The rule the column actually follows is POSITIONAL, and it is now written as
one: **shapes are destination-first, so a memory destination is an `m` in the
FIRST operand position of some shape.** A shape starts at the beginning of the
column or after the ` · ` separator.

⚠️ AND FIRST-POSITION `m` ALONE IS NOT ENOUGH, which is the part inherited from
the older comment below and kept: `push`'s shapes read `r · m · imm`, where the
lone `m` is a memory SOURCE. A memory DESTINATION is a first-position `m`
followed by something that marks it as written — a further operand (`m,r`,
`m,imm`) or a parenthesised kind (`m(rmw)`, `m8(w)`). A bare `m` is a read. -/
private def memDestHere : List Char → Bool
  | 'm' :: rest =>
      match (rest.dropWhile Char.isDigit) with
      | ',' :: _ => true      -- `m,r`, `m,imm` — a destination with a source
      | '(' :: _ => true      -- `m(rmw)`, `m8(w)` — a destination with a kind
      | _ => false            -- a bare `m`: a memory SOURCE (push)
  | _ => false

/-- Scan the shapes column, tracking whether the cursor is at the START of a
shape.  Spaces do not end a shape start (the separator is written ` · `), the
middle dot begins a new shape, and anything else means the cursor is inside one.

⚠️ Written by structural recursion on the character list, for the same reason
`isInfixOfChars` was: `String.splitOn` is defined by well-founded recursion, the
kernel does not unfold it, and `decide` fails on a proposition that is TRUE — a
gate that cannot be evaluated is a build error wearing a gate's clothes. -/
private def memDestFromShapeStart : List Char → Bool → Bool
  | [], _ => false
  | ' ' :: rest, atStart => memDestFromShapeStart rest atStart
  | '·' :: rest, _ => memDestFromShapeStart rest true
  | c :: rest, atStart =>
      (atStart && memDestHere (c :: rest)) || memDestFromShapeStart rest false

def claimsMemDest (r : Row) : Bool :=
  memDestFromShapeStart r.shapes.toList true
  -- ⛔ THE FIRST ATTEMPT AT THIS PATTERN WAS `· m ` AND IT WAS WRONG, in a way
  -- worth keeping: it fired on `push`, whose shapes read `r · m · imm`, where
  -- `m` is a memory SOURCE and not a destination at all.  The shapes column had
  -- no notation distinguishing the two for unary forms — `inc`'s `m` is written
  -- and `push`'s is read — so the pattern could not mean what it needed to
  -- mean. ⇒ **A CHECK CANNOT BE MORE PRECISE THAN THE NOTATION IT READS**, and
  -- the fix belonged in the notation: a written memory destination is now
  -- `m(rmw)`.
  --
  -- ⭐ AND THE WRONG PATTERN EARNED ITS KEEP ON THE WAY OUT.  Firing on `push`
  -- is how it came out that `push` claimed `m` and `imm`, `pop` claimed `m`, and
  -- `neg`/`not` claimed `r/m`, with NOT ONE vector among them — four more rows
  -- over-claiming exactly as `and`/`or`/`xor` had, and four more the
  -- mnemonic-level theorems could not see.  All four are now narrowed to what
  -- is executed, with the roster family that will earn each back named in the
  -- row.
  -- ⭐ GENERALISED IN BATCH 6 from the literal `m(rmw)` to the PREFIX `m(`.
  -- `setcc`'s memory form is a WRITE that never reads its destination, so
  -- `m(rmw)` would be a false description of it and `m(w)` is the honest one —
  -- and a gate that only knew one spelling would have pushed the notation to
  -- lie, which is D16's failure exactly.
  -- ⛔ AND THE PREFIX `m(` WAS STILL A SPELLING, WHICH IS D32.  Batch 6
  -- generalised the literal `m(rmw)` to the prefix `m(` expressly so that
  -- `setcc`'s memory WRITE could be described honestly as `m(w)` — and the row
  -- it was written for spells it **`m8(w)`**, with the operand width between the
  -- `m` and the parenthesis.  So the generalisation missed its own motivating
  -- case, `setcc`'s memory-destination claim went UNREAD for six batches, and a
  -- comment three lines up named `setcc` as the reason the pattern was widened.
  --
  -- ⭐ AND IT WAS INVISIBLE BECAUSE A SECOND DEFECT CANCELLED IT.
  -- `isMemDestVector` had no `.setcc` case either, so it answered "no vector" to
  -- a claim that has SIXTEEN.  Repairing either half alone turns the gate RED;
  -- the green depended on both being wrong at once.  ⇒ **Two defects that cancel
  -- read exactly like a passing gate, and the one that is easy to find is the
  -- one that keeps the other hidden.**  Verified by repairing this clause alone
  -- and watching `mem_dest_claims_are_backed` fail.
  --
  -- ⭐⭐ AND BATCH 13 FOUND THE REMAINING HALF OF THAT LESSON: both of D32's
  -- repaired clauses were still POSITION-BLIND, which no two-operand row could
  -- reveal.  See the doc comment above `memDestHere`.

/-- Does this vector write (or, for `cmp`/`test`, address) a MEMORY
DESTINATION?

⚠️ IT ENUMERATES AST CONSTRUCTORS, so it goes stale the moment `Op` grows — it
did exactly that in batch 8, when `.rot` arrived and this function answered "no
vector" to a true claim.  It fails CLOSED, which is the right direction, but the
maintenance cost is real and it belongs in the same commit as the new
constructor.  Batch 10's four new constructors are below, added here rather than
after a gate refused them. -/
def isMemDestVector (v : Vec) : Bool :=
  (match v.instr.op with
    -- ⭐ P2 VECTOR WAVE, BATCH 2, added in the SAME COMMIT as the constructors,
    -- which is what this function's own doc comment asks for.  Both are
    -- register-to-register only: there is no memory destination to report, and
    -- when the memory forms land this is one of the lines that must change.
    -- ⭐ P2 BATCH 32: `vcomis` writes EFLAGS and nothing else, so it is not a
    -- memory destination and cannot become one — it has no `Ea` at all.
    | .vmov .. | .vbin .. | .vcomis .. => false
    -- ⭐ D357, in the same commit as the constructor: the memory operand is a SOURCE.
    | .vcomism .. => false
    -- ⭐ P2 VECTOR WAVE, BATCH 3.  A vector STORE is a memory destination; a
    -- vector LOAD is not.  This is the first time the two vector mnemonics
    -- differ from each other in this function, which is the shape of the whole
    -- batch: `movdqa` and `movdqu` stop being interchangeable once an address
    -- exists.
    | .vload .. => false
    | .vstore .. => true
    -- ⭐ P2 BATCH 20, added in the SAME COMMIT as the constructors, which is what
    -- this function's own doc comment asks for.  `movhps` splits the same way:
    -- the store writes eight bytes of memory, the load does not.
    | .vloadq .. => false
    | .vstoreq .. => true
    -- D376, in the SAME COMMIT as the constructor: `movntdqa` READS 16 bytes and writes an XMM register.
    | .vloadnt .. => false
    -- D379, in the SAME COMMIT as the constructors: `pabs` writes an XMM register; its memory operand is a SOURCE.
    | .vabs .. | .vabsm .. => false
    -- D427: `pmovzx`/`pmovsx` write an XMM register; the memory operand is a SOURCE.
    | .pmovx .. | .pmovxm .. => false
    | .pblendw .. => false
    -- ⭐ P2 BATCH 36, added in the SAME COMMIT as the constructors, which is what
    -- this function's own doc comment asks for.  NONE of the three is a memory
    -- destination: the cross moves have no memory operand at all, and
    -- `vddupM`'s `Ea` is its SOURCE — the distinction `vshiftm` established.
    | .vmovhl .. | .vddupR .. | .vddupM .. => false
    -- ⭐ V3 (D341), in the SAME COMMIT as the constructors: the VEX.128 register
    -- twins write an XMM register (and zero its YMM upper half), never memory.
    -- Z1-2 (D483): nested under `Op.evex`, matched one level down for the same reason. A store writes memory; a
    -- register move and a load write a vector register only.
    -- Z4-B (D556), in the SAME COMMIT as the constructor: a broadcast form is a LOAD (the SDM gives no `{1toN}` to a
    -- store, and `check_evex_elem.py`'s A8 reads on the model that no row with a broadcast width writes memory).
    | .evexb _ => false
    -- Z4-R (D557), in the SAME COMMIT as the constructor: an `{er}` form is a REGISTER form (`EvexOp.erOk` holds only of
    -- A8's register arms), so it writes a vector register only.
    | .evexr _ _ => false
    -- Z2-8 (D584), in the SAME COMMIT as the constructor: a `{sae}` form is a REGISTER form (`EvexOp.saeOk`), so it writes a
    -- vector register only.
    | .evexs _ => false
    -- Z2-12 (D589): every modifier form writes a vector register (a broadcast's `Ea` is a SOURCE).
    | .evexkm .. => false
    -- Z2-13 (D592): a broadcast compare writes a k register and a broadcast blend a vector register (the `Ea` is a SOURCE).
    | .kbcst _ => false
    -- Z2-3a (D571), in the SAME COMMIT as the constructor: a masked form writes memory exactly when its form has no
    -- vector-register destination (`EvexOp.dstZ?`) and has a memory operand: the stores, the memory extracts and the
    -- narrowing stores. A load has a register destination; `movg` and the register narrowing moves have no memory
    -- operand. (Of the memory ones `stepEvexMask` steps the moves' stores, Z2-3b, D579; the others halt, named.)
    | .evexk _ _ e => e.dstZ?.isNone && e.memEa?.isSome
    -- Z2-1 (D567), in the SAME COMMIT as the constructor: a `kmov` store writes memory; every other opmask form writes a
    -- k register or a GPR.
    | .kop (.st ..) => true
    | .kop _ => false
    | .x87 k => k.writesMem
    -- Z2-4a (D573), in the SAME COMMIT as the constructor: a result into a mask writes a k register, never memory
    -- (its `Ea` is a SOURCE).
    | .kcmp _ _ => false
    -- Z2-5a (D574), in the SAME COMMIT as the constructor: a select writes a vector register, never memory (its `Ea` is a
    -- SOURCE).
    | .ksel _ _ _ => false
    | .evex e => (match e with
      | .mov .. | .load .. | .logic .. | .logicm .. | .ins32x4 .. | .ins32x4m .. | .ext32x4 .. | .bcast32x4 .. | .bin .. | .binm .. | .bcast .. | .bcastm .. | .bcastg .. => false
      -- Z1-5 (D487): no shift writes memory; `shiftim`'s and `shiftdqm`'s `Ea` is a SOURCE, `shiftxm`'s the COUNT.
      | .shifti .. | .shiftim .. | .shiftx .. | .shiftxm .. | .shiftv .. | .shiftdq .. | .shiftdqm .. => false
      -- Z1-8 (D490): no A5 form writes memory; `lane1m`'s and `lane2m`'s `Ea` is a SOURCE.
      | .lane1 .. | .lane1m .. | .lane2 .. | .lane2m .. => false
      -- Z1-9 (D492): no A6 form writes memory; `permim`'s and `permvm`'s `Ea` is the DATA source.
      | .permi .. | .permim .. | .permv .. | .permvm .. => false
      -- Z1-9 (D493): no A7 form writes memory; `pmovxm`'s `Ea` is the SOURCE.
      | .pmovx .. | .pmovxm .. => false
      -- Z1-10 (D494): no A8 form writes memory; `parithm`'s, `fmam`'s and `cvtpkm`'s `Ea` is a SOURCE.
      | .parith .. | .parithm .. | .fma .. | .fmam .. | .cvtpk .. | .cvtpkm .. => false
      | .store .. | .ext32x4m .. => true
      -- Z3-C4 (D522), in the SAME COMMIT as the constructors: the VEX twins' answers (below).
      | .movg .. | .movgld .. | .loadq .. | .insr .. => false
      | .movgst .. | .storeq .. => true
      | .extr _ _ (.mem _) _ _ => true
      | .extr .. => false
      -- Z3-C3 (D525), in the SAME COMMIT as the constructors: the two extracts to memory write it; every other C3 arm
      -- writes a vector register only (`ins128m`'s, `ins256m`'s, the broadcasts' and `shuf128m`'s `Ea` is a SOURCE).
      | .ext128m .. | .ext256m .. => true
      | .ins128 .. | .ins128m .. | .ext128 .. | .bcast128 .. => false
      | .ins256 .. | .ins256m .. | .ext256 .. | .bcast256 .. => false
      | .shuf128 .. | .shuf128m .. => false
      -- Z3-C1 (D526), in the SAME COMMIT as the constructors: both arms write a vector register only (`dpm`'s `Ea` is a
      -- SOURCE).
      | .dp .. | .dpm .. => false
      -- Z3-C2 (D527), in the SAME COMMIT as the constructors: every C2 arm writes a vector register only (the `Ea` of
      -- `permbwm` and `perm2m` is a SOURCE).
      | .permbw .. | .permbwm .. | .perm2 .. | .perm2m .. => false
      -- Z3-C5 (D529), in the SAME COMMIT as the constructors: both arms write a vector register only (`ternlogm`'s `Ea`
      -- is a SOURCE).
      | .ternlog .. | .ternlogm .. => false
      -- Z3-C6 (D531), in the SAME COMMIT as the constructors: both arms write a vector register only (`shdm`'s `Ea` is a
      -- SOURCE).
      | .shd .. | .shdm .. => false
      -- Z3-C7 (D532), in the SAME COMMIT as the constructors: `pmovdn` writes a vector register only; `pmovdnm` is a
      -- STORE, its `Ea` the DESTINATION.
      | .pmovdn .. => false
      | .pmovdnm .. => true
      -- Z3-C8 (D534), in the SAME COMMIT as the constructors: all three arms write a vector register only (`protm`'s
      -- `Ea` is a SOURCE).
      | .shiftvw .. | .prot .. | .protm .. => false
      -- Z3-C11a (D536), in the SAME COMMIT as the constructors: all four arms write a vector register only (`mullqm`'s
      -- and `mshiftm`'s `Ea` is a SOURCE).
      | .mullq .. | .mullqm .. | .mshift .. | .mshiftm .. => false
      -- Z3-C11b (D537), in the SAME COMMIT as the constructors: both arms write a vector register only (`gfaffm`'s `Ea` is
      -- a SOURCE).
      | .gfaff .. | .gfaffm .. => false
      -- Z3-C11c (D538), in the SAME COMMIT as the constructors: all four arms write a vector register only (the `Ea` of
      -- `pconflictm` and `plzcntm` is a SOURCE).
      | .pconflict .. | .pconflictm .. | .plzcnt .. | .plzcntm .. => false
      -- Z3-C9 (D540), in the SAME COMMIT as the constructors: both arms write a vector register only (`palignqm`'s `Ea` is
      -- a SOURCE).
      | .palignq .. | .palignqm .. => false
      -- Z3-C10a (D542), in the SAME COMMIT as the constructors: both arms write a vector register only (`prndscalem`'s
      -- `Ea` is a SOURCE).
      | .prndscale .. | .prndscalem .. => false
      -- Z2-8 (D584), in the SAME COMMIT as the constructors: both arms write a vector register only (`pgetexpm`'s `Ea` is a
      -- SOURCE).
      | .pgetexp .. | .pgetexpm .. => false
      -- Z2-10 (D586), in the SAME COMMIT as the constructors: all four arms write a vector register only (the `Ea`s are SOURCES).
      | .pminmax .. | .pminmaxm .. | .pgetmant .. | .pgetmantm .. => false
      -- D596, in the SAME COMMIT as the constructors: all six arms write a vector register only (the `Ea`s are SOURCES).
      | .prndscaleps .. | .prndscalepsm .. | .preduce .. | .preducem .. | .prange .. | .prangem .. => false
      -- D597: and both of VSCALEF's.
      | .pscalef .. | .pscalefm .. => false
      -- Z3-C10b (D543), in the SAME COMMIT as the constructor: it writes a vector register only.
      | .pbound14 .. => false
      -- Z2-7 (D581), in the SAME COMMIT as the constructors: a gather READS memory; a scatter is a STORE.
      | .gather .. => false
      | .scatter .. => true)
    -- V5 (D343): nested under `Op.vex`, matched one level down so a new `VexOp` constructor
    -- is still a compile error here.
    | .vex v => (match v with
      | .vexmov .. | .vexddup .. | .vexbin .. | .vexbinm .. => false
      -- V4 (D342): the AES-NI / CLMUL / VEX-shuffle register forms write an XMM register, never memory.
      | .vexaes .. | .vexclmul .. | .vexshufb .. | .vexalignr .. | .vexshiftdq .. | .vexshiftdq256 .. => false
      | .vexclmul256 .. => false
      -- V6 (D344): the VEX.256 register twins write a YMM register, never memory.
      | .vexmov256 .. | .vexddup256 .. | .vexbin256 .. => false
      -- V7 (D345): the silicon-refereed twins write a vector register or (vpmovmskb) a GPR, never memory.
      | .vexshufp .. | .vexshufp256 .. | .vexshiftx .. | .vexshiftx256 .. | .vexshifti .. | .vexshifti256 .. => false
      -- D428: the shuffle's memory forms READ memory; vpalignr ymm names none; both write a vector register.
      | .vexshufm .. | .vexshufm256 .. | .vexalignr256 .. => false
      -- D423: the `0F 70` group at VEX writes a vector register, never memory.
      | .vexshuf .. | .vexshuf256 .. => false
      -- D424: vpermq (register and m256 source) and the blends write a vector register, never memory.
      | .vexpermq .. | .vexpermqm .. | .vexblend .. | .vexblend256 .. => false
      | .vexpermd .. | .vexpermdm .. => false
      -- D426: vperm2 (register and m256 source) writes a vector register, never memory.
      | .vexperm2 .. | .vexperm2m .. => false
      -- D427: the VEX extension moves write a vector register, never memory.
      | .vexpmovx .. | .vexpmovx256 .. | .vexpmovxm .. | .vexpmovxm256 .. => false
      -- D429: the variable blends write a vector register and name no address.
      | .vexblendv .. | .vexblendv256 .. => false
      -- ⭐ D609, in the SAME COMMIT as the constructors: the blends' memory forms READ memory and write a vector register.
      | .vexblendm .. | .vexblendvm .. => false
      | .vexparith .. | .vexparith256 .. | .vexmovmskb .. | .vexmovmskb256 .. => false
      -- ⭐ D434, in the SAME COMMIT as the constructors: addsub writes a vector register; VEX COMIS writes only the flags,
      -- and its memory form READS its m32/m64.
      | .vexaddsub .. | .vexaddsub256 .. | .vexcomis .. | .vexcomism .. => false
      -- ⭐ D435, in the SAME COMMIT as the constructors: FMA writes a vector register; its memory forms READ.
      | .vexfma .. | .vexfma256 .. | .vexfmam .. | .vexfmam256 .. | .vexfmas .. | .vexfmasm .. => false
      -- ⭐ D436, in the SAME COMMIT as the constructors: the compares and conversions write a vector register (VCVTT?2SI
      -- a GPR); every memory operand is a SOURCE.
      | .vexcmp .. | .vexcmp256 .. | .vexcmpm .. | .vexcmpm256 .. | .vexcmps .. | .vexcmpsm .. => false
      | .vexcvtpk .. | .vexcvtpk256 .. | .vexcvtpkm .. | .vexcvtpkm256 .. => false
      | .vexcvtsi2 .. | .vexcvtsd2ss .. | .vexcvtsd2ssm .. | .vexcvtss2sd .. | .vexcvtt2si .. => false
      -- V8c (D350): the memory twin and the broadcasts READ memory and write a vector register.
      | .vexbinm256 .. | .vexbcast .. | .vexbcast256 .. | .vexbcastm .. | .vexbcastm256 .. => false
      -- D425: the 128-bit broadcasts READ memory and write a vector register.
      | .vexbcast128m .. => false
      -- V9b (D354), in the SAME COMMIT as the constructors: the move memory forms split as batch 3's did,
      -- a STORE is a memory destination (16 or 32 bytes) and a LOAD is not.
      | .vexload .. | .vexload256 .. => false
      | .vexddupm .. | .vexddupm256 .. => false
      | .vexstore .. | .vexstore256 .. => true
      -- D369, in the SAME COMMIT as the constructor: vzeroupper writes the YMM upper halves, never memory.
      | .vexzeroupper => false
      -- V10 (D361): the silicon rows' memory twins READ memory and write a vector register.
      | .vexshufbm .. | .vexalignrm .. | .vexparithm .. | .vexparithm256 .. | .vexshiftxm .. | .vexshiftxm256 .. => false
      -- D371, in the SAME COMMIT as the constructors: the VEX movd/movq STORE is a memory destination; the GPR and
      -- load forms are not.
      | .vexmovg .. | .vexmovgld .. => false
      | .vexmovgst .. => true
      -- ⭐ D415, in the SAME COMMIT as the constructors: vpinsr writes an XMM register (its memory operand is a SOURCE);
      -- vpextr to memory is a memory destination, to a GPR not.
      | .vexinsr .. => false
      | .vexextr _ _ (.mem _) _ _ => true
      | .vexextr .. => false
      -- ⭐ D437, in the SAME COMMIT as the constructors: VZEROALL, VHADDPS, VMOVHLPS/VMOVLHPS, VPTEST and the variable
      -- shifts are register-only (or operand-less), so none is a memory destination.
      | .vzeroall | .vexhaddps .. | .vexhaddps256 .. | .vexmovhl .. | .vexptest .. | .vexptest256 .. => false
      | .vexshiftv .. | .vexshiftv256 .. => false
      -- ⭐ D438, in the SAME COMMIT as the constructors: a gather READS memory and writes two vector registers.
      | .vgather .. | .vgather256 .. => false
      -- ⭐ D441, in the same commit as the constructors: ROUND* writes a register.
      | .vexrounds .. | .vexround256 .. => false
      | .vexmpsadbw .. | .vexmpsadbw256 .. | .vexphminposuw .. | .vexpermilpdi .. => false
      -- ⭐ D449, in the same commit as the constructors: RCP*/RSQRT* write a register.
      | .vexrcp .. | .vexrcp256 .. => false
      -- D375, in the SAME COMMIT as the constructors: an extract to memory is a 16-byte memory destination; the
      -- insert from memory READS it, and the register forms name none.
      | .vexins128 .. | .vexins128m .. | .vexext128 .. => false
      | .vexext128m .. => true
      -- D376, in the SAME COMMIT as the constructors: the half-move STORE writes 8 bytes of memory; the load READS them.
      | .vexloadq .. => false
      | .vexstoreq .. => true
      -- D379, in the SAME COMMIT as the constructors: `vpabs` writes a vector register; its memory operand is a SOURCE.
      | .vexabs .. | .vexabsm .. | .vexabs256 .. | .vexabsm256 .. => false
      -- D394, in the SAME COMMIT as the constructors: the scalar FP STORE writes 4 or 8 bytes of memory; the arithmetic
      -- and the other moves write a vector register, and their memory operand is a SOURCE.
      | .vexarith .. | .vexarithm .. | .vexmovs .. | .vexmovsld .. => false
      | .vexmovsst .. => true
      -- ⭐ D432, in the SAME COMMIT as the constructor: the MXCSR store writes 4 bytes of memory; the load READS them.
      | .vmxcsr st _ => st)
    | .vaes .. => false
    -- ⭐ P2 BATCH 22 — `prefetch` names an address and WRITES NOTHING, so it is
    -- not a memory destination.  It is the first form here that names an `Ea` it
    -- does not even READ.
    | .prefetch .. => false
    -- ⭐ P2 BATCH 23 — two register files, no memory operand at all.
    | .vmovmsk .. => false
    -- ⭐ P2 VECTOR WAVE, BATCH 13, added in the SAME COMMIT as the constructors.
    -- NONE of the four is a memory destination: the packed shifts write an XMM
    -- register always, and the memory operand of `vshiftm` is the COUNT — a
    -- SOURCE.  That is the distinction this function exists to keep, and it is
    -- the first time a vector form has had a memory operand that is not its
    -- destination since `vload`.
    | .vshifti .. | .vshiftx .. | .vshiftm .. | .vshiftdq .. => false
    -- ⭐ P2 VECTOR WAVE, BATCH 14, added in the SAME COMMIT as the constructors.
    -- Neither permute shape is a memory destination: `vshufm`'s memory operand
    -- is its SOURCE, exactly as `vshiftm`'s is its count.
    -- P2 BATCH 37: the two-source shuffles are not memory destinations either —
    -- `vshufpm`'s memory operand is its SOURCE, as `vshufm`'s is.  Added in the
    -- same commit as the constructors, which is what this function's doc asks.
    | .vshuf .. | .vshufm .. | .vshufp .. | .vshufpm .. => false
    -- D336 (V1b): every memory operand of the six is a SOURCE (PEXTRD/Q's
    -- destination is a GPR by its type); no vector reaches any of them today.
    | .vshufb .. | .vshufbm .. | .valignr .. | .valignrm .. | .vinsr .. | .vextr .. => false
    -- D338 (V2): `vsham`'s memory operand is SRC2, a SOURCE; the destination is
    -- always an XMM register.  Added in the same commit as the constructors.
    | .vsha .. | .vsham .. => false
    -- ⭐ P2 VECTOR WAVE, BATCH 15, added in the SAME COMMIT as the constructor.
    -- `vbinm`'s memory operand is its SOURCE; the destination is always an XMM
    -- register, so this is not a memory-destination form either.
    | .vbinm .. => false
    -- P2 VECTOR WAVE, BATCH 5: neither direction of `movd`/`movq` touches memory.
    | .vmovg .. | .vmovq .. => false
    -- ⭐ P2 VECTOR WAVE, BATCH 11, added in the SAME COMMIT as the constructors,
    -- which is what this function's own doc comment asks for and what batch 8
    -- had to learn from a refused theorem.  A scalar STORE is a memory
    -- destination; the register form and the load are not.
    | .vmovs .. | .vmovsld .. => false
    | .vmovsst .. => true
    -- ⭐ D356, in the same commit as the constructors: the `movd`/`movq` store is a memory
    -- destination; the load is not.
    | .vmovgld .. => false
    | .vmovgst .. => true
    -- ⭐ D402, in the same commit as the constructors: the MMX stores are memory destinations;
    -- the register forms and the loads are not.
    | .mmovg .. | .mmovgld .. | .mmovq .. | .mmovqld .. => false
    | .mmovgst .. | .mmovqst .. => true
    -- D404 d1: a packed MMX operation writes an MMX register at both shapes.
    | .mmbin .. | .mmbinm .. => false
    | .mmshifti .. => false
    -- D416, in the same commit as the constructors: the memory operand of `mmshiftm` is the COUNT, a source (as `vshiftm`'s).
    | .mmshiftx .. | .mmshiftm .. => false
    | .mmpshufw .. | .mmpshufwm .. => false
    -- ⭐ D411, in the same commit as the constructors: pabsw writes an MMX register at both shapes, pmovmskb a GPR;
    -- movntq is a memory destination, as `mmovqst` is.
    | .mmabs .. | .mmabsm .. | .mmovmskb .. => false
    | .mmovntq .. => true
    -- ⭐ D432, in the same commit as the constructor: stmxcsr writes 4 bytes of memory; ldmxcsr READS them.
    | .mxcsr st _ => st
    -- ⭐ D412, in the same commit as the constructors: pshufb and palignr write an MMX register at both shapes.
    | .mmpshufb .. | .mmpshufbm .. | .mmpalignr .. | .mmpalignrm .. => false
    -- ⭐ D415, in the same commit as the constructors: pinsrw writes an MMX register (its m16 is a SOURCE), pextrw a GPR.
    | .mmpinsrw .. | .mmpextrw .. => false
    -- ⭐ D410, in the same commit as the constructor: `emms` has no operand at all.
    | .emms => false
    -- ⭐ D444, in the same commit as the constructor: HLT names no operand.
    | .hlt => false
    -- ⭐ D448, in the same commit as the constructors: the CET pair names no memory.
    | .rdssp .. | .incssp .. => false
    -- P2 BATCH 38, in the same commit as the constructors: a scalar min/max
    -- writes an XMM register at both shapes; the memory operand is its SOURCE.
    | .vminmax .. | .vminmaxm .. => false
    -- P2 BATCH 39, in the same commit as the constructors: a conversion writes an
    -- XMM register at every shape; the memory operand is its SOURCE.
    | .vcvtss2sd .. | .vcvtss2sdm .. | .vcvtsi2 .. | .vcvtsi2m .. => false
    -- P2 BATCH 40, in the same commit as the constructors: a truncation writes a
    -- GENERAL-PURPOSE register at both shapes; the memory operand is its SOURCE.
    | .vcvtt2si .. | .vcvtt2sim .. => false
    -- SUB-GROUP B6a, in the same commit as the constructors: the rounding conversion writes a
    -- GENERAL-PURPOSE register at both shapes; the memory operand is its SOURCE.
    | .vcvt2si .. | .vcvt2sim .. => false
    -- SUB-GROUP B6b, in the same commit as the constructors: a square root writes an XMM register at
    -- both shapes; the memory operand is its SOURCE.
    | .vsqrt .. | .vsqrtm .. => false
    -- SUB-GROUP B7, in the same commit as the constructors: both write an XMM register; the memory operand is the SOURCE.
    | .vsqrtps .. | .vsqrtpsm .. | .vcvtpd2ps .. | .vcvtpd2psm .. => false
    -- ⭐ D441 §13, in the same commit as the constructor: SQRTPD writes an XMM register; it names no memory.
    | .vsqrtpd .. => false
    -- SUB-GROUP B1, in the same commit as the constructors: a multiply writes an
    -- XMM register at both shapes; the memory operand is its SOURCE.
    | .varith .. | .varithm .. => false
    -- SUB-GROUP B3, in the same commit as the constructors: the narrowing conversion
    -- writes an XMM register at both shapes; the memory operand is its SOURCE.
    | .vcvtsd2ss .. | .vcvtsd2ssm .. => false
    -- SUB-GROUP B5, in the same commit as the constructors: the packed arithmetic writes an
    -- XMM register at both shapes; the memory operand is its SOURCE.
    | .vparith .. | .vparithm .. => false
    -- ⭐ D434, in the same commit as the constructor: legacy addsub writes an XMM register.
    | .vaddsub .. => false
    -- ⭐ D436, in the same commit as the constructors: a compare or a packed conversion writes an XMM register, its memory
    -- operand a SOURCE; MOVQ2DQ / MOVDQ2Q name no memory at all.
    | .vcmp .. | .vcmpm .. | .vcvtpk .. | .vcvtpkm .. | .mmovx .. => false
    -- ⭐ D437, in the same commit as the constructors: the fences, HADDPS and PTEST name no memory.
    | .hintop .. | .vhaddps .. | .ptest .. => false
    -- ⭐ D438, in the same commit as the constructors: the string compare's m128 is a SOURCE.
    | .pcmpstr .. | .pcmpstrm .. => false
    -- ⭐ D441, in the same commit as the constructor: ROUND* writes a register.
    | .vround .. => false
    | .mpsadbw .. | .phminposuw .. | .vblendvx .. | .xlat => false
    -- ⭐ D449, in the same commit as the constructor: RCP*/RSQRT* write a register.
    | .vrcp .. => false
    | .bin _ _ d _ => d.isMem
    | .mov _ d _ => d.isMem
    | .un _ _ d => d.isMem
    | .shift _ _ d _ => d.isMem
    -- ⭐ ADDED IN BATCH 8, AND THE GATE IS WHY.  The four rotate rows claim
    -- `m(rmw)` and have the vectors for it, but this function did not know the
    -- `.rot` constructor existed, so it answered "no vector" and the theorem
    -- failed.  A checker that enumerates constructors goes STALE the moment the
    -- AST grows, and it fails CLOSED — refusing a true claim — which is the
    -- right direction to fail but still a thing that must be fixed rather than
    -- worked around by weakening the row.
    | .rot _ _ d _ => d.isMem
    -- ⭐ ADDED WITH `.bit` ITSELF in batch 9, rather than after the gate refused
    -- a true claim as it did for `.rot` in batch 8.  The staleness is a
    -- property of enumerating a growing type; the remedy is to extend this
    -- function in the same commit that extends `Op`.
    | .bit _ _ d _ => d.isMem
    | .pop _ d => d.isMem
    -- P1 BATCH 10.  ⭐ ALL FOUR ANSWER `false`, AND THAT IS THE CLAIM RATHER
    -- THAN AN OMISSION: `movx`'s and `bswap`'s destinations are REGISTERS by
    -- the type (a `GPR`, not an `Operand`), `cext` has no operands at all, and
    -- `xchg` REFUSES a memory operand (D25).  Written out so that a later
    -- reader sees a decision rather than a gap — and so that the day `xchg`
    -- earns its memory forms, the line to change is here.
    | .movx .. => false
    | .cext _ => false
    | .xchg _ a b => a.isMem || b.isMem
    | .bswap .. => false
    -- ⭐ P1 BATCH 12: `.setcc` HAD NO CASE AND ITS ROW CLAIMS `m8(w)`, with
    -- sixteen vectors backing it.  It fell into the catch-all and answered
    -- "no vector" to a true claim — the batch-8 `.rot` defect exactly, surviving
    -- six batches longer because the shapes pattern above could not read the
    -- claim either.  See D32.
    | .setcc _ d => d.isMem
    -- ⭐ P1 BATCH 17.  Both new constructors answer `false`, and each is a
    -- DECISION rather than an omission — the deleted catch-all made this line a
    -- compile error, for the fourth time, and it is the fourth time it has
    -- worked.  `.muldiv`'s memory operand is a SOURCE: `divq (%rbx)` reads the
    -- divisor from memory and writes RDX and RAX, so there is no operand-encoded
    -- memory DESTINATION however wide the result.  ⚠️ That is the same
    -- distinction the comment below draws for `push` — the shapes column spells
    -- `mul`'s `m` as a source, and the notation exists to make exactly this
    -- difference visible.  `.imulr`'s destination is a `GPR` by its type.
    | .muldiv .. => false
    | .imulr .. => false
    -- D330 (W1b): `adcx`/`adox` and `mulx` write GPRs named by their types; the
    -- `m` in each is a SOURCE.
    | .adx .. | .mulx .. => false
    -- D334 (W1c): the BMI forms write GPRs named by their types; MOVNTI's
    -- destination is an `Operand` and is asked (no vector reaches either today).
    | .andn .. | .bextr .. | .bzhi .. | .blsx .. | .pbits .. | .rorx .. => false
    | .movnti _ d _ => d.isMem
    -- ⭐ P1 BATCH 18, AND THE EXHAUSTIVE MATCH EARNED ITS KEEP A FIFTH TIME:
    -- three new constructors, three compile errors here, three answers written
    -- down instead of assumed.  All three take an `Operand` destination and all
    -- three can be memory, so all three ask it.
    --
    -- ⚠️ `.dshift`'s ANSWER IS `d.isMem` AND NOT "d.isMem AND THE MODEL ANSWERS
    -- FOR IT".  The `.w`-in-memory-with-a-big-count case is REFUSED by `step`,
    -- but the vectors that reach this predicate are `l` and `q` with `cl` and
    -- every width with an immediate, all of which really do write memory — and a
    -- predicate that tried to encode the refusal here would be answering a
    -- question about `step` in a function about the vector table.
    | .cmpxchg _ d _ => d.isMem
    | .xadd _ d _ => d.isMem
    | .dshift _ _ d _ _ => d.isMem
    -- ⛔ AND THE CATCH-ALL IS GONE.  `_ => false` made this function ABSORB every
    -- new `Op` constructor silently, which is how `.rot` (batch 8) and `.setcc`
    -- (here) each got a wrong answer with nothing to say so.  The match is now
    -- EXHAUSTIVE, so growing `Op` is a COMPILE ERROR on this line and the answer
    -- for a new form has to be written down.  The remaining constructors answer
    -- `false`, and each is a decision rather than an omission: `lea`, `cmov`,
    -- `movx` and `bswap` have REGISTER destinations by their types; `jmp`,
    -- `jcc`, `jcxz`, `loop`, `call`, `ret` and `flagop` have no operand
    -- destination at all; `nop` and `ud2` touch nothing; `leave` writes RBP, a
    -- register.  `push` and `call` DO write the stack, and they still answer
    -- `false` because this predicate asks about an operand-encoded memory
    -- DESTINATION — the shapes column spells `push`'s `m` as a memory SOURCE,
    -- and that distinction is the one the notation was fixed to make.
    | .lea .. => false
    | .push .. => false
    | .jmp .. => false
    | .jcc .. => false
    | .jcxz .. => false
    | .cmov .. => false
    | .call .. => false
    | .loop .. => false
    | .flagop _ => false
    -- ⭐ D636, in the same commit as the constructor: the four name no operand; `pushfq` writes the stack, as `push` does.
    | .sysflag _ => false
    -- ⭐ D637, in the same commit as the constructor: every destination is a register.
    | .env _ => false
    | .nop _ => false
    | .endbr64 => false
    | .ud2 => false
    -- T0 (D635): both stop before writing anything; `ud1`'s operand is never read, let alone written.
    | .int3 => false
    | .ud1 _ => false
    | .ret => false
    | .leave => false
    -- ⭐ P1 BATCH 13.  `.movbe` IS THE FIRST NEW MEMORY-DESTINATION FORM SINCE
    -- THE CATCH-ALL WAS DELETED, and the deletion did its job: adding the
    -- constructor made this match non-exhaustive and the build FAILED here
    -- before this line existed.  That is the batch-8 (`.rot`) and batch-12
    -- (`.setcc`) defect refusing to happen a third time.
    --
    -- ⭐⭐ AND THE OTHER HALF OF D32 WAS EXERCISED FOR FREE.  With the `m(w)`
    -- claim in the coverage row and this line still absent,
    -- `mem_dest_claims_are_backed` went RED — so the gate is measured
    -- load-bearing for this batch rather than assumed to be.
    | .movbe _ d _ => d.isMem
    -- `.shiftx` writes a GPR by its type, exactly as `.movx` and `.bswap` do;
    -- its MEMORY operand is the source.  `false` is the decision, not a gap.
    | .shiftx .. => false
    -- P1 BATCH 14.  The bit-counting group's destination is always a GPR; its
    -- MEMORY operand is the source.  `false` is the decision, not a gap.
    | .bitcnt .. => false
    -- ⭐ P1 BATCH 15.  THE STRING GROUP IS THE FIRST WHOSE ANSWER HERE CANNOT BE
    -- READ OFF AN OPERAND FIELD, because it has none: the destination is `[rdi]`
    -- or `rAX` by OPCODE.  So the answer is per-kind, and each one is a
    -- decision rather than a default.
    --
    -- `movs` and `stos` WRITE `[rdi]`.  `cmps` and `scas` ADDRESS `[rdi]` as
    -- their destination operand and write nothing — the `cmp`/`test` case
    -- exactly, and the reason this predicate's name says "dest" and not
    -- "writes".  `lods` alone has a register destination.
    | .strop k _ => match k with
      | .movs | .stos | .cmps | .scas => true
      | .lods => false
    -- ⭐ P1 BATCH 16.  THE PREFIX CHANGES NOTHING HERE, and saying so is the
    -- point: a repeat prefix is loop control, and the memory destination of
    -- `rep movs` is the memory destination of `movs`.  ⚠️ It is written as a
    -- DELEGATION to the same per-kind table rather than as a second copy of it,
    -- so the two can never disagree about which of the five write memory —
    -- which is the only way this line could go wrong.
    | .repstrop _ k _ => match k with
      | .movs | .stos | .cmps | .scas => true
      | .lods => false
    -- ⭐ P1 BATCH 21.  `cmpxchg8b`'s memory operand is written on the EQUAL
    -- branch and read on both, so it is a memory destination in exactly the
    -- `cmp`/`test` sense this predicate's name is about — and unlike every
    -- other constructor here the answer needs no operand test at all, because
    -- the encoding admits no register form (`step` declines one).
    | .cmpxchg8b d => d.isMem)

/-- The mnemonics that HAVE such a vector, collapsed ONCE.  Asking the question
per row re-swept the WHOLE vector table for every claiming row; the set it is
really asking about has at most `rosterSize` elements.  See the note above
`vectorMnemonics`. -/
def memDestMnemonics : List String :=
  ((vectors.filter isMemDestVector).map Vec.mnemonic).eraseDups

/-- Is there a differential vector for this mnemonic whose DESTINATION operand
is memory? -/
def hasMemDestVector (m : String) : Bool := memDestMnemonics.contains m

/-- ⭐ THE OLD PREDICATE, KEPT AS DATA SO THE REWRITE IS AUDITABLE.

Rewriting a gate is the one change that can WEAKEN it silently: the new form is
green, the old form was green, and nothing says which rows changed hands.  A
one-off script that answers "only the three I meant" is not evidence anybody can
re-run — so the old rule stays here and the disagreement is a THEOREM.

⚠️ This is deliberately the pre-batch-13 predicate, warts and all: the literal
`m,r` anywhere plus `m` + optional width + `(` anywhere, neither of them
position-aware.

⛔ BATCH 14: it reached this shape carrying a BYTE-IDENTICAL COPY of
`isInfixOfChars` under a primed name.  The rewrite that introduced it had just
stopped using the original in `claimsMemDest`, so the original became dead and
the copy became the only live one — two definitions that agreed at birth, one
of them unreachable, and nothing to hold them together on the next edit.  The
copy is gone; this rule calls the original, which is live again. -/
private def looseMemDestShape : List Char → Bool
  | [] => false
  | c :: rest =>
    (c == 'm' && (rest.dropWhile Char.isDigit).head? == some '(')
      || looseMemDestShape rest

-- ⚠️ P1 BATCH 21 — NOT `private` ANY MORE, and the reason is a gate rather than
-- a convenience.  `scripts/sharing_redprobe.sh` plants a defect in each of
-- `memDestSweep`'s three conjuncts alone and requires the kernel to report
-- `false`; the first conjunct cannot be stated without this rule.  The
-- alternative was a copy of it in the probe — which is precisely the
-- byte-identical duplicate batch 14 deleted three declarations above.
def claimsMemDestLoose (r : Row) : Bool :=
  isInfixOfChars "m,r".toList r.shapes.toList || looseMemDestShape r.shapes.toList

set_option maxHeartbeats 8000000 in
/-- ⭐⭐ P1 BATCH 21 — THE THREE MEM-DEST SWEEPS, IN ONE KERNEL REDUCTION.

This declaration proves NOTHING new.  It is the conjunction of the three
theorems below, stated so that the kernel reduces `claimsMemDest`,
`claimsMemDestLoose` and `memDestMnemonics` ONCE for the whole group instead of
once per theorem.  Each of the three keeps its own name and its own statement,
byte-for-byte, and is derived from this one — so if this conjunction were
weaker than any of them, the derivation would not typecheck.  **Nothing is
weakened by construction, and that is the reason for this shape rather than a
merged statement.**

⭐ WHY, MEASURED (batch 21, per-declaration profiler, load 3.0-3.2):

    apart   mem_dest_rewrite_…        10 600 ms
            mem_dest_claims_are_backed 9 720 ms
            mem_dest_vectors_are_claimed 5 250 ms   = 25 570 ms
    merged  this declaration                        = 11 200 ms

⇒ 🔑 **THE KERNEL'S REDUCTION CACHE SPANS A DECLARATION AND NOT TWO.**  A `def`
naming a closed constant collapses the work inside one theorem — measured
separately, the 39 `hasMemDestVector` calls in `mem_dest_claims_are_backed`
cost 70 ms of its 9 720, so `memDestMnemonics` was already reduced once there —
but every new theorem mentioning it starts from cold.  The note above
`memDestMnemonics` says the collapse is "asked once instead of per row"; that
was true and it was only half the sharing available.

⛔ AND THIS IS WHERE THE MODULE'S MONEY WAS, WHICH IS NOT WHERE BATCH 20 SAID.
D62 named `vectorMnemonics`'s quadratic `eraseDups` as "the honest fix", worth
~3.5 s.  Measured: that dedup is real (935 ms against a 76 ms control at the
same 775 projections without it) and it is worth 2.8 s of a 37 900 ms module —
**7%**.  The sweep sharing here is worth 14 370 ms — **38%**.  The item D62
called bigger was the smaller one, and the difference was never measured
because a whole-module total cannot see it. -/
theorem memDestSweep :
    ((tableP0.filterMap (fun r =>
        match claimsMemDestLoose r, claimsMemDest r with
        | true,  false => some (r.mnemonic, true)
        | false, true  => some (r.mnemonic, false)
        | _,     _     => none)
      -- ⭐ P2 VECTOR WAVE, BATCH 3 adds the last two, and their direction is the
      -- interesting one: the LOOSE rule says no and the STRICT rule says yes.
      -- `claimsMemDestLoose` looks for the literal `m,r` — `r` being a
      -- GENERAL-PURPOSE register — so it is blind to a vector store, whose shape
      -- is `m,x`. The strict rule reads the shape's START and gets it right.
      -- ⇒ The old rule was not merely imprecise, it was VOCABULARY-BOUND, and a
      -- second register file is what exposed that. Recorded here rather than
      -- repaired: `claimsMemDestLoose` exists only to be compared against, and
      -- teaching it `x` would erase the very divergence this theorem exists to
      -- pin down.
      -- ⛔⛔ P2 BATCH 11 — `bt` JOINS THIS LIST, AND WHY IT WAS ABSENT IS THE
      -- BEST ARGUMENT FOR THE SPLIT THAT PUT IT HERE.  `Row.shapes` used to
      -- carry prose at the end, and `bt`'s read
      --     "r,imm · r,r · m,imm — w/l/q (m,r: bit-string, not modelled)"
      -- The loose rule searches for the infix `m,r` ANYWHERE in the column, and
      -- it found one — inside a parenthetical stating that that shape is **NOT
      -- MODELLED**.  The two rules AGREED about `bt` for a reason that is the
      -- exact opposite of the truth, and this list was one row short of honest.
      --
      -- ⇒ 🔑 A PREDICATE OVER A FIELD THAT MIXES DATA WITH PROSE IS READING BOTH,
      -- AND PROSE IS WHERE A CLAIM'S NEGATION GETS WRITTEN.  With `note` split
      -- off, the loose rule sees `r,imm · r,r · m,imm`, finds no `m,r`, and
      -- correctly disagrees with the strict rule, which reads `m,imm` at a shape
      -- start.  ⚠️ This is the ONLY row of 106 whose classification moved:
      -- computed before the edit under the invariant "no row's `claimsMemDest`
      -- changes", and confirmed by this gate after.
      -- ⭐⭐ D331 TAKES `bt` BACK OUT, AND FOR THE HONEST REASON THIS TIME: its shapes now
      -- carry `m,r` because the bit-string shape IS modelled, so both rules read a memory
      -- operand and agree.  The batch-11 paragraph above stays as the record of the
      -- prose-reading defect; the row it describes no longer has the parenthetical.
      == [("sarx", true), ("shlx", true), ("shrx", true),
          ("cmps", false), ("scas", false), ("repe", false), ("repne", false),
          ("movdqa", false), ("movdqu", false),
          -- ⭐ D356 — `movd`/`movq` joined here, in TABLE order, for the same vocabulary reason as the
          -- rows below: their store shape is `m,x`, which the loose rule cannot see.
          -- ⛔ D402 TAKES THEM BACK OUT, AND FOR THE LOOSE RULE'S WRONG REASON: their shapes now carry
          -- the MMX `mm,r` (a REGISTER destination), and the loose rule's infix `m,r` matches inside it.
          -- The strict rule reads `m,mm` at a shape start and is right; the loose one agrees by a false
          -- hit — `bt`'s batch-11 lesson again, recorded rather than repaired, because that rule is kept
          -- only as data for the audit.
          -- ⭐ P2 VECTOR WAVE, BATCH 11 adds four more in the SAME direction, and
          -- their sameness is the point: the loose rule is blind to `m,x` for
          -- every mnemonic, not just for the two that first exposed it.  A
          -- vocabulary gap does not discriminate between the forms that fall
          -- into it.
          ("movaps", false), ("movups", false),
          -- ⭐ P2 BATCH 35 — the `66` spellings fall into the SAME vocabulary gap
          -- as the `ps` ones and for the identical reason: their store shape is
          -- `m,x`, and the loose rule cannot see it because `x` is not a
          -- general-purpose register.  Listed rather than defaulted, because a
          -- declared list's gaps all fall the way its default points.
          ("movapd", false), ("movupd", false),
          ("movss", false), ("movsd", false),
          -- ⭐ P2 BATCH 20 — `movhps` joins in the SAME direction, for the same
          -- vocabulary reason: its store shape is `m,x`, which the loose rule
          -- cannot see because `x` is not a general-purpose register.
          ("movhps", false), ("movhpd", false), ("movlps", false),
          ("movlpd", false)])
     && tableP0.all (fun r => !claimsMemDest r || hasMemDestVector r.mnemonic)
     && ((memDestMnemonics.filter (fun m =>
            !(tableP0.any (fun r => r.mnemonic == m && claimsMemDest r)))) == [])) = true := by
  decide

/-- ⭐ THE REWRITE CHANGED EXACTLY THREE ROWS, AND THEY ARE THE THREE IT WAS
WRITTEN FOR.  `sarx`, `shlx` and `shrx` are the table's only three-operand
forms; the old rule read the `m,r` inside their `r,m,r` as a memory
DESTINATION, and that `m` is the source.  Every other row answers the same as
it did before.

⛔ AND THE THEOREM IS STATED AS "the rows where the two rules DISAGREE are
exactly this list", not as "they agree on 58 rows": a count would be satisfied
by any three rows changing hands.

⭐ BATCH 14 MADE IT ONE TRAVERSAL AND STRICTLY STRONGER.  It was a conjunction
of two `decide`s — "loose-minus-tight is these three" and "tight implies loose"
— which swept the table twice and evaluated BOTH string predicates on every row
in BOTH sweeps.  Written as a single `filterMap` it evaluates each predicate
once per row, and it says MORE: the second component records which rule claimed
the row, so a row that changed hands the other way (tight yes, loose no) appears
as `(_, false)` and breaks the equality.  That is the old second conjunct,
carried per-row instead of as a separate sweep.

⛔⛔ AND IT SAVED NO KERNEL TIME AT ALL — 17.9s BEFORE, 17.9s AFTER.  The
rewrite was made on a plausible diagnosis (four predicate evaluations per row
for a question about one) and the diagnosis was WRONG about where the money
goes.  Measuring the two disjuncts of `claimsMemDestLoose` separately: the
`m,r` infix scan alone costs ~6.1s and `looseMemDestShape` alone costs ~6.1s,
so BOTH are full character-list sweeps of the shapes column and the traversal
count was never the driver.  ⇒ **The cost is reading the artifact in the
kernel, and D15 already decided to pay it.**  There is no cheap version of this
gate; there is only the gate or a gate on a shadow of the artifact.  The
rewrite is kept because it is a STRONGER statement and it deleted a duplicated
definition, not because it was an optimisation — it was not one.  See
docs/DECISIONS.md D38.

⭐⭐ P1 BATCH 15 ADDED THE FIRST `(_, false)` ENTRIES, AND THAT IS THE COMPONENT
BATCH 14 ADDED SPECULATIVELY.  `cmps` and `scas` are claimed by the POSITIONAL
rule and missed by the loose one: their shapes are `m,m` and `m,acc`, and
`claimsMemDestLoose` looks for the literal string `m,r` or an `m(`, neither of
which is there.  The loose rule was never general — it was keyed to the exact
spelling the table happened to use for `cmp` — and these two rows are where that
finally shows.

⇒ The name of this theorem is now half wrong and deliberately kept: it says
`the_three_operand_rows`, and the list has five entries. ⚠️ The RIGHT reading is
the statement, not the name — "the rows where the two rules disagree are exactly
these" — and the name is left as the record of what the list contained when it
was written. **Renaming it would erase the only evidence in this file that the
set has grown for a second, unrelated reason.**

⭐ AND IT WAS THE `(_, false)` SLOT THAT CAUGHT THEM. Batch 14 added that
component with no row exercising it, on the argument that a row changing hands
the other way should break the equality. One batch later, two rows did. -/
theorem mem_dest_rewrite_changed_exactly_the_three_operand_rows :
    tableP0.filterMap (fun r =>
        match claimsMemDestLoose r, claimsMemDest r with
        | true,  false => some (r.mnemonic, true)
        | false, true  => some (r.mnemonic, false)
        | _,     _     => none)
      = [-- ⛔ P2 BATCH 11 put `bt` here and D331 took it out. See `memDestSweep`.
         ("sarx", true), ("shlx", true), ("shrx", true),
         ("cmps", false), ("scas", false),
         -- P1 BATCH 16: `repe` and `repne` join for the same reason `cmps` and
         -- `scas` did — they ADDRESS a memory destination and write none, so
         -- the loose rule (which reads a bare `m` anywhere) and the strict one
         -- (first position, `m,` or `m(`) disagree about them.  ⚠️ `rep` does
         -- NOT join: its first shape is `m(w),m`, a real write, on which both
         -- rules agree.
         ("repe", false), ("repne", false),
         -- ⭐ P2 VECTOR WAVE, BATCH 3: the vector STORES.  A different reason
         -- again — not "addresses without writing" but "writes through a
         -- vocabulary the loose rule does not have": its literal is `m,r`, and a
         -- vector store's shape is `m,x`.
         ("movdqa", false), ("movdqu", false),
         -- ⭐ D356 — `movd`/`movq` joined, the same gap, in table order (and in `memDestSweep`'s copy).
         -- ⛔ D402 removes them from BOTH copies: the loose rule's `m,r` now matches inside the MMX
         -- `mm,r` (a register destination), so the two rules agree by a false hit (see `memDestSweep`).
         -- ⭐ P2 VECTOR WAVE, BATCH 11: four more stores in the SAME vocabulary
         -- gap.  `movss`/`movsd` write 4 and 8 bytes rather than 16, so the gap
         -- is not about the WIDTH of the store either — it is `x` the loose rule
         -- cannot say, at any width.
         ("movaps", false), ("movups", false),
         -- ⭐ P2 BATCH 35 — `movapd`/`movupd`, the same gap again.  ⚠️ THIS LIST
         -- AND THE ONE IN `memDestSweep` ARE TWO COPIES THAT MUST AGREE, and the
         -- type error that sent me here is the only thing that says so: adding a
         -- row to one and not the other does not fail as a wrong ANSWER, it
         -- fails as a mismatched TYPE, several hundred lines from the edit.
         ("movapd", false), ("movupd", false),
         ("movss", false), ("movsd", false),
         ("movhps", false), ("movhpd", false), ("movlps", false),
          ("movlpd", false)] := by
  have h := memDestSweep; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

/-- ⭐ EVERY MEMORY-DESTINATION CLAIM IN THE TABLE IS BACKED BY A VECTOR THAT
ACTUALLY WRITES (or, for `cmp`/`test`, addresses) A MEMORY DESTINATION.
 -/
theorem mem_dest_claims_are_backed :
    tableP0.all (fun r => !claimsMemDest r || hasMemDestVector r.mnemonic) = true := by
  have h := memDestSweep; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

/-- ⭐⭐ P1 BATCH 15 — THE OTHER DIRECTION, WHICH WAS MISSING FOR FOURTEEN
BATCHES.  `mem_dest_claims_are_backed` catches a row claiming more than the
vectors do.  Nothing caught a row claiming LESS: a form whose vectors write
memory while its shapes column never says so was invisible, because the only
gate read the claim and went looking for the vector, never the reverse.

⛔ AND THIS BATCH WOULD HAVE BEEN THE FIRST TO FALL IN IT.  The string rows were
first written as `implicit [rdi] ← [rsi]` — accurate English, and containing no
first-position `m`, so `claimsMemDest` was false for `movs` and `stos` while
their vectors plainly write memory.  Every gate in this file stayed green on a
coverage table that had stopped saying what the model does.

⇒ This is batch 14's rule for the `undefined` column arriving in the `shapes`
column: **a table checked in one direction is only half checked**, and the half
nobody checks is the half where the claim is too SMALL — which is exactly the
half a reader trusts, because an under-claim never looks like a mistake. -/
theorem mem_dest_vectors_are_claimed :
    (memDestMnemonics.filter (fun m =>
      !(tableP0.any (fun r => r.mnemonic == m && claimsMemDest r)))) = [] := by
  have h := memDestSweep; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-! ### P1 BATCH 5 — the condition column, made checkable

⛔ THE ROW FOR `jcc` SAID "all 16 conditions" AND HAD VECTORS FOR TWO.  It is
the same defect as D15 and D16 in a column that reads like a count rather than a
claim: a sentence in the shapes string asserting coverage that nothing checked.
Sixteen is now a theorem. -/

/-- Every condition code has a differential vector. -/
theorem vectors_cover_every_condition :
    Cc.all.all (fun c => vectors.any (fun v => match v.instr.op with
      | .jcc c' _ => c' == c
      | _ => false)) = true := by decide

/-- And at BOTH relative encodings, which is what `rel8 · rel32` claims: some
condition-code vector is two bytes long and some is six. -/
theorem conditions_covered_at_both_encodings :
    (vectors.any (fun v => match v.instr.op with
       | .jcc _ _ => v.instr.len == 2 | _ => false)
     && vectors.any (fun v => match v.instr.op with
       | .jcc _ _ => v.instr.len == 6 | _ => false)) = true := by decide

/-- ⭐ THE 30 SPELLINGS THE `jcc` ROW CLAIMS.  K files the synonyms separately —
`jz` and `je` are two files and one instruction — so a coverage claim over K's
roster has to name them.  `Cc.synonyms` is that list and this counts it, so the
number in the shapes column cannot drift from the table behind it. -/
theorem thirty_branch_spellings :
    (Cc.all.flatMap Cc.synonyms).eraseDups.length = 30 := by decide

/-- ⚠️ AND SOME PRE-STATE HAS RCX NON-ZERO WITH ECX ZERO.  That single point is
the only place `jrcxz` and `jecxz` disagree, so without it the address-size
prefix is unexercised and a model reading one width for both would pass.
TWO constants in `adversarial` reach it — `0x100000000` and
`0x8000000000000000` — and either alone suffices, which is precisely why this
theorem names NEITHER: it asserts the point is reached, not how.  Removing both
makes the differential's `jecxz` arm catch zero and makes this theorem fail, so
for the first time here such an assertion is standing in FRONT of a coverage
loss rather than being written after one. -/
theorem pre_states_separate_rcx_from_ecx :
    (preStates 1 8).any (fun s =>
      s.regs.rcx != 0 && (s.regs.rcx &&& 0xFFFFFFFF) == 0) = true := by decide

/-! ### P1 BATCH 6 — 120 forms over two `step` cases

⭐ The same sixteen predicates spell every `Jcc`, `SETcc` and `CMOVcc`.  K files
90 mnemonics for them; `Cc` has 16 constructors because a predicate is the
instruction and the spelling is the assembler's.  These theorems are what make
that a counted claim rather than a pleasing sentence. -/

theorem vectors_cover_every_setcc_condition :
    Cc.all.all (fun c => vectors.any (fun v => match v.instr.op with
      | .setcc c' _ => c' == c
      | _ => false)) = true := by decide

theorem vectors_cover_every_cmov_condition :
    Cc.all.all (fun c => vectors.any (fun v => match v.instr.op with
      | .cmov c' _ _ _ => c' == c
      | _ => false)) = true := by decide

/-- Thirty spellings each, from the one suffix table. -/
theorem thirty_set_spellings :
    (Cc.all.flatMap Cc.setSpellings).eraseDups.length = 30 := by decide

theorem thirty_cmov_spellings :
    (Cc.all.flatMap Cc.cmovSpellings).eraseDups.length = 30 := by decide

/-- ⚠️ AND THE 32-BIT `cmov` FORMS ARE PRESENT, which is not a formality: the
unconditional write is observable only at width `d`, so a `cmov` vector set
without it cannot tell this model from one that skips the write when the
condition is false. -/
theorem cmov_covered_at_width_d :
    vectors.any (fun v => match v.instr.op with
      | .cmov _ sz _ _ => sz == Size.d
      | _ => false) = true := by decide

/-! ### P1 BATCH 7 — the shift group -/

/-- Every shift kind reaches BOTH destinations.  The memory forms are roster
families 8, 12 and 60 and had no vector before this batch. -/
theorem shifts_cover_both_destinations :
    [ShiftKind.shl, ShiftKind.shr, ShiftKind.sar].all (fun k =>
      vectors.any (fun v => match v.instr.op with
        | .shift k' _ d _ => k' == k && d.isMem
        | _ => false)
      && vectors.any (fun v => match v.instr.op with
        | .shift k' _ d _ => k' == k && !d.isMem
        | _ => false)) = true := by decide

/-- ⭐ SOME `sar` CASE ACTUALLY RUNS AT A COUNT ≥ ITS OPERAND WIDTH.  That is the
only place SAR's CF rule differs from SHR's — the SDM leaves SHL's and SHR's CF
undefined there and says nothing of the kind about SAR, so SAR's CF is the SIGN.

⛔ THE FIRST VERSION OF THIS THEOREM QUANTIFIED OVER VECTORS ALONE, matching only
an `.imm8` count, and it was WRONG IN THE DIRECTION THAT LOOKS SAFE.  Deleting
`sar_b9` made it FAIL — while the differential arm it guards still caught the
bug, 49 disagreements instead of 79, because `sarb %cl, %al` reaches the same
region whenever RCX's low five bits are ≥ 8, which many pre-states satisfy.

⇒ **AN ASSERTION NARROWER THAN THE COVERAGE IT GUARDS REPORTS A LOSS THAT HAS
NOT HAPPENED**, and a gate that cries wolf is one somebody eventually switches
off. It is the mirror of the over-claiming coverage column: there, prose claimed
more than the tests reached; here, a theorem claimed less.

So it quantifies over (vector × PRE-STATE), which is what "the tests reach this
region" actually means, and is the same shape as the carry-boundary and
RCX/ECX assertions. -/
theorem sar_reaches_count_ge_width :
    vectors.any (fun v => match v.instr.op with
      | .shift .sar sz _ amt =>
          (preStates 1 8).any (fun st =>
            let c : BitVec 8 := match amt with
              | .imm8 x => x
              | .cl => (st.getReg .b .rcx).setWidth 8
            sz.bits ≤ Flags.shiftCount sz c)
      | _ => false) = true := by decide

/-! ### P1 BATCH 8 — the rotate group -/

/-- ⭐ SOME ROTATE CASE RUNS AT A FULL TURN: a masked count that is a NON-ZERO
multiple of the operand width, where the data does not move and CF is written
anyway.  That single shape is the only place the masked and reduced counts
disagree for `rol`/`ror`, and a model keying its CF write on the reduced count
is correct everywhere else.

Quantified over (vector × pre-state) per D21, so a `cl` form supplying the same
count keeps it satisfied and the gate does not cry wolf. -/
theorem rotates_reach_a_full_turn :
    vectors.any (fun v => match v.instr.op with
      | .rot k sz _ amt =>
          (k == RotKind.rol || k == RotKind.ror)
          && (preStates 1 8).any (fun st =>
            let c : BitVec 8 := match amt with
              | .imm8 x => x
              | .cl => (st.getReg .b .rcx).setWidth 8
            let n := Flags.rotMasked sz c
            n ≠ 0 && Flags.rotReduced k sz n = 0)
      | _ => false) = true := by decide

/-- And `rcl`/`rcr` reach their OWN zero, which is a different count because they
reduce modulo width+1 — `rclb $9`, not `$8`. -/
theorem carry_rotates_reach_their_own_zero :
    vectors.any (fun v => match v.instr.op with
      | .rot k sz _ (.imm8 c) =>
          (k == RotKind.rcl || k == RotKind.rcr)
          && (let n := Flags.rotMasked sz c
              n ≠ 0 && Flags.rotReduced k sz n = 0)
      | _ => false) = true := by decide

/-! ### P1 BATCH 10 — the width-changing and two-destination moves

⭐ THIS BATCH WRITES NO FLAGS AT ALL, so none of the assertions below are about
a flag rule.  They are about the three things that CAN be lost silently here:
a destination width whose write PRESERVES rather than zero-extends, a source
whose sign bit is set (without which a sign extension and a zero extension are
the same function), and a register that was zero in every pre-state until this
batch put something in it. -/

/-- ⭐ SOME PRE-STATE HAS A NON-ZERO UPPER HALF IN RDX, and until this batch none
did — RDX was zero in all seventy-four.

`cwtd`/`cltd`/`cqto` are the first instructions in this model to write a
register their operands do not name, and `cltd`'s write is 32 bits wide, so it
CLEARS RDX's upper half (SDM Vol. 1 §3.4.1.1).  A model that merged instead —
which is what the 16-bit rule does and what a reader who saw one rule for three
mnemonics would write — is indistinguishable from the correct one whenever RDX
starts at zero.  Deleting `rdx := ~~~a` from `mkPre` makes the differential's
`cltd` arm catch NOTHING and makes this theorem FAIL; see
docs/DIFFERENTIAL-P1-BATCH10.md for both halves of that probe. -/
theorem pre_states_give_rdx_a_nonzero_upper_half :
    (preStates 1 8).any (fun s => (s.regs.rdx >>> 32) != 0) = true := by decide

/-- Both extensions are present.  With only one of the two in the table, the
`movx` constructor's `MovxKind` argument would be a constant and a model that
ignored it entirely would pass. -/
theorem movx_covers_both_extensions :
    ([MovxKind.zero, MovxKind.sign].all (fun k =>
      vectors.any (fun v => match v.instr.op with
        | .movx k' _ _ _ _ => k' == k
        | _ => false))) = true := by decide

/-- ⭐ AND SOME SIGN-EXTENDING CASE ACTUALLY READS A NEGATIVE SOURCE.  A
`movsx` whose source has a clear sign bit computes exactly what `movzx` does, so
without this the two extensions are one function under test and a `movsx`
implemented as `movzx` would agree everywhere.

Quantified over (vector × PRE-STATE) per D21: the sign bit is a property of the
STATE, not of the vector, so an assertion over vectors alone would be asserting
something it cannot see. -/
theorem movx_reaches_a_negative_source :
    vectors.any (fun v => match v.instr.op with
      | .movx .sign _ ssz _ src =>
          (preStates 1 8).any (fun st =>
            Value.msb ssz (st.readOperand ssz (st.rip + BitVec.ofNat 64 v.instr.len) src))
      | _ => false) = true := by decide

/-- ⭐ SOME WIDTH-CHANGING MOVE WRITES A 16-BIT DESTINATION OVER A REGISTER WITH
SOMETHING IN ITS UPPER BITS.  `.w` is the only destination width here that
PRESERVES what is above it; `.d` zero-extends and `.q` replaces.  A model that
extended to 64 bits and wrote all 64 is correct at `.d` and `.q` and wrong only
here — and only when there was something above bit 15 to destroy.

Over (vector × pre-state) for the same reason as above: "there is something in
the upper bits" is a fact about the state. -/
theorem movx_writes_a_preserving_destination :
    vectors.any (fun v => match v.instr.op with
      | .movx _ .w _ dst _ =>
          (preStates 1 8).any (fun st => (st.regs.get dst >>> 16) != 0)
      | _ => false) = true := by decide

/-- ⭐ SOME `xchg` RUNS AT WIDTH `d`, where the swap is observable in the bits it
does NOT move: each of the two writes zero-extends, so both registers lose their
upper halves.  At `b`, `w` and `q` a swap of values is the whole instruction. -/
theorem xchg_covered_at_width_d :
    vectors.any (fun v => match v.instr.op with
      | .xchg sz _ _ => sz == Size.d
      | _ => false) = true := by decide

/-- ⚠️ AND THE TWO OPERAND ORDERS ARE ONE ENCODING.  The coverage row claims
`acc,r` and `r,acc` — two roster forms — and says they are the same bytes.  This
is that sentence as an assertion: the vector table holds both spellings, and
their `bytes` agree.  `scripts/check_encodings.py` is what makes each of those
byte strings the assembler's rather than ours, so the two together say the
assembler emits one encoding for both orders. -/
theorem xchg_operand_orders_are_one_encoding :
    (match vectors.find? (fun v => v.id == "xchg_rr_w"),
           vectors.find? (fun v => v.id == "xchg_ar_w") with
     | some a, some b => a.bytes == b.bytes && a.instr.len == b.instr.len
     | _, _ => false) = true := by decide

/-- The two trios write DIFFERENT REGISTERS, and both are exercised: one vector
widens the accumulator in place, another fills RDX with its sign.  A model that
sent all six to the same register would otherwise be caught only by whichever
trio happened to have a vector. -/
theorem cext_covers_both_destinations :
    (vectors.any (fun v => match v.instr.op with
       | .cext k => k == CextKind.cbw || k == CextKind.cwde || k == CextKind.cdqe
       | _ => false)
     && vectors.any (fun v => match v.instr.op with
       | .cext k => k == CextKind.cwd || k == CextKind.cdq || k == CextKind.cqo
       | _ => false)) = true := by decide

/-! ### P1 BATCH 10 — what the loop group and the flag singles need to be TESTED

Two of the four assertions below are about the PRE-STATES rather than the
vectors, and that is the batch's shape: both new mechanisms were unobservable in
the state set as it stood, for two different reasons.  See docs/DECISIONS.md
D27. -/

/-- ⛔ SOME PRE-STATE SETS DF, AND UNTIL THIS BATCH NONE DID — in seventy-four
states `df` was `false`, and no instruction in the model could write it.

`cld` clears DF.  Against a state where DF is already clear, **`cld` and a
no-op are the same function**: the differential would have compared the flag,
found it equal, and reported agreement it never tested.  `Serialize.lean` has
diffed `df` since P0, which is what made the gap invisible — the comparator was
working perfectly on a bit that could not move.

Deleting `dfStates` from `preStates` makes the differential's `cld` arm catch
NOTHING and makes this theorem FAIL.  Both halves of that probe are in
docs/DIFFERENTIAL-P1-BATCH11.md. -/
theorem pre_states_set_df :
    ((preStates 1 8).any (fun s => s.flags.df)
      && (preStates 1 8).any (fun s => !s.flags.df)) = true := by decide

/-- ⭐⭐ P1 BATCH 12: SOME PRE-STATE HOLDS A **RETURNABLE FRAME** — a canonical
address at RSP and an RBP that points into the watched stack window.

⛔ AND UNTIL THIS BATCH NONE DID, WHICH MADE `retq` UNTESTABLE RATHER THAN
UNTESTED.  The stack window's background pattern puts `0x3736353433323130` at
RSP = 0x8000; bits 63:47 of that are not all equal, so it is NOT CANONICAL and
`retq` refuses in every one of the seventy-eight states that existed before.
**A `retq` that jumped without ever popping would have passed all of them** —
measured, not argued: deleting `frameStates` makes that arm catch ZERO and the
selftest report "the comparator does not work".  RBP was 0 in all seventy-eight,
so `leaveq` popped from an address outside both watched windows.

⚠️ THIRD DRESS OF ONE DEFECT.  `pre_states_set_df` is a COMPONENT no instruction
wrote; the theorem below is a COMBINATION no value reached; this is a WINDOW
CONTENT no state varied.  The rule is not about registers, or flags, or states —
it is that a gate watching something that cannot move reports an agreement it
never tested.  This is the first batch to look for it BEFORE shipping the form
rather than after.

The `any` is deliberately not an `all` and not a count: dropping ONE of the two
frame states leaves the coverage real and must not fire (D21's calibration). -/
theorem pre_states_have_a_returnable_frame :
    ((preStates 1 8).any (fun s => canonical (s.mem.readSize .q (s.regs.get .rsp)))
      && (preStates 1 8).any (fun s => s.regs.get .rbp != 0)) = true := by decide

/-- ⛔ AND SOME PRE-STATE HAS ECX = 1 OVER A NON-ZERO UPPER HALF, which no
pre-state had either.  `addr32 loop` tests `ECX - 1`; a model that tested
`RCX - 1` differs from it on exactly the states where one is zero and the other
is not — that is, where the low 32 bits of RCX are 1 and the upper half is not
zero.  `adversarial` holds 1 (upper half zero) and `0x100000000` (low half
zero) and nothing that is both.

⚠️ This is the same defect as `pre_states_set_df` in a different dress: there a
COMPONENT no instruction wrote, here a COMBINATION no value reached. -/
theorem pre_states_reach_ecx_one_over_a_nonzero_upper_half :
    (preStates 1 8).any (fun s =>
      (Value.trunc .d s.regs.rcx == 1) && ((s.regs.rcx >>> 32) != 0)) = true := by decide

/-- Both counter widths are in the vector table.  With only the unprefixed form,
`addr32` would be a constant `false` in every executed vector and a model that
ignored the address-size prefix entirely would pass — which is exactly the bug
`jecxz` planted at batch 5, arriving again on a different instruction. -/
theorem loop_covers_both_counter_widths :
    (vectors.any (fun v => match v.instr.op with | .loop _ a32 _ => a32 | _ => false)
     && vectors.any (fun v => match v.instr.op with
          | .loop _ a32 _ => !a32 | _ => false)) = true := by decide

/-- All three loop predicates are exercised, and at both widths.  `loope` and
`loopne` are the only forms in the group that read a flag, and they read it with
opposite polarity: a model that confused them passes every `loop` vector. -/
theorem loop_covers_all_three_predicates :
    LoopKind.all.all (fun k =>
      vectors.any (fun v => match v.instr.op with
        | .loop k' _ _ => k' == k
        | _ => false)) = true := by decide

/-- ⭐ AND ONE LOOP VECTOR BRANCHES BACKWARDS, which is the shape every real loop
has and which no other branch vector in this repository has.  A displacement
whose sign is dropped — or added rather than subtracted — is invisible against a
table of forward jumps.  The test is on the top bit of the 64-bit `d`, which the
decoder has already sign-extended. -/
theorem some_loop_vector_branches_backwards :
    vectors.any (fun v => match v.instr.op with
      | .loop _ _ d => Value.msb .q d
      | _ => false) = true := by decide

/-- The five roster spellings of the three loop predicates, counted rather than
claimed — the same discipline `thirty_branch_spellings` applies to `Cc`.
`loopz` is `loope` and `loopnz` is `loopne`, and clang assembles each pair to
identical bytes, so the collapse is a fact about the machine. -/
theorem five_loop_spellings :
    (LoopKind.all.flatMap loopSpellings).eraseDups.length = 5 := by decide

/-! ### P1 BATCH 16 — the repeat prefixes -/

/-- ⭐ THE (prefix, string op) PARTITION, ASSERTED RATHER THAN LEFT IMPLICIT.
`repApplies` is written as data beside the AST expressly so this theorem can
name the exact set; a chain of `halt` branches inside `step` would have made
"which pairs this model claims" a thing to be reconstructed by reading.

⚠️ IT IS A ROSTER PARTITION, NOT AN ENCODING FACT — every rejected pair
assembles, and `repne movsq` is even EXECUTED by the oracle (as an unprefixed
string op). See `RepPrefix` and docs/DECISIONS.md D46. -/
theorem rep_applies_is_exactly_the_roster_partition :
    (RepPrefix.all.flatMap (fun r =>
      [StringOp.movs, .stos, .lods, .cmps, .scas].filterMap (fun k =>
        if repApplies r k then some (r, k) else none)))
      = [(.rep, .movs), (.rep, .stos), (.rep, .lods),
         (.repe, .cmps), (.repe, .scas),
         (.repn, .cmps), (.repn, .scas)] := by decide

/-- The five roster spellings of the three repeat prefixes, counted rather than
claimed — the same discipline `five_loop_spellings` applies to `LoopKind`.
`repz` is `repe` and `repnz` is `repne`; that the collapse is a fact about the
machine is checked against an assembler by the `SYNONYMS` table of
`scripts/check_encodings.py`, because there are no `repz` vectors for a theorem
to quantify over and there must not be (docs/DECISIONS.md D48). -/
theorem five_rep_spellings :
    (RepPrefix.all.flatMap repSpellings).eraseDups.length = 5 := by decide

/-- Every prefix reaches every string op the roster files under it, at every
width — seven (prefix, op) pairs at four widths, twenty-eight vectors, with no
pair reached by accident of another's spelling. -/
theorem vectors_cover_every_rep_pair :
    (RepPrefix.all.all (fun r =>
      [StringOp.movs, .stos, .lods, .cmps, .scas].all (fun k =>
        !repApplies r k ||
        [Size.b, .w, .d, .q].all (fun sz =>
          vectors.any (fun v => match v.instr.op with
            | .repstrop r' k' sz' => r' == r && k' == k && sz' == sz
            | _ => false))))) = true := by decide

/-- ⛔ AND NO VECTOR EXERCISES A PAIR THE MODEL DECLINES.  The other direction:
a vector for `repne movsq` would be a differential case against a form `step`
halts on, which reads as agreement (both models decline) while testing nothing.
-/
theorem no_vector_uses_a_declined_rep_pair :
    vectors.all (fun v => match v.instr.op with
      | .repstrop r k _ => repApplies r k
      | _ => true) = true := by decide

/-- Every flag-control single is exercised, and the two that write DF are among
them.  Five one-byte instructions written from one `match` is exactly the shape
where one case silently does what its neighbour does. -/
theorem every_flag_single_has_a_vector :
    ([FlagOp.clc, .stc, .cmc, .cld, .std].all (fun k =>
      vectors.any (fun v => match v.instr.op with
        | .flagop k' => k' == k
        | _ => false))) = true := by decide

/-- D636: each of the four forms of the flags image has a vector. -/
theorem every_sysflag_has_a_vector :
    ([SysFlagOp.pushfq, .popfq, .cli, .sti].all (fun k =>
      vectors.any (fun v => match v.instr.op with
        | .sysflag k' => k' == k
        | _ => false))) = true := by decide

/-! ## ⭐⭐ P2 ITEM 1 (BATCH 22) — the named gap, made unreachable rather than hoped for

`X86/Semantics.lean`'s note on `Ea.addr` records a DEPARTURE from ACL2 x86isa:
its `ea-to-la` requires the resulting LINEAR address to be canonical and faults
if it is not, while this model checks canonicity on branch targets (D9) and on
one data address only, the byte a bit-string BT/BTS/BTR/BTC touches (D331).  That gap is older
than this batch and this batch does not close it.

⛔ WHAT WOULD MAKE IT MATTER IS A SEGMENT BASE, because a base is the first thing
in this model that can move a data address a long way from where the operands
put it.  So the departure is bounded by an assertion rather than by a sentence:
over the whole (segmented vector × pre-state) cross product, every linear address
this model computes is canonical, so the two models cannot disagree about a
fault neither of them can reach here.  The day a swept base or a large
displacement makes a SEGMENTED operand reach it, THIS goes red before the oracle
does.  ⛔ Its scope is those operands only: D413's first run reached a
non-canonical address through `leave`'s implicit pop at rbp, which no `Ea` names,
and the oracle went red first.  `stackAddressesAreCanonical` below bounds the
implicit stack addresses since then.

⚠️ AND THE EXTRACTION HAS NO WILDCARD ARM, because a `match` with a `_ => []`
default is the shape whose gaps all fall the silent way: a constructor it forgot
would make these sweeps EMPTY, and an empty sweep is green.  `opOperands` in
`X86/Coverage.lean` is exhaustive over all thirty-six `Op` constructors, so the
completeness question is answered by the compiler on every build.  The byte-side
cross-check that this replaced — and why — is in the note on that function. -/

/-- The vectors that carry a segment override at all. -/
def segVectors : List Vec := vectors.filter (fun v => !(segEas v.instr).isEmpty)

/-- And there are some, so the sweep below is not vacuous. -/
theorem some_vector_carries_a_segment : segVectors.length = 34 := by decide

/-- ⭐ EVERY LINEAR ADDRESS THIS MODEL COMPUTES THROUGH A SEGMENT IS CANONICAL,
over every pre-state the vector runs (`statesFor`, since D600 §5: two loads move FS's base).  This is what bounds the
departure named in `X86/Semantics.lean`. -/
theorem segmentedAddressesAreCanonical :
    (segVectors.all (fun v =>
      (statesFor v 1 8).all (fun s =>
        (segEas v.instr).all (fun e =>
          canonical (e.addr s (s.rip + BitVec.ofNat 64 v.instr.len)))))) = true := by decide

/-- ⭐⭐ AND THE ADDRESSES LAND WHERE THE WINDOWS ARE — the claim D72 says the
whole observability of this batch rests on.  Every segmented access resolves
into a WATCHED window in every pre-state the vector runs; a displacement chosen for realism
alone would fail here rather than pass by reading zeros on both sides. -/
theorem segmentedAddressesLandInAWatchedWindow :
    (segVectors.all (fun v =>
      match v.instr.op with
      -- `lea` performs no access, so it is exempt BY NAME rather than by the
      -- sweep quietly not applying to it.
      | .lea _ _ _ => true
      | _ =>
        (statesFor v 1 8).all (fun s =>
          (segEas v.instr).all (fun e =>
            let a := e.addr s (s.rip + BitVec.ofNat 64 v.instr.len)
            -- ⚠️ EIGHT BYTES, not the operand's own width: 8 is the widest
            -- access any of these forms makes, so demanding that the whole
            -- eight fit is STRICTER than the truth for the narrow ones, which
            -- is the direction a bound may err in.
            windows.any (fun w =>
              w.base ≤ a && a + 8 ≤ w.base + BitVec.ofNat 64 w.len))))) = true := by
  decide

/-- ⭐⭐ D413: THE IMPLICIT STACK ADDRESSES. `segmentedAddressesAreCanonical` ranges over the
explicit Ea operands of `segVectors`, so it could not see an address an instruction computes
WITHOUT an operand: push, pop, call and ret read or write at rsp, and `leave` pops from rbp.
D413's first run reached exactly that: two pre-states with a non-canonical rbp, where x86isa
refused `leaveq` and this model executed it, and the ORACLE went red before any theorem did.
These are the addresses each stack form touches, read from the state as `step` reads them. -/
def stackAddrs (i : Instr) (s : Cpu) : List Val :=
  let sp := s.regs.get .rsp
  match i.op with
  | .push sz _ => [sp - BitVec.ofNat 64 sz.bytes]
  | .pop _ _ => [sp]
  | .call _ => [sp - 8]
  | .ret => [sp]
  | .leave => [s.regs.get .rbp]
  | .sysflag .pushfq => [sp - 8]
  | .sysflag .popfq => [sp]
  | _ => []

/-- The forms that touch the stack without naming it. -/
def touchesStack : Op → Bool
  | .push .. | .pop .. | .call .. | .ret | .leave | .sysflag .pushfq | .sysflag .popfq => true
  | _ => false

def stackVectors : List Vec := vectors.filter (fun v => touchesStack v.instr.op)

/-- And there are some, so the sweep below is not vacuous (counted from the AST: push 7, pop 5,
call 3, ret 2 (D600: one with a `rep` prefix), leave 1, and D636's pushfq and popfq). -/
theorem some_vectors_touch_the_stack : stackVectors.length = 20 := by decide

/-- ⭐⭐ EVERY IMPLICIT STACK ADDRESS IS CANONICAL, over every pre-state, so the departure named
in `X86/Semantics.lean` (`Ea.addr`'s note) stays unreachable through the stack as well. A state
that puts a non-canonical value in rsp or rbp turns THIS red before the oracle does. -/
theorem stackAddressesAreCanonical :
    (stackVectors.all (fun v =>
      (preStates 1 8).all (fun s => (stackAddrs v.instr s).all canonical))) = true := by decide


/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — the packed shifts' own claims

Four things this batch asserts rather than describes: which (operation, lane)
pairs exist, that the SATURATING count rule is what the model implements, that
the vector table reaches BOTH count regimes at every count shape, and that the
whole-register byte shifts are not lane-wise. -/

/-- ⭐ THE PAIRS THIS MODEL DECLINES, STATED AS THE EXACT LIST rather than as a
count, for the reason `bitcnt_declined_forms_are_exactly_the_unencodable_ones`
is: a count of four is satisfied by any four pairs changing hands, and the pair a
reader is most likely to get wrong here — `sra` at `w64`, because `sll` and `srl`
DO exist there — is exactly the one a count would hide. -/
theorem vshift_declined_pairs_are_exactly_the_unencodable_ones :
    (([VShiftOp.sll, .srl, .sra].flatMap (fun op =>
        [VShiftW.w8, .w16, .w32, .w64].filterMap (fun w =>
          if vshiftEncodable op w then none else some (op, w))))
      = [(.sll, .w8), (.srl, .w8), (.sra, .w8), (.sra, .w64)]) := by decide

/-- ⭐ AND THE ROSTER NAMES EXACTLY THE ENCODABLE ONES, in both directions: every
encodable pair's mnemonic is a roster row, and no mnemonic of an UNENCODABLE pair
is.  The second half is the one that would go unpoliced — a spare `psraq` row
would be an over-claim that the first half cannot see, and an over-claim in a
coverage table is the failure this repository exists to prevent. -/
theorem vshift_roster_names_exactly_the_encodable_pairs :
    (([VShiftOp.sll, .srl, .sra].all (fun op =>
        [VShiftW.w8, .w16, .w32, .w64].all (fun w =>
          if vshiftEncodable op w then rosterP0.contains (op.mnemonic w)
          else !(rosterP0.contains (op.mnemonic w)))))) = true := by decide

/-- ⭐⭐ THE SHIFT FORMS OF THE VECTOR TABLE, FILTERED ONCE.

⛔ THIS EXISTS BECAUSE THE KERNEL-COST GATE REFUSED THE FIRST SPELLING, AND THE
REFUSAL NAMED THE CHEAPER BUILD.  The two theorems below ask, for each of the
eight encodable (operation, lane) pairs, whether the table holds a vector at each
count shape and in each count regime — and the first spelling asked each of those
questions by walking all **893** vectors: twenty-four full passes, **1 140 ms** in
the largest of them alone, and the module tail went 10 700 → 13 950 against a
12 420 ceiling.  Filtering once and asking the questions of the **39** shift
vectors is the same claim at a twenty-third of the walk.

⚠️ **AND IT IS THE SAME CLAIM, WHICH IS A THEOREM AND NOT A COMMENT.**  A
projection is exactly where a coverage claim quietly stops meaning what it said —
batch 12 paid this when a vocabulary change moved four conjuncts off the vectors
and had to reassemble the published sentence by proof.  `vshiftVectors_is_exactly_the_shift_forms`
is that bridge here, and it is `List.mem_filter`: membership in this list is
membership in `vectors` AND being a shift form, so nothing can be true of this
list that is not true of the table it comes from.  It is not a `decide`, so it
costs the kernel nothing that grows with either. -/
def isVShiftForm (v : Vec) : Bool :=
  match v.instr.op with
  | .vshifti .. | .vshiftx .. | .vshiftm .. | .vshiftdq .. => true
  -- P2 BATCH 14: the permute group is a vector form.
  | .vshuf .. | .vshufm .. => true
  -- P2 BATCH 15: the packed binary group's memory shape is a vector form.
  | .vbinm .. => true
  | _ => false

def vshiftVectors : List Vec := vectors.filter isVShiftForm

/-- THE BRIDGE.  A claim about `vshiftVectors` is a claim about `vectors`. -/
theorem vshiftVectors_is_exactly_the_shift_forms (v : Vec) :
    v ∈ vshiftVectors ↔ (v ∈ vectors ∧ isVShiftForm v = true) :=
  List.mem_filter

/-- ⭐⭐ EVERY ENCODABLE PAIR HAS A VECTOR AT ALL THREE COUNT SHAPES.  The
coverage table's `x,i · x,x · x,m` is a claim about eight mnemonics times three
encodings, and this is what backs it — the same shape as
`bitcnt_encodable_forms_all_have_both_shapes`, one operand shape wider. -/
theorem vshift_encodable_pairs_have_all_three_count_shapes :
    ([VShiftOp.sll, .srl, .sra].all (fun op =>
      [VShiftW.w8, .w16, .w32, .w64].all (fun w =>
        !vshiftEncodable op w ||
          (vshiftVectors.any (fun v => match v.instr.op with
             | .vshifti op' w' _ _ => op' == op && w' == w
             | _ => false)
           && vshiftVectors.any (fun v => match v.instr.op with
             | .vshiftx op' w' _ _ => op' == op && w' == w
             | _ => false)
           && vshiftVectors.any (fun v => match v.instr.op with
             | .vshiftm op' w' _ _ => op' == op && w' == w
             | _ => false))))) = true := by decide

/-- ⛔⛔ AND EVERY ENCODABLE PAIR HAS AN IMMEDIATE VECTOR **IN EACH COUNT
REGIME** — one below its lane width and one at or above it.

THIS IS THE BATCH.  A model that took the count MODULO the lane width is
bit-identical to this one at every in-range count, so a table carrying only `$3`
would report zero disagreements against it.  Stated per (op, lane) rather than
once, because the boundary is the LANE WIDTH and a model saturating at a single
constant would pass the pairs whose width it happened to use. -/
theorem vshift_immediate_vectors_reach_both_count_regimes :
    ([VShiftOp.sll, .srl, .sra].all (fun op =>
      [VShiftW.w8, .w16, .w32, .w64].all (fun w =>
        !vshiftEncodable op w ||
          (vshiftVectors.any (fun v => match v.instr.op with
             | .vshifti op' w' _ c => op' == op && w' == w && c.toNat < w.bits
             | _ => false)
           && vshiftVectors.any (fun v => match v.instr.op with
             | .vshifti op' w' _ c => op' == op && w' == w && c.toNat ≥ w.bits
             | _ => false))))) = true := by decide

/-- ⭐⭐ THE PRE-STATES REACH BOTH COUNT REGIMES AT THE **REGISTER** AND
**MEMORY** COUNT SHAPES TOO, where the count is not written in the vector.

⛔ WITHOUT THIS THE TWELVE `_x` AND `_m` VECTORS TEST ONE BRANCH TWELVE TIMES.
Every value the adversarial sweep gives `c` is a full 64-bit pattern, so every
count it produces is far above any lane width — a model that returned all-zeros
for every register-counted shift would have agreed with the oracle on all of
them.  `shiftCountStates` is what puts the other branch in reach, and this is
what says it still does after any later edit to `xmmPattern` or to the sweep:
the two facts are held together by the kernel rather than by the comment on
`shiftCountStates` ([[feedback-a-citation-is-an-ungated-claim]]). -/
theorem shift_count_reaches_both_regimes :
    (((preStates 1 8).any (fun s => ((s.getXmm .x1).setWidth 64).toNat < 16)
      && (preStates 1 8).any (fun s => ((s.getXmm .x1).setWidth 64).toNat ≥ 64))
     && ((preStates 1 8).any (fun s =>
           s.regs.rbx == 0x2000 && ((s.readMem128 0x2000).setWidth 64).toNat < 16)
      && (preStates 1 8).any (fun s =>
           s.regs.rbx == 0x2000 && ((s.readMem128 0x2000).setWidth 64).toNat ≥ 64)))
    = true := by decide

/-- ⭐ THE SATURATION RULE ITSELF, at each lane width, as a claim about
`vshiftApply` rather than about a vector: a count AT the lane width zeroes a
logical shift and sign-fills an arithmetic one, and the operand it is applied to
is NOT already zero — which is what stops this being true of a model that
returns zero always.

⚠️ THE WITNESS HAS SOME LANES WITH THE SIGN BIT SET AND SOME WITH IT CLEAR, at
both arithmetic widths (low to high, 16-bit: 0 0 1 1 1 1 0 1; 32-bit: 0 1 1 1), so
`sra`'s answer is ones in the set lanes and zeros in the clear ones — the two
expected values below — which differs from `srl`'s all-zeros and depends on the
operand.  *This read "its sign bit set in every lane width" until 2026-09-13; the
expected values already showed the clear lanes.* -/
theorem vshift_saturates_rather_than_wrapping :
    (let v : BitVec 128 := 0x81234567_89abcdef_fedcba98_76543210
     -- a logical shift at or above the lane width is all zeros
     (vshiftApply .sll .w16 v 16 == 0
      && vshiftApply .srl .w16 v 16 == 0
      && vshiftApply .sll .w32 v 32 == 0
      && vshiftApply .srl .w32 v 32 == 0
      && vshiftApply .sll .w64 v 64 == 0
      && vshiftApply .srl .w64 v 64 == 0
     -- ⛔ AND A HUGE COUNT — the one an `xmm` count operand can hold and an
     -- immediate cannot — is the SAME answer and not a crash.
      && vshiftApply .sll .w16 v 4294967299 == 0
      && vshiftApply .srl .w64 v 18446744073709551615 == 0
     -- an arithmetic shift fills each lane with its own sign bit, so the answer
     -- depends on the operand and is NOT a constant
      && vshiftApply .sra .w16 v 16 == 0xffff0000_ffffffff_ffffffff_00000000
      && vshiftApply .sra .w32 v 32 == 0xffffffff_ffffffff_ffffffff_00000000
     -- ⚠️ and the in-range case still SHIFTS: without this every line above is
     -- satisfied by a model that saturates always.
      && vshiftApply .srl .w16 v 4 == 0x08120456_089a0cde_0fed0ba9_07650321
      && vshiftApply .sll .w16 v 4 == 0x12305670_9ab0def0_edc0a980_65402100)) = true := by
  decide

/-- ⭐ `pslldq` / `psrldq` ARE NOT LANE-WISE, and this is what says so: they move
bytes ACROSS the 16-bit lane boundaries, so no `vshiftApply` at any lane width
agrees with them on this witness.  A model that implemented them by analogy with
their opcode neighbours `psllq`/`psrlq` would fail here.

⚠️ Their saturation is at 16 BYTES, not at a lane width. -/
theorem vshiftdq_is_a_whole_register_byte_shift :
    (let v : BitVec 128 := 0x81234567_89abcdef_fedcba98_76543210
     (vshiftdqApply true v 3 == 0x6789abcd_effedcba_98765432_10000000
      && vshiftdqApply false v 3 == 0x00000081_23456789_abcdeffe_dcba9876
      -- a count past 15 BYTES zeroes the register; 16 is not a lane width
      && vshiftdqApply true v 16 == 0
      && vshiftdqApply false v 20 == 0
      -- and it is not any lane-wise shift: a byte shift of 2 crosses every
      -- 16-bit lane boundary, which `vshiftApply .srl .w16 v 16` cannot do
      && vshiftdqApply false v 2 != vshiftApply .srl .w16 v 16
      && vshiftdqApply true v 2 != vshiftApply .sll .w16 v 16)) = true := by decide

end X86.Tests
