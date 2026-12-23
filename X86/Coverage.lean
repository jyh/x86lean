/-
# X86.Coverage — the coverage table as DATA, never as prose

Plan v1 §3.2: "Every form's tier is machine-listed; 'coverage' is a generated
table, never prose."  Plan v1 §3.4 and the helm's ruling: DECODE TRUST is a
named item in TRUSTBASE.md and a COLUMN here.

The table below is the single source of truth for what this model claims.  Its
main table is checked by `Tests/Coverage.lean` against the model's mnemonic roster
(`rosterP0`, a hand-written list) in both directions: every roster mnemonic appears,
and every row's mnemonic is in the roster.  NO check ties the table to the `Op` type
itself (X86/Syntax.lean says so where `rosterP0` is defined), so a form removed from
the AST but left in the roster is not caught here.  It read "checked against the
AST … cannot drift from the semantics" until 2026-12-07 (kent's read).

LANE. Personal lane, public sources only.
-/
import X86.Syntax

namespace X86

/-- The FIDELITY TIER of a form (plan v1 §3.2).  The names are this project's
coinage.  That a model states its own fidelity is not: the AFP X86_Semantics
entry and Verbeek et al. (PLDI 2022) describe theirs as over-approximative, the
distinction between an exact and a sound-but-imprecise model (paper §7, D223).
What is ours is that the statement is per form and checked against the AST.
*(This read "the concept is ACL2 x86isa's app-view/catalogue split and Sail's
`Unspecified`" until 2026-09-12. The Sail term is absent from all 14 of its model
files (D201), and x86isa's views were never read as a per-form datum (D223).)* -/
inductive Tier where
  /-- Every architected bit of the result and of the flags is computed. -/
  | exact
  /-- The frame is exact — which state components change is exact — but one or
  more result bits come from the undefined-bit oracle, because the SDM declines
  to define them, or because the SDM says that they are the machine's: a clock, an identity, a random draw (D637). Of those a
  theorem holds for every answer, and none follows from another: two `rdtsc` are not ordered here. -/
  | frame
  /-- Refused: the model stops rather than guess. -/
  | absent
  /-- ⭐ D449 — BOUNDED: the SDM bounds the result and does not define it (RCP*, RSQRT*: relative error at most
  1.5 · 2^-12; since Z3-C10b, D543, VRCP14* and VRSQRT14*: less than 2^-14), so two vendors give two tables. The frame and
  every special case are exact; for a claimed source the model writes a canonical value (`X86.Bound`, `X86.Bound14`) and
  claims of a processor ONLY that its value satisfies the bound (`Bound.rcpWithin`, `Bound.rsqrtWithin`,
  `Bound14.rcp14Within32/64`, `Bound14.rsqrt14Within32/64`). ⚠️ It does not claim any processor's bits, nor that two processors agree, so a
  program that depends on an estimate's last bits is not determined by the model. These rows are `boundTable`'s alone. -/
  | bound
  deriving DecidableEq, Repr, Inhabited, BEq

def Tier.toString : Tier → String
  | .exact => "T-exact"
  | .frame => "T-frame"
  | .absent => "T-absent"
  | .bound => "T-bound"

/-- How this model came to trust the DECODING of a form.  Every row is trusted:
the AST beside each test is written by hand, or by a script from a table in the generated files of `Tests/`, its bytes and length are assembled
by clang (checked in CI), and x86isa or a processor decodes those bytes when the
test runs (D639, TRUSTBASE.md).  Whether the AST is what the bytes encode rests
on that alone.  The constructor name `xed` is kept from the first plan, which
named Intel XED; no output of XED is used.  A Lean decoder (P4) is what would
move a row to `proved`. -/
inductive DecodeTrust where
  /-- Hand-written AST paired with clang-assembled bytes; trusted, not proved (D639). -/
  | xed
  /-- Decoded by this project's Lean decoder, with a proof (P4). -/
  | proved
  deriving DecidableEq, Repr, Inhabited, BEq

def DecodeTrust.toString : DecodeTrust → String
  | .xed => "hand-written (trusted)"
  | .proved => "Lean (proved)"

/-- One row of the coverage table. -/
structure Row where
  mnemonic : String
  /-- ⛔⛔ OPERAND SHAPES ONLY — VOCABULARY, NEVER PROSE.  P2 batch 11.

  `claimsMemDest` and `claimsMemDestLoose` reduce this field inside a kernel
  `decide`, walking it CHARACTER BY CHARACTER, and `memDestSweep` was ~half of
  `Tests.Coverage`'s whole kernel time because of it.  Measured at **~5 ms per
  character of this column** — by padding ten rows by thirty characters each and
  watching the declaration go 18,500 -> 20,000 ms against a 19,360 ceiling, which
  is a batch REFUSED for four sentences of documentation.  This field has now
  refused a batch over exactly that twice (D94, D102).

  ⇒ THE EXPLANATION GOES IN `note`, WHICH NO PREDICATE READS. -/
  shapes : String
  /-- The prose that used to sit at the end of `shapes`: fault conditions,
  widths, provenance, what a form's two halves do differently.

  ⭐ RENDERED into `docs/COVERAGE.md` exactly as before — `renderTable` rejoins
  it with the same ` — `, and the published table is BYTE-UNCHANGED by the split,
  which is the check that says this was a refactor and not an edit to a claim.

  ⛔ THE BOUNDARY IS NOT "the first em dash", AND ASSUMING IT WAS IS HOW THIS
  SPLIT FAILED ON ITS FIRST ATTEMPT.  The em dash does double duty in this
  column: it separates a shape from its WIDTHS (`m(rmw) — all of b/w/l/q`) as
  well as the shape list from its prose.  Splitting `neg`, `not` and `pop` at
  the first one moved `m(rmw)` — real shape vocabulary — out of the predicates'
  sight and silently dropped three memory-destination claims.  The gate caught
  it. ⇒ 🔑 A SEPARATOR THAT MEANS TWO THINGS IS NOT A BOUNDARY.

  The split point is therefore chosen PER ROW as the earliest em dash that
  leaves `claimsMemDest` unchanged for that row — an invariant, checked for all
  106 rows before the edit was made and enforced by `memDestSweep` after. -/
  note : String := ""
  tier : Tier
  decode : DecodeTrust
  /-- The flags this model draws from the undefined-bit oracle, per the SDM.
  EMPTY means the form commits to every flag it writes. -/
  undefined : List String
  /-- The SDM section read for this form. -/
  sdm : String
  deriving Repr, Inhabited

/-- THE P0 TABLE.  Twenty rows, one per mnemonic in the plan v1 §5 roster. -/
def tableP0 : List Row :=
  -- ⛔ `rm` WAS `"r/m, r/imm"` UNTIL P1 BATCH 20, AND IT WAS THE LAST PIECE OF
  -- P0 PROSE IN THIS COLUMN.  It is not false, but it is not a SHAPE LIST
  -- either: it names an operand grammar rather than the shapes this model has
  -- vectors for, and `claimsMemDest` reads it as claiming no memory
  -- destination at all — correctly, since until this batch `add` and `sub` had
  -- none.  Batch 20 gives both mnemonics `m,r`, `m,imm`, `r,m` and the
  -- accumulator short encodings at all four widths, so the string has to say
  -- so, and once it must be rewritten it may as well be exact.
  --
  -- ⚠️ THE TWO STRINGS DIFFER, AND THE DIFFERENCE IS THE POINT.  `sub` has
  -- `r,imm` at all four widths (batch 20 added `sub_ri_*`); `add` has it only
  -- at `q`, because `add r,imm` was already a CLAIMED roster row and adding
  -- vectors for it would have bought coverage this table already had.  A
  -- shared string would have had to over-claim one of them, and the direction
  -- it would have over-claimed in is the one no gate reads.
  -- P1 BATCH 1 (`p1/roster.tsv` family `0xuxx0-|-|reg`): the register-destination
  -- shapes at every width, plus the accumulator short encodings and the high-8
  -- register views.  The memory-DESTINATION forms are batch 4 of the roster and
  -- are NOT claimed here.
  --
  -- ⛔ THIS COMMENT USED TO END "`m,r` below is P0's row, at width q only", and
  -- that sentence is why the false claim under it survived a batch: it read as
  -- a deliberate, already-considered decision.  There is no P0 `m,r` row for
  -- these three mnemonics — P0's `and_q`/`or_q`/`xor_q` were register-to-
  -- register — so the sentence explained something that was not there.
  -- ⇒ A WRONG CLAIM WITH A REASSURING COMMENT BESIDE IT IS HARDER TO SEE THAN A
  -- BARE ONE, because the comment answers the question a reader was about to
  -- ask.  The gate, not the comment, is what now holds this.
  -- ⭐ P1 BATCH 20 ADDS `m,r · m,imm` — roster family 43, the memory
  -- destination for the two mnemonics whose RESULT reads a flag.  The string is
  -- now character-for-character `logicShapes`, and they are deliberately kept
  -- as two bindings rather than merged: the shapes agreeing today is a fact
  -- about the roster, not a constraint on it, and a merge would silently
  -- propagate the next batch's edit to six mnemonics that did not earn it.
  let carryShapes := "r,r · r,imm · r,m · m,r · m,imm — all of b/w/l/q · \
acc,imm · rh"
  -- ⛔ THIS STRING ENDED `· m,r (q)` UNTIL P1 BATCH 3 AND THAT WAS FALSE.  Batch
  -- 1 shipped `and_rm_*` — a memory SOURCE with a register destination — and the
  -- shapes column, which writes shapes DESTINATION-FIRST, transposed it into a
  -- memory destination the repository has never had a vector for.  The
  -- memory-destination logic forms are roster family 4 and have not been run.
  -- `Tests/Coverage.lean`'s `mem_dest_claims_are_backed` is the gate that now
  -- refuses this claim without a vector behind it; it was driven RED against
  -- exactly this string before the string was corrected.
  -- ⭐ AND `m,r · m,imm` IS BACK, EARNED THIS TIME.  P1 batch 4 covers the
  -- memory-DESTINATION forms (roster family 4) at all four widths — more than
  -- the claim batch 3 deleted ever asserted — and
  -- `Tests/Coverage.lean`'s `mem_dest_claims_are_backed` is what holds it now.
  let logicShapes := "r,r · r,imm · r,m · m,r · m,imm — all of b/w/l/q · \
acc,imm · rh"
  -- ⭐ S1 (desk `PE`): THE WIDTH NOTE, derived from the 23 `mov` vectors rather than typed.
  -- ⚠️ AND IT RECORDS AN UNDER-CLAIM THIS BATCH DOES NOT REPAIR: `m,imm` is EXECUTED at all
  -- four widths (`mov_mi_b/w/l/q`, which `claimed_forms.py` resolves to roster row 183
  -- `mov m,imm`) and is NOT in the shapes list above.  The direction is conservative — the
  -- column is documented as narrowed to what is executed, so an omission understates
  -- coverage and cannot make a false claim — and `shapes` is walked CHARACTER BY CHARACTER
  -- inside a kernel `decide` at ~5 ms per character, where it has refused a batch twice
  -- (D94, D102).  Widening it is a change with its own cost and its own validation, so it
  -- is REPORTED here and in record 32 §7 rather than made silently.
  [ { mnemonic := "mov",  shapes := "r,r · r,imm · r,m · m,r"
    , note := "r,r all of b/w/l/q · r,imm and r,m at l/q · m,r at b/l/q", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B MOV" }
  , { mnemonic := "add",  shapes := "r,r · r,imm · acc,imm · r,m · m,r · m,imm", note := "all of b/w/l/q · rh", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A ADD" }
  , { mnemonic := "sub",  shapes := "r,r · r,imm · acc,imm · r,m · m,r · m,imm", note := "all of b/w/l/q · rh", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B SUB" }
  , { mnemonic := "and",  shapes := logicShapes, tier := .frame, decode := .xed,
      undefined := ["AF"], sdm := "Vol. 2A AND" }
  , { mnemonic := "or",   shapes := logicShapes, tier := .frame, decode := .xed,
      undefined := ["AF"], sdm := "Vol. 2B OR" }
  , { mnemonic := "xor",  shapes := logicShapes, tier := .frame, decode := .xed,
      undefined := ["AF"], sdm := "Vol. 2D XOR" }
  -- P1 BATCH 3 (`p1/roster.tsv` families `xxxxxx-|-|flags/ctl` and
  -- `0xuxx0-|-|flags/ctl`): the two mnemonics whose destination is the FLAGS.
  -- `m,r` and `m,imm` are real here in a way they are nowhere else in this
  -- table — the memory operand is ADDRESSED and READ, and never written, which
  -- is the claim `cmp_mem_dest_writes_no_memory` anchors and the harness's
  -- seventh planted bug is pointed at.  TEST has no `r,m` form: Intel encodes
  -- one direction only (SDM Vol. 2A, TEST).
  , { mnemonic := "cmp",  shapes := "r,r · r,imm · r,m · m,r · m,imm", note := "all of b/w/l/q · acc,imm · rh · rip-rel (q)", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A CMP" }
  -- P1 BATCH 2 (`p1/roster.tsv` family `xxxxxx-|cf|reg`): the first forms whose
  -- RESULT reads a flag.  Register destination only; the memory-destination
  -- forms are a different family.
  , { mnemonic := "adc",  shapes := carryShapes, tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A ADC" }
  , { mnemonic := "sbb",  shapes := carryShapes, tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B SBB" }
  , { mnemonic := "test", shapes := "r,r · r,imm · m,r · m,imm", note := "all of b/w/l/q · acc,imm · rh", tier := .frame, decode := .xed,
      undefined := ["AF"], sdm := "Vol. 2B TEST" }
  -- P1 BATCH 7: the SHIFT group (roster families 8, 9, 12, 13, 60, 61) — a
  -- memory destination and the `,one` encoding (`D1 /r`, the count in the
  -- opcode) for all three, plus SAR.  `sal` is an ALIAS of `shl` (same opcode
  -- `/4`) and is covered by identity, not by a row.
  , { mnemonic := "shl",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q (sal: alias)",
      tier := .frame, decode := .xed,
      undefined := ["CF (count ≥ width)", "OF (count > 1)", "AF (count ≠ 0)"],
      sdm := "Vol. 2B SAL/SAR/SHL/SHR" }
  , { mnemonic := "shr",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q",
      tier := .frame, decode := .xed,
      undefined := ["CF (count ≥ width)", "OF (count > 1)", "AF (count ≠ 0)"],
      sdm := "Vol. 2B SAL/SAR/SHL/SHR" }
  -- ⭐ SAR's UNDEFINED SET IS SMALLER THAN SHL's AND SHR's BY ONE ENTRY, and
  -- that is the SDM's own wording rather than a simplification: the undefined
  -- clause names "SHL and SHR instructions where the count is greater than or
  -- equal to the size (in bits) of the destination operand".  SAR has no such clause —
  -- shifting right past the width still has an answer, and it is the sign.
  , { mnemonic := "sar",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q",
      tier := .frame, decode := .xed,
      undefined := ["OF (count > 1)", "AF (count ≠ 0)"], sdm := "Vol. 2B SAL/SAR/SHL/SHR" }
  -- P1 BATCH 8: the ROTATE group (roster families 25, 26, 49-52).  Same opcode
  -- block as the shifts, different `/r`, and entirely different flags: a rotate
  -- touches ONLY CF and OF (SDM Vol. 2A), leaving SF/ZF/PF/AF exactly as they
  -- were — which is why AF is absent from these undefined lists and present in
  -- the shifts'.  `rcl`/`rcr` also READ CF, because they rotate through it.
  -- P1 BATCH 9: the BIT-TEST group (roster families 31, 32, 41).  ⚠️ ZF is the
  -- only arithmetic flag that SURVIVES — "the ZF flag is unaffected... the OF,
  -- SF, AF, and PF flags are undefined" — which is the widest undefined set in
  -- this model and the reason all four rows are T-frame despite computing
  -- almost nothing.  `bt` writes no destination, exactly as `cmp` does.
  -- ⭐ The `m,r` shape (memory base with a REGISTER offset) is a signed BIT
  -- STRING index that reaches outside the operand.  D23 declined it rather than
  -- fold it into the modulo rule; D331 models it (one byte at EA + offset SAR 3).
  , { mnemonic := "bt",   shapes := "r,imm · r,r · m,imm · m,r", note := "w/l/q (m,r: bit string, D331)",
      tier := .frame, decode := .xed,
      undefined := ["PF", "AF", "SF", "OF"], sdm := "Vol. 2A BT" }
  , { mnemonic := "bts",  shapes := "r,imm · r,r · m(rmw),imm · m(rmw),r", note := "w/l/q (m,r: bit string, D331)",
      tier := .frame, decode := .xed,
      undefined := ["PF", "AF", "SF", "OF"], sdm := "Vol. 2A BTS" }
  , { mnemonic := "btr",  shapes := "r,imm · r,r · m(rmw),imm · m(rmw),r", note := "w/l/q (m,r: bit string, D331)",
      tier := .frame, decode := .xed,
      undefined := ["PF", "AF", "SF", "OF"], sdm := "Vol. 2A BTR" }
  , { mnemonic := "btc",  shapes := "r,imm · r,r · m(rmw),imm · m(rmw),r", note := "w/l/q (m,r: bit string, D331)",
      tier := .frame, decode := .xed,
      undefined := ["PF", "AF", "SF", "OF"], sdm := "Vol. 2A BTC" }
  , { mnemonic := "rol",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q",
      tier := .frame, decode := .xed,
      undefined := ["OF (count > 1)"], sdm := "Vol. 2B RCL/RCR/ROL/ROR" }
  , { mnemonic := "ror",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q",
      tier := .frame, decode := .xed,
      undefined := ["OF (count > 1)"], sdm := "Vol. 2B RCL/RCR/ROL/ROR" }
  , { mnemonic := "rcl",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q",
      tier := .frame, decode := .xed,
      undefined := ["OF (count > 1)"], sdm := "Vol. 2B RCL/RCR/ROL/ROR" }
  , { mnemonic := "rcr",  shapes := "r · m(rmw)", note := "one/imm8/cl, b/w/l/q",
      tier := .frame, decode := .xed,
      undefined := ["OF (count > 1)"], sdm := "Vol. 2B RCL/RCR/ROL/ROR" }
  , { mnemonic := "lea",  shapes := "r, m", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A LEA" }
  -- P1 BATCH 4 (`p1/roster.tsv` families `-xxxxx-|-|mem` and `-xxxxx-|-|reg`):
  -- INC and DEC at BOTH destinations and all four widths.  The memory forms are
  -- read-modify-writes, and CF is untouched at either destination.
  , { mnemonic := "inc",  shapes := "r · m(rmw)", note := "all of b/w/l/q", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A INC" }
  , { mnemonic := "dec",  shapes := "r · m(rmw)", note := "all of b/w/l/q · rh", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A DEC" }
  -- ⛔ THESE FOUR ROWS CLAIMED SHAPES NO VECTOR HAS, and P1 batch 4's gate is
  -- what found them.  `neg`/`not` said `r/m` with only register vectors;
  -- `push` said `r · m · imm` and `pop` said `r · m` with only `push_r`/`pop_r`.
  -- Each is now narrowed to what is actually executed, and the missing halves
  -- are named as the roster families that will earn them (10 and 11) — the same
  -- correction `and`/`or`/`xor` took in batch 3 and earned back in batch 4.
  , { mnemonic := "neg",  shapes := "r · m(rmw)", note := "all of b/w/l/q", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B NEG" }
  -- ⭐ S1 (desk `PE`): the REGISTER form is vectored at `l` as well as `q` now.  `not_r_d`
  -- (`notl %eax`) is the CRC-32 routine's own form, and until S1 the only `.d` `not` in the
  -- table was at MEMORY (`not_m_l`) — so this row read `r — q` correctly and the register
  -- form's 32-bit case had no differential evidence at all.  The letters are AT&T suffixes,
  -- measured against `neg`'s own `r — b/q` (which is exactly `negb %al` + `negq %rax`).
  , { mnemonic := "not",  shapes := "r — w/l/q · m(rmw)", note := "all of b/w/l/q", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B NOT" }
  , { mnemonic := "push", shapes := "r · m", note := "q/w · imm (q)", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B PUSH" }
  , { mnemonic := "pop",  shapes := "r — q · m(w)", note := "q/w", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2B POP" }
  -- P1 BATCH 5 (`p1/roster.tsv` family `-------|-|flags/ctl`, its BRANCH
  -- subset): every condition at BOTH relative encodings, plus JRCXZ/JECXZ.
  --
  -- ⛔ TWO MORE OVER-CLAIMS DIED HERE, both from P0 and both found by reading
  -- the column rather than by a failure.  `jmp` said `rel32` and its only
  -- relative vector was `eb 09` — a rel8.  `jcc` said "all 16 conditions" and
  -- had vectors for TWO of them, both rel8.  Batch 5 is what makes both true,
  -- and `vectors_cover_every_condition` in Tests/Coverage.lean is what now
  -- holds the second rather than the sentence holding itself.
  , { mnemonic := "jmp",  shapes := "rel8 · rel32 · r/m64", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A JMP" }
  , { mnemonic := "jcc",  shapes := "rel8 · rel32", note := "all 16 conditions, 30 spellings",
      tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A Jcc" }
  -- JRCXZ and JECXZ are ONE instruction with an address-size prefix, and are two
  -- rows because K files them as two mnemonics and the coverage table is read
  -- against K's roster.  ⚠️ NEITHER HAS A rel32 ENCODING — `E3 cb` is rel8 only
  -- (SDM Vol. 2A, JCC) — and the roster claims one for each because K's tree
  -- carries an autogenerated `jecxz_rel32.k`.  Those two roster forms cannot be
  -- assembled at all; see docs/DECISIONS.md D17.
  , { mnemonic := "jrcxz", shapes := "rel8 (no rel32 encoding exists)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A JCC" }
  , { mnemonic := "jecxz", shapes := "rel8 (no rel32 encoding exists)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A JCC" }
  -- P1 BATCH 6: the CONDITION-CODE families (16, 18-22, 28-30, 34-38, 44, 45),
  -- 120 roster forms over TWO `step` cases.  `Cc` keys on the PREDICATE, so
  -- K's 30 `set` and 30 `cmov` spellings are the same sixteen predicates the
  -- branches use; `Cc.setSpellings`/`Cc.cmovSpellings` derive the names and
  -- Tests/Coverage.lean counts them.
  --
  -- ⚠️ `cmovcc` has NO memory destination (`cmovcc r, r/m` only), which is why
  -- its shapes read `r,m` and not `m,r`.  `setcc`'s memory form is a WRITE that
  -- never reads, hence `m8(w)` rather than the `m(rmw)` inc/dec take.
  , { mnemonic := "setcc", shapes := "r8 · rh8 · m8(w)", note := "30 spellings",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SETcc" }
  , { mnemonic := "cmovcc", shapes := "r,r · r,m", note := "w/l/q, 30 spellings",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMOVcc" }
  , { mnemonic := "call", shapes := "rel32 · r/m64", tier := .exact, decode := .xed,
      undefined := [], sdm := "Vol. 2A CALL" }
  -- P1 BATCH 10 (`p1/roster.tsv` family `-------|-|reg`, its NO-FLAG core): the
  -- width-changing and two-destination moves.  ⭐ EVERY ROW BELOW IS T-exact
  -- WITH AN EMPTY UNDEFINED COLUMN, and that is the batch's shape rather than a
  -- coincidence: not one of these instructions writes a flag, so there is no
  -- undefined flag for the comparator to absorb and every disagreement they can
  -- produce is a DATA-path disagreement.  Batch 9 was the opposite extreme —
  -- four undefined flags leaving ZF to carry the whole test.
  , { mnemonic := "movzx", shapes := "r,r · r,m · rh,r", note := "b→w/l/q, w→l/q (5 spellings)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVZX" }
  , { mnemonic := "movsx", shapes := "r,r · r,m · rh,r", note := "b→w/l/q, w→l/q, l→q (6 spellings, movslq = MOVSXD)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSX/MOVSXD" }
  -- The two trios differ in WHERE the sign lands, and each row says which
  -- register it writes, because that is the only thing that distinguishes them.
  , { mnemonic := "cbtw", shapes := "no operands", note := "ax := sext(al)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CBW/CWDE/CDQE" }
  , { mnemonic := "cwtl", shapes := "no operands", note := "eax := sext(ax), zero-extending into rax",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CBW/CWDE/CDQE" }
  , { mnemonic := "cltq", shapes := "no operands", note := "rax := sext(eax)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CBW/CWDE/CDQE" }
  , { mnemonic := "cwtd", shapes := "no operands", note := "dx := sign(ax), rax untouched", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CWD/CDQ/CQO" }
  , { mnemonic := "cltd", shapes := "no operands", note := "edx := sign(eax), zero-extending into rdx",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CWD/CDQ/CQO" }
  , { mnemonic := "cqto", shapes := "no operands", note := "rdx := sign(rax)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CWD/CDQ/CQO" }
  -- ⚠️ `ax,r` AND `r,ax` ARE THE SAME BYTES.  The assembler emits `66 91` for
  -- both `xchg %ax, %cx` and `xchg %cx, %ax`, so the roster's two forms are one
  -- encoding and the differential cannot tell them apart — said here rather
  -- than left for a reader to assume they were separately tested.
  --
  -- ⭐⭐ P2 ITEM 2: THE MEMORY SHAPE IS NO LONGER REFUSED.  This row read
  -- `(m: refused, implicit LOCK)` for eleven batches — D25's decline, because
  -- the implicit LOCK is an atomicity claim the model had no vocabulary for.
  -- `Ea.lock` is that vocabulary; the shape is modelled now, and the atomicity
  -- is RECORDED rather than verified (`TRUSTBASE.md`).  ⚠️ The note stays in the
  -- row because the reader's question has changed rather than gone away: it
  -- used to be "why is this missing" and it is now "what exactly is claimed".
  , { mnemonic := "xchg",
      shapes := "r,r · acc,r · r,acc · ·m(rmw),r", note := "b/w/l/q (m: atomic by LOCK, recorded not verified)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XCHG" }
  , { mnemonic := "bswap", shapes := "r", note := "l/q only (b/w: SDM undefined, refused)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A BSWAP" }
  -- P1 BATCH 11 (roster family 15's loop group, and families 54-59): the three
  -- loop predicates and the five flag-control singles.  ⭐ EVERY ROW IS T-exact
  -- WITH AN EMPTY UNDEFINED COLUMN, as batch 10's were — but for the opposite
  -- reason.  Batch 10 wrote no flag at all; these eight write flags and the
  -- counter with COMPLETE definiteness: the SDM leaves nothing undefined in
  -- either group, so there is again nothing for the comparator to absorb.
  --
  -- ⚠️ NO LOOP FORM HAS A rel32 ENCODING — `E0`/`E1`/`E2 cb` is rel8 only (SDM
  -- Vol. 2A, LOOP) — the same gap `jrcxz` has, and the roster's `label` shapes
  -- are the assembler's name for the same rel8 byte, not a second encoding.
  , { mnemonic := "loop", shapes := "rel8 (no rel32 encoding exists) · addr32 → ecx counter",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LOOP/LOOPcc" }
  , { mnemonic := "loope", shapes := "rel8", note := "2 spellings (loope, loopz)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A LOOP/LOOPcc" }
  , { mnemonic := "loopne", shapes := "rel8", note := "2 spellings (loopne, loopnz)", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A LOOP/LOOPcc" }
  -- Each of these five names the ONE flag it writes, because that is the whole
  -- instruction and the coverage table should say so.
  , { mnemonic := "clc", shapes := "no operands", note := "cf := 0", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CLC" }
  , { mnemonic := "stc", shapes := "no operands", note := "cf := 1", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B STC" }
  , { mnemonic := "cmc", shapes := "no operands", note := "cf := ¬cf", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CMC" }
  , { mnemonic := "cld", shapes := "no operands", note := "df := 0", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CLD" }
  , { mnemonic := "std", shapes := "no operands", note := "df := 1", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B STD" }
  -- P1 BATCH 12: the near-free four of roster family 7.  None writes a flag and
  -- none draws an oracle bit, so all four are `T-exact` with no undefined
  -- column — the batch's difficulty was never in the flags.
  , { mnemonic := "nop", shapes := "no operands (0x90) · r · m", note := "all inert",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B NOP" }
  -- V8a (D347): ENDBR64 is a NOP when CET indirect branch tracking is not enabled; this model carries no CET
  -- state, so it is `T-exact` with no undefined column, like `nop`.
  , { mnemonic := "endbr64", shapes := "no operands (F3 0F 1E FA)", note := "inert on this model's state (no CET state)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ENDBR64 p. 3-288" }
  -- ⭐ `ud2` IS `T-exact` AND NOT `T-absent`, AND THE DISTINCTION IS THE POINT.
  -- `T-absent` means the model REFUSED to give a form a meaning.  `ud2` has a
  -- meaning and the model computes it: the meaning is #UD.  Filing a fully
  -- modelled instruction under the tier reserved for gaps would understate the
  -- coverage AND corrupt the one column a reader consults to find them — which
  -- is why the refusal carries `MsErr.byDesign` rather than `.unimplemented`.
  , { mnemonic := "ud2", shapes := "no operands", note := "#UD by definition",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UD2" }
  -- T0 of system mode (D635): `T-exact` for `ud2`'s reason. INT3's meaning is #BP, a trap (RIP past it); UD1's is #UD, a
  -- fault (RIP at it). The differential sees only that each stops; the RIP is silicon's to referee (D635 P2).
  , { mnemonic := "int3", shapes := "no operands (CC)", note := "#BP, a trap: RIP past it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A INT n/INTO/INT3/INT1" }
  , { mnemonic := "ud1", shapes := "r, m (0F B9 /r; the operand is never read)", note := "#UD by definition",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UD" }
  -- T1 of system mode (D636). At CPL 0 the referee is x86isa, which answers these four as ring 0 does; at CPL 3 it is silicon
  -- (`hwprobe/t1_probe.c`). CPL 3 with IOPL 3 has no referee: the manual and pins alone.
  , { mnemonic := "pushfq", shapes := "no operands (9C)", note := "pushes the image: bit 1, the seven flags, IF, IOPL, NT, ID; TF, AC, VIF, VIP read 0",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUSHF/PUSHFD/PUSHFQ" }
  , { mnemonic := "popfq", shapes := "no operands (9D)", note := "the seven flags, NT and ID; IF if CPL ≤ IOPL; IOPL at CPL 0; a value that sets TF or AC is refused",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POPF/POPFD/POPFQ" }
  , { mnemonic := "cli", shapes := "no operands (FA)", note := "IF := 0 if CPL ≤ IOPL, else #GP(0), a fault: RIP stays and nothing changes",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CLI" }
  , { mnemonic := "sti", shapes := "no operands (FB)", note := "IF := 1 if CPL ≤ IOPL, else #GP(0), a fault: RIP stays and nothing changes",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B STI" }
  -- T2 of system mode (D637): draws from outside the state. `DEST` is what is drawn; the frame around it is exact.
  , { mnemonic := "rdtsc", shapes := "no operands (0F 31)", note := "EAX and EDX are draws, their upper halves 0; no order between two readings",
      tier := .frame, decode := .xed, undefined := ["DEST (EAX, EDX: the clock)"], sdm := "Vol. 2B RDTSC" }
  , { mnemonic := "cpuid", shapes := "no operands (0F A2)", note := "EAX, EBX, ECX, EDX are draws at every leaf, their upper halves 0; two readings of one leaf may differ",
      tier := .frame, decode := .xed, undefined := ["DEST (EAX, EBX, ECX, EDX: the processor's identity)"], sdm := "Vol. 2A CPUID" }
  , { mnemonic := "rdrand", shapes := "r (0F C7 /6)", note := "w/l/q · CF is a draw, and the destination a draw if CF is 1 and 0 if not; OF, SF, ZF, AF, PF := 0 · x86isa writes RSI whatever the operand is (D637 §5)",
      tier := .frame, decode := .xed, undefined := ["CF (the source was ready)", "DEST (the value)"], sdm := "Vol. 2B RDRAND" }
  , { mnemonic := "retq", shapes := "no operands", note := "near return, pops rip",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B RET" }
  , { mnemonic := "leaveq", shapes := "no operands", note := "rsp := rbp; pop rbp",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LEAVE" }
  -- P1 BATCH 13: the flagless shifts and the byte-swapping move.  All four are
  -- `T-exact` with an EMPTY undefined column, and for these three that column is
  -- the whole instruction: `shl`/`shr`/`sar` draw three oracle bits at every
  -- non-zero count, and their `x`-suffixed cousins compute the same result and
  -- draw none, because "Flags Affected: None".
  --
  -- ⚠️ THE SHAPES ARE WRITTEN DESTINATION-FIRST like every other row, so `r,r,r`
  -- is `dst, src, count` and `r,m,r` has the memory operand as the SOURCE.
  -- Neither is a memory-destination claim and `claimsMemDest` must not read one:
  -- these forms cannot write memory at all.
  , { mnemonic := "sarx", shapes := "r,r,r · r,m,r", note := "l/q only", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B SARX/SHLX/SHRX" }
  , { mnemonic := "shlx", shapes := "r,r,r · r,m,r", note := "l/q only", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B SARX/SHLX/SHRX" }
  , { mnemonic := "shrx", shapes := "r,r,r · r,m,r", note := "l/q only", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B SARX/SHLX/SHRX" }
  -- ⭐ `movbe` IS THE BATCH'S MEMORY-DESTINATION CLAIM, spelled `m(w)` — a WRITE
  -- that never reads its destination, the same kind of write `setcc` makes, and
  -- the notation's rule (`m`, an optional width, a parenthesised kind) is what
  -- `claimsMemDest` reads.  `isMemDestVector` gains its `.movbe` case in the
  -- same commit; D32 is what that pairing costs when it is not done.
  , { mnemonic := "movbe", shapes := "r,m · m(w),r", note := "w/l/q", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B MOVBE" }
  -- P1 BATCH 14 (`p1/roster.tsv` families 33, 39, 42, 46): the BIT-COUNTING
  -- group.  One operand shape — `r,r · r,m`, destination always a register —
  -- and six different answers about what the flags mean.
  --
  -- ⭐ THE `undefined` COLUMN IS NOW GATED, and this batch is why.  Until now it
  -- was checked only against the TIER (`frame_tier_iff_undefined_bits`: frame
  -- iff non-empty), so a row naming the wrong flags, or too few, read exactly
  -- like a right one.  `undefinedColumnTokens` in `Main.lean`, driven by that
  -- file's `undefined-column` mode and run by CI's build job, compares its
  -- flag TOKENS against the set the model actually draws over every emitted
  -- case.  ⚠️ This citation read `undefined_column_matches_the_model` until P1
  -- batch 16 — a name nothing in the repository ever carried, though the check
  -- itself is real.  See docs/DECISIONS.md D39 and D48.  ⛔ "run inside the CI
  -- selftest" was TRUE until D92 sharded that selftest (09/04) into arms-only
  -- shards, and FALSE from then until D226 put the mode in the build job.
  --
  -- ⛔ D346: `bsf`/`bsr` NO LONGER CARRY `DEST (src=0)`.  From batch 14 to D346 their
  -- undefined region included the destination register at a zero source (D40, on the
  -- SDM's older wording); SDM 093US, AMD and x86isa leave it UNMODIFIED and the model now
  -- writes nothing there.  The five flags stay undefined: AMD and x86isa draw them.
  , { mnemonic := "popcnt", shapes := "r,r · r,m", note := "w/l/q", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B POPCNT" }
  , { mnemonic := "lzcnt", shapes := "r,r · r,m", note := "w/l/q", tier := .frame,
      decode := .xed, undefined := ["PF", "AF", "SF", "OF"],
      sdm := "Vol. 2A LZCNT" }
  , { mnemonic := "tzcnt", shapes := "r,r · r,m", note := "w/l/q", tier := .frame,
      decode := .xed, undefined := ["PF", "AF", "SF", "OF"],
      sdm := "Vol. 2B TZCNT" }
  , { mnemonic := "bsf", shapes := "r,r · r,m", note := "w/l/q", tier := .frame,
      decode := .xed, undefined := ["CF", "PF", "AF", "SF", "OF"],
      sdm := "Vol. 2A BSF" }
  , { mnemonic := "bsr", shapes := "r,r · r,m", note := "w/l/q", tier := .frame,
      decode := .xed, undefined := ["CF", "PF", "AF", "SF", "OF"],
      sdm := "Vol. 2A BSR" }
  , { mnemonic := "blsi", shapes := "r,r · r,m", note := "l/q only", tier := .frame,
      decode := .xed, undefined := ["PF", "AF"], sdm := "Vol. 2A BLSI" }
  -- P1 BATCH 15: the string group.  ⭐ EVERY ROW IS `T-exact` AND EVERY
  -- `undefined` LIST IS EMPTY — the first whole group since batch 12 that draws
  -- nothing from the oracle.  MOVS/STOS/LODS write no flags at all; CMPS and
  -- SCAS write all six and the SDM leaves none of them undefined.
  --
  -- ⚠️ THE SHAPES ARE WRITTEN IN THE COLUMN'S OWN DESTINATION-FIRST NOTATION
  -- (`m(w)`, `m,m`) RATHER THAN AS THE PROSE THEY STARTED AS.  The first
  -- draft of these rows read `implicit [rdi] ← [rsi]`, which is clearer to a
  -- human and INVISIBLE to `claimsMemDest` — so `movs` and `stos`, which write
  -- memory, would have sat in the table not claiming a memory destination, and
  -- the only gate on that column checks claims AGAINST vectors, never vectors
  -- against claims.  The row would have under-claimed and every gate stayed
  -- green.  ⇒ `mem_dest_vectors_are_claimed` (the reverse direction) was added
  -- with this batch; see `Tests/Coverage.lean`.
  --
  -- ⚠️ `cmps` AND `scas` CLAIM A MEMORY DESTINATION AND WRITE NOTHING, which is
  -- the `cmp`/`test` precedent exactly: their destination operand is `[rdi]`,
  -- it is ADDRESSED and not written, and the gate's own wording already admits
  -- that case.  `lods` is the only one of the five whose destination is a
  -- register, and it is the only one that does not claim.
  --
  -- ⚠️ The roster files each of these under TWO rows — a bare form (`movs`) and
  -- an explicit-operand form (`movs m,m`) — which are THE SAME OPCODE BYTES
  -- with the same meaning, differing only in whether the assembler was told the
  -- operands it already knows.  One row here covers both, and `docs/COVERAGE.md`
  -- says so where the count is derived.
  , { mnemonic := "movs", shapes := "m(w),m", note := "b/w/l/q · implicit rdi ← rsi", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B MOVS" }
  , { mnemonic := "stos", shapes := "m(w),acc", note := "b/w/l/q · implicit rdi ← rAX", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B STOS" }
  , { mnemonic := "lods", shapes := "acc,m", note := "b/w/l/q · implicit rAX ← rsi", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A LODS" }
  , { mnemonic := "cmps", shapes := "m,m", note := "b/w/l/q · implicit rdi vs rsi", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2A CMPS" }
  , { mnemonic := "scas", shapes := "m,acc", note := "b/w/l/q · implicit rdi vs rAX", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B SCAS" }
  -- P1 BATCH 16: the repeat prefixes.  THREE ROWS FOR ELEVEN ROSTER ROWS —
  -- `repz`/`repnz` are spellings (`repSpellings`), and each prefix covers the
  -- two or three string ops the roster files under it.
  --
  -- ⚠️ THE SHAPES COLUMN NAMES THE COUNT AND THE EXIT, because those are the
  -- only things the prefix adds and a row that repeated batch 15's operand
  -- shapes alone would describe a form indistinguishable from the unprefixed
  -- one.  ⛔ `rep` claims a memory destination and MUST: `rep movs` and
  -- `rep stos` write `[rdi]`, so an under-claim here is exactly what
  -- `mem_dest_vectors_are_claimed` was added in batch 15 to catch.
  , { mnemonic := "rep", shapes := "m(w),m · m(w),acc · acc,m", note := "b/w/l/q · rcx-counted, exits on rcx=0 only", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B REP" }
  , { mnemonic := "repe", shapes := "m,m · m,acc", note := "b/w/l/q · rcx-counted, exits on rcx=0 or zf=0", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B REPE/REPZ" }
  , { mnemonic := "repne", shapes := "m,m · m,acc", note := "b/w/l/q · rcx-counted, exits on rcx=0 or zf=1", tier := .exact,
      decode := .xed, undefined := [], sdm := "Vol. 2B REPNE/REPNZ" }
  -- ⭐ P1 BATCH 17 — the multiply-divide group.  Four rows, two constructors,
  -- and the first two rows in this table whose forms REFUSE on their operands.
  --
  -- ⚠️ THE SHAPES COLUMN NAMES THE WIDTHS PER SHAPE, because they differ: the
  -- one-operand forms exist at all four widths and their memory vectors are at
  -- `.b` and `.q`; `imul`'s two- and three-operand forms have no 8-bit encoding
  -- at all.  Writing "b/w/l/q" once across the row would have been an
  -- UNDER-check in one place and an OVER-claim in another, which is the pair
  -- `mem_dest_claims_are_backed` and `mem_dest_vectors_are_claimed` exist to
  -- keep apart.
  --
  -- ⚠️ `div` AND `idiv` NAME ALL SIX ARITHMETIC FLAGS and commit to none — the
  -- first rows here to do so.  The `undefined` column is checked in both
  -- directions against what the model DRAWS, so this is a measurement and not a
  -- transcription of the SDM sentence.
  , { mnemonic := "mul", shapes := "r", note := "b/w/l/q · m — b/q · dest RDX:RAX (AH:AL at b)",
      tier := .frame, decode := .xed,
      undefined := ["SF", "ZF", "AF", "PF"], sdm := "Vol. 2B MUL" }
  , { mnemonic := "imul", shapes := "r · m", note := "1-operand, dest RDX:RAX (AH:AL at b) · m — b/q · r,r · r,m · r,r,imm · r,m,imm — w/l/q", tier := .frame, decode := .xed,
      undefined := ["SF", "ZF", "AF", "PF"], sdm := "Vol. 2A IMUL" }
  , { mnemonic := "div", shapes := "r", note := "b/w/l/q · m — b/w/l/q · #DE on a zero divisor or a quotient too wide", tier := .frame, decode := .xed,
      undefined := ["CF", "PF", "AF", "ZF", "SF", "OF"], sdm := "Vol. 2A DIV" }
  , { mnemonic := "idiv", shapes := "r", note := "b/w/l/q · m — b/l/q · #DE on a zero divisor or a quotient out of signed range", tier := .frame, decode := .xed,
      undefined := ["CF", "PF", "AF", "ZF", "SF", "OF"], sdm := "Vol. 2A IDIV" }
  -- P1 BATCH 18 (roster families 10, 14, 24 and 40): the compare-exchange pair
  -- and the double-precision shifts.  ⭐ THE TWO HALVES SIT AT OPPOSITE ENDS OF
  -- THE TIER COLUMN and the batch is worth reading as that contrast: `cmpxchg`
  -- and `xadd` are `T-exact` with an EMPTY undefined list — every architected
  -- bit of both destinations and all six flags is computed — while `shld` and
  -- `shrd` draw all six flags AND the destination in one branch.
  --
  -- ⚠️ `cmpxchg`'s SHAPES SAY `dest ≠ acc` BECAUSE THE ACCUMULATOR IS NOT AN
  -- OPERAND.  A vector whose destination is RAX compares the accumulator with
  -- itself and can never reach the branch that writes it; the note is in the
  -- published table because a reader of "r,r — b/w/l/q" would have no way to
  -- know that one of those `r`s is unavailable.
  , { mnemonic := "cmpxchg", shapes := "r(rmw),r · m(rmw),r", note := "b/w/l/q (dest ≠ acc; no write on the unequal branch, D53)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPXCHG" }
  , { mnemonic := "xadd", shapes := "r(rmw),r · m(rmw),r", note := "b/w/l/q (writes both operands)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XADD" }
  -- ⛔ THE `w` REFUSAL IS IN THE SHAPES COLUMN AND IS NOT A GAP.  At a 16-bit
  -- operand a masked count can reach 31, and above 16 the SDM leaves the RESULT
  -- undefined.  With a register destination this model answers, from the
  -- undefined-bit oracle, and declares the register (`DEST` below).  With a
  -- MEMORY destination it refuses, because an oracle bit in memory is the one
  -- thing `X86.undefinedLeaked` has no declaration channel for.  D52.
  , { mnemonic := "shld",
      shapes := "r(rmw),r,imm8/cl · m(rmw),r,imm8/cl", note := "w/l/q (m at w with cl: refused)",
      tier := .frame, decode := .xed,
      undefined := ["CF (count > size)", "PF (count > size)", "AF (count ≠ 0)",
                    "ZF (count > size)", "SF (count > size)", "OF (count > 1)",
                    "DEST (count > size)"],
      sdm := "Vol. 2B SHLD" }
  , { mnemonic := "shrd",
      shapes := "r(rmw),r,imm8/cl · m(rmw),r,imm8/cl", note := "w/l/q (m at w with cl: refused)",
      tier := .frame, decode := .xed,
      undefined := ["CF (count > size)", "PF (count > size)", "AF (count ≠ 0)",
                    "ZF (count > size)", "SF (count > size)", "OF (count > 1)",
                    "DEST (count > size)"],
      sdm := "Vol. 2B SHRD" }
  -- P1 BATCH 21 (roster family 56): the eight-byte compare-exchange, and the
  -- last row of the roster this model can claim.
  --
  -- ⚠️ THE SHAPES COLUMN SAYS `m(rmw)` AND NAMES NO REGISTER OPERAND, because
  -- this instruction HAS none: `EDX:EAX`, `ECX:EBX` and the memory operand are
  -- fixed by the opcode, and a reader of a bare `m` would have no way to know
  -- that four registers are read and two are written.  It also says the
  -- registers are 32-BIT VIEWS, which is the fact a reader is most likely to get
  -- wrong on a form whose memory operand is 64 bits wide.
  --
  -- ⭐ `T-exact` WITH AN EMPTY UNDEFINED LIST, and unlike `cmpxchg` beside it
  -- the flags are NOT the comparison's: ZF alone moves, measured against the
  -- oracle over all 82 pre-states with `cmpxchg` as the control in the same run.
  , { mnemonic := "cmpxchg8b",
      shapes := "m(rmw)", note := "q only (EDX:EAX vs [m]; ECX:EBX stored on equal; 32-bit register views; ZF is the only flag)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPXCHG8B/CMPXCHG16B" }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 2.  Every row here is `T-exact` and carries NO
  -- undefined flags, and that is not an oversight: a packed integer operation
  -- writes no flag at all (SDM Vol. 2B, "Flags Affected: None" on each entry),
  -- so there is nothing for the undefined-bit oracle to supply.  The empty
  -- `undefined` list is a claim the differential run tests on every case.
  , { mnemonic := "movdqa",
      shapes := "x,x · x,m · m,x", note := "memory operands must be 16-byte aligned, else #GP(0); proved, not vectored (D91)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQA" }
  , { mnemonic := "movdqu",
      shapes := "x,x · x,m · m,x", note := "no alignment requirement at any operand",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQU" }
  , { mnemonic := "paddb",
      shapes := "x,x · x,m", note := "16 lanes of 8 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "paddw",
      shapes := "x,x · x,m", note := "8 lanes of 16 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "paddd",
      shapes := "x,x · x,m", note := "4 lanes of 32 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "paddq",
      shapes := "x,x · x,m", note := "2 lanes of 64 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "psubb",
      shapes := "x,x · x,m", note := "16 lanes of 8 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "psubw",
      shapes := "x,x · x,m", note := "8 lanes of 16 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "psubd",
      shapes := "x,x · x,m", note := "4 lanes of 32 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "psubq",
      shapes := "x,x · x,m", note := "2 lanes of 64 bits, no flag written",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "pxor",
      shapes := "x,x · x,m", note := "bitwise over all 128 bits; m must be 16-byte aligned, else #GP(0) — differentially VALIDATED against x86isa here (D110, D112; the first group checked by run, later joined by six FP forms in D478)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" }
  , { mnemonic := "pand",
      shapes := "x,x · x,m", note := "bitwise over all 128 bits; m must be 16-byte aligned, else #GP(0) — differentially VALIDATED against x86isa here (D110, D112; the first group checked by run, later joined by six FP forms in D478)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" }
  , { mnemonic := "por",
      shapes := "x,x · x,m", note := "bitwise over all 128 bits; m must be 16-byte aligned, else #GP(0) — differentially VALIDATED against x86isa here (D110, D112; the first group checked by run, later joined by six FP forms in D478)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POR" }
  , { mnemonic := "movd",
      shapes := "r,x · x,m (upper ZEROED) · m,x · r,mm · mm,r · m,mm · mm,m", note := "out of XMM at 32 bits; the x,r direction is proved, not vectored (D93); x,m and m,x vectored (D356), and x,m is declared where x86isa merges (D93 through memory); MMX forms D402",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVD/MOVQ" }
  , { mnemonic := "movq",
      shapes := "r,x · x,x · x,m (upper ZEROED) · m,x · r,mm · mm,r · mm,mm · m,mm · mm,m", note := "out of XMM at 64 bits; x,x and x,m zero the upper quadword; the x,r direction is proved, not vectored (D93); x,m and m,x vectored (D356); MMX forms D402",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVD/MOVQ" }
  , { mnemonic := "punpcklbw",
      shapes := "x,x · x,m", note := "interleaves the low 8-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpcklwd",
      shapes := "x,x · x,m", note := "interleaves the low 16-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpckldq",
      shapes := "x,x · x,m", note := "interleaves the low 32-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpcklqdq",
      shapes := "x,x · x,m", note := "interleaves the low 64-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpckhbw",
      shapes := "x,x · x,m", note := "interleaves the high 8-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  , { mnemonic := "punpckhwd",
      shapes := "x,x · x,m", note := "interleaves the high 16-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  , { mnemonic := "punpckhdq",
      shapes := "x,x · x,m", note := "interleaves the high 32-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  , { mnemonic := "punpckhqdq",
      shapes := "x,x · x,m", note := "interleaves the high 64-bit lanes, destination first",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 11 — THE MOVE FAMILY COMPLETED.
  --
  -- `movaps`/`movups` carry the SAME shapes and the SAME alignment rule as
  -- `movdqa`/`movdqu`; they are separate rows because they are separate OPCODES
  -- and a disassembler prints them by name.  The single-precision spelling
  -- changes no architectural state, and saying so is `VMovKind`'s job.
  , { mnemonic := "movaps",
      shapes := "x,x · x,m · m,x", note := "aligned, else #GP(0); D91",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVAPS" }
  , { mnemonic := "movups",
      shapes := "x,x · x,m · m,x", note := "no alignment rule",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVUPS" }
  -- ⭐⭐ P2 BATCH 35 — THE `pd` SPELLINGS, and the `66` is a MANDATORY PREFIX.
  -- `0f 28` with no prefix is `movaps`; with `66` it is `movapd`.  The prefix
  -- selects the MNEMONIC and changes nothing this model can observe: both move
  -- all 128 bits and both fault on a misaligned memory operand.  So these stand
  -- to `movaps`/`movups` exactly as `movdqa`/`movdqu` do, and they are held
  -- apart by `check_encodings.py` comparing BYTES rather than by any vector.
  , { mnemonic := "movapd",
      shapes := "x,x · x,m · m,x", note := "aligned, else #GP(0); the 66 spelling of movaps",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVAPD" }
  , { mnemonic := "movupd",
      shapes := "x,x · x,m · m,x", note := "no alignment rule; the 66 spelling of movups",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVUPD" }
  -- ⛔ AND THE TWO WHOSE DESTINATION RULE DEPENDS ON WHERE THE SOURCE LIVES.
  -- The shapes string says both halves, because a reader who saw only "x,x ·
  -- x,m · m,x" would have no way to know that the first two do DIFFERENT things
  -- to the same bits.
  , { mnemonic := "movss",
      shapes := "x,x (32b, upper MERGED) · x,m (upper ZEROED) · m,x",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSS" }
  , { mnemonic := "movsd",
      shapes := "x,x (64b, upper MERGED) · x,m (upper ZEROED) · m,x",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSD" }
  -- ⭐⭐ P2 BATCH 20 — the only move here whose memory operand is 64 bits and
  -- whose register operand is HALF written.  No `x,x` shape: MOVHPS has no
  -- register-to-register encoding at all.
  , { mnemonic := "movhps",
      shapes := "x,m · m,x",
      note := "the HIGH quadword only; the low half is PRESERVED, not zeroed; 8-byte operand, so no alignment rule (measured, D119)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHPS" }
  -- ⭐⭐ P2 BATCH 36 — THE REST OF THE HALF-MOVES.  `movhps` above was one of
  -- seven forms sharing two opcodes; the `mod` field selects which.  Six rows,
  -- because the roster counts what a disassembler PRINTS.
  , { mnemonic := "movhpd",
      shapes := "x,m · m,x",
      note := "movhps with a 66 prefix; the HIGH quadword, low half PRESERVED — bit-identical to movhps on K, a spelling the encoding gate holds apart",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHPD" }
  , { mnemonic := "movlps",
      shapes := "x,m · m,x",
      note := "the LOW quadword; the high half is PRESERVED, not zeroed; 8-byte operand, so no alignment rule",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLPS" }
  , { mnemonic := "movlpd",
      shapes := "x,m · m,x",
      note := "movlps with a 66 prefix; bit-identical to it on K",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLPD" }
  , { mnemonic := "movhlps",
      shapes := "x,x",
      note := "0f 12 at mod=11, where the SAME opcode at memory is movlps; dst LOW <- src HIGH, dst high PRESERVED",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHLPS" }
  , { mnemonic := "movlhps",
      shapes := "x,x",
      note := "0f 16 at mod=11, where the SAME opcode at memory is movhps; dst HIGH <- src LOW, dst low PRESERVED",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLHPS" }
  , { mnemonic := "movddup",
      shapes := "x,x · x,m",
      note := "the only form of the group that PRESERVES NOTHING: both halves receive the source's low quadword",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDDUP" }
  -- ⭐⭐ P2 BATCH 22 — PREFETCHh.  TWO rows, ONE semantics: the `/reg` field
  -- picks the locality hint, the hint is architecturally invisible, and the
  -- roster counts what a disassembler PRINTS.  ⚠️ `m` here is neither read nor
  -- written — it is NAMED.  The shapes column must not spell it `m(`, which is
  -- the notation for a written destination.
  , { mnemonic := "prefetchnta",
      shapes := "m",
      note := "a hint: no state, no fault; D121",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PREFETCHh" }
  , { mnemonic := "prefetcht0",
      shapes := "m", note := "as prefetchnta",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PREFETCHh" }
  -- ⭐⭐ P2 BATCH 37 — the `ps`/`pd` unpack spellings.  FOUR rows and not four
  -- notes about one row: the roster counts what a disassembler PRINTS, and these
  -- are four names at four opcodes.  The semantics is the sibling's, exactly.
  , { mnemonic := "unpcklps",
      shapes := "x,x · x,m", note := "punpckldq's lanes at 0f 14; identity proved, not vectored; D169",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKLPS" }
  , { mnemonic := "unpckhps",
      shapes := "x,x · x,m", note := "punpckhdq's lanes at 0f 15; identity proved, not vectored; D169",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKHPS" }
  , { mnemonic := "unpcklpd",
      shapes := "x,x · x,m", note := "punpcklqdq's lanes at 66 0f 14; identity proved, not vectored; D169",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKLPD" }
  , { mnemonic := "unpckhpd",
      shapes := "x,x · x,m", note := "punpckhqdq's lanes at 66 0f 15; identity proved, not vectored; D169",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKHPD" }
  -- ⭐⭐ P2 BATCH 23 — PMOVMSKB.  ONE row: the r32 and r64 spellings share an
  -- encoding (both assemble to 660fd7c1), so a disassembler prints one name.
  , { mnemonic := "pmovmskb",
      shapes := "r,x",
      note := "bit i is the sign bit of byte i; bits above 15 zero; D122",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVMSKB" }
  -- ⭐⭐⭐ P2 BATCH 32 — THE FP COMPARES (D140), sub-group A of the soft-float
  -- commission.  FOUR rows, not two: `comis` and `ucomis` are different opcodes
  -- and different mnemonics, and a disassembler prints all four.
  -- ⚠️ THE NOTE SAYS WHERE THE TWO DIFFER: only in which NaN raises MXCSR.IE,
  -- which the record has carried since sub-group B0 (D266).  Every exception is
  -- masked in every pre-state, and x86isa runs COMIS as UCOMIS, so the ucomis
  -- rows are the differential's and the comis QNaN rows are the kernel's.
  , { mnemonic := "comiss",
      shapes := "x,x · x,m", note := "x,m since D357; EFLAGS; MXCSR IE on any NaN, DE; binary32; D140, D266",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A COMISS" }
  , { mnemonic := "comisd",
      shapes := "x,x · x,m", note := "x,m since D357; EFLAGS; MXCSR IE on any NaN, DE; binary64; D140, D266",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A COMISD" }
  , { mnemonic := "ucomiss",
      shapes := "x,x · x,m", note := "x,m since D357; as comiss, but IE on an SNaN only; D140, D266",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UCOMISS" }
  , { mnemonic := "ucomisd",
      shapes := "x,x · x,m", note := "x,m since D357; as comisd, but IE on an SNaN only; D140, D266",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UCOMISD" }
  -- ⭐⭐⭐ P2 BATCH 38 — MIN / MAX (D253), sub-group A of the soft-float commission.
  -- SIX rows.  ⚠️ THE NOTE NAMES THE ASYMMETRY, because it is the rule: a NaN or
  -- two zeros return the SOURCE.  The exceptions the SDM lists (invalid on any
  -- NaN, denormal) are MXCSR's sticky flags, recorded since B0 (D266), masked.
  , { mnemonic := "minss",
      shapes := "x,x · x,m", note := "low binary32 lane; NaN or ±0 pair -> source; upper kept; D253",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINSS" }
  , { mnemonic := "minsd",
      shapes := "x,x · x,m", note := "low binary64 lane; NaN or ±0 pair -> source; upper kept; D253",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINSD" }
  , { mnemonic := "maxss",
      shapes := "x,x · x,m", note := "as minss with the order reversed; D253",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXSS" }
  , { mnemonic := "maxsd",
      shapes := "x,x · x,m", note := "as minsd with the order reversed; D253",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXSD" }
  , { mnemonic := "minps",
      shapes := "x,x · x,m", note := "four binary32 lanes, each as minss; m128 16-byte aligned; D253",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPS" }
  , { mnemonic := "maxps",
      shapes := "x,x · x,m", note := "four binary32 lanes, each as maxss; m128 16-byte aligned; D253",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPS" }
  -- ⭐⭐⭐ P2 BATCH 39 — THE EXACT WIDENINGS (D258), the rest of sub-group A.
  -- TWO rows.  Neither reads MXCSR.RC.  `cvtss2sd` raises IE on an SNaN and DE,
  -- and `cvtsi2sdl` raises nothing -- exact, at that pairing ALONE; the flags are
  -- recorded since B0 (D266).  B4's other three pairings round and raise PE.
  , { mnemonic := "cvtss2sd",
      shapes := "x,x · x,m", note := "low binary32 -> low binary64, exact; SNaN quieted; denormal normalised; upper kept; D258",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSS2SD" }
  , { mnemonic := "cvtsi2sdl",
      shapes := "x,r · x,m", note := "signed int32 -> low binary64, exact; upper kept; D258. The other three pairings are the three rows below, spelled by vectors since B4 (D276)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SD" }
  -- ⭐⭐⭐ B4 (D276) — THE THREE PAIRINGS THE FOLD MADE STATABLE AND DID NOT CLAIM.
  -- ⚠️ The row above used to end "they are not yet spelled by a vector, so they are
  -- not claimed here". That sentence was TRUE when the fold landed and these three
  -- rows are what retires it -- six vectors, three pairings x {reg, mem}.
  -- ⛔ ALL THREE ROUND under MXCSR.RC and raise PE, where `cvtsi2sdl` alone is
  -- exact: an int64 needs 64 significand bits that binary64 has not got, and a
  -- binary32 destination holds 24. `.exact` is the MODEL's fidelity, not the
  -- arithmetic's.
  , { mnemonic := "cvtsi2sdq",
      shapes := "x,r · x,m", note := "signed int64 -> low binary64, rounded under MXCSR.RC (PE); upper kept; D276",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SD" }
  , { mnemonic := "cvtsi2ssl",
      shapes := "x,r · x,m", note := "signed int32 -> low binary32, rounded under MXCSR.RC (PE); bits above the 32-bit lane kept; D276",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SS" }
  , { mnemonic := "cvtsi2ssq",
      shapes := "x,r · x,m", note := "signed int64 -> low binary32, rounded under MXCSR.RC (PE); bits above the 32-bit lane kept; D276",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SS" }
  -- ⭐⭐⭐ P2 BATCH 40 — SUB-GROUP A′, THE TRUNCATIONS (D261).  TWO rows, each at
  -- both destination widths.  The rounding is fixed by the opcode, so neither
  -- reads MXCSR.RC; IE and PE are recorded since B0 (D266).
  , { mnemonic := "cvttsd2si",
      shapes := "r,x · r,m", note := "low binary64 truncated toward zero -> int32/int64 (REX.W); NaN, inf, out of range -> indefinite; D261",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTSD2SI" }
  , { mnemonic := "cvttss2si",
      shapes := "r,x · r,m", note := "low binary32 truncated toward zero -> int32/int64 (REX.W); NaN, inf, out of range -> indefinite; D261",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTSS2SI" }
  -- ⭐⭐⭐ SUB-GROUP B1 — MULSS / MULSD (D268), the first rows that ROUND under
  -- MXCSR.RC.  TWO rows.  OE, UE (tininess after rounding), PE, IE and DE are the
  -- sticky flags, masked; ∞ × 0 gives the indefinite with its sign bit SET.
  , { mnemonic := "mulss",
      shapes := "x,x · x,m", note := "low binary32 lane, rounded under MXCSR.RC; NaN: first source; inf*0 -> indefinite; upper kept; D268",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULSS" }
  , { mnemonic := "mulsd",
      shapes := "x,x · x,m", note := "low binary64 lane, rounded under MXCSR.RC; NaN: first source; inf*0 -> indefinite; upper kept; D268",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULSD" }
  -- ⭐⭐⭐ SUB-GROUP B2 — ADDS?/SUBS?/DIVS? (D271), through B1's constructor since the fold
  -- (D270).  SIX rows.  An exact zero sum is +0, and -0 under round-down; x/0 is ∞ and ZE, and a
  -- denormal dividend over zero raises ZE and NOT DE (ZE-BEFORE-DE, D269); ∞ - ∞, 0/0 and ∞/∞
  -- give the indefinite with its sign bit SET.  A tiny sum is exact, so add and sub never raise UE.
  , { mnemonic := "addss",
      shapes := "x,x · x,m", note := "low binary32 lane x+y, rounded under MXCSR.RC; NaN: first source; invalid -> indefinite; upper kept; D271",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSS" }
  , { mnemonic := "addsd",
      shapes := "x,x · x,m", note := "low binary64 lane x+y, rounded under MXCSR.RC; NaN: first source; invalid -> indefinite; upper kept; D271",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSD" }
  , { mnemonic := "subss",
      shapes := "x,x · x,m", note := "low binary32 lane x-y, rounded under MXCSR.RC; NaN: first source; invalid -> indefinite; upper kept; D271",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBSS" }
  , { mnemonic := "subsd",
      shapes := "x,x · x,m", note := "low binary64 lane x-y, rounded under MXCSR.RC; NaN: first source; invalid -> indefinite; upper kept; D271",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBSD" }
  , { mnemonic := "divss",
      shapes := "x,x · x,m", note := "low binary32 lane x/y; x/0 -> inf + ZE (not DE), rounded under MXCSR.RC; NaN: first source; invalid -> indefinite; upper kept; D271",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVSS" }
  , { mnemonic := "divsd",
      shapes := "x,x · x,m", note := "low binary64 lane x/y; x/0 -> inf + ZE (not DE), rounded under MXCSR.RC; NaN: first source; invalid -> indefinite; upper kept; D271",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVSD" }
  , { mnemonic := "cvtsd2ss",
      shapes := "x,x · x,m", note := "binary64 -> low binary32 lane, rounded under MXCSR.RC; NaN keeps sign and top payload, quieted; upper kept; D273",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSD2SS" }
  , { mnemonic := "mulps",
      shapes := "x,x · x,m", note := "every lane (four binary32) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPS" }
  , { mnemonic := "mulpd",
      shapes := "x,x · x,m", note := "every lane (two binary64) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPD" }
  , { mnemonic := "addps",
      shapes := "x,x · x,m", note := "every lane (four binary32) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPS" }
  , { mnemonic := "addpd",
      shapes := "x,x · x,m", note := "every lane (two binary64) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPD" }
  , { mnemonic := "subps",
      shapes := "x,x · x,m", note := "every lane (four binary32) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPS" }
  , { mnemonic := "subpd",
      shapes := "x,x · x,m", note := "every lane (two binary64) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPD" }
  , { mnemonic := "divps",
      shapes := "x,x · x,m", note := "every lane (four binary32) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPS" }
  , { mnemonic := "divpd",
      shapes := "x,x · x,m", note := "every lane (two binary64) by the scalar rule under MXCSR.RC, flags ORed across lanes; m128 16-byte aligned (#GP); D282, D283",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPD" }
  , { mnemonic := "cvtsd2si",
      shapes := "r,x · r,m", note := "low binary64 rounded under MXCSR.RC to int32/int64 (REX.W); NaN, inf or out of range after rounding give 2^(w-1) and IE; D288, D289",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSD2SI" }
  , { mnemonic := "cvtss2si",
      shapes := "r,x · r,m", note := "low binary32 rounded under MXCSR.RC to int32/int64 (REX.W); NaN, inf or out of range after rounding give 2^(w-1) and IE; D288, D289",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSS2SI" }
  , { mnemonic := "sqrtsd",
      shapes := "x,x · x,m", note := "low binary64 square root under MXCSR.RC, upper kept; a negative source gives the signed indefinite and IE alone; D291, D292",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SQRTSD" }
  , { mnemonic := "sqrtss",
      shapes := "x,x · x,m", note := "low binary32 square root under MXCSR.RC, upper kept; a negative source gives the signed indefinite and IE alone; D291, D292",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SQRTSS" }
  , { mnemonic := "cvtpd2ps",
      shapes := "x,x · x,m", note := "two binary64 lanes narrowed under MXCSR.RC into the low two binary32 lanes, bits 127:64 zeroed, flags ORed; m128 16-byte aligned (#GP); D294, D295",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPD2PS" }
  -- ⭐ D441 §13: the packed square roots, register form only (no demand reads the m128; `vsqrtpsm` stays unclaimed).
  , { mnemonic := "sqrtps",
      shapes := "x,x", note := "every binary32 lane (four) square-rooted under MXCSR.RC, flags ORed across lanes; a negative lane gives the signed indefinite and IE, which x86isa reads sign-less at any lane (declared lane-wise, D441 §13); D294, D295",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SQRTPS" }
  , { mnemonic := "sqrtpd",
      shapes := "x,x", note := "every binary64 lane (two) square-rooted under MXCSR.RC, flags ORed across lanes; a negative lane gives the signed indefinite and IE, which x86isa reads sign-less at any lane (declared lane-wise, D441 §13)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SQRTPD" }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — THE PACKED SHIFT GROUP.
  --
  -- ⚠️ `x,m` HERE IS A COUNT SOURCE, NOT A DESTINATION.  These rows must not
  -- match `claimsMemDest` (whose notation for a written memory operand is the
  -- `m(` prefix) or `claimsMemDestLoose` (`m,r`), and they do not — the shift
  -- forms have no memory-destination encoding at all.
  --
  -- ⛔ THE `shapes` COLUMN IS KERNEL-REDUCED CHARACTER BY CHARACTER (~5 ms each,
  -- and it has refused a batch over exactly that twice — D94, D102).  Every one
  -- of these ten rows carries the SAME 15-character shape string or a
  -- 3-character one, and the whole saturation rule — the content of the group —
  -- lives in `note`, which no predicate reads.
  , { mnemonic := "psllw",
      shapes := "x,i · x,x · x,m",
      note := "8 lanes of 16 bits; count ≥ 16 ⇒ all 0s, it does not wrap; the x,x and x,m count is the full 64 bits",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW" }
  , { mnemonic := "pslld",
      shapes := "x,i · x,x · x,m",
      note := "4 lanes of 32 bits; count ≥ 32 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLD" }
  , { mnemonic := "psllq",
      shapes := "x,i · x,x · x,m",
      note := "2 lanes of 64 bits; count ≥ 64 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLQ" }
  , { mnemonic := "psrlw",
      shapes := "x,i · x,x · x,m",
      note := "8 lanes of 16 bits, zeroes shifted in; count ≥ 16 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW" }
  , { mnemonic := "psrld",
      shapes := "x,i · x,x · x,m",
      note := "4 lanes of 32 bits, zeroes shifted in; count ≥ 32 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLD" }
  , { mnemonic := "psrlq",
      shapes := "x,i · x,x · x,m",
      note := "2 lanes of 64 bits, zeroes shifted in; count ≥ 64 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLQ" }
  -- ⛔ THE ARITHMETIC PAIR, AND THERE IS NO THIRD.  `psraq` is EVEX-only, which
  -- is why `vshiftEncodable` has a row for it and this table does not.
  , { mnemonic := "psraw",
      shapes := "x,i · x,x · x,m",
      note := "8 lanes of 16 bits, the lane's own sign bit shifted in; count ≥ 16 ⇒ every bit of the lane is that sign bit",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW" }
  , { mnemonic := "psrad",
      shapes := "x,i · x,x · x,m",
      note := "4 lanes of 32 bits, the lane's own sign bit shifted in; count ≥ 32 ⇒ every bit of the lane is that sign bit; no psraq exists outside AVX-512",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAD" }
  -- ⛔ AND THE TWO THAT ARE NOT PACKED AT ALL: one 128-bit register, shifted by
  -- whole BYTES, across every lane boundary.  Immediate count only — the SDM
  -- gives no other shape, and the corpus uses no other.
  , { mnemonic := "pslldq",
      shapes := "x,i",
      note := "the WHOLE 128-bit register, by BYTES, not lane-wise; count > 15 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLDQ" }
  , { mnemonic := "psrldq",
      shapes := "x,i",
      note := "the WHOLE 128-bit register, by BYTES, not lane-wise; count > 15 ⇒ all 0s",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLDQ" }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 14 — THE PERMUTE GROUP.  Three mnemonics at one
  -- opcode (`0F 70 /r ib`) under three mandatory prefixes.
  --
  -- ⛔ THE `note` COLUMN CARRIES THE 16-BYTE `#GP`, AND `note` IS READ BY NO
  -- PREDICATE — which is exactly why the rule is ALSO a theorem
  -- (`vshufm_unaligned_faults`).  A rule that lives only in this column is a
  -- rule no gate reads.
  -- ⭐⭐⭐ P2 BATCH 37 — the TWO-SOURCE shuffles.  ⚠️ Their `note` says the
  -- destination is READ, which is the one word that separates them from the row
  -- below: `pshufd`'s note says the destination is NOT read, and the two rows sit
  -- together precisely so a reader meets the difference.
  , { mnemonic := "shufps",
      shapes := "x,x,i · x,m,i",
      note := "lanes 0-1 from the DEST by imm[3:0], 2-3 from the source by imm[7:4]; the DEST is READ; D170",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHUFPS" }
  , { mnemonic := "shufpd",
      shapes := "x,x,i · x,m,i",
      note := "qword 0 from the DEST by imm[0], 1 from the source by imm[1]; imm[7:2] ignored; the DEST is READ; D170",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHUFPD" }
  , { mnemonic := "pshufd",
      shapes := "x,x,i · x,m,i",
      note := "four 32-bit lanes selected by the immediate's four 2-bit fields, field j to lane j; the whole register is written and the destination is not read; m must be 16-byte aligned, else #GP(0) — proved, not vectored (D110)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFD" }
  , { mnemonic := "pshuflw",
      shapes := "x,x,i · x,m,i",
      note := "the source's four LOW words selected into the low quadword, its HIGH quadword copied through; m 16-byte aligned, else #GP(0) — proved, not vectored (D110)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFLW" }
  , { mnemonic := "packuswb",
      shapes := "x,x · x,m",
      note := "eight SIGNED words from the destination and eight from the source, each saturated to an UNSIGNED byte, destination low; a negative word becomes 0 and one above 255 becomes 255 — the asymmetry is the instruction. Its signed siblings packsswb/packssdw REFUSE on the oracle (D115)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSWB" }
  , { mnemonic := "pcmpeqb",
      shapes := "x,x · x,m",
      note := "16 lanes of 8 bits; a lane becomes ALL ONES or all zeros, never 1; equality, so neither signed nor unsigned and it prices nothing about either",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQB" }
  , { mnemonic := "pcmpeqw",
      shapes := "x,x · x,m",
      note := "8 lanes of 16 bits; a lane becomes ALL ONES or all zeros, never 1; equality, so neither signed nor unsigned and it prices nothing about either",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQW" }
  , { mnemonic := "pcmpeqd",
      shapes := "x,x · x,m",
      note := "4 lanes of 32 bits; a lane becomes ALL ONES or all zeros, never 1; equality, so neither signed nor unsigned and it prices nothing about either",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQD" }
  , { mnemonic := "pcmpgtb",
      shapes := "x,x · x,m",
      note := "16 lanes of 8 bits; a lane becomes ALL ONES or all zeros, never 1; the comparison is SIGNED, and an unsigned model agrees wherever both lanes are non-negative",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTB" }
  , { mnemonic := "pcmpgtw",
      shapes := "x,x · x,m",
      note := "8 lanes of 16 bits; a lane becomes ALL ONES or all zeros, never 1; the comparison is SIGNED, and an unsigned model agrees wherever both lanes are non-negative",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTW" }
  , { mnemonic := "pcmpgtd",
      shapes := "x,x · x,m",
      note := "4 lanes of 32 bits; a lane becomes ALL ONES or all zeros, never 1; the comparison is SIGNED, and an unsigned model agrees wherever both lanes are non-negative",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTD" }
  , { mnemonic := "pshufhw",
      shapes := "x,x,i · x,m,i",
      note := "the source's four HIGH words selected into the high quadword, its LOW quadword copied through; disjoint from pshuflw's half; m 16-byte aligned, else #GP(0) (D110)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFHW" }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 34 — THE BITWISE COMPLEMENT.  Nine mnemonics that
  -- need no rounding, no MXCSR and no new state; the `ps`/`pd` spellings are the
  -- same function at a different opcode, which is why their `note` says so
  -- rather than restating the operation.
  --
  -- ⛔ `shapes` STAYS TWO TOKENS.  It is walked character by character inside a
  -- kernel `decide` at ~5 ms per character, and this column has refused a batch
  -- over documentation twice (D94, D102).  The asymmetry goes in `note`.
  , { mnemonic := "pandn",
      shapes := "x,x · x,m",
      note := "(NOT DEST) AND SRC — the DESTINATION is complemented, not the source, so DEST AND (NOT SRC) is a different function wherever the operands differ; confirmed on K (pandn_xmm_xmm.k reads andMInt(negMInt(DEST), SRC)) as well as the SDM; m must be 16-byte aligned, else #GP(0)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PANDN" }
  , { mnemonic := "andnps",
      shapes := "x,x · x,m",
      note := "(NOT DEST) AND SRC, bit for bit what pandn does, at opcode 0f 55 instead of 66 0f df; single-precision only in its name — it reads no exponent and rounds nothing",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDNPS" }
  , { mnemonic := "andnpd",
      shapes := "x,x · x,m",
      note := "(NOT DEST) AND SRC, bit for bit what pandn does, at opcode 66 0f 55; double-precision only in its name",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDNPD" }
  , { mnemonic := "andps",
      shapes := "x,x · x,m",
      note := "bitwise AND of the whole 128 bits, bit for bit what pand does, at opcode 0f 54 instead of 66 0f db; the three are distinct ENCODINGS, which is why they are three rows and not one",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPS" }
  , { mnemonic := "andpd",
      shapes := "x,x · x,m",
      note := "bitwise AND of the whole 128 bits, bit for bit what pand does, at opcode 66 0f 54",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPD" }
  , { mnemonic := "orps",
      shapes := "x,x · x,m",
      note := "bitwise OR of the whole 128 bits, bit for bit what por does, at opcode 0f 56",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ORPS" }
  , { mnemonic := "orpd",
      shapes := "x,x · x,m",
      note := "bitwise OR of the whole 128 bits, bit for bit what por does, at opcode 66 0f 56",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ORPD" }
  , { mnemonic := "xorps",
      shapes := "x,x · x,m",
      note := "bitwise XOR of the whole 128 bits, bit for bit what pxor does, at opcode 0f 57; the commonest member of this group in the corpus and the idiom that zeroes an XMM register",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XORPS" }
  , { mnemonic := "xorpd",
      shapes := "x,x · x,m",
      note := "bitwise XOR of the whole 128 bits, bit for bit what pxor does, at opcode 66 0f 57",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XORPD" }
  -- ⭐ D330 (W1b): THE ADX PAIR.  `T-exact` with an empty undefined list: each
  -- writes ONE flag and leaves the other five unmodified, so there is nothing for
  -- the undefined-bit oracle to supply.  ACL2 x86isa EXECUTES both (88 of 88 in
  -- `scripts/oracle_availability.py`), so they are differential rows like any
  -- other; `hwprobe/` reads the same rules on a processor as well.
  , { mnemonic := "adcx", shapes := "r,r · r,m", note := "l/q only · CF in and out, every other flag unmodified",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADCX" }
  , { mnemonic := "adox", shapes := "r,r · r,m", note := "l/q only · OF in and out, every other flag unmodified",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADOX" }
  -- ⭐⭐ D432 part A — THE MXCSR MOVES, refereed by the DIFFERENTIAL at every legal load and every store. The
  -- reserved-bit #GP, which x86isa does not raise, is refereed by set AD's processors and declared at the derived
  -- states (D432 F5).
  , { mnemonic := "ldmxcsr", shapes := "m", note := "MXCSR := m32, all 32 bits, no alignment rule · bit 16 or any of 31:18 set is #GP(0) on both vendors (set AD), which x86isa does not raise (declared, D432) · bit 17 alone REFUSED: Intel #GP, AMD's MM with MisAlignSse (D432 §9) · raises no SIMD exception itself",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LDMXCSR" }
  , { mnemonic := "stmxcsr", shapes := "m32(w)", note := "m32 := MXCSR, four bytes, no alignment rule",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B STMXCSR" }
  -- ⭐⭐⭐ D436 part A — THE LEGACY COMPARES at predicates 0-7 and CVTPS2PD's register form, refereed by the DIFFERENTIAL
  -- (x86isa executes every one, D436 §1; its compare is the SDM's rule at 0-7, read at its source). The compare rows are
  -- GENERATED (seat shelf `paris-d436-partA-gen.py.txt`); predicates 8-31 and every VEX form are `siliconTable`'s.
  , { mnemonic := "cmpeqps", shapes := "x,x · x,m", note := "imm8 0 EQ_OQ: each binary32 lane all ones when dst = src, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpeqpd", shapes := "x,x · x,m", note := "imm8 0 EQ_OQ: each binary64 lane all ones when dst = src, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpeqss", shapes := "x,x · x,m", note := "imm8 0 EQ_OQ: the low binary32 lane, bits 127:32 KEPT all ones when dst = src, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpeqsd", shapes := "x,x · x,m", note := "imm8 0 EQ_OQ: the low binary64 lane, bits 127:64 KEPT all ones when dst = src, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpltps", shapes := "x,x · x,m", note := "imm8 1 LT_OS: each binary32 lane all ones when dst < src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpltpd", shapes := "x,x · x,m", note := "imm8 1 LT_OS: each binary64 lane all ones when dst < src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpltss", shapes := "x,x · x,m", note := "imm8 1 LT_OS: the low binary32 lane, bits 127:32 KEPT all ones when dst < src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpltsd", shapes := "x,x · x,m", note := "imm8 1 LT_OS: the low binary64 lane, bits 127:64 KEPT all ones when dst < src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpleps", shapes := "x,x · x,m", note := "imm8 2 LE_OS: each binary32 lane all ones when dst <= src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmplepd", shapes := "x,x · x,m", note := "imm8 2 LE_OS: each binary64 lane all ones when dst <= src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpless", shapes := "x,x · x,m", note := "imm8 2 LE_OS: the low binary32 lane, bits 127:32 KEPT all ones when dst <= src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmplesd", shapes := "x,x · x,m", note := "imm8 2 LE_OS: the low binary64 lane, bits 127:64 KEPT all ones when dst <= src, else 0; unordered false; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpunordps", shapes := "x,x · x,m", note := "imm8 3 UNORD_Q: each binary32 lane all ones when unordered, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpunordpd", shapes := "x,x · x,m", note := "imm8 3 UNORD_Q: each binary64 lane all ones when unordered, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpunordss", shapes := "x,x · x,m", note := "imm8 3 UNORD_Q: the low binary32 lane, bits 127:32 KEPT all ones when unordered, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpunordsd", shapes := "x,x · x,m", note := "imm8 3 UNORD_Q: the low binary64 lane, bits 127:64 KEPT all ones when unordered, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpneqps", shapes := "x,x · x,m", note := "imm8 4 NEQ_UQ: each binary32 lane all ones when not dst = src, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpneqpd", shapes := "x,x · x,m", note := "imm8 4 NEQ_UQ: each binary64 lane all ones when not dst = src, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpneqss", shapes := "x,x · x,m", note := "imm8 4 NEQ_UQ: the low binary32 lane, bits 127:32 KEPT all ones when not dst = src, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpneqsd", shapes := "x,x · x,m", note := "imm8 4 NEQ_UQ: the low binary64 lane, bits 127:64 KEPT all ones when not dst = src, else 0; unordered true; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpnltps", shapes := "x,x · x,m", note := "imm8 5 NLT_US: each binary32 lane all ones when not dst < src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpnltpd", shapes := "x,x · x,m", note := "imm8 5 NLT_US: each binary64 lane all ones when not dst < src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpnltss", shapes := "x,x · x,m", note := "imm8 5 NLT_US: the low binary32 lane, bits 127:32 KEPT all ones when not dst < src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpnltsd", shapes := "x,x · x,m", note := "imm8 5 NLT_US: the low binary64 lane, bits 127:64 KEPT all ones when not dst < src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpnleps", shapes := "x,x · x,m", note := "imm8 6 NLE_US: each binary32 lane all ones when not dst <= src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpnlepd", shapes := "x,x · x,m", note := "imm8 6 NLE_US: each binary64 lane all ones when not dst <= src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpnless", shapes := "x,x · x,m", note := "imm8 6 NLE_US: the low binary32 lane, bits 127:32 KEPT all ones when not dst <= src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpnlesd", shapes := "x,x · x,m", note := "imm8 6 NLE_US: the low binary64 lane, bits 127:64 KEPT all ones when not dst <= src, else 0; unordered true; IE on an SNaN or a QNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cmpordps", shapes := "x,x · x,m", note := "imm8 7 ORD_Q: each binary32 lane all ones when ordered, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "cmpordpd", shapes := "x,x · x,m", note := "imm8 7 ORD_Q: each binary64 lane all ones when ordered, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m128 16-byte aligned (#GP); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "cmpordss", shapes := "x,x · x,m", note := "imm8 7 ORD_Q: the low binary32 lane, bits 127:32 KEPT all ones when ordered, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m32 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "cmpordsd", shapes := "x,x · x,m", note := "imm8 7 ORD_Q: the low binary64 lane, bits 127:64 KEPT all ones when ordered, else 0; unordered false; IE on an SNaN; DE on a denormal only when no operand is a NaN; flags ORed; m64 unaligned; D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cvtps2pd", shapes := "x,x", note := "the two low binary32 lanes widened exactly into two binary64 lanes; IE on an SNaN (quieted), DE on a denormal, flags ORed; YMM 255:128 kept · the m64 form is set AI's (silicon): x86isa gives no reading there (D436 §1); D436",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2PD" }
  -- ⭐⭐ D437 part A — refereed by the DIFFERENTIAL (x86isa executes all seven, D437 §1); minpd/maxpd also by
  -- `minmaxStates` (D437 §12). MFENCE is `siliconTable`'s (x86isa refuses it).
  , { mnemonic := "minpd", shapes := "x,x · x,m", note := "two binary64 lanes, each as minsd; m128 16-byte aligned; D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPD" }
  , { mnemonic := "maxpd", shapes := "x,x · x,m", note := "two binary64 lanes, each as maxsd; m128 16-byte aligned; D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPD" }
  , { mnemonic := "prefetcht1", shapes := "m", note := "as prefetchnta; D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PREFETCHh" }
  , { mnemonic := "prefetcht2", shapes := "m", note := "as prefetchnta; D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PREFETCHh" }
  , { mnemonic := "sfence", shapes := "no operands", note := "RIP only (single-threaded); D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SFENCE" }
  , { mnemonic := "lfence", shapes := "no operands", note := "RIP only (single-threaded); D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LFENCE" }
  , { mnemonic := "pause", shapes := "no operands (F3 90)", note := "RIP only (single-threaded); D437",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAUSE" }
  ]


/-- ⭐⭐⭐ V3 (D341): one row of the VEX table — a coverage row and the LEGACY mnemonic it is the
VEX.128 twin of. -/
structure VexRow where
  row : Row
  /-- The legacy SSE mnemonic whose 128-bit function this form computes; a row of `tableP0`. -/
  twin : String
  deriving Repr, Inhabited

/-- ⭐⭐ D405 — THE MMX TWINS OF PROCESSOR-REFEREED ROWS, a population of their own (D341's VEX precedent). Each
mnemonic's XMM form is a `siliconTable` row, because x86isa refuses it; x86isa IMPLEMENTS the MMX def-inst, so the MMX
form is differentially tested, and each row keeps ONE referee. Published in its own COVERAGE.md section, never
counted in the roster figure. -/
def mmxTwinTable : List Row :=
  [ { mnemonic := "pmullw", shapes := "mm,mm · mm,m", note := "the four low 16 bits of each word product; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLW" }
  , { mnemonic := "pmulhw", shapes := "mm,mm · mm,m", note := "the four high 16 bits of each signed word product; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHW" }
  , { mnemonic := "paddsw", shapes := "mm,mm · mm,m", note := "four words, signed saturating add; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSW" }
  , { mnemonic := "psubsw", shapes := "mm,mm · mm,m", note := "four words, signed saturating subtract; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSW" }
  , { mnemonic := "psubusb", shapes := "mm,mm · mm,m", note := "eight bytes, unsigned saturating subtract; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSB" }
  , { mnemonic := "psubusw", shapes := "mm,mm · mm,m", note := "four words, unsigned saturating subtract; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSW" }
  , { mnemonic := "pmaddwd", shapes := "mm,mm · mm,m", note := "two dwords, each the sum of two signed word products; the MMX form, differential (D405)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDWD" }
  -- ⭐ D409: the six MMX forms x86isa EXECUTES. packssdw's XMM form is a `siliconTable` row (the D405 case); the other
  -- five had NO XMM row until D419, which gave each one on a processor's word (`siliconTable`, `Tests.AnchorsSimdE`), so
  -- all six are now the D405 case: the MMX form differential, the XMM form silicon.
  , { mnemonic := "packssdw", shapes := "mm,mm · mm,m", note := "two signed dwords a side to signed-saturated words, destination's low; the MMX form, differential (D409)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSWB/PACKSSDW" }
  , { mnemonic := "packsswb", shapes := "mm,mm · mm,m", note := "four signed words a side to signed-saturated bytes, destination's low; the MMX form, differential (D409)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSWB/PACKSSDW" }
  , { mnemonic := "paddusb", shapes := "mm,mm · mm,m", note := "eight bytes, unsigned saturating add; the MMX form, differential (D409)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB/PADDUSW" }
  , { mnemonic := "paddusw", shapes := "mm,mm · mm,m", note := "four words, unsigned saturating add; the MMX form, differential (D409)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB/PADDUSW" }
  , { mnemonic := "paddsb", shapes := "mm,mm · mm,m", note := "eight bytes, signed saturating add; the MMX form, differential (D409)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSB/PADDSW" }
  , { mnemonic := "psubsb", shapes := "mm,mm · mm,m", note := "eight bytes, signed saturating subtract; the MMX form, differential (D409)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSB/PSUBSW" } ]

/-- ⭐⭐ D405 §6 — THE MMX FORMS OF MAIN-TABLE MNEMONICS, a table of their own (D341's and D353's repair). D404 d1 and d2
wrote ` · mm,mm · mm,m` into 23 `tableP0` shapes cells, and `Tests.Coverage`'s `memDestSweep` reads that column character
by character in the kernel (D38), so the 345 characters cost it +1,280 ms against a 616 ms budget (the D405 K1 on
katmai). The cells return to their XMM-only text and the MMX forms are published here, in their own COVERAGE.md
section, checked by `Tests.CoverageMmx`. Each row's mnemonic is a `tableP0` row; its vectors are in `vectors` (the
differential's figures do not move), and the published roster figure is unchanged. -/
def mmxTable : List Row :=
  [ { mnemonic := "paddb", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "paddw", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "paddd", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" }
  , { mnemonic := "psubb", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "psubw", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "psubd", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" }
  , { mnemonic := "pxor", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" }
  , { mnemonic := "pand", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" }
  , { mnemonic := "por", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POR" }
  , { mnemonic := "punpcklbw", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpcklwd", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpckldq", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKL*" }
  , { mnemonic := "punpckhbw", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands, with its own 64-bit placement; differential (D404 d2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  , { mnemonic := "punpckhwd", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands, with its own 64-bit placement; differential (D404 d2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  , { mnemonic := "punpckhdq", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands, with its own 64-bit placement; differential (D404 d2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKH*" }
  , { mnemonic := "packuswb", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands, with its own 64-bit placement; differential (D404 d2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSWB" }
  , { mnemonic := "pcmpeqb", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQB" }
  , { mnemonic := "pcmpeqw", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQW" }
  , { mnemonic := "pcmpeqd", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQD" }
  , { mnemonic := "pcmpgtb", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTB" }
  , { mnemonic := "pcmpgtw", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTW" }
  , { mnemonic := "pcmpgtd", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTD" }
  , { mnemonic := "pandn", shapes := "mm,mm · mm,m", note := "the MMX form of the main-table row, 64-bit operands; differential (D404 d1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PANDN" }
  , { mnemonic := "psllw", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 4 lanes of 16 bits; count ≥ 16 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "pslld", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 2 lanes of 32 bits; count ≥ 32 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "psllq", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 1 lane of 64 bits; count ≥ 64 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "psrlw", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 4 lanes of 16 bits; count ≥ 16 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "psrld", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 2 lanes of 32 bits; count ≥ 32 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "psrlq", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 1 lane of 64 bits; count ≥ 64 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "psraw", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 4 lanes of 16 bits; count ≥ 16 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW/PSRAD/PSRAQ" }
  , { mnemonic := "psrad", shapes := "mm,i · mm,mm · mm,m", note := "the MMX form of the main-table row by immediate or mm/m64 count, 2 lanes of 32 bits; count ≥ 32 saturates; an mm/m64 count is the whole source; differential (D406, D416)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW/PSRAD/PSRAQ" } ]

/-- ⭐⭐ D407 — the MMX forms that NEITHER reference model executes: x86isa's inst-listing names no handler for the NP forms of
PMAXSW, PSADBW, PAVGB and PSHUFW, so each row is refereed by a PROCESSOR (`hwprobe/mmxsil_probe.c` on the CI runners) and
pinned in `Tests.AnchorsMmxSil`. A population of its own, with its own COVERAGE.md section, which the demand census reads as
processor-refereed (class b), never as a D405 differential twin. pshufw has no XMM row. -/
def mmxSilTable : List Row :=
  [ { mnemonic := "pmaxsw", shapes := "mm,mm · mm,m", note := "four words, the SIGNED maximum; the MMX form, refereed by a processor (D407)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSW" }
  , { mnemonic := "psadbw", shapes := "mm,mm · mm,m", note := "one sum of eight unsigned byte absolute differences in bits 15:0, bits 63:16 ZEROED; the MMX form, refereed by a processor (D407)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSADBW" }
  , { mnemonic := "pavgb", shapes := "mm,mm · mm,m", note := "eight bytes, (DEST + SRC + 1) >> 1 unsigned, rounding up; the MMX form, refereed by a processor (D407)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGB" }
  , { mnemonic := "pshufw", shapes := "mm,mm,i · mm,m,i", note := "four words of the source selected by the immediate's 2-bit fields; the destination is not read; refereed by a processor (D407)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFW" }
  , { mnemonic := "pminsw", shapes := "mm,mm · mm,m", note := "four words, the SIGNED minimum; the MMX form, refereed by a processor (D408)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSW" }
  , { mnemonic := "pavgw", shapes := "mm,mm · mm,m", note := "four words, (DEST + SRC + 1) >> 1 unsigned, rounding up; the MMX form, refereed by a processor (D408)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGB/PAVGW" }
  , { mnemonic := "pmulhrsw", shapes := "mm,mm · mm,m", note := "four words, the signed product rounded and scaled (bits 16:1 of ((x*y) >> 14) + 1); the MMX form, refereed by a processor (D408)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHRSW" }
  , { mnemonic := "pmaddubsw", shapes := "mm,mm · mm,m", note := "four words, each the signed-saturated sum of two products of DEST's unsigned bytes and SRC's signed bytes; the MMX form, refereed by a processor (D408)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDUBSW" }
  , { mnemonic := "pmulhuw", shapes := "mm,mm · mm,m", note := "four words, bits 31:16 of the unsigned product; the MMX form, refereed by a processor (D408)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHUW" }
  , { mnemonic := "emms", shapes := "none", note := "every x87 tag EMPTY (FFFFH) and TOP 0, the MMX registers kept; x86isa's handler stalls, so refereed by a processor (D410)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A EMMS" }
  -- ⭐ D411: three forms that REFUSE on x86isa by execution (D411 §4 (i)), each a reuse of an existing function, refereed by a
  -- processor (hwprobe 46477548270: AMD EPYC 9V74 and Intel Core i7-8700B, 72 of 72 rows and the x87 touch on both).
  , { mnemonic := "pabsw", shapes := "mm,mm · mm,m", note := "four words, each its absolute value as an UNSIGNED word (|8000H| = 8000H); the destination is not read; the MMX form, refereed by a processor (D411)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSB/PABSW/PABSD/PABSQ" }
  , { mnemonic := "pmovmskb", shapes := "r,mm", note := "the sign bit of each of the source's eight bytes into bits 7:0 of the GPR, the rest zeroed; the x87 touch applies though no MMX register is written; the MMX form, refereed by a processor (D411)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVMSKB" }
  , { mnemonic := "movntq", shapes := "m,mm", note := "the quadword stored, `movq m64, mm`'s meaning (the non-temporal hint has no architectural effect here); the x87 touch applies; refereed by a processor (D411)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTQ" }
  -- ⭐ D412: two forms with a 64-bit definition of their own (D412 §1), refereed by a processor (hwprobe 46494436189 and
  -- 46494975167: Intel Xeon 6975P-C, AMD EPYC 9V45 and Intel Core i7-8700B, 72 of 72 rows on each).
  , { mnemonic := "pshufb", shapes := "mm,mm · mm,m", note := "eight bytes, each 0 if bit 7 of the control byte is set, else the destination's ORIGINAL byte numbered by the control's low 3 bits (not the XMM rule's 4); refereed by a processor (D412)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFB" }
  , { mnemonic := "palignr", shapes := "mm,mm,i · mm,m,i", note := "the 128-bit DEST:SRC shifted right by imm8 bytes, the low 64 bits kept; 0 when imm8 ≥ 16; refereed by a processor (D412)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PALIGNR" }
  -- ⭐ D414: D411 §1's part C at %mm, riding D414's XMM batch.
  , { mnemonic := "pminub", shapes := "mm,mm · mm,m", note := "eight bytes, each the UNSIGNED minimum; refereed by a processor (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUB/PMINUW" }
  , { mnemonic := "pmaxub", shapes := "mm,mm · mm,m", note := "eight bytes, each the UNSIGNED maximum; refereed by a processor (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUB/PMAXUW" }
  , { mnemonic := "psignw", shapes := "mm,mm · mm,m", note := "four words: DEST negated (no saturation) where SRC < 0, 0 where SRC = 0, DEST where SRC > 0; refereed by a processor (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  -- ⭐ D415: D411 §1's part D at %mm (hwprobe set F; the touch by mmx87_probe).
  , { mnemonic := "pinsrw", shapes := "mm,r,i · mm,m,i", note := "the source's low word replaces word imm[1:0]; the x87 touch; refereed by a processor (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRW" }
  , { mnemonic := "pextrw", shapes := "r,mm,i", note := "word imm[1:0] to a GPR, zero-extended; the x87 touch applies though no MMX register is written; refereed by a processor (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRW" }
  -- ⭐ D436 B4: the MMX<->XMM moves (hwprobe set AJ, mmxmov_probe.c; the transition by mmx87_probe.c, D436 §12).
  , { mnemonic := "movq2dq", shapes := "x,mm", note := "XMM[63:0] := MM, XMM[127:64] ZEROED, YMM 255:128 PRESERVED; the x87 touch applies though no MMX register is written; refereed by a processor (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVQ2DQ" }
  , { mnemonic := "movdq2q", shapes := "mm,x", note := "MM := XMM[63:0], with the x87 touch; refereed by a processor (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQ2Q" } ]

/-- ⭐⭐⭐ V3 (D341): THE VEX.128 REGISTER TWINS — a THIRD population beside `tableP0` (the 199
differentially tested mnemonics) and `siliconTable` (the forms only a processor referees).

Each row is DIFFERENTIALLY TESTED (`Tests.Vectors.vexVectors`, run in the same differential as
`vectors`), and each computes its legacy twin's 128-bit function, written through
`setXmmVex128`: bits 255:128 of the destination's YMM register are ZEROED where the legacy form
preserves them, and the record compares them (`ymmhiN=`).

⛔ A TABLE OF ITS OWN, NOT 33 MORE ROWS OF `tableP0`, AND THE REASON IS A MEASUREMENT. The
coverage theorems over `tableP0` are quadratic in its row count: as 33 more rows there they moved
`Tests.Coverage` by +5,300 ms (+14%) against a 2,671 ms delta budget — `table_mnemonics_subset_roster`
4.51 s, `roster_covered_by_table` 4.41 s, `table_rows_distinct` 4.07 s, `vectorCoverage` 4.51 s on
yukon. A separate table prices VEX in its own unit (`Tests.CoverageVex`) for good; splitting
the batch would only have moved the same wall to the next one. The published 199 is unchanged.

⭐ V6 (D344): every register row is ALSO differentially tested at VEX.256 (VEX.L = 1), in
`Tests.Vectors.vex256Vectors` — the same mnemonic, the 128-bit function applied in each lane, and
bits 255:128 of the destination WRITTEN. The rows below do not change: a VEX.256 form is a second
operand size of a row, not a row.

⛔ SCOPE OF THIS DIFFERENTIAL TABLE (`vexTable`): differential VEX memory rows cover `vpxor` (V4, D342), the 26 binary
kinds of `vexMemTaken` (V9a, D353), and the six moves (V9b, D354); the remaining VEX twins and memory forms x86isa
refuses (D339) are refereed by silicon in `siliconTable` (`vexSilTaken`/`vexSilMemTaken` and VEX silicon constructors). -/
def vexTable : List VexRow :=
  [ { twin := "movdqa",
      row := { mnemonic := "vmovdqa", shapes := "x,x · x,m · m,x",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed (a load zeroes them too, a store writes none); the m128 and m256 forms (V9b, D354) raise #GP unless 16-byte (VEX.128) or 32-byte (VEX.256) aligned, a rule carried by theorem since x86isa does not check it",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQA" } }
  , { twin := "movdqu",
      row := { mnemonic := "vmovdqu", shapes := "x,x · x,m · m,x",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed (a load zeroes them too, a store writes none); the m128 and m256 loads and stores (V9b, D354) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQU" } }
  , { twin := "movaps",
      row := { mnemonic := "vmovaps", shapes := "x,x · x,m · m,x",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed (a load zeroes them too, a store writes none); the m128 and m256 forms (V9b, D354) raise #GP unless 16-byte (VEX.128) or 32-byte (VEX.256) aligned, a rule carried by theorem since x86isa does not check it",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVAPS" } }
  , { twin := "movups",
      row := { mnemonic := "vmovups", shapes := "x,x · x,m · m,x",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed (a load zeroes them too, a store writes none); the m128 and m256 loads and stores (V9b, D354) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVUPS" } }
  , { twin := "movapd",
      row := { mnemonic := "vmovapd", shapes := "x,x · x,m · m,x",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed (a load zeroes them too, a store writes none); the m128 and m256 forms (V9b, D354) raise #GP unless 16-byte (VEX.128) or 32-byte (VEX.256) aligned, a rule carried by theorem since x86isa does not check it",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVAPD" } }
  , { twin := "movupd",
      row := { mnemonic := "vmovupd", shapes := "x,x · x,m · m,x",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed (a load zeroes them too, a store writes none); the m128 and m256 loads and stores (V9b, D354) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVUPD" } }
  , { twin := "movddup",
      row := { mnemonic := "vmovddup", shapes := "x,x · x,m",
               note := "VEX.128: the legacy transfer; YMM bits 255:128 of the destination zeroed; x,m since D359 (VEX.256: the high lane duplicates the quadword at +16)",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDDUP" } }
  , { twin := "paddb",
      row := { mnemonic := "vpaddb", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" } }
  , { twin := "paddw",
      row := { mnemonic := "vpaddw", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" } }
  , { twin := "paddd",
      row := { mnemonic := "vpaddd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" } }
  , { twin := "paddq",
      row := { mnemonic := "vpaddq", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB/PADDW/PADDD/PADDQ" } }
  , { twin := "psubb",
      row := { mnemonic := "vpsubb", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" } }
  , { twin := "psubw",
      row := { mnemonic := "vpsubw", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" } }
  , { twin := "psubd",
      row := { mnemonic := "vpsubd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" } }
  , { twin := "psubq",
      row := { mnemonic := "vpsubq", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB/PSUBW/PSUBD/PSUBQ" } }
  , { twin := "pand",
      row := { mnemonic := "vpand", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" } }
  , { twin := "pandn",
      row := { mnemonic := "vpandn", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PANDN" } }
  , { twin := "por",
      row := { mnemonic := "vpor", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POR" } }
  , { twin := "pxor",
      row := { mnemonic := "vpxor", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 form (V4, D342) has NO alignment check, where pxor's is #GP(0)",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" } }
  , { twin := "andps",
      row := { mnemonic := "vandps", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPS" } }
  , { twin := "andpd",
      row := { mnemonic := "vandpd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPD" } }
  , { twin := "andnps",
      row := { mnemonic := "vandnps", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDNPS" } }
  , { twin := "andnpd",
      row := { mnemonic := "vandnpd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDNPD" } }
  , { twin := "orps",
      row := { mnemonic := "vorps", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ORPS" } }
  , { twin := "orpd",
      row := { mnemonic := "vorpd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ORPD" } }
  , { twin := "xorps",
      row := { mnemonic := "vxorps", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XORPS" } }
  , { twin := "xorpd",
      row := { mnemonic := "vxorpd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XORPD" } }
  , { twin := "pcmpeqb",
      row := { mnemonic := "vpcmpeqb", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQB" } }
  , { twin := "pcmpeqw",
      row := { mnemonic := "vpcmpeqw", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQW" } }
  , { twin := "pcmpeqd",
      row := { mnemonic := "vpcmpeqd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQD" } }
  , { twin := "pcmpgtb",
      row := { mnemonic := "vpcmpgtb", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTB" } }
  , { twin := "pcmpgtw",
      row := { mnemonic := "vpcmpgtw", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTW" } }
  , { twin := "pcmpgtd",
      row := { mnemonic := "vpcmpgtd", shapes := "x,x,x · x,x,m",
               note := "VEX.128: dst := src1 op src, the legacy function with src1 (VEX.vvvv) in the destination's place; YMM bits 255:128 of dst zeroed; the m128 and m256 forms (V9a, D353) have NO alignment check",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTD" } }
  -- ⭐ D441 §13: a twin x86isa REFUSES (`vexTwinRefused`): legacy PCMPEQQ is not taken, so it is no `tableP0` row.
  , { twin := "pcmpeqq",
      row := { mnemonic := "vpcmpeqq", shapes := "x,x,x",
               note := "VEX.128: dst := src1 op src, each quadword equal ? all ones : 0; YMM bits 255:128 of dst zeroed; VEX.256 lane by lane · register forms only (no demand reads a memory form) · its legacy twin PCMPEQQ is REFUSED by x86isa and not taken (D441 §13)",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPEQQ" } }
  -- ⭐⭐ D369: the one row with no legacy twin (`vexNoTwin`).
  , { twin := "",
      row := { mnemonic := "vzeroupper", shapes := "no operands",
               note := "VEX.128 only: bits 255:128 of YMM0-15 zeroed, every other bit of state kept, no flag written; VEX.L = 1 is vzeroall, a different instruction, not taken",
               tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VZEROUPPER" } }
  ]

/-- ⭐⭐ D369: the `vexTable` rows that are VEX-ONLY — no legacy SSE twin, and no VEX.256 operand size of the
same mnemonic (`vzeroupper` at VEX.L = 1 is `vzeroall`).  `Tests.CoverageVex`'s twin theorem and
`Tests.CoverageVex256`'s per-row vector theorem each exempt exactly these, by name; a row with no twin that is
NOT listed here still fails both. -/
def vexNoTwin : List String := ["vzeroupper"]

/-- ⭐ D441 §13: the `vexTable` rows whose legacy twin EXISTS but is REFUSED by the differential's oracle and taken by no
referee, so it is no `tableP0` row. A different fact from `vexNoTwin` (`vzeroupper` has no twin at all): `vpcmpeqq` names
its twin `pcmpeqq`, which x86isa refuses under both CR4 settings (D441 §13, by execution) while it executes VEX.128 and
VEX.256. `Tests.CoverageVex`'s twin theorem reads this list; a row with an absent twin that is NOT listed still fails. -/
def vexTwinRefused : List String := ["vpcmpeqq"]

/-- ⭐⭐ D330 (W1b): FORMS THIS MODEL IMPLEMENTS THAT THE DIFFERENTIAL CANNOT TEST.

`tableP0` is the table of DIFFERENTIALLY TESTED forms — `Tests/Coverage.lean`
proves every one of its rows is exercised by a vector — and a form the reference
model refuses cannot have a vector without filing every case as a one-sided
refusal.  So a form refereed by a PROCESSOR instead is a row here, never there:
putting it in `tableP0` would make `every_row_has_a_vector` false, and leaving it
out of every table would make an implemented form invisible.

⚠️ WHAT THE REFEREE IS: `hwprobe/` runs each row of `hwprobe/mk_int_rows.py`
(and, since D336, of `hwprobe/mk_shuf_rows.py`; D335, `mk_simda_rows.py`; D338,
`mk_sha_rows.py`; D342, `mk_aes_rows.py`) (expectations derived from the SDM's rules, never from x86isa or this model) on a
hosted runner's processor, and `Tests/Anchors.lean` checks THIS model against the
same rows by `decide`.  That is a weaker instrument than the differential in one
way that is named here rather than hidden: its rows are chosen, not swept over
the 88 pre-states. -/
def siliconTable : List Row :=
  [ { mnemonic := "mulx", shapes := "r,r,r · r,r,m", note := "l/q only · RDX (EDX) times the source, high half to ModRM.reg, low half to VEX.vvvv; the same register twice holds the high half; no flag written · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULX" }
  -- ⭐ D334 (W1c): the rest of the oracle-UNAVAILABLE rows.  `T-frame` where the
  -- SDM leaves a flag undefined (drawn from the oracle, as `blsi`'s are);
  -- `T-exact` where the instruction writes no flag.
  , { mnemonic := "andn", shapes := "r,r,r · r,r,m", note := "l/q only · (NOT VEX.vvvv) AND r/m; SF ZF from the result, CF OF cleared · x86isa refuses it",
      tier := .frame, decode := .xed, undefined := ["PF", "AF"], sdm := "Vol. 2A ANDN" }
  , { mnemonic := "bextr", shapes := "r,r,r · r,m,r", note := "l/q only · start = control[7:0], length = control[15:8]; a start at or past the width extracts nothing; ZF from the result, CF OF cleared · x86isa refuses it",
      tier := .frame, decode := .xed, undefined := ["PF", "AF", "SF"], sdm := "Vol. 2A BEXTR" }
  , { mnemonic := "blsmsk", shapes := "r,r · r,m", note := "l/q only · (src−1) XOR src; CF = (src = 0), ZF and OF cleared · x86isa refuses it",
      tier := .frame, decode := .xed, undefined := ["PF", "AF"], sdm := "Vol. 2A BLSMSK" }
  , { mnemonic := "blsr", shapes := "r,r · r,m", note := "l/q only · (src−1) AND src; CF = (src = 0), OF cleared · x86isa refuses it",
      tier := .frame, decode := .xed, undefined := ["PF", "AF"], sdm := "Vol. 2A BLSR" }
  , { mnemonic := "bzhi", shapes := "r,r,r · r,m,r", note := "l/q only · index = control[7:0]; at an index of the width or more nothing is cleared and CF is set (the SDM Operation; D334) · x86isa refuses it",
      tier := .frame, decode := .xed, undefined := ["PF", "AF"], sdm := "Vol. 2A BZHI" }
  , { mnemonic := "pdep", shapes := "r,r,r · r,r,m", note := "l/q only · the low bits of VEX.vvvv deposited at the set bits of the r/m mask; no flag written · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PDEP" }
  , { mnemonic := "pext", shapes := "r,r,r · r,r,m", note := "l/q only · the bits of VEX.vvvv at the set bits of the r/m mask, packed low; no flag written · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXT" }
  , { mnemonic := "rorx", shapes := "r,r,imm · r,m,imm", note := "l/q only · rotate right by imm8 masked to the width; no flag written · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B RORX" }
  , { mnemonic := "movnti", shapes := "m,r", note := "l/q only · a plain store in this model: the non-temporal hint and its weakly-ordered protocol are outside a single-threaded state without memory types (D334); no flag written · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTI" }
  -- ⭐ D336 (V1b): the SSSE3/SSE4.1 shuffle, align, insert and extract forms the
  -- primitive census names; x86isa refuses all six (measured).  No flag is written.
  , { mnemonic := "pshufb", shapes := "x,x · x,m", note := "legacy SSE · each byte of the destination's original value selected by the low 4 bits of the matching control byte, zero where its bit 7 is set; m128 16-byte aligned (#GP) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFB" }
  , { mnemonic := "palignr", shapes := "x,x,i · x,m,i", note := "legacy SSE · (DEST:SRC) >> imm×8, low 128 bits; imm ≥ 32 gives zero; m128 16-byte aligned (#GP) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PALIGNR" }
  , { mnemonic := "pinsrd", shapes := "x,r,i · x,m,i", note := "legacy SSE · the 32-bit source replaces lane imm[1:0]; the other lanes kept · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRD" }
  , { mnemonic := "pinsrq", shapes := "x,r,i · x,m,i", note := "legacy SSE · the 64-bit source replaces lane imm[0]; the other lane kept · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRQ" }
  , { mnemonic := "pextrd", shapes := "r,x,i · m,x,i", note := "legacy SSE · lane imm[1:0] to a 32-bit register, zero-extended to 64, or to m32 (D362) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRD" }
  , { mnemonic := "pextrq", shapes := "r,x,i · m,x,i", note := "legacy SSE · lane imm[0] to a 64-bit register or m64 (D362) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRQ" }
  -- ⭐ D335 (V1a): eleven SSE-legacy packed-integer arithmetic mnemonics, `VBinKind`
  -- kinds on `Op.vbin`/`Op.vbinm`.  Every result bit is defined and no flag is
  -- written, so each is `T-exact`; the rows are `hwprobe/mk_simda_rows.py`'s.
  , { mnemonic := "pmaddwd", shapes := "x,x · x,m", note := "four dwords, each two SIGNED word products added mod 2^32 — no saturation, all four words 8000H wrap to 80000000H; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDWD" }
  , { mnemonic := "pmaddubsw", shapes := "x,x · x,m", note := "SSSE3 · eight words, each the destination's two UNSIGNED bytes times the source's two SIGNED bytes, summed and signed-saturated; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDUBSW" }
  , { mnemonic := "pmullw", shapes := "x,x · x,m", note := "eight words, the low 16 bits of each product; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLW" }
  , { mnemonic := "pmulhrsw", shapes := "x,x · x,m", note := "SSSE3 · eight words, bits 16:1 of ((signed product >> 14) + 1); 8000H × 8000H gives 8000H; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHRSW" }
  , { mnemonic := "pmuludq", shapes := "x,x · x,m", note := "the EVEN dwords, UNSIGNED, each full 64-bit product to its quadword; dwords 1 and 3 are not read; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULUDQ" }
  , { mnemonic := "paddsw", shapes := "x,x · x,m", note := "eight words, signed add saturated to [8000H, 7FFFH]; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSW" }
  , { mnemonic := "psubusw", shapes := "x,x · x,m", note := "eight words, unsigned destination minus source, 0 where the source is larger; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSW" }
  , { mnemonic := "psubusb", shapes := "x,x · x,m", note := "sixteen bytes, unsigned destination minus source, 0 where the source is larger; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSB" }
  , { mnemonic := "pmaxsw", shapes := "x,x · x,m", note := "eight words, the SIGNED maximum; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSW" }
  , { mnemonic := "psadbw", shapes := "x,x · x,m", note := "two sums of eight unsigned byte absolute differences, each in the low word of its quadword with bits 63:16 ZEROED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSADBW" }
  , { mnemonic := "packssdw", shapes := "x,x · x,m", note := "the destination's four dwords to the LOW four words and the source's to the high four, each signed-saturated to [8000H, 7FFFH]; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSDW" }
  -- ⭐ D373: four more silicon-refereed packed-integer kinds (`Tests/AnchorsSimdB.lean`).
  , { mnemonic := "pminsw", shapes := "x,x · x,m", note := "eight words, the SIGNED minimum; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSW" }
  , { mnemonic := "pmulhw", shapes := "x,x · x,m", note := "eight words, bits 31:16 of the SIGNED product; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHW" }
  , { mnemonic := "pmulhuw", shapes := "x,x · x,m", note := "eight words, bits 31:16 of the UNSIGNED product; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHUW" }
  , { mnemonic := "pavgb", shapes := "x,x · x,m", note := "sixteen bytes, (DEST + SRC + 1) >> 1 unsigned, rounding up; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGB" }
  -- ⭐ D338 (V2): the three SHA-NI SHA-256 mnemonics `vale-sha256` needs, `ShaKind`
  -- kinds on `Op.vsha`/`Op.vsham`.  Every result bit is defined and no flag is
  -- written, so each is `T-exact`; the rows are `hwprobe/mk_sha_rows.py`'s.
  , { mnemonic := "sha256msg1", shapes := "x,x · x,m", note := "SHA-NI · W3+σ0(W4) : W2+σ0(W3) : W1+σ0(W2) : W0+σ0(W1), W3..W0 the destination's dwords and W4 the source's LOW dword (the only one read); m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHA256MSG1" }
  , { mnemonic := "sha256msg2", shapes := "x,x · x,m", note := "SHA-NI · W16..W19 from the destination plus σ1 of the source's HIGH two dwords (W14, W15), W18 and W19 chained on W16 and W17; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHA256MSG2" }
  , { mnemonic := "sha256rnds2", shapes := "x,x · x,m", note := "SHA-NI · two FIPS 180-4 rounds, ABEF from the source and CDGH from the destination, WK0:WK1 from XMM0's LOW quadword (an implicit operand); DEST = A:B:E:F after round 2; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHA256RNDS2" }
  -- ⭐ D342 (V4): the nine forms `vale-aesgcm` needs that x86isa refuses — AES-NI legacy
  -- (`Op.vaes`) and VEX (`Op.vex (.vexaes ..)`), VPCLMULQDQ, and the VEX twins of V1b's PSHUFB/PALIGNR and
  -- the byte shifts.  Every result bit is defined and no flag is written, so each is `T-exact`;
  -- the rows are `hwprobe/mk_aes_rows.py`'s.  ⚠️ The VEX ones are rows HERE and not of `vexTable`:
  -- that table is the DIFFERENTIALLY tested VEX population, and `Tests.CoverageVex` requires a
  -- vector for every one of its rows, which a form the oracle refuses cannot have.
  , { mnemonic := "aesenc", shapes := "x,x", note := "AES-NI · one AES round: ShiftRows, SubBytes, MixColumns of the destination (the state), XOR the source (the round key); YMM bits 255:128 preserved · register form only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A AESENC" }
  , { mnemonic := "aesenclast", shapes := "x,x", note := "AES-NI · the last AES round: ShiftRows, SubBytes (NO MixColumns), XOR the round key; YMM bits 255:128 preserved · register form only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A AESENCLAST" }
  , { mnemonic := "vaesenc", shapes := "x,x,x", note := "VEX.128 AES round: state = src1 (VEX.vvvv), round key = src; YMM bits 255:128 of dst zeroed · register form only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A AESENC" }
  , { mnemonic := "vaesenclast", shapes := "x,x,x", note := "VEX.128 last AES round (no MixColumns): state = src1 (VEX.vvvv), round key = src; YMM bits 255:128 of dst zeroed · register form only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A AESENCLAST" }
  , { mnemonic := "vpclmulqdq", shapes := "x,x,x,i", note := "VEX.128 carry-less 64×64 product of src1's quadword imm8[0] and src's quadword imm8[4] (other imm8 bits ignored; bit 127 = 0); YMM bits 255:128 of dst zeroed; and VEX.256 (D446): the same product on each 128-bit lane with one imm8, both halves written (its own CPUID bit, 07H.0:ECX[10]) · register form only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCLMULQDQ" }
  , { mnemonic := "vpshufb", shapes := "x,x,x · x,x,m", note := "VEX.128 PSHUFB: bytes of src1 (VEX.vvvv, the data) selected by src's control bytes (bit 7 zeroes; bits 3:0 index); YMM bits 255:128 of dst zeroed; and VEX.256 (D423): each control byte indexes its OWN 128-bit lane · m128/m256 control, no alignment · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFB" }
  , { mnemonic := "vpalignr", shapes := "x,x,x,i · x,x,m,i", note := "VEX.128 PALIGNR: ((src1 << 128) | src) >> 8·imm8, low 128 bits, 0 at imm8 ≥ 32; YMM bits 255:128 of dst zeroed; and VEX.256 (D428): the same rule on each 128-bit lane with one imm8, register form · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PALIGNR" }
  , { mnemonic := "vpslldq", shapes := "x,x,i", note := "VEX.128 byte shift left of src (ModRM.rm) into dst (VEX.vvvv), 0 at imm8 > 15; YMM bits 255:128 of dst zeroed; and VEX.256 (D430): the same shift on each 128-bit lane with one imm8 · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLDQ" }
  , { mnemonic := "vpsrldq", shapes := "x,x,i", note := "VEX.128 byte shift right of src (ModRM.rm) into dst (VEX.vvvv), 0 at imm8 > 15; YMM bits 255:128 of dst zeroed; and VEX.256 (D430): the same shift on each 128-bit lane with one imm8 · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLDQ" }
  -- ⭐ D345 (V7): the VEX.128 and VEX.256 twins of eleven main-table forms, refereed by silicon (hwprobe `vexsil`).
  , { mnemonic := "vshufps", shapes := "x,x,x,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the legacy SHUFPS with src1 (VEX.vvvv) in the destination's place; at VEX.256 the same imm8 selects within each lane · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHUFPS" }
  , { mnemonic := "vpsrad", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each dword of src1 shifted by the count register's low 64 bits (unsigned; one count for both lanes, the count register an xmm at VEX.256) or by imm8 (dst VEX.vvvv, src ModRM.rm); > 31 fills with the sign · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW/PSRAD/PSRAQ" }
  , { mnemonic := "vpsraw", shapes := "x,x,x · x,x,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each word of src1 shifted as vpsrad, > 15 fills with the sign · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW/PSRAD/PSRAQ" }
  -- ⭐ D417: the VEX LOGICAL shifts, the same constructors as vpsraw/vpsrad (widened by `VShiftOp`), refereed by silicon.
  , { mnemonic := "vpsrlw", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each word of src1 shifted right LOGICALLY by the count operand's low 64 bits (unsigned; an xmm register or 16 bytes of memory at both lengths; one count for both lanes) or by imm8 (dst VEX.vvvv, src the ModRM.rm register); > 15 zeroes the word · x86isa refuses it (D417)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "vpsrld", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each dword of src1 shifted right LOGICALLY by the count operand's low 64 bits (unsigned; an xmm register or 16 bytes of memory at both lengths; one count for both lanes) or by imm8 (dst VEX.vvvv, src the ModRM.rm register); > 31 zeroes the dword · x86isa refuses it (D417)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "vpsrlq", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each qword of src1 shifted right LOGICALLY by the count operand's low 64 bits (unsigned; an xmm register or 16 bytes of memory at both lengths; one count for both lanes) or by imm8 (dst VEX.vvvv, src the ModRM.rm register); > 63 zeroes the qword · x86isa refuses it (D417)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "vpsllw", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each word of src1 shifted left LOGICALLY by the count operand's low 64 bits (unsigned; an xmm register or 16 bytes of memory at both lengths; one count for both lanes) or by imm8 (dst VEX.vvvv, src the ModRM.rm register); > 15 zeroes the word · x86isa refuses it (D417)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vpslld", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each dword of src1 shifted left LOGICALLY by the count operand's low 64 bits (unsigned; an xmm register or 16 bytes of memory at both lengths; one count for both lanes) or by imm8 (dst VEX.vvvv, src the ModRM.rm register); > 31 zeroes the dword · x86isa refuses it (D417)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vpsllq", shapes := "x,x,x · x,x,i · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each qword of src1 shifted left LOGICALLY by the count operand's low 64 bits (unsigned; an xmm register or 16 bytes of memory at both lengths; one count for both lanes) or by imm8 (dst VEX.vvvv, src the ModRM.rm register); > 63 zeroes the qword · x86isa refuses it (D417)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vaddps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): every binary32 lane by the legacy rule under MXCSR.RC; MXCSR's sticky flags ORed over all four (VEX.128) or eight (VEX.256) lanes · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPS" }
  , { mnemonic := "vsubps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): as vaddps, src1 − src · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPS" }
  , { mnemonic := "vmulps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): as vaddps, src1 × src · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPS" }
  , { mnemonic := "vpunpcklwd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the low words of each lane interleaved, src1 first · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLBW/PUNPCKLWD/PUNPCKLDQ/PUNPCKLQDQ" }
  , { mnemonic := "vpunpckhwd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the high words of each lane interleaved, src1 first · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHBW/PUNPCKHWD/PUNPCKHDQ/PUNPCKHQDQ" }
  , { mnemonic := "vpunpcklbw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the low bytes of each lane interleaved, src1 first · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLBW/PUNPCKLWD/PUNPCKLDQ/PUNPCKLQDQ" }
  , { mnemonic := "vpackuswb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): per lane, src1's eight words then src's, each signed word saturated to 0..255 · register forms only · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSWB" }
  , { mnemonic := "vpmovmskb", shapes := "r,x", note := "VEX.128 and VEX.256: the sign bit of each byte of src into a GPR, zero-extended; 16 bits, or 32 at VEX.256 (bits 31:16 from the high lane); no vector register written · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVMSKB" }
  -- ⭐ D371: VEX `vmovd`/`vmovq` (VEX.128 only), refereed by silicon (hwprobe `vexsilf`); x86isa refuses all eight.
  , { mnemonic := "vmovd", shapes := "x,r · r,x · x,m · m,x", note := "VEX.128 MOVD: r32 → xmm and m32 → xmm zero-extend to 128 and ZERO YMM bits 255:128; xmm → r32 zero-extends into r64; xmm → m32 writes 4 bytes · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVD/MOVQ" }
  , { mnemonic := "vmovq", shapes := "x,r · r,x · x,m · m,x", note := "VEX.128 MOVQ (VEX.W1 6E/7E, F3 0F 7E load, 66 0F D6 store): r64/m64 → xmm zero-extend to 128 and ZERO YMM bits 255:128; xmm → r64; xmm → m64 writes 8 bytes · the xmm,xmm form is NOT modelled · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVD/MOVQ" }
  -- ⭐ D348 (V8b): the VEX.128 and VEX.256 twins of four D335 kinds, refereed by silicon (hwprobe `vexsilb`).
  , { mnemonic := "vpmaddwd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): four dwords per lane, each two SIGNED word products of src1 and src added mod 2^32 — no saturation, all four words 8000H wrap to 80000000H · register forms (D348) and m128/m256 forms, src the memory operand, no alignment check (D350) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDWD" }
  , { mnemonic := "vpmulhrsw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each word := bits 16:1 of ((src1·src) >> 14) + 1, signed; 8000H·8000H reads 8000H · register forms (D348) and m128/m256 forms, src the memory operand, no alignment check (D350) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHRSW" }
  , { mnemonic := "vpmaddubsw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): each word the signed-saturated sum of two products, src1's bytes UNSIGNED and src's SIGNED · register forms (D348) and m128/m256 forms, src the memory operand, no alignment check (D350) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDUBSW" }
  , { mnemonic := "vpackssdw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): per lane, src1's four dwords then src's, each signed dword saturated to a signed word — at VEX.256 the low lane packs the two low lanes, never a 256-bit pack · register forms (D348) and m128/m256 forms, src the memory operand, no alignment check (D350) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSDW" }
  -- ⭐ D350 (V8c): VPBROADCASTD from xmm and from m32, refereed by silicon (hwprobe `vexsilc`).
  , { mnemonic := "vpbroadcastd", shapes := "x,x · x,m", note := "VEX.128 (four dwords; YMM bits 255:128 of dst zeroed) and VEX.256 (eight dwords): every dword := the source's low dword, from an xmm register or the 32 bits at the address, no alignment check · the GPR source is EVEX-only and not modelled · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  -- ⭐ D374: the VEX twins of eleven modelled kinds, refereed by silicon (hwprobe `vexsilg`).
  , { mnemonic := "vpaddsw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, the signed-saturated sum of src1 and src · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSW" }
  , { mnemonic := "vpmaxsw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, the SIGNED maximum of src1 and src · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSW" }
  , { mnemonic := "vpminsw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, the SIGNED minimum of src1 and src · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSW" }
  , { mnemonic := "vpsubusb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): sixteen bytes per lane, unsigned src1 minus src, 0 where src is larger · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSB" }
  , { mnemonic := "vpsadbw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): per quadword, the sum of eight unsigned byte absolute differences in its low word, bits 63:16 zeroed · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSADBW" }
  , { mnemonic := "vpmullw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, the low 16 bits of the product · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLW" }
  , { mnemonic := "vpavgb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): sixteen bytes per lane, (src1 + src + 1) >> 1 unsigned · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGB" }
  , { mnemonic := "vpsubusw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, unsigned src1 minus src, 0 where src is larger · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSW" }
  , { mnemonic := "vpmulhw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, bits 31:16 of the SIGNED product · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHW" }
  , { mnemonic := "vpmulhuw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): eight words per lane, bits 31:16 of the UNSIGNED product · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHUW" }
  , { mnemonic := "vpmuludq", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): per quadword, the UNSIGNED product of the even dwords · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULUDQ" }
  -- ⭐ D375: the VEX.256 lane insert and extract, refereed by silicon (hwprobe `vexsilh`).
  , { mnemonic := "vinserti128", shapes := "x,x,x,i · x,x,m,i", note := "VEX.256 only: dst := src1 with the 128-bit lane imm[0] replaced by src's low 128 bits (xmm or m128, no alignment check); imm[7:1] ignored · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTI128" }
  , { mnemonic := "vinsertf128", shapes := "x,x,x,i · x,x,m,i", note := "VEX.256 only: VINSERTI128's function at the FP opcode (dst := src1 with the 128-bit lane imm[0] replaced) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTF128" }
  , { mnemonic := "vextracti128", shapes := "x,x,i · m,x,i", note := "VEX.256 only: the 128-bit lane imm[0] of src, to an xmm (YMM bits 255:128 of dst zeroed) or to m128 (16 bytes, no alignment check); imm[7:1] ignored · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTI128" }
  , { mnemonic := "vextractf128", shapes := "x,x,i · m,x,i", note := "VEX.256 only: VEXTRACTI128's function at the FP opcode (the 128-bit lane imm[0], to an xmm or to m128) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTF128" }
  -- ⭐ D376: `movntdqa` (legacy SSE4.1) and the VEX.128 half-moves, refereed by silicon (hwprobe `vexsili`).
  , { mnemonic := "movntdqa", shapes := "x,m", note := "legacy SSE4.1: the 16 bytes at m128 into xmm (YMM bits 255:128 PRESERVED, a legacy write); m128 16-byte aligned, else #GP(0); the non-temporal hint is not state · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTDQA" }
  , { mnemonic := "vmovhps", shapes := "x,x,m · m,x", note := "VEX.128 only: load = src1's LOW quadword with m64 as the high one (merged with SRC1, not DEST), YMM bits 255:128 ZEROED; store = xmm's high quadword to m64; no alignment rule · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHPS" }
  , { mnemonic := "vmovhpd", shapes := "x,x,m · m,x", note := "VEX.128 only: VMOVHPS's function at the 66 prefix (the spelling is the only difference) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHPD" }
  , { mnemonic := "vmovlps", shapes := "x,x,m · m,x", note := "VEX.128 only: load = m64 as the low quadword with src1's HIGH one (merged with SRC1, not DEST), YMM bits 255:128 ZEROED; store = xmm's low quadword to m64; no alignment rule · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLPS" }
  , { mnemonic := "vmovlpd", shapes := "x,x,m · m,x", note := "VEX.128 only: VMOVLPS's function at the 66 prefix (the spelling is the only difference) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLPD" }
  -- ⭐ D379: `pabs{b,w,d}` and `pmulld`, legacy and VEX, refereed by silicon (hwprobe `vexsilj`).
  , { mnemonic := "pabsb", shapes := "x,x · x,m", note := "legacy SSSE3: each of 16 bytes := |lane| as an UNSIGNED result, so the minimum maps to itself (it wraps, never saturates); YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSB" }
  , { mnemonic := "pabsw", shapes := "x,x · x,m", note := "legacy SSSE3: each of 8 words := |lane| as an UNSIGNED result, so the minimum maps to itself (it wraps, never saturates); YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSW" }
  , { mnemonic := "pabsd", shapes := "x,x · x,m", note := "legacy SSSE3: each of 4 dwords := |lane| as an UNSIGNED result, so the minimum maps to itself (it wraps, never saturates); YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSD" }
  , { mnemonic := "pmulld", shapes := "x,x · x,m", note := "legacy SSE4.1: four dwords, the low 32 bits of each signed product; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLD" }
  , { mnemonic := "vpabsb", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PABSB's lane rule (it wraps) · register and m128/m256 forms, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSB" }
  , { mnemonic := "vpabsw", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PABSW's lane rule (it wraps) · register and m128/m256 forms, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSW" }
  , { mnemonic := "vpabsd", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PABSD's lane rule (it wraps) · register and m128/m256 forms, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSD" }
  , { mnemonic := "vpmulld", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): four dwords per lane, the low 32 bits of each signed product · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLD" }
  -- ⭐ D384 (wave E): `psubsw` · `pavgw` · `pmuldq`, legacy and VEX, refereed by silicon (hwprobe `simdc`, `vexsilk`).
  , { mnemonic := "psubsw", shapes := "x,x · x,m", note := "legacy SSE2: eight words, each the SIGNED difference saturated to [-32768, 32767]; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSW" }
  , { mnemonic := "pavgw", shapes := "x,x · x,m", note := "legacy SSE2: eight words, each (a + b + 1) >> 1 UNSIGNED, the sum in 17 bits; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGW" }
  , { mnemonic := "pmuldq", shapes := "x,x · x,m", note := "legacy SSE4.1: the even dwords (0 and 2), SIGN-extended, their full 64-bit products; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULDQ" }
  , { mnemonic := "vpsubsw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PSUBSW's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSW" }
  , { mnemonic := "vpavgw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PAVGW's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGW" }
  , { mnemonic := "vpmuldq", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMULDQ's rule per quadword · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULDQ" }
  -- ⭐ D393 (wave F): the five VEX unpacks D345 left, refereed by silicon (hwprobe `vexsill`).
  , { mnemonic := "vpunpckldq", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the low dwords of each lane interleaved, src1 first · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLBW/PUNPCKLWD/PUNPCKLDQ/PUNPCKLQDQ" }
  , { mnemonic := "vpunpcklqdq", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the low quadwords of each lane interleaved, src1 first · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLBW/PUNPCKLWD/PUNPCKLDQ/PUNPCKLQDQ" }
  , { mnemonic := "vpunpckhbw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the high bytes of each lane interleaved, src1 first · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHBW/PUNPCKHWD/PUNPCKHDQ/PUNPCKHQDQ" }
  , { mnemonic := "vpunpckhdq", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the high dwords of each lane interleaved, src1 first · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHBW/PUNPCKHWD/PUNPCKHDQ/PUNPCKHQDQ" }
  , { mnemonic := "vpunpckhqdq", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): the high quadwords of each lane interleaved, src1 first · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHBW/PUNPCKHWD/PUNPCKHDQ/PUNPCKHQDQ" }
  -- ⭐ D394 (wave G): the VEX scalar floating-point forms, refereed by silicon (hwprobe `vexsilm`).
  , { mnemonic := "vaddss", shapes := "x,x,x · x,x,m", note := "VEX.128: ADDSS on the low 32 bits of src1 and src under MXCSR.RC, bits 127:32 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSS" }
  , { mnemonic := "vaddsd", shapes := "x,x,x · x,x,m", note := "VEX.128: ADDSD on the low 64 bits of src1 and src under MXCSR.RC, bits 127:64 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSD" }
  , { mnemonic := "vsubss", shapes := "x,x,x · x,x,m", note := "VEX.128: SUBSS on the low 32 bits of src1 and src under MXCSR.RC, bits 127:32 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBSS" }
  , { mnemonic := "vsubsd", shapes := "x,x,x · x,x,m", note := "VEX.128: SUBSD on the low 64 bits of src1 and src under MXCSR.RC, bits 127:64 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBSD" }
  , { mnemonic := "vmulss", shapes := "x,x,x · x,x,m", note := "VEX.128: MULSS on the low 32 bits of src1 and src under MXCSR.RC, bits 127:32 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULSS" }
  , { mnemonic := "vmulsd", shapes := "x,x,x · x,x,m", note := "VEX.128: MULSD on the low 64 bits of src1 and src under MXCSR.RC, bits 127:64 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULSD" }
  , { mnemonic := "vdivss", shapes := "x,x,x · x,x,m", note := "VEX.128: DIVSS on the low 32 bits of src1 and src under MXCSR.RC, bits 127:32 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVSS" }
  , { mnemonic := "vdivsd", shapes := "x,x,x · x,x,m", note := "VEX.128: DIVSD on the low 64 bits of src1 and src under MXCSR.RC, bits 127:64 from src1, YMM 255:128 zeroed, MXCSR flags as legacy · no alignment check · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVSD" }
  , { mnemonic := "vmovss", shapes := "x,x,x · x,m · m,x", note := "VEX.128: x,x,x takes the low 32 bits from src and 127:32 from src1; m → x loads and zeroes 255:32; x → m writes 4 bytes; YMM 255:128 zeroed · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSS" }
  , { mnemonic := "vmovsd", shapes := "x,x,x · x,m · m,x", note := "VEX.128: x,x,x takes the low 64 bits from src and 127:64 from src1; m → x loads and zeroes 255:64; x → m writes 8 bytes; YMM 255:128 zeroed · x86isa refuses it",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSD" }
  -- ⭐ D414: D411 §1's part C at xmm, refereed by silicon (hwprobe `simdd`, `mk_simda_rows.py --set-d`).
  , { mnemonic := "pminub", shapes := "x,x · x,m", note := "legacy SSE2: sixteen bytes, each the UNSIGNED minimum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUB/PMINUW" }
  , { mnemonic := "pmaxub", shapes := "x,x · x,m", note := "legacy SSE2: sixteen bytes, each the UNSIGNED maximum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUB/PMAXUW" }
  , { mnemonic := "pminuw", shapes := "x,x · x,m", note := "legacy SSE4.1: eight words, each the UNSIGNED minimum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUB/PMINUW" }
  , { mnemonic := "pmaxuw", shapes := "x,x · x,m", note := "legacy SSE4.1: eight words, each the UNSIGNED maximum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUB/PMAXUW" }
  , { mnemonic := "pminsd", shapes := "x,x · x,m", note := "legacy SSE4.1: four dwords, each the SIGNED minimum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSD" }
  , { mnemonic := "pmaxsd", shapes := "x,x · x,m", note := "legacy SSE4.1: four dwords, each the SIGNED maximum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSD" }
  , { mnemonic := "pminud", shapes := "x,x · x,m", note := "legacy SSE4.1: four dwords, each the UNSIGNED minimum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUD" }
  , { mnemonic := "pmaxud", shapes := "x,x · x,m", note := "legacy SSE4.1: four dwords, each the UNSIGNED maximum; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUD" }
  , { mnemonic := "psignb", shapes := "x,x · x,m", note := "legacy SSSE3: sixteen bytes: DEST negated (no saturation) where SRC < 0, 0 where SRC = 0, DEST where SRC > 0; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  , { mnemonic := "psignw", shapes := "x,x · x,m", note := "legacy SSSE3: eight words, PSIGNB's rule; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  , { mnemonic := "psignd", shapes := "x,x · x,m", note := "legacy SSSE3: four dwords, PSIGNB's rule; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  -- ⭐ D414: set D's VEX twins, refereed by silicon (hwprobe `vexsiln`, `mk_vexsiln_rows.py`).
  , { mnemonic := "vpminub", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMINUB's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUB/PMINUW" }
  , { mnemonic := "vpmaxub", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMAXUB's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUB/PMAXUW" }
  , { mnemonic := "vpminuw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMINUW's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUB/PMINUW" }
  , { mnemonic := "vpmaxuw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMAXUW's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUB/PMAXUW" }
  , { mnemonic := "vpminsd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMINSD's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSD" }
  , { mnemonic := "vpmaxsd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMAXSD's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSD" }
  , { mnemonic := "vpminud", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMINUD's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUD" }
  , { mnemonic := "vpmaxud", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PMAXUD's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUD" }
  , { mnemonic := "vpsignb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PSIGNB's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  , { mnemonic := "vpsignw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PSIGNW's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  , { mnemonic := "vpsignd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PSIGND's lane rule · register and m128/m256 forms, src the memory operand, no alignment check · x86isa refuses it (D414)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSIGNB/PSIGNW/PSIGND" }
  -- ⭐ D415: D411 §1's part D, refereed by silicon (hwprobe `shufn` legacy, `vexsilo` VEX.128).
  , { mnemonic := "pinsrb", shapes := "x,r,i · x,m,i", note := "legacy SSE4.1 · the source's low byte replaces byte imm[3:0]; the other bytes kept · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB" }
  , { mnemonic := "pinsrw", shapes := "x,r,i · x,m,i", note := "legacy SSE2 · the source's low word replaces word imm[2:0]; the other words kept · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRW" }
  , { mnemonic := "pextrb", shapes := "r,x,i · m,x,i", note := "legacy SSE4.1 · byte imm[3:0] to a GPR, zero-extended to 64, or to m8 · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB" }
  , { mnemonic := "pextrw", shapes := "r,x,i · m,x,i", note := "legacy SSE2/SSE4.1 · word imm[2:0] to a GPR (0F C5 or 0F 3A 15), zero-extended to 64, or to m16 · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRW" }
  , { mnemonic := "vpinsrb", shapes := "x,x,r,i · x,x,m,i", note := "VEX.128 NDS: src1 with byte imm[3:0] replaced by the source; YMM bits 255:128 of dst zeroed · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB/PINSRD/PINSRQ" }
  , { mnemonic := "vpinsrw", shapes := "x,x,r,i · x,x,m,i", note := "VEX.128 NDS: src1 with word imm[2:0] replaced by the source; YMM bits 255:128 of dst zeroed · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRW" }
  , { mnemonic := "vpinsrd", shapes := "x,x,r,i · x,x,m,i", note := "VEX.128 NDS: src1 with dword imm[1:0] replaced by the source; YMM bits 255:128 of dst zeroed · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB/PINSRD/PINSRQ" }
  , { mnemonic := "vpinsrq", shapes := "x,x,r,i · x,x,m,i", note := "VEX.128 NDS: src1 with qword imm[0] replaced by the source; YMM bits 255:128 of dst zeroed · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB/PINSRD/PINSRQ" }
  , { mnemonic := "vpextrb", shapes := "r,x,i · m,x,i", note := "VEX.128: byte imm[3:0] to a GPR (zero-extended) or memory, as the legacy form · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB/PEXTRD/PEXTRQ" }
  , { mnemonic := "vpextrw", shapes := "r,x,i · m,x,i", note := "VEX.128: word imm[2:0] to a GPR (zero-extended) or memory, as the legacy form · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRW" }
  , { mnemonic := "vpextrd", shapes := "r,x,i · m,x,i", note := "VEX.128: dword imm[1:0] to a GPR (zero-extended) or memory, as the legacy form · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB/PEXTRD/PEXTRQ" }
  , { mnemonic := "vpextrq", shapes := "r,x,i · m,x,i", note := "VEX.128: qword imm[0] to a GPR (zero-extended) or memory, as the legacy form · x86isa refuses it (D415)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB/PEXTRD/PEXTRQ" }
  -- ⭐ D419: D409's five at xmm, refereed by silicon (hwprobe `simde`, `mk_simda_rows.py --set-e`).
  , { mnemonic := "paddsb", shapes := "x,x · x,m", note := "legacy SSE2: sixteen bytes, signed add saturated to [80H, 7FH]; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D419)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSB/PADDSW" }
  , { mnemonic := "paddusb", shapes := "x,x · x,m", note := "legacy SSE2: sixteen bytes, unsigned add saturated to FFH; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D419)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB/PADDUSW" }
  , { mnemonic := "paddusw", shapes := "x,x · x,m", note := "legacy SSE2: eight words, unsigned add saturated to FFFFH; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D419)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB/PADDUSW" }
  , { mnemonic := "psubsb", shapes := "x,x · x,m", note := "legacy SSE2: sixteen bytes, signed DEST - SRC saturated to [80H, 7FH]; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D419)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSB/PSUBSW" }
  , { mnemonic := "packsswb", shapes := "x,x · x,m", note := "legacy SSE2: DEST's eight words to the LOW eight bytes and SRC's to the high eight, each signed-saturated; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D419)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSWB/PACKSSDW" }
  -- ⭐ D420: PHADDW/PHADDD at xmm and their VEX twins, refereed by silicon (hwprobe `simdf`, `vexsilr`).
  , { mnemonic := "phaddw", shapes := "x,x · x,m", note := "legacy SSSE3: DEST's four adjacent word pairs summed to the LOW four words, SRC's to the high four, wrapping; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D420)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHADDW/PHADDD" }
  , { mnemonic := "phaddd", shapes := "x,x · x,m", note := "legacy SSSE3: DEST's two adjacent dword pairs summed to the LOW two dwords, SRC's to the high two, wrapping; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D420)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHADDW/PHADDD" }
  , { mnemonic := "vphaddw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (each 128-bit lane from the sources' same lane): PHADDW's rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D420)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHADDW/PHADDD" }
  , { mnemonic := "vphaddd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (each 128-bit lane from the sources' same lane): PHADDD's rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D420)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHADDW/PHADDD" }
  -- ⭐ D421: the non-temporal stores, refereed by silicon (hwprobe `vexsils`, `mk_vexsils_rows.py`).
  , { mnemonic := "movntdq", shapes := "m,x", note := "legacy SSE2, store only: the 16 bytes of xmm to m128; m128 16-byte aligned, else #GP(0); the non-temporal hint is not state · x86isa refuses it (D421)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTDQ" }
  , { mnemonic := "movntps", shapes := "m,x", note := "legacy SSE, store only: movntdq's store at 0F 2B; m128 16-byte aligned, else #GP(0) · x86isa refuses it (D421)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTPS" }
  , { mnemonic := "vmovntdq", shapes := "m,x", note := "VEX.128 (16 bytes, 16-aligned) and VEX.256 (32 bytes, 32-aligned), store only, else #GP(0) · x86isa refuses it (D421)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTDQ" }
  , { mnemonic := "vmovntps", shapes := "m,x", note := "VEX.128 (16 bytes, 16-aligned) and VEX.256 (32 bytes, 32-aligned), store only, else #GP(0) · x86isa refuses it (D421)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTPS" }
  -- ⭐ D422: the VEX twins of D419's five, refereed by silicon (hwprobe `vexsilt`, `mk_vexsilt_rows.py`).
  , { mnemonic := "vpaddsb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PADDSB's rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D422)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSB/PADDSW" }
  , { mnemonic := "vpaddusb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PADDUSB's rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D422)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB/PADDUSW" }
  , { mnemonic := "vpaddusw", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PADDUSW's rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D422)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB/PADDUSW" }
  , { mnemonic := "vpsubsb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PSUBSB's rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D422)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSB/PSUBSW" }
  , { mnemonic := "vpacksswb", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): PACKSSWB (each lane's two sources packed into that lane)'s rule with SRC1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D422)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSWB/PACKSSDW" }
  -- ⭐ D423: the `0F 70` group at VEX, refereed by silicon (hwprobe `vexsilu`, `mk_vexsilu_rows.py`).
  , { mnemonic := "vpshufd", shapes := "x,x,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same imm8 on each 128-bit lane): the legacy PSHUFD on src (dword j := src dword imm8[2j+1:2j]) · register form only · x86isa refuses it (D423)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFD" }
  , { mnemonic := "vpshuflw", shapes := "x,x,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same imm8 on each 128-bit lane): the legacy PSHUFLW on src, per lane (the low four words permuted, the high quadword copied) · register form only · x86isa refuses it (D423)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFLW" }
  , { mnemonic := "vpshufhw", shapes := "x,x,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same imm8 on each 128-bit lane): the legacy PSHUFHW on src, per lane (the high four words permuted, the low quadword copied) · register form only · x86isa refuses it (D423)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFHW" }
  -- ⭐ D424: vpermq and the immediate blends, refereed by silicon (hwprobe `vexsilv`, `mk_vexsilv_rows.py`).
  , { mnemonic := "vpermq", shapes := "y,y,i · y,m,i", note := "VEX.256 only: quadword i of dst := quadword imm8[2i+1:2i] of the whole 256-bit src, ACROSS lanes · register and m256 forms, unaligned allowed · x86isa refuses it (D424)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMQ" }
  , { mnemonic := "vpblendd", shapes := "x,x,x,i · x,x,m,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: dword i := imm8[i] ? src2 : src1, the high lane reading imm8[7:4] · register and memory second source, unaligned allowed · x86isa refuses it (D424, D609)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBLENDD" }
  , { mnemonic := "vpblendw", shapes := "x,x,x,i · x,x,m,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same imm8 on each 128-bit lane): word i := imm8[i mod 8] ? src2 : src1 · register and memory second source, unaligned allowed · x86isa refuses it (D424, D609)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PBLENDW" }
  -- ⭐ D425: the AVX2 broadcasts, refereed by silicon (hwprobe `vexsilw`, `mk_vexsilw_rows.py`).
  , { mnemonic := "vpbroadcastb", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: every byte := the source's low byte, from an xmm register or the byte at the address · x86isa refuses it (D425)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vpbroadcastw", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: every word := the source's low word, from an xmm register or the 2 bytes at the address, unaligned allowed · x86isa refuses it (D425)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vpbroadcastq", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: every quadword := the source's low quadword, from an xmm register or the 8 bytes at the address, unaligned allowed · x86isa refuses it (D425)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vbroadcasti128", shapes := "y,m", note := "VEX.256 only, memory only: both 128-bit lanes of dst := the 16 bytes at the address, unaligned allowed · x86isa refuses it (D425)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vbroadcastf128", shapes := "y,m", note := "VEX.256 only, memory only: VBROADCASTI128's bit function at opcode 1A, both lanes := the 16 bytes at the address · x86isa refuses it (D425)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  -- ⭐ D426: the 128-bit lane selects, refereed by silicon (hwprobe `vexsilx`, `mk_vexsilx_rows.py`).
  , { mnemonic := "vperm2i128", shapes := "y,y,y,i · y,y,m,i", note := "VEX.256 only: each 128-bit lane of dst := one of src1's or src2's two lanes (imm8[1:0] low, imm8[5:4] high), zeroed by imm8[3] / imm8[7] · register and m256 forms, unaligned allowed · x86isa refuses it (D426)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERM2I128" }
  , { mnemonic := "vperm2f128", shapes := "y,y,y,i · y,y,m,i", note := "VEX.256 only: VPERM2I128's bit function at opcode 06 · register and m256 forms, unaligned allowed · x86isa refuses it (D426)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERM2F128" }
  -- ⭐ D427: the extension moves, legacy then VEX, refereed by silicon (hwprobe `vexsily`, `mk_vexsily_rows.py`).
  , { mnemonic := "pmovzxbw", shapes := "x,x · x,m", note := "legacy SSE4.1: 8 words, each := the source's byte, zero-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "pmovzxbd", shapes := "x,x · x,m", note := "legacy SSE4.1: 4 dwords, each := the source's byte, zero-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "pmovzxbq", shapes := "x,x · x,m", note := "legacy SSE4.1: 2 quadwords, each := the source's byte, zero-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "pmovzxwd", shapes := "x,x · x,m", note := "legacy SSE4.1: 4 dwords, each := the source's word, zero-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "pmovzxwq", shapes := "x,x · x,m", note := "legacy SSE4.1: 2 quadwords, each := the source's word, zero-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "pmovzxdq", shapes := "x,x · x,m", note := "legacy SSE4.1: 2 quadwords, each := the source's dword, zero-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "pmovsxbw", shapes := "x,x · x,m", note := "legacy SSE4.1: 8 words, each := the source's byte, sign-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "pmovsxbd", shapes := "x,x · x,m", note := "legacy SSE4.1: 4 dwords, each := the source's byte, sign-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "pmovsxbq", shapes := "x,x · x,m", note := "legacy SSE4.1: 2 quadwords, each := the source's byte, sign-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "pmovsxwd", shapes := "x,x · x,m", note := "legacy SSE4.1: 4 dwords, each := the source's word, sign-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "pmovsxwq", shapes := "x,x · x,m", note := "legacy SSE4.1: 2 quadwords, each := the source's word, sign-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "pmovsxdq", shapes := "x,x · x,m", note := "legacy SSE4.1: 2 quadwords, each := the source's dword, sign-extended; YMM bits 255:128 PRESERVED; memory form, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovzxbw", shapes := "x,x · x,m", note := "VEX.128 (8 words; YMM bits 255:128 of dst zeroed) and VEX.256 (16, NOT per lane): each word := the source's byte, zero-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxbd", shapes := "x,x · x,m", note := "VEX.128 (4 dwords; YMM bits 255:128 of dst zeroed) and VEX.256 (8, NOT per lane): each dword := the source's byte, zero-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxbq", shapes := "x,x · x,m", note := "VEX.128 (2 quadwords; YMM bits 255:128 of dst zeroed) and VEX.256 (4, NOT per lane): each quadword := the source's byte, zero-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxwd", shapes := "x,x · x,m", note := "VEX.128 (4 dwords; YMM bits 255:128 of dst zeroed) and VEX.256 (8, NOT per lane): each dword := the source's word, zero-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxwq", shapes := "x,x · x,m", note := "VEX.128 (2 quadwords; YMM bits 255:128 of dst zeroed) and VEX.256 (4, NOT per lane): each quadword := the source's word, zero-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxdq", shapes := "x,x · x,m", note := "VEX.128 (2 quadwords; YMM bits 255:128 of dst zeroed) and VEX.256 (4, NOT per lane): each quadword := the source's dword, zero-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovsxbw", shapes := "x,x · x,m", note := "VEX.128 (8 words; YMM bits 255:128 of dst zeroed) and VEX.256 (16, NOT per lane): each word := the source's byte, sign-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxbd", shapes := "x,x · x,m", note := "VEX.128 (4 dwords; YMM bits 255:128 of dst zeroed) and VEX.256 (8, NOT per lane): each dword := the source's byte, sign-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxbq", shapes := "x,x · x,m", note := "VEX.128 (2 quadwords; YMM bits 255:128 of dst zeroed) and VEX.256 (4, NOT per lane): each quadword := the source's byte, sign-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxwd", shapes := "x,x · x,m", note := "VEX.128 (4 dwords; YMM bits 255:128 of dst zeroed) and VEX.256 (8, NOT per lane): each dword := the source's word, sign-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxwq", shapes := "x,x · x,m", note := "VEX.128 (2 quadwords; YMM bits 255:128 of dst zeroed) and VEX.256 (4, NOT per lane): each quadword := the source's word, sign-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxdq", shapes := "x,x · x,m", note := "VEX.128 (2 quadwords; YMM bits 255:128 of dst zeroed) and VEX.256 (4, NOT per lane): each quadword := the source's dword, sign-extended · register and memory forms, no alignment check · x86isa refuses it (D427)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  -- ⭐ D428: the cheap remainder, refereed by silicon (hwprobe `vexsilz`, `mk_vexsilz_rows.py`).
  , { mnemonic := "vshufpd", shapes := "x,x,x,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: SHUFPD's rule with src1 as DEST, the high lane reading imm8[3:2] · register form only · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHUFPD" }
  , { mnemonic := "vunpcklps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): UNPCKLPS's rule with src1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKLPS" }
  , { mnemonic := "vunpckhps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): UNPCKHPS's rule with src1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKHPS" }
  , { mnemonic := "vunpcklpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): UNPCKLPD's rule with src1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKLPD" }
  , { mnemonic := "vunpckhpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the same function per 128-bit lane): UNPCKHPD's rule with src1 as DEST · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UNPCKHPD" }
  , { mnemonic := "vmovshdup", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (per 128-bit lane): dword j := src dword (j | 1) · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSHDUP" }
  , { mnemonic := "vmovsldup", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (per 128-bit lane): dword j := src dword (j & ~1) · register and m128/m256 forms, unaligned allowed · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSLDUP" }
  , { mnemonic := "movshdup", shapes := "x,x · x,m", note := "legacy SSE3: dword j := src dword (j | 1); YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSHDUP" }
  , { mnemonic := "movsldup", shapes := "x,x · x,m", note := "legacy SSE3: dword j := src dword (j & ~1); YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSLDUP" }
  , { mnemonic := "lddqu", shapes := "x,m", note := "legacy SSE3, memory only: an unaligned 16-byte load, movdqu's value; YMM bits 255:128 PRESERVED · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LDDQU" }
  , { mnemonic := "vlddqu", shapes := "x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (32 bytes), memory only: an unaligned load · x86isa refuses it (D428)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LDDQU" }
  -- ⭐ D429: the variable blends, refereed by silicon (hwprobe `vexsilaa`, `mk_vexsilaa_rows.py`).
  , { mnemonic := "vpblendvb", shapes := "x,x,x,x · x,x,m,x", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (per 128-bit lane): byte i := the mask register's byte i has its top bit set ? src2 : src1 (mask named by imm8[7:4]) · register and memory second source, unaligned allowed · x86isa refuses it (D429, D609)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBLENDVB" }
  , { mnemonic := "vblendvps", shapes := "x,x,x,x · x,x,m,x", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (per 128-bit lane): dword i := the mask register's dword i has its top bit set ? src2 : src1 (mask named by imm8[7:4]) · register and memory second source, unaligned allowed · x86isa refuses it (D429, D609)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBLENDVPS" }
  , { mnemonic := "vblendvpd", shapes := "x,x,x,x · x,x,m,x", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (per 128-bit lane): quadword i := the mask register's quadword i has its top bit set ? src2 : src1 (mask named by imm8[7:4]) · register and memory second source, unaligned allowed · x86isa refuses it (D429, D609)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBLENDVPD" }
  -- ⭐ D430 part A: existing functions at new shapes, refereed by silicon (hwprobe `vexsilab`, `mk_vexsilab_rows.py`).
  , { mnemonic := "vbroadcastss", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: every dword := the source's low dword, from an xmm register or the 4 bytes at the address, unaligned allowed · x86isa refuses it (D430)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vbroadcastsd", shapes := "x,x · x,m", note := "VEX.256 only: every quadword := the source's low quadword, from an xmm register or the 8 bytes at the address, unaligned allowed · x86isa refuses it (D430)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "pblendw", shapes := "x,x,i", note := "legacy SSE4.1: word i := imm8[i] ? src : dst; YMM bits 255:128 PRESERVED · register form only · x86isa refuses it (D430)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PBLENDW" }
  , { mnemonic := "vblendps", shapes := "x,x,x,i · x,x,m,i", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (the high lane reads imm8[7:4]): dword i := imm8[i] ? src2 : src1 · register and memory second source, unaligned allowed · x86isa refuses it (D430, D609)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A BLENDPS" }
  -- ⭐ D431 part B, refereed by silicon (hwprobe `vexsilac`, `mk_vexsilac_rows.py`).
  , { mnemonic := "vpermd", shapes := "x,x,x · x,x,m", note := "VEX.256 only: dword i := src's dword (idx dword i & 7) over all 256 bits, idx = VEX.vvvv · register and m256 forms, unaligned allowed · x86isa refuses it (D431)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMD" }
  , { mnemonic := "vpermps", shapes := "x,x,x · x,x,m", note := "VEX.256 only: VPERMD's rule under the FP spelling · register and m256 forms, unaligned allowed · x86isa refuses it (D431)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMPS" }
  , { mnemonic := "vpermilps", shapes := "x,x,x · x,x,m", note := "the VARIABLE form, VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: per 128-bit lane, dword i := src1's dword (src2 dword i & 3) · register and memory forms, unaligned allowed · x86isa refuses it (D431)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMILPS" }
  , { mnemonic := "vpackusdw", shapes := "x,x,x", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (per 128-bit lane): src1's then src2's dwords as words, signed saturated to unsigned · register form only · x86isa refuses it (D431)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSDW" }
  , { mnemonic := "packusdw", shapes := "x,x · x,m", note := "legacy SSE4.1: dst's then src's dwords as words, signed saturated to unsigned; YMM bits 255:128 PRESERVED; m 16-byte aligned, else #GP(0) · x86isa refuses it (D431)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSDW" }
  -- ⭐ D432 part A, refereed by silicon (hwprobe `mxcsr`, `mk_mxcsr_rows.py`, set AD).
  , { mnemonic := "vldmxcsr", shapes := "m", note := "VEX.L0, vvvv 1111b: MXCSR := m32, all 32 bits, no alignment rule · bit 16 or any of 31:18 set is #GP(0) · bit 17 alone REFUSED (vendor-dependent, D432 §9) · x86isa refuses it (D432)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A LDMXCSR" }
  , { mnemonic := "vstmxcsr", shapes := "m32(w)", note := "VEX.L0, vvvv 1111b: m32 := MXCSR, four bytes, no alignment rule · x86isa refuses it (D432)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B STMXCSR" }
  -- ⭐ D433 (part B of D432's re-rank), refereed by silicon alone (hwprobe `movmsk`, `mk_movmsk_rows.py`, set AE):
  -- x86isa STALLS on all six forms (no RIP write; it reads the source from ModRM.reg), so no differential record exists.
  , { mnemonic := "movmskps", shapes := "r,x", note := "legacy SSE: bit i of r32 := the sign bit of src's dword i (4 lanes), bits 31:4 zero, the 32-bit write zero-extends to 64; the sign is READ, so NaN, infinity, a denormal and -0.0 give theirs; no flag, no MXCSR bit · x86isa stalls on it (D433)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVMSKPS" }
  , { mnemonic := "movmskpd", shapes := "r,x", note := "legacy SSE2: bit i of r32 := the sign bit of src's qword i (2 lanes), bits 31:2 zero, the 32-bit write zero-extends to 64; the sign is READ; no flag, no MXCSR bit · x86isa stalls on it (D433)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVMSKPD" }
  , { mnemonic := "vmovmskps", shapes := "r,x", note := "VEX.128 (4 dword signs from the low 128 bits only) and VEX.256 (8, bits 7:4 from the high lane), vvvv 1111b; into r32, zero-extended to 64 · x86isa stalls on it (D433)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVMSKPS" }
  , { mnemonic := "vmovmskpd", shapes := "r,x", note := "VEX.128 (2 qword signs from the low 128 bits only) and VEX.256 (4, bits 3:2 from the high lane), vvvv 1111b; into r32, zero-extended to 64 · x86isa stalls on it (D433)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVMSKPD" }
  -- ⭐ D434, refereed by silicon alone (hwprobe `vexfp`, `mk_vexfp_rows.py`, set AF): x86isa refuses all of them (D434 §1).
  , { mnemonic := "addsubps", shapes := "x,x", note := "legacy SSE3: lane i := dst[i] - src[i] for even i, dst[i] + src[i] for odd i (4 binary32 lanes), rounded under MXCSR.RC, LANE-OR flags; YMM bits 255:128 PRESERVED; register form only · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSUBPS" }
  , { mnemonic := "addsubpd", shapes := "x,x", note := "legacy SSE3: lane 0 := dst - src, lane 1 := dst + src (binary64), rounded under MXCSR.RC, LANE-OR flags; YMM bits 255:128 PRESERVED; register form only · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSUBPD" }
  , { mnemonic := "vaddsubps", shapes := "x,x,x", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (eight lanes): subtract on even lanes, add on odd, rounded under MXCSR.RC, LANE-OR flags · register forms only · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSUBPS" }
  , { mnemonic := "vaddsubpd", shapes := "x,x,x", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (four lanes): subtract on even lanes, add on odd, binary64 · register forms only · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDSUBPD" }
  , { mnemonic := "vcomiss", shapes := "x,x · x,m", note := "VEX.LIG, vvvv 1111b: COMISS's rule (ZF PF CF from the ordered compare of the low binary32 lanes, OF SF AF cleared; IE on a QNaN or an SNaN; DE); no vector register written; m32 unaligned allowed · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A COMISS" }
  , { mnemonic := "vcomisd", shapes := "x,x · x,m", note := "VEX.LIG, vvvv 1111b: COMISD's rule (binary64), IE on a QNaN or an SNaN; no vector register written · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A COMISD" }
  , { mnemonic := "vucomiss", shapes := "x,x · x,m", note := "VEX.LIG, vvvv 1111b: UCOMISS's rule, IE on an SNaN only; no vector register written · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UCOMISS" }
  , { mnemonic := "vucomisd", shapes := "x,x · x,m", note := "VEX.LIG, vvvv 1111b: UCOMISD's rule (binary64), IE on an SNaN only; no vector register written · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B UCOMISD" }
  , { mnemonic := "vaddpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: per binary64 lane src1 + src2, rounded under MXCSR.RC, LANE-OR flags · m128/m256 unaligned allowed · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPD" }
  , { mnemonic := "vsubpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: per binary64 lane src1 - src2 · m128/m256 unaligned allowed · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPD" }
  , { mnemonic := "vmulpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256: per binary64 lane src1 × src2 · m128/m256 unaligned allowed · x86isa refuses it (D434)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPD" }
  -- ⭐ D435, refereed by silicon alone (hwprobe `fma`, `mk_fma_rows.py`, set AG): x86isa refuses every FMA3 form while the C4
  -- prefix and the VEX 0F38 map are live (D435 §1). One row per mnemonic; the rule is `SoftFloat.ffma` (one rounding).
  , { mnemonic := "vfmadd132ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD132PS" }
  , { mnemonic := "vfmadd132pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD132PD" }
  , { mnemonic := "vfmadd132ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD132SS" }
  , { mnemonic := "vfmadd132sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD132SD" }
  , { mnemonic := "vfmadd213ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213PS" }
  , { mnemonic := "vfmadd213pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213PD" }
  , { mnemonic := "vfmadd213ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213SS" }
  , { mnemonic := "vfmadd213sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213SD" }
  , { mnemonic := "vfmadd231ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231PS" }
  , { mnemonic := "vfmadd231pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231PD" }
  , { mnemonic := "vfmadd231ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231SS" }
  , { mnemonic := "vfmadd231sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231SD" }
  , { mnemonic := "vfmsub132ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB132PS" }
  , { mnemonic := "vfmsub132pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB132PD" }
  , { mnemonic := "vfmsub132ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB132SS" }
  , { mnemonic := "vfmsub132sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB132SD" }
  , { mnemonic := "vfmsub213ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213PS" }
  , { mnemonic := "vfmsub213pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213PD" }
  , { mnemonic := "vfmsub213ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213SS" }
  , { mnemonic := "vfmsub213sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213SD" }
  , { mnemonic := "vfmsub231ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231PS" }
  , { mnemonic := "vfmsub231pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231PD" }
  , { mnemonic := "vfmsub231ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231SS" }
  , { mnemonic := "vfmsub231sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231SD" }
  , { mnemonic := "vfnmadd132ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD132PS" }
  , { mnemonic := "vfnmadd132pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD132PD" }
  , { mnemonic := "vfnmadd132ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD132SS" }
  , { mnemonic := "vfnmadd132sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD132SD" }
  , { mnemonic := "vfnmadd213ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213PS" }
  , { mnemonic := "vfnmadd213pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213PD" }
  , { mnemonic := "vfnmadd213ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213SS" }
  , { mnemonic := "vfnmadd213sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213SD" }
  , { mnemonic := "vfnmadd231ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231PS" }
  , { mnemonic := "vfnmadd231pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231PD" }
  , { mnemonic := "vfnmadd231ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231SS" }
  , { mnemonic := "vfnmadd231sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231SD" }
  , { mnemonic := "vfnmsub132ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB132PS" }
  , { mnemonic := "vfnmsub132pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB132PD" }
  , { mnemonic := "vfnmsub132ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB132SS" }
  , { mnemonic := "vfnmsub132sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB132SD" }
  , { mnemonic := "vfnmsub213ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB213PS" }
  , { mnemonic := "vfnmsub213pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB213PD" }
  , { mnemonic := "vfnmsub213ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB213SS" }
  , { mnemonic := "vfnmsub213sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB213SD" }
  , { mnemonic := "vfnmsub231ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB231PS" }
  , { mnemonic := "vfnmsub231pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB231PD" }
  , { mnemonic := "vfnmsub231ss", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB231SS" }
  , { mnemonic := "vfnmsub231sd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), low lane, dst 127:w kept · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB231SD" }
  , { mnemonic := "vfmaddsub132ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB132PS" }
  , { mnemonic := "vfmaddsub132pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB132PD" }
  , { mnemonic := "vfmaddsub213ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB213PS" }
  , { mnemonic := "vfmaddsub213pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB213PD" }
  , { mnemonic := "vfmaddsub231ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB231PS" }
  , { mnemonic := "vfmaddsub231pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB231PD" }
  , { mnemonic := "vfmsubadd132ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD132PS" }
  , { mnemonic := "vfmsubadd132pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD132PD" }
  , { mnemonic := "vfmsubadd213ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD213PS" }
  , { mnemonic := "vfmsubadd213pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD213PD" }
  , { mnemonic := "vfmsubadd231ps", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD231PS" }
  , { mnemonic := "vfmsubadd231pd", shapes := "x,x,x · x,x,m", note := "FMA3, one rounding (SDM Vol. 1 Table 14-17), VEX.128 and VEX.256, LANE-OR flags · x86isa refuses it (D435)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD231PD" }
  -- ⭐ D436, refereed by silicon alone (hwprobe `cmp`, `cvt`; mk_cmp_rows.py set AH, mk_cvt_rows.py set AI): x86isa refuses every
  -- VEX compare, every packed int<->float conversion and every VEX scalar twin (D436 §1). One row per mnemonic the AST expresses.
  , { mnemonic := "vcmpeqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 0 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 0 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 0 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpeqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 0 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpltps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 1 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpltpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 1 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpltss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 1 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpltsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 1 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpleps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 2 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmplepd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 2 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpless", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 2 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmplesd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 2 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpunordps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 3 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpunordpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 3 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpunordss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 3 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpunordsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 3 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpneqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 4 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 4 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 4 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpneqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 4 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpnltps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 5 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnltpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 5 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnltss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 5 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpnltsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 5 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpnleps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 6 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnlepd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 6 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnless", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 6 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpnlesd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 6 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpordps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 7 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpordpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 7 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpordss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 7 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpordsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 7 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpeq_uqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 8 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeq_uqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 8 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeq_uqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 8 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpeq_uqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 8 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpngeps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 9 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpngepd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 9 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpngess", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 9 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpngesd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 9 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpngtps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 10 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpngtpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 10 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpngtss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 10 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpngtsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 10 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpfalseps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 11 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpfalsepd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 11 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpfalsess", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 11 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpfalsesd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 11 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpneq_oqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 12 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneq_oqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 12 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneq_oqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 12 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpneq_oqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 12 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpgeps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 13 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpgepd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 13 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpgess", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 13 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpgesd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 13 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpgtps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 14 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpgtpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 14 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpgtss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 14 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpgtsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 14 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmptrueps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 15 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmptruepd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 15 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmptruess", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 15 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmptruesd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 15 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpeq_osps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 16 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeq_ospd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 16 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeq_osss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 16 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpeq_ossd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 16 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmplt_oqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 17 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmplt_oqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 17 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmplt_oqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 17 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmplt_oqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 17 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmple_oqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 18 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmple_oqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 18 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmple_oqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 18 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmple_oqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 18 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpunord_sps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 19 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpunord_spd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 19 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpunord_sss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 19 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpunord_ssd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 19 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpneq_usps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 20 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneq_uspd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 20 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneq_usss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 20 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpneq_ussd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 20 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpnlt_uqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 21 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnlt_uqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 21 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnlt_uqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 21 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpnlt_uqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 21 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpnle_uqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 22 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnle_uqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 22 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnle_uqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 22 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpnle_uqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 22 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpord_sps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 23 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpord_spd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 23 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpord_sss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 23 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpord_ssd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 23 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpeq_usps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 24 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeq_uspd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 24 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeq_usss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 24 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpeq_ussd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 24 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpnge_uqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 25 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnge_uqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 25 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnge_uqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 25 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpnge_uqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 25 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpngt_uqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 26 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpngt_uqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 26 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpngt_uqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 26 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpngt_uqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 26 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpfalse_osps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 27 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpfalse_ospd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 27 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpfalse_osss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 27 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpfalse_ossd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 27 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpneq_osps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 28 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneq_ospd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 28 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneq_osss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 28 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpneq_ossd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 28 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpge_oqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 29 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpge_oqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 29 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpge_oqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 29 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpge_oqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 29 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmpgt_oqps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 30 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpgt_oqpd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 30 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpgt_oqss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 30 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmpgt_oqsd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 30 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "vcmptrue_usps", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 31 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmptrue_uspd", shapes := "x,x,x · x,x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256, predicate 31 (imm8 4:0, SDM Table 1-2 by cmpHolds): each lane all ones or zero, LANE-OR IE/DE · m128/m256 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmptrue_usss", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 31 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m32 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSS" }
  , { mnemonic := "vcmptrue_ussd", shapes := "x,x,x · x,x,m", note := "VEX.LIG predicate 31 (imm8 4:0, SDM Table 1-2 by cmpHolds): the low lane all ones or zero, bits 127:w from SRC1, YMM 255:128 zeroed; IE on an SNaN or a signalling QNaN, DE; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPSD" }
  , { mnemonic := "cvtdq2ps", shapes := "x,x · x,m", note := "legacy: int32 -> binary32 under MXCSR.RC, PE, LANE-OR flags; YMM bits 255:128 PRESERVED; m128 16-byte aligned, else #GP(0) · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PS" }
  , { mnemonic := "cvtps2dq", shapes := "x,x · x,m", note := "legacy: binary32 -> int32 under MXCSR.RC, IE and 80000000H on a NaN, an infinity or an out-of-range ROUNDED value, PE, no DE, LANE-OR flags; YMM bits 255:128 PRESERVED; m128 16-byte aligned, else #GP(0) · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2DQ" }
  , { mnemonic := "cvttps2dq", shapes := "x,x · x,m", note := "legacy: binary32 -> int32 truncated, IE and 80000000H out of range, PE, no DE, LANE-OR flags; YMM bits 255:128 PRESERVED; m128 16-byte aligned, else #GP(0) · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTPS2DQ" }
  , { mnemonic := "cvtdq2pd", shapes := "x,x · x,m", note := "legacy: the two low int32 -> binary64, exact, LANE-OR flags; YMM bits 255:128 PRESERVED; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PD" }
  , { mnemonic := "cvttpd2dq", shapes := "x,x · x,m", note := "legacy: two binary64 -> int32 truncated into bits 63:0, bits 127:64 ZEROED, IE/PE, LANE-OR flags; YMM bits 255:128 PRESERVED; m128 16-byte aligned, else #GP(0) · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTPD2DQ" }
  , { mnemonic := "vcvtdq2ps", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): int32 -> binary32 under MXCSR.RC, PE, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PS" }
  , { mnemonic := "vcvtps2dq", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): binary32 -> int32 under MXCSR.RC, IE and 80000000H on a NaN, an infinity or an out-of-range ROUNDED value, PE, no DE, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2DQ" }
  , { mnemonic := "vcvttps2dq", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): binary32 -> int32 truncated, IE and 80000000H out of range, PE, no DE, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTPS2DQ" }
  , { mnemonic := "vcvtdq2pd", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): the two low int32 -> binary64, exact, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PD" }
  , { mnemonic := "vcvttpd2dq", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): two binary64 -> int32 truncated into bits 63:0, bits 127:64 ZEROED, IE/PE, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTPD2DQ" }
  , { mnemonic := "vcvtps2pd", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): the two low binary32 -> binary64, exact, IE on an SNaN, DE, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2PD" }
  , { mnemonic := "vcvtpd2ps", shapes := "x,x · x,m", note := "VEX.128 (YMM bits 255:128 of dst zeroed) and VEX.256 (256 -> 256, or 128 -> 256 widening, or 256 -> 128 narrowing with 255:128 zeroed): two binary64 -> binary32 under MXCSR.RC into bits 63:0, bits 127:64 ZEROED, LANE-OR flags; no alignment rule · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPD2PS" }
  , { mnemonic := "vcvtsi2sdl", shapes := "x,x,r", note := "VEX.LIG, VEX.W0: an int32 -> binary64 under MXCSR.RC (CVTSI2SD's rule), bits 127:w from SRC1, YMM 255:128 zeroed; PE · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SD" }
  , { mnemonic := "vcvtsi2sdq", shapes := "x,x,r", note := "VEX.LIG, VEX.W1: an int64 -> binary64 under MXCSR.RC (CVTSI2SD's rule), bits 127:w from SRC1, YMM 255:128 zeroed; PE · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SD" }
  , { mnemonic := "vcvtsi2ssl", shapes := "x,x,r", note := "VEX.LIG, VEX.W0: an int32 -> binary32 under MXCSR.RC (CVTSI2SS's rule), bits 127:w from SRC1, YMM 255:128 zeroed; PE · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SS" }
  , { mnemonic := "vcvtsi2ssq", shapes := "x,x,r", note := "VEX.LIG, VEX.W1: an int64 -> binary32 under MXCSR.RC (CVTSI2SS's rule), bits 127:w from SRC1, YMM 255:128 zeroed; PE · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSI2SS" }
  , { mnemonic := "vcvtsd2ss", shapes := "x,x,x · x,x,m", note := "VEX.LIG: CVTSD2SS's rule (binary64 -> binary32 under MXCSR.RC, OE/UE/PE/IE/DE), bits 127:32 from SRC1, YMM 255:128 zeroed; m64 unaligned allowed · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSD2SS" }
  , { mnemonic := "vcvtss2sd", shapes := "x,x,x", note := "VEX.LIG: CVTSS2SD's rule (binary32 -> binary64, exact, IE on an SNaN, DE), bits 127:64 from SRC1, YMM 255:128 zeroed; register form only · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTSS2SD" }
  , { mnemonic := "vcvttsd2si", shapes := "r,x", note := "VEX.LIG, vvvv 1111b: CVTTSD2SI exactly (truncated into r32 zero-extended or r64 by VEX.W, IE and the indefinite, PE); register form only · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTSD2SI" }
  , { mnemonic := "vcvttss2si", shapes := "r,x", note := "VEX.LIG, vvvv 1111b: CVTTSS2SI exactly (truncated into r32 zero-extended or r64 by VEX.W, IE and the indefinite, PE); register form only · x86isa refuses it (D436)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTSS2SI" }
  -- ⭐ D437 part B, refereed by silicon alone (hwprobe `resid`, `resfp`; mk_resid_rows.py set AK1, mk_resfp_rows.py set AK2):
  -- x86isa refuses every form below under both CR4 arms (D437 §1). One row per mnemonic, in the re-rank's order (D437 §0).
  , { mnemonic := "vpermpd", shapes := "y,y,i", note := "VEX.256.W1: VPERMQ's selection, DEST.q[i] := SRC.q[imm8 2i+1:2i] across both lanes; register form only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMPD" }
  , { mnemonic := "vzeroall", shapes := "no operands", note := "VEX.256: all 256 bits of YMM0-15 zeroed, every other bit of state kept, no flag written · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VZEROALL" }
  , { mnemonic := "vmovhlps", shapes := "x,x,x", note := "VEX.128: DEST[63:0] := SRC2[127:64], DEST[127:64] := SRC1[127:64], YMM 255:128 zeroed · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHLPS" }
  , { mnemonic := "vextractps", shapes := "m,x,i · r,x,i", note := "VEX.128, vvvv 1111b: the dword at imm8 1:0 (7:2 ignored), four bytes to m32 (no alignment) or r32 zero-extended; VPEXTRD's bits · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A EXTRACTPS" }
  , { mnemonic := "vmovlhps", shapes := "x,x,x", note := "VEX.128: DEST[63:0] := SRC1[63:0], DEST[127:64] := SRC2[63:0], YMM 255:128 zeroed · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLHPS" }
  , { mnemonic := "vptest", shapes := "x,x · y,y", note := "VEX.128 / VEX.256: ZF := (SRC AND DEST) = 0, CF := (SRC AND NOT DEST) = 0 over all 128 / 256 bits, AF OF PF SF cleared, no register written; register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PTEST" }
  , { mnemonic := "vhaddps", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256 per half: adjacent binary32 pairs of SRC1 then SRC2 added under MXCSR.RC, the LOW element first (silicon, D437 §9), LANE-OR; register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A HADDPS" }
  , { mnemonic := "vminps", shapes := "x,x,x · y,y,y · y,y,m", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: MINPS's lane rule with SRC1 first (the SOURCE on a NaN or two zeros), IE on any NaN, DE, LANE-OR over both halves; m256 unaligned allowed · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPS" }
  , { mnemonic := "vminpd", shapes := "x,x,x · y,y,y · y,y,m", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: MINPD's lane rule with SRC1 first (the SOURCE on a NaN or two zeros), IE on any NaN, DE, LANE-OR over both halves; m256 unaligned allowed · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPD" }
  , { mnemonic := "vpsravd", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: each dword of SRC1 shifted right arithmetically by its own dword count, read whole (above 31: the sign fill); register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSRAVD" }
  , { mnemonic := "ptest", shapes := "x,x", note := "ZF := (SRC AND DEST) = 0, CF := (SRC AND NOT DEST) = 0, AF OF PF SF cleared, no register written; register form only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PTEST" }
  , { mnemonic := "haddps", shapes := "x,x", note := "adjacent binary32 pairs of DEST then SRC added under MXCSR.RC, the LOW element first (silicon, D437 §9), LANE-OR; YMM 255:128 PRESERVED; register form only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A HADDPS" }
  , { mnemonic := "mfence", shapes := "no operands", note := "no architectural state of this single-threaded model changes: RIP only · x86isa refuses it, while it executes sfence and lfence (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MFENCE" }
  , { mnemonic := "vmaxps", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: MAXPS's lane rule with SRC1 first (the SOURCE on a NaN or two zeros), IE on any NaN, DE, LANE-OR over both halves; register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPS" }
  , { mnemonic := "vpsrlvd", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: each dword of SRC1 shifted right logically by its own dword count, read whole (above 31: zero); register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSRLVD" }
  , { mnemonic := "vdivps", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: DIVSS's lane rule under MXCSR.RC (ZE before DE), LANE-OR over both halves; register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPS" }
  , { mnemonic := "vmaxpd", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: MAXPD's lane rule with SRC1 first (the SOURCE on a NaN or two zeros), IE on any NaN, DE, LANE-OR over both halves; register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPD" }
  , { mnemonic := "vdivpd", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: DIVSD's lane rule under MXCSR.RC (ZE before DE), LANE-OR over both halves; register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPD" }
  , { mnemonic := "extractps", shapes := "m,x,i · r,x,i", note := "the dword at imm8 1:0 (7:2 ignored), four bytes to m32 (no alignment) or r32 zero-extended; PEXTRD's bits · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A EXTRACTPS" }
  , { mnemonic := "vpsllvd", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: each dword of SRC1 shifted left by its own dword count, read whole (above 31: zero); register forms only · x86isa refuses it (D437)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSLLVD" }
  -- ⭐⭐ D438 — THE SSE4.2 STRING COMPARES at the imm8 values the corpus reads (F3 (A)), refereed by SILICON alone (set AM).
  , { mnemonic := "pcmpistri", shapes := "x,x,i · x,m,i", note := "imm8 0x1a 0x3a 0x02 0x12 (bytes; equal any, equal each; any polarity): index to ECX, CF ZF SF OF, AF PF 0; m128 unaligned; other imm8 refused · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPISTRI" }
  , { mnemonic := "pcmpestri", shapes := "x,x,i · x,m,i", note := "as pcmpistri with lengths |EAX|, |EDX| saturated at 16; imm8 0x00 read · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPESTRI" }
  , { mnemonic := "pcmpistrm", shapes := "x,x,i", note := "as pcmpistri, the bit mask to XMM0 (YMM 255:128 kept); imm8 0x02 read · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPISTRM" }
  -- ⭐⭐ D438 — THE AVX2 GATHERS at the shapes the corpus reads (F1 (A), F2), refereed by SILICON alone (set AL).
  , { mnemonic := "vpgatherdd", shapes := "y,vm32y,y", note := "VEX.256: each dword whose mask sign bit is set read at base + sext(index) × scale + disp, the rest kept; the mask zeroed; a masked-off element not read · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPGATHERDD" }
  , { mnemonic := "vgatherdpd", shapes := "x,vm32x,x · y,vm32x,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256: as vpgatherdd, dword indices and qword elements · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERDPD" }
  , { mnemonic := "vpgatherdq", shapes := "y,vm32x,y", note := "VEX.256: as vpgatherdd, dword indices and qword elements · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPGATHERDQ" }
  , { mnemonic := "vgatherqpd", shapes := "y,vm64y,y", note := "VEX.256: as vpgatherdd, qword indices and qword elements · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERQPD" }
  , { mnemonic := "vgatherdps", shapes := "y,vm32y,y", note := "VEX.256: as vpgatherdd, single-precision elements (bits, no arithmetic) · x86isa refuses it (D438)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERDPS" }
  -- ⭐⭐ D441 (b1) — D440's class (5), the VBinKind half, refereed by SILICON alone (set AN).
  , { mnemonic := "phaddsw", shapes := "x,x", note := "legacy SSSE3: phaddw's pairing (DEST's pairs to the low four words, SRC's to the high four) with each sum SIGNED-saturated; YMM 255:128 kept; register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHADDSW" }
  , { mnemonic := "vphaddsw", shapes := "x,x,x · y,y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256 (per 128-bit lane): phaddsw with SRC1 for DEST · register forms only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHADDSW" }
  , { mnemonic := "vpcmpgtq", shapes := "y,y,y", note := "VEX.256: each SIGNED quadword of SRC1 greater than SRC2's ? all ones : 0 (VEX.128 by the same lane rule, not read on silicon) · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTQ" }
  , { mnemonic := "vpmaxsb", shapes := "y,y,y", note := "VEX.256: each SIGNED byte the maximum of SRC1's and SRC2's (VEX.128 by the same lane rule, not read on silicon) · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSB" }
  -- ⭐⭐ D441 (b2) — ROUND*, refereed by SILICON alone (set AN): each lane rounded to an integral value in its own format.
  , { mnemonic := "roundsd", shapes := "x,x,i", note := "legacy SSE4.1: the low binary64 lane rounded to integral by imm8[1:0] (nearest-even, down, up, toward zero) or MXCSR.RC at imm8[2]; IE for an SNaN, PE if inexact unless imm8[3]; bits 255:64 kept · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDSD" }
  , { mnemonic := "roundss", shapes := "x,x,i", note := "as roundsd on the low binary32 lane; bits 255:32 kept · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDSS" }
  , { mnemonic := "roundpd", shapes := "x,x,i", note := "as roundsd on both binary64 lanes, the flags OR; YMM 255:128 kept · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDPD" }
  , { mnemonic := "vroundsd", shapes := "x,x,x,i", note := "VEX.128: as roundsd with bits 127:64 from SRC1, YMM 255:128 zeroed · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDSD" }
  , { mnemonic := "vroundss", shapes := "x,x,x,i", note := "VEX.128: as roundss with bits 127:32 from SRC1, YMM 255:128 zeroed · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDSS" }
  , { mnemonic := "vroundpd", shapes := "y,y,i", note := "VEX.256: as roundpd on all four binary64 lanes, the flags OR over both halves · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDPD" }
  , { mnemonic := "vroundps", shapes := "y,y,i", note := "VEX.256: all eight binary32 lanes rounded as roundss, the flags OR over both halves · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ROUNDPS" }
  -- ⭐⭐ D441 (b3) — the rest of D440's class (5) that set AN referees.
  , { mnemonic := "mpsadbw", shapes := "x,x,i", note := "legacy SSE4.1: eight word sums of absolute byte differences, DEST's sliding window at 4·imm8[2] against SRC's block imm8[1:0]; YMM 255:128 kept · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MPSADBW" }
  , { mnemonic := "vmpsadbw", shapes := "x,x,x,i · y,y,y,i", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256 (the high lane at imm8[5:3]): as mpsadbw with SRC1 for DEST · register forms only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MPSADBW" }
  , { mnemonic := "phminposuw", shapes := "x,x", note := "legacy SSE4.1: bits 15:0 the minimum unsigned word, 18:16 its lowest index, 127:19 zero; YMM 255:128 kept · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHMINPOSUW" }
  , { mnemonic := "vphminposuw", shapes := "x,x", note := "VEX.128: as phminposuw, YMM 255:128 zeroed · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PHMINPOSUW" }
  , { mnemonic := "pblendvb", shapes := "x,x,<xmm0>", note := "legacy SSE4.1: byte i := XMM0's byte i has its top bit set ? SRC : DEST; YMM 255:128 kept · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PBLENDVB" }
  , { mnemonic := "blendvps", shapes := "x,x,<xmm0>", note := "legacy SSE4.1: as pblendvb per dword · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A BLENDVPS" }
  , { mnemonic := "vpermilpd", shapes := "x,x,i", note := "VEX.128, the IMMEDIATE form: qword i := SRC's qword imm8[i], YMM 255:128 zeroed · register form only · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMILPD" }
  , { mnemonic := "xlatb", shapes := "—", note := "AL := the byte at RBX + zero-extended AL; RAX 63:8 and the flags kept · x86isa refuses it (D441)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XLAT/XLATB" }
  -- ⭐ D444: HLT at CPL 3, refereed by silicon (set AO): a fault with the state unchanged.
  , { mnemonic := "hlt", shapes := "no operands", note := "#GP(0) outside CPL 0, a FAULT: RIP stays at the HLT and no register, flag or byte changes · at CPL 0 it waits, and the model stops with RIP past it (D636) · x86isa refuses it (D444)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A HLT" }
  -- ⭐ D448: the CET pair, under the DECLARED environment (shadow stacks off for the process), refereed by silicon (set AQ).
  , { mnemonic := "rdsspq", shapes := "r", note := "ENVIRONMENT: shadow stacks off for the process · a NOP, the destination unchanged (the hint-NOP space) · x86isa refuses it (D448)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B RDSSPD/RDSSPQ" }
  , { mnemonic := "incsspq", shapes := "r", note := "ENVIRONMENT: shadow stacks off for the process · #UD, a fault, nothing changes (both vendors, a pre-CET processor included) · x86isa refuses it (D448)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A INCSSPD/INCSSPQ" }
  -- ⭐ T2 of system mode (D637): the three draws that x86isa refuses, refereed at ring 3 (`hwprobe/t2_probe.c`).
  , { mnemonic := "rdtscp", shapes := "no operands (0F 01 F9)", note := "EAX, EDX and ECX are draws, their upper halves 0 · x86isa refuses it (D637)",
      tier := .frame, decode := .xed, undefined := ["DEST (EAX, EDX: the clock; ECX: IA32_TSC_AUX)"], sdm := "Vol. 2B RDTSCP" }
  , { mnemonic := "rdseed", shapes := "r (0F C7 /7)", note := "w/l/q · as rdrand · x86isa refuses it (D637)",
      tier := .frame, decode := .xed, undefined := ["CF (the source was ready)", "DEST (the value)"], sdm := "Vol. 2B RDSEED" }
  , { mnemonic := "xgetbv", shapes := "no operands (0F 01 D0)", note := "ECX = 0: EAX and EDX are draws, their upper halves 0 · ECX = 1 refused · any other ECX is #GP(0) · x86isa refuses it (D637)",
      tier := .frame, decode := .xed, undefined := ["DEST (EAX, EDX: XCR0)"], sdm := "Vol. 2D XGETBV" }
  -- ⭐ Z1-2 (D483): the four EVEX integer moves at every EVEX length and registers 0-31, unmasked, refereed by silicon
  -- alone (set AT, mk_evexmov_rows.py); x86isa refuses every EVEX encoding (D483 P1). The note's `EVEX.128/256/512` is the
  -- census's credit token (D483 §2.6: credited in `AVX-512 (register file)` only).
  , { mnemonic := "vmovdqa32", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-2, D483): DEST[VL-1:0] := SRC, DEST[511:VL] := 0 (a store writes VL/8 bytes and no register); a memory operand must be 16/32/64-byte aligned at EVEX.128/256/512, else #GP(0); the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D483 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQA,VMOVDQA32/64" }
  , { mnemonic := "vmovdqa64", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-2, D483): DEST[VL-1:0] := SRC, DEST[511:VL] := 0 (a store writes VL/8 bytes and no register); a memory operand must be 16/32/64-byte aligned at EVEX.128/256/512, else #GP(0); the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D483 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQA,VMOVDQA32/64" }
  , { mnemonic := "vmovdqu32", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-2, D483): DEST[VL-1:0] := SRC, DEST[511:VL] := 0 (a store writes VL/8 bytes and no register); no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D483 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQU,VMOVDQU8/16/32/64" }
  , { mnemonic := "vmovdqu64", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-2, D483): DEST[VL-1:0] := SRC, DEST[511:VL] := 0 (a store writes VL/8 bytes and no register); no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D483 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQU,VMOVDQU8/16/32/64" }
  , { mnemonic := "vmovdqu8", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-5b, D578): DEST[VL-1:0] := SRC, DEST[511:VL] := 0 (a store writes VL/8 bytes and no register); no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D578 P2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQU,VMOVDQU8/16/32/64" }
  , { mnemonic := "vmovdqu16", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-5b, D578): DEST[VL-1:0] := SRC, DEST[511:VL] := 0 (a store writes VL/8 bytes and no register); no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D578 P2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDQU,VMOVDQU8/16/32/64" }
  -- ⭐ Z1-3 (D484): the rest of class B, refereed by silicon alone (set AU, mk_evexb_rows.py; set AT's probe); the same
  -- census token as D483's rows.
  , { mnemonic := "vpxord", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := SRC1 XOR SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" }
  , { mnemonic := "vpxorq", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := SRC1 XOR SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" }
  , { mnemonic := "vpord", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := SRC1 OR SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POR" }
  , { mnemonic := "vporq", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := SRC1 OR SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POR" }
  , { mnemonic := "vpandd", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := SRC1 AND SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" }
  , { mnemonic := "vpandq", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := SRC1 AND SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" }
  , { mnemonic := "vpandnd", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := (NOT SRC1) AND SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PANDN" }
  , { mnemonic := "vpandnq", shapes := "x,x,x · y,y,y · z,z,z · x,x,m · y,y,m · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): DEST[VL-1:0] := (NOT SRC1) AND SRC2 bitwise, DEST[511:VL] := 0; no alignment rule; the element size is read only under a mask (D571) · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PANDN" }
  , { mnemonic := "vinserti32x4", shapes := "y,y,x,i · y,y,m,i · z,z,x,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): SRC1 with lane imm8[0] (EVEX.256) or imm8[1:0] (EVEX.512) := the 128-bit source, DEST[511:VL] := 0; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTI128/VINSERTI32x4" }
  , { mnemonic := "vextracti32x4", shapes := "x,y,i · m,y,i · x,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): lane imm8[0] (EVEX.256 source) or imm8[1:0] (EVEX.512) to an xmm destination (DEST[511:128] := 0) or 16 bytes of memory; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTI128/VEXTRACTI32x4" }
  , { mnemonic := "vbroadcasti32x4", shapes := "y,m · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-3, D484): the 16 bytes at the address in every 128-bit lane, DEST[511:VL] := 0; memory only; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D484 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  -- ⭐ Z3-C3 (D525): class C's family C3, the 128-bit block moves under their other spellings, the same moves on a 256-bit
  -- half (EVEX.512 only) and the block shuffles, at registers 0-31, unmasked, refereed by silicon alone (set BE,
  -- mk_evexblk_rows.py); x86isa refuses every EVEX encoding (D525 P1). The note's `EVEX.128/256/512` is the census's credit
  -- token (D483 §2.6), as class B's rows above carry it. None has a VEX spelling.
  , { mnemonic := "vinsertf32x4", shapes := "y,y,x,i · y,y,m,i · z,z,x,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vinserti32x4's meaning (SRC1 with lane imm8[0] (EVEX.256) or imm8[1:0] (EVEX.512) := the 128-bit source, DEST[511:VL] := 0); unmasked, the element size and domain change no bit; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTF128/VINSERTF32x4/VINSERTF64x2/VINSERTF32x8/VINSERTF64x4" }
  , { mnemonic := "vextractf32x4", shapes := "x,y,i · m,y,i · x,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vextracti32x4's meaning (lane imm8[0] (EVEX.256 source) or imm8[1:0] (EVEX.512) to an xmm destination, DEST[511:128] := 0, or 16 bytes of memory); EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTF128/VEXTRACTF32x4/VEXTRACTF64x2/VEXTRACTF32x8/VEXTRACTF64x4" }
  , { mnemonic := "vbroadcastf32x4", shapes := "y,m · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vbroadcasti32x4's meaning (the 16 bytes at the address in every 128-bit lane, DEST[511:VL] := 0); memory only; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vinserti64x2", shapes := "y,y,x,i · y,y,m,i · z,z,x,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vinserti32x4's meaning (SRC1 with lane imm8[0] (EVEX.256) or imm8[1:0] (EVEX.512) := the 128-bit source, DEST[511:VL] := 0); unmasked, the element size and domain change no bit; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTI128/VINSERTI32x4/VINSERTI64x2/VINSERTI32x8/VINSERTI64x4" }
  , { mnemonic := "vextracti64x2", shapes := "x,y,i · m,y,i · x,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vextracti32x4's meaning (lane imm8[0] (EVEX.256 source) or imm8[1:0] (EVEX.512) to an xmm destination, DEST[511:128] := 0, or 16 bytes of memory); EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTI128/VEXTRACTI32x4/VEXTRACTI64x2/VEXTRACTI32x8/VEXTRACTI64x4" }
  , { mnemonic := "vbroadcasti64x2", shapes := "y,m · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vbroadcasti32x4's meaning (the 16 bytes at the address in every 128-bit lane, DEST[511:VL] := 0); memory only; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vinsertf64x2", shapes := "y,y,x,i · y,y,m,i · z,z,x,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vinserti32x4's meaning (SRC1 with lane imm8[0] (EVEX.256) or imm8[1:0] (EVEX.512) := the 128-bit source, DEST[511:VL] := 0); unmasked, the element size and domain change no bit; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTF128/VINSERTF32x4/VINSERTF64x2/VINSERTF32x8/VINSERTF64x4" }
  , { mnemonic := "vextractf64x2", shapes := "x,y,i · m,y,i · x,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vextracti32x4's meaning (lane imm8[0] (EVEX.256 source) or imm8[1:0] (EVEX.512) to an xmm destination, DEST[511:128] := 0, or 16 bytes of memory); EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTF128/VEXTRACTF32x4/VEXTRACTF64x2/VEXTRACTF32x8/VEXTRACTF64x4" }
  , { mnemonic := "vbroadcastf64x2", shapes := "y,m · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): vbroadcasti32x4's meaning (the 16 bytes at the address in every 128-bit lane, DEST[511:VL] := 0); memory only; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vinserti32x8", shapes := "z,z,y,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: SRC1 with 256-bit half imm8[0] := the 256-bit source (a ymm register or 32 bytes of memory); the element size and domain change no bit; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTI128/VINSERTI32x4/VINSERTI64x2/VINSERTI32x8/VINSERTI64x4" }
  , { mnemonic := "vextracti32x8", shapes := "y,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 source only: 256-bit half imm8[0] to a ymm destination (DEST[511:256] := 0) or 32 bytes of memory; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTI128/VEXTRACTI32x4/VEXTRACTI64x2/VEXTRACTI32x8/VEXTRACTI64x4" }
  , { mnemonic := "vbroadcasti32x8", shapes := "z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: the 32 bytes at the address in both 256-bit halves; memory only; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vinsertf32x8", shapes := "z,z,y,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: SRC1 with 256-bit half imm8[0] := the 256-bit source (a ymm register or 32 bytes of memory); the element size and domain change no bit; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTF128/VINSERTF32x4/VINSERTF64x2/VINSERTF32x8/VINSERTF64x4" }
  , { mnemonic := "vextractf32x8", shapes := "y,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 source only: 256-bit half imm8[0] to a ymm destination (DEST[511:256] := 0) or 32 bytes of memory; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTF128/VEXTRACTF32x4/VEXTRACTF64x2/VEXTRACTF32x8/VEXTRACTF64x4" }
  , { mnemonic := "vbroadcastf32x8", shapes := "z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: the 32 bytes at the address in both 256-bit halves; memory only; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vinserti64x4", shapes := "z,z,y,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: SRC1 with 256-bit half imm8[0] := the 256-bit source (a ymm register or 32 bytes of memory); the element size and domain change no bit; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTI128/VINSERTI32x4/VINSERTI64x2/VINSERTI32x8/VINSERTI64x4" }
  , { mnemonic := "vextracti64x4", shapes := "y,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 source only: 256-bit half imm8[0] to a ymm destination (DEST[511:256] := 0) or 32 bytes of memory; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTI128/VEXTRACTI32x4/VEXTRACTI64x2/VEXTRACTI32x8/VEXTRACTI64x4" }
  , { mnemonic := "vbroadcasti64x4", shapes := "z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: the 32 bytes at the address in both 256-bit halves; memory only; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vinsertf64x4", shapes := "z,z,y,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: SRC1 with 256-bit half imm8[0] := the 256-bit source (a ymm register or 32 bytes of memory); the element size and domain change no bit; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VINSERTF128/VINSERTF32x4/VINSERTF64x2/VINSERTF32x8/VINSERTF64x4" }
  , { mnemonic := "vextractf64x4", shapes := "y,z,i · m,z,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 source only: 256-bit half imm8[0] to a ymm destination (DEST[511:256] := 0) or 32 bytes of memory; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VEXTRACTF128/VEXTRACTF32x4/VEXTRACTF64x2/VEXTRACTF32x8/VEXTRACTF64x4" }
  , { mnemonic := "vbroadcastf64x4", shapes := "z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): EVEX.512 only: the 32 bytes at the address in both 256-bit halves; memory only; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vshufi32x4", shapes := "y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): output lane i := SRC1's 128-bit lane for the low half of the lanes, SRC2's for the high, the lane named by imm8's field i (imm8[0], imm8[1] at EVEX.256; imm8[1:0] … imm8[7:6] at EVEX.512), DEST[511:VL] := 0; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSHUFF32x4/VSHUFF64x2/VSHUFI32x4/VSHUFI64x2" }
  , { mnemonic := "vshuff32x4", shapes := "y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): output lane i := SRC1's 128-bit lane for the low half of the lanes, SRC2's for the high, the lane named by imm8's field i (imm8[0], imm8[1] at EVEX.256; imm8[1:0] … imm8[7:6] at EVEX.512), DEST[511:VL] := 0; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSHUFF32x4/VSHUFF64x2/VSHUFI32x4/VSHUFI64x2" }
  , { mnemonic := "vshufi64x2", shapes := "y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): output lane i := SRC1's 128-bit lane for the low half of the lanes, SRC2's for the high, the lane named by imm8's field i (imm8[0], imm8[1] at EVEX.256; imm8[1:0] … imm8[7:6] at EVEX.512), DEST[511:VL] := 0; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSHUFF32x4/VSHUFF64x2/VSHUFI32x4/VSHUFI64x2" }
  , { mnemonic := "vshuff64x2", shapes := "y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C3, D525): output lane i := SRC1's 128-bit lane for the low half of the lanes, SRC2's for the high, the lane named by imm8's field i (imm8[0], imm8[1] at EVEX.256; imm8[1:0] … imm8[7:6] at EVEX.512), DEST[511:VL] := 0; EVEX.128 is #UD; no alignment rule · x86isa refuses every EVEX encoding (D525 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSHUFF32x4/VSHUFF64x2/VSHUFI32x4/VSHUFI64x2" }
  -- ⭐ Z3-C1 (D526): class C's family C1, the VNNI dot products (CPUID AVX512_VNNI), at registers 0-31, unmasked, refereed by
  -- silicon alone (set BF, mk_evexvnni_rows.py); x86isa refuses every EVEX encoding (D526 P1). The note's `EVEX.128/256/512`
  -- is the census's credit token (D483 §2.6). The AVX-VNNI VEX spellings are not modelled (D526 §1).
  , { mnemonic := "vpdpwssd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C1, D526): DEST.dword[i] += SRC1.word[2i]*SRC2.word[2i] + SRC1.word[2i+1]*SRC2.word[2i+1], every word SIGNED, mod 2^32, no saturation (vpaddd of the accumulator and vpmaddwd of the sources), DEST[511:VL] := 0; CPUID AVX512_VNNI; no alignment rule · x86isa refuses every EVEX encoding (D526 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPDPWSSD" }
  , { mnemonic := "vpdpbusd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C1, D526): DEST.dword[i] += the four products ZeroExtend(SRC1.byte[4i+j])*SignExtend(SRC2.byte[4i+j]), mod 2^32, no saturation, DEST[511:VL] := 0; CPUID AVX512_VNNI; no alignment rule · x86isa refuses every EVEX encoding (D526 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPDPBUSD" }
  -- ⭐ Z3-C2 (D527): class C's family C2, the full-width variable permutes, at registers 0-31, unmasked, refereed by
  -- silicon alone (set BG, mk_evexperm2_rows.py); x86isa refuses every EVEX encoding (D527 P1). The note's
  -- `EVEX.128/256/512` is the census's credit token (D483 §2.6). None has a VEX spelling.
  , { mnemonic := "vpermb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 8 bits := SRC2's element (SRC1.elem[i] mod n), n = VL/8, D492's vpermvAux at width 8; CPUID AVX512_VBMI; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMB" }
  , { mnemonic := "vpermw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 16 bits := SRC2's element (SRC1.elem[i] mod n), n = VL/16, D492's vpermvAux at width 16; CPUID BW; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMW" }
  , { mnemonic := "vpermi2b", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 8 bits := element j of SRC1 if j < n, else element j-n of SRC2, j := DEST.elem[i] mod 2n, n = VL/8 (vperm2Aux); the index (DEST) is overwritten; CPUID AVX512_VBMI; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMI2B/VPERMI2W/VPERMI2D/VPERMI2Q/VPERMI2PS/VPERMI2PD" }
  , { mnemonic := "vpermi2w", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 16 bits := element j of SRC1 if j < n, else element j-n of SRC2, j := DEST.elem[i] mod 2n, n = VL/16 (vperm2Aux); the index (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMI2B/VPERMI2W/VPERMI2D/VPERMI2Q/VPERMI2PS/VPERMI2PD" }
  , { mnemonic := "vpermi2d", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 32 bits := element j of SRC1 if j < n, else element j-n of SRC2, j := DEST.elem[i] mod 2n, n = VL/32 (vperm2Aux); the index (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMI2B/VPERMI2W/VPERMI2D/VPERMI2Q/VPERMI2PS/VPERMI2PD" }
  , { mnemonic := "vpermi2q", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 64 bits := element j of SRC1 if j < n, else element j-n of SRC2, j := DEST.elem[i] mod 2n, n = VL/64 (vperm2Aux); the index (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMI2B/VPERMI2W/VPERMI2D/VPERMI2Q/VPERMI2PS/VPERMI2PD" }
  , { mnemonic := "vpermi2ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 32 bits := element j of SRC1 if j < n, else element j-n of SRC2, j := DEST.elem[i] mod 2n, n = VL/32 (vperm2Aux); the index (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMI2B/VPERMI2W/VPERMI2D/VPERMI2Q/VPERMI2PS/VPERMI2PD" }
  , { mnemonic := "vpermi2pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 64 bits := element j of SRC1 if j < n, else element j-n of SRC2, j := DEST.elem[i] mod 2n, n = VL/64 (vperm2Aux); the index (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMI2B/VPERMI2W/VPERMI2D/VPERMI2Q/VPERMI2PS/VPERMI2PD" }
  , { mnemonic := "vpermt2b", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 8 bits := element j of DEST if j < n, else element j-n of SRC2, j := SRC1.elem[i] mod 2n, n = VL/8 (vperm2Aux); table 1 (DEST) is overwritten; CPUID AVX512_VBMI; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMT2B/VPERMT2W/VPERMT2D/VPERMT2Q/VPERMT2PS/VPERMT2PD" }
  , { mnemonic := "vpermt2w", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 16 bits := element j of DEST if j < n, else element j-n of SRC2, j := SRC1.elem[i] mod 2n, n = VL/16 (vperm2Aux); table 1 (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMT2B/VPERMT2W/VPERMT2D/VPERMT2Q/VPERMT2PS/VPERMT2PD" }
  , { mnemonic := "vpermt2d", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 32 bits := element j of DEST if j < n, else element j-n of SRC2, j := SRC1.elem[i] mod 2n, n = VL/32 (vperm2Aux); table 1 (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMT2B/VPERMT2W/VPERMT2D/VPERMT2Q/VPERMT2PS/VPERMT2PD" }
  , { mnemonic := "vpermt2q", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 64 bits := element j of DEST if j < n, else element j-n of SRC2, j := SRC1.elem[i] mod 2n, n = VL/64 (vperm2Aux); table 1 (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMT2B/VPERMT2W/VPERMT2D/VPERMT2Q/VPERMT2PS/VPERMT2PD" }
  , { mnemonic := "vpermt2ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 32 bits := element j of DEST if j < n, else element j-n of SRC2, j := SRC1.elem[i] mod 2n, n = VL/32 (vperm2Aux); table 1 (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMT2B/VPERMT2W/VPERMT2D/VPERMT2Q/VPERMT2PS/VPERMT2PD" }
  , { mnemonic := "vpermt2pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C2, D527): element i of 64 bits := element j of DEST if j < n, else element j-n of SRC2, j := SRC1.elem[i] mod 2n, n = VL/64 (vperm2Aux); table 1 (DEST) is overwritten; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D527 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMT2B/VPERMT2W/VPERMT2D/VPERMT2Q/VPERMT2PS/VPERMT2PD" }
  -- ⭐ Z3-C5 (D529): class C's family C5, the bitwise ternary logic, at registers 0-31, unmasked, refereed by silicon
  -- alone (set BH, mk_evexternlog_rows.py); x86isa refuses every EVEX encoding (D529 P1). The note's `EVEX.128/256/512`
  -- is the census's credit token (D483 §2.6). Neither has a VEX spelling.
  , { mnemonic := "vpternlogd", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C5, D529): bit i := imm8's bit (DEST[i]·4 + SRC1[i]·2 + SRC2[i]), every bit of the vector (ternlogAux, eight minterms); without a mask the element width is invisible, so vpternlogd and vpternlogq compute the same bits; DEST is read first; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D529 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTERNLOGD/VPTERNLOGQ" }
  , { mnemonic := "vpternlogq", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C5, D529): bit i := imm8's bit (DEST[i]·4 + SRC1[i]·2 + SRC2[i]), every bit of the vector (ternlogAux, eight minterms); without a mask the element width is invisible, so vpternlogd and vpternlogq compute the same bits; DEST is read first; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D529 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTERNLOGD/VPTERNLOGQ" }
  -- ⭐ Z3-C6 (D531): class C's family C6, the VBMI2 concatenating shifts, at registers 0-31, unmasked, refereed by
  -- silicon alone (set BI, mk_evexvbmi2_rows.py, under AVX512_VBMI2); x86isa refuses every EVEX encoding (D531 P1). The
  -- note's `EVEX.128/256/512` is the census's credit token (D483 §2.6). None has a VEX spelling.
  , { mnemonic := "vpshldw", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C6, D531): element j := the HIGH w bits of concat(SRC1[j], SRC2[j]) << (imm8 mod w), SRC1 = vvvv, SRC2 = r/m (shdLane, the SDM's concat; = (SRC1 << n) | (SRC2 >> (w - n)), C6.shdLane_left); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D531 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHLD" }
  , { mnemonic := "vpshldd", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C6, D531): element j := the HIGH w bits of concat(SRC1[j], SRC2[j]) << (imm8 mod w), SRC1 = vvvv, SRC2 = r/m (shdLane, the SDM's concat; = (SRC1 << n) | (SRC2 >> (w - n)), C6.shdLane_left); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D531 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHLD" }
  , { mnemonic := "vpshldq", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C6, D531): element j := the HIGH w bits of concat(SRC1[j], SRC2[j]) << (imm8 mod w), SRC1 = vvvv, SRC2 = r/m (shdLane, the SDM's concat; = (SRC1 << n) | (SRC2 >> (w - n)), C6.shdLane_left); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D531 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHLD" }
  , { mnemonic := "vpshrdw", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C6, D531): element j := the LOW w bits of concat(SRC2[j], SRC1[j]) >> (imm8 mod w), SRC1 = vvvv, SRC2 = r/m (shdLane, the SDM's concat; = (SRC1 >> n) | (SRC2 << (w - n)), C6.shdLane_right); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D531 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHRD" }
  , { mnemonic := "vpshrdd", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C6, D531): element j := the LOW w bits of concat(SRC2[j], SRC1[j]) >> (imm8 mod w), SRC1 = vvvv, SRC2 = r/m (shdLane, the SDM's concat; = (SRC1 >> n) | (SRC2 << (w - n)), C6.shdLane_right); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D531 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHRD" }
  , { mnemonic := "vpshrdq", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C6, D531): element j := the LOW w bits of concat(SRC2[j], SRC1[j]) >> (imm8 mod w), SRC1 = vvvv, SRC2 = r/m (shdLane, the SDM's concat; = (SRC1 >> n) | (SRC2 << (w - n)), C6.shdLane_right); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D531 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHRD" }
  -- ⭐ Z3-C7 (D532): class C's family C7, the EVEX down-converts, all eighteen spellings, at registers 0-31, unmasked,
  -- to a register and as a store, refereed by silicon alone (set BJ, mk_evexdown_rows.py); x86isa refuses every EVEX
  -- encoding (D532 P1). The note's `EVEX.128/256/512` is the census's credit token (D483 §2.6). None has a VEX
  -- spelling.
  , { mnemonic := "vpmovwb", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each TRUNCATED to t bits (dnLane .trunc, setWidth), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVWB/VPMOVSWB/VPMOVUSWB" }
  , { mnemonic := "vpmovdb", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each TRUNCATED to t bits (dnLane .trunc, setWidth), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVDB/VPMOVSDB/VPMOVUSDB" }
  , { mnemonic := "vpmovqb", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each TRUNCATED to t bits (dnLane .trunc, setWidth), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQB/VPMOVSQB/VPMOVUSQB" }
  , { mnemonic := "vpmovdw", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each TRUNCATED to t bits (dnLane .trunc, setWidth), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVDW/VPMOVSDW/VPMOVUSDW" }
  , { mnemonic := "vpmovqw", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each TRUNCATED to t bits (dnLane .trunc, setWidth), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQW/VPMOVSQW/VPMOVUSQW" }
  , { mnemonic := "vpmovqd", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each TRUNCATED to t bits (dnLane .trunc, setWidth), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQD/VPMOVSQD/VPMOVUSQD" }
  , { mnemonic := "vpmovswb", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each SIGNED-saturated to t bits (dnLane .ssat; packssdw's ssatW and packsswb's ssatB at their widths, C7.dnLane_ssat_dw/_wb), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVWB/VPMOVSWB/VPMOVUSWB" }
  , { mnemonic := "vpmovsdb", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each SIGNED-saturated to t bits (dnLane .ssat; packssdw's ssatW and packsswb's ssatB at their widths, C7.dnLane_ssat_dw/_wb), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVDB/VPMOVSDB/VPMOVUSDB" }
  , { mnemonic := "vpmovsqb", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each SIGNED-saturated to t bits (dnLane .ssat; packssdw's ssatW and packsswb's ssatB at their widths, C7.dnLane_ssat_dw/_wb), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQB/VPMOVSQB/VPMOVUSQB" }
  , { mnemonic := "vpmovsdw", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each SIGNED-saturated to t bits (dnLane .ssat; packssdw's ssatW and packsswb's ssatB at their widths, C7.dnLane_ssat_dw/_wb), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVDW/VPMOVSDW/VPMOVUSDW" }
  , { mnemonic := "vpmovsqw", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each SIGNED-saturated to t bits (dnLane .ssat; packssdw's ssatW and packsswb's ssatB at their widths, C7.dnLane_ssat_dw/_wb), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQW/VPMOVSQW/VPMOVUSQW" }
  , { mnemonic := "vpmovsqd", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each SIGNED-saturated to t bits (dnLane .ssat; packssdw's ssatW and packsswb's ssatB at their widths, C7.dnLane_ssat_dw/_wb), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQD/VPMOVSQD/VPMOVUSQD" }
  , { mnemonic := "vpmovuswb", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each read UNSIGNED and saturated to 2^t-1 (dnLane .usat; not packusdw's rule, which reads its source signed), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVWB/VPMOVSWB/VPMOVUSWB" }
  , { mnemonic := "vpmovusdb", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each read UNSIGNED and saturated to 2^t-1 (dnLane .usat; not packusdw's rule, which reads its source signed), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVDB/VPMOVSDB/VPMOVUSDB" }
  , { mnemonic := "vpmovusqb", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each read UNSIGNED and saturated to 2^t-1 (dnLane .usat; not packusdw's rule, which reads its source signed), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQB/VPMOVSQB/VPMOVUSQB" }
  , { mnemonic := "vpmovusdw", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each read UNSIGNED and saturated to 2^t-1 (dnLane .usat; not packusdw's rule, which reads its source signed), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVDW/VPMOVSDW/VPMOVUSDW" }
  , { mnemonic := "vpmovusqw", shapes := "x,x · m,x · x,y · m,y · x,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each read UNSIGNED and saturated to 2^t-1 (dnLane .usat; not packusdw's rule, which reads its source signed), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQW/VPMOVSQW/VPMOVUSQW" }
  , { mnemonic := "vpmovusqd", shapes := "x,x · m,x · x,y · m,y · y,z · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C7, D532): the source's VL/f elements each read UNSIGNED and saturated to 2^t-1 (dnLane .usat; not packusdw's rule, which reads its source signed), into the destination's low VL·t/f bits; a register destination's bits above them := 0, a store writes them and nothing beyond; the destination is not read; no alignment rule · x86isa refuses every EVEX encoding (D532 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVQD/VPMOVSQD/VPMOVUSQD" }
  -- ⭐ Z3-C8 (D534): class C's family C8, the variable word shifts and the immediate rotates, all seven spellings, at
  -- registers 0-31, unmasked, the rotates from a register and from memory, refereed by silicon alone (set BK,
  -- mk_evexshrot_rows.py); x86isa refuses every EVEX encoding (D534 P1). The note's `EVEX.128/256/512` is the census's
  -- credit token (D483 §2.6). None has a VEX spelling.
  , { mnemonic := "vpsrlvw", shapes := "x,x,x · y,y,y · z,z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each word of SRC1 (vvvv) shifted right LOGICALLY by the WHOLE word of SRC2 (r/m) at its position (vshiftvAt op 16, the dword rows' rule at words; vshiftvAt op 32 = vshiftvApply, C8.vshiftvAt_32); a count above 15 gives 0; DEST is not read; DEST[511:VL] := 0; register forms only · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSRLVW/VPSRLVD/VPSRLVQ" }
  , { mnemonic := "vpsravw", shapes := "x,x,x · y,y,y · z,z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each word of SRC1 (vvvv) shifted right ARITHMETICALLY by the WHOLE word of SRC2 (r/m) at its position (vshiftvAt op 16, the dword rows' rule at words; vshiftvAt op 32 = vshiftvApply, C8.vshiftvAt_32); a count above 15 gives 16 sign bits; DEST is not read; DEST[511:VL] := 0; register forms only · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSRAVW/VPSRAVD/VPSRAVQ" }
  , { mnemonic := "vpsllvw", shapes := "x,x,x · y,y,y · z,z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each word of SRC1 (vvvv) shifted left by the WHOLE word of SRC2 (r/m) at its position (vshiftvAt op 16, the dword rows' rule at words; vshiftvAt op 32 = vshiftvApply, C8.vshiftvAt_32); a count above 15 gives 0; DEST is not read; DEST[511:VL] := 0; register forms only · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSLLVW/VPSLLVD/VPSLLVQ" }
  , { mnemonic := "vprold", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each 32-bit element of SRC (r/m) rotated left by imm8 mod 32 (rotLane, Lean's rotateLeft; = the SDM's or-of-shifts, C8.rotLane_left); DEST (vvvv) is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPROLD/VPROLVD/VPROLQ/VPROLVQ" }
  , { mnemonic := "vprord", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each 32-bit element of SRC (r/m) rotated right by imm8 mod 32 (rotLane, Lean's rotateRight; = the SDM's or-of-shifts, C8.rotLane_right); DEST (vvvv) is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPRORD/VPRORVD/VPRORQ/VPRORVQ" }
  , { mnemonic := "vprolq", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each 64-bit element of SRC (r/m) rotated left by imm8 mod 64 (rotLane, Lean's rotateLeft; = the SDM's or-of-shifts, C8.rotLane_left); DEST (vvvv) is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPROLD/VPROLVD/VPROLQ/VPROLVQ" }
  , { mnemonic := "vprorq", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C8, D534): each 64-bit element of SRC (r/m) rotated right by imm8 mod 64 (rotLane, Lean's rotateRight; = the SDM's or-of-shifts, C8.rotLane_right); DEST (vvvv) is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D534 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPRORD/VPRORVD/VPRORQ/VPRORVQ" }
  -- ⭐ Z3-C11a (D536): class C's family C11a, the quadword low multiply and the multishift, at registers 0-31, unmasked,
  -- register and memory sources, refereed by silicon alone (set BL, mk_evexqmul_rows.py, under AVX512_VBMI); x86isa
  -- refuses every EVEX encoding (D536 P1). The note's `EVEX.128/256/512` is the census's credit token (D483 §2.6).
  , { mnemonic := "vpmullq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C11a, D536): each quadword := the LOW 64 bits of SRC1 (vvvv) × SRC2 (r/m) (mullqLane, Lean's BitVec product; = the product mod 2^64, C11a.mullqLane_toNat); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D536 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMULLD/VPMULLQ" }
  , { mnemonic := "vpmultishiftqb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C11a, D536): byte j of each quadword := the eight bits of the DATA quadword (SRC2, r/m) starting at bit (CONTROL byte j & 63), taken cyclically (mshiftByte: bit k = data bit (c mod 64 + k) mod 64, C11a.mshiftByte_bit); the CONTROL is SRC1 (vvvv); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D536 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMULTISHIFTQB" }
  -- ⭐ Z3-C11b (D537): class C's family C11b, the GF(2) affine transform, at registers 0-31, unmasked, register and
  -- memory sources, refereed by silicon alone (set BM, mk_evexgf_rows.py, under GFNI); x86isa refuses every EVEX
  -- encoding (D537 P1). The note's `EVEX.128/256/512` is the census's credit token (D483 §2.6).
  , { mnemonic := "vgf2p8affineqb", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C11b, D537): byte b of quadword j := affine_byte(SRC2.qword[j], SRC1.qword[j].byte[b], imm8), bit i = parity(SRC2.qword[j].byte[7 - i] AND the byte) XOR imm8.bit[i] (gfAffineByte, the SDM's text; the identity matrix returns every byte, C11b.gfAffine_identity); SRC1 is vvvv, the matrix SRC2 r/m; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D537 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A GF2P8AFFINEQB" }
  -- ⭐ Z3-C11c (D538): class C's family C11c, the conflict detection and the leading-zero count, at registers 0-31,
  -- unmasked, register and memory sources, refereed by silicon alone (set BN, mk_evexcd_rows.py, under AVX512CD); x86isa
  -- refuses every EVEX encoding (D538 P1). The note's `EVEX.128/256/512` is the census's credit token (D483 §2.6).
  , { mnemonic := "vpconflictd", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C11c, D538): dword i := the bitmask of the EARLIER dwords j < i of the WHOLE source (r/m) equal to it, never within a 128-bit lane, bits i..31 zero (conflictVec, the SDM's loops; distinct dwords give 0, C11c.conflictVec_distinct); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D538 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCONFLICTD/Q" }
  , { mnemonic := "vplzcntd", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C11c, D538): each dword of the source (r/m) := its leading zero bits, 32 for zero (lzcnt32, the SDM's loop; 2^n gives 31 - n, C11c.lzcnt32_pow); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D538 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPLZCNTD/Q" }
  -- ⭐ Z3-C9 (D540): class C's family C9, the quadword alignment, at registers 0-31, unmasked, register and memory
  -- sources, refereed by silicon alone (set BO, mk_evexalign_rows.py, set AT's four features); x86isa refuses every
  -- EVEX encoding (D540 P1). The note's `EVEX.128/256/512` is the census's credit token (D483 §2.6).
  , { mnemonic := "valignq", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C9, D540): the 2k quadwords of src2 (r/m, the LOW half) then src1 (EVEX.vvvv, the HIGH half) shifted right by imm8 mod k quadwords over the WHOLE concatenation, never within a 128-bit lane, the low k kept (alignqVec, the SDM's 2VL-bit shift; every quadword for every k and shift, C9.qwordAt_alignqVec); DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D540 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VALIGND/VALIGNQ" }
  -- ⭐ Z3-C10a (D542; widened to every scale in D596): class C's family C10a, the round-to-scale at registers 0-31, unmasked, register and
  -- memory sources, refereed by silicon alone (set BP, mk_evexrnd_rows.py, set BC's FP frame, set AT's four features);
  -- x86isa refuses every EVEX encoding (D542 P1). The note's `EVEX.128/256/512` is the census's credit token (D483 §2.6).
  , { mnemonic := "vrndscalepd", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z3-C10a, D542; D596): each quadword of the source (r/m) rounded to a multiple of 2^-M, M the scale imm8[7:4], at scale 0 by VROUNDPD's lane (roundLane), else by rndscaleLane (the direction imm8[1:0], or MXCSR.RC under imm8[2]; PE suppressed under imm8[3]; an SNaN quieted with IE), MXCSR's flags the OR over every lane; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D542 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRNDSCALEPD" }
  -- ⭐ Z2-8 (D584): the exponent extracts (set CD), refereed by silicon on an Intel and two AMD parts (D584 §5).
  , { mnemonic := "vgetexpps", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-8, D584): each doubleword of the source (r/m) gives floor(log2 |x|) as a value of its own width (getexpLane: ±0 to -∞, ±∞ to +∞, a denormal by its exponent after normalising, with DE; a QNaN unchanged and an SNaN quieted with IE, the sign kept), exact, so MXCSR.RC is not read; MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (`evexSaeTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETEXPPS" }
  , { mnemonic := "vgetexppd", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-8, D584): each quadword of the source (r/m) gives floor(log2 |x|) as a value of its own width (getexpLane: ±0 to -∞, ±∞ to +∞, a denormal by its exponent after normalising, with DE; a QNaN unchanged and an SNaN quieted with IE, the sign kept), exact, so MXCSR.RC is not read; MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (`evexSaeTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETEXPPD" }
  -- ⭐ Z2-10 (D586): the mantissas (set CF), refereed by silicon on two Intel and two AMD models (D586 §5).
  , { mnemonic := "vgetmantps", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-10, D586): each doubleword of the source (r/m) gives its mantissa in the interval imm8[1:0] names ([1,2), [1/2,2), [1/2,1), [3/4,3/2)), signed as the source, or + under imm8[2] (getmantLane: ±0 and ±∞ to ±1.0, a denormal normalised, with DE; a NaN quieted with its sign, IE for an SNaN; a negative nonzero source under imm8[3] the QNaN indefinite, with IE), exact, so MXCSR.RC is not read; MXCSR's flags the OR over every element; imm8[7:4] is reserved and not carried; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETMANTPS" }
  , { mnemonic := "vgetmantpd", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-10, D586): each quadword of the source (r/m) gives its mantissa in the interval imm8[1:0] names ([1,2), [1/2,2), [1/2,1), [3/4,3/2)), signed as the source, or + under imm8[2] (getmantLane: ±0 and ±∞ to ±1.0, a denormal normalised, with DE; a NaN quieted with its sign, IE for an SNaN; a negative nonzero source under imm8[3] the QNaN indefinite, with IE), exact, so MXCSR.RC is not read; MXCSR's flags the OR over every element; imm8[7:4] is reserved and not carried; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETMANTPD" }
  , { mnemonic := "vrndscaleps", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (D596): each doubleword of the source (r/m) rounded to a multiple of 2^-M, M the scale imm8[7:4] (rndscaleLane: the direction imm8[1:0], or MXCSR.RC under imm8[2]; PE suppressed under imm8[3]; an SNaN quieted with IE; no DE); MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRNDSCALEPS" }
  , { mnemonic := "vreducepd", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (D596): each quadword of the source (r/m) less its VRNDSCALE value at the same imm8, rounded once in the same direction (reduceLane: ±∞ to +0, an exact zero +0 or -0 rounding down; PE where the SUBTRACTION is inexact, suppressed under imm8[3]; IE for an SNaN; no DE); MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VREDUCEPD" }
  , { mnemonic := "vreduceps", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (D596): each doubleword of the source (r/m) less its VRNDSCALE value at the same imm8, rounded once in the same direction (reduceLane: ±∞ to +0, an exact zero +0 or -0 rounding down; PE where the SUBTRACTION is inexact, suppressed under imm8[3]; IE for an SNaN; no DE); MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VREDUCEPS" }
  , { mnemonic := "vrangepd", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (D596): of the two sources' quadwords the one imm8[1:0] names (minimum, maximum, or either by magnitude) under the sign imm8[3:2] names (rangeLane: SRC1's, the chosen one's, clear, set; a QNaN gives the other operand, an SNaN is quieted with IE; DE), exact, so MXCSR.RC is not read; imm8[7:4] is reserved and not carried; MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRANGEPD" }
  , { mnemonic := "vrangeps", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked (D596): of the two sources' doublewords the one imm8[1:0] names (minimum, maximum, or either by magnitude) under the sign imm8[3:2] names (rangeLane: SRC1's, the chosen one's, clear, set; a QNaN gives the other operand, an SNaN is quieted with IE; DE), exact, so MXCSR.RC is not read; imm8[7:4] is reserved and not carried; MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRANGEPS" }
  , { mnemonic := "vscalefpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (D597): each quadword of SRC1 times 2 to the FLOOR of SRC2's, rounded once by MXCSR.RC (scalefLane: a QNaN in SRC1 gives +∞ or +0 against an infinite SRC2; ∞ against -∞ and 0 against +∞ are invalid; UE judged at an unbounded exponent; DE for a denormal SRC1 alone); MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCALEFPD" }
  , { mnemonic := "vscalefps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (D597): each doubleword of SRC1 times 2 to the FLOOR of SRC2's, rounded once by MXCSR.RC (scalefLane: a QNaN in SRC1 gives +∞ or +0 against an infinite SRC2; ∞ against -∞ and 0 against +∞ are invalid; UE judged at an unbounded exponent; DE for a denormal SRC1 alone); MXCSR's flags the OR over every element; DEST is not read; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCALEFPS" }
  -- ⭐ D640–D643 (row 309, x87 X1 + X2): 36 x87 mnemonics (27 X1 moves/loads/constants/exchanges/sign/fcmov + 9 X2 control/status/env/exam/clear/init/wait),
  -- nested under `Op.x87`, refereed by silicon alone (`hwprobe/mk_x87_rows.py`, 485/485 rows pinned in `Tests/AnchorsX87*.lean`, Intel Core i7-8700B,
  -- AMD EPYC 7763, Intel Xeon 6975P-C, Intel Xeon 6973P-C). Fork 1: undefined C0/C2/C3 (and C1 where undefined) from oracle; Fork 2: halt on delivered
  -- unmasked #MF; Fork 3: `fnstenv` bytes 12..27 from oracle, `fldenv` drops them; Fork 4: `fcw` stored as `(w &&& 0x1F3F) ||| 0x0040`.
  , { mnemonic := "fld", shapes := "st(i)", note := "x87 X1 (D642): push ST(i) onto x87 stack; simultaneous empty source + full target is underflow (C1=0, D640 Q3); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD" }
  , { mnemonic := "flds", shapes := "m32fp", note := "x87 X1 (D642): push binary32 converted exact to 80-bit (denormal normalized + DE, SNaN quieted + IE); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD" }
  , { mnemonic := "fldl", shapes := "m64fp", note := "x87 X1 (D642): push binary64 converted exact to 80-bit (denormal normalized + DE, SNaN quieted + IE); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD" }
  , { mnemonic := "fldt", shapes := "m80fp", note := "x87 X1 (D642): push 80-bit double-extended verbatim with no exception (SNaN/denormal/unsupported unchanged); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD" }
  , { mnemonic := "fstp", shapes := "st(i)", note := "x87 X1 (D642): copy ST(0) into ST(i) BEFORE popping ST(0); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FST/FSTP" }
  , { mnemonic := "fstpt", shapes := "m80fp", note := "x87 X1 (D642): store 80-bit ST(0) verbatim to m80fp and pop ST(0); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FST/FSTP" }
  , { mnemonic := "filds", shapes := "m16int", note := "x87 X1 (D642): push signed 16-bit integer converted exact to 80-bit; C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FILD" }
  , { mnemonic := "fildl", shapes := "m32int", note := "x87 X1 (D642): push signed 32-bit integer converted exact to 80-bit; C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FILD" }
  , { mnemonic := "fildll", shapes := "m64int", note := "x87 X1 (D642): push signed 64-bit integer converted exact to 80-bit (including INT64_MIN); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FILD" }
  , { mnemonic := "fld1", shapes := "none", note := "x87 X1 (D642): push exact +1.0 (3FFF:8000000000000000); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fldz", shapes := "none", note := "x87 X1 (D642): push exact +0.0 (0000:0000000000000000); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fldpi", shapes := "none", note := "x87 X1 (D642): push π rounded under FCW.RC (PC-independent by SDM rule; D640 silicon tests PC=3, no PE, Q4); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fldl2t", shapes := "none", note := "x87 X1 (D642): push log2(10) rounded under FCW.RC (PC-independent by SDM rule; D640 silicon tests PC=3, no PE, Q4); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fldl2e", shapes := "none", note := "x87 X1 (D642): push log2(e) rounded under FCW.RC (PC-independent by SDM rule; D640 silicon tests PC=3, no PE, Q4); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fldlg2", shapes := "none", note := "x87 X1 (D642): push log10(2) rounded under FCW.RC (RN = 3FFD:9A209A84FBCFF799, PC-independent by SDM rule; D640 silicon tests PC=3, no PE, Q4); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fldln2", shapes := "none", note := "x87 X1 (D642): push ln(2) rounded under FCW.RC (PC-independent by SDM rule; D640 silicon tests PC=3, no PE, Q4); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FLD1/FLDL2T/FLDL2E/FLDPI/FLDLG2/FLDLN2/FLDZ" }
  , { mnemonic := "fxch", shapes := "st(i)", note := "x87 X1 (D642): exchange ST(0) and ST(i) (empty operands receive QNaN indefinite before swap, Vol. 1 Table 8-10); C1=0 · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FXCH" }
  , { mnemonic := "fcmovb", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (CF=1); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmove", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (ZF=1); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmovbe", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (CF=1 or ZF=1); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmovu", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (PF=1); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmovnb", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (CF=0); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmovne", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (ZF=0); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmovnbe", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (CF=0 and ZF=0); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fcmovnu", shapes := "st(0),st(i)", note := "x87 X1 (D642): move ST(i) to ST(0) per SDM condition (PF=0); empty operand raises #IS regardless of condition, C1 kept when full (D640 Q1; D640 silicon samples 2–3 flag tuples and does not separate the 8-point condition table)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCMOVcc" }
  , { mnemonic := "fabs", shapes := "none", note := "x87 X1 (D642): clear bit 79 of ST(0) alone on any encoding (NaN included); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FABS" }
  , { mnemonic := "fchs", shapes := "none", note := "x87 X1 (D642): toggle bit 79 of ST(0) alone on any encoding (NaN included); C1=0 or #IS · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C2", "C3"], sdm := "Vol. 2A FCHS" }
  , { mnemonic := "fldcw", shapes := "m2byte", note := "x87 X2 (D643): waiting before load; stores `(w &&& 0x1F3F) ||| 0x0040` into FCW (D640 Q5); newly unmasked exceptions delivered on next waiting form · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C1", "C2", "C3"], sdm := "Vol. 2A FLDCW" }
  , { mnemonic := "fnstcw", shapes := "m2byte", note := "x87 X2 (D643): non-waiting; stores 16-bit FCW to memory · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C1", "C2", "C3"], sdm := "Vol. 2A FSTCW/FNSTCW" }
  , { mnemonic := "fnstsw", shapes := "ax · m2byte", note := "x87 X2 (D643): non-waiting; stores full 16-bit FSW to AX (preserving RAX[63:16]) or m2byte · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C1", "C2", "C3"], sdm := "Vol. 2A FSTSW/FNSTSW" }
  , { mnemonic := "fxam", shapes := "none", note := "x87 X2 (D643): waiting; classifies ST(0) into C3/C2/C0 per Table 1-38 (pseudo-denormal = Denormal, D640 Q8) and sets C1 to sign bit even when empty (D640 Q2) · refereed by silicon (D640)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A FXAM" }
  , { mnemonic := "fnstenv", shapes := "m28byte", note := "x87 X2 (D643): non-waiting; stores pre-masking FCW, full FSW, and recomputed 16-bit FTW with 0xFFFF upper halves in bytes 0..11 (D640 Q6), draws bytes 12..27 from oracle (Fork 3), then masks live FCW[5:0] · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C1", "C2", "C3", "DEST[12:27] (FIP/FCS/FOP/FDP/FDS, Fork 3)"], sdm := "Vol. 2A FSTENV/FNSTENV" }
  , { mnemonic := "fldenv", shapes := "m28byte", note := "x87 X2 (D643): waiting before load; loads sanitized FCW, FSW (TOP + flags + CC), and emptiness bits of FTW (D640 Q6), dropping bytes 12..27 (Fork 3) · refereed by silicon (D640)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A FLDENV" }
  , { mnemonic := "wait", shapes := "none", note := "x87 X2 (D643): waiting (`wait`/`fwait`, opcode 9B); halts `errPending` if an unmasked x87 exception is flagged, else advances RIP · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C1", "C2", "C3"], sdm := "Vol. 2D WAIT/FWAIT" }
  , { mnemonic := "fnclex", shapes := "none", note := "x87 X2 (D643): non-waiting; clears FSW bits 0..7 and 15 (`IE..PE`, `SF`, derived `ES`/`B`), keeping TOP · refereed by silicon (D640)",
      tier := .frame, decode := .xed, undefined := ["C0", "C1", "C2", "C3"], sdm := "Vol. 2A FCLEX/FNCLEX" }
  , { mnemonic := "fninit", shapes := "none", note := "x87 X2 (D643): non-waiting; sets FCW := 0x037F, FSW := 0, TOP := 0, FTW := 0xFFFF (all empty), preserving all eight 80-bit data registers · refereed by silicon (D640)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A FINIT/FNINIT" }
  ]

/-- ⭐⭐ D449 — THE T-BOUND TABLE: the vendor-approximate forms (RCP*, RSQRT*), implemented by `step` through `X86.Bound`
and refereed by a PROCESSOR (set AP: every normal lane inside the bound and every special case and frame bit exact, on two
Intel parts and an AMD part, which differ from each other on 642 of 819 lines). x86isa refuses every form (D445 §1). A table
of its own, so no exact figure (the main table's, `siliconTable`'s, the census's covered or silicon line) can count these
rows; `docs/COVERAGE.md` publishes it in its own section and the demand census credits it on its own labelled line.
⭐ Z3-C10b (D543): class C's family C10b, VRCP14PD/PS and VRSQRT14PD/PS, at the SDM's STRICT 2^-14 and both formats
(`X86.Bound14`), at EVEX.128/256/512 and registers 0-31, unmasked, register sources, refereed by silicon alone (set BQ,
`hwprobe/mk_evexbound_rows.py --check`, the same method as set AP's); x86isa refuses every EVEX encoding (D543 P1). Their
note's `EVEX.128/256/512` is the census's credit token (D483 §2.6): the census files their `AVX-512 (register file)`
instances on this table's line, and no other AVX-512 spelling of a row here. -/
def boundTable : List Row :=
  [ { mnemonic := "rcpps", shapes := "x,x", note := "legacy SSE: each binary32 lane an approximate reciprocal (`Bound.rcpLane`); YMM 255:128 kept · T-BOUND: a normal lane's value is claimed only to satisfy the SDM's bound, relative error at most 1.5 · 2^-12 (`Bound.rcpWithin` / `Bound.rsqrtWithin`), and the model writes a canonical value inside it; the special cases (±0 and denormals to inf of their sign, NaN to its QNaN) and the frame are exact; no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses it (D449)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2B RCPPS" }
  , { mnemonic := "rcpss", shapes := "x,x", note := "legacy SSE: lane 0 as rcpps; bits 127:32 and YMM 255:128 kept · T-BOUND: a normal lane's value is claimed only to satisfy the SDM's bound, relative error at most 1.5 · 2^-12 (`Bound.rcpWithin` / `Bound.rsqrtWithin`), and the model writes a canonical value inside it; the special cases (±0 and denormals to inf of their sign, NaN to its QNaN) and the frame are exact; no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses it (D449)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2B RCPSS" }
  , { mnemonic := "rsqrtps", shapes := "x,x", note := "legacy SSE: each binary32 lane an approximate reciprocal square root (`Bound.rsqrtLane`); a negative source other than -0.0 (-inf included) the indefinite, +inf to +0; YMM 255:128 kept · T-BOUND: a normal lane's value is claimed only to satisfy the SDM's bound, relative error at most 1.5 · 2^-12 (`Bound.rcpWithin` / `Bound.rsqrtWithin`), and the model writes a canonical value inside it; the special cases (±0 and denormals to inf of their sign, NaN to its QNaN) and the frame are exact; no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses it (D449)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2B RSQRTPS" }
  , { mnemonic := "vrcpps", shapes := "x,x · y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256 (all eight lanes): as rcpps · T-BOUND: a normal lane's value is claimed only to satisfy the SDM's bound, relative error at most 1.5 · 2^-12 (`Bound.rcpWithin` / `Bound.rsqrtWithin`), and the model writes a canonical value inside it; the special cases (±0 and denormals to inf of their sign, NaN to its QNaN) and the frame are exact; no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses it (D449)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2B RCPPS" }
  , { mnemonic := "vrsqrtps", shapes := "x,x · y,y", note := "VEX.128 (YMM 255:128 zeroed) and VEX.256 (all eight lanes): as rsqrtps · T-BOUND: a normal lane's value is claimed only to satisfy the SDM's bound, relative error at most 1.5 · 2^-12 (`Bound.rcpWithin` / `Bound.rsqrtWithin`), and the model writes a canonical value inside it; the special cases (±0 and denormals to inf of their sign, NaN to its QNaN) and the frame are exact; no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses it (D449)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2B RSQRTPS" }
  , { mnemonic := "vrcp14pd", shapes := "x,x · y,y · z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, register source (Z3-C10b, D543): each binary64 lane an approximate reciprocal (`Bound14.rcp14Lane64`); DEST is not read; DEST[511:VL] := 0 · T-BOUND: a claimed lane's value is claimed only to satisfy the SDM's bound, relative error LESS THAN 2^-14 (`Bound14.rcp14Within64`), and the model writes a canonical value inside it; the special cases (±0 and a denormal up to 2^-1024 to inf of its sign, ±inf to ±0, NaN to its QNaN) and the frame are exact; a larger denormal, or a source above 2^1022, HALTS, not modelled (the SDM states no bound there; C10b.bound14_halts); no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses every EVEX encoding (D543 P1)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2C VRCP14PD" }
  , { mnemonic := "vrcp14ps", shapes := "x,x · y,y · z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, register source (Z3-C10b, D543): each binary32 lane an approximate reciprocal (`Bound14.rcp14Lane32`); DEST is not read; DEST[511:VL] := 0 · T-BOUND: a claimed lane's value is claimed only to satisfy the SDM's bound, relative error LESS THAN 2^-14 (`Bound14.rcp14Within32`), and the model writes a canonical value inside it; the special cases (±0 and a denormal up to 2^-128 to inf of its sign, ±inf to ±0, NaN to its QNaN) and the frame are exact; a larger denormal, or a source above 2^126, HALTS, not modelled (the SDM states no bound there; C10b.bound14_halts); no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses every EVEX encoding (D543 P1)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2C VRCP14PS" }
  , { mnemonic := "vrsqrt14pd", shapes := "x,x · y,y · z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, register source (Z3-C10b, D543): each binary64 lane an approximate reciprocal square root (`Bound14.rsqrt14Lane64`); DEST is not read; DEST[511:VL] := 0 · T-BOUND: a claimed lane's value is claimed only to satisfy the SDM's bound, relative error LESS THAN 2^-14 (`Bound14.rsqrt14Within64`), and the model writes a canonical value inside it; the special cases (±0 to inf of its sign, a negative value (-inf and a negative denormal included) the indefinite, +inf to +0, NaN to its QNaN) and the frame are exact; a positive denormal HALTS, not modelled (the SDM states no bound there; C10b.bound14_halts); no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses every EVEX encoding (D543 P1)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2C VRSQRT14PD" }
  , { mnemonic := "vrsqrt14ps", shapes := "x,x · y,y · z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, register source (Z3-C10b, D543): each binary32 lane an approximate reciprocal square root (`Bound14.rsqrt14Lane32`); DEST is not read; DEST[511:VL] := 0 · T-BOUND: a claimed lane's value is claimed only to satisfy the SDM's bound, relative error LESS THAN 2^-14 (`Bound14.rsqrt14Within32`), and the model writes a canonical value inside it; the special cases (±0 to inf of its sign, a negative value (-inf and a negative denormal included) the indefinite, +inf to +0, NaN to its QNaN) and the frame are exact; a positive denormal HALTS, not modelled (the SDM states no bound there; C10b.bound14_halts); no flag or MXCSR bit moves · LIMIT: no processor's bits are claimed, nor that two processors agree · register form only · x86isa refuses every EVEX encoding (D543 P1)",
      tier := .bound, decode := .xed, undefined := [], sdm := "Vol. 2C VRSQRT14PS" }
  ]

/-- ⭐⭐ Z1-4 (D485) — THE EVEX LANE TABLE: class A's family A1, the 56 `VBinKind`s the model computes at EVEX.128/256/512
and registers 0-31 by lane reuse (`EvexOp.bin`/`binm`: each 128-bit lane the VEX.256 row's own `vbinApply`), refereed by
silicon alone (set AV, `hwprobe/mk_evexa_rows.py`; x86isa refuses every EVEX encoding, D485 P1), then (Z1-5, D487, rows
57-69) family A2's 13 shifts (the seven `EvexOp` shift arms on `vshiftApply`, `vshiftvApply` and `vshiftdqApply`, set
AW, `hwprobe/mk_evexs_rows.py`; D487 P1), then (Z1-6, D488, rows 70-72) family A3's 3 moves (D483's arms at three more
`EvexMovKind`s, set AX, `hwprobe/mk_evexmova_rows.py`; D488 P1), then (Z1-7, D489, rows 73-78) family A4's 6 broadcasts
(three `EvexOp` arms on `bcast`, set AY, `hwprobe/mk_evexbc_rows.py`; D489 P1), then (Z1-8, D490, rows 79-91) family
A5's 13 in-lane imm shuffles, dups, abs and clmul (four `EvexOp` arms over `EvexLane1` and `EvexLane2`, set AZ,
`hwprobe/mk_evexsh_rows.py`; D490 P1), then (Z1-9, D492, rows 92-95) family A6's 4 cross-lane permutes (four `EvexOp`
arms over the imm8 and `EvexPermV`, set BA, `hwprobe/mk_evexperm_rows.py`; D492 P1), which are NOT lane reuse: the imm8
forms are VEX.256's `vpermqApply` on each 256-bit half, the variable forms one new fold, `vpermvAux`; then (Z1-9, D493,
rows 96-107) family A7's 12 widening moves (two `EvexOp` arms over (sx, `PmovKind`), set BB,
`hwprobe/mk_evexpmovx_rows.py`; D493 P1), NOT lane reuse either: one new fold, `vpmovxAux512`; then (Z1-10, D494,
rows 108-156) family A8's 49 FP kinds (six `EvexOp` arms, set BC, `hwprobe/mk_evexfp_rows.py`; D494 P1): lane reuse
with MXCSR for the arithmetic, FMA3 and same-width conversions, one new fold, `cvtpkEvex`, for the widening and
narrowing ones.
`Tests/AnchorsEvexA.lean`, `Tests/AnchorsEvexShift.lean`, `Tests/AnchorsEvexMovA.lean`, `Tests/AnchorsEvexBcast.lean`,
`Tests/AnchorsEvexShuf.lean`, `Tests/AnchorsEvexPerm.lean`, `Tests/AnchorsEvexPmovx.lean` and `Tests/AnchorsEvexFp.lean`
tie each family's rows to its guard (A5, A6, A7, A8: its kinds)
in both directions. An ATTRIBUTE of
mnemonics the model already implements at VEX.256 (a `siliconTable` VEX.256 row or a VEX-table row), so it is NOT part of
`siliconTable`, whose EVEX token would carve the row out of the silicon set (D485 §3.3). The demand census reads it into
`evex_lane` and credits a member's `AVX-512 (register file)` instances as `evex:<m>` on the EVEX line; `docs/COVERAGE.md`
publishes it as one `EVEX lane:` line. Each family ordered by the corpus's demand (D485 §1, D487 §1, D488 §1, D489 §1,
D490 §1, D492 §1, D493 §1, D494 §1). -/
def evexLaneTable : List Row :=
  [ { mnemonic := "vpaddw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDW" }
  , { mnemonic := "vpmulhrsw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHRSW" }
  , { mnemonic := "vpaddd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDD" }
  , { mnemonic := "vpmulld", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLD" }
  , { mnemonic := "vpmaddubsw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDUBSW" }
  , { mnemonic := "vpshufb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFB" }
  , { mnemonic := "vpaddsw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSW" }
  , { mnemonic := "vpunpcklwd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLWD" }
  , { mnemonic := "vpunpckhwd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHWD" }
  , { mnemonic := "vpsubw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBW" }
  , { mnemonic := "vpsubd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBD" }
  , { mnemonic := "vpsubsw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSW" }
  , { mnemonic := "vpackssdw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSDW" }
  , { mnemonic := "vpackuswb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSWB" }
  , { mnemonic := "vpunpcklbw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLBW" }
  , { mnemonic := "vpminsd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSD" }
  , { mnemonic := "vpmaxsd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSD" }
  , { mnemonic := "vpunpckhbw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHBW" }
  , { mnemonic := "vpunpcklqdq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLQDQ" }
  , { mnemonic := "vpunpckhqdq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHQDQ" }
  , { mnemonic := "vpunpckldq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLDQ" }
  , { mnemonic := "vpmullw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLW" }
  , { mnemonic := "vpunpckhdq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKHDQ" }
  , { mnemonic := "vpsubusb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSB" }
  , { mnemonic := "vpminub", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUB" }
  , { mnemonic := "vpmaddwd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMADDWD" }
  , { mnemonic := "vpsubb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBB" }
  , { mnemonic := "vpminsw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSW" }
  , { mnemonic := "vpmaxsw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXSW" }
  , { mnemonic := "vpsadbw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSADBW" }
  , { mnemonic := "vpmulhw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHW" }
  , { mnemonic := "vpmaxub", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUB" }
  , { mnemonic := "vpsubusw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBUSW" }
  , { mnemonic := "vpaddb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDB" }
  , { mnemonic := "vpaddsb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDSB" }
  , { mnemonic := "vpavgw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGW" }
  , { mnemonic := "vpackusdw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKUSDW" }
  , { mnemonic := "vpmaxuw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUW" }
  , { mnemonic := "vpminud", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUD" }
  , { mnemonic := "vpminuw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUW" }
  , { mnemonic := "vandpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPD" }
  , { mnemonic := "vpaddq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDQ" }
  , { mnemonic := "vandps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPS" }
  , { mnemonic := "vpacksswb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PACKSSWB" }
  , { mnemonic := "vpaddusw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSW" }
  , { mnemonic := "vpaddusb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDUSB" }
  , { mnemonic := "vorpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ORPD" }
  , { mnemonic := "vxorpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XORPD" }
  , { mnemonic := "vxorps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2D XORPS" }
  , { mnemonic := "vpavgb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAVGB" }
  , { mnemonic := "vpsubsb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBSB" }
  , { mnemonic := "vorps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B ORPS" }
  , { mnemonic := "vpmulhuw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULHUW" }
  , { mnemonic := "vandnps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDNPS" }
  , { mnemonic := "vandnpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDNPD" }
  , { mnemonic := "vpsubq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-4, D485): each 128-bit lane is the VEX.256 row's own function (`vbinApply`), DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D485 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBQ" }
  -- ⭐ Z1-5 (D487): class A's family A2, the shifts (rows 57-69), in the corpus's demand order (D487 §1): seven `EvexOp`
  -- arms, each on its VEX.256 twin's own helper, refereed by set AW (`hwprobe/mk_evexs_rows.py`).
  , { mnemonic := "vpsrad", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW/PSRAD/PSRAQ" }
  , { mnemonic := "vpsrlw", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "vpslld", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vpsraw", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRAW/PSRAD/PSRAQ" }
  , { mnemonic := "vpsrld", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "vpsravd", shapes := "x,x,x · y,y,y · z,z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftvApply`), each element's count its own; register forms only; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSRAVD" }
  , { mnemonic := "vpsrlq", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLW/PSRLD/PSRLQ" }
  , { mnemonic := "vpsllw", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vpsllq", shapes := "x,x,i · x,m,i · x,x,x · x,x,m · y,y,i · y,m,i · y,y,x · y,y,m · z,z,i · z,m,i · z,z,x · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftApply`), by imm8 (the source a register or the len/8 bytes at m) or by ONE count, bits 63:0 of an xmm register or of the 16 bytes at m128, for every lane; no alignment rule; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vpsrldq", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftdqApply`), each 128-bit lane by imm8 bytes (0 at imm8 > 15), the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSRLDQ" }
  , { mnemonic := "vpslldq", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftdqApply`), each 128-bit lane by imm8 bytes (0 at imm8 > 15), the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLDQ" }
  , { mnemonic := "vpsllvd", shapes := "x,x,x · y,y,y · z,z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftvApply`), each element's count its own; register forms only; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSLLVD" }
  , { mnemonic := "vpsrlvd", shapes := "x,x,x · y,y,y · z,z,z", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-5, D487): each 128-bit lane is the VEX.256 row's own function (`vshiftvApply`), each element's count its own; register forms only; DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D487 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSRLVD" }
  -- ⭐ Z1-6 (D488): class A's family A3, the moves (rows 70-72), in the corpus's demand order (D488 §1): three
  -- `EvexMovKind`s on D483's `mov`/`load`/`store` arms, refereed by set AX (`hwprobe/mk_evexmova_rows.py`).
  , { mnemonic := "vmovups", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-6, D488): D483's move arms at an `EvexMovKind` of its own (`.ups`), the len/8 bytes moved, DEST[511:VL] := 0 on a register write; no alignment rule · x86isa refuses every EVEX encoding (D488 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVUPS" }
  , { mnemonic := "vmovaps", shapes := "x,x · x,m · m,x · y,y · y,m · m,y · z,z · z,m · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-6, D488): D483's move arms at an `EvexMovKind` of its own (`.aps`), the len/8 bytes moved, DEST[511:VL] := 0 on a register write; a memory access must be len/8-byte aligned (16, 32, 64), else #GP(0) · x86isa refuses every EVEX encoding (D488 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVAPS" }
  , { mnemonic := "vmovntdq", shapes := "m,x · m,y · m,z", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-6, D488): D483's move arms at an `EvexMovKind` of its own (`.ntdq`), STORE ONLY: the len/8 bytes written, len/8-byte aligned (16, 32, 64), else #GP(0); the non-temporal hint changes no value this model reads back (D488 §2.1) · x86isa refuses every EVEX encoding (D488 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVNTDQ" }
  -- ⭐ Z1-7 (D489): class A's family A4, the broadcasts (rows 73-78), in the corpus's demand order (D489 §1): three
  -- `EvexOp` arms on the VEX row's own `bcast` lane, refereed by set AY (`hwprobe/mk_evexbc_rows.py`).
  , { mnemonic := "vpbroadcastd", shapes := "x,x · x,m · x,g · y,x · y,m · y,g · z,x · z,m · z,g", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-7, D489): every lane is the VEX.256 row's own `bcast sz` of the source's low element, from an xmm register 0-31, from memory, or (EVEX-only) from a GPR's low bits (r64 for q); DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D489 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vpbroadcastw", shapes := "x,x · x,m · x,g · y,x · y,m · y,g · z,x · z,m · z,g", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-7, D489): every lane is the VEX.256 row's own `bcast sz` of the source's low element, from an xmm register 0-31, from memory, or (EVEX-only) from a GPR's low bits (r64 for q); DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D489 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vpbroadcastq", shapes := "x,x · x,m · x,g · y,x · y,m · y,g · z,x · z,m · z,g", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-7, D489): every lane is the VEX.256 row's own `bcast sz` of the source's low element, from an xmm register 0-31, from memory, or (EVEX-only) from a GPR's low bits (r64 for q); DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D489 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vpbroadcastb", shapes := "x,x · x,m · x,g · y,x · y,m · y,g · z,x · z,m · z,g", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-7, D489): every lane is the VEX.256 row's own `bcast sz` of the source's low element, from an xmm register 0-31, from memory, or (EVEX-only) from a GPR's low bits (r64 for q); DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D489 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCAST" }
  , { mnemonic := "vbroadcastss", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-7, D489): every lane is the VEX.256 row's own `bcast sz` (VPBROADCASTD's bit function) of the source's low dword, from an xmm register 0-31 or from memory; DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D489 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  , { mnemonic := "vbroadcastsd", shapes := "y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-7, D489): every lane is the VEX.256 row's own `bcast sz` (VPBROADCASTQ's bit function) of the source's low qword, from an xmm register 0-31 or from memory; no EVEX.128 form (#UD); DEST[511:VL] := 0; no alignment rule · x86isa refuses every EVEX encoding (D489 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBROADCAST" }
  -- ⭐ Z1-8 (D490): class A's family A5, the in-lane imm shuffles, dups, abs and clmul (rows 79-91), in the corpus's
  -- demand order (D490 §1, a tie broken by name): four `EvexOp` arms on the VEX.256 rows' own lane functions, refereed by
  -- set AZ (`hwprobe/mk_evexsh_rows.py`).
  , { mnemonic := "vpabsw", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vabsApply .w`), the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSW" }
  , { mnemonic := "vpalignr", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`valignrApply`: that lane's own src1:src2 concatenation shifted by 8·imm8, 0 at imm8 ≥ 32), with the one imm8; src2 a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PALIGNR" }
  , { mnemonic := "vpshufd", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufApply .d`), with the one imm8; the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFD" }
  , { mnemonic := "vshufpd", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufpApply .pd`), lane i at imm8[2i+1:2i] (`VShufpKind.laneSel`: lanes 2 and 3 read bits 5:4 and 7:6); src2 a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHUFPD" }
  , { mnemonic := "vmovshdup", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufApply .shdup`: dwords 1, 1, 3, 3); the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSHDUP" }
  , { mnemonic := "vshufps", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufpApply .ps`), with the one imm8; src2 a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SHUFPS" }
  , { mnemonic := "vmovsldup", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufApply .sldup`: dwords 0, 0, 2, 2); the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVSLDUP" }
  , { mnemonic := "vmovddup", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (that lane's low quadword in both halves); the source a register, or memory, where lane i reads the 8 bytes at m + 16i (EVEX.128's operand is m64; no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVDDUP" }
  , { mnemonic := "vpclmulqdq", shapes := "x,x,x,i · x,x,m,i · y,y,y,i · y,y,m,i · z,z,z,i · z,z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`pclmulApply`: src1's quadword imm8[0] times src2's quadword imm8[4], carry-less), with the one imm8; src2 a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0; needs VPCLMULQDQ (CPUID 07H.0:ECX[10]) · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCLMULQDQ" }
  , { mnemonic := "vpabsd", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vabsApply .d`), the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSD" }
  , { mnemonic := "vpabsb", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vabsApply .b`), the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PABSB" }
  , { mnemonic := "vpshufhw", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufApply .hw`: that lane's high four words selected, its low quadword copied), with the one imm8; the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFHW" }
  , { mnemonic := "vpshuflw", shapes := "x,x,i · x,m,i · y,y,i · y,m,i · z,z,i · z,m,i", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-8, D490): each 128-bit lane is the VEX.256 row's own function (`vshufApply .lw`: that lane's low four words selected, its high quadword copied), with the one imm8; the source a register or the len/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D490 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSHUFLW" }
  -- ⭐ Z1-9 (D492): class A's family A6, the cross-lane permutes (rows 92-95), in the corpus's demand order (D492
  -- §1): four `EvexOp` arms (`permi`/`permim` on `vpermqApply` per 256-bit half, `permv`/`permvm` on the one new fold
  -- `vpermvAux`), refereed by set BA (`hwprobe/mk_evexperm_rows.py`).
  , { mnemonic := "vpermq", shapes := "y,y,i · y,m,i · z,z,i · z,m,i · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.256/512 at registers 0-31, unmasked (Z1-9, D492; NOT lane reuse): by imm8, the VEX.256 row's own `vpermqApply` on each 256-bit half with the one imm8 (a qword never leaves its half); by a variable index (EVEX-only), qword i := the data's qword (idx.q[i] mod len/64) (`vpermvAux`), idx = EVEX.vvvv, the data a register or the len/8 bytes at m (no alignment rule); no EVEX.128 form (#UD); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D492 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMQ" }
  , { mnemonic := "vpermd", shapes := "y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.256/512 at registers 0-31, unmasked (Z1-9, D492; NOT lane reuse): dword i := the data's dword (idx.d[i] mod len/32) (`vpermvAux`: & 7 at EVEX.256, VEX.256's rule; & 15 at EVEX.512), idx = EVEX.vvvv, the data a register or the len/8 bytes at m (no alignment rule); no EVEX.128 form (#UD); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D492 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMD" }
  , { mnemonic := "vpermps", shapes := "y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.256/512 at registers 0-31, unmasked (Z1-9, D492; NOT lane reuse): VPERMD's rule under the FP spelling: dword i := the data's dword (idx.d[i] mod len/32) (`vpermvAux`: & 7 at EVEX.256, VEX.256's rule; & 15 at EVEX.512), idx = EVEX.vvvv, the data a register or the len/8 bytes at m (no alignment rule); no EVEX.128 form (#UD); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D492 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMPS" }
  , { mnemonic := "vpermpd", shapes := "y,y,i · y,m,i · z,z,i · z,m,i · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.256/512 at registers 0-31, unmasked (Z1-9, D492; NOT lane reuse): by imm8, VPERMQ's `vpermqApply` (the VEX.256.W1 row) on each 256-bit half with the one imm8 (a qword never leaves its half); by a variable index (EVEX-only), qword i := the data's qword (idx.q[i] mod len/64) (`vpermvAux`), idx = EVEX.vvvv, the data a register or the len/8 bytes at m (no alignment rule); no EVEX.128 form (#UD); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D492 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPERMPD" }
  -- ⭐ Z1-9 (D493): class A's family A7, the widening moves (rows 96-107), in the corpus's demand order (D493 §1), the
  -- six kinds with no demand after them by name: two `EvexOp` arms over (sx, `PmovKind`) on the one new fold
  -- `vpmovxAux512`, refereed by set BB (`hwprobe/mk_evexpmovx_rows.py`).
  , { mnemonic := "vpmovzxbw", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): word i := the source's byte i, zero-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxwd", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): dword i := the source's word i, zero-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxbq", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): qword i := the source's byte i, zero-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxdq", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): qword i := the source's dword i, zero-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovzxbd", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): dword i := the source's byte i, zero-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  , { mnemonic := "vpmovsxbw", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): word i := the source's byte i, sign-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxbd", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): dword i := the source's byte i, sign-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxbq", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): qword i := the source's byte i, sign-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxdq", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): qword i := the source's dword i, sign-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxwd", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): dword i := the source's word i, sign-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovsxwq", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): qword i := the source's word i, sign-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVSX" }
  , { mnemonic := "vpmovzxwq", shapes := "x,x · x,m · y,x · y,m · z,x · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z1-9, D493; NOT lane reuse): qword i := the source's word i, zero-extended, for the len/t elements in order (`vpmovxAux512`), from the register's low len·f/t bits or the len·f/t/8 bytes at m (no alignment rule); DEST[511:VL] := 0 · x86isa refuses every EVEX encoding (D493 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMOVZX" }
  -- ⭐ Z1-10 (D494): class A's family A8, FP arithmetic, the 36 packed FMA3 kinds and the 7 packed conversions
  -- (rows 108-156), in the corpus's demand order (D494 §1), the 24 kinds with no demand after them by name: six
  -- `EvexOp` arms (lane reuse with MXCSR; one new fold, `cvtpkEvex`), refereed by set BC (`hwprobe/mk_evexfp_rows.py`).
  , { mnemonic := "vfmadd213pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213PD" }
  , { mnemonic := "vfmadd213ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213PS" }
  , { mnemonic := "vsubpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`vparithAll`) under MXCSR.RC, MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPD" }
  , { mnemonic := "vmulpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`vparithAll`) under MXCSR.RC, MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPD" }
  , { mnemonic := "vaddpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`vparithAll`) under MXCSR.RC, MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPD" }
  , { mnemonic := "vmulps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`vparithAll`) under MXCSR.RC, MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPS" }
  , { mnemonic := "vfnmadd231pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231PD" }
  , { mnemonic := "vfnmadd231ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231PS" }
  , { mnemonic := "vcvtdq2ps", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit unit is the VEX row's own `cvtpkAll`, MXCSR's sticky flags the OR over every unit of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PS" }
  , { mnemonic := "vsubps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`vparithAll`) under MXCSR.RC, MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPS" }
  , { mnemonic := "vcvtps2pd", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, (Z1-10, D494; NOT lane reuse): `cvtpkEvex`, unit i from the source's quadword i, so a len/2-bit source (the register's low half or len/16 bytes at m), the flags the OR over every unit, DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (Z2-8, D584: `evexSaeTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2PD" }
  , { mnemonic := "vfmsub213pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213PD" }
  , { mnemonic := "vcvtdq2pd", shapes := "x,x · x,m · y,x · y,m · z,y · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, (Z1-10, D494; NOT lane reuse): `cvtpkEvex`, unit i from the source's quadword i, so a len/2-bit source (the register's low half or len/16 bytes at m), the flags the OR over every unit, DEST[511:VL] := 0; no alignment rule; no embedded rounding (Z4) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PD" }
  , { mnemonic := "vfmadd231pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231PD" }
  , { mnemonic := "vfnmadd132pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD132PD" }
  , { mnemonic := "vfnmadd132ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD132PS" }
  , { mnemonic := "vaddps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`vparithAll`) under MXCSR.RC, MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPS" }
  , { mnemonic := "vcvtpd2ps", shapes := "x,x · x,m · x,y · x,m · y,z · y,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, (Z1-10, D494; NOT lane reuse): `cvtpkEvex`, unit i into bits 64i+63:64i, so a len/2-bit result with bits 511:len/2 zeroed, the flags the OR over every unit, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPD2PS" }
  , { mnemonic := "vcvttps2dq", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit unit is the VEX row's own `cvtpkAll`, MXCSR's sticky flags the OR over every unit of the length, DEST[511:VL] := 0; no alignment rule; no embedded rounding (Z4) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTPS2DQ" }
  , { mnemonic := "vfmadd132pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD132PD" }
  , { mnemonic := "vfmadd132ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD132PS" }
  , { mnemonic := "vfnmadd213pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213PD" }
  , { mnemonic := "vfnmadd213ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213PS" }
  , { mnemonic := "vfmadd231ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231PS" }
  , { mnemonic := "vcvtps2dq", shapes := "x,x · x,m · y,y · y,m · z,z · z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit unit is the VEX row's own `cvtpkAll`, MXCSR's sticky flags the OR over every unit of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2DQ" }
  , { mnemonic := "vcvttpd2dq", shapes := "x,x · x,m · x,y · x,m · y,z · y,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, (Z1-10, D494; NOT lane reuse): `cvtpkEvex`, unit i into bits 64i+63:64i, so a len/2-bit result with bits 511:len/2 zeroed, the flags the OR over every unit, DEST[511:VL] := 0; no alignment rule; no embedded rounding (Z4) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTTPD2DQ" }
  , { mnemonic := "vfmaddsub132pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB132PD" }
  , { mnemonic := "vfmaddsub132ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB132PS" }
  , { mnemonic := "vfmaddsub213pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB213PD" }
  , { mnemonic := "vfmaddsub213ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB213PS" }
  , { mnemonic := "vfmaddsub231pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB231PD" }
  , { mnemonic := "vfmaddsub231ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADDSUB231PS" }
  , { mnemonic := "vfmsub132pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB132PD" }
  , { mnemonic := "vfmsub132ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB132PS" }
  , { mnemonic := "vfmsub213ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213PS" }
  , { mnemonic := "vfmsub231pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231PD" }
  , { mnemonic := "vfmsub231ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 on the register form, refereed (Z4-R, D557: `evexRndTable`) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231PS" }
  , { mnemonic := "vfmsubadd132pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD132PD" }
  , { mnemonic := "vfmsubadd132ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD132PS" }
  , { mnemonic := "vfmsubadd213pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD213PD" }
  , { mnemonic := "vfmsubadd213ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD213PS" }
  , { mnemonic := "vfmsubadd231pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD231PD" }
  , { mnemonic := "vfmsubadd231ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUBADD231PS" }
  , { mnemonic := "vfnmsub132pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB132PD" }
  , { mnemonic := "vfnmsub132ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB132PS" }
  , { mnemonic := "vfnmsub213pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB213PD" }
  , { mnemonic := "vfnmsub213ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB213PS" }
  , { mnemonic := "vfnmsub231pd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB231PD" }
  , { mnemonic := "vfnmsub231ps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (Z1-10, D494): each 128-bit lane is the VEX.256 row's own function (`fmaAll`, one rounding under MXCSR.RC; dst is operand 1), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; embedded rounding `{er}` at EVEX.512 is stepped (`EvexOp.erOk`, Z4-R) but neither refereed nor credited (not in set BS) · x86isa refuses every EVEX encoding (D494 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMSUB231PS" }
  ]

/-- ⭐ Z2-10 (D586): VMIN AND VMAX AT EVEX. Four mnemonics the model implements at VEX.256 (`siliconTable` rows, D437), each now also at
EVEX.128, .256 and .512, registers 0-31, unmasked, by two `EvexOp` arms over the VEX rows' lane (`minmaxVec`), refereed by silicon (set CF,
`hwprobe/mk_evexmm_rows.py`; x86isa refuses every EVEX encoding, D481 §1). The same attribute and the same credit as `evexLaneTable`'s
(`evex:<m>` on the EVEX line, the one `EVEX lane:` line), in a table of its own because D494's theorem states that table's last rows.
`Tests/AnchorsEvexMm.lean` ties it to its kinds. In the corpus's demand order (D586). ⭐ D595: and VPMAXUD, the one doubleword integer minimum or
maximum set AV did not read, by `EvexOp.bin .maxud` (set CM, `hwprobe/mk_evexmd_rows.py`); `Tests/AnchorsEvexMd.lean` ties it. ⭐ D597: and VDIVPS/PD, by
`EvexOp.parith .div`, A8's arm with its guard gone (set CO, `hwprobe/mk_evexsd_rows.py`; `Tests/AnchorsEvexSd.lean`). -/
def evexMinMaxTable : List Row :=
  [ { mnemonic := "vminpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-10, D586): each element by the VEX row's lane (SRC1 where strictly less, else SRC2, so SRC2 on a NaN or two zeros; IE on any NaN, DE), MXCSR's sticky flags the OR over every element, DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (`evexSaeTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPD" }
  , { mnemonic := "vminps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-10, D586): each element by the VEX row's lane (SRC1 where strictly less, else SRC2, so SRC2 on a NaN or two zeros; IE on any NaN, DE), MXCSR's sticky flags the OR over every element, DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (`evexSaeTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPS" }
  , { mnemonic := "vmaxpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-10, D586): each element by the VEX row's lane (SRC1 where strictly greater, else SRC2, so SRC2 on a NaN or two zeros; IE on any NaN, DE), MXCSR's sticky flags the OR over every element, DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (`evexSaeTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPD" }
  , { mnemonic := "vmaxps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked (Z2-10, D586): each element by the VEX row's lane (SRC1 where strictly greater, else SRC2, so SRC2 on a NaN or two zeros; IE on any NaN, DE), MXCSR's sticky flags the OR over every element, DEST[511:VL] := 0; no alignment rule; `{sae}` at EVEX.512 on the register form, refereed (`evexSaeTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPS" }
  , { mnemonic := "vpmaxud", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, plain and under a write mask, by lane reuse (D595): each 128-bit lane is the VEX.256 row's own function (`vbinApply .maxud`), each doubleword the larger of two UNSIGNED ones, DEST[511:VL] := 0; no flag, no alignment rule; `{1toN}` on the memory source, refereed (`evexBcstTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUD/PMAXUQ" }
  , { mnemonic := "vdivps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (D597): each 128-bit lane is the VEX.256 row's own function (`vparithAll .div`, one rounding under MXCSR.RC; a finite nonzero value over zero is ±∞ with ZE and without DE), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; `{er}` at EVEX.512 on the register form, refereed (`evexRndTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPS" }
  , { mnemonic := "vdivpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "EVEX.128/256/512 at registers 0-31, unmasked, by lane reuse (D597): each 128-bit lane is the VEX.256 row's own function (`vparithAll .div`, one rounding under MXCSR.RC; a finite nonzero value over zero is ±∞ with ZE and without DE), MXCSR's sticky flags the OR over every lane of the length, DEST[511:VL] := 0; no alignment rule; `{er}` at EVEX.512 on the register form, refereed (`evexRndTable`) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPD" }
  ]

/-- ⭐ Z3-C4 (D522): the EVEX.128 table. Fifteen mnemonics the model implements at VEX.128 only (`siliconTable` rows with no
VEX.256 row), each now also at EVEX.128, registers 0-31, unmasked, by seven `EvexOp` arms that are their VEX twins' meaning
(`movg`, `movgld`, `movgst`, `loadq`, `storeq`, `extr`, `insr`; at registers 0-15 each IS its twin, `X86.C4.*_lo`, by
`rfl`), refereed by silicon (set BD, `hwprobe/mk_evexc4_rows.py`; x86isa refuses every EVEX encoding, D522 P1). An
ATTRIBUTE, read as `evexLaneTable` is and carved out of nothing: NOT a `siliconTable` EVEX note token, which would carve
the mnemonic out of the silicon set and move its legacy and VEX.128 credit off the silicon line (D522 §1). The demand
census reads it into `evex_128` and credits a member's `AVX-512 (register file)` instances as `evex:<m>` on the EVEX line,
refusing a member outside `silicon` ∖ `silicon256`; `docs/COVERAGE.md` publishes it as one `EVEX 128:` line. The seven
demanded mnemonics first, by the corpus's demand (D495 §1), then the eight their arms implement with none (D522 §1: an
implemented form is a refereed form). `shapes` and `sdm` are each `siliconTable` row's own. -/
def evex128Table : List Row :=
  [ { mnemonic := "vmovq", shapes := "x,r · r,x · x,m · m,x", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `movg`, `movgld`, `movgst`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVD/MOVQ" }
  , { mnemonic := "vmovhps", shapes := "x,x,m · m,x", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `loadq`, `storeq`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHPS" }
  , { mnemonic := "vpextrd", shapes := "r,x,i · m,x,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `extr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB/PEXTRD/PEXTRQ" }
  , { mnemonic := "vmovd", shapes := "x,r · r,x · x,m · m,x", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `movg`, `movgld`, `movgst`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVD/MOVQ" }
  , { mnemonic := "vmovlps", shapes := "x,x,m · m,x", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `loadq`, `storeq`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLPS" }
  , { mnemonic := "vpinsrb", shapes := "x,x,r,i · x,x,m,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `insr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB/PINSRD/PINSRQ" }
  , { mnemonic := "vpinsrw", shapes := "x,x,r,i · x,x,m,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `insr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRW" }
  , { mnemonic := "vmovlpd", shapes := "x,x,m · m,x", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `loadq`, `storeq`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVLPD" }
  , { mnemonic := "vmovhpd", shapes := "x,x,m · m,x", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `loadq`, `storeq`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MOVHPD" }
  , { mnemonic := "vpextrb", shapes := "r,x,i · m,x,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `extr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB/PEXTRD/PEXTRQ" }
  , { mnemonic := "vpextrw", shapes := "r,x,i · m,x,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `extr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRW" }
  , { mnemonic := "vpextrq", shapes := "r,x,i · m,x,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `extr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PEXTRB/PEXTRD/PEXTRQ" }
  , { mnemonic := "vextractps", shapes := "m,x,i · r,x,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `extr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A EXTRACTPS" }
  , { mnemonic := "vpinsrd", shapes := "x,x,r,i · x,x,m,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `insr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB/PINSRD/PINSRQ" }
  , { mnemonic := "vpinsrq", shapes := "x,x,r,i · x,x,m,i", note := "EVEX.128 at registers 0-31, unmasked (Z3-C4, D522): its VEX.128 twin's meaning by `insr`, DEST[511:128] := 0; no alignment rule · x86isa refuses every EVEX encoding (D522 P1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PINSRB/PINSRD/PINSRQ" }
  ]

/-- ⭐ Z4-B (D556 §6, B4): the BROADCAST table. Twenty mnemonics the model computes at EVEX unbroadcast (each an EVEX
`siliconTable` row, an `evexLaneTable` row or `evexMinMaxTable`'s vpmaxud) that it also computes with EVEX.b set on the memory source, the `{1toN}`
spelling: `Op.evexb`, stepped by `stepEvexBcst`, which replicates the element at the address over a memory VIEW and runs
the unbroadcast form's own arm unchanged. Refereed by silicon on both vendors (set BR, `hwprobe/mk_evexbcst_rows.py`,
400 rows, 0 disagreements on an Intel Xeon 6975P-C and an AMD EPYC 9V45); x86isa refuses every EVEX encoding (D481 §1).
An ATTRIBUTE, read as `evex128Table` is and carved out of nothing. The demand census reads it into `evex_bcst` and credits
a member's `AVX-512 (broadcast, unmasked)` instances exactly as it credits the member's register-file instances (the same
key, on the EVEX line), refusing a member that has no EVEX credit unbroadcast; `docs/COVERAGE.md` publishes it as one
`EVEX bcst:` line. The first nineteen are exactly set BR's IN set, in its demand order: `mk_evexbcst_rows.py --selftest`
refuses a table that differs from it, and `Tests/AnchorsEvexBcst.lean` ties each row to a `.evexb` form with a broadcast
width. The last, vpmaxud (2 in demand), came with its first EVEX credit (D595): set CM reads it, and
`Tests/AnchorsEvexMd.lean` ties it. `shapes` are the `{1toN}`
forms' own; `sdm` is each unbroadcast row's. -/
def evexBcstTable : List Row :=
  [ { mnemonic := "vpdpwssd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPDPWSSD" }
  , { mnemonic := "vpmulld", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMULLD" }
  , { mnemonic := "vpaddd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDD" }
  , { mnemonic := "vgf2p8affineqb", shapes := "x,x,m,i · y,y,m,i · z,z,m,i", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A GF2P8AFFINEQB" }
  , { mnemonic := "vpxord", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" }
  , { mnemonic := "vpord", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B POR" }
  , { mnemonic := "vpandd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" }
  , { mnemonic := "vpsubd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSUBD" }
  , { mnemonic := "vpternlogd", shapes := "x,x,m,i · y,y,m,i · z,z,m,i", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTERNLOGD/VPTERNLOGQ" }
  , { mnemonic := "vpandq", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PAND" }
  , { mnemonic := "vpminud", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINUD" }
  , { mnemonic := "vpxorq", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PXOR" }
  , { mnemonic := "vpaddq", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PADDQ" }
  , { mnemonic := "vandpd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPD" }
  , { mnemonic := "vandps", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ANDPS" }
  , { mnemonic := "vpminsd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMINSD" }
  , { mnemonic := "vpsllq", shapes := "x,m,i · y,m,i · z,m,i", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PSLLW/PSLLD/PSLLQ" }
  , { mnemonic := "vpunpcklqdq", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a qword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PUNPCKLQDQ" }
  , { mnemonic := "vpdpbusd", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, unmasked (Z4-B, D556): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPDPBUSD" }
  , { mnemonic := "vpmaxud", shapes := "x,x,m · y,y,m · z,z,m", note := "EVEX.b `{1toN}` on the memory source at EVEX.128/256/512, registers 0-31, plain and under a write mask (D595, set CM): the element at the address (a dword) replicated to the source's length, then the unbroadcast form's own arm (`stepEvexBcst`, a memory view); no alignment rule · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PMAXUD/PMAXUQ" }
  ]

/-- ⭐ Z4-R (D557 §7): the EMBEDDED-ROUNDING table. Twenty-four mnemonics, set BS's twenty and then set CO's four (D597), the model computes at EVEX unbroadcast (each an
`evexLaneTable` row of family A8) that it also computes with EVEX.b set on the register form, the `{er}` spelling:
`Op.evexr`, stepped by `stepEvexRnd`, which runs the unbroadcast form's own arm on an MXCSR VIEW (the instruction's
rounding control, every exception masked) and restores MXCSR, so no flag is written (SAE). Refereed by silicon (set BS,
`hwprobe/mk_evexer_rows.py`, 480 rows over the four rounding controls, MXCSR read after); x86isa refuses every EVEX
encoding (D481 §1). An ATTRIBUTE, read as `evexBcstTable` is: the demand census credits a member's
`AVX-512 (embedded rounding, unmasked)` instances exactly as it credits the member's register-file instances, refusing a
member with no EVEX credit unbroadcast; `docs/COVERAGE.md` publishes it as one `EVEX er:` line. Exactly set BS's IN set,
in its demand order (`mk_evexer_rows.py --selftest` refuses a table that differs). `shapes` are the `{er}` forms' own;
`sdm` is each unbroadcast row's. -/
def evexRndTable : List Row :=
  [ { mnemonic := "vfmadd213pd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213PD" }
  , { mnemonic := "vfmadd231pd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231PD" }
  , { mnemonic := "vfmadd213ps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD213PS" }
  , { mnemonic := "vmulpd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPD" }
  , { mnemonic := "vmulps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MULPS" }
  , { mnemonic := "vsubps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPS" }
  , { mnemonic := "vaddpd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPD" }
  , { mnemonic := "vsubpd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B SUBPD" }
  , { mnemonic := "vaddps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A ADDPS" }
  , { mnemonic := "vfmadd231ps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMADD231PS" }
  , { mnemonic := "vfnmadd231pd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231PD" }
  , { mnemonic := "vfnmadd231ps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD231PS" }
  , { mnemonic := "vfmsub213pd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213PD" }
  , { mnemonic := "vfnmadd213ps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213PS" }
  , { mnemonic := "vfnmadd213pd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFNMADD213PD" }
  , { mnemonic := "vfmsub213ps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB213PS" }
  , { mnemonic := "vfmsub231pd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231PD" }
  , { mnemonic := "vfmsub231ps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFMSUB231PS" }
  , { mnemonic := "vcvtdq2ps", shapes := "z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTDQ2PS" }
  , { mnemonic := "vcvtpd2ps", shapes := "y,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, unmasked (Z4-R, D557): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPD2PS" }
  , { mnemonic := "vscalefpd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D597, set CO): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCALEFPD" }
  , { mnemonic := "vscalefps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D597, set CO): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCALEFPS" }
  , { mnemonic := "vdivps", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D597, set CO): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPS" }
  , { mnemonic := "vdivpd", shapes := "z,z,z", note := "EVEX.b `{er}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D597, set CO): the instruction's rounding control in place of MXCSR.RC and every exception suppressed, then the unbroadcast form's own arm (`stepEvexRnd`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A DIVPD" }
  ]

/-- ⭐ Z2-8 (D584): the `{sae}` table. Fifteen mnemonics the model computes at EVEX (four EVEX `siliconTable` rows, an
`evexLaneTable` row of family A8, since Z2-10, D586, `evexMinMaxTable`'s four, and since D596 set CN's six, the last) that it also computes with EVEX.b set on the register form, the `{sae}` spelling: `Op.evexs`,
stepped by `stepEvexSae`, which runs the plain form's own arm on an MXCSR VIEW (every exception masked, RC kept) and restores
MXCSR, so no flag is written. Refereed by silicon (sets CD, CF and CN, `hwprobe/mk_evexsae_rows.py`, `mk_evexmm_rows.py` and `mk_evexrs_rows.py`, MXCSR read after); x86isa refuses every
EVEX encoding (D481 §1). An ATTRIBUTE, read as `evexRndTable` is: the demand census credits a member's
`AVX-512 (suppress all exceptions, unmasked)` instances exactly as its register-file instances. NOT here, though `saeOk` holds of
them: VCVTTPS2DQ and VCVTTPD2DQ, refereed by set CD with no use in the corpus. -/
def evexSaeTable : List Row :=
  [ { mnemonic := "vgetexpps", shapes := "z,z", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-8, D584): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETEXPPS" }
  , { mnemonic := "vgetexppd", shapes := "z,z", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-8, D584): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETEXPPD" }
  , { mnemonic := "vcvtps2pd", shapes := "z,y", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-8, D584): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CVTPS2PD" }
  , { mnemonic := "vminpd", shapes := "z,z,z", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-10, D586): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPD" }
  , { mnemonic := "vminps", shapes := "z,z,z", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-10, D586): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MINPS" }
  , { mnemonic := "vmaxpd", shapes := "z,z,z", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-10, D586): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPD" }
  , { mnemonic := "vmaxps", shapes := "z,z,z", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-10, D586): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B MAXPS" }
  , { mnemonic := "vgetmantpd", shapes := "z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-10, D586): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETMANTPD" }
  , { mnemonic := "vgetmantps", shapes := "z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, unmasked (Z2-10, D586): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGETMANTPS" }
  , { mnemonic := "vreducepd", shapes := "z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D596, set CN): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VREDUCEPD" }
  , { mnemonic := "vreduceps", shapes := "z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D596, set CN): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VREDUCEPS" }
  , { mnemonic := "vrndscalepd", shapes := "z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D596, set CN): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRNDSCALEPD" }
  , { mnemonic := "vrndscaleps", shapes := "z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D596, set CN): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRNDSCALEPS" }
  , { mnemonic := "vrangepd", shapes := "z,z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D596, set CN): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRANGEPD" }
  , { mnemonic := "vrangeps", shapes := "z,z,z,i", note := "EVEX.b `{sae}` on the register form at EVEX.512, registers 0-31, plain and under a write mask (D596, set CN): every exception suppressed and MXCSR.RC kept, then the plain form's own arm (`stepEvexSae`, an MXCSR view); MXCSR unchanged · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VRANGEPS" }
  ]

/-- ⭐ Z2-1 (D567 §7), Z2-2 (D569 §9): the OPMASK table. Its first four rows are the moves, `kmovd`, `kmovw`, `kmovq` and
`kmovb` between k registers, GPRs and memory (set BU, `hwprobe/mk_kmask_rows.py`, 60 rows derived twice). The other thirty
are the logic and flags in demand: `kand`, `kandn`, `kor`, `kxnor`, `kadd`, `knot`, `kshiftl`, `kshiftr`, `kunpck`,
`kortest` and `ktest` at the widths compiled code uses (set BV, `hwprobe/mk_klogic_rows.py`, 237 rows derived twice over
all 47 widths the SDM defines). Every row is `Op.kop`, stepped by `stepKOp` (state access in `X86/Kop.lean`), and refereed
by silicon alone, on an Intel and an AMD part; x86isa implements none of its K entries (D566 §2). NOT an attribute of
another credit, as `evexBcstTable` and `evexRndTable` are: an opmask instruction has no register-file form, so the demand
census credits a row's `AVX-512 (opmask register instruction)` instances under the row's own mnemonic on its EVEX line,
and refuses a row it already credits under that name elsewhere (`kmov_refusal`); `docs/COVERAGE.md` publishes it as one
`Opmask:` line. Each block in demand order (D567 §1, D569 §1); `Tests/AnchorsKmov.lean` and `Tests/AnchorsKlogic.lean`
prove the rows are the mnemonics the model's own `.kop` forms carry, and `mk_kmask_rows.py --selftest` and
`mk_klogic_rows.py --selftest` that they are set BU's and set BV's. `shapes` are Intel order, destination first. -/
def kmovTable : List Row :=
  [ { mnemonic := "kmovd", shapes := "k,k · k,m · m,k · k,r32 · r32,k", note := "the opmask move (Z2-1, D567): a k destination takes the source's low bits zero-extended to 64; a GPR destination is written at 32 bits, or 64 for `kmovq`, zero-extended; a store writes the operand's width · VEX 0F 90-93 · refereed by silicon alone (set BU) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KMOVW/KMOVB/KMOVQ/KMOVD" }
  , { mnemonic := "kmovw", shapes := "k,k · k,m · m,k · k,r32 · r32,k", note := "the opmask move (Z2-1, D567): a k destination takes the source's low bits zero-extended to 64; a GPR destination is written at 32 bits, or 64 for `kmovq`, zero-extended; a store writes the operand's width · VEX 0F 90-93 · refereed by silicon alone (set BU) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KMOVW/KMOVB/KMOVQ/KMOVD" }
  , { mnemonic := "kmovq", shapes := "k,k · k,m · m,k · k,r64 · r64,k", note := "the opmask move (Z2-1, D567): a k destination takes the source's low bits zero-extended to 64; a GPR destination is written at 32 bits, or 64 for `kmovq`, zero-extended; a store writes the operand's width · VEX 0F 90-93 · refereed by silicon alone (set BU) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KMOVW/KMOVB/KMOVQ/KMOVD" }
  , { mnemonic := "kmovb", shapes := "k,k · k,m · m,k · k,r32 · r32,k", note := "the opmask move (Z2-1, D567): a k destination takes the source's low bits zero-extended to 64; a GPR destination is written at 32 bits, or 64 for `kmovq`, zero-extended; a store writes the operand's width · VEX 0F 90-93 · refereed by silicon alone (set BU) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KMOVW/KMOVB/KMOVQ/KMOVD" }
  , { mnemonic := "kxnorw", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := NOT (src1 XOR src2) on the low n bits, dst[63:n] := 0 · VEX 0F 46 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KXNORW/KXNORB/KXNORQ/KXNORD" }
  , { mnemonic := "kortestd", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): flags only: ZF := (src1 OR src2) = 0, CF := it is all ones, OF SF AF PF := 0 · VEX 0F 98 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KORTESTW/KORTESTB/KORTESTQ/KORTESTD" }
  , { mnemonic := "kxnorb", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := NOT (src1 XOR src2) on the low n bits, dst[63:n] := 0 · VEX 0F 46 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KXNORW/KXNORB/KXNORQ/KXNORD" }
  , { mnemonic := "kshiftlb", shapes := "k,k,i", note := "the opmask logic and flags (Z2-2, D569): dst := src << imm8 on the low n bits, 0 at a count >= n, dst[63:n] := 0 · VEX 0F3A 32-33 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KSHIFTLW/KSHIFTLB/KSHIFTLQ/KSHIFTLD" }
  , { mnemonic := "kaddb", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1 + src2 mod 2^n, dst[63:n] := 0 · VEX 0F 4A · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KADDW/KADDB/KADDQ/KADDD" }
  , { mnemonic := "ktestw", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): flags only: ZF := (src1 AND src2) = 0, CF := ((NOT src1) AND src2) = 0, OF SF AF PF := 0 · VEX 0F 99 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KTESTW/KTESTB/KTESTQ/KTESTD" }
  , { mnemonic := "kandnq", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := (NOT src1) AND src2 on the low n bits, dst[63:n] := 0 · VEX 0F 42 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KANDNW/KANDNB/KANDNQ/KANDND" }
  , { mnemonic := "knotd", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): dst := NOT src on the low n bits, dst[63:n] := 0 · VEX 0F 44 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KNOTW/KNOTB/KNOTQ/KNOTD" }
  , { mnemonic := "kortestq", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): flags only: ZF := (src1 OR src2) = 0, CF := it is all ones, OF SF AF PF := 0 · VEX 0F 98 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KORTESTW/KORTESTB/KORTESTQ/KORTESTD" }
  , { mnemonic := "kshiftrd", shapes := "k,k,i", note := "the opmask logic and flags (Z2-2, D569): dst := src >> imm8 (logical) on the low n bits, 0 at a count >= n, dst[63:n] := 0 · VEX 0F3A 30-31 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KSHIFTRW/KSHIFTRB/KSHIFTRQ/KSHIFTRD" }
  , { mnemonic := "kandnd", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := (NOT src1) AND src2 on the low n bits, dst[63:n] := 0 · VEX 0F 42 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KANDNW/KANDNB/KANDNQ/KANDND" }
  , { mnemonic := "knotq", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): dst := NOT src on the low n bits, dst[63:n] := 0 · VEX 0F 44 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KNOTW/KNOTB/KNOTQ/KNOTD" }
  , { mnemonic := "kandq", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1 AND src2 on the low n bits, dst[63:n] := 0 · VEX 0F 41 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KANDW/KANDB/KANDQ/KANDD" }
  , { mnemonic := "kortestw", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): flags only: ZF := (src1 OR src2) = 0, CF := it is all ones, OF SF AF PF := 0 · VEX 0F 98 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KORTESTW/KORTESTB/KORTESTQ/KORTESTD" }
  , { mnemonic := "kshiftrb", shapes := "k,k,i", note := "the opmask logic and flags (Z2-2, D569): dst := src >> imm8 (logical) on the low n bits, 0 at a count >= n, dst[63:n] := 0 · VEX 0F3A 30-31 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KSHIFTRW/KSHIFTRB/KSHIFTRQ/KSHIFTRD" }
  , { mnemonic := "kunpckwd", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1's low half over src2's low half, dst[63:n] := 0 · VEX 0F 4B · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KUNPCKBW/KUNPCKWD/KUNPCKDQ" }
  , { mnemonic := "kandw", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1 AND src2 on the low n bits, dst[63:n] := 0 · VEX 0F 41 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KANDW/KANDB/KANDQ/KANDD" }
  , { mnemonic := "kunpckdq", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1's low half over src2's low half, dst[63:n] := 0 · VEX 0F 4B · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KUNPCKBW/KUNPCKWD/KUNPCKDQ" }
  , { mnemonic := "knotw", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): dst := NOT src on the low n bits, dst[63:n] := 0 · VEX 0F 44 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KNOTW/KNOTB/KNOTQ/KNOTD" }
  , { mnemonic := "kortestb", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): flags only: ZF := (src1 OR src2) = 0, CF := it is all ones, OF SF AF PF := 0 · VEX 0F 98 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KORTESTW/KORTESTB/KORTESTQ/KORTESTD" }
  , { mnemonic := "kshiftrw", shapes := "k,k,i", note := "the opmask logic and flags (Z2-2, D569): dst := src >> imm8 (logical) on the low n bits, 0 at a count >= n, dst[63:n] := 0 · VEX 0F3A 30-31 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KSHIFTRW/KSHIFTRB/KSHIFTRQ/KSHIFTRD" }
  , { mnemonic := "kxnord", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := NOT (src1 XOR src2) on the low n bits, dst[63:n] := 0 · VEX 0F 46 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KXNORW/KXNORB/KXNORQ/KXNORD" }
  , { mnemonic := "kandnw", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := (NOT src1) AND src2 on the low n bits, dst[63:n] := 0 · VEX 0F 42 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KANDNW/KANDNB/KANDNQ/KANDND" }
  , { mnemonic := "korw", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1 OR src2 on the low n bits, dst[63:n] := 0 · VEX 0F 45 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KORW/KORB/KORQ/KORD" }
  , { mnemonic := "kshiftlw", shapes := "k,k,i", note := "the opmask logic and flags (Z2-2, D569): dst := src << imm8 on the low n bits, 0 at a count >= n, dst[63:n] := 0 · VEX 0F3A 32-33 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KSHIFTLW/KSHIFTLB/KSHIFTLQ/KSHIFTLD" }
  , { mnemonic := "kshiftrq", shapes := "k,k,i", note := "the opmask logic and flags (Z2-2, D569): dst := src >> imm8 (logical) on the low n bits, 0 at a count >= n, dst[63:n] := 0 · VEX 0F3A 30-31 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KSHIFTRW/KSHIFTRB/KSHIFTRQ/KSHIFTRD" }
  , { mnemonic := "ktestq", shapes := "k,k", note := "the opmask logic and flags (Z2-2, D569): flags only: ZF := (src1 AND src2) = 0, CF := ((NOT src1) AND src2) = 0, OF SF AF PF := 0 · VEX 0F 99 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KTESTW/KTESTB/KTESTQ/KTESTD" }
  , { mnemonic := "kunpckbw", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1's low half over src2's low half, dst[63:n] := 0 · VEX 0F 4B · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KUNPCKBW/KUNPCKWD/KUNPCKDQ" }
  , { mnemonic := "kaddw", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1 + src2 mod 2^n, dst[63:n] := 0 · VEX 0F 4A · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KADDW/KADDB/KADDQ/KADDD" }
  , { mnemonic := "kord", shapes := "k,k,k", note := "the opmask logic and flags (Z2-2, D569): dst := src1 OR src2 on the low n bits, dst[63:n] := 0 · VEX 0F 45 · refereed by silicon alone (set BV) · x86isa implements no K entry (D566 §2)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A KORW/KORB/KORQ/KORD" }
  ]

/-- ⭐ Z2-4a (D573 §9): the RESULTS INTO A MASK table: the 80 mnemonics of the SDM's tables for VPCMP[U]{B,W,D,Q} with an
imm8 predicate (eight predicates, signed and unsigned, four widths), the named VPCMPGT{B,W,D,Q} (VPCMPEQ* is spelled as
the imm-0 predicate is), VPTESTM*/VPTESTNM* and VPMOV{B,W,D,Q}2M, each with its own set BX row (`hwprobe/mk_kcmp_rows.py`,
refereed by silicon alone; x86isa refuses every EVEX encoding, D481 §1). Every row is `Op.kcmp`, stepped by `stepKCmp`.
NOT an attribute of another credit: a compare into a mask has no register-file form, so the demand census credits a
row's `AVX-512 (result into a mask)` instances under `evex:<m>` on its EVEX line (the named compares' VEX twins hold the
bare names on the VEX line, D573 §2.4); `docs/COVERAGE.md` publishes it as one `Opmask result:` line. In the SDM grid
order (for each width the predicates signed then unsigned; the named gt; the tests; the sign extractions).
`Tests/AnchorsKcmp.lean` proves the rows are the mnemonics the model's own `.kcmp` forms carry, and
`mk_kcmp_rows.py --selftest` that they are set BX's. `shapes` are Intel order, destination first. -/
def kcmpTable : List Row :=
  [ { mnemonic := "vpcmpeqb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpltb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpleb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpfalseb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpneqb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpnltb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpnleb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmptrueb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpequb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpltub", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpleub", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpfalseub", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpnequb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpnltub", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpnleub", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmptrueub", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPB/VPCMPUB" }
  , { mnemonic := "vpcmpeqw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpltw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmplew", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpfalsew", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpneqw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpnltw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpnlew", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmptruew", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpequw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpltuw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpleuw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpfalseuw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpnequw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpnltuw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpnleuw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmptrueuw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 3F/3E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPW/VPCMPUW" }
  , { mnemonic := "vpcmpeqd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpltd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpled", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpfalsed", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpneqd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpnltd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpnled", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmptrued", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpequd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpltud", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpleud", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpfalseud", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpnequd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpnltud", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpnleud", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmptrueud", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W0, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPD/VPCMPUD" }
  , { mnemonic := "vpcmpeqq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpltq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpleq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpfalseq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpneqq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpnltq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpnleq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmptrueq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, signed on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpequq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `eq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpltuq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `lt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpleuq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `le`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpfalseuq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `false`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpnequq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `neq`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpnltuq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nlt`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpnleuq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `nle`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmptrueuq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := the imm8 predicate `true`, unsigned on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F3A 1F/1E W1, imm8 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCMPQ/VPCMPUQ" }
  , { mnemonic := "vpcmpgtb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := signed `>` on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F 64, the named compare (no imm8) · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTB/PCMPGTW/PCMPGTD" }
  , { mnemonic := "vpcmpgtw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := signed `>` on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F 65, the named compare (no imm8) · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTB/PCMPGTW/PCMPGTD" }
  , { mnemonic := "vpcmpgtd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := signed `>` on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F 66, the named compare (no imm8) · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTB/PCMPGTW/PCMPGTD" }
  , { mnemonic := "vpcmpgtq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := signed `>` on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 37, the named compare (no imm8) · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2B PCMPGTQ" }
  , { mnemonic := "vptestmb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 ≠ 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 66 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTMB/VPTESTMW/VPTESTMD/VPTESTMQ" }
  , { mnemonic := "vptestmw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 ≠ 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 66 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTMB/VPTESTMW/VPTESTMD/VPTESTMQ" }
  , { mnemonic := "vptestmd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 ≠ 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 66 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTMB/VPTESTMW/VPTESTMD/VPTESTMQ" }
  , { mnemonic := "vptestmq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 ≠ 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 66 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTMB/VPTESTMW/VPTESTMD/VPTESTMQ" }
  , { mnemonic := "vptestnmb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 = 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 F3 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTNMB/VPTESTNMW/VPTESTNMD/VPTESTNMQ" }
  , { mnemonic := "vptestnmw", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 = 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 F3 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTNMB/VPTESTNMW/VPTESTNMD/VPTESTNMQ" }
  , { mnemonic := "vptestnmd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 = 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 F3 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTNMB/VPTESTNMW/VPTESTNMD/VPTESTNMQ" }
  , { mnemonic := "vptestnmq", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the result into a mask (Z2-4a, D573): bit j of the k destination := SRC1 AND SRC2 = 0 on element j of the sources, AND bit j of the write mask (all ones without one), for j < len/w; 0 at and above · EVEX 0F38 26/27 F3 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPTESTNMB/VPTESTNMW/VPTESTNMD/VPTESTNMQ" }
  , { mnemonic := "vpmovb2m", shapes := "k,x · k,y · k,z", note := "the sign bits into a mask (Z2-4a, D573): bit j of the k destination := the top bit of element j, for j < len/w; 0 at and above; no write mask (#UD with one) · EVEX F3 0F38 29/39 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVB2M/VPMOVW2M/VPMOVD2M/VPMOVQ2M" }
  , { mnemonic := "vpmovw2m", shapes := "k,x · k,y · k,z", note := "the sign bits into a mask (Z2-4a, D573): bit j of the k destination := the top bit of element j, for j < len/w; 0 at and above; no write mask (#UD with one) · EVEX F3 0F38 29/39 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVB2M/VPMOVW2M/VPMOVD2M/VPMOVQ2M" }
  , { mnemonic := "vpmovd2m", shapes := "k,x · k,y · k,z", note := "the sign bits into a mask (Z2-4a, D573): bit j of the k destination := the top bit of element j, for j < len/w; 0 at and above; no write mask (#UD with one) · EVEX F3 0F38 29/39 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVB2M/VPMOVW2M/VPMOVD2M/VPMOVQ2M" }
  , { mnemonic := "vpmovq2m", shapes := "k,x · k,y · k,z", note := "the sign bits into a mask (Z2-4a, D573): bit j of the k destination := the top bit of element j, for j < len/w; 0 at and above; no write mask (#UD with one) · EVEX F3 0F38 29/39 · refereed by silicon alone (set BX) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVB2M/VPMOVW2M/VPMOVD2M/VPMOVQ2M" }
  ]

/-- ⭐ Z2-9 (D585): the FP COMPARES INTO A MASK: VCMPPD and VCMPPS at each of the 32 predicates, spelled as `cmpWord` spells them, each
with its own set CE rows at EVEX.512 from registers (`hwprobe/mk_evexkf_rows.py`, refereed by silicon alone; x86isa refuses every EVEX
encoding, D481 §1). Set CE reads the ten predicates the corpus uses at EVEX.128 and .256, from memory and with `{sae}` too; the other 22
share the one arm, whose geometry does not read the predicate. Every row is `Op.kcmp`, stepped by `stepKCmp`. The same credit as
`kcmpTable`'s: an unmasked instance, `{sae}` included, of `AVX-512 (result into a mask)` under `evex:<m>`, published on the one
`Opmask result:` line. A write-masked instance is never credited: the model halts on it. GENERATED with its pins. -/
def kfcmpTable : List Row :=
-- ⟦D585 KFCMP TABLE BEGIN — GENERATED by hwprobe/mk_evexkf_anchors.py --table; regenerate, never edit⟧
  [ { mnemonic := "vcmpeqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 0 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpltpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 1 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmplepd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 2 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpunordpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 3 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 4 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnltpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 5 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnlepd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 6 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpordpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 7 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeq_uqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 8 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpngepd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 9 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpngtpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 10 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpfalsepd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 11 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneq_oqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 12 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpgepd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 13 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpgtpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 14 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmptruepd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 15 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeq_ospd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 16 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmplt_oqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 17 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmple_oqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 18 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpunord_spd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 19 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneq_uspd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 20 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnlt_uqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 21 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnle_uqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 22 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpord_spd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 23 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeq_uspd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 24 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpnge_uqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 25 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpngt_uqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 26 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpfalse_ospd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 27 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpneq_ospd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 28 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpge_oqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 29 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpgt_oqpd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 30 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmptrue_uspd", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 31 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPD" }
  , { mnemonic := "vcmpeqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 0 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpltps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 1 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpleps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 2 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpunordps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 3 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 4 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnltps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 5 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnleps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 6 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpordps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 7 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeq_uqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 8 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpngeps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 9 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpngtps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 10 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpfalseps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 11 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneq_oqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 12 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpgeps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 13 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpgtps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 14 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmptrueps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 15 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeq_osps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 16 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmplt_oqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 17 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmple_oqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 18 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpunord_sps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 19 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneq_usps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 20 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnlt_uqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 21 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnle_uqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 22 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpord_sps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 23 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpeq_usps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 24 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpnge_uqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 25 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpngt_uqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 26 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpfalse_osps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 27 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpneq_osps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 28 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpge_oqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 29 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmpgt_oqps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 30 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
  , { mnemonic := "vcmptrue_usps", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the FP compare into a mask (Z2-9, D585): predicate 31 by the VEX row's lane, MXCSR's flags the OR over every element; `{sae}` at EVEX.512; a write mask halts · set CE",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2A CMPPS" }
-- ⟦D585 KFCMP TABLE END⟧
  ]

/-- ⭐ Z2-11 (D588): THE LAST TWO RESULTS INTO A MASK: VPSHUFBITQMB and VFPCLASSPD/PS, each at every EVEX length, from registers and memory,
plain and write-masked, VFPCLASS at all its classes (`hwprobe/mk_evexkc_rows.py`, set CG, refereed by silicon alone; x86isa refuses every
EVEX encoding, D481 §1). Every row is `Op.kcmp`, stepped by `stepKCmp`. The same credit as `kcmpTable`'s, on the same `Opmask result:` line; a
write-masked instance is credited too, because neither form raises a flag. VFPCLASS's broadcast is not modelled. GENERATED with its pins. -/
def kbitTable : List Row :=
-- ⟦D588 KBIT TABLE BEGIN — GENERATED by hwprobe/mk_evexkc_anchors.py --table; regenerate, never edit⟧
  [ { mnemonic := "vpshufbitqmb", shapes := "k,x,x · k,x,m · k,y,y · k,y,m · k,z,z · k,z,m", note := "the bit shuffle into a mask (Z2-11, D588): bit 8i + j of the k destination := the bit of src1's quadword i named by the low six bits of byte j of src2's quadword i, ANDed with the write mask; 0 at and above len/8 · AVX512_BITALG · EVEX 66 0F38 8F · refereed by silicon alone (set CG)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSHUFBITQMB" }
  , { mnemonic := "vfpclasspd", shapes := "k,x,i · k,m,i · k,y,i · k,z,i", note := "the FP classes into a mask (Z2-11, D588): bit j of the k destination := the OR of element j's classes that imm8 names, ANDed with the write mask; 0 at and above len/w; MXCSR.DAZ read, no flag written · EVEX 66 0F3A 66 · refereed by silicon alone (set CG)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFPCLASSPD" }
  , { mnemonic := "vfpclassps", shapes := "k,x,i · k,m,i · k,y,i · k,z,i", note := "the FP classes into a mask (Z2-11, D588): bit j of the k destination := the OR of element j's classes that imm8 names, ANDed with the write mask; 0 at and above len/w; MXCSR.DAZ read, no flag written · EVEX 66 0F3A 66 · refereed by silicon alone (set CG)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VFPCLASSPS" }
-- ⟦D588 KBIT TABLE END⟧
  ]

/-- ⭐ Z2-5a (D574 §8): the SELECT table: the six blends selected by a mask (VPBLENDM{B,W,D,Q}, VBLENDMP{S,D}) and the six
masks into a vector (VPMOVM2{B,W,D,Q}, VPBROADCASTMW2D, VPBROADCASTMB2Q), each with its own set BY rows
(`hwprobe/mk_ksel_rows.py`, refereed by silicon alone; x86isa refuses every EVEX encoding, D481 §1). Every row is
`Op.ksel`, stepped by `stepKSel`. NOT an attribute of another credit: none of the twelve has a credited form elsewhere, so
the demand census credits a blend's `AVX-512 (masked, register destination)` instances and an F7 form's `AVX-512 (mask
into a vector)` instances under `evex:<m>` on its EVEX line; `docs/COVERAGE.md` publishes it as one `Opmask select:` line.
A blend's unmasked form (k0) falls in the register-file bucket, where it is not credited (the corpus holds none: an
under-claim, declared in D574 §2.4). `Tests/AnchorsKsel.lean` proves the rows are the mnemonics the model's own `.ksel`
forms carry, and `mk_ksel_rows.py`'s rows that they are set BY's. `shapes` are Intel order, destination first.
⭐ Z2-13 (D593): and the four compressions with a register destination (set CK, `hwprobe/mk_evexcp_rows.py`), credited in the blends' bucket; an unmasked
one is a copy, outside it and not credited (the corpus holds none). ⭐ Z2-13 (D592): a doubleword or quadword BLEND is also computed with a broadcast
(`Op.kbcst`, set CJ) and credited there under the same key. -/
def kselTable : List Row :=
  [ { mnemonic := "vpblendmb", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "a blend selected by a mask (Z2-5a, D574): element j := SRC2[j] where bit j of the write mask is set (every element without one), else SRC1[j], or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 66 W0 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBLENDMB/VPBLENDMW" }
  , { mnemonic := "vpblendmw", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "a blend selected by a mask (Z2-5a, D574): element j := SRC2[j] where bit j of the write mask is set (every element without one), else SRC1[j], or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 66 W1 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBLENDMB/VPBLENDMW" }
  , { mnemonic := "vpblendmd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "a blend selected by a mask (Z2-5a, D574): element j := SRC2[j] where bit j of the write mask is set (every element without one), else SRC1[j], or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 64 W0 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBLENDMD/VPBLENDMQ" }
  , { mnemonic := "vpblendmq", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "a blend selected by a mask (Z2-5a, D574): element j := SRC2[j] where bit j of the write mask is set (every element without one), else SRC1[j], or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 64 W1 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBLENDMD/VPBLENDMQ" }
  , { mnemonic := "vblendmps", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "a blend selected by a mask (Z2-5a, D574): element j := SRC2[j] where bit j of the write mask is set (every element without one), else SRC1[j], or 0 under {z}; bits 511:len := 0 · bit for bit, no exception (VPBLENDMD's function) · EVEX 66 0F38 65 W0 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBLENDMPD/VBLENDMPS" }
  , { mnemonic := "vblendmpd", shapes := "x,x,x · x,x,m · y,y,y · y,y,m · z,z,z · z,z,m", note := "a blend selected by a mask (Z2-5a, D574): element j := SRC2[j] where bit j of the write mask is set (every element without one), else SRC1[j], or 0 under {z}; bits 511:len := 0 · bit for bit, no exception (VPBLENDMQ's function) · EVEX 66 0F38 65 W1 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VBLENDMPD/VBLENDMPS" }
  , { mnemonic := "vpmovm2b", shapes := "x,k · y,k · z,k", note := "a mask into a vector (Z2-5a, D574): element j := all ones where bit j of the source k is set, else 0, for j < len/w; bits 511:len := 0; no write mask (#UD with one) · EVEX F3 0F38 28 W0 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVM2B/VPMOVM2W/VPMOVM2D/VPMOVM2Q" }
  , { mnemonic := "vpmovm2w", shapes := "x,k · y,k · z,k", note := "a mask into a vector (Z2-5a, D574): element j := all ones where bit j of the source k is set, else 0, for j < len/w; bits 511:len := 0; no write mask (#UD with one) · EVEX F3 0F38 28 W1 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVM2B/VPMOVM2W/VPMOVM2D/VPMOVM2Q" }
  , { mnemonic := "vpmovm2d", shapes := "x,k · y,k · z,k", note := "a mask into a vector (Z2-5a, D574): element j := all ones where bit j of the source k is set, else 0, for j < len/w; bits 511:len := 0; no write mask (#UD with one) · EVEX F3 0F38 38 W0 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVM2B/VPMOVM2W/VPMOVM2D/VPMOVM2Q" }
  , { mnemonic := "vpmovm2q", shapes := "x,k · y,k · z,k", note := "a mask into a vector (Z2-5a, D574): element j := all ones where bit j of the source k is set, else 0, for j < len/w; bits 511:len := 0; no write mask (#UD with one) · EVEX F3 0F38 38 W1 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPMOVM2B/VPMOVM2W/VPMOVM2D/VPMOVM2Q" }
  , { mnemonic := "vpbroadcastmw2d", shapes := "x,k · y,k · z,k", note := "a mask into a vector (Z2-5a, D574): every doubleword := ZeroExtend(k[15:0]) of the source; bits 511:len := 0; no write mask (#UD with one) · EVEX F3 0F38 3A W0 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCASTM" }
  , { mnemonic := "vpbroadcastmb2q", shapes := "x,k · y,k · z,k", note := "a mask into a vector (Z2-5a, D574): every quadword := ZeroExtend(k[7:0]) of the source; bits 511:len := 0; no write mask (#UD with one) · EVEX F3 0F38 2A W1 · refereed by silicon alone (set BY) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPBROADCASTM" }
  , { mnemonic := "vpcompressd", shapes := "x,x · y,y · z,z", note := "a compression (Z2-13, D593): the source's 32-bit elements whose write-mask bit is set (every element without one), packed to the bottom in order; above them the destination's own, or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 8B W0 · refereed by silicon alone (set CK) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCOMPRESSD" }
  , { mnemonic := "vpcompressq", shapes := "x,x · y,y · z,z", note := "a compression (Z2-13, D593): the source's 64-bit elements whose write-mask bit is set (every element without one), packed to the bottom in order; above them the destination's own, or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 8B W1 · refereed by silicon alone (set CK) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPCOMPRESSQ" }
  , { mnemonic := "vcompressps", shapes := "x,x · y,y · z,z", note := "a compression (Z2-13, D593): the source's 32-bit elements whose write-mask bit is set (every element without one), packed to the bottom in order; above them the destination's own, or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 8A W0 · refereed by silicon alone (set CK) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VCOMPRESSPS" }
  , { mnemonic := "vcompresspd", shapes := "x,x · y,y · z,z", note := "a compression (Z2-13, D593): the source's 64-bit elements whose write-mask bit is set (every element without one), packed to the bottom in order; above them the destination's own, or 0 under {z}; bits 511:len := 0 · EVEX 66 0F38 8A W1 · refereed by silicon alone (set CK) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VCOMPRESSPD" }
  ]

/-- ⭐ Z2-7 (D581 §6): the GATHER AND SCATTER table: the eight EVEX gathers and the eight scatters, each with its own set CC rows
(`hwprobe/mk_evexvs_rows.py`, refereed by silicon alone; x86isa refuses every EVEX encoding, D481 §1). Every row is
`Op.evexk` over `EvexOp.gather` or `EvexOp.scatter`, stepped by `stepEvexGather` and `stepEvexScatter`. NOT an attribute of
another credit: neither has an unmasked form. Five gathers share a name with a VEX row of `siliconTable`, which keeps the
bare name; the demand census credits these under `evex:<m>` in one masked bucket each. `docs/COVERAGE.md` publishes it as one
`Gathers and scatters:` line, and `Tests/AnchorsEvexScatter.lean` proves the rows are the model's own spellings. `shapes` are
Intel order, destination first. -/
def vsibTable : List Row :=
  [ { mnemonic := "vpgatherdd", shapes := "x,vm32x · y,vm32y · z,vm32z", note := "a gather under an opmask (Z2-7, D581): the selected dword elements at base + sext(dword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · EVEX 66 0F38 90 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPGATHERDD/VPGATHERDQ" }
  , { mnemonic := "vpgatherdq", shapes := "x,vm32x · y,vm32x · z,vm32y", note := "a gather under an opmask (Z2-7, D581): the selected qword elements at base + sext(dword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · EVEX 66 0F38 90 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPGATHERDD/VPGATHERDQ" }
  , { mnemonic := "vpgatherqd", shapes := "x,vm64x · x,vm64y · y,vm64z", note := "a gather under an opmask (Z2-7, D581): the selected dword elements at base + sext(qword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · EVEX 66 0F38 91 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPGATHERQD/VPGATHERQQ" }
  , { mnemonic := "vpgatherqq", shapes := "x,vm64x · y,vm64y · z,vm64z", note := "a gather under an opmask (Z2-7, D581): the selected qword elements at base + sext(qword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · EVEX 66 0F38 91 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPGATHERQD/VPGATHERQQ" }
  , { mnemonic := "vgatherdps", shapes := "x,vm32x · y,vm32y · z,vm32z", note := "a gather under an opmask (Z2-7, D581): the selected dword elements at base + sext(dword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · bit for bit, no exception · EVEX 66 0F38 92 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERDPS/VGATHERDPD" }
  , { mnemonic := "vgatherdpd", shapes := "x,vm32x · y,vm32x · z,vm32y", note := "a gather under an opmask (Z2-7, D581): the selected qword elements at base + sext(dword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · bit for bit, no exception · EVEX 66 0F38 92 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERDPS/VGATHERDPD" }
  , { mnemonic := "vgatherqps", shapes := "x,vm64x · x,vm64y · y,vm64z", note := "a gather under an opmask (Z2-7, D581): the selected dword elements at base + sext(qword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · bit for bit, no exception · EVEX 66 0F38 93 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERQPS/VGATHERQPD" }
  , { mnemonic := "vgatherqpd", shapes := "x,vm64x · y,vm64y · z,vm64z", note := "a gather under an opmask (Z2-7, D581): the selected qword elements at base + sext(qword index) × scale + disp, the others kept, every bit above the elements 0, the whole opmask 0 at the end; #UD without an opmask, with {z}, or onto its own index · bit for bit, no exception · EVEX 66 0F38 93 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VGATHERQPS/VGATHERQPD" }
  , { mnemonic := "vpscatterdd", shapes := "vm32x,x · vm32y,y · vm32z,z", note := "a scatter under an opmask (Z2-7, D581): the selected dword elements at base + sext(dword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · EVEX 66 0F38 A0 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSCATTERDD/VPSCATTERDQ/VPSCATTERQD/VPSCATTERQQ" }
  , { mnemonic := "vpscatterdq", shapes := "vm32x,x · vm32x,y · vm32y,z", note := "a scatter under an opmask (Z2-7, D581): the selected qword elements at base + sext(dword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · EVEX 66 0F38 A0 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSCATTERDD/VPSCATTERDQ/VPSCATTERQD/VPSCATTERQQ" }
  , { mnemonic := "vpscatterqd", shapes := "vm64x,x · vm64y,x · vm64z,y", note := "a scatter under an opmask (Z2-7, D581): the selected dword elements at base + sext(qword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · EVEX 66 0F38 A1 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSCATTERDD/VPSCATTERDQ/VPSCATTERQD/VPSCATTERQQ" }
  , { mnemonic := "vpscatterqq", shapes := "vm64x,x · vm64y,y · vm64z,z", note := "a scatter under an opmask (Z2-7, D581): the selected qword elements at base + sext(qword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · EVEX 66 0F38 A1 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VPSCATTERDD/VPSCATTERDQ/VPSCATTERQD/VPSCATTERQQ" }
  , { mnemonic := "vscatterdps", shapes := "vm32x,x · vm32y,y · vm32z,z", note := "a scatter under an opmask (Z2-7, D581): the selected dword elements at base + sext(dword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · bit for bit, no exception · EVEX 66 0F38 A2 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCATTERDPS/VSCATTERDPD/VSCATTERQPS/VSCATTERQPD" }
  , { mnemonic := "vscatterdpd", shapes := "vm32x,x · vm32x,y · vm32y,z", note := "a scatter under an opmask (Z2-7, D581): the selected qword elements at base + sext(dword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · bit for bit, no exception · EVEX 66 0F38 A2 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCATTERDPS/VSCATTERDPD/VSCATTERQPS/VSCATTERQPD" }
  , { mnemonic := "vscatterqps", shapes := "vm64x,x · vm64y,x · vm64z,y", note := "a scatter under an opmask (Z2-7, D581): the selected dword elements at base + sext(qword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · bit for bit, no exception · EVEX 66 0F38 A3 W0 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCATTERDPS/VSCATTERDPD/VSCATTERQPS/VSCATTERQPD" }
  , { mnemonic := "vscatterqpd", shapes := "vm64x,x · vm64y,y · vm64z,z", note := "a scatter under an opmask (Z2-7, D581): the selected qword elements at base + sext(qword index) × scale + disp, written from the lowest up, the whole opmask 0 at the end; #UD without an opmask or with {z} · bit for bit, no exception · EVEX 66 0F38 A3 W1 · refereed by silicon alone (set CC) · x86isa refuses every EVEX encoding (D481 §1)",
      tier := .exact, decode := .xed, undefined := [], sdm := "Vol. 2C VSCATTERDPS/VSCATTERDPD/VSCATTERQPS/VSCATTERQPD" }
  ]

/-- Render the table as GitHub-flavoured Markdown.  `Main` writes it to
`docs/COVERAGE.md` so the file in the repository is GENERATED and a stale table
is a diff, not a discovery. -/
def renderTable (rows : List Row) : String :=
  let hdr := "| mnemonic | operand shapes | tier | decode trust | undefined bits | SDM |\n"
  let sep := "|---|---|---|---|---|---|\n"
  let line (r : Row) : String :=
    let u := if r.undefined.isEmpty then "—" else String.intercalate ", " r.undefined
    -- ⭐ THE SPLIT IS REJOINED HERE AND NOWHERE ELSE, so the published column is
    -- the string it always was and `docs/COVERAGE.md` is byte-unchanged.
    let sh := if r.note.isEmpty then r.shapes else s!"{r.shapes} — {r.note}"
    s!"| `{r.mnemonic}` | {sh} | {r.tier.toString} | {r.decode.toString} | {u} | {r.sdm} |\n"
  hdr ++ sep ++ String.join (rows.map line)

/-- Summary counts, for the harness's report line. -/
def tierCounts (rows : List Row) : Nat × Nat × Nat :=
  ( (rows.filter (fun r => r.tier == .exact)).length
  , (rows.filter (fun r => r.tier == .frame)).length
  , (rows.filter (fun r => r.tier == .absent)).length )

/-- The segmented effective addresses an instruction names.  `lea`'s `Ea` is
included deliberately even though `lea` performs no access: if a `lea`'s address
were ever made non-canonical, `Ea.offset` would still be defined but the reader
of these theorems is entitled to know. -/
def segEas (i : Instr) : List Ea :=
  let fromOps := (opOperands i.op).filterMap
    (fun o => match o with | .mem e => some e | _ => none)
  let fromLea := match i.op with | .lea _ _ e => [e] | _ => []
  (fromOps ++ fromLea).filter (fun e => e.seg.isSome)

end X86
