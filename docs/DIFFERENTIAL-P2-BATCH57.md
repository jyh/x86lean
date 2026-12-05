# D413 — the integer forms at the registers no vector named

Record 57 (numbered 52 on #222's branch; renumbered at its bring-current onto the master the stack landed on, whose records 52-56 came first: order (C), D453 §8). Decision note: D413 (predictions and price committed before any vector, §5 the results).

Asked by vir for the modular layer's S3: is each 64-bit form it emits differentially tested? At the roster's grain
(mnemonic, shape, width) all 39 were. At the register grain none were: no integer vector named rbp, rsi, rdi, r8–r15
or spl/bpl/sil/dil; r8–r15 were 0 in every pre-state, rbp in all but the two frame states, and rsi/rdi held the fixed
string pointers. P2 batch 32 (record 32's note in `docs/COVERAGE.md`)
had declared the REX.R half of this: *"NO SCALAR VECTOR HAS EVER EXERCISED REX.R, declared here rather than covered."*

D413 adds no semantics: 59 vectors in `vectors` (every byte string from clang), three pre-states `extRegStates`
appended after the random tail (rbp and r8–r15 distinct and nonzero), and three arms.

## 0. THE RUN AT THIS RECORD'S LANDING TREE (#222 brought current onto master `5cac2c3`, order (C), D453 §8)
The differential at the merged tree (`scripts/run_differential.sh`'s gate, emit, drive and compare lines, from the
binary built at `5050731`; the reference-revision, oracle-availability and driver-CR4 gates CLEAN in the same run; the
script's own `lean_route build` step withdrawn, the binary being current; its retired kernel-cost readings not taken),
split to the main table (`artifact/main_table.py run`: 1,539 ids, 143,215 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=143215 matched=116655 explained=37677 unexplained=0 oracle-divergence=2119 oracle-leaks=0 missing=0
1539 vectors · 91 pre-states · 143215 cases · 0 unexplained · 0 oracle leaks
```
- 1,539 = record 56's 1,480 + D413's 59; 91 pre-states = 88 + `extRegStates`' 3; 143,215 = 1,539 × 91 + 3,166 designed
  cases.
- The compare's rc 1 is the 12 declared divergences the split removes (packsswb, packssdw and pmaddwd at mm, and VEX
  `vandps`), as in records 49-56.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
emitted 169605 ACL2 cases
cases=169605 matched=142240 explained=37677 unexplained=0 oracle-divergence=3197 oracle-leaks=0 missing=0
```
- Equal, figure for figure, to the pre-cut's compare (D453 §7), and the emission is byte-identical to the pre-cut's
  (`run/lean.txt` sha256/16 `1e5c0c08c8f58e0f`): the merge with master's later commits changed no input of the run (of
  the Lean files only `X86/Theorems.lean` differs from the pre-cut's).
- The state-scoped declarations it is compared against are the pre-cut's regeneration (D432 F5, 88 entries over 84
  cases; D441's derived states), carried in the merge.
- §1 below is #222's own run on its branch (record 52 there), kept as it was read.

## 1. THE RUN
The differential at this record's tree (`scripts/run_differential.sh`), split to the main table as records 42–50 were
(`artifact/main_table.py run`: 1,373 ids, 124,943 cases kept from each side, then `x86lean-diff compare`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=124943 matched=98603 explained=37677 unexplained=0 oracle-divergence=1433 oracle-leaks=0 missing=0
1373 vectors · 91 pre-states · 124943 cases · 0 unexplained · 0 oracle leaks
  spec: 0 · refusal: 0 · harness: 0 · undefined-region: 37677 · oracle-divergence: 1433
```
The compare's rc 1 is the declared divergences, as in records 49–51. The whole run reads
`cases=151242 matched=124097 explained=37677 unexplained=0 oracle-divergence=2511 oracle-leaks=0 missing=0` (rc 0).

### The tree, and the runs before it
This record's tree is D413 on D409's head `5d7e2b1` (record 51), because records are numbered in landing order. D413
was first built on master `05821b6`, and two whole runs were taken there (§1's first run and §2's re-run, which read
main table and whole run 0 unexplained); that tree is `a2a3a73`. Rebased, the whole run read 12 unexplained, every one
D409's packsswb/packssdw at 88–90 (§2). The Lean records and the ACL2 cases were re-emitted after §2's last change and
are byte-identical to that run's, so the figures above are that run re-compared, not a fourth oracle run.

### The first run, which this record supersedes and does not hide
The first whole run (same tree, before §2's repair) read `unexplained=22`. **Every one was an EXISTING vector at a NEW
state (indices 88–90); none of the 59 new vectors disagreed with x86isa in any field outside its undefined flags.**
- `leaveq` at E1 and E2 (8): those states held a NON-CANONICAL rbp (`0x5756…`, `0xA8A9…`). `leave` pops from rbp, so
  x86isa raised the stack fault and REFUSED, and the model executed. The model checks canonicity only on branch targets
  and the bit-string byte; `Ea.addr`'s note says so, says the gap is unreachable in this harness, and says that
  `segmentedAddressesAreCanonical` goes red before the oracle does. **The oracle went red first**, because the theorem
  ranges over Ea operands and `leave`'s address is implicit. Queued as its own model batch.
- `mmx_pmaddwd_rr` / `_rm` at 88–90 (6): D405's declared x86isa defect, at indices its `states` list predates.
- The four MMX store moves' `fptop` at 89–90 (8): D403's declared x86isa defect (it skips the TOP reset), at the two
  new states whose TOP is non-zero; at 88 TOP is 0 and they agree, exactly as the rule predicts.

## 2. THE REPAIR (after the first run, declared)
- E1's and E2's rbp keep their low six bytes and take `0x0000` / `0xFFFF` on top, so rbp is canonical in every state.
  D413 does not close the gap; it stops reaching it, and the queued model batch owns it.
- Six declaration entries (two pmaddwd, four `fptop`) gain the new indices where the first run MEASURED them diverging: 88, 89, 90 for both
  pmaddwd entries; 89, 90 for the four `fptop` entries. `compare` fails if a listed state stops diverging, so each
  addition is checked in both directions by the re-run.
- Re-run on master's tree: unexplained 22 → 0; oracle-divergence 2,133 → 2,147 (+14, the six and the eight); matched
  +2 (the two `leaveq` cases).
- On D409's tree, the same pattern for D409's own two x86isa defects: `mmx_packsswb_rr`/`_rm` and `mmx_packssdw_rr`/`_rm`
  are declared at EVERY state (`List.range 88`), and diverged at 88, 89 and 90 too (12). Now `List.range 91`, so each
  entry still fails if any state stops diverging. Oracle divergence 2,499 → 2,511.

## 3. AGAINST THE PREDICTIONS (D413 §3)
1. **Differential: REFUTED as first run, HELD after the declared repair** (§1, §2). The prediction's stronger half
   (every existing vector on the new states) is the half that failed, and it failed on the model's own documented gap
   and on two oracle defects, never on a register.
2. **Encoding cross-check: HELD.** `claimed_forms.py`: CLEAN over 1,648 forms, including every new name (spl..dil,
   r8b..r15b, r8–r15) and `.-200`.
3. **`asm_front.py --selftest`: HELD** (green). Its register table already carried every name.
4. **Arms: HELD, red backwards.** On master's vectors each arm read ZERO unexplained disagreements (`x86lean-diff
   selftest D413`, rc 1, "The comparator does not work" ×3). On D413's: (a) REX.R/REX.B ignored, 36 in `r8` (4,654
   total) · (b) bare REX ignored, 86 in `rsi` (506) · (c) rel32 unsigned, 198 in `rip` (198). Unchanged by §2.
5. **Census (claimed_forms): HELD, after an instrument repair.** 504 of 525 rows, 379 spelled, 355 of 374 machine forms,
   unchanged; vectors 1,314 → 1,373. As first run the gate exited 1: 39 of the 59 were UNRESOLVED, because its register
   banks span indices 1–7 and every skeleton froze REX.R/X/B. `norex` (beside `nopfx`) now tries the bytes with REX's
   operand bits cleared, and the parse still proposes every candidate. Mutant (norex disabled): rc 1, 36 unresolved.
   The 3 left are exempt under existing reasons (movabs; an `%rsp` base forces SIB).
6. **Kernel cost:** owed to the K1 on katmai, after the two K-cycles already in flight there. Prediction 6 was amended before any reading
   (6′: `Tests.Coverage` moves too, through nine decides that walk every pre-state).
7. **Demand census: HELD.** `docs/DEMAND-CENSUS.md.json` is byte-identical to its base's (every column +0), on master
   and again on D409's tree. The `census-forms` stamp moves by the 59: 1589 → 1648 on master (as predicted), 1603 → 1662
   here (sha `7a4f25873b2bedad`). `p2_roster.py --check` CLEAN.

8. **`stackAddressesAreCanonical`: HELD both ways** (added before its build, row 102's arm A). The implicit stack
   addresses of the 17 stack-touching vectors are canonical in all 91 states (`Tests.Coverage` builds), and with E1's
   rbp put back to its first value the build fails at that theorem and nowhere else. `segmentedAddressesAreCanonical`
   stayed green under the same plant, which is the blind spot the new theorem closes.

### `Tests.Coverage`, which no gate above builds
Its first build at this tree failed twice, at the two facts every vector batch moves: `vector_count_is_1314` (now
`vector_count_is_1373`) and the generated run certificate (`Tests/VectorRuns.lean`, regenerated by `x86lean-diff runs`:
465 runs over 1,373 vectors and 200 rows). Neither the differential nor preflight elaborates `Tests.Coverage`; the
default build (CI's) does.

## 4. WHAT A READER CAN NOW SAY
For vir's S3 at this record's tree: each of its 39 forms is differentially tested at 64-bit width with both register
fields extended (r8–r15) and again at rbp/rsi/rdi; setcc into spl, bpl, sil, dil, r8b and r15b; jcc rel32 backward; and
mov to and from `-8(%rsp)` and `disp(%rbx)` with an extended data register. Out of scope and declared: a base or index
register other than rbx, rsp, rsi or rdi (D413 §2).

"Tested at rbp/rsi/rdi" means register IDENTITY, not a sweep of those registers' values (paper's NOTE-2): rsi and rdi
hold the fixed string pointers in 89 of 91 states, rbp is nonzero in 5, and `divq %rbp` takes its non-faulting path in
one state (E2). The values are distinct from every other register's, which is what an index mix-up needs.
