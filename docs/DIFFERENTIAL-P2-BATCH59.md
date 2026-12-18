# D600 — the operand shapes and the address kinds no referee had run

Record 59. Decision note: D600 (predictions sealed before any vector, §3 the results, §4 the plants). Row 311, and row 312 for this record.

D599 measured the coverage claim at the form level for the first time: 131,648 covered instances of the corpus stood in 86 operand
shapes no differential vector ran, and 349,768 at 15 address kinds none ran. An index register occurred in 3 vectors of 1,835, each time
at scale 4. This record adds 98 vectors, one a shape and one an address kind, and nothing to the model. Twelve of them are LEAs over the
swept RCX and RDX: LEA writes `Ea.offset` whole, so an address read wrongly is a different RAX, with no memory to be mapped. The memory
shapes reach 0x2000, the swept quadword, through RSP and RBX, the two registers fixed in every pre-state.

## 1. THE RUN
The differential at 44d07eef (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the same
run), split to the main table (`artifact/main_table.py run`: 1,643 ids, 152,727 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=152727 matched=124604 explained=39593 unexplained=0 oracle-divergence=2167 oracle-leaks=0 missing=0
1643 vectors · 91 pre-states · 152727 cases · 0 unexplained · 0 oracle leaks
```
- Against record 58's main-table line: cases +8,918 (98 × 91), matched +7,355, explained +1,916, declared divergences +48, unexplained 0.
- The compare's rc 1 is the 12 declared divergences the split removes, as in records 49-58.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=179117 matched=150189 explained=39593 unexplained=0 oracle-divergence=3245 oracle-leaks=0 missing=0
```
- ⚠️ **Not one oracle run but two, joined.** x86isa ran the 98 vectors' 8,918 cases for this record. The other 170,199 cases are byte for
  byte those of an earlier run at the same reference revision, and its oracle records are reused for them; this model's records for them
  are byte-identical to that run's too.
- The 48 declared divergences are new and are x86isa's sign-less 0/0 and ∞/∞ indefinite (D271) at DIVPS from registers, an operand shape
  no vector had run. They are declared at the states where a lane of both operands is zero, or of both infinite, computed from the emitted
  operands; they are the 48 that diverged.

## 2. THE PLANTS
`x86lean-diff selftest D600` (seven arms, each LEA's address read through a wrong function and run by `step` itself), over every vector at
`driveWrong`'s states; every disagreement is in `rax`. The last column is **red backwards**: the same seven arms on a binary whose table
lacks the 98 vectors.
```
                                                 with the 98      without them
LEA reads an index scale of 1 as 2              caught,  162              ZERO
LEA reads an index scale of 2 as 4              caught,  154              ZERO
LEA reads an index scale of 8 as 4              caught,  308              ZERO
LEA drops the index                             caught,  852       caught,  76
LEA drops the base                              caught,  733       caught, 174
LEA drops the displacement beside an index      caught,  435       caught,  87
LEA exchanges the base and the index            caught,  482       caught,  87
```
- ZERO is the selftest's own refusal ("The comparator does not work"): before this record a model that misread a scale of 1, 2 or 8 passed
  the whole table.
- ⚠️ **What the arms do not say.** They are LEA's. A memory access computes its address by the same `Ea.offset`, and the memory shapes of
  this record run at every scale, but no arm plants a wrong address in a memory access alone.

## 3. WHAT IS LEFT
`docs/FORM-COVERAGE.md` reads 0 operand shapes and 2 address kinds with no vector: FS with no displacement, beside a base or alone, 2,948
instances. FS's base is 0x1fd8 in every pre-state, so each needs a register that holds 0x28 (row 314).
