# D600 — the operand shapes and the address kinds no referee had run

Record 59. Decision note: D600 (predictions sealed before any vector, §1 to §3 and §5 to §6; §4 the plants). Rows 311 and 314, and row 312 for this
record.

D599 measured the coverage claim at the form level for the first time: 131,648 covered instances of the corpus stood in 86 operand
shapes no differential vector ran, and 349,768 at 15 address kinds none ran. An index register occurred in 3 vectors of 1,835, each time
at scale 4. This record adds 100 vectors, one a shape and one an address kind, and nothing to the model. Twelve of them are LEAs over the
swept RCX and RDX: LEA writes `Ea.offset` whole, so an address read wrongly is a different RAX, with no memory to be mapped. The memory
shapes reach 0x2000, the swept quadword, through RSP and RBX, the two registers fixed in every pre-state. The last two are loads through FS
with no displacement, `%fs:(%rbx)` and `%fs:0x0`: they run the 91 pre-states with FS's base moved (`fsBareBase`), so that both read 0x2010,
the second swept operand, where the shared base would put them outside the watched window.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same run), split to the main table (`artifact/main_table.py`: 1,645 ids, 152,909 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=152909 matched=124786 explained=39593 unexplained=0 oracle-divergence=2167 oracle-leaks=0 missing=0
1645 vectors · 91 pre-states · 152909 cases · 0 unexplained · 0 oracle leaks
```
- Against record 58's main-table line: cases +9,100 (100 × 91), matched +7,537, explained +1,916, declared divergences +48, unexplained 0.
- The compare's rc 1 is the 12 declared divergences the split removes, as in records 49-58.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=179299 matched=150371 explained=39593 unexplained=0 oracle-divergence=3245 oracle-leaks=0 missing=0
```
- ⚠️ **Not one oracle run but three, joined.** x86isa ran the new vectors' 9,100 cases for this record, 98 vectors and then the two loads
  through FS. The other 170,199 cases are byte for byte those of an earlier run at the same reference revision, and its oracle records are
  reused for them; this model's records for them are byte-identical to that run's too.
- The 48 declared divergences are new and are x86isa's sign-less 0/0 and ∞/∞ indefinite (D271) at DIVPS from registers, an operand shape
  no vector had run. They are declared at the states where a lane of both operands is zero, or of both infinite, computed from the emitted
  operands; they are the 48 that diverged.

## 2. THE PLANTS
`x86lean-diff selftest D600`, twelve arms over every vector at `driveWrong`'s states, each counted in `rax`. Seven read LEA's address through a
wrong function, one drops a load's or a store's segment, and four misread the scale of a memory access, by moving its index register for the one
step; `step` itself runs in all twelve. The last column is **red backwards**: the same arms on a binary whose table lacks the 100 vectors.
```
                                                 with the 100     without them
LEA reads an index scale of 1 as 2              caught,  162              ZERO
LEA reads an index scale of 2 as 4              caught,  154              ZERO
LEA reads an index scale of 8 as 4              caught,  308              ZERO
LEA drops the index                             caught,  852       caught,  76
LEA drops the base                              caught,  733       caught, 174
LEA drops the displacement beside an index      caught,  435       caught,  87
LEA exchanges the base and the index            caught,  482       caught,  87
the segment's base only beside a displacement   caught,  144              ZERO
an access reads an index scale of 1 as 2        caught,  340              ZERO
an access reads an index scale of 2 as 4        caught,  358              ZERO
an access reads an index scale of 4 as 8        caught,  291       caught,  73
an access reads an index scale of 8 as 4        caught,  420              ZERO
```
- ZERO is the selftest's own refusal ("The comparator does not work"): before this record a model that misread a scale of 1, 2 or 8, in
  LEA or in an access, or that added a segment's base only beside a displacement, passed the whole table.
- ⚠️ **What the arms do not say.** The access arms count `rax`, so they speak for loads: a store at a wrong address shows in the memory
  window and is in their totals, not in their counts.

## 3. WHAT IS LEFT
`docs/FORM-COVERAGE.md` reads 0 operand shapes and 0 address kinds with no vector: each of the corpus's 22 address kinds has one, and so has
each (mnemonic, operand shape) pair of the differential class. *(Until D618 that page left a `lock` prefix
out of the shape. With it kept, 824 covered instances over 15 locked forms have no vector.)* That page names what it does not read: the silicon classes, the encodings,
and an operand's value.
