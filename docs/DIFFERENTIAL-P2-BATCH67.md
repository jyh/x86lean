# D678, D679 and D681 — the edges of a canonical address, the last count of a shift, and a register excused for the bits that are drawn

Record 67. Decision notes: D678 (row 430), D679 (the cure of a read) and D681 (row 432), each sealed before its code. No new vector: 81 of the
vectors run states of their own after the shared ones.

An indirect jump, call or return stops where its target is not a canonical address. In the runs before this one no target lay near the edge of one: a rule of any
width from 48 to 57 bits gave the verdicts of x86isa in every case. The edges themselves are in this run. So are 32 divides whose quotient is in range at every
width, for the forms that the shared states make stop almost everywhere: `idivl %edx` had run once. And so are the last counts in range of a packed shift of
dwords or quadwords, 31 and 63, and of a byte shift, 7, which 126 limits moved by a step had shown to be in no case.

## 1. THE RUN
The differential at this record's tree, whole, on a hosted machine (run 51330469649): emission, x86isa and compare from the binary built there. x86isa is the one of the artifact
image (its revision gate CLEAN), asked every case again in four processes. Split to the main table (`artifact/main_table.py`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=177716 matched=143559 explained=49695 unexplained=0 oracle-divergence=2189 oracle-leaks=0 missing=0
1749 vectors · 91 pre-states · 177716 cases · 0 unexplained · 2189 declared oracle divergences · 0 oracle leaks
```
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-66.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=204686 matched=169706 explained=49695 unexplained=0 oracle-divergence=3291 oracle-leaks=0 missing=0
```
- **The new cases: 992.** Eight vectors at six branch targets (48), `btq %rcx, (%rbx)` with its byte at each of the four edges (4), and the 22 vectors of DIV and IDIV
  at 32 states (704); 34 packed shifts at six counts (204), and 16 byte shifts at a count of 7 (32). 20 of the 992 stop on both sides: 14 branches, 2 bit strings, and 4 of `divb %al`.
- **The 203,694 old cases** are record 66's (run 51333496368): the file that x86isa reads has the same bytes for them, and on this model's side 171 lines differ, each in one name
  (§2). No declared difference is new.
- `matched` counts cases and `explained` counts fields. Both can move a little from one run to the next with neither model moving: a flag that the manual
  leaves undefined is drawn on both sides, x86isa's from a seed that runs from case to case.

## 2. WHAT THE COMPARATOR EXCUSES (D679)
SHLD and SHRD at 16 bits with a count above 16 leave 16 bits undefined. Until this record the whole register was named, and so excused, in 171 cases; the name is
`rax.lo16` now, and bits 63:16 are compared. Both sides keep them in all 171. In records 1 to 66 nothing said so.

## 3. A THIRD COMPUTATION
Over the whole run the three checkers say (rc 0, 0, 0):
```
declared values: 3291 declared differences, both sides as computed; 10073 values computed and 690 asked for agreement alone (CF from a byte outside the records), over 7039 cases of 75 vectors (248 refused by both); findings 0
sse arithmetic: 213611 values and flags computed over 29453 cases of 289 vectors (606 refused by both; 349 where x86isa is computed to differ); findings 0
integer cases: 15964321 fields computed over 167281 cases of 1736 vectors, 505954 of them moved by the instruction; 3502 more cases stop; 94655 undefined fields and 171 drawn low parts, the same as the model's; findings 0
```

## 4. THE PLANTS
`x86lean-diff selftest`, five wrong models. The third was excused in every case of record 66 that shows it; the others agree with x86isa in all of them:
- an indirect branch checks its target at 57 bits (D678): caught in `refused` (14).
- a bit string checks its byte at 49 bits (D678): caught in `refused` (2).
- a 16-bit shld of more than 16 clears the rest of the register (D679): caught in `rax` (82).
- a packed shift takes its last count for too large (D681): caught in `xmm0` (4).
- a byte shift clears CF at a count of 7 (D681): caught in `cf` (5).

The self-test runs four random states where the differential runs eight, so its counts are a little lower than the run's: the third model differs in 94 cases there.

## 5. WHAT THIS RUN DOES NOT SAY
- An address of plain data is not checked for its form by this model, and neither is the address of the next instruction (D9). x86isa checks both. No case is
  near those edges.
- A processor with five-level paging on has 57-bit addresses. The model and x86isa have the 48-bit rule, and no processor was asked.
- The divides were thin and not blind: no wrong model is known that only the new ones see.
