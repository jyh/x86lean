# D687 — a reader's two findings on record 68: a quotient that was exact, and four compares that met one zero twice

Record 69. Decision note: D687, sealed before this run. No new vector: 28 of the vectors of record 68 run one or two states more, after the ones they had.

A reader of another model family found that two sentences about record 68's states were not true. The seventh operand pair at binary32 divides exactly, so it
is not the quotient that its comment names; and four of the eight compares with memory met the same zero in the register and in memory, never +0 beside -0. No rule was
unasked for it: the memory compares through `%xmm9` met both zeros in the same arm of the model, and both widths divide by one function (D683's drive of the limits, not this
record's table, says that the limit was held). The states now do what the words said, but for the compare of a register with itself (section 4).

## 1. THE RUN
The differential at this record's tree, whole, on a hosted machine (run 51349421033): emission, x86isa and compare from the binary built there. x86isa is the one of the
artifact image (its revision gate CLEAN), asked every case again in four processes. Split to the main table (`artifact/main_table.py`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=178209 matched=144052 explained=49695 unexplained=0 oracle-divergence=2189 oracle-leaks=0 missing=0
1749 vectors · 91 pre-states · 178209 cases · 0 unexplained · 2189 declared oracle divergences · 0 oracle leaks
```
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-68.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=205179 matched=170199 explained=49695 unexplained=0 oracle-divergence=3291 oracle-leaks=0 missing=0
```
- **The new cases: 32.** 24 vectors of ADD, SUB, MUL and DIV at an eleventh operand pair (24): a quotient below the normal range that is exact at binary64, and one that is
  inexact and no tie at binary32. Four compares of XMM1 with memory at +0 beside -0, in both orders (8). None of them stops.
- **The 205,147 old cases** are record 68's bytes, on the model's side and in the file that x86isa reads, by a binary built from that record's tree in the same job. x86isa's own answers were not compared byte for byte. No declared difference is new.
- `matched` counts cases and `explained` counts fields. Both can move a little from one run to the next with neither model moving: a flag that the manual
  leaves undefined is drawn on both sides, x86isa's from a seed that runs from case to case.

## 2. A THIRD COMPUTATION
Over the whole run the three checkers say (rc 0, 0, 0):
```
declared values: 3291 declared differences, both sides as computed; 10104 values computed and 690 asked for agreement alone (CF from a byte outside the records), over 7070 cases of 75 vectors (248 refused by both); findings 0
sse arithmetic: 217262 values and flags computed over 29946 cases of 289 vectors (606 refused by both; 349 where x86isa is computed to differ); findings 0
integer cases: 15964321 fields computed over 167281 cases of 1736 vectors, 505954 of them moved by the instruction; 3502 more cases stop; 94655 undefined fields and 171 drawn low parts, the same as the model's; findings 0
```
The new quotients, by exact division: 0010000000000002 by 2 is 2251799813685249 units of 2^-1074 exactly and raises nothing; 00800002 by 1.5 is 16777220/3 units of 2^-149 and raises UE and PE.

## 3. THE PLANTS
`x86lean-diff selftest`, the four wrong models of D683; the fourth reads the memory forms too since D687:
- a product or quotient in the largest binade is infinite (D683): caught in `xmm0` (16).
- an overflow that the round alone makes sets no OE (D683): caught in `mxcsr.oe` (8).
- a truncating conversion takes 2^31 or 2^63 for in range (D683): caught in `mxcsr.ie` (9).
- comis makes +0 and -0 compare unequal (D683): caught in `zf` (30).

## 4. WHAT THIS RUN DOES NOT SAY
- What record 68 says that it does not say. No limit is new here.
- One of the 16 compares has one register on both sides (`comisd %xmm0, %xmm0`), so it can never meet two zeros of opposite sign.
