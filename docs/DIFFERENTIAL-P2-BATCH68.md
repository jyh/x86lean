# D683 — the limits of the floating-point rules, and two zeros of opposite sign

Record 68. Decision note: D683 (row 433), sealed before its code. No new vector: 60 of the vectors run states of their own after the shared ones.

Every number in the SSE rules at which something changes was moved by a step, and the moved rule asked of the cases that were there: the largest binade, the bounds of
overflow and of tininess, the ties, the range of a conversion to an integer, the order of two zeros. Of 155 moves 54 were seen by no case and by no row that a processor
has read. 19 of those can not be seen by any case. This record holds states for the other 35.

## 1. THE RUN
The differential at this record's tree, whole, on a hosted machine (run 51335486126): emission, x86isa and compare from the binary built there. x86isa is the one of the
artifact image (its revision gate CLEAN), asked every case again in four processes. Split to the main table (`artifact/main_table.py`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=178177 matched=144020 explained=49695 unexplained=0 oracle-divergence=2189 oracle-leaks=0 missing=0
1749 vectors · 91 pre-states · 178177 cases · 0 unexplained · 2189 declared oracle divergences · 0 oracle leaks
```
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-67.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=205147 matched=170167 explained=49695 unexplained=0 oracle-divergence=3291 oracle-leaks=0 missing=0
```
- **The new cases: 461.** 24 vectors of ADD, SUB, MUL and DIV at ten operand pairs (240); 17 conversions to an integer at eight or twelve sources (168); three
  conversions from binary64 to binary32 at seven (21); 16 vectors of COMISS, COMISD, UCOMISS and UCOMISD at +0 beside -0 in both orders (32). None of them stops. ⛔ (12-23, D687, a reader's finding: ten of the 32 hold two zeros of ONE sign: one vector compares a register with itself, and four compare XMM1 with memory, where the state had put the same zero. Record 69 has the eight that were meant.)
- **The 204,686 old cases** are record 67's bytes on both sides. No declared difference is new.
- `matched` counts cases and `explained` counts fields. Both can move a little from one run to the next with neither model moving: a flag that the manual
  leaves undefined is drawn on both sides, x86isa's from a seed that runs from case to case.

## 2. A THIRD COMPUTATION
Over the whole run the three checkers say (rc 0, 0, 0):
```
declared values: 3291 declared differences, both sides as computed; 10099 values computed and 690 asked for agreement alone (CF from a byte outside the records), over 7065 cases of 75 vectors (248 refused by both); findings 0
sse arithmetic: 216998 values and flags computed over 29914 cases of 289 vectors (606 refused by both; 349 where x86isa is computed to differ); findings 0
integer cases: 15964321 fields computed over 167281 cases of 1736 vectors, 505954 of them moved by the instruction; 3502 more cases stop; 94655 undefined fields and 171 drawn low parts, the same as the model's; findings 0
```
The drive that found the 54 was run again on the model's records of the new cases: 35 more are seen, and the 19 stay.

## 3. THE PLANTS
`x86lean-diff selftest`, four wrong models, each of which agrees with x86isa in every case of record 67:
- a product or quotient in the largest binade is infinite (D683): caught in `xmm0` (16).
- an overflow that the round alone makes sets no OE (D683): caught in `mxcsr.oe` (8).
- a truncating conversion takes 2^31 or 2^63 for in range (D683): caught in `mxcsr.ie` (9).
- comis makes +0 and -0 compare unequal (D683): caught in `zf` (14).

The fourth is a wrong model that P2 batch 32 wrote and took out again, because no state could show it.

## 4. WHAT THIS RUN DOES NOT SAY
- The 19 moves that no case can see: near 2^31 and 2^63 a binary32 has no fraction, and a binary64 none near 2^63, so three questions about the ends of the range are not
  questions for such a source; and a quotient of two significands never lies between a power of two and the last value of as many bits below it.
- The memory forms of the arithmetic and of the conversions get no state at the limits. They go through the same function of the operand.
- The moves were made in the rules of `scripts/check_sse_arith.py`, one at a time. A wrong rule of another kind is not among them.
