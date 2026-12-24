# D730 — the last numbers of the model that no pin, no case and no vector asked: four states and one vector

Record 71. Decision note: D730, sealed before the build and before this run. One new vector and 203 new cases; no new mnemonic and no new row of the coverage table.

D713 moved each number of the model by one and named those that nothing saw. Five of them are asked here (the sixth, BEXTR's length, is a processor's: x86isa refuses BEXTR):

- **The count of a packed shift by a register or by memory,** at 2^63 alone: 34 forms, one state each.
- **ADC's carry,** where the sum with the carry is exactly 2^n - 1, so that CF stays clear: 28 forms, one state each.
- **A tiny product whose rounding carries into the next power of two** and is tiny all the same, so that UE is set; and **a signalling NaN with IE alone unmasked,** so that #XM stops the
  step: 24 forms of scalar and packed arithmetic on registers, two states each.
- **`MOVQ mm, m64` as 0F 6E with REX.W,** which no assembler writes: one vector.

## 1. THE RUN
The differential at this record's tree, whole, on a hosted machine (run 51563977670): emission, x86isa and compare from the binary built there. x86isa is the one of the
artifact image (its revision gate CLEAN), asked every case again in four processes. Split to the main table (`artifact/main_table.py`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=179002 matched=144567 explained=49881 unexplained=0 oracle-divergence=2282 oracle-leaks=0 missing=0
1756 vectors · 91 pre-states · 179002 cases · 0 unexplained · 2282 declared oracle divergences · 0 oracle leaks
```
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-70.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=205972 matched=170714 explained=49881 unexplained=0 oracle-divergence=3384 oracle-leaks=0 missing=0
```
- **The new cases: 203.** 34 packed shifts and 28 ADCs, one state each; 24 forms of floating-point arithmetic, two states each; 93 states for the new vector.
- **The 205,769 old cases** are record 70's bytes, on the model's side and in the file that x86isa reads, by a binary built from that record's tree in one job (run 51560785258, at the same model and vectors). x86isa's own
  answers were not compared byte for byte. (That job is red at a later step: its commit had the certificate of the
  runs, Tests/VectorRuns.lean, as it was before the new vector. It is written again in this record's tree.)
- **No declared difference is new.**
- `matched` counts cases and `explained` counts fields. Both can move a little from one run to the next with neither model moving: a flag that the manual
  leaves undefined is drawn on both sides, x86isa's from a seed that runs from case to case.

## 2. DO THE NEW CASES SEE WHAT THEY WERE MADE FOR?
Each of the five numbers was moved by one in the source, in a job of its own (run 51560785258, and 51563977670 for 3499), and the emission laid beside the one of the model as it is:
```
SITE 131: 205972 cases; seen by 21 new cases of 1 vectors and 0 older ones
SITE 175: 205972 cases; seen by 9 new cases of 9 vectors and 0 older ones
SITE 341: 205972 cases; seen by 15 new cases of 15 vectors and 0 older ones
SITE 2085: 205972 cases; seen by 7 new cases of 7 vectors and 0 older ones
SITE 3499: 205972 cases; seen by 24 new cases of 24 vectors and 0 older ones
```
The number 3499 had a guard already that D713 did not count, for it asked pins and cases: `withSimd_sticky`, a theorem beside the definition, says the same mask, and the model does not
build with the number moved. The job set that proof aside to ask the cases.

## 3. A THIRD COMPUTATION
The floating-point checker did not know #XM, for no earlier case had an exception unmasked: in run 51560785258 it said "it runs" of the 24 states with a signalling NaN and IE unmasked, where the
model and x86isa both stop. It has the manual's rule now (Vol. 1, 11.5.2 and 4.9.1.5), for all six exceptions, with seven arms of its self-test, five of them red before.
Over the whole run the three checkers say (rc 0, 0, 0):
```
declared values: 3384 declared differences, both sides as computed; 10206 values computed and 690 asked for agreement alone (CF from a byte outside the records), over 7173 cases of 76 vectors (249 refused by both); findings 0
sse arithmetic: 218081 values and flags computed over 30063 cases of 290 vectors (630 more computed to stop, and they do; 442 where x86isa is computed to differ); findings 0
integer cases: 16017613 fields computed over 167840 cases of 1741 vectors, 507355 of them moved by the instruction; 3502 more cases stop; 95027 undefined fields and 171 drawn low parts, the same as the model's; findings 0
```
Fifteen vectors have no third computation (a dash in docs/THIRD.tsv): record 70's fourteen, and `mmx_movq_ld_w`, new here. For that form x86isa speaks alone.

## 4. WHAT THIS RUN DOES NOT SAY
- BEXTR: x86isa refuses it. Its four new rows are asked of processors (hwprobe), and are pinned in Tests/AnchorsBmi.lean.
- A processor was not asked for the cases above. They are x86isa's answers, and a computation from the manual where section 3 counts them.
- A count of 2^63 is one count with bit 63 set. The others follow from the theorem of D716, not from a case.
