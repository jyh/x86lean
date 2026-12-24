# D711 — six forms whose one vector could not ask what the form does

Record 70. Decision note: D711, sealed before the build and before this run. Six new vectors, 590 new cases; no new mnemonic and no new row of the coverage table.

- `movl (%rbx), %eax`, `movb %al, (%rbx)` and `cmovneq (%rbx), %rax`: three common forms whose one vector went through FS.
- `sqrtps (%rbx), %xmm0`: its one vector stood at an address that is not aligned, where the form stops, so no root from memory was asked.
- `shldw $16, %ax, (%rbx)` and `shrdw $16, %ax, (%rbx)`: 16 is the last count of a 16-bit double shift that is defined, and the last that the model answers for memory. No pin,
  no theorem and no case stood there: it is the last of the 18 one-step limits that D708 found unasked (D709 has the other 17).

## 1. THE RUN
The differential at this record's tree, whole, on a hosted machine (run 51502397328): emission, x86isa and compare from the binary built there. x86isa is the one of the
artifact image (its revision gate CLEAN), asked every case again in four processes. Split to the main table (`artifact/main_table.py`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=178799 matched=144364 explained=49881 unexplained=0 oracle-divergence=2282 oracle-leaks=0 missing=0
1755 vectors · 91 pre-states · 178799 cases · 0 unexplained · 2282 declared oracle divergences · 0 oracle leaks
```
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-69.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=205769 matched=170511 explained=49881 unexplained=0 oracle-divergence=3384 oracle-leaks=0 missing=0
```
- **The new cases: 590.** 93 states for each of the six, and for `cmovneq`, which reads a flag, the 32 flag states of D651 beside them. None of them stops. (The seal said 558: it had
  forgotten the 32, and D711 says so before this run.)
- **The 205,179 old cases** are record 69's bytes, on the model's side and in the file that x86isa reads, by a binary built from that record's tree in the same job. x86isa's own
  answers were not compared byte for byte.
- **93 declared differences are new,** all of `sqrtps (%rbx), %xmm0`: x86isa's indefinite has no sign (D292), and the 16 bytes at RBX hold a negative lane in every state. The entry
  is lane by lane, so the other lanes are compared; 56 of the states hold a positive finite lane.
- `matched` counts cases and `explained` counts fields. Both can move a little from one run to the next with neither model moving: a flag that the manual
  leaves undefined is drawn on both sides, x86isa's from a seed that runs from case to case.

## 2. A THIRD COMPUTATION
Over the whole run the three checkers say (rc 0, 0, 0):
```
declared values: 3384 declared differences, both sides as computed; 10197 values computed and 690 asked for agreement alone (CF from a byte outside the records), over 7163 cases of 76 vectors (248 refused by both); findings 0
sse arithmetic: 217913 values and flags computed over 30039 cases of 290 vectors (606 more computed to stop, and they do; 442 where x86isa is computed to differ); findings 0
integer cases: 16011661 fields computed over 167778 cases of 1741 vectors, 507123 of them moved by the instruction; 3502 more cases stop; 95027 undefined fields and 171 drawn low parts, the same as the model's; findings 0
```
**By vector:** `docs/THIRD.tsv`, as it stood at 4b5c16b1 (it is record 71's since 80c5475b), names another run, 51507026065, on a throwaway commit (21feaad0): d7fc1f82's tree with its four workflows taken away, and one workflow and two scripts of its own. It was made to list this computation vector by vector. Its rows hold 204,451 of the
205,769 cases. The other 1,318 belong to the 14 vectors that neither checker reads (`-` in its second column: CPUID, the draws, MXCSR's load and store, POPFQ, the interrupt flag, RDTSC, UD1), whose
zeros say that nothing was counted there, and not that nothing is missing.

The two shifts by 16, read off the model's records by the manual's rule: the source word whole in memory in all 186 cases, CF the destination's bit 0 (SHLD) or bit 15 (SHRD); 66 different operand pairs, CF seen both ways in both.

## 3. WHAT THIS RUN DOES NOT SAY
- A count above 16 on 16-bit memory: the model refuses it, for the manual leaves the destination undefined.
- `sqrtps` from memory with MXCSR.DAZ or FTZ set: the model refuses a step there, and no state sets them.
- A processor was not asked. The two shifts by 16 and the root are x86isa's answers and a computation from the manual.
