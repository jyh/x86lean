# D677 — operands that are one register, and the run that holds D676's cure to x86isa

Record 66. Decision notes: D676 (the defect and its cure) and D677 (§1 to §3 sealed before any code, §4 what the run read). Rows 427 and 429.

`xadd %rbx, (%rbx)` stores the sum at the address that RBX held before the instruction. Until D676 the model stored it at the address
that it had just loaded, and XCHG did the same in one order of its operands. No vector could show it: in 212 of 252 instruction
families none has two operands that are one register. This record adds 51 vectors that do, the forms with two writes, an implied
register, a count from CL or the stack pointer first. In 190 families there is still none. Each of those writes its
destinations after the last register that it reads: one destination in all but CMPXCHG8B, which reads its memory and then writes EDX and
EAX (and but for `call`, the other spelling of `callq`, which has two such vectors).

## 1. THE RUN
The differential at this record's tree, whole, on a hosted machine (run 51321888948): emission, x86isa and compare from the binary built there. x86isa
is the one of the artifact image (its revision gate CLEAN), asked every case again in four processes. Split to the main table
(`artifact/main_table.py`):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=176724 matched=143292 explained=47568 unexplained=0 oracle-divergence=2189 oracle-leaks=0 missing=0
1749 vectors · 91 pre-states · 176724 cases · 0 unexplained · 2189 declared oracle divergences · 0 oracle leaks
```
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-65.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=203694 matched=169439 explained=47568 unexplained=0 oracle-divergence=3291 oracle-leaks=0 missing=0
```
- **The new cases: 5,104,** the 51 vectors at the 93 states that every vector runs, and 361 at the states of multiply and divide, of the counts from CL and
  of the flags. Asked in a run of their own (the artifact of hosted run 51321276169, x86isa on the seat's machine, asked twice): 3,459 cases matched, 2,721 fields explained, 0 unexplained. In 359 both sides stop: 268 #DE, and 91 of the 93
  cases of `callq *(%rsp)`, whose target on the stack is not canonical in the shared states.
- **The 198,590 old cases** are record 65's bytes on this model's side and in the file that x86isa reads, though D676 changed `step`.
- **No declared difference is new:** 3,291, as in record 65.
- `matched` counts cases and `explained` counts fields. Both can move a little from one run to the next with neither model moving: a flag that the manual
  leaves undefined is drawn on both sides, x86isa's from a seed that runs from case to case, and here the cases were cut in four.

## 2. A THIRD COMPUTATION
`scripts/check_int_cases.py` computes the whole post-state of the 51 vectors from the manual: 450,075 fields over 4,745 cases, 0 findings, and the undefined
fields are the model's at every case. (It had D676's order wrong itself, by the same reading; it was mended with the model, so it is
no witness for that order. x86isa is.)
Over the whole run the three checkers say (rc 0, 0, 0):
```
declared values: 3291 declared differences, both sides as computed; 10025 values computed and 690 asked for agreement alone (CF from a byte outside the records), over 6991 cases of 75 vectors (248 refused by both); findings 0
sse arithmetic: 213611 values and flags computed over 29453 cases of 289 vectors (606 refused by both; 349 where x86isa is computed to differ); findings 0
integer cases: 15875276 fields computed over 166311 cases of 1736 vectors, 503242 of them moved by the instruction; 3482 more cases stop; 90580 undefined fields, the same as the model's; findings 0
```

## 3. THE PLANTS
`x86lean-diff selftest D677`, three wrong models, each of which agrees with x86isa on every vector of record 65:
- xadd writes its sum before the source: caught in `rax` (81).
- xadd loads the register before it stores: caught in `mem@0000000000001fe0` (289).
- xchg writes the register before the memory: caught in `mem@0000000000001fe0` (267).

## 4. WHAT THIS RUN DOES NOT SAY
- That the families left write their destinations last is read from the text of the model. They are not run with one register twice. (CMPXCHG8B by
  the address in RAX, RDX or RCX was asked of x86isa by hand after the read, equal and unequal: 32 cases, 0 differ from the third computation.)
- `callq *(%rsp)` runs in two cases only.
- An address through the accumulator (`cmpxchg %rcx, (%rax)`) has no vector: RAX is not a pointer in the shared states.
- `psllw %xmm1, %xmm1` was left out: it falls into x86isa's known defect with a count whose upper half is not 0.
