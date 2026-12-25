# D651 — every form that reads a flag, at all 32 settings of the five flags a condition reads

Record 62. Decision note: D651 (§1 to §4 sealed before any run; §5 reads this one). Row 382.

SF equals OF in every one of the 91 shared pre-states, and only 6 of the 32 settings of (CF, PF, ZF, SF, OF) occur there. So no run
before this one could tell `jl` from a jump that is never taken, `jle` from `je`, `jo` from `js`, or an ADOX that adds SF from one that
adds OF. This record adds one state for each setting (`flagStates`) to the 285 vectors that read a flag before they write one. No form,
no vector and no line of the model changes.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same tree), split to the main table (`artifact/main_table.py`: 1,679 ids, 165,123 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=165123 matched=135818 explained=41075 unexplained=0 oracle-divergence=2173 oracle-leaks=0 missing=0
1679 vectors · 91 pre-states · 165123 cases · 0 unexplained · 0 oracle leaks
```
- Against record 61's main-table line: cases +9,120 (285 × 32), matched +8,784, explained +336, declared divergences unchanged,
  unexplained 0. The 336 are one field, OF after an RCL (176) or an RCR (160) by a count other than one, which the manual leaves
  undefined.
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-61.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=191513 matched=161403 explained=41075 unexplained=0 oracle-divergence=3251 oracle-leaks=0 missing=0
```
- ⚠️ **Not one oracle run but several, joined.** x86isa ran the 9,120 new cases for this record. The other 182,393 are byte for byte
  record 61's, in order, and its oracle records are reused for them; this model's records for them are byte-identical too.

## 2. WHAT x86isa SAYS, READ WITHOUT THE COMPARATOR
From x86isa's own post-states (RIP, the sixteen registers and memory), with the condition taken from the opcode byte:
- **139 of 139 conditional vectors** (37 Jcc, 39 SETcc, 63 CMOVcc) part the 32 settings into taken and not taken as the manual's table
  does. By `cc_eval_reads_five`, a condition of the model reads those five flags and nothing else. x86isa's reads no other either
  (`jcc/cmovcc/setcc-spec`, `machine/instructions/conditional.lisp`, lines 139 to 162 at `c8897a34`, read on 2026-12-25). So agreement here is agreement at every flag record.
- **Each of the 22 wrong formulas of D651 is caught, at exactly (the settings where it differs) × (the vectors of its condition),** and at
  0 of the six settings that the 91 states hold. `jl` read as never taken: 144. `le` read as ZF: 64.
- **ADOX adds OF in 128 of 128 cases.** Read as adding SF it is caught in 64.

## 3. THE PLANT
`x86lean-diff selftest D651`: `wrongCcNeighbours`, which reads SF for OF and OF for SF in the signed conditions and in ADOX, is caught:
240 disagreements in `rip`, the arm's field, which only the conditional jumps move apart, and 960 in all.

## 4. WHAT IS LEFT
- Other pairs of state fields move together in every state: the low quadword of XMM0, RCX and the quadword at RBX, and RDX with the
  complement of RAX in 87 of 91. That is another table of states (row 383).
- The states set the flags that an instruction reads. They say nothing about a flag that a form writes and that no vector then reads.
