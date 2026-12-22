# D653 — inputs that no longer move together, the edges of multiply and divide, and counts from CL

Record 65. Decision note: D653 (§1 to §5 sealed before any code; §6, §7 and §8 say what the code and the two runs changed). Rows 383 and 387.

In all 91 shared states RCX, the quadword at RBX and the low half of XMM0 are one value, and RIP is 0x400000 before the step. So a
`movq %rcx, %xmm0` that wrote nothing below bit 64 agreed with x86isa in every case. No state gave IMUL a product of exactly
-2^(w-1), IDIV its lowest quotient, or a 16-bit shift a count from CL. This record adds states for these, and ten vectors that count by
CL. No line of the model changes.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same tree), split to the main table (`artifact/main_table.py`: 1,698 ids, 171,620 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=171620 matched=139838 explained=44845 unexplained=0 oracle-divergence=2189 oracle-leaks=0 missing=0
1698 vectors · 91 pre-states · 171620 cases · 0 unexplained · 0 oracle leaks
```
- The new cases alone: 6,226: matched 4,098, explained 3,407, unexplained 0. They are 3,958 of the two uncoupled states (every vector but nine), 940 of the twenty
  multiply and divide states, 290 of the five counts, and 1,038 of the ten new vectors on the states they share.
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-64.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=198590 matched=165985 explained=44845 unexplained=0 oracle-divergence=3291 oracle-leaks=0 missing=0
```
- This model's records of the 192,364 old cases are record 64's, byte for byte, in order; so are the cases that x86isa reads, and the
  driver is the same file. x86isa's records of them are reused, and it ran the 6,226 new ones in three processes.
- **40 more declared differences than record 64,** counted by field. Twelve are at the two added states of six vectors that are
  declared state by state: MMX PACKSSWB and PACKSSDW (D409) and PMADDWD (D405), as sealed. The other 28 are in three families that are declared at
  every state: the tag word after an MMX store (D403), MOVD and MOVQ to an XMM register (D93, D356) and three VANDPS forms (D344).

## 2. THE FIRST RUN DIFFERED IN SIX FIELDS, AND WHY THIS ONE DOES NOT
Three vectors that write through GS and RIP disagreed at the uncoupled state whose RIP is 0x7FFF12345678. There the operand lies
outside the compared windows, x86isa's memory lasts from case to case, and an earlier case had stored at the same address. Five
such vectors, each run alone in a process of its own, agree with the model in every field. A vector with a memory operand relative
to RIP now keeps the shared RIP, so its operand stays where it is compared (D653 §7).

## 3. THE EDGES, READ FROM THE RECORDS
| what no old case could show | old cases that show it | new cases that show it |
|---|---:|---:|
| an IMUL product of exactly -2^(w-1), CF clear | 0 of 1,638 | 12 of 396 |
| XMM0's low half other than RCX before `movq %rcx, %xmm0` | 0 of 91 | 2 of 2 |
| a byte shifted by CL whose count has bit 5 set and whose result is not 0 | 0 | 4 |

## 4. THE PLANTS
`x86lean-diff selftest D653`, four wrong models:
- imul's overflow test is symmetric about zero: caught in `cf` (12).
- movq to an xmm register leaves its low half: caught in `xmm0` (2).
- a byte shift's count from CL keeps six bits: caught in `rax` (4).
- a step reads 32 bits of RIP: caught in `rip` (1,941).

## 5. WHAT THIS RUN DOES NOT SAY
- RSP and the segment bases never pass 32 bits, because the compared windows are at fixed low addresses.
- A flag that the manual leaves undefined is excused, so OF after a count above 1 is held by the pins and by the coverage table's gate (D654),
  not here.
- Of the forms that count by CL at .w and .d with a memory operand, two have a vector (SHL and SAR at .d). The others rest on the register
  forms, because the model takes the operand and the count apart.
