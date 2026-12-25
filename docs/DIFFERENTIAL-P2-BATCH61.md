# D635 — T0 of system mode: the trap and the second #UD

Record 61. Decision note: D635 (sealed before any code at dced687c; built and read in §2). Row 324, the helm's CONCUR @144,534,280.

The kernel's column had 2,112 instructions that no row credited: `int3` 1,427 (lone ones; runs of two or more are padding and never
counted) and `ud1l` 685. This record adds two constructors, `Instr.int3` and `Instr.ud1`, in `ud2`'s class, and three vectors. INT3 is a
TRAP: `step` moves RIP past it, then halts. UD1 is a FAULT: it halts at its start, and its ModR/M operand is never read.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same run), split to the main table (`artifact/main_table.py`: 1,679 ids, 156,003 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=156003 matched=127034 explained=40739 unexplained=0 oracle-divergence=2173 oracle-leaks=0 missing=0
1679 vectors · 91 pre-states · 156003 cases · 0 unexplained · 0 oracle leaks
```
- Against record 60's main-table line: cases +273 (3 × 91), matched +273, explained and declared divergences unchanged, unexplained 0.
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-60.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=182393 matched=152619 explained=40739 unexplained=0 oracle-divergence=3251 oracle-leaks=0 missing=0
```
- ⚠️ **Not one oracle run but several, joined.** x86isa ran the 273 new cases for this record. The other 182,120 are byte for byte record
  60's, in order, and its oracle records are reused for them; this model's records for them are byte-identical too.
- ⛔ **All 273 match because both models refuse:** x86isa's posts read `refused=1` in 273 of 273, and so do this model's. `bothRefused`
  compares nothing after a refusal. So this run says that each form stops, and nothing about HOW it stops.

## 2. THE PLANTS
- `x86lean-diff selftest D635`: `wrongT0Executes` (INT3 and UD1 run as no-ops) is caught, 261 disagreements in `refused`, as `ud2`'s twin is.
- The claims the differential cannot see are pinned by `step_int3`, `step_ud1` and `t0_int3_traps_ud1_faults`. Each is red backwards on
  a mutant `step` asked the pin's question (the control, `step` itself, reads true): INT3 left at its start (`ud2`'s form, D605's
  literal reading), UD1 moved past itself, and INT3 executed.
- Silicon is the referee of the kind and the RIP: `hwprobe/t0_probe.c` reads the signal and the saved RIP on each hosted leg, and its
  plant (a NOP in each row's place) must red all four rows. **Owed: its first run (D635 P2).**

## 3. WHAT IS LEFT
The kernel's covered figure is 2,778,424 (99.88 %). Its residue no row credits is 3,338 instructions in D605's classes S1 to S10. Every
row of system mode after T0 waits for the price put to him in the 12-22 pack (the helm, @144,534,280).
