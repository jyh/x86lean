# D636 — T1 of system mode: the flags image, `pushfq`, `popfq`, `cli` and `sti`

Record 63. Decision note: D636 (§1 to §7 sealed before any run; §8 reads this one). Row 366.

The meaning of these four turns on the privilege level, so the level is state in the model. x86isa answers them as ring 0 does and
never reads the level, so the 4 new vectors run at ring 0, on states of their own (`sysStates`): the shared states with IF, IOPL, NT and
ID set by the state's index; for `popfq` a designed quadword at RSP; for `pushfq` the 32 flag settings of D651 too. Every case of the run
carries the four new fields from both sides from here on.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same tree), split to the main table (`artifact/main_table.py`: 1,683 ids, 165,519 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=165519 matched=136211 explained=41074 unexplained=0 oracle-divergence=2173 oracle-leaks=0 missing=0
1683 vectors · 91 pre-states · 165519 cases · 0 unexplained · 0 oracle leaks
```
- The new cases alone: 396, matched 396, unexplained 0, none explained by an undefined flag and none declared.
- Against record 62's main-table line: cases +396, declared divergences unchanged. Matched is +393 and explained -1 because x86isa
  draws an undefined flag from a seed that runs on from case to case, and this run was cut into sixteen processes (§2).

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=191909 matched=161796 explained=41074 unexplained=0 oracle-divergence=3251 oracle-leaks=0 missing=0
```
- x86isa ran every case for this record, in chunks of 12,000. None is reused from an earlier record.

## 2. THE OLD CASES DID NOT MOVE
Every record has four new fields, and every case now starts x86isa with IF set, as a user process has it (it was 0 until now).
- **This model's side:** with the four fields taken out, its records of the 191,513 old cases are record 62's, byte for byte, in order.
- **x86isa's side:** against record 62's own oracle file, 7,243 old records differ, and every field that differs in them is one that the
  model's side of that case names undefined. ⛔ That is a reading and not yet a reason, so it was tested: the driver and the cases of
  record 62's tree, run again in the same chunks, give records that equal the new ones in 191,513 of 191,513, byte for byte with the four
  fields out. So the seed moved, and the change moved nothing.

## 3. THE PLANTS
`x86lean-diff selftest D636`, five wrong models, each caught in the field named for it: `popfq` that keeps IF at ring 0, 44 (`if`); `sti`
as a no-op, 43 (`if`); the image without bit 1, 119, with IOPL's two bits exchanged, 60, and with SF and OF exchanged, 16 (the
stack window). The shared states alone could not see the last: SF equals OF in all of them (D651).

## 4. WHAT THIS RUN DOES NOT SAY
- Nothing about ring 3. x86isa clears IF for a `cli` at any privilege level, so a comparison there would ask for the wrong answer.
  Processors read ring 3 with IOPL 0 (`hwprobe/t1_probe.c`), and ring 3 with IOPL 3 has no referee.
- Nothing about a `popfq` of a value that sets TF or AC: this model refuses it and x86isa goes on, so no state holds one.
- HLT has no vector: both models stop, and `bothRefused` compares nothing after that.
