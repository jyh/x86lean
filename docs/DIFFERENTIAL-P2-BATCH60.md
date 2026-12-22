# D619 — the locked forms the corpus uses and no referee had run

Record 60. Decision note: D619 (each half sealed before its vectors, §1 and §2, §4; read in §3 and §5). Row 340, after row 339's D618.

D618 found that `docs/FORM-COVERAGE.md` had left a `lock` prefix out of the operand shape. With it kept, 824 covered instances of the nine
user-space columns stood in 15 locked forms that only an unlocked vector had, and the kernel's column, which that page does not read, had 2,613
in 16 more. This record adds 31 vectors, one a form, each an unlocked vector's form with the prefix, at `(%rbx)`, the swept quadword. Nothing
is added to the model, whose step for a locked form is its unlocked sibling's.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same run), split to the main table (`artifact/main_table.py`: 1,676 ids, 155,730 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=155730 matched=126761 explained=40739 unexplained=0 oracle-divergence=2173 oracle-leaks=0 missing=0
1676 vectors · 91 pre-states · 155730 cases · 0 unexplained · 0 oracle leaks
```
- Against record 59's main-table line: cases +2,821 (31 × 91), matched +1,975, explained +1,146, declared divergences +6, unexplained 0.
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-59.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=182120 matched=152346 explained=40739 unexplained=0 oracle-divergence=3251 oracle-leaks=0 missing=0
```
- ⚠️ **Not one oracle run but several, joined.** x86isa ran the 2,821 new cases for this record. The other 179,299 are byte for byte record
  59's, in order, and its oracle records are reused for them; this model's records for them are byte-identical too.
- The 6 declared divergences are `lock btrq %rcx, (%rbx)` in six states where RCX is negative: x86isa takes another bit of the byte there
  (D331), as it does for `btr_mr_q`, whose states these are. They were predicted, and they are the 6 that diverged.

## 2. THE PLANTS
`x86lean-diff selftest D619`, two arms over every vector at `driveWrong`'s states, each counted in `refused`. Each is this model with a
narrower lockable list, for `add`'s group, `xadd` and `cmpxchg`: what it takes off the list halts as #UD. The last column is **red
backwards**: the same arms on a binary whose table lacks the 31 vectors.
```
                                               with the 31     without them
a lock is taken at 64 bits alone              caught, 1,566            ZERO
a lock is taken from a register source alone  caught, 1,044            ZERO
```
- ZERO is the selftest's own refusal: before this record either list passed the whole table.
- ⚠️ **What the arms do not say.** A model that ignores the prefix on a lawful form is this model: one processor, one step at a time, cannot
  see the difference, and neither can this run. What the vectors test is that the byte string is accepted as the locked form.

## 3. WHAT IS LEFT
`docs/FORM-COVERAGE.md` reads 0 operand shapes with the prefix kept. Asked of the kernel's binaries too, none of the 9,023 covered locked
instances is in a form no vector runs. Three lockable mnemonics have no locked vector, because the corpus locks none of them: `adc`, `sbb`
and `btc`; `xchg` with a memory operand is locked with or without the prefix, and its vectors are unprefixed.
