# D637 — T2 of system mode: identification, time and random draws as frame rows

Record 64. Decision note: D637 (§1 to §7 sealed before any run; §8 reads this one). Row 367.

`rdtsc`, `cpuid` and `rdrand` read a clock, an identity and a random source. The model draws what they read from its oracle, so this
run says nothing about a value. It compares the frame: which registers move and at what width, the flags, RIP, and that nothing else
moves. The five vectors run the shared states with RBX and RSI complemented (`envStates`): in the shared states both are low
addresses, so a result that failed to zero, or to write, an upper half would have agreed in every case.

## 1. THE RUN
The differential at this record's tree (emit, drive and compare from the binary built there; the reference-revision gate CLEAN in the
same tree), split to the main table (`artifact/main_table.py`: 1,688 ids, 165,974 cases kept from each side):
```
reference-model: acl2@c8897a34d3efc37eb466d7ee50a2e3861c6e82db
cases=165974 matched=136302 explained=41438 unexplained=0 oracle-divergence=2173 oracle-leaks=0 missing=0
1688 vectors · 91 pre-states · 165974 cases · 0 unexplained · 0 oracle leaks
```
- The new cases alone: 455, matched 91, explained 364, unexplained 0, none declared. The 91 matched are `rdtsc`'s: x86isa's clock reads
  0 at every case, and so does the draw of the oracle that the record is written with.
- The fields that differ, and are excused, are RAX and RDX after `cpuid` and RSI after `rdrand`. In no 32-bit result is an upper half
  other than 0, on either side.
- The compare's rc 1 is the declared divergences of the other tables, which the split removes, as in records 49-63.

The whole run, at the same tree and reference model (rc 0, so no declared entry is stale):
```
cases=192364 matched=161887 explained=41438 unexplained=0 oracle-divergence=3251 oracle-leaks=0 missing=0
```
- This model's records of the 191,909 old cases are record 63's, byte for byte, in order, and the driver is the same file, so x86isa's
  records of them are reused. It ran the 455 new ones.

## 2. THE EXCUSE IS NARROWER THAN IT WAS
Until this record the undefined set named a register or did not, so with `rax` in it the comparator would never have looked at bits
63:32 after `rdtsc`. A record names the drawn part now: `rax.lo32`, `rsi.lo16`. The declared names come from the instruction, the
observed ones from two opposite oracles, and a difference between the two is a leak: 0 in this run.

## 3. THE PLANTS
`x86lean-diff selftest D637`: `rdtsc` that keeps the upper halves of RAX and RDX is caught in `rax` (35), and `cpuid` that leaves
RBX alone in `rbx` (87). Under the old rule for the excuse both would have passed.

## 4. WHAT THIS RUN DOES NOT SAY
- Nothing about `rdrand` of a register other than RSI. ⛔ x86isa writes the register that ModR/M's `reg` field names, and that field is
  the opcode's extension, 6. Processors read the other operands (`hwprobe/t2_probe.c`).
- Nothing about the relation between RDRAND's CF and its value: both are excused, and x86isa leaves a value beside CF = 0. A theorem and
  a pin hold it (`drawFlagged_no_carry`, `rdrand_draws_its_width`), and processors read it.
- Nothing about `rdtscp`, `rdseed` and `xgetbv`, which x86isa refuses.
