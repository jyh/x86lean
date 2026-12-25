# What holds the rule of each instruction form

*Written by `scripts/evidence_table.py` (D691). Do not edit. The lines are in [EVIDENCE.tsv](EVIDENCE.tsv).*

A person who asks why one rule of this model should be believed finds its line in the table: the instruction, the shape of its operands (AT&T order), and
its encoding. The model has one rule for a VEX instruction and another for the EVEX one of the same name, so they have a line each.

| column | what it says | what it does not say |
|---|---|---|
| `instances` | how often the nine user-space programs of the census corpus hold the form; 0 is a form that none of them holds | that a rare form is right; that no program has a form with a 0: the corpus has a kernel too, counted by name and not by form, so it is not in this column (`sti` is there alone) |
| `tier` | how much of the result the MODEL computes (COVERAGE.md): `T-exact`, every bit of it and of the flags; `T-frame`, some bits are drawn, for the manual leaves them undefined; `T-bound`, the manual gives a bound and no value; `-`, no row of that table names this form | that a theorem states it (README.md counts the forms for which one does), or that the rule is the processor's. A masked form has `-` where its row says `unmasked`: `d612_masked_is_a_select` says that a masked step is a select of the unmasked one, where no flag is due and the step does not halt |
| `vectors` | the test vectors of this form on which the model was run beside ACL2 x86isa | that the manual was read twice: x86isa is one more model |
| `sets` | the sets of `hwprobe` that run this form, where a processor has read their rows as they stand today | every value: the rows are chosen |
| | a set with a `*` read a part of the rule alone: `align*`, whether the instruction stops at an address that is not aligned; `evexkv*`, the masked run beside the processor's own unmasked one (a masked form is read, down to its twin's result); `evexkw*`, the masked run beside the processor's own unmasked one (a masked form is read, down to its twin's result); `evexlo*`, the same function on registers 0 to 15 and on 16 to 31, one beside the other; `mmx87*`, the x87 tag word and TOP (for EMMS that is all of it) | the result |
| `rows` | how many rows of those sets run this form: one state and the wanted result each; `+` where a set beside them keeps its rows in C, uncounted | that the rows differ in what matters |
| `vendors` | who made the processors that read them (READINGS.tsv has the processor, the run and the date) | what another processor does |
| `third` | the cases of those vectors whose result was computed a third time, by rules written from the manual (THIRD.tsv, D674 and D675); the model's record and x86isa's both agreed with it, or x86isa was computed to differ. A case that stops is one of them, where the rules say that it stops | that each case was: see the `*` below; that the manual was read by another person |
| `limits` | where each limit of the rule (a last count, a bound, a tie) was moved by a step to see whether a test fails: `cases`, the rules of the third computation over the vectors' cases (D681, D683); `rows`, the rules that make the set's rows (for the first set, those of the third computation), over the rows (LIMITS.tsv names the notes) | that a test saw every move: the others were read by a person, and a second reader found gaps among them (D689); and where a row file takes a rule from another one, some of its limits are held by that file's rows and not by these, where the model has one function under both (D704, which names the four conversions of which that was not so) |
| | `mask`: the merge under a mask alone was moved, for the set compares a masked run with the same run unmasked | the limits of the instruction's own rule |
| | `stops`: every case of the form's vectors stops, and that was computed; no case has a result | that a result was asked: for a form that can run, none was |
| | a word with a `*` is so of some and not of each: a case of the form's vectors has no third result, or a set beside was not asked | which: THIRD.tsv and LIMITS.tsv say it |

A set is said for a form if one of its rows runs it, on a processor that read every row of the set. 56 functions more hold bytes that are no instruction, which each processor refused; they are no form and have no line.
The rows of a set `x` are written by `hwprobe/mk_x_rows.py`, whose first lines say what they ask: so for 101 of the 125 sets of `hwprobe.yml`. By another file: `aesy` (`mk_aes_rows.py --set-y`), `mmxsil_probe_b` (`mk_mmxsil_rows.py --set-b`), `mmxsil_probe_c` (`mk_mmxsil_rows.py --set-c`), `mmxsil_probe_d` (`mk_mmxsil_rows.py --set-d`), `mmxsil_probe_e` (`mk_mmxsil_rows.py --set-e`), `mmxsil_probe_f` (`mk_mmxsil_rows.py --set-f`), `probe` (`mk_rows.py`), `shufn` (`mk_shuf_rows.py --set-n`), `simdb` (`mk_simda_rows.py --set-b`), `simdc` (`mk_simda_rows.py --set-c`), `simdd` (`mk_simda_rows.py --set-d`), `simde` (`mk_simda_rows.py --set-e`), `simdf` (`mk_simda_rows.py --set-f`), `tiny_probe_cu` (`mk_tiny_rows.py --cu`). By hand in C, in `hwprobe/x_probe.c`: `align`, `cet`, `hlt`, `mmx87`, `t0`, `t1`, `t2`, `zall`. In C too, with the rows in a header that a program wrote (its first line says from what): `packss_mm` (`hwprobe/packss_mm_rows.h`), `pmaddwd_mm` (`hwprobe/pmaddwd_mm_rows.h`).
A processor's answer says that the rows are right, and not that the model gives them. What holds the model to the rows is in [TRUSTBASE.md](../TRUSTBASE.md), with the sets that stand there as not pinned.
**Not in this table yet:** a comparison with a second model of the instruction set (D692).

## The counts

6,157 lines, 2,673 of them forms that the nine user-space programs hold. 125 sets, read by 8 different processors.

| the form stands on | lines | VEX or legacy | EVEX | instances in user space |
|---|---:|---:|---:|---:|
| x86isa and processors | 167 | 167 | 0 | 79,422 |
| x86isa alone | 1,292 | 1,292 | 0 | 11,292,462 |
| processors alone | 4,698 | 1,519 | 3,179 | 258,043 |
| **nothing of these** | 0 | 0 | 0 | 0 |

**One of the two alone** holds 5,990 of 6,157 lines. For the processors' share that is no choice: x86isa refuses those instructions.

## Forms that nothing here holds

The model covers each. No vector runs it, and no set that a processor has read as it stands today.

None.

## Forms that one vendor's processors have read

None: each form that a processor has read was read by an Intel and by an AMD one.

## How often a form that stands on processors alone was asked

| rows | lines | lines in user space |
|---:|---:|---:|
| 1 | 413 | 117 |
| 2 to 5 | 2,168 | 548 |
| 6 to 20 | 1,855 | 802 |
| more | 252 | 151 |

10 lines more are held by a set whose rows are written in C.
A row asks one state. A form with few rows shares its rule with others in most cases (another length, another register): the table can not show that, and the count does not say it.

## Forms that x86isa was asked, and that were not computed a third time

- `cli` (no operand), VEX or legacy, 0 in user space
- `cpuid` (no operand), VEX or legacy, 146 in user space
- `ldmxcsr` `m`, VEX or legacy, 143 in user space
- `popfq` (no operand), VEX or legacy, 0 in user space
- `rdrandl` `r32`, VEX or legacy, 2 in user space
- `rdrandq` `r64`, VEX or legacy, 0 in user space
- `rdrandw` `r16`, VEX or legacy, 0 in user space
- `rdtsc` (no operand), VEX or legacy, 31 in user space
- `sti` (no operand), VEX or legacy, 0 in user space
- `stmxcsr` `m`, VEX or legacy, 169 in user space
- `ud1l` `m,r32`, VEX or legacy, 0 in user space
- `ud1l` `r32,r32`, VEX or legacy, 0 in user space

29 forms more have vectors of which some cases were computed a third time and some were not:

- `addq` `r64,m`, VEX or legacy, 93 cases computed, 1,914 in user space
- `btcl` `r32,m`, VEX or legacy, 196 cases computed, 0 in user space
- `btcq` `r64,m`, VEX or legacy, 138 cases computed, 0 in user space
- `btcw` `r16,m`, VEX or legacy, 121 cases computed, 0 in user space
- `btl` `r32,m`, VEX or legacy, 103 cases computed, 0 in user space
- `btq` `r64,m`, VEX or legacy, 211 cases computed, 0 in user space
- `btrl` `r32,m`, VEX or legacy, 103 cases computed, 0 in user space
- `btrq` `r64,m`, VEX or legacy, 302 cases computed, 0 in user space
- `lock btrq` `r64,m`, VEX or legacy, 71 cases computed, 0 in user space
- `btrw` `r16,m`, VEX or legacy, 121 cases computed, 0 in user space
- `btsl` `r32,m`, VEX or legacy, 103 cases computed, 0 in user space
- `lock btsl` `r32,m`, VEX or legacy, 49 cases computed, 0 in user space
- `btsq` `r64,m`, VEX or legacy, 138 cases computed, 0 in user space
- `lock btsq` `r64,m`, VEX or legacy, 71 cases computed, 0 in user space
- `btsw` `r16,m`, VEX or legacy, 214 cases computed, 0 in user space
- `btw` `r16,m`, VEX or legacy, 121 cases computed, 0 in user space
- `cmovneq` `m,r64`, VEX or legacy, 125 cases computed, 345 in user space
- `cmpb` `i,m`, VEX or legacy, 93 cases computed, 67,271 in user space
- `cmpl` `i,m`, VEX or legacy, 93 cases computed, 83,201 in user space
- `cmpl` `m,r32`, VEX or legacy, 93 cases computed, 9,073 in user space
- `leaq` `m,r64`, VEX or legacy, 1,395 cases computed, 338,490 in user space
- `leave` (no operand), VEX or legacy, 5 cases computed, 97 in user space
- `movb` `r8,m`, VEX or legacy, 93 cases computed, 67,753 in user space
- `movl` `m,r32`, VEX or legacy, 93 cases computed, 324,640 in user space
- `movq` `m,mm`, VEX or legacy, 93 cases computed, 4,945 in user space
- `movq` `m,r64`, VEX or legacy, 465 cases computed, 897,019 in user space
- `movq` `r64,m`, VEX or legacy, 279 cases computed, 419,637 in user space
- `subq` `m,r64`, VEX or legacy, 279 cases computed, 22,561 in user space
- `xchgl` `r32,m`, VEX or legacy, 186 cases computed, 578 in user space

## Forms whose every case stops

That it stops was computed a third time. For INT3, UD2 and a LOCK that the instruction refuses, that is the whole rule; a form that can run has had no result asked of its vectors.

- `int3` (no operand), VEX or legacy, 0 in user space
- `lock leaq` `m,r64`, VEX or legacy, 0 in user space
- `lock movq` `r64,m`, VEX or legacy, 0 in user space
- `lock shlq` `i,m`, VEX or legacy, 0 in user space
- `ud2` (no operand), VEX or legacy, 1,337 in user space

## Forms whose limits nobody moved

544 lines: 10 that stand on both, 534 that stand on processors alone.
Their rows are written by hand in C, or by a file that has no function to move (LIMITS.tsv says which), or their vectors stand under "Forms that x86isa was asked, and that were not computed a third time", or nothing holds them. 416 of them say `mask`: how the result is merged was moved, and not how it is made. For 416 of these the same form without the mask has a line that says `rows`, so what is merged is asked there; there is no other.

## Forms with no tier in COVERAGE.md

2,670 lines, 2,594 of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier, and of the others it says `unmasked` and seldom names a modifier.

Not EVEX, and in user space: its row there does not list these operands, or it has none.

- `kaddb` `k,k,k`, 18 in user space
- `kaddw` `k,k,k`, 1 in user space
- `kandnd` `k,k,k`, 8 in user space
- `kandnq` `k,k,k`, 9 in user space
- `kandnw` `k,k,k`, 2 in user space
- `kandq` `k,k,k`, 6 in user space
- `kandw` `k,k,k`, 4 in user space
- `kmovb` `k,k`, 64 in user space
- `kmovb` `r32,k`, 32 in user space
- `kmovd` `k,r32`, 614 in user space
- `kmovd` `r32,k`, 37 in user space
- `kmovq` `k,k`, 24 in user space
- `kmovq` `k,r64`, 118 in user space
- `kmovq` `m,k`, 2 in user space
- `kmovq` `r64,k`, 24 in user space
- `kmovw` `k,k`, 43 in user space
- `kmovw` `k,m`, 96 in user space
- `kmovw` `k,r32`, 67 in user space
- `kmovw` `m,k`, 106 in user space
- `kmovw` `r32,k`, 27 in user space
- `knotd` `k,k`, 9 in user space
- `knotq` `k,k`, 8 in user space
- `knotw` `k,k`, 3 in user space
- `kord` `k,k,k`, 1 in user space
- `kortestb` `k,k`, 3 in user space
- `kortestd` `k,k`, 47 in user space
- `kortestq` `k,k`, 9 in user space
- `kortestw` `k,k`, 6 in user space
- `korw` `k,k,k`, 2 in user space
- `kshiftlb` `i,k,k`, 26 in user space
- `kshiftlw` `i,k,k`, 2 in user space
- `kshiftrb` `i,k,k`, 5 in user space
- `kshiftrd` `i,k,k`, 9 in user space
- `kshiftrq` `i,k,k`, 2 in user space
- `kshiftrw` `i,k,k`, 3 in user space
- `ktestq` `k,k`, 2 in user space
- `ktestw` `k,k`, 12 in user space
- `kunpckbw` `k,k,k`, 2 in user space
- `kunpckdq` `k,k,k`, 4 in user space
- `kunpckwd` `k,k,k`, 5 in user space
- `kxnorb` `k,k,k`, 37 in user space
- `kxnord` `k,k,k`, 3 in user space
- `kxnorw` `k,k,k`, 51 in user space
- `movb` `i,m`, 38,982 in user space
- `movl` `i,m`, 63,081 in user space
- `movq` `i,m`, 25,441 in user space
- `movw` `i,m`, 30,770 in user space
