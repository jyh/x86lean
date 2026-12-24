# What holds the rule of each instruction form

*Written by `scripts/evidence_table.py` (D691). Do not edit. The lines are in [EVIDENCE.tsv](EVIDENCE.tsv).*

A person who asks why one rule of this model should be believed finds its line in the table: the instruction, the shape of its operands (AT&T order), and
its encoding. The model has one rule for a VEX instruction and another for the EVEX one of the same name, so they have a line each.

| column | what it says | what it does not say |
|---|---|---|
| `instances` | how often compiled code of the census corpus holds the form; 0 is a form that only a test has | that a rare form is right |
| `tier` | how much of the result the theorem states (COVERAGE.md: T-exact, T-frame, T-bound); `-` where that table gives the form none | that the rule is the processor's |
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
**Not in this table yet:** a comparison with a second model of the instruction set (D692).

## The counts

6,157 lines, 2,673 of them forms that the corpus holds. 123 sets, read by 8 different processors.

| the form stands on | lines | VEX or legacy | EVEX | instances in the corpus |
|---|---:|---:|---:|---:|
| x86isa and processors | 167 | 167 | 0 | 79,422 |
| x86isa alone | 1,292 | 1,292 | 0 | 11,292,462 |
| processors alone | 4,592 | 1,519 | 3,073 | 257,438 |
| **nothing of these** | 106 | 0 | 106 | 605 |

**One of the two alone** holds 5,884 of 6,157 lines. For the processors' share that is no choice: x86isa refuses those instructions.

## Forms that nothing here holds

The model covers each. No vector runs it, and no set that a processor has read as it stands today.

- `vpcmpb` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpd` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpeqb` `m,y,k`, EVEX, 94 in the corpus
- `vpcmpeqb` `m,y,k{%k}`, EVEX, 22 in the corpus
- `vpcmpeqb` `x,x,k`, EVEX, 0 in the corpus
- `vpcmpeqb` `y,y,k`, EVEX, 17 in the corpus
- `vpcmpeqb` `z,z,k`, EVEX, 21 in the corpus
- `vpcmpeqb` `z,z,k{%k}`, EVEX, 0 in the corpus
- `vpcmpeqd` `z,z,k`, EVEX, 13 in the corpus
- `vpcmpeqq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpeqq` `z,z,k{%k}`, EVEX, 0 in the corpus
- `vpcmpequb` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpequd` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpequq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpequw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpeqw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpgtb` `x,x,k`, EVEX, 2 in the corpus
- `vpcmpgtb` `y,y,k`, EVEX, 1 in the corpus
- `vpcmpgtb` `y,y,k{%k}`, EVEX, 12 in the corpus
- `vpcmpgtb` `z,z,k`, EVEX, 2 in the corpus
- `vpcmpgtd` `m,z,k`, EVEX, 2 in the corpus
- `vpcmpgtd` `z,z,k`, EVEX, 3 in the corpus
- `vpcmpgtq` `z,z,k`, EVEX, 1 in the corpus
- `vpcmpgtw` `z,z,k`, EVEX, 33 in the corpus
- `vpcmpleb` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpled` `z,z,k`, EVEX, 2 in the corpus
- `vpcmpleq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpleub` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpleud` `z,z,k`, EVEX, 2 in the corpus
- `vpcmpleuq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpleuw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmplew` `z,z,k`, EVEX, 8 in the corpus
- `vpcmpltb` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpltb` `z,z,k{%k}`, EVEX, 0 in the corpus
- `vpcmpltd` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpltq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpltub` `m,x,k`, EVEX, 0 in the corpus
- `vpcmpltub` `x,x,k`, EVEX, 24 in the corpus
- `vpcmpltub` `y,y,k`, EVEX, 70 in the corpus
- `vpcmpltub` `z,z,k`, EVEX, 8 in the corpus
- `vpcmpltud` `x,x,k`, EVEX, 0 in the corpus
- `vpcmpltud` `y,y,k`, EVEX, 0 in the corpus
- `vpcmpltud` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpltuq` `x,x,k`, EVEX, 0 in the corpus
- `vpcmpltuq` `y,y,k`, EVEX, 0 in the corpus
- `vpcmpltuq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpltuw` `x,x,k`, EVEX, 0 in the corpus
- `vpcmpltuw` `y,y,k`, EVEX, 2 in the corpus
- `vpcmpltuw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpltw` `z,z,k`, EVEX, 4 in the corpus
- `vpcmpneqb` `z,z,k`, EVEX, 18 in the corpus
- `vpcmpneqd` `z,z,k`, EVEX, 12 in the corpus
- `vpcmpneqq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnequb` `z,z,k`, EVEX, 8 in the corpus
- `vpcmpnequd` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnequq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnequw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpneqw` `z,z,k`, EVEX, 2 in the corpus
- `vpcmpnleb` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnled` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnleq` `m,z,k`, EVEX, 0 in the corpus
- `vpcmpnleq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnleub` `z,z,k`, EVEX, 43 in the corpus
- `vpcmpnleud` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnleuq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnleuw` `y,y,k{%k}`, EVEX, 0 in the corpus
- `vpcmpnleuw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnlew` `z,z,k`, EVEX, 8 in the corpus
- `vpcmpnltb` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltd` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltub` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltud` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltuq` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltuw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpnltw` `z,z,k`, EVEX, 0 in the corpus
- `vpcmpq` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpub` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpud` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpuq` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpuw` `i,z,z,k`, EVEX, 0 in the corpus
- `vpcmpw` `i,z,z,k`, EVEX, 0 in the corpus
- `vpmovb2m` `x,k`, EVEX, 0 in the corpus
- `vpmovb2m` `y,k`, EVEX, 0 in the corpus
- `vpmovb2m` `z,k`, EVEX, 28 in the corpus
- `vpmovd2m` `x,k`, EVEX, 0 in the corpus
- `vpmovd2m` `y,k`, EVEX, 0 in the corpus
- `vpmovd2m` `z,k`, EVEX, 0 in the corpus
- `vpmovq2m` `x,k`, EVEX, 0 in the corpus
- `vpmovq2m` `y,k`, EVEX, 0 in the corpus
- `vpmovq2m` `z,k`, EVEX, 0 in the corpus
- `vpmovw2m` `x,k`, EVEX, 0 in the corpus
- `vpmovw2m` `y,k`, EVEX, 0 in the corpus
- `vpmovw2m` `z,k`, EVEX, 12 in the corpus
- `vptestmb` `z,z,k`, EVEX, 1 in the corpus
- `vptestmd` `m,z,k`, EVEX, 8 in the corpus
- `vptestmd` `z,z,k`, EVEX, 43 in the corpus
- `vptestmd` `z,z,k{%k}`, EVEX, 16 in the corpus
- `vptestmq` `z,z,k`, EVEX, 4 in the corpus
- `vptestmw` `z,z,k`, EVEX, 18 in the corpus
- `vptestnmb` `x,x,k{%k}`, EVEX, 0 in the corpus
- `vptestnmb` `z,z,k`, EVEX, 23 in the corpus
- `vptestnmd` `z,z,k`, EVEX, 18 in the corpus
- `vptestnmq` `z,z,k`, EVEX, 0 in the corpus
- `vptestnmw` `m,y,k{%k}`, EVEX, 0 in the corpus
- `vptestnmw` `z,z,k`, EVEX, 0 in the corpus

## Forms that one vendor's processors have read

None: each form that a processor has read was read by an Intel and by an AMD one.

## How often a form that stands on processors alone was asked

| rows | lines | in the corpus |
|---:|---:|---:|
| 1 | 432 | 129 |
| 2 to 5 | 2,044 | 499 |
| 6 to 20 | 1,854 | 802 |
| more | 252 | 151 |

10 lines more are held by a set whose rows are written in C.
A row asks one state. A form with few rows shares its rule with others in most cases (another length, another register): the table can not show that, and the count does not say it.

## Forms that x86isa was asked, and that were not computed a third time

- `cli` (no operand), VEX or legacy, 0 in the corpus
- `cpuid` (no operand), VEX or legacy, 146 in the corpus
- `ldmxcsr` `m`, VEX or legacy, 143 in the corpus
- `popfq` (no operand), VEX or legacy, 0 in the corpus
- `rdrandl` `r32`, VEX or legacy, 2 in the corpus
- `rdrandq` `r64`, VEX or legacy, 0 in the corpus
- `rdrandw` `r16`, VEX or legacy, 0 in the corpus
- `rdtsc` (no operand), VEX or legacy, 31 in the corpus
- `sti` (no operand), VEX or legacy, 0 in the corpus
- `stmxcsr` `m`, VEX or legacy, 169 in the corpus
- `ud1l` `m,r32`, VEX or legacy, 0 in the corpus
- `ud1l` `r32,r32`, VEX or legacy, 0 in the corpus

29 forms more have vectors of which some cases were computed a third time and some were not:

- `addq` `r64,m`, VEX or legacy, 93 cases computed, 1,914 in the corpus
- `btcl` `r32,m`, VEX or legacy, 196 cases computed, 0 in the corpus
- `btcq` `r64,m`, VEX or legacy, 138 cases computed, 0 in the corpus
- `btcw` `r16,m`, VEX or legacy, 121 cases computed, 0 in the corpus
- `btl` `r32,m`, VEX or legacy, 103 cases computed, 0 in the corpus
- `btq` `r64,m`, VEX or legacy, 211 cases computed, 0 in the corpus
- `btrl` `r32,m`, VEX or legacy, 103 cases computed, 0 in the corpus
- `btrq` `r64,m`, VEX or legacy, 302 cases computed, 0 in the corpus
- `lock btrq` `r64,m`, VEX or legacy, 71 cases computed, 0 in the corpus
- `btrw` `r16,m`, VEX or legacy, 121 cases computed, 0 in the corpus
- `btsl` `r32,m`, VEX or legacy, 103 cases computed, 0 in the corpus
- `lock btsl` `r32,m`, VEX or legacy, 49 cases computed, 0 in the corpus
- `btsq` `r64,m`, VEX or legacy, 138 cases computed, 0 in the corpus
- `lock btsq` `r64,m`, VEX or legacy, 71 cases computed, 0 in the corpus
- `btsw` `r16,m`, VEX or legacy, 214 cases computed, 0 in the corpus
- `btw` `r16,m`, VEX or legacy, 121 cases computed, 0 in the corpus
- `cmovneq` `m,r64`, VEX or legacy, 125 cases computed, 345 in the corpus
- `cmpb` `i,m`, VEX or legacy, 93 cases computed, 67,271 in the corpus
- `cmpl` `i,m`, VEX or legacy, 93 cases computed, 83,201 in the corpus
- `cmpl` `m,r32`, VEX or legacy, 93 cases computed, 9,073 in the corpus
- `leaq` `m,r64`, VEX or legacy, 1,395 cases computed, 338,490 in the corpus
- `leave` (no operand), VEX or legacy, 5 cases computed, 97 in the corpus
- `movb` `r8,m`, VEX or legacy, 93 cases computed, 67,753 in the corpus
- `movl` `m,r32`, VEX or legacy, 93 cases computed, 324,640 in the corpus
- `movq` `m,mm`, VEX or legacy, 93 cases computed, 4,945 in the corpus
- `movq` `m,r64`, VEX or legacy, 465 cases computed, 897,019 in the corpus
- `movq` `r64,m`, VEX or legacy, 279 cases computed, 419,637 in the corpus
- `subq` `m,r64`, VEX or legacy, 279 cases computed, 22,561 in the corpus
- `xchgl` `r32,m`, VEX or legacy, 186 cases computed, 578 in the corpus

## Forms whose every case stops

That it stops was computed a third time. For INT3, UD2 and a LOCK that the instruction refuses, that is the whole rule; a form that can run has had no result asked of its vectors.

- `int3` (no operand), VEX or legacy, 0 in the corpus
- `lock leaq` `m,r64`, VEX or legacy, 0 in the corpus
- `lock movq` `r64,m`, VEX or legacy, 0 in the corpus
- `lock shlq` `i,m`, VEX or legacy, 0 in the corpus
- `ud2` (no operand), VEX or legacy, 1,337 in the corpus

## Forms whose limits nobody moved

650 lines: 10 that stand on both, 534 that stand on processors alone, 106 that stand on nothing.
Their rows are written by hand in C, or by a file that has no function to move (LIMITS.tsv says which), or their vectors stand under "Forms that x86isa was asked, and that were not computed a third time", or nothing holds them. 416 of them say `mask`: how the result is merged was moved, and not how it is made. For 416 of these the same form without the mask has a line that says `rows`, so what is merged is asked there; there is no other.

## Forms with no tier in COVERAGE.md

2,326 lines, 2,259 of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier.
