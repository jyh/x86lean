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
| | a set with a `*` read a part of the rule alone: `align*`, whether the instruction stops at an address that is not aligned; `mmx87*`, the x87 tag word and TOP (for EMMS that is all of it) | the result |
| `rows` | how many rows of those sets run this form: one state and the wanted result each; `+` where a set beside them keeps its rows in C, uncounted | that the rows differ in what matters |
| `vendors` | who made the processors that read them (READINGS.tsv has the processor, the run and the date) | what another processor does |

| `third` | the cases of those vectors whose result was computed a third time, by rules written from the manual (THIRD.tsv, D674 and D675); the model's record and x86isa's both agreed with it, or x86isa was computed to differ | that the manual was read by another person |
| `limits` | where each limit of the rule (a last count, a bound, a tie) was moved by a step to see whether a test fails: `cases`, the rules of the third computation over the vectors' cases (D681, D683); `rows`, the rules that make the set's rows, over the rows (LIMITS.tsv names the notes) | that a test saw every move: the others were read by a person, and a second reader found gaps among them (D689) |

A set is said for a form if one of its rows runs it, on a processor that read every row of the set. 56 functions more hold bytes that are no instruction, which each processor refused; they are no form and have no line.
**Not in this table yet:** a comparison with a second model of the instruction set (D692).

## The counts

6,157 lines, 2,673 of them forms that the corpus holds. 122 sets, read by 6 different processors.

| the form stands on | lines | VEX or legacy | EVEX | instances in the corpus |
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

- `vextractf32x4` `i,y,m`, EVEX: AMD
- `vextractf32x4` `i,z,m`, EVEX: AMD
- `vextractf32x4` `i,z,x`, EVEX: AMD
- `vextractf32x8` `i,z,m`, EVEX: AMD
- `vextractf64x2` `i,y,m`, EVEX: AMD
- `vextractf64x2` `i,z,m`, EVEX: AMD
- `vextractf64x2` `i,z,x`, EVEX: AMD
- `vextractf64x4` `i,z,m`, EVEX: AMD
- `vextracti32x8` `i,z,m`, EVEX: AMD
- `vextracti64x2` `i,y,m`, EVEX: AMD
- `vextracti64x2` `i,z,m`, EVEX: AMD
- `vextracti64x2` `i,z,x`, EVEX: AMD
- `vextracti64x4` `i,z,m`, EVEX: AMD
- `vinsertf32x4` `i,m,y,y`, EVEX: AMD
- `vinsertf32x4` `i,m,z,z`, EVEX: AMD
- `vinsertf32x8` `i,m,z,z`, EVEX: AMD
- `vinsertf64x2` `i,m,y,y`, EVEX: AMD
- `vinsertf64x2` `i,m,z,z`, EVEX: AMD
- `vinsertf64x4` `i,m,z,z`, EVEX: AMD
- `vinserti32x8` `i,m,z,z`, EVEX: AMD
- `vinserti64x2` `i,m,y,y`, EVEX: AMD
- `vinserti64x4` `i,m,z,z`, EVEX: AMD
- `vmovddup` `m,x`, EVEX: AMD
- `vmovddup` `y,y`, EVEX: AMD
- `vmovshdup` `m,x`, EVEX: AMD
- `vmovshdup` `m,y`, EVEX: AMD
- `vmovshdup` `m,z`, EVEX: AMD
- `vmovshdup` `y,y`, EVEX: AMD
- `vmovsldup` `m,x`, EVEX: AMD
- `vmovsldup` `m,y`, EVEX: AMD
- `vmovsldup` `m,z`, EVEX: AMD
- `vmovsldup` `y,y`, EVEX: AMD
- `vpabsb` `m,x`, EVEX: AMD
- `vpabsb` `m,y`, EVEX: AMD
- `vpabsb` `m,z`, EVEX: AMD
- `vpabsb` `y,y`, EVEX: AMD
- `vpabsd` `m,x`, EVEX: AMD
- `vpabsd` `m,y`, EVEX: AMD
- `vpabsd` `m,z`, EVEX: AMD
- `vpabsd` `y,y`, EVEX: AMD
- `vpabsw` `m,x`, EVEX: AMD
- `vpabsw` `m,y`, EVEX: AMD
- `vpabsw` `m,z`, EVEX: AMD
- `vpabsw` `y,y`, EVEX: AMD
- `vpalignr` `i,m,x,x`, EVEX: AMD
- `vpalignr` `i,m,y,y`, EVEX: AMD
- `vpalignr` `i,m,z,z`, EVEX: AMD
- `vpclmulqdq` `i,m,x,x`, EVEX: AMD
- `vpclmulqdq` `i,m,y,y`, EVEX: AMD
- `vpclmulqdq` `i,m,z,z`, EVEX: AMD
- `vpclmulqdq` `i,x,x,x`, EVEX: AMD
- `vpclmulqdq` `i,y,y,y`, EVEX: AMD
- `vpclmulqdq` `i,z,z,z`, EVEX: AMD
- `vpcmpb` `i,z,z,k`, EVEX: AMD
- `vpcmpd` `i,z,z,k`, EVEX: AMD
- `vpcmpeqb` `m,y,k`, EVEX: AMD
- `vpcmpeqb` `m,y,k{%k}`, EVEX: AMD
- `vpcmpeqb` `x,x,k`, EVEX: AMD
- `vpcmpeqb` `y,y,k`, EVEX: AMD
- `vpcmpeqb` `z,z,k`, EVEX: AMD
- `vpcmpeqb` `z,z,k{%k}`, EVEX: AMD
- `vpcmpeqd` `z,z,k`, EVEX: AMD
- `vpcmpeqq` `z,z,k`, EVEX: AMD
- `vpcmpeqq` `z,z,k{%k}`, EVEX: AMD
- `vpcmpequb` `z,z,k`, EVEX: AMD
- `vpcmpequd` `z,z,k`, EVEX: AMD
- `vpcmpequq` `z,z,k`, EVEX: AMD
- `vpcmpequw` `z,z,k`, EVEX: AMD
- `vpcmpeqw` `z,z,k`, EVEX: AMD
- `vpcmpgtb` `x,x,k`, EVEX: AMD
- `vpcmpgtb` `y,y,k`, EVEX: AMD
- `vpcmpgtb` `y,y,k{%k}`, EVEX: AMD
- `vpcmpgtb` `z,z,k`, EVEX: AMD
- `vpcmpgtd` `m,z,k`, EVEX: AMD
- `vpcmpgtd` `z,z,k`, EVEX: AMD
- `vpcmpgtq` `z,z,k`, EVEX: AMD
- `vpcmpgtw` `z,z,k`, EVEX: AMD
- `vpcmpleb` `z,z,k`, EVEX: AMD
- `vpcmpled` `z,z,k`, EVEX: AMD
- `vpcmpleq` `z,z,k`, EVEX: AMD
- `vpcmpleub` `z,z,k`, EVEX: AMD
- `vpcmpleud` `z,z,k`, EVEX: AMD
- `vpcmpleuq` `z,z,k`, EVEX: AMD
- `vpcmpleuw` `z,z,k`, EVEX: AMD
- `vpcmplew` `z,z,k`, EVEX: AMD
- `vpcmpltb` `z,z,k`, EVEX: AMD
- `vpcmpltb` `z,z,k{%k}`, EVEX: AMD
- `vpcmpltd` `z,z,k`, EVEX: AMD
- `vpcmpltq` `z,z,k`, EVEX: AMD
- `vpcmpltub` `m,x,k`, EVEX: AMD
- `vpcmpltub` `x,x,k`, EVEX: AMD
- `vpcmpltub` `y,y,k`, EVEX: AMD
- `vpcmpltub` `z,z,k`, EVEX: AMD
- `vpcmpltud` `x,x,k`, EVEX: AMD
- `vpcmpltud` `y,y,k`, EVEX: AMD
- `vpcmpltud` `z,z,k`, EVEX: AMD
- `vpcmpltuq` `x,x,k`, EVEX: AMD
- `vpcmpltuq` `y,y,k`, EVEX: AMD
- `vpcmpltuq` `z,z,k`, EVEX: AMD
- `vpcmpltuw` `x,x,k`, EVEX: AMD
- `vpcmpltuw` `y,y,k`, EVEX: AMD
- `vpcmpltuw` `z,z,k`, EVEX: AMD
- `vpcmpltw` `z,z,k`, EVEX: AMD
- `vpcmpneqb` `z,z,k`, EVEX: AMD
- `vpcmpneqd` `z,z,k`, EVEX: AMD
- `vpcmpneqq` `z,z,k`, EVEX: AMD
- `vpcmpnequb` `z,z,k`, EVEX: AMD
- `vpcmpnequd` `z,z,k`, EVEX: AMD
- `vpcmpnequq` `z,z,k`, EVEX: AMD
- `vpcmpnequw` `z,z,k`, EVEX: AMD
- `vpcmpneqw` `z,z,k`, EVEX: AMD
- `vpcmpnleb` `z,z,k`, EVEX: AMD
- `vpcmpnled` `z,z,k`, EVEX: AMD
- `vpcmpnleq` `m,z,k`, EVEX: AMD
- `vpcmpnleq` `z,z,k`, EVEX: AMD
- `vpcmpnleub` `z,z,k`, EVEX: AMD
- `vpcmpnleud` `z,z,k`, EVEX: AMD
- `vpcmpnleuq` `z,z,k`, EVEX: AMD
- `vpcmpnleuw` `y,y,k{%k}`, EVEX: AMD
- `vpcmpnleuw` `z,z,k`, EVEX: AMD
- `vpcmpnlew` `z,z,k`, EVEX: AMD
- `vpcmpnltb` `z,z,k`, EVEX: AMD
- `vpcmpnltd` `z,z,k`, EVEX: AMD
- `vpcmpnltq` `z,z,k`, EVEX: AMD
- `vpcmpnltub` `z,z,k`, EVEX: AMD
- `vpcmpnltud` `z,z,k`, EVEX: AMD
- `vpcmpnltuq` `z,z,k`, EVEX: AMD
- `vpcmpnltuw` `z,z,k`, EVEX: AMD
- `vpcmpnltw` `z,z,k`, EVEX: AMD
- `vpcmpq` `i,z,z,k`, EVEX: AMD
- `vpcmpub` `i,z,z,k`, EVEX: AMD
- `vpcmpud` `i,z,z,k`, EVEX: AMD
- `vpcmpuq` `i,z,z,k`, EVEX: AMD
- `vpcmpuw` `i,z,z,k`, EVEX: AMD
- `vpcmpw` `i,z,z,k`, EVEX: AMD
- `vpmovb2m` `x,k`, EVEX: AMD
- `vpmovb2m` `y,k`, EVEX: AMD
- `vpmovb2m` `z,k`, EVEX: AMD
- `vpmovd2m` `x,k`, EVEX: AMD
- `vpmovd2m` `y,k`, EVEX: AMD
- `vpmovd2m` `z,k`, EVEX: AMD
- `vpmovq2m` `x,k`, EVEX: AMD
- `vpmovq2m` `y,k`, EVEX: AMD
- `vpmovq2m` `z,k`, EVEX: AMD
- `vpmovw2m` `x,k`, EVEX: AMD
- `vpmovw2m` `y,k`, EVEX: AMD
- `vpmovw2m` `z,k`, EVEX: AMD
- `vpshufb` `m,y,y`, VEX or legacy: Intel
- `vpshufb` `y,y,y`, VEX or legacy: Intel
- `vpshufd` `i,m,x`, VEX or legacy: Intel
- `vpshufd` `i,m,x`, EVEX: AMD
- `vpshufd` `i,m,y`, VEX or legacy: Intel
- `vpshufd` `i,m,y`, EVEX: AMD
- `vpshufd` `i,m,z`, EVEX: AMD
- `vpshufd` `i,x,x`, VEX or legacy: Intel
- `vpshufd` `i,y,y`, VEX or legacy: Intel
- `vpshufhw` `i,m,x`, VEX or legacy: Intel
- `vpshufhw` `i,m,x`, EVEX: AMD
- `vpshufhw` `i,m,y`, VEX or legacy: Intel
- `vpshufhw` `i,m,y`, EVEX: AMD
- `vpshufhw` `i,m,z`, EVEX: AMD
- `vpshufhw` `i,x,x`, VEX or legacy: Intel
- `vpshufhw` `i,y,y`, VEX or legacy: Intel
- `vpshufhw` `i,y,y`, EVEX: AMD
- `vpshuflw` `i,m,x`, VEX or legacy: Intel
- `vpshuflw` `i,m,x`, EVEX: AMD
- `vpshuflw` `i,m,y`, VEX or legacy: Intel
- `vpshuflw` `i,m,y`, EVEX: AMD
- `vpshuflw` `i,m,z`, EVEX: AMD
- `vpshuflw` `i,x,x`, VEX or legacy: Intel
- `vpshuflw` `i,y,y`, VEX or legacy: Intel
- `vpshuflw` `i,y,y`, EVEX: AMD
- `vptestmb` `z,z,k`, EVEX: AMD
- `vptestmd` `m,z,k`, EVEX: AMD
- `vptestmd` `z,z,k`, EVEX: AMD
- `vptestmd` `z,z,k{%k}`, EVEX: AMD
- `vptestmq` `z,z,k`, EVEX: AMD
- `vptestmw` `z,z,k`, EVEX: AMD
- `vptestnmb` `x,x,k{%k}`, EVEX: AMD
- `vptestnmb` `z,z,k`, EVEX: AMD
- `vptestnmd` `z,z,k`, EVEX: AMD
- `vptestnmq` `z,z,k`, EVEX: AMD
- `vptestnmw` `m,y,k{%k}`, EVEX: AMD
- `vptestnmw` `z,z,k`, EVEX: AMD
- `vshuff32x4` `i,m,y,y`, EVEX: AMD
- `vshuff32x4` `i,m,z,z`, EVEX: AMD
- `vshuff64x2` `i,m,y,y`, EVEX: AMD
- `vshuff64x2` `i,m,z,z`, EVEX: AMD
- `vshufi32x4` `i,m,y,y`, EVEX: AMD
- `vshufi32x4` `i,m,z,z`, EVEX: AMD
- `vshufi64x2` `i,m,y,y`, EVEX: AMD
- `vshufi64x2` `i,m,z,z`, EVEX: AMD
- `vshufpd` `i,m,x,x`, EVEX: AMD
- `vshufpd` `i,m,y,y`, EVEX: AMD
- `vshufpd` `i,m,z,z`, EVEX: AMD
- `vshufpd` `i,y,y,y`, EVEX: AMD
- `vshufps` `i,m,x,x`, EVEX: AMD
- `vshufps` `i,m,y,y`, EVEX: AMD
- `vshufps` `i,m,z,z`, EVEX: AMD
- `vshufps` `i,y,y,y`, EVEX: AMD

## How often a form that stands on processors alone was asked

| rows | lines | in the corpus |
|---:|---:|---:|
| 1 | 361 | 74 |
| 2 to 5 | 2,177 | 568 |
| 6 to 20 | 1,895 | 822 |
| more | 256 | 155 |

9 lines more are held by a set whose rows are written in C.
A row asks one state. A form with few rows shares its rule with others in most cases (another length, another register): the table can not show that, and the count does not say it.

## Forms that x86isa was asked, and that were not computed a third time

- `cli` (no operand), VEX or legacy, 0 in the corpus
- `cmovneq` `m,r64`, VEX or legacy, 345 in the corpus
- `cpuid` (no operand), VEX or legacy, 146 in the corpus
- `ldmxcsr` `m`, VEX or legacy, 143 in the corpus
- `movb` `r8,m`, VEX or legacy, 67,753 in the corpus
- `movl` `m,r32`, VEX or legacy, 324,640 in the corpus
- `popfq` (no operand), VEX or legacy, 0 in the corpus
- `rdrandl` `r32`, VEX or legacy, 2 in the corpus
- `rdrandq` `r64`, VEX or legacy, 0 in the corpus
- `rdrandw` `r16`, VEX or legacy, 0 in the corpus
- `rdtsc` (no operand), VEX or legacy, 31 in the corpus
- `sti` (no operand), VEX or legacy, 0 in the corpus
- `stmxcsr` `m`, VEX or legacy, 169 in the corpus
- `ud1l` `m,r32`, VEX or legacy, 0 in the corpus
- `ud1l` `r32,r32`, VEX or legacy, 0 in the corpus

## Forms whose limits nobody moved

131 lines: 10 that stand on both, 3 that stand on x86isa alone, 118 that stand on processors alone.
Their rows are written by hand in C, or by a file that has no function to move (LIMITS.tsv says which), or their vectors are of the section above, or nothing holds them.

## Forms with no tier in COVERAGE.md

2,326 lines, 2,259 of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier.
