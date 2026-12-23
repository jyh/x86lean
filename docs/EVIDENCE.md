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

- `vpshufb` `m,y,y`, VEX or legacy: Intel
- `vpshufb` `y,y,y`, VEX or legacy: Intel
- `vpshufd` `i,m,x`, VEX or legacy: Intel
- `vpshufd` `i,m,y`, VEX or legacy: Intel
- `vpshufd` `i,x,x`, VEX or legacy: Intel
- `vpshufd` `i,y,y`, VEX or legacy: Intel
- `vpshufhw` `i,m,x`, VEX or legacy: Intel
- `vpshufhw` `i,m,y`, VEX or legacy: Intel
- `vpshufhw` `i,x,x`, VEX or legacy: Intel
- `vpshufhw` `i,y,y`, VEX or legacy: Intel
- `vpshuflw` `i,m,x`, VEX or legacy: Intel
- `vpshuflw` `i,m,y`, VEX or legacy: Intel
- `vpshuflw` `i,x,x`, VEX or legacy: Intel
- `vpshuflw` `i,y,y`, VEX or legacy: Intel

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
