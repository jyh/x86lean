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
| `rows` | how many rows of those sets run this form: one state and the wanted result each; `+` where a set beside them keeps its rows in C, uncounted | that the rows differ in what matters |
| `vendors` | who made the processors that read them (READINGS.tsv has the processor, the run and the date) | what another processor does |

A set is said for a form if one of its functions runs it.
**Not in this table yet:** the third computation of the differential's cases, the limits of the rules that were moved to see a row fail, and a comparison with a second
model of the instruction set.

## The counts

6,157 lines, 2,673 of them forms that the corpus holds. 121 sets, read by 5 different processors.

| the form stands on | lines | VEX or legacy | EVEX | instances in the corpus |
|---|---:|---:|---:|---:|
| x86isa and processors | 183 | 183 | 0 | 293,128 |
| x86isa alone | 1,276 | 1,276 | 0 | 11,078,756 |
| processors alone | 4,684 | 1,505 | 3,179 | 254,784 |
| **nothing of these** | 14 | 14 | 0 | 3,259 |

**One of the two alone** holds 5,960 of 6,157 lines. For the processors' share that is no choice: x86isa refuses those instructions.

## Forms that nothing here holds

The model covers each. No vector runs it, and no set that a processor has read as it stands today.

- `vpshufb` `m,y,y`, VEX or legacy, 273 in the corpus
- `vpshufb` `y,y,y`, VEX or legacy, 1,460 in the corpus
- `vpshufd` `i,m,x`, VEX or legacy, 5 in the corpus
- `vpshufd` `i,m,y`, VEX or legacy, 7 in the corpus
- `vpshufd` `i,x,x`, VEX or legacy, 456 in the corpus
- `vpshufd` `i,y,y`, VEX or legacy, 470 in the corpus
- `vpshufhw` `i,m,x`, VEX or legacy, 0 in the corpus
- `vpshufhw` `i,m,y`, VEX or legacy, 0 in the corpus
- `vpshufhw` `i,x,x`, VEX or legacy, 55 in the corpus
- `vpshufhw` `i,y,y`, VEX or legacy, 35 in the corpus
- `vpshuflw` `i,m,x`, VEX or legacy, 1 in the corpus
- `vpshuflw` `i,m,y`, VEX or legacy, 0 in the corpus
- `vpshuflw` `i,x,x`, VEX or legacy, 446 in the corpus
- `vpshuflw` `i,y,y`, VEX or legacy, 51 in the corpus

## Forms that one vendor's processors have read

None: each form that a processor has read was read by an Intel and by an AMD one.

## How often a form that stands on processors alone was asked

| rows | lines | in the corpus |
|---:|---:|---:|
| 1 | 397 | 85 |
| 2 to 5 | 2,149 | 557 |
| 6 to 20 | 1,867 | 808 |
| more | 252 | 154 |

19 lines more are held by a set whose rows are written in C.
A row asks one state. A form with few rows shares its rule with others in most cases (another length, another register): the table can not show that, and the count does not say it.

## Forms with no tier in COVERAGE.md

2,326 lines, 2,259 of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier.
