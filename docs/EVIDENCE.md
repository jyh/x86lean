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

6,157 lines, 2,673 of them forms that the corpus holds. 115 sets, read by 7 different processors.

| the form stands on | lines | VEX or legacy | EVEX | instances in the corpus |
|---|---:|---:|---:|---:|
| x86isa and processors | 128 | 128 | 0 | 53,113 |
| x86isa alone | 1,331 | 1,331 | 0 | 11,318,771 |
| processors alone | 4,235 | 1,265 | 2,970 | 253,945 |
| **nothing of these** | 463 | 254 | 209 | 4,098 |

**One of the two alone** holds 5,566 of 6,157 lines. For the processors' share that is no choice: x86isa refuses those instructions.

## Forms that nothing here holds

The model covers each. No vector runs it, and no set that a processor has read as it stands today.

- `andnl` `m,r32,r32`, VEX or legacy, 0 in the corpus
- `andnl` `r32,r32,r32`, VEX or legacy, 2 in the corpus
- `andnq` `m,r64,r64`, VEX or legacy, 0 in the corpus
- `andnq` `r64,r64,r64`, VEX or legacy, 2 in the corpus
- `bextrl` `r32,m,r32`, VEX or legacy, 0 in the corpus
- `bextrl` `r32,r32,r32`, VEX or legacy, 0 in the corpus
- `bextrq` `r64,m,r64`, VEX or legacy, 0 in the corpus
- `bextrq` `r64,r64,r64`, VEX or legacy, 0 in the corpus
- `blendvps` `x,x,x`, VEX or legacy, 2 in the corpus
- `blsmskl` `m,r32`, VEX or legacy, 0 in the corpus
- `blsmskl` `r32,r32`, VEX or legacy, 40 in the corpus
- `blsmskq` `m,r64`, VEX or legacy, 0 in the corpus
- `blsmskq` `r64,r64`, VEX or legacy, 16 in the corpus
- `blsrl` `m,r32`, VEX or legacy, 0 in the corpus
- `blsrl` `r32,r32`, VEX or legacy, 4 in the corpus
- `blsrq` `m,r64`, VEX or legacy, 0 in the corpus
- `blsrq` `r64,r64`, VEX or legacy, 0 in the corpus
- `bzhil` `r32,m,r32`, VEX or legacy, 0 in the corpus
- `bzhil` `r32,r32,r32`, VEX or legacy, 33 in the corpus
- `bzhiq` `r64,m,r64`, VEX or legacy, 0 in the corpus
- `bzhiq` `r64,r64,r64`, VEX or legacy, 5 in the corpus
- `movntil` `r32,m`, VEX or legacy, 0 in the corpus
- `movntiq` `r64,m`, VEX or legacy, 0 in the corpus
- `mpsadbw` `i,x,x`, VEX or legacy, 6 in the corpus
- `mulxl` `m,r32,r32`, VEX or legacy, 0 in the corpus
- `mulxl` `r32,r32,r32`, VEX or legacy, 0 in the corpus
- `mulxq` `m,r64,r64`, VEX or legacy, 0 in the corpus
- `mulxq` `r64,r64,r64`, VEX or legacy, 0 in the corpus
- `palignr` `i,m,mm`, VEX or legacy, 7 in the corpus
- `palignr` `i,mm,mm`, VEX or legacy, 54 in the corpus
- `pblendvb` `x,x,x`, VEX or legacy, 4 in the corpus
- `pdepl` `m,r32,r32`, VEX or legacy, 0 in the corpus
- `pdepl` `r32,r32,r32`, VEX or legacy, 0 in the corpus
- `pdepq` `m,r64,r64`, VEX or legacy, 0 in the corpus
- `pdepq` `r64,r64,r64`, VEX or legacy, 0 in the corpus
- `pextl` `m,r32,r32`, VEX or legacy, 0 in the corpus
- `pextl` `r32,r32,r32`, VEX or legacy, 0 in the corpus
- `pextq` `m,r64,r64`, VEX or legacy, 0 in the corpus
- `pextq` `r64,r64,r64`, VEX or legacy, 0 in the corpus
- `phaddsw` `x,x`, VEX or legacy, 4 in the corpus
- `phminposuw` `x,x`, VEX or legacy, 4 in the corpus
- `pshufb` `m,mm`, VEX or legacy, 5 in the corpus
- `pshufb` `mm,mm`, VEX or legacy, 55 in the corpus
- `rorxl` `i,m,r32`, VEX or legacy, 0 in the corpus
- `rorxl` `i,r32,r32`, VEX or legacy, 268 in the corpus
- `rorxq` `i,m,r64`, VEX or legacy, 0 in the corpus
- `rorxq` `i,r64,r64`, VEX or legacy, 130 in the corpus
- `roundpd` `i,x,x`, VEX or legacy, 4 in the corpus
- `roundsd` `i,x,x`, VEX or legacy, 8 in the corpus
- `roundss` `i,x,x`, VEX or legacy, 8 in the corpus
- `vdivpd` `m,x,x`, EVEX, 0 in the corpus
- `vdivpd` `m,y,y`, EVEX, 0 in the corpus
- `vdivpd` `m,z,z`, EVEX, 0 in the corpus
- `vdivpd` `x,x,x`, EVEX, 0 in the corpus
- `vdivpd` `y,y,y`, EVEX, 0 in the corpus
- `vdivpd` `z,z,z`, EVEX, 0 in the corpus
- `vdivpd` `{rd-sae},z,z,z`, EVEX, 0 in the corpus
- `vdivpd` `{rd-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vdivpd` `{rn-sae},z,z,z`, EVEX, 1 in the corpus
- `vdivpd` `{rn-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vdivpd` `{rn-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vdivpd` `{ru-sae},z,z,z`, EVEX, 0 in the corpus
- `vdivpd` `{ru-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vdivpd` `{rz-sae},z,z,z`, EVEX, 0 in the corpus
- `vdivps` `m,x,x`, EVEX, 0 in the corpus
- `vdivps` `m,y,y`, EVEX, 0 in the corpus
- `vdivps` `m,z,z`, EVEX, 0 in the corpus
- `vdivps` `x,x,x`, EVEX, 0 in the corpus
- `vdivps` `y,y,y`, EVEX, 0 in the corpus
- `vdivps` `z,z,z`, EVEX, 0 in the corpus
- `vdivps` `{rd-sae},z,z,z`, EVEX, 0 in the corpus
- `vdivps` `{rd-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vdivps` `{rn-sae},z,z,z`, EVEX, 2 in the corpus
- `vdivps` `{rn-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vdivps` `{rn-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vdivps` `{ru-sae},z,z,z`, EVEX, 0 in the corpus
- `vdivps` `{rz-sae},z,z,z`, EVEX, 0 in the corpus
- `vdivps` `{rz-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vfmadd132pd` `m,x,x`, VEX or legacy, 3 in the corpus
- `vfmadd132pd` `m,y,y`, VEX or legacy, 3 in the corpus
- `vfmadd132pd` `x,x,x`, VEX or legacy, 3 in the corpus
- `vfmadd132pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmadd132ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd132ps` `m,y,y`, VEX or legacy, 26 in the corpus
- `vfmadd132ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd132ps` `y,y,y`, VEX or legacy, 1 in the corpus
- `vfmadd132sd` `m,x,x`, VEX or legacy, 93 in the corpus
- `vfmadd132sd` `x,x,x`, VEX or legacy, 214 in the corpus
- `vfmadd132ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd132ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd213pd` `m,x,x`, VEX or legacy, 6 in the corpus
- `vfmadd213pd` `m,y,y`, VEX or legacy, 141 in the corpus
- `vfmadd213pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd213pd` `y,y,y`, VEX or legacy, 113 in the corpus
- `vfmadd213ps` `m,x,x`, VEX or legacy, 1 in the corpus
- `vfmadd213ps` `m,y,y`, VEX or legacy, 109 in the corpus
- `vfmadd213ps` `x,x,x`, VEX or legacy, 4 in the corpus
- `vfmadd213ps` `y,y,y`, VEX or legacy, 64 in the corpus
- `vfmadd213sd` `m,x,x`, VEX or legacy, 375 in the corpus
- `vfmadd213sd` `x,x,x`, VEX or legacy, 1 in the corpus
- `vfmadd213ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd231pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd231pd` `m,y,y`, VEX or legacy, 7 in the corpus
- `vfmadd231pd` `x,x,x`, VEX or legacy, 4 in the corpus
- `vfmadd231pd` `y,y,y`, VEX or legacy, 9 in the corpus
- `vfmadd231ps` `m,x,x`, VEX or legacy, 4 in the corpus
- `vfmadd231ps` `m,y,y`, VEX or legacy, 36 in the corpus
- `vfmadd231ps` `x,x,x`, VEX or legacy, 11 in the corpus
- `vfmadd231ps` `y,y,y`, VEX or legacy, 33 in the corpus
- `vfmadd231sd` `m,x,x`, VEX or legacy, 30 in the corpus
- `vfmadd231sd` `x,x,x`, VEX or legacy, 37 in the corpus
- `vfmadd231ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmadd231ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub132pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub132pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub132pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub132pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub132ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub132ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub132ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub132ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub213pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub213pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub213pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub213pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub213ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub213ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub213ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub213ps` `y,y,y`, VEX or legacy, 560 in the corpus
- `vfmaddsub231pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub231pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub231pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub231pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub231ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub231ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmaddsub231ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmaddsub231ps` `y,y,y`, VEX or legacy, 2 in the corpus
- `vfmsub132pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub132pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsub132pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub132pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmsub132ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub132ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsub132ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub132ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmsub132sd` `m,x,x`, VEX or legacy, 1 in the corpus
- `vfmsub132sd` `x,x,x`, VEX or legacy, 74 in the corpus
- `vfmsub132ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub132ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213pd` `m,y,y`, VEX or legacy, 3 in the corpus
- `vfmsub213pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213pd` `y,y,y`, VEX or legacy, 15 in the corpus
- `vfmsub213ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213ps` `m,y,y`, VEX or legacy, 2 in the corpus
- `vfmsub213ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213ps` `y,y,y`, VEX or legacy, 5 in the corpus
- `vfmsub213sd` `m,x,x`, VEX or legacy, 1 in the corpus
- `vfmsub213sd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub213ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub231pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub231pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsub231pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub231pd` `y,y,y`, VEX or legacy, 2 in the corpus
- `vfmsub231ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub231ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsub231ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub231ps` `y,y,y`, VEX or legacy, 4 in the corpus
- `vfmsub231sd` `m,x,x`, VEX or legacy, 2 in the corpus
- `vfmsub231sd` `x,x,x`, VEX or legacy, 6 in the corpus
- `vfmsub231ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsub231ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd132pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd132pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd132pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd132pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd132ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd132ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd132ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd132ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd213pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd213pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd213pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd213pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd213ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd213ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd213ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd213ps` `y,y,y`, VEX or legacy, 556 in the corpus
- `vfmsubadd231pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd231pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd231pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd231pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd231ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd231ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfmsubadd231ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfmsubadd231ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmadd132pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd132pd` `m,y,y`, VEX or legacy, 5 in the corpus
- `vfnmadd132pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd132pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmadd132ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd132ps` `m,y,y`, VEX or legacy, 5 in the corpus
- `vfnmadd132ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd132ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmadd132sd` `m,x,x`, VEX or legacy, 11 in the corpus
- `vfnmadd132sd` `x,x,x`, VEX or legacy, 57 in the corpus
- `vfnmadd132ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd132ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213pd` `m,y,y`, VEX or legacy, 1 in the corpus
- `vfnmadd213pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213pd` `y,y,y`, VEX or legacy, 7 in the corpus
- `vfnmadd213ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmadd213ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213ps` `y,y,y`, VEX or legacy, 13 in the corpus
- `vfnmadd213sd` `m,x,x`, VEX or legacy, 16 in the corpus
- `vfnmadd213sd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd213ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd231pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd231pd` `m,y,y`, VEX or legacy, 8 in the corpus
- `vfnmadd231pd` `x,x,x`, VEX or legacy, 2 in the corpus
- `vfnmadd231pd` `y,y,y`, VEX or legacy, 15 in the corpus
- `vfnmadd231ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd231ps` `m,y,y`, VEX or legacy, 12 in the corpus
- `vfnmadd231ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd231ps` `y,y,y`, VEX or legacy, 15 in the corpus
- `vfnmadd231sd` `m,x,x`, VEX or legacy, 20 in the corpus
- `vfnmadd231sd` `x,x,x`, VEX or legacy, 4 in the corpus
- `vfnmadd231ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmadd231ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub132pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub132ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub132ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub132sd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132sd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub132ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub213pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub213ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub213ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub213sd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213sd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub213ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231pd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231pd` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub231pd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231pd` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub231ps` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231ps` `m,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub231ps` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231ps` `y,y,y`, VEX or legacy, 0 in the corpus
- `vfnmsub231sd` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231sd` `x,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231ss` `m,x,x`, VEX or legacy, 0 in the corpus
- `vfnmsub231ss` `x,x,x`, VEX or legacy, 0 in the corpus
- `vmpsadbw` `i,x,x,x`, VEX or legacy, 4 in the corpus
- `vmpsadbw` `i,y,y,y`, VEX or legacy, 6 in the corpus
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
- `vpcmpgtq` `y,y,y`, VEX or legacy, 8 in the corpus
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
- `vpermilpd` `i,x,x`, VEX or legacy, 2 in the corpus
- `vphaddsw` `x,x,x`, VEX or legacy, 3 in the corpus
- `vphaddsw` `y,y,y`, VEX or legacy, 3 in the corpus
- `vphminposuw` `x,x`, VEX or legacy, 7 in the corpus
- `vpmaxsb` `y,y,y`, VEX or legacy, 3 in the corpus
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
- `vrangepd` `i,m,x,x`, EVEX, 0 in the corpus
- `vrangepd` `i,m,y,y`, EVEX, 0 in the corpus
- `vrangepd` `i,m,z,z`, EVEX, 0 in the corpus
- `vrangepd` `i,x,x,x`, EVEX, 0 in the corpus
- `vrangepd` `i,y,y,y`, EVEX, 0 in the corpus
- `vrangepd` `i,z,z,z`, EVEX, 0 in the corpus
- `vrangepd` `i,{sae},z,z,z`, EVEX, 0 in the corpus
- `vrangepd` `i,{sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vrangepd` `i,{sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vrangeps` `i,m,x,x`, EVEX, 0 in the corpus
- `vrangeps` `i,m,y,y`, EVEX, 0 in the corpus
- `vrangeps` `i,m,z,z`, EVEX, 0 in the corpus
- `vrangeps` `i,x,x,x`, EVEX, 0 in the corpus
- `vrangeps` `i,y,y,y`, EVEX, 0 in the corpus
- `vrangeps` `i,z,z,z`, EVEX, 0 in the corpus
- `vrangeps` `i,{sae},z,z,z`, EVEX, 1 in the corpus
- `vrangeps` `i,{sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vrangeps` `i,{sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vreducepd` `i,m,x`, EVEX, 0 in the corpus
- `vreducepd` `i,m,y`, EVEX, 0 in the corpus
- `vreducepd` `i,m,z`, EVEX, 0 in the corpus
- `vreducepd` `i,x,x`, EVEX, 0 in the corpus
- `vreducepd` `i,y,y`, EVEX, 0 in the corpus
- `vreducepd` `i,z,z`, EVEX, 0 in the corpus
- `vreducepd` `i,{sae},z,z`, EVEX, 2 in the corpus
- `vreducepd` `i,{sae},z,z{%k}`, EVEX, 0 in the corpus
- `vreducepd` `i,{sae},z,z{%k}{z}`, EVEX, 0 in the corpus
- `vreduceps` `i,m,x`, EVEX, 0 in the corpus
- `vreduceps` `i,m,y`, EVEX, 0 in the corpus
- `vreduceps` `i,m,z`, EVEX, 0 in the corpus
- `vreduceps` `i,x,x`, EVEX, 0 in the corpus
- `vreduceps` `i,y,y`, EVEX, 0 in the corpus
- `vreduceps` `i,{sae},z,z`, EVEX, 2 in the corpus
- `vreduceps` `i,{sae},z,z{%k}`, EVEX, 0 in the corpus
- `vreduceps` `i,{sae},z,z{%k}{z}`, EVEX, 0 in the corpus
- `vrndscalepd` `i,{sae},z,z`, EVEX, 5 in the corpus
- `vrndscalepd` `i,{sae},z,z{%k}`, EVEX, 0 in the corpus
- `vrndscalepd` `i,{sae},z,z{%k}{z}`, EVEX, 0 in the corpus
- `vrndscaleps` `i,m,x`, EVEX, 0 in the corpus
- `vrndscaleps` `i,m,y`, EVEX, 0 in the corpus
- `vrndscaleps` `i,m,z`, EVEX, 0 in the corpus
- `vrndscaleps` `i,x,x`, EVEX, 0 in the corpus
- `vrndscaleps` `i,y,y`, EVEX, 0 in the corpus
- `vrndscaleps` `i,z,z`, EVEX, 0 in the corpus
- `vrndscaleps` `i,{sae},z,z`, EVEX, 2 in the corpus
- `vrndscaleps` `i,{sae},z,z{%k}`, EVEX, 0 in the corpus
- `vrndscaleps` `i,{sae},z,z{%k}{z}`, EVEX, 0 in the corpus
- `vroundpd` `i,y,y`, VEX or legacy, 10 in the corpus
- `vroundps` `i,y,y`, VEX or legacy, 1 in the corpus
- `vroundsd` `i,x,x,x`, VEX or legacy, 4 in the corpus
- `vroundss` `i,x,x,x`, VEX or legacy, 2 in the corpus
- `vscalefpd` `m,x,x`, EVEX, 0 in the corpus
- `vscalefpd` `m,y,y`, EVEX, 0 in the corpus
- `vscalefpd` `m,z,z`, EVEX, 0 in the corpus
- `vscalefpd` `x,x,x`, EVEX, 0 in the corpus
- `vscalefpd` `y,y,y`, EVEX, 0 in the corpus
- `vscalefpd` `z,z,z`, EVEX, 0 in the corpus
- `vscalefpd` `{rd-sae},z,z,z`, EVEX, 0 in the corpus
- `vscalefpd` `{rd-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vscalefpd` `{rn-sae},z,z,z`, EVEX, 6 in the corpus
- `vscalefpd` `{rn-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vscalefpd` `{rn-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vscalefpd` `{ru-sae},z,z,z`, EVEX, 0 in the corpus
- `vscalefpd` `{ru-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vscalefpd` `{rz-sae},z,z,z`, EVEX, 0 in the corpus
- `vscalefps` `m,x,x`, EVEX, 0 in the corpus
- `vscalefps` `m,y,y`, EVEX, 0 in the corpus
- `vscalefps` `m,z,z`, EVEX, 0 in the corpus
- `vscalefps` `x,x,x`, EVEX, 0 in the corpus
- `vscalefps` `y,y,y`, EVEX, 0 in the corpus
- `vscalefps` `z,z,z`, EVEX, 0 in the corpus
- `vscalefps` `{rd-sae},z,z,z`, EVEX, 0 in the corpus
- `vscalefps` `{rn-sae},z,z,z`, EVEX, 5 in the corpus
- `vscalefps` `{rn-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vscalefps` `{rn-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vscalefps` `{ru-sae},z,z,z`, EVEX, 0 in the corpus
- `vscalefps` `{ru-sae},z,z,z{%k}`, EVEX, 0 in the corpus
- `vscalefps` `{rz-sae},z,z,z`, EVEX, 0 in the corpus
- `vscalefps` `{rz-sae},z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `xlatb` (no operand), VEX or legacy, 1 in the corpus

## Forms that one vendor's processors have read

None: each form that a processor has read was read by an Intel and by an AMD one.

## How often a form that stands on processors alone was asked

| rows | lines | in the corpus |
|---:|---:|---:|
| 1 | 439 | 130 |
| 2 to 5 | 1,975 | 498 |
| 6 to 20 | 1,610 | 733 |
| more | 202 | 124 |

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

25 forms more have vectors of which some cases were computed a third time and some were not:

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
- `cmpb` `i,m`, VEX or legacy, 93 cases computed, 67,271 in the corpus
- `cmpl` `i,m`, VEX or legacy, 93 cases computed, 83,201 in the corpus
- `cmpl` `m,r32`, VEX or legacy, 93 cases computed, 9,073 in the corpus
- `leaq` `m,r64`, VEX or legacy, 1,395 cases computed, 338,490 in the corpus
- `leave` (no operand), VEX or legacy, 5 cases computed, 97 in the corpus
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
- `sqrtps` `m,x`, VEX or legacy, 0 in the corpus
- `ud2` (no operand), VEX or legacy, 1,337 in the corpus

## Forms whose limits nobody moved

1,006 lines: 10 that stand on both, 3 that stand on x86isa alone, 530 that stand on processors alone, 463 that stand on nothing.
Their rows are written by hand in C, or by a file that has no function to move (LIMITS.tsv says which), or their vectors stand under "Forms that x86isa was asked, and that were not computed a third time", or nothing holds them. 416 of them say `mask`: how the result is merged was moved, and not how it is made. For 416 of these the same form without the mask has a line that says `rows`, so what is merged is asked there; there is no other.

## Forms with no tier in COVERAGE.md

2,326 lines, 2,259 of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier.
