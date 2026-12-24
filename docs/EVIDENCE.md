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

6,157 lines, 2,673 of them forms that the corpus holds. 114 sets, read by 8 different processors.

| the form stands on | lines | VEX or legacy | EVEX | instances in the corpus |
|---|---:|---:|---:|---:|
| x86isa and processors | 167 | 167 | 0 | 79,422 |
| x86isa alone | 1,292 | 1,292 | 0 | 11,292,462 |
| processors alone | 4,333 | 1,493 | 2,840 | 255,263 |
| **nothing of these** | 365 | 26 | 339 | 2,780 |

**One of the two alone** holds 5,625 of 6,157 lines. For the processors' share that is no choice: x86isa refuses those instructions.

## Forms that nothing here holds

The model covers each. No vector runs it, and no set that a processor has read as it stands today.

- `blendvps` `x,x,x`, VEX or legacy, 2 in the corpus
- `mpsadbw` `i,x,x`, VEX or legacy, 6 in the corpus
- `pblendvb` `x,x,x`, VEX or legacy, 4 in the corpus
- `pcmpestri` `i,m,x`, VEX or legacy, 6 in the corpus
- `pcmpestri` `i,x,x`, VEX or legacy, 0 in the corpus
- `pcmpistri` `i,m,x`, VEX or legacy, 69 in the corpus
- `pcmpistri` `i,x,x`, VEX or legacy, 135 in the corpus
- `pcmpistrm` `i,x,x`, VEX or legacy, 2 in the corpus
- `phaddsw` `x,x`, VEX or legacy, 4 in the corpus
- `phminposuw` `x,x`, VEX or legacy, 4 in the corpus
- `roundpd` `i,x,x`, VEX or legacy, 4 in the corpus
- `roundsd` `i,x,x`, VEX or legacy, 8 in the corpus
- `roundss` `i,x,x`, VEX or legacy, 8 in the corpus
- `vblendmpd` `m,z,z{%k}`, EVEX, 2 in the corpus
- `vblendmpd` `z,z,z`, EVEX, 0 in the corpus
- `vblendmpd` `z,z,z{%k}`, EVEX, 6 in the corpus
- `vblendmpd` `z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vblendmps` `m,z,z{%k}`, EVEX, 2 in the corpus
- `vblendmps` `y,y,y{%k}`, EVEX, 0 in the corpus
- `vblendmps` `z,z,z`, EVEX, 0 in the corpus
- `vblendmps` `z,z,z{%k}`, EVEX, 6 in the corpus
- `vblendmps` `z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vcvtps2pd` `{sae},y,z`, EVEX, 2 in the corpus
- `vcvttpd2dq` `{sae},z,y`, EVEX, 0 in the corpus
- `vcvttps2dq` `{sae},z,z`, EVEX, 0 in the corpus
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
- `vgetexppd` `m,x`, EVEX, 0 in the corpus
- `vgetexppd` `m,y`, EVEX, 0 in the corpus
- `vgetexppd` `m,z`, EVEX, 0 in the corpus
- `vgetexppd` `x,x`, EVEX, 0 in the corpus
- `vgetexppd` `y,y`, EVEX, 0 in the corpus
- `vgetexppd` `z,z`, EVEX, 0 in the corpus
- `vgetexppd` `{sae},z,z`, EVEX, 12 in the corpus
- `vgetexpps` `m,x`, EVEX, 0 in the corpus
- `vgetexpps` `m,y`, EVEX, 0 in the corpus
- `vgetexpps` `m,z`, EVEX, 0 in the corpus
- `vgetexpps` `x,x`, EVEX, 0 in the corpus
- `vgetexpps` `y,y`, EVEX, 0 in the corpus
- `vgetexpps` `z,z`, EVEX, 0 in the corpus
- `vgetexpps` `{sae},z,z`, EVEX, 13 in the corpus
- `vgetmantpd` `i,m,x`, EVEX, 0 in the corpus
- `vgetmantpd` `i,m,y`, EVEX, 0 in the corpus
- `vgetmantpd` `i,m,z`, EVEX, 0 in the corpus
- `vgetmantpd` `i,x,x`, EVEX, 0 in the corpus
- `vgetmantpd` `i,y,y`, EVEX, 0 in the corpus
- `vgetmantpd` `i,z,z`, EVEX, 0 in the corpus
- `vgetmantpd` `i,{sae},z,z`, EVEX, 6 in the corpus
- `vgetmantps` `i,m,x`, EVEX, 0 in the corpus
- `vgetmantps` `i,m,y`, EVEX, 0 in the corpus
- `vgetmantps` `i,m,z`, EVEX, 0 in the corpus
- `vgetmantps` `i,x,x`, EVEX, 0 in the corpus
- `vgetmantps` `i,y,y`, EVEX, 0 in the corpus
- `vgetmantps` `i,z,z`, EVEX, 0 in the corpus
- `vgetmantps` `i,{sae},z,z`, EVEX, 5 in the corpus
- `vmaxpd` `m,x,x`, EVEX, 0 in the corpus
- `vmaxpd` `m,y,y`, EVEX, 0 in the corpus
- `vmaxpd` `m,z,z`, EVEX, 0 in the corpus
- `vmaxpd` `x,x,x`, EVEX, 0 in the corpus
- `vmaxpd` `y,y,y`, EVEX, 0 in the corpus
- `vmaxpd` `z,z,z`, EVEX, 0 in the corpus
- `vmaxpd` `{sae},z,z,z`, EVEX, 5 in the corpus
- `vmaxps` `m,x,x`, EVEX, 0 in the corpus
- `vmaxps` `m,y,y`, EVEX, 0 in the corpus
- `vmaxps` `m,z,z`, EVEX, 0 in the corpus
- `vmaxps` `x,x,x`, EVEX, 0 in the corpus
- `vmaxps` `y,y,y`, EVEX, 0 in the corpus
- `vmaxps` `z,z,z`, EVEX, 0 in the corpus
- `vmaxps` `{sae},z,z,z`, EVEX, 4 in the corpus
- `vminpd` `m,x,x`, EVEX, 0 in the corpus
- `vminpd` `m,y,y`, EVEX, 0 in the corpus
- `vminpd` `m,z,z`, EVEX, 0 in the corpus
- `vminpd` `x,x,x`, EVEX, 0 in the corpus
- `vminpd` `y,y,y`, EVEX, 0 in the corpus
- `vminpd` `z,z,z`, EVEX, 0 in the corpus
- `vminpd` `{sae},z,z,z`, EVEX, 7 in the corpus
- `vminps` `m,x,x`, EVEX, 0 in the corpus
- `vminps` `m,y,y`, EVEX, 0 in the corpus
- `vminps` `m,z,z`, EVEX, 0 in the corpus
- `vminps` `x,x,x`, EVEX, 0 in the corpus
- `vminps` `y,y,y`, EVEX, 0 in the corpus
- `vminps` `z,z,z`, EVEX, 0 in the corpus
- `vminps` `{sae},z,z,z`, EVEX, 5 in the corpus
- `vmpsadbw` `i,x,x,x`, VEX or legacy, 4 in the corpus
- `vmpsadbw` `i,y,y,y`, VEX or legacy, 6 in the corpus
- `vpblendmb` `m,z,z{%k}`, EVEX, 0 in the corpus
- `vpblendmb` `x,x,x{%k}`, EVEX, 0 in the corpus
- `vpblendmb` `y,y,y{%k}`, EVEX, 1 in the corpus
- `vpblendmb` `z,z,z`, EVEX, 0 in the corpus
- `vpblendmb` `z,z,z{%k}`, EVEX, 59 in the corpus
- `vpblendmb` `z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vpblendmd` `m,z,z{%k}`, EVEX, 0 in the corpus
- `vpblendmd` `y,y,y{%k}`, EVEX, 0 in the corpus
- `vpblendmd` `z,z,z`, EVEX, 0 in the corpus
- `vpblendmd` `z,z,z{%k}`, EVEX, 6 in the corpus
- `vpblendmd` `z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vpblendmq` `m,z,z{%k}`, EVEX, 0 in the corpus
- `vpblendmq` `z,z,z`, EVEX, 0 in the corpus
- `vpblendmq` `z,z,z{%k}`, EVEX, 0 in the corpus
- `vpblendmq` `z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vpblendmw` `m,z,z{%k}`, EVEX, 0 in the corpus
- `vpblendmw` `x,x,x{%k}`, EVEX, 0 in the corpus
- `vpblendmw` `y,y,y{%k}`, EVEX, 0 in the corpus
- `vpblendmw` `z,z,z`, EVEX, 0 in the corpus
- `vpblendmw` `z,z,z{%k}`, EVEX, 35 in the corpus
- `vpblendmw` `z,z,z{%k}{z}`, EVEX, 0 in the corpus
- `vpbroadcastmb2q` `k,x`, EVEX, 0 in the corpus
- `vpbroadcastmb2q` `k,y`, EVEX, 0 in the corpus
- `vpbroadcastmb2q` `k,z`, EVEX, 0 in the corpus
- `vpbroadcastmw2d` `k,x`, EVEX, 0 in the corpus
- `vpbroadcastmw2d` `k,y`, EVEX, 0 in the corpus
- `vpbroadcastmw2d` `k,z`, EVEX, 2 in the corpus
- `vpcmpgtq` `y,y,y`, VEX or legacy, 8 in the corpus
- `vpconflictd` `m,x`, EVEX, 0 in the corpus
- `vpconflictd` `m,y`, EVEX, 0 in the corpus
- `vpconflictd` `m,z`, EVEX, 0 in the corpus
- `vpconflictd` `x,x`, EVEX, 0 in the corpus
- `vpconflictd` `y,y`, EVEX, 0 in the corpus
- `vpconflictd` `z,z`, EVEX, 2 in the corpus
- `vpermilpd` `i,x,x`, VEX or legacy, 2 in the corpus
- `vphaddsw` `x,x,x`, VEX or legacy, 3 in the corpus
- `vphaddsw` `y,y,y`, VEX or legacy, 3 in the corpus
- `vphminposuw` `x,x`, VEX or legacy, 7 in the corpus
- `vplzcntd` `m,x`, EVEX, 0 in the corpus
- `vplzcntd` `m,y`, EVEX, 0 in the corpus
- `vplzcntd` `m,z`, EVEX, 0 in the corpus
- `vplzcntd` `x,x`, EVEX, 0 in the corpus
- `vplzcntd` `y,y`, EVEX, 0 in the corpus
- `vplzcntd` `z,z`, EVEX, 2 in the corpus
- `vpmaxsb` `y,y,y`, VEX or legacy, 3 in the corpus
- `vpmovm2b` `k,x`, EVEX, 0 in the corpus
- `vpmovm2b` `k,y`, EVEX, 0 in the corpus
- `vpmovm2b` `k,z`, EVEX, 0 in the corpus
- `vpmovm2d` `k,x`, EVEX, 0 in the corpus
- `vpmovm2d` `k,y`, EVEX, 0 in the corpus
- `vpmovm2d` `k,z`, EVEX, 16 in the corpus
- `vpmovm2q` `k,x`, EVEX, 0 in the corpus
- `vpmovm2q` `k,y`, EVEX, 0 in the corpus
- `vpmovm2q` `k,z`, EVEX, 0 in the corpus
- `vpmovm2w` `k,x`, EVEX, 0 in the corpus
- `vpmovm2w` `k,y`, EVEX, 0 in the corpus
- `vpmovm2w` `k,z`, EVEX, 0 in the corpus
- `vpslld` `i,m,x`, EVEX, 0 in the corpus
- `vpslld` `i,m,y`, EVEX, 0 in the corpus
- `vpslld` `i,m,z`, EVEX, 0 in the corpus
- `vpslld` `i,x,x`, EVEX, 16 in the corpus
- `vpslld` `i,y,y`, EVEX, 36 in the corpus
- `vpslld` `i,z,z`, EVEX, 147 in the corpus
- `vpslld` `m,x,x`, EVEX, 0 in the corpus
- `vpslld` `m,y,y`, EVEX, 0 in the corpus
- `vpslld` `m,z,z`, EVEX, 0 in the corpus
- `vpslld` `x,x,x`, EVEX, 0 in the corpus
- `vpslld` `x,y,y`, EVEX, 0 in the corpus
- `vpslld` `x,z,z`, EVEX, 0 in the corpus
- `vpslldq` `i,m,x`, EVEX, 0 in the corpus
- `vpslldq` `i,m,y`, EVEX, 0 in the corpus
- `vpslldq` `i,m,z`, EVEX, 0 in the corpus
- `vpslldq` `i,x,x`, EVEX, 0 in the corpus
- `vpslldq` `i,y,y`, EVEX, 0 in the corpus
- `vpslldq` `i,z,z`, EVEX, 14 in the corpus
- `vpsllq` `i,m,x`, EVEX, 0 in the corpus
- `vpsllq` `i,m,y`, EVEX, 0 in the corpus
- `vpsllq` `i,m,z`, EVEX, 0 in the corpus
- `vpsllq` `i,x,x`, EVEX, 0 in the corpus
- `vpsllq` `i,y,y`, EVEX, 0 in the corpus
- `vpsllq` `i,z,z`, EVEX, 30 in the corpus
- `vpsllq` `m,x,x`, EVEX, 0 in the corpus
- `vpsllq` `m,y,y`, EVEX, 0 in the corpus
- `vpsllq` `m,z,z`, EVEX, 0 in the corpus
- `vpsllq` `x,x,x`, EVEX, 0 in the corpus
- `vpsllq` `x,y,y`, EVEX, 0 in the corpus
- `vpsllq` `x,z,z`, EVEX, 0 in the corpus
- `vpsllvd` `x,x,x`, EVEX, 0 in the corpus
- `vpsllvd` `y,y,y`, EVEX, 0 in the corpus
- `vpsllvd` `z,z,z`, EVEX, 5 in the corpus
- `vpsllw` `i,m,x`, EVEX, 0 in the corpus
- `vpsllw` `i,m,y`, EVEX, 0 in the corpus
- `vpsllw` `i,m,z`, EVEX, 0 in the corpus
- `vpsllw` `i,x,x`, EVEX, 0 in the corpus
- `vpsllw` `i,y,y`, EVEX, 19 in the corpus
- `vpsllw` `i,z,z`, EVEX, 128 in the corpus
- `vpsllw` `m,x,x`, EVEX, 0 in the corpus
- `vpsllw` `m,y,y`, EVEX, 0 in the corpus
- `vpsllw` `m,z,z`, EVEX, 0 in the corpus
- `vpsllw` `x,x,x`, EVEX, 0 in the corpus
- `vpsllw` `x,y,y`, EVEX, 0 in the corpus
- `vpsllw` `x,z,z`, EVEX, 0 in the corpus
- `vpsrad` `i,m,x`, EVEX, 0 in the corpus
- `vpsrad` `i,m,y`, EVEX, 0 in the corpus
- `vpsrad` `i,m,z`, EVEX, 0 in the corpus
- `vpsrad` `i,x,x`, EVEX, 32 in the corpus
- `vpsrad` `i,y,y`, EVEX, 62 in the corpus
- `vpsrad` `i,z,z`, EVEX, 807 in the corpus
- `vpsrad` `m,x,x`, EVEX, 0 in the corpus
- `vpsrad` `m,y,y`, EVEX, 0 in the corpus
- `vpsrad` `m,z,z`, EVEX, 0 in the corpus
- `vpsrad` `x,x,x`, EVEX, 0 in the corpus
- `vpsrad` `x,y,y`, EVEX, 0 in the corpus
- `vpsrad` `x,z,z`, EVEX, 0 in the corpus
- `vpsravd` `x,x,x`, EVEX, 0 in the corpus
- `vpsravd` `y,y,y`, EVEX, 0 in the corpus
- `vpsravd` `z,z,z`, EVEX, 166 in the corpus
- `vpsraw` `i,m,x`, EVEX, 0 in the corpus
- `vpsraw` `i,m,y`, EVEX, 0 in the corpus
- `vpsraw` `i,m,z`, EVEX, 0 in the corpus
- `vpsraw` `i,x,x`, EVEX, 6 in the corpus
- `vpsraw` `i,y,y`, EVEX, 12 in the corpus
- `vpsraw` `i,z,z`, EVEX, 177 in the corpus
- `vpsraw` `m,x,x`, EVEX, 0 in the corpus
- `vpsraw` `m,y,y`, EVEX, 0 in the corpus
- `vpsraw` `m,z,z`, EVEX, 0 in the corpus
- `vpsraw` `x,x,x`, EVEX, 0 in the corpus
- `vpsraw` `x,y,y`, EVEX, 0 in the corpus
- `vpsraw` `x,z,z`, EVEX, 0 in the corpus
- `vpsrld` `i,m,x`, EVEX, 0 in the corpus
- `vpsrld` `i,m,y`, EVEX, 0 in the corpus
- `vpsrld` `i,m,z`, EVEX, 3 in the corpus
- `vpsrld` `i,x,x`, EVEX, 13 in the corpus
- `vpsrld` `i,y,y`, EVEX, 9 in the corpus
- `vpsrld` `i,z,z`, EVEX, 157 in the corpus
- `vpsrld` `m,x,x`, EVEX, 0 in the corpus
- `vpsrld` `m,y,y`, EVEX, 0 in the corpus
- `vpsrld` `m,z,z`, EVEX, 0 in the corpus
- `vpsrld` `x,x,x`, EVEX, 0 in the corpus
- `vpsrld` `x,y,y`, EVEX, 0 in the corpus
- `vpsrld` `x,z,z`, EVEX, 0 in the corpus
- `vpsrldq` `i,m,x`, EVEX, 0 in the corpus
- `vpsrldq` `i,m,y`, EVEX, 0 in the corpus
- `vpsrldq` `i,m,z`, EVEX, 0 in the corpus
- `vpsrldq` `i,x,x`, EVEX, 1 in the corpus
- `vpsrldq` `i,y,y`, EVEX, 7 in the corpus
- `vpsrldq` `i,z,z`, EVEX, 12 in the corpus
- `vpsrlq` `i,m,x`, EVEX, 0 in the corpus
- `vpsrlq` `i,m,y`, EVEX, 0 in the corpus
- `vpsrlq` `i,m,z`, EVEX, 8 in the corpus
- `vpsrlq` `i,x,x`, EVEX, 1 in the corpus
- `vpsrlq` `i,y,y`, EVEX, 4 in the corpus
- `vpsrlq` `i,z,z`, EVEX, 140 in the corpus
- `vpsrlq` `m,x,x`, EVEX, 0 in the corpus
- `vpsrlq` `m,y,y`, EVEX, 0 in the corpus
- `vpsrlq` `m,z,z`, EVEX, 8 in the corpus
- `vpsrlq` `x,x,x`, EVEX, 0 in the corpus
- `vpsrlq` `x,y,y`, EVEX, 0 in the corpus
- `vpsrlq` `x,z,z`, EVEX, 0 in the corpus
- `vpsrlvd` `x,x,x`, EVEX, 1 in the corpus
- `vpsrlvd` `y,y,y`, EVEX, 0 in the corpus
- `vpsrlvd` `z,z,z`, EVEX, 0 in the corpus
- `vpsrlw` `i,m,x`, EVEX, 0 in the corpus
- `vpsrlw` `i,m,y`, EVEX, 0 in the corpus
- `vpsrlw` `i,m,z`, EVEX, 1 in the corpus
- `vpsrlw` `i,x,x`, EVEX, 1 in the corpus
- `vpsrlw` `i,y,y`, EVEX, 13 in the corpus
- `vpsrlw` `i,z,z`, EVEX, 206 in the corpus
- `vpsrlw` `m,x,x`, EVEX, 0 in the corpus
- `vpsrlw` `m,y,y`, EVEX, 0 in the corpus
- `vpsrlw` `m,z,z`, EVEX, 8 in the corpus
- `vpsrlw` `x,x,x`, EVEX, 0 in the corpus
- `vpsrlw` `x,y,y`, EVEX, 0 in the corpus
- `vpsrlw` `x,z,z`, EVEX, 0 in the corpus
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
| 1 | 421 | 128 |
| 2 to 5 | 1,956 | 506 |
| 6 to 20 | 1,733 | 774 |
| more | 214 | 123 |

9 lines more are held by a set whose rows are written in C.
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

28 forms more have vectors of which some cases were computed a third time and some were not:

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

909 lines: 10 that stand on both, 534 that stand on processors alone, 365 that stand on nothing.
Their rows are written by hand in C, or by a file that has no function to move (LIMITS.tsv says which), or their vectors stand under "Forms that x86isa was asked, and that were not computed a third time", or nothing holds them. 416 of them say `mask`: how the result is merged was moved, and not how it is made. For 389 of these the same form without the mask has a line that says `rows`, so what is merged is asked there; not so for `vpconflictd` `x,x{%k}{z}`, `vpconflictd` `z,z{%k}`, `vplzcntd` `x,x{%k}{z}`, `vplzcntd` `z,z{%k}`, `vpslld` `i,x,x{%k}{z}`, `vpslld` `i,z,z{%k}`, `vpsllq` `i,x,x{%k}{z}`, `vpsllq` `i,z,z{%k}`, `vpsllvd` `x,x,x{%k}{z}`, `vpsllvd` `z,z,z{%k}`, `vpsllw` `i,x,x{%k}{z}`, `vpsllw` `i,z,z{%k}`, `vpsrad` `i,x,x{%k}{z}`, `vpsrad` `i,z,z{%k}`, `vpsravd` `x,x,x{%k}{z}`, `vpsravd` `z,z,z{%k}`, `vpsraw` `i,x,x{%k}{z}`, `vpsraw` `i,y,y{%k}`, `vpsraw` `i,z,z{%k}`, `vpsrld` `i,x,x{%k}{z}`, `vpsrld` `i,z,z{%k}`, `vpsrlq` `i,x,x{%k}{z}`, `vpsrlq` `i,z,z{%k}`, `vpsrlvd` `x,x,x{%k}{z}`, `vpsrlvd` `z,z,z{%k}`, `vpsrlw` `i,x,x{%k}{z}`, `vpsrlw` `i,z,z{%k}`.

## Forms with no tier in COVERAGE.md

2,326 lines, 2,259 of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier.
