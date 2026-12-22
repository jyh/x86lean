# x86lean

A **user-level x86-64 ISA semantics in Lean 4** ([`X86/`](X86/)) — definitional,
executable, kernel-checked, and differentially validated against ACL2 x86isa; what the
differential cannot carry is refereed by real processors, on rows derived from the SDM (`hwprobe/`),
and the kernel checks the model against most of those rows, not all (D612 in
[`docs/DECISIONS.md`](docs/DECISIONS.md) says which forms rest on a theorem instead); no
co-simulation of `step` with hardware has been run ([`TRUSTBASE.md`](TRUSTBASE.md)).
Built from **public sources only** and licensed under **Apache-2.0** (see [`LICENSE`](LICENSE)).

See [`PROVENANCE.md`](PROVENANCE.md) for every source and its licence,
[`TRUSTBASE.md`](TRUSTBASE.md) for what is proven and what is trusted,
[`docs/DECISIONS.md`](docs/DECISIONS.md) for the P0 decisions and their reasons,
and [`docs/COVERAGE.md`](docs/COVERAGE.md) for the generated coverage table. <!-- claim-check: not-a-claim: points at the document that lists what is proven and what is trusted; claims nothing itself -->

## Part of SaltBench

x86lean is built with the Salt method ([github.com/jyh/salt](https://github.com/jyh/salt)), as part of
[SaltBench](https://github.com/jyh/saltbench)
([arXiv:2609.11076](https://arxiv.org/abs/2609.11076)), a
benchmark for machine-checked program construction. It supplies the formal
x86-64 semantics that SaltBench's x86 assembly suite verifies against: a task in
that suite asks for code meeting a natural-language requirement, and the referee
is x86lean's kernel-checked `step` — a theorem about the resulting machine
state, which no model can game. A pilot of that suite (CRC-32) has run and its
records are public in SaltBench, and SaltBench's O60 run over twenty scalar
primitives used x86lean as its referee too; the full suite is not yet built. Its problems
will land here and in SaltBench together.

## What this is

x86lean is an executable, machine-checked semantics of **user-level 64-bit x86**
in Lean 4. It answers one question exactly: given the processor's visible state
and one instruction, what is the state afterwards. Every instruction form is a
total function `step`. Theorems in `X86/` apply `step` to **84 of the 169**
constructors of the instruction syntax `Op`, each for at least one form: they
state the whole post-state as an equation for 44, so what those forms do not
change is **proved** unchanged, not assumed; part of it for 25; only whether the
step halts for 13; and for 2 only that the step equals another form's, with no
post-state stated. One of those 2 is `vex`, the constructor that carries the
VEX-encoded vector forms (the VEX-encoded BMI instructions have constructors of
their own), named by 2 theorems. The other constructors' forms are
characterized by SDM anchor examples, differential runs against x86isa and
processor probes; not every form has all three (see "Refereed by a processor,
not differentially"). `scripts/step_theorem_census.py` derives these numbers, and
`check_readme_snapshot.py` holds this paragraph to them.

It is built from public sources only: the Intel SDM for the intent, ACL2 x86isa
as the executable oracle every differential run is checked against, the K
semantics of x86-64 read mechanically as a coverage source, Sail as a planned
third reference, and Intel XED for decoding.

Where the SDM leaves a bit undefined the model does not pick a value: it draws
one from an oracle carried in the state, so no theorem can depend on it.

Those are **sources, not independent witnesses**, and the difference is measured
rather than assumed. `sail-x86-from-acl2` is, in its own repository's words, a
model *"automatically translated from the ACL2 model"*, and its validation guide
co-simulates it against K's test suite — so agreement with it would test the
translator, not a second semantics. K has never been executed here. **One
executable oracle has actually been run, and this paragraph used to call it
three.** The whole main tier
depends on no axiom beyond the three standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), gated per declaration in CI.

### What it covers

- **Scope.** The integer instruction set of 64-bit mode as a user program sees
  it, and the SSE/SSE2 forms listed below (with SSE3's `movddup`, the one form
  from a later extension) in their legacy (non-VEX) encoding:
  registers, flags, RIP, RSP, the XMM registers and MXCSR, a byte-addressed
  memory, and the undefined-bit oracle. Single-threaded, one instruction at a
  time.
- **Instructions.** 244 mnemonics in 1676 differentially tested forms, covering
  504 of the 525 rows of the P1 roster — the rows are K's grammar of encodable
  forms, and 149 of them are alias spellings of another row. 148 of those
  mnemonics take an XMM operand (`movdqa`/`movdqu`/`movaps`/`movups` and the scalar
  `movss`/`movsd`, the packed integer add, subtract, bitwise and unpack groups,
  the packed shift group — eight lane-wise shifts at three count shapes each,
  plus the two whole-register byte shifts `pslldq`/`psrldq` — the permute group
  `pshufd`/`pshuflw`/`pshufhw` at both operand shapes — and the packed integer
  add, subtract, bitwise, unpack and COMPARE groups now carry BOTH shapes too,
  the bitwise complement `pandn`/`andnps`/`andnpd` and the `ps`/`pd` spellings
  of AND/OR/XOR, which are bit manipulation wearing a floating-point name —
  the cross-register-file `movd`/`movq`, and the first floating point: the
  compares `comiss`/`comisd`/`ucomiss`/`ucomisd`, `minss`/`minsd`/`maxss`/
  `maxsd`/`minps`/`maxps`, the exact widenings `cvtss2sd`/`cvtsi2sdl`, the truncations `cvttsd2si`/`cvttss2si`, the first form that rounds under MXCSR.RC, the scalar multiply `mulss`/`mulsd`, the scalar add, subtract and divide `addss`/`addsd`/`subss`/`subsd`/`divss`/`divsd`, and their packed forms `mulps`/`mulpd`/`addps`/`addpd`/`subps`/`subpd`/`divps`/`divpd`, every lane by the scalar rule with the flags ORed across lanes, the rounding conversions to an integer `cvtsd2si`/`cvtss2si`, the square roots `sqrtsd`/`sqrtss` and their packed forms `sqrtps`/`sqrtpd`, and the packed narrowing `cvtpd2ps`); the P1 roster excludes
  an `xmm` operand **by derivation**, so they claim no row in that 525 and are
  counted against the P2 roster instead. The moves, the ALU
  group at every width and operand shape including read-modify-write to memory,
  the shifts and rotates, the bit-test and bit-count groups, conditional set and
  move, the branch and loop group, push/pop/call/ret, the string instructions
  with their repeat prefixes, multiply and divide, compare-exchange (including
  `cmpxchg8b`) and the double-width shifts.
- **Fidelity per mnemonic** is stated in [`docs/COVERAGE.md`](docs/COVERAGE.md),
  generated from the model: `T-exact` (the model computes the result and every
  flag the SDM defines, and draws none of them from the undefined-bit oracle),
  `T-frame` (the frame exact, the bits the SDM leaves undefined declared and drawn
  from the oracle), and a decode-trust column. [`Tests/Coverage.lean`](Tests/Coverage.lean)
  checks the main table's mnemonics against the model's mnemonic roster in both
  directions, and its tier column against its undefined-bits column;
  [`Tests/Nonvacuity.lean`](Tests/Nonvacuity.lean) proves, at fixed states, that an
  undefined bit moves with the oracle for 15 `T-frame` mnemonics, and that a defined
  output does not for 17 mnemonics (7 of those and 10 `T-exact`).
- **A bounded tier.** Nine vendor-approximate mnemonics are `T-bound` (D449):
  `rcpps`, `rcpss`, `rsqrtps`, `vrcpps` and `vrsqrtps`, and since Z3-C10b (D543)
  `vrcp14pd`, `vrcp14ps`, `vrsqrt14pd` and `vrsqrt14ps` at EVEX.128/256/512 and
  registers 0-31, unmasked. The SDM bounds their result and does not define it
  (relative error at most 1.5 · 2^-12, and less than 2^-14 for the four EVEX
  ones), so two vendors return different bits, and a processor's value is claimed
  only to lie inside the bound. They have a section of their own in
  `docs/COVERAGE.md` and a line of their own in the demand census.
- **Validation.** Every form is run against ACL2 x86isa on 155730 generated cases
  with zero unexplained disagreements; disagreements inside SDM-undefined
  regions are recorded as such per form. Agreement is evidence gathered by
  execution, never a theorem about the other model.
- **Refereed by a processor, not differentially (D330 onward).**
  612 more mnemonics are implemented that ACL2 x86isa refuses to execute or
  stalls on, so no differential vector can exist for them. They began with
  `mulx`, the BMI group and `movnti`; the SSSE3/SSE4.1 shuffle, align, insert
  and extract mnemonics; the legacy packed-integer arithmetic; and the three
  SHA-NI SHA-256 mnemonics, whose rows also carry FIPS 180-4's "abc" block
  computed by a textbook SHA-256. 499 of the 612 are vector forms spelled
  with a leading `v` (VEX.128 or VEX.256, and since Z1-2 and Z1-3 fifteen
  EVEX forms, D483 and D484, since Z3-C3 twenty-five more, D525, since Z3-C1 two more, D526, since Z3-C2 fourteen more, D527, since Z3-C5 two more, D529, since Z3-C6 six more, D531, since Z3-C7 eighteen more, D532, since Z3-C8 seven more, D534, since Z3-C11a two more, D536, since Z3-C11b one more, D537, since Z3-C11c two more, D538, since Z3-C9 one more, D540, and since Z3-C10a one more, D542).
  Each is checked by
  `hwprobe/` —
  rows derived from the SDM's rules, run on hosted x86-64 runners'
  processors — and the model is pinned to most of those rows by `decide` (four
  EVEX sets have no pin; `TRUSTBASE.md` names them). The rows
  are chosen, not swept over the pre-states, and none is counted in the 202
  above; `docs/COVERAGE.md` lists every one in its own table, and both counts
  here are read from it by `scripts/check_readme_snapshot.py`.

### What it does not cover — yet

- **Not in scope.** Everything EVEX-encoded but class B, class A's families A1 to A8 and class C's families C1, C2, C3, C4, C5, C6, C7, C8, C9, C10a, C10b, C11a, C11b and C11c (AVX-512: no form that
  reads or writes an opmask register but the four moves `kmovb`/`kmovw`/`kmovd`/`kmovq` (Z2-1, D567; set BU) and the logic and flags `kand`/`kandn`/`kor`/`kxor`/`kxnor`/`kadd`/`knot`/`kshiftl`/`kshiftr`/`kunpck`/`kortest`/`ktest` (Z2-2, D569; set BV; the `Opmask:` line names those credited) and the masked spellings (merge `{k}` or zero `{z}`) of Z2-3a's register-destination forms (D571; set BW; the census credits the 181 mnemonics of `hwprobe/mk_evexkw_rows.py`'s `POP`, and none with a broadcast, an embedded rounding or MXCSR arithmetic; since Z2-13, D594, the packed add, subtract and multiply too, MXCSR's flags from the selected elements alone; set CL, the `POP` of `hwprobe/mk_evexfk_rows.py`) and the masked stores of the eight EVEX moves that take an opmask (merge only; Z2-3b, D579; set CA; no masked extract or narrowing move to memory) and the gathers and the scatters, `vpgather{d,q}{d,q}`, `vgather{d,q}p{s,d}`, `vpscatter{d,q}{d,q}` and `vscatter{d,q}p{s,d}`, which exist only under an opmask (Z2-7, D581; set CC; the `Gathers and scatters:` line names them) and the results into a mask, `vpcmp[u]*` with an imm8 predicate, the named `vpcmpeq*`/`vpcmpgt*`, `vptestm*`/`vptestnm*` and `vpmov*2m` (Z2-4a, D573; set BX), and the
  floating-point compares `vcmpp{s,d}` at all 32 predicates, plain and with `{sae}`, unmasked only (Z2-9, D585; set CE; the
  `Opmask result:` line names those credited; an integer one of doublewords or quadwords also with a broadcast, Z2-13, D592; set CJ), the bit shuffle `vpshufbitqmb` and the FP classes
  `vfpclassp{s,d}`, plain or under a write mask (Z2-11, D588; set CG; the same line) and the selects, the blends `vpblendm{b,w,d,q}`/`vblendmp{s,d}` under a write mask (merge or zero) or none and the masks into a vector `vpmovm2*`/`vpbroadcastm*` (Z2-5a, D574; set BY; the `Opmask select:` line names those credited; a doubleword or quadword blend also with a broadcast, D592; set CJ), the compressions `vpcompress{d,q}`/`vcompressp{s,d}` to a register (Z2-13, D593; set CK; the same line), `{sae}` alone (on the register form at EVEX.512) only for those
  compares, `vgetexpp{s,d}`, `vminp{s,d}`, `vmaxp{s,d}` and `vgetmantp{s,d}` (Z2-10, D586; set CF), the conversions `vcvtps2pd`/`vcvttps2dq`/`vcvttpd2dq` (Z2-8, D584; set CD), and `vrndscalep{s,d}` at every scale, `vreducep{s,d}` and `vrangep{s,d}` (D596; set CN; the `EVEX sae:` line names those credited), embedded rounding (`{er}`, on the register form at EVEX.512) only for
  the 20 mnemonics of Z4-R (set BS, D557) and `vscalefp{s,d}` and `vdivp{s,d}` (set CO, D597; the `EVEX er:` line names them), an unmasked broadcast (`{1toN}` on the memory
  source) only for the 19 mnemonics of Z4-B (set BR, D556) and `vpmaxud` (set CM, D595; the `EVEX bcst:` line names them; the model steps `{er}` and `{1toN}` on more forms than
  these, which no processor has read, and `TRUSTBASE.md` gives the rule that admits them), each of these three modifiers under a
  write mask, merge or zero, for the same mnemonics and no other (Z2-12, D589; set CH), and no EVEX mnemonic but
  the seventeen of class B (the six moves, `vmovdqa32/64` and `vmovdqu8/16/32/64`, the eight logic spellings, `vinserti32x4`,
  `vextracti32x4`, `vbroadcasti32x4`) and the 56 of family A1 (VEX.256 rows the model computes per
  128-bit lane: the packed-integer add, subtract, multiply, multiply-add, saturating, min/max and average
  kinds, `vpsadbw`, `vpshufb`, the packs and unpacks, and the eight FP logic spellings) and the 13 shifts of
  family A2 (`vpsrlw`/`vpsrld`/`vpsrlq`, `vpsraw`/`vpsrad` and `vpsllw`/`vpslld`/`vpsllq` by imm8 or by one
  xmm or m128 count, the variable `vpsravd`/`vpsllvd`/`vpsrlvd`, and the byte shifts `vpsrldq`/`vpslldq`)
  and the 3 moves of family A3 (`vmovups`, `vmovaps`, and `vmovntdq`, a store only) and the 6 broadcasts of
  family A4 (`vpbroadcastb/w/d/q`, also from a GPR, `vbroadcastss`, `vbroadcastsd`) and the 13 of family A5, the
  in-lane imm shuffles, dups, abs and clmul (`vpshufd`/`vpshuflw`/`vpshufhw`, `vmovshdup`/`vmovsldup`/`vmovddup`,
  `vpabsb`/`vpabsw`/`vpabsd`, `vshufps`/`vshufpd`, `vpalignr`, `vpclmulqdq`) and the 4 cross-lane permutes of
  family A6 (`vpermq` and `vpermpd` by imm8 and by a variable index, `vpermd`, `vpermps`, at EVEX.256 and EVEX.512
  only) and the 12 widening moves of family A7 (`vpmovzx*`/`vpmovsx*`, every kind) and the 49 FP kinds of
  family A8 (`vaddps/pd`, `vsubps/pd`, `vmulps/pd`, the 36 packed FMA3 spellings and the 7 packed conversions,
  MXCSR.RC read and its sticky flags written; `vdivps/pd` not taken; `docs/COVERAGE.md`'s
  `EVEX lane:` line names all 156) and the 15 VEX.128-only mnemonics of class C's family C4 at EVEX.128 (`vmovd`,
  `vmovq`, `vmovlps/hps/lpd/hpd`, `vpextrb/w/d/q`, `vextractps`, `vpinsrb/w/d/q`, each its VEX.128 twin's meaning;
  the `EVEX 128:` line names all 15) and the 25 of class C's family C3 (the 128-bit block moves under their other
  spellings, `vinsertf32x4`/`vinserti64x2`/`vinsertf64x2` and their `vextract`/`vbroadcast` twins, the same moves on a
  256-bit half at EVEX.512, `vinsert`/`vextract`/`vbroadcast` `i32x8`/`f32x8`/`i64x4`/`f64x4`, and the block shuffles
  `vshufi32x4`/`vshuff32x4`/`vshufi64x2`/`vshuff64x2`; `siliconTable` rows carrying class B's EVEX token) and the 2 of
  class C's family C1 (the VNNI dot products `vpdpwssd`, `vpaddd` of the accumulator and `vpmaddwd` of the sources, and
  `vpdpbusd`, unsigned-by-signed bytes, neither saturating; `siliconTable` rows carrying the same token) and the 14 of
  class C's family C2 (the full-width variable permutes `vpermb` and `vpermw`, D492's fold at new widths, and the
  two-table `vpermi2*`/`vpermt2*` in b, w, d, q, ps and pd; the same token) and the 2 of class C's family C5 (the
  bitwise ternary logic `vpternlogd` and `vpternlogq`, one truth table over every bit, the same bits for both without a
  mask; the same token) and the 6 of class C's family C6 (the VBMI2 concatenating shifts `vpshld{w,d,q}` and
  `vpshrd{w,d,q}`, each element the SDM's concat shifted by imm8 mod w; the same token) and the 18 of class C's family
  C7 (the down-converts `vpmov{,s,us}{wb,db,qb,dw,qw,qd}`, truncating, signed-saturating or unsigned-saturating, to a
  register or as a store; the same token) and the 7 of class C's family C8 (the variable word shifts `vpsrlvw`,
  `vpsravw` and `vpsllvw`, the dword rows' rule at words, and the immediate rotates `vprol{d,q}` and `vpror{d,q}`;
  the same token) and the 2 of class C's family C11a (the quadword low multiply `vpmullq` and the multishift
  `vpmultishiftqb`; the same token) and the 1 of class C's family C11b (the GF(2) affine transform
  `vgf2p8affineqb`; the same token) and the 2 of class C's family C11c (the conflict detection `vpconflictd` and the
  leading-zero count `vplzcntd`; the same token) and the 1 of class C's family C9 (the quadword alignment `valignq`;
  the same token) and the 1 of class C's family C10a (the round-to-scale `vrndscalepd`, at every scale since D596; the same token)
  and the 4 of class C's family C10b (the approximations `vrcp14pd`, `vrcp14ps`, `vrsqrt14pd` and `vrsqrt14ps`,
  register sources, `T-bound` at the SDM's 2^-14; `boundTable` rows carrying the same token) and the 2 of Z2-8 (the
  exponent extracts `vgetexpps` and `vgetexppd`, D584; the same token) and the 2 of Z2-10 (the mantissas `vgetmantps` and
  `vgetmantpd`, D586; the same token; its `vminp{s,d}` and `vmaxp{s,d}` are on the `EVEX lane:` line, and so are `vpmaxud`, D595, and
  `vdivp{s,d}`, D597) and the 5 of D596 (`vrndscaleps`, `vreducep{s,d}` and `vrangep{s,d}`; the same token) and the 2 of D597 (`vscalefp{s,d}`; the same token),
  which Z1-2 to Z1-10, Z3-C4, Z3-C3, Z3-C1, Z3-C2, Z3-C5, Z3-C6, Z3-C7, Z3-C8, Z3-C11a, Z3-C11b, Z3-C11c, Z3-C9,
  Z3-C10a and Z3-C10b model unmasked at every length the SDM defines for each and registers 0-31, refereed by silicon
  alone, D483, D484, D485, D487, D488, D489, D490, D492, D493, D494, D522, D525, D526, D527, D529, D531, D532, D534,
  D536, D537, D538, D540, D542 and D543; the ZMM upper bits are state
  since Z1-0, D481, for the MAXVL = 512 rule a VEX write obeys), and VEX beyond the 56 mnemonics `docs/COVERAGE.md` lists: 33
  VEX.128 and VEX.256 register twins of main-table rows in the differential
  (V3, V6), with the memory forms of 26 packed binary kinds (V9a) and of the
  six packed moves, loads and stores (V9b) and `vmovddup`'s memory source (D359)
  at both lengths; the moves' aligned
  kinds' #GP (16 bytes at VEX.128, 32 at VEX.256) is refereed by a processor,
  since x86isa executes those forms. And 23 VEX forms refereed
  by a processor (V4 at VEX.128; V7, V8b and V8c at both lengths; V8c adds
  `vpbroadcastd` and the memory forms of `vpmaddwd`, `vpmulhrsw`, `vpmaddubsw`
  and `vpackssdw`). So YMM appears only as those forms' operands; there is no
  other AVX/AVX2 instruction (no FMA, no gather, no cross-lane permute), and no
  other VEX memory form. SSSE3 and SSE4 beyond the eight mnemonics refereed by a processor
  above (`pshufb` `palignr` `pinsrd` `pinsrq` `pextrd` `pextrq`, and the SSSE3
  `pmaddubsw` `pmulhrsw`), the SHA extensions beyond the three SHA-256
  mnemonics above (no `sha1*`), x87 beyond the 36 X1/X2 moves, constants,
  exchanges, and control-word forms `docs/COVERAGE.md` lists (D640–D643: no
  x87 floating-point arithmetic, narrowing stores, or compares; `ffreep` out),
  MMX beyond
  the forms `docs/COVERAGE.md` lists (D402-D410), the rest of SSE3, the SSE/SSE2 forms not listed above, segmentation and paging, privileged
  and system instructions, interrupts and exceptions beyond the faults named
  below, memory ordering and multi-threading, 32-bit and 16-bit modes. The
  vectors' SIMD content by class is derived, not written here:
  [`docs/PRIMITIVE-CENSUS.md`](docs/PRIMITIVE-CENSUS.md).
  *(Until 2026-10-20 the first clause read "AVX and everything VEX- or
  EVEX-encoded (so no YMM or ZMM register)". It was false from V3 (D341) on,
  in the under-claiming direction, and no gate reads a scope sentence.)*
  *(Until 2026-10-23 the twins' clause read "`vpxor` also in its VEX.128
  memory form", false from V9a (D353) on, the same under-claiming direction.)*
  *(Until 2026-09-30 these two bullets said the scope was the integer
  instruction set and that SSE was out of scope. Both were written on 09-03,
  and the first vector semantics landed on 09-04; the list below them was the
  current one.)*
- **No decoder yet.** "These bytes mean this instruction" is trusted to Intel
  XED and recorded as trusted in the coverage table. A Lean decoder for the
  covered subset is a later phase.
- **Rows of the roster not modelled, with the reason** — 21 of 525, and
  **nothing on that list is merely undone**:
  - 19 rows the oracle does not implement (the BMI group and `movnti`), so no
    differential evidence can exist for them. Measured by executing them, not
    read off a catalogue (`scripts/oracle_availability.py`); a second oracle is
    the route. ⚠️ All 19 ARE modelled — `mulx` since D330, the other nine
    mnemonics (`andn` `bextr` `blsmsk` `blsr` `bzhi` `pdep` `pext` `rorx`
    `movnti`) since D334 — refereed by a processor instead (`hwprobe/`, rows
    derived from the SDM and run on hosted x86-64 runners, the model checked
    against the same rows in the kernel). They stay in this count because that
    referee is not differential evidence; `docs/COVERAGE.md` lists them in their
    own table.
  - 2 rows that describe no encoding at all — `jecxz rel32` and `jrcxz rel32`,
    which the assembler refuses because those instructions have only an 8-bit
    displacement.
  - 0 rows declined on record. ⭐ It was **6** until P2 batch 23: `xchg` at a
    memory operand was declined because its implicit LOCK is an atomicity claim
    a model with no LOCK vocabulary could neither make nor break (D25), and the
    LOCK vocabulary is what that addition added. It was **4** until D331: the
    bit-string `m,r` shape of `bt`/`bts`/`btr`/`btc`, where the offset is signed
    and the effective address moves with it (D23), is modelled and vectored now —
    and its run found that ACL2 x86isa selects the wrong bit for a negative
    offset, declared per pre-state as an oracle divergence. Both reversals are
    gated — `scripts/claimed_forms.py` requires every row it records as
    unblocked or modelled to be in the claimed set, so shrinking this residue
    cannot be a deletion nobody checked.
  - 0 rows of available work. This is what the number means: the residue is
    fully accounted for, and the partition is checked rather than asserted.
- **Faults** are modelled as refusals of `step`, not as exception delivery:
  division by zero and quotient overflow, `ud2`, non-canonical addresses.
- **Hardware co-simulation** against a real x86-64 processor is planned and not
  yet run. ACL2 x86isa is the only oracle the differential runs; the rows it
  cannot carry are refereed against processors instead (`hwprobe/`).

### How to use it

Build — Lean 4 core only, no mathlib:

```bash
lake build            # X86, X86Native, Tests, x86lean-diff, x86lean-axioms
```

State a fact about an instruction. Where a form has a whole-state
characterization theorem, it is an equation you can rewrite with, whose right
side is the input state with its changes applied (a record update or a chain of
setters), so the frame comes with the result:

```lean
import X86
open X86

-- `Live s` says the model has not halted; `h` is what every characterization
-- theorem takes, because a halted state is not a state an equation is about.
example (s : Cpu) (h : Live s) :
    (step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ s).regs.get .rcx
      = s.regs.get .rcx := by
  simp [step_add_reg_reg .q .rax .rbx h]
```

Run the harness:

```bash
lake exe x86lean-diff coverage docs/COVERAGE.md   # regenerate the coverage table
lake exe x86lean-diff selftest                    # the comparator catches its planted bugs
lake exe x86lean-diff selftest cmpxchg8b          # …just the arms whose name matches
./scripts/run_differential.sh                     # the differential run (needs the oracle)
./scripts/oracle_availability.py                  # what the oracle will and will not execute
```

Add a form: a constructor in the AST, its `step` case, a characterization
theorem where you state one (`scripts/step_theorem_census.py --list` marks them
`EQ`), a vector in the roster's spelling, and a differential run.
`python3 scripts/claimed_forms.py --remaining` lists the unclaimed rows with
their shapes and says which bucket each is in.

Read the trust story before citing a theorem:
[`TRUSTBASE.md`](TRUSTBASE.md) (what is proven, what is trusted, what is
validated), [`PROVENANCE.md`](PROVENANCE.md) (every source and its licence), and
[`docs/DECISIONS.md`](docs/DECISIONS.md) (every design call and its reason). <!-- claim-check: not-a-claim: points at the document that lists what is proven and what is trusted; claims nothing itself -->

## What kind of semantics

A **small-step operational** semantics: each instruction form is a TOTAL state
transformer

```lean
def step (i : Instr) (s : Cpu) : Cpu
```

an interpreter in Lean, in the style of ACL2 x86isa and LNSym — not a rewriting
system, not an axiomatic ISA. It is operational because differential testing and
hardware co-simulation need something that RUNS, and the definition the theorems
are about must be the same one the harness executes.

**Hoare logic is a layer derived on top, never the base.** A whole-state
characterization theorem gives the post-state from `s`, usually as

```lean
step i s = { s with … }
```

which is a frame condition as well as a result: in that form every field not
named is unchanged, so an incomplete frame is impossible rather than merely
unlikely.
That equation is exactly what a machine-code Hoare triple or a big-step block
semantics consumes, and since each is a theorem about `step`, any logic layered
on it is sound by construction.

## What the model refuses to invent

Where the Intel SDM says a flag is *undefined*, this model does not write
`false` — it draws from an **adversarial oracle** carried in the state, so no
theorem can learn the value. The draw is visible in the theorem statement:

```lean
step ⟨.bin .and sz (.reg r) (.reg r'), len⟩ s =
  { s with regs := …,
           flags := Flags.logic … (s.oracle.bits s.oracle.cursor) s.flags,
           oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
           rip := s.rip + BitVec.ofNat 64 len }
```

`add` spends no oracle bits; `and` spends one (AF); a non-zero-count shift
spends three (CF, OF, AF). `Tests/Nonvacuity.lean` proves, at fixed states,
that an undefined bit really does move with the oracle (15 `T-frame` mnemonics)
and that a **defined** output really does not (17 mnemonics); both halves are
shown together for 7.

## Building

```bash
lake build X86 X86Native Tests x86lean-diff x86lean-axioms
```

Lean 4 core only — **no mathlib dependency** (see `docs/DECISIONS.md` D1). The
toolchain is pinned in `lean-toolchain`.

## The gates

| gate | what it asserts |
|---|---|
| `scripts/axiom_gate.sh` | every declaration in `X86`, and in every module under `Tests/` where the pins are, depends on no axiom beyond `propext`, `Classical.choice`, `Quot.sound` (an allowlist) |
| `scripts/axiom_gate_selftest.sh` | the gate FIRES on a real `native_decide` — red-first, not a fixture — and on one that a module reaches only through another |
| `scripts/check_tier_isolation.sh` | no module under `X86/` imports the native tier |
| `scripts/check_encodings.py` | every `Instr.len` and byte string agrees with a real assembler |
| `scripts/kernel_cost.py` | per-module kernel time, printed against its registered ceiling — a READING, retired as a merge gate 09/04 because the unchanged parent already exceeded two of them on this box |
| `scripts/kernel_delta.py` | the kernel-time DELTA a change introduces, two trees profiled in one session, against a budget derived from the ten preceding batches |
| `scripts/kernel_delta.py --selftest` | the delta gate's comparison and budget file, driven red — synthetic readings, no measurement, and it says so |
| `scripts/delta_band_calibration.py --check` | the error rates the delta gate's band constant delivers, asserted in both directions — false pass, false red, and two liveness bounds a refusing gate would fail |
| `scripts/kernel_delta.py --selftest-measure` | the same gate on real trees: identical trees must pass, a planted constructor must fail |
| `x86lean-diff selftest` | the comparator catches one deliberately wrong model per entry of `selftestArms` |

**No arm count is written in that table.** It said *"catches three planted bugs"* from the P0
commit until 09/04, by which time `selftestArms` held **118** — a literal in the most-read document
in the repository, wrong by 115, gated by nothing and never re-read. The command derives its own
count from `selftestArms.length` (D29); the table names the list instead of counting it.

**On the axiom gate being an allowlist.** The obvious gate rejects anything
depending on `Lean.ofReduceBool`. It does not work: since Lean 4.29 each
`native_decide` mints a fresh *per-computation* axiom name, so a denylist sees
nothing and passes. Measured on 4.32.0-rc1, the axiom introduced by this
repository's own deliberate `native_decide` is
`X86Native.addByteZf_native._native.native_decide.ax_1_1`.

## Status

**P0 COMPLETE.** State, values, memory, the undefined-bit oracle, the
instruction AST, `step`, and one characterization theorem per form for the
twenty scalar mnemonics (`mov add sub and or xor cmp test shl shr lea inc dec
neg not push pop jmp jcc call`), in 43 forms.

**The P0 exit criterion is met:** one differential run against ACL2 x86isa —
**2924 cases, 0 unexplained disagreements**, every explained one inside the
undefined regions the SDM names. Evidence and findings in
[`docs/DIFFERENTIAL-P0.md`](docs/DIFFERENTIAL-P0.md); the run found a real model
bug (non-canonical branch targets) that nothing inside this repository could
have caught.

**P1 SEALED — 21 batches landed. P2 IN PROGRESS — 60 batches landed.** ⭐ **P1's AVAILABLE WORK IS ZERO**: every
remaining row either has no encoding, is refused by the oracle at every
pre-state (measured, `scripts/oracle_availability.py`), or was declined by a
recorded decision. The roster stands at
**504 of the 525 rows** in [`p1/roster.tsv`](p1/roster.tsv) — which are 355 of
the 374 distinct MACHINE FORMS those rows describe, 149 of the rows being alias
spellings or narrowings of another (`jz` for `je`, `sal` for `shl`, `stos m` for
`stos -`) — differentially tested
against ACL2 x86isa on every batch:

```
1676 vectors · 91 pre-states · 155730 cases · 0 unexplained · 0 oracle leaks
```

⚠️ **THE AUTHORITATIVE LIST IS GENERATED, NOT WRITTEN HERE.**
[`docs/COVERAGE.md`](docs/COVERAGE.md) is emitted by
`lake exe x86lean-diff coverage` and carries every form's fidelity tier, its
decode-trust column and its undefined bits.

⛔ **AND EVERY NUMBER IN THE PARAGRAPH ABOVE IS GATED**, by
`scripts/check_readme_snapshot.py` in CI, against the generated coverage table
and the per-batch differential records. Until P1 batch 16 it was not, and it had
been wrong for four batches — 388 forms, twelve batches, 527 vectors — while
every other gate in the repository stayed green.

⇒ 🔑 The sentence that used to stand here said the numbers were "a snapshot" and
that the generated file "is the claim". That disclaimer is what made the
staleness invisible: it told every reader not to trust the figures, so nobody
checked them, and four batches went by. **A disclaimer is not a gate** — it
converts a wrong number into an expected one, which is strictly worse than
leaving it unqualified, because an unqualified wrong number still looks wrong to
somebody. See `docs/DECISIONS.md` D47. Per-batch evidence, including every
disagreement and every finding, is in `docs/DIFFERENTIAL-P1-BATCH*.md`, and
every design call that cost something is in
[`docs/DECISIONS.md`](docs/DECISIONS.md).

What P1 has added, in one line each: the ALU forms at every operand shape and
width including read-modify-write to memory · ADC/SBB, whose result reads a
flag · every branch condition at rel8 and rel32, plus JRCXZ/JECXZ · SETcc and
CMOVcc (120 roster forms over two `step` cases) · the shifts, SAR and the four
rotates · the bit-test group · the width-changing and two-destination moves ·
the loop group and the flag-control singles · NOP/UD2/RETQ/LEAVEQ, including the
first form whose whole meaning is a FAULT.

**Refused rather than approximated**, each with its reason recorded: `xchg` at
memory (implicit LOCK, an atomicity claim a single-threaded model cannot make),
`bswap` at 16 bits (the SDM leaves the whole result undefined, so the
undefined-BIT oracle is the wrong instrument), and the bit-string `m,r` shape of
BT/BTS/BTR/BTC (modelled since D331).
