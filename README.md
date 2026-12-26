# x86lean

A **user-level x86-64 ISA semantics in Lean 4** ([`X86/`](X86/)) — definitional,
executable, kernel-checked, and differentially validated against ACL2 x86isa; what the
differential cannot carry is refereed by real processors, on rows derived from the SDM (`hwprobe/`),
and the kernel checks the model against most of those rows, not all (D612 in
[`docs/DECISIONS.md`](docs/DECISIONS.md) says which forms rest on a theorem instead); no
co-simulation of `step` with hardware, one instruction at a time, has been
run ([`TRUSTBASE.md`](TRUSTBASE.md)).
Built from **public sources only** and licensed under **Apache-2.0** (see [`LICENSE`](LICENSE)).

See [`PROVENANCE.md`](PROVENANCE.md) for every source and its licence,
[`TRUSTBASE.md`](TRUSTBASE.md) for what is proven and what is trusted,
[`docs/DECISIONS.md`](docs/DECISIONS.md) for the P0 decisions and their reasons,
and [`docs/COVERAGE.md`](docs/COVERAGE.md) for the generated coverage table. <!-- claim-check: not-a-claim: points at the document that lists what is proven and what is trusted; claims nothing itself -->

[`docs/EVIDENCE.md`](docs/EVIDENCE.md) has a line for each instruction form: the test vectors that run it, whether their results were computed a third time, and the vendors whose processors read it.

### Words these pages use

| word | what it means here |
|---|---|
| SDM | Intel's manual of the instruction set, the *Intel 64 and IA-32 Architectures Software Developer's Manual* |
| referee | what an answer of the model is compared with: ACL2 x86isa or, for what x86isa does not run, a processor |
| differential | a run of the model and of x86isa over the same cases; a case is one test vector (an instruction with its operands) from one starting state |
| computed a third time | the result of a case, worked out once more in Python by rules written from the SDM, with one known exception: where a repeated string instruction ends, the rule is x86isa's (D46) |
| row | in `hwprobe/`, one instruction, one starting state and the result that the SDM's rule gives; in a roster or a table, one instruction form |
| anchor, pin | an example, or a row of `hwprobe/`, on which Lean's kernel runs `step` and compares the result (`Tests/Anchors*.lean`) |
| roster | the list of the instruction forms that a phase looks at: [`p1/roster.tsv`](p1/roster.tsv), [`docs/P2-ROSTER.md`](docs/P2-ROSTER.md) |
| P0, P1, P2 | the phases of the work: twenty scalar mnemonics, then the rest of the scalar integer instructions, then the vector forms and what else programs were seen to need |
| batch | a group of forms that was added and tested together |
| gate | a script that ends in failure when the thing it asserts is not so; most of them run in CI |
| tier | two things. The *main tier* is all the Lean code but the library `X86Native` and the tests; `T-exact`, `T-frame` and `T-bound` say how much of a mnemonic's result the model computes |
| D612 | entry 612 of [`docs/DECISIONS.md`](docs/DECISIONS.md): what was decided, and why |

## Part of SaltBench

x86lean is built with the Salt method ([github.com/jyh/salt](https://github.com/jyh/salt)), as part of
[SaltBench](https://github.com/jyh/saltbench)
([arXiv:2609.11076](https://arxiv.org/abs/2609.11076)), a
referee-gated protocol for measuring method effects. It supplies the formal
x86-64 semantics that the referee of SaltBench's x86 assembly suite uses. A task
in that suite asks for code meeting a natural-language requirement. The referee
runs the code twice on inputs that the agent does not see, once as x86-64 machine
code and once in x86lean, and checks the results and that the two agree. Where
the agent is also asked for a proof, Lean's kernel must accept a theorem over
x86lean: that the code meets its specification, which may be one that the agent
wrote. A pilot of that suite (CRC-32) has run and its records are public in
SaltBench, and so are those of a run over twenty scalar primitives, where every
specification was the agent's own. The result files say what a pass does not
show. The full suite is not yet built. Its problems will land here and in
SaltBench together.

## Who made it

The Lean code, the tests and the tools were written by Claude models of Anthropic
under Jason Hickey's direction; the co-author lines of the commits name them. Agents on
Google's Gemini models have audited it since December 2026, and some of its test
states and probe rows are their designs; `docs/DECISIONS.md` says which. The public
sources of the semantics are in [`PROVENANCE.md`](PROVENANCE.md).

## What this is

x86lean is an executable, machine-checked semantics of **user-level 64-bit x86**
in Lean 4. It answers one question exactly: given the processor's visible state
and one instruction, what is the state afterwards; what an instruction reads from
outside that state (a clock, a random source) is drawn from an oracle that the
state carries. Every instruction form is a
total function `step`. Theorems in `X86/` apply `step` to **90 of the 173**
constructors of the instruction syntax `Op`, each for at least one form: they
state the whole post-state as an equation for 48, so what those forms do not
change is **proved** unchanged, not assumed; part of it for 25; the case in which
the step halts, with its reason and nothing else changed, for 15; and for 2 only
that the step equals another form's, with no post-state stated. One of those 2
is `vex`, the constructor that carries the VEX-encoded vector forms (the
VEX-encoded BMI instructions have constructors of their own), named by 2 theorems. The other constructors' forms are
characterized by SDM anchor examples, differential runs against x86isa and
processor probes; not every form has all three (see "Refereed by a processor,
not differentially"). `scripts/step_theorem_census.py` derives these numbers, and
`check_readme_snapshot.py` holds this paragraph to them.

It is built from public sources only: the Intel SDM for the intent, ACL2 x86isa
as the executable oracle every differential run is checked against, the K
semantics of x86-64 read mechanically as a coverage source, Sail as a planned
third reference, and clang for the bytes of every differential vector.

Where the SDM leaves a bit undefined the model does not pick a value: it draws
one from an oracle carried in the state, so no theorem can depend on it. Two
exceptions: a few undefined results are refused rather than drawn (`bswap` at 16
bits is one), and for the nine `T-bound` mnemonics below the model writes one
value inside the SDM's bound, so a theorem about their last bits is about this
model and not about a processor.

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
  it, and the vector forms that [`docs/COVERAGE.md`](docs/COVERAGE.md) lists,
  from MMX and SSE to AVX2, FMA3 and AVX-512. The state is the general
  registers, flags, RIP, the privilege level with IOPL, IF, NT and ID, the FS and GS bases, the MMX registers with the x87 tag
  and top, the vector registers to 512 bits, MXCSR, the opmask registers, a
  byte-addressed memory, and the undefined-bit oracle. Single-threaded, one
  instruction at a time.
- **Instructions.** 253 mnemonics in 1756 differentially tested forms, covering
  504 of the 525 rows of the P1 roster — the rows are derived from K's
  instruction files, and 149 of them are alias spellings of another row. 148 of those
  mnemonics take an XMM operand (among them `movdqa`/`movdqu`/`movaps`/`movups` and the scalar
  `movss`/`movsd`, the packed integer add, subtract, bitwise and unpack groups,
  the packed shift group — eight lane-wise shifts at three count shapes each,
  plus the two whole-register byte shifts `pslldq`/`psrldq` — the permute group
  `pshufd`/`pshuflw`/`pshufhw` at both operand shapes — and the packed integer
  add, subtract, bitwise, unpack and COMPARE groups now carry BOTH shapes too,
  the bitwise complement `pandn`/`andnps`/`andnpd` and the `ps`/`pd` spellings
  of AND/OR/XOR, which are bit manipulation wearing a floating-point name —
  the cross-register-file `movd`/`movq`, and the first floating point: the
  compares `comiss`/`comisd`/`ucomiss`/`ucomisd`, `minss`/`minsd`/`maxss`/
  `maxsd`/`minps`/`maxps`, the exact widenings `cvtss2sd`/`cvtsi2sdl`, the truncations `cvttsd2si`/`cvttss2si`, the first form that rounds under MXCSR.RC, the scalar multiply `mulss`/`mulsd`, the scalar add, subtract and divide `addss`/`addsd`/`subss`/`subsd`/`divss`/`divsd`, and their packed forms `mulps`/`mulpd`/`addps`/`addpd`/`subps`/`subpd`/`divps`/`divpd`, every lane by the scalar rule with the flags ORed across lanes, the rounding conversions to an integer `cvtsd2si`/`cvtss2si`, the square roots `sqrtsd`/`sqrtss` and their packed forms `sqrtps`/`sqrtpd`, and the packed narrowing `cvtpd2ps`; `docs/COVERAGE.md` lists all of them); the P1 roster excludes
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
- **Validation.** The differentially tested forms counted above are run
  against ACL2 x86isa on 179002 generated cases
  with zero unexplained disagreements. A disagreement is one field of one case
  (a register, a flag, RIP, a memory window). Two classes are explained:
  disagreements inside SDM-undefined regions, recorded as such per form; and
  2282 disagreements on a defined value, declared by vector and field, each with
  the independent source that agrees with this model (the SDM's text, a
  processor, or another public model). Agreement is evidence
  gathered by execution, never a theorem about the other model.
- **Refereed by a processor, not differentially (D330 onward).**
  615 more mnemonics are implemented that ACL2 x86isa refuses to execute or
  stalls on in the forms counted here, so no differential vector can exist for
  those forms. They began with
  `mulx`, the BMI group and `movnti`; the SSSE3/SSE4.1 shuffle, align, insert
  and extract mnemonics; the legacy packed-integer arithmetic; and the three
  SHA-NI SHA-256 mnemonics, whose rows also carry FIPS 180-4's "abc" block
  computed by a textbook SHA-256. 499 of the 615 are vector forms spelled
  with a leading `v` (VEX.128 or VEX.256, or EVEX where the mnemonic's row
  says so).
  Each is checked by
  `hwprobe/` —
  rows derived from the SDM's rules, run on hosted x86-64 runners'
  processors — and the model is pinned to most of those rows by `decide` (four
  EVEX sets have no pin; `TRUSTBASE.md` names them). The rows
  are chosen, not swept over the pre-states, and none is in the count of
  instructions above; `docs/COVERAGE.md` lists every one in its own table, and both counts
  here are read from it by `scripts/check_readme_snapshot.py`.

### What it does not cover — yet

- **Not in scope: an instruction form that [`docs/COVERAGE.md`](docs/COVERAGE.md)
  does not list.** That file is generated from the model's own tables. It names
  each mnemonic and its referee, with the operand shapes of the forms in its
  tables, and for AVX-512 the
  mnemonics claimed with an embedded broadcast, with embedded rounding, with
  `{sae}`, and with an opmask as their operand or result. The model steps some of
  these modifiers on more mnemonics than are claimed; no processor has read
  those, and `TRUSTBASE.md` gives the rule that admits them. The vector forms
  under a write mask have no table there yet: the ones claimed are the `POP`
  lists of `hwprobe/mk_evexkw_rows.py` and `hwprobe/mk_evexfk_rows.py`, and the
  masked stores of D579.
- **Whole classes that are out:** x87; AMD's FMA4 and XOP; the SHA-1
  instructions; paging, and segmentation beyond the FS and GS bases; privileged
  and system instructions, but for `cli`, `sti`, `pushfq` and `popfq`, whose
  rules by privilege level are modelled (D636), `hlt`, and six forms whose
  results are left open (`rdtsc`, `rdtscp`, `cpuid`, `xgetbv`, `rdrand`,
  `rdseed`): the model says which bits they write and not what they read, so
  two clock readings are not ordered here (D637); the delivery of
  interrupts, and exceptions beyond the faults named below; memory ordering and
  multi-threading; 32-bit and 16-bit modes.
- **How much of real code that leaves out** is counted in
  [`docs/DEMAND-CENSUS.md`](docs/DEMAND-CENSUS.md), over compiled user-space
  programs and the Linux kernel: how many instructions no row of the model
  credits, by class, with the most frequent of their names. In the user-space
  programs none of them is an SSE, AVX or AVX2 instruction, and most are x87.
  *(Until 2026-12-21 a list written by hand stood here. It still said "no FMA,
  no gather, no cross-lane permute" after all three had been modelled.)*
- **No decoder.** The syntax tree beside each differential vector is written by
  hand and its bytes come from clang, so "these bytes mean this instruction" is trusted, not
  proved. It is tested wherever a referee runs, because x86isa and a processor
  each decode the bytes themselves. A Lean decoder for the covered subset is a
  later phase. *(Until 2026-12-21 this file said that Intel XED decodes. No output of XED was ever used to decode; its tables referee one table of the model, D715.)*
- **Rows of the roster with no differential evidence, with the reason** — 21 of 525, and
  **nothing on that list is merely undone**:
  - 19 rows the oracle does not implement (the BMI group and `movnti`), so no
    differential evidence can exist for them. Measured by executing them, not
    read off a catalogue (`scripts/oracle_availability.py`). All of them are
    modelled — `mulx` since D330, the other nine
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
- **Faults and traps** are modelled as refusals of `step`, not as exception
  delivery. Among them are division by zero and quotient overflow; `ud1` and `ud2`; `int3`, a
  trap, so RIP is past it; a misaligned operand where the form demands
  alignment; a LOCK prefix where none is allowed; a reserved bit loaded into
  MXCSR; `hlt`, `cli`, `sti` and `incssp` as a user process meets them; `hlt` at
  ring 0, where the processor waits; a `popfq` of a value that sets TF or AC,
  or an `xgetbv` at ECX = 1, which are limits of the model and not faults;
  `xgetbv` of a register that does not exist; a branch or return to a
  non-canonical address; and a non-canonical address for the byte that a
  bit-string instruction touches.
  No other data access is refused because its address is not canonical (D418), and no
  access page-faults: the model's memory has a byte at every address.
  [`TRUSTBASE.md`](TRUSTBASE.md) says what else is assumed, such as SSE enabled.
- **Hardware co-simulation** against a real x86-64 processor, one instruction at
  a time, is planned and not yet run. Whole routines have been compared:
  SaltBench's run over twenty scalar primitives executed each routine on an
  x86-64 machine and in an earlier commit of this model, and for the twenty
  reference routines the two agreed on every test input. ACL2 x86isa is the only
  oracle the differential runs; the rows it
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
| `scripts/kernel_delta.py` | the kernel-time DELTA a change introduces, two trees profiled in one session, against a budget derived from batches measured on 2026-09-04 |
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
instruction AST, `step`, and characterization theorems for 41 of the 43 forms
tested over the twenty scalar mnemonics (`mov add sub and or xor cmp test shl shr
lea inc dec neg not push pop jmp jcc call`); `add` with an immediate and `shl` by
`%cl` had none.

**The P0 exit criterion is met:** one differential run against ACL2 x86isa —
**2924 cases, 0 unexplained disagreements**, every explained one inside the
undefined regions the SDM names. Evidence and findings in
[`docs/DIFFERENTIAL-P0.md`](docs/DIFFERENTIAL-P0.md); the run found a real model
bug (non-canonical branch targets) that nothing inside this repository could
have caught.

**P1 SEALED — 21 batches landed. P2 IN PROGRESS — 71 batches landed.** ⭐ **P1's AVAILABLE WORK IS ZERO**: every
remaining row either has no encoding or is refused by the oracle at every
pre-state (measured, `scripts/oracle_availability.py`). The roster stands at
**504 of the 525 rows** in [`p1/roster.tsv`](p1/roster.tsv) — which are 355 of
the 374 distinct MACHINE FORMS those rows describe, 149 of the rows being alias
spellings or narrowings of another (`jz` for `je`, `sal` for `shl`, `stos m` for
`stos -`) — differentially tested
against ACL2 x86isa on every batch:

```
1756 vectors · 91 pre-states · 179002 cases · 0 unexplained · 2282 declared oracle divergences · 0 oracle leaks
```

Every vector meets every pre-state, and some vectors have further cases of their
own, so there are more cases than vectors times pre-states.

⚠️ **THE AUTHORITATIVE LIST IS GENERATED, NOT WRITTEN HERE.**
[`docs/COVERAGE.md`](docs/COVERAGE.md) is emitted by
`lake exe x86lean-diff coverage` and carries the fidelity tier, the decode-trust
column and the undefined bits of every row in its tables; the AVX-512 and opmask
lists at its end give mnemonics only.

The batch, row, vector, pre-state, case and divergence counts of the snapshot
above are gated, by `scripts/check_readme_snapshot.py` in CI, against the generated
coverage table and the per-batch differential records; so are its three counts of machine
forms and alias rows, which `scripts/claimed_forms.py` derives. Until P1 batch 16 the counts
here were not gated, and they had
been wrong for four batches — 388 forms, twelve batches, 527 vectors — while
every other gate in the repository stayed green.

⇒ 🔑 The sentence that used to stand here said the numbers were "a snapshot" and
that the generated file "is the claim". That disclaimer is what made the
staleness invisible: it told every reader not to trust the figures, so nobody
checked them, and four batches went by. **A disclaimer is not a gate** — it
converts a wrong number into an expected one, which is strictly worse than
leaving it unqualified, because an unqualified wrong number still looks wrong to
somebody. See `docs/DECISIONS.md` D47. Per-batch evidence, including every
disagreement and every finding, is in `docs/DIFFERENTIAL-P*-BATCH*.md`, and
every design call that cost something is in
[`docs/DECISIONS.md`](docs/DECISIONS.md).

What P1's first twelve batches added, in one line each: the ALU forms at every operand shape and
width including read-modify-write to memory · ADC/SBB, whose result reads a
flag · every branch condition at rel8 and rel32, plus JRCXZ/JECXZ · SETcc and
CMOVcc (120 roster forms over two `step` cases) · the shifts, SAR and the four
rotates · the bit-test group · the width-changing and two-destination moves ·
the loop group and the flag-control singles · NOP/UD2/RETQ/LEAVEQ, including the
first form whose whole meaning is a FAULT.

**Refused rather than approximated**, each with its reason recorded: `bswap` at
16 bits (the SDM leaves the whole result undefined, so the
undefined-BIT oracle is the wrong instrument), and SHLD/SHRD on a 16-bit memory
operand with a count above 16 (the undefined result would land in memory). Two
shapes refused at first are modelled now: `xchg` at memory, since P2 batch 23
gave the model a LOCK vocabulary, and the bit-string `m,r` shape of
BT/BTS/BTR/BTC, since D331.
