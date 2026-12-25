# TRUSTBASE — what a theorem in x86lean depends on

## Axiom policy (the ruling of record, 2026-09-02)
- Every theorem in the main tier (everything outside the library `X86Native` and the test tree) depends on at
  most the three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `bv_decide`, `native_decide`, and anything that introduces `Lean.ofReduceBool` or a per-computation
  native axiom are CONFINED to (a) test executables and (b) the separately labelled library `X86Native`,
  which no module of the main tier imports (`scripts/check_tier_isolation.sh`, in CI). It holds two theorems, one
  of them by `native_decide`, so that the axiom gate can be seen to fire; no row of `docs/COVERAGE.md` rests on it. (Amended at P0: a separate `lean_lib` rather than a sibling module `X86.Native`,
  because a sibling module is one stray `import` away from the model tree while a separate library
  cannot be imported by accident. See docs/DECISIONS.md D7.)
- The CI gate is an ALLOWLIST of exactly the three names, checked per declaration. It is NOT a
  denylist of `Lean.ofReduceBool`: since Lean 4.29.0 each native computation is represented as its own
  auto-generated axiom, so a name-based denylist misses them. The gate is driven red-first with a
  deliberate `native_decide` before it is trusted.
- Since D625 the gate holds every module under `Tests/` to the same three axioms as well. The policy's permission for test executables stands, and no test module
  uses it: the processor pins are in those modules, and "kernel-pinned" says something only if no native axiom is under it.
- ✅ DRIVEN AT P0, and the trap is now MEASURED rather than inherited: on Lean 4.32.0-rc1 the
  `native_decide` in `X86Native.addByteZf_native` introduces the axiom
  `X86Native.addByteZf_native._native.native_decide.ax_1_1` — a per-computation name, NOT
  `Lean.ofReduceBool`. A denylist keyed on `Lean.ofReduceBool` passes that file in silence.
  `scripts/axiom_gate_selftest.sh` is the standing evidence that the allowlist fires.

## Decode trust
No decoder is part of this repository. The AST beside each differential vector is WRITTEN BY HAND, and its bytes and length
are clang's, assembled from the vector's own text and assembled again in CI (`scripts/check_encodings.py`). So "this
instruction's bytes mean this AST node" is TRUSTED, not proven, in two steps: that clang's bytes are the instruction the text
names, and that the AST is that instruction.

The second step is TESTED wherever a referee runs. x86isa decodes the bytes with a decoder of its own, and a processor
decodes them on silicon, so an AST for another instruction shows as a disagreement in every case where the two leave
different states, an undefined flag apart. A form that neither has run rests on the hand alone.

⛔ Until 2026-12-21 this section said that Intel XED produces the AST. No output of XED was ever used to decode (D639); its instruction tables referee the opmask widths of `X86/EvexElem.lean` (D715). The coverage
table's decode-trust column printed `XED (trusted)` until D654 and prints `hand-written (trusted)`.
A Lean decoder for the covered subset is a later phase.

The asm front end (`scripts/asm_front.py`, D297) sits on the same trust line, and there a
decoder does run, `objdump`'s: the front end maps the AT&T text an `objdump` prints (LLVM or GNU binutils) onto the AST, and takes
each instruction's length from the byte count the disassembler printed. So for a translated program,
"these bytes mean this text" is the disassembler's claim, TRUSTED. "This text means this AST node"
is the front end's claim, TESTED rather than proven: its selftest translates every differential
vector's own encoding and requires equality with the hand-written AST on the declared core, and
refusal everywhere else.

## The undefined-bit oracle
Where the SDM says a flag or result is undefined, the model draws the value from an oracle stream in
the state (a cursor and a `Nat → Bool`/byte stream). Theorems cannot learn the drawn value; the
nonvacuity check (two oracles, two results) is a test. This is the ACL2 x86isa `UNDEF` discipline.

## Atomicity is RECORDED, never verified (P2 batch 23)

`Ea.lock` records that a memory access is architecturally atomic — the `f0` prefix, or `xchg`'s
implicit LOCK. **It is not a claim that this model verifies anything about concurrency.**

A single-step, single-threaded semantics has no observation that distinguishes an atomic
read-modify-write from a non-atomic one: `lock addq %rcx, (%rbx)` and `addq %rcx, (%rbx)` compute
the same state transition here, and every differential case agrees with the oracle either way.
What the vocabulary buys is the ability to SAY the property, which is what D25 said the model
lacked when it declined `xchg` at memory — and the ability to enforce the SDM's rule about where
the prefix is legal, which is observable (a `lock` on a form the manual does not list is #UD, and
the `refused` channel compares it).

⇒ **The trust boundary, stated plainly:** a reader may rely on this model for what a locked
instruction COMPUTES and for WHICH forms accept the prefix. A reader may not rely on it for
memory ordering, for interleaving with another thread, or for anything a memory model would have
to say. Multi-threading and memory ordering are v0.x non-goals (plan v1 §1), and this field does
not quietly change that.

## Which referee reads which privilege level (T1 of system mode, D636)

`pushfq`, `popfq`, `cli`, `sti` and `hlt` depend on the privilege level, and no one referee reads all of it:

- **Ring 0** is x86isa's, through the differential, for the first four. It answers them as ring 0 does and never reads the level.
  `hlt` at ring 0 rests on the manual: both models stop there, and the comparator compares nothing after a stop.
- **Ring 3 with IOPL 0**, where every user process runs, is the processors' (`hwprobe/t1_probe.c`, and `hwprobe/hlt_probe.c`).
- ⛔ **Ring 3 with IOPL 3, and rings 1 and 2, have no referee.** x86isa writes IOPL whatever the ring, and Linux has given no
  process a real IOPL since 5.5. The model's rules there are the manual's, held by pins alone.

Three things are taken as given or left out: CR4.PVI is 0 (with it, `cli` and `sti` at ring 3 write VIF in place of the fault);
STI's inhibition of interrupts for one instruction is not represented; and `popfq` of a value that sets TF or AC is refused,
because the model has neither the trap nor the alignment check that would follow.

## A drawn result is a frame, never a value (T2 of system mode, D637)

`rdtsc`, `rdtscp`, `cpuid`, `xgetbv`, `rdrand` and `rdseed` read something outside the state. The model draws what they read from
the oracle, so what is claimed is the frame: which registers change, at what width, the zeroed upper halves, the flags, RIP, and that
nothing else moves. A theorem about a program that runs one holds for every answer the machine could give. ⛔ It follows that:

- two `rdtsc` are not ordered, so the model allows time to run backwards;
- two `cpuid` of one leaf may differ, so no proof can follow a program through its dispatch on `cpuid`;
- a proof that needs either takes it as a hypothesis about the oracle.

The comparator excuses a drawn part and nothing above it (`rax.lo32`), so a kept upper half is a disagreement. x86isa runs `rdtsc`,
`cpuid` and `rdrand`; its `rdrand` writes RSI whatever the operand is (at our pin; mended since, `acl2/acl2` be6b604fc7, 2026-12-22), so the vectors name `%rsi`, and every other operand rests on the
processors (`hwprobe/t2_probe.c`), as `rdtscp`, `rdseed` and `xgetbv` do. Taken as given: CR4.TSD = 0, CR4.OSXSAVE = 1, `cpuid`
enabled at ring 3, and a processor that has each feature.

## SSE availability is ASSUMED, never modelled (P2 vector wave, batch 1)

Real hardware raises `#UD` on every SSE instruction when `CR4.OSFXSR` is 0 — the bit by which an
operating system declares it has FXSAVE storage and an SSE-exception handler. **x86lean does not
model that check.** `X86/State.lean` has no control-register file; the model computes a vector
form's result unconditionally, as though the OS had already enabled SSE.

The oracle is CONFIGURED TO MATCH rather than left to disagree: `scripts/x86isa_driver.lisp` sets
`CR4 = 0x600` (`OSFXSR | OSXMMEXCPT`) in the pre-state of every differential case, so both sides
answer the same question. Before this batch it passed `nil`, and x86isa refused every SSE form
exactly as hardware would — a disagreement about the machine's CONFIGURATION that would have been
read as a disagreement about its SEMANTICS.

⇒ **The trust boundary, stated plainly:** a reader may rely on this model for what an SSE
instruction COMPUTES on a machine where SSE is enabled — which is every 64-bit OS in ordinary use.
A reader may NOT rely on it to decide whether a given instruction faults on a machine where it is
not: this model will happily compute a result where hardware raises `#UD`. Modelling the
availability check means adding CR4 to the state, and that is not free (D71 measured what a `Cpu`
field costs every record proof); it is a v0.x non-goal until something needs it.

⚠️ The configuration is GATED, not asserted: `scripts/check_driver_cr4.py` runs SSE forms through
`x86l-run-case` under the shipped driver and under a driver whose `*x86l-ctrs*` is planted back to
`nil`, and requires that they execute in the first and refuse in the second (D86).

## MXCSR: every exception MASKED, no DAZ, no FZ (sub-group B0, D266)

`Cpu.mxcsr` holds the SSE control/status register. The landed floating-point forms OR the sticky
exception flags they raise into it (`Cpu.withSimd`), and the differential compares each flag.
**Two things are assumed, not modelled, and the second point belongs to the first:**
- **Every exception is masked.** An instruction that would raise an UNMASKED exception refuses
  (`byDesign`) instead of delivering `#XM`: no handler is modelled, and no MXCSR at the trap. x86isa halts
  there too. The differential compares that refusal in 24 cases, a signalling NaN with IE alone unmasked at
  24 scalar and packed arithmetic forms (D730), and for no other exception. For underflow the processors have
  been asked: a tiny result traps, an exact one too (`hwprobe/tiny_probe.c`, D657; the model since D658).
- **A flag that is already set beside a clear mask stops nothing here,** as the SDM says (Vol. 2A, LDMXCSR):
  only an exception that the instruction itself raises does. ⛔ x86isa differs: it stops there at ADD, SUB, MUL,
  DIV, SQRT, CVTSS2SD and CVTSD2SS with an exact result (D735, D736), so no case of the differential can ask it. Eleven
  rows of `hwprobe/mk_rows.py`, the ones named `_pending003f`, put it to the processors.
- **DAZ and FTZ are clear.** A SIMD floating-point form refuses (`byDesign`) when either bit is set,
  because no flush rule is modelled (D432). Two families do not refuse. VFPCLASS reads DAZ and obeys it
  (D588). The approximate reciprocals RCPPS, RCPSS, RSQRTPS and RSQRTSS, with the packed forms' VEX twins, read
  neither bit and compute: their rule takes a denormal source as zero in every case (D449). No processor row of theirs was
  read with either bit set.
- **LDMXCSR bit 17 is vendor-dependent and refused.** Loading an MXCSR value whose only reserved bit
  is bit 17 (`#GP(0)` on Intel; AMD's `MisAlignSse` where `CPUID 8000_0001h ECX[7]` is set) halts
  (`unimplemented`, D432 §9).

**RC is READ, since sub-group B1 (D268):** `mulss`/`mulsd`, and since B2 (D271) `addss`/`addsd`/`subss`/`subsd`/
`divss`/`divsd`, round under MXCSR bits 13–14, and every
pre-state index meets all four modes. Tininess is detected AFTER rounding, the rule x86isa and both
processors below follow.

The pre-states vary RC and preset the sticky bits (never OE: x86isa reads a preset OE as a
conversion's overflow, D266 §4); the masks stay set but for D730's 24 cases, and DAZ/FZ stay clear. A reader may
rely on the flags a form raises under those conditions; of an unmasked exception, on the refusal at those 24 cases
and on what the two points above name; and on nothing about DAZ/FZ.

## Memory is TOTAL: no access here page-faults (written down at Z2-3b, D579)

`Mem` (`X86/Memory.lean`) answers a read and takes a write at every one of the 2^64 addresses. No form in this model
raises a page fault, and nothing in it says which addresses a program may touch. Every entry that added a memory form
relied on this, and this file did not say so until D579 cited it here and found it missing.

⇒ **The trust boundary, stated plainly:** a reader may rely on this model for what an access reads and writes when every
byte it needs is mapped with the rights it needs. A reader may NOT rely on it to decide whether an access faults.

Nor does it say that a data address is legal. `step` asks whether an address is canonical in two places: the target of a branch or a
return (D9), and the byte that a bit-string instruction touches (D331). Every other data access is computed at whatever address it has,
where a processor raises `#GP` or `#SS` on a non-canonical one (D418). Two theorems of `Tests/Coverage.lean`
(`segmentedAddressesAreCanonical`, `stackAddressesAreCanonical`) keep the differential's segmented operands and its implicit stack
addresses canonical. For its other operands no theorem says so, and x86isa would be the first to refuse one.
Nor is the address of the NEXT instruction checked: an instruction that ends at the last canonical byte completes here and leaves RIP outside
the range, where x86isa refuses the instruction (D680). What the next fetch does is not in this model.

Under an opmask, the bytes an access needs are its SELECTED elements' for the masked moves: on silicon an element the mask
leaves out may lie on a page with no access, and the move completes as the model says. Set CA reads it for
`vmovdqu8/16/32/64`, stores and loads, at three lengths (24 rows that run, beside 24 that select one element there and
take the page fault). It is not read for any other masked form with a memory source, and the SDM's exception types marked
NF suppress no fault.

A gather or a scatter is many accesses, and on silicon any selected element may fault after lower ones have completed. The
processor then delivers the fault with those elements' work done and their opmask bits cleared, and the restarted
instruction does the rest. The model has one step and no state in between. Set CC reads the two facts that step rests on,
on an Intel and an AMD part: the fault delivered is the lowest selected element's among those that fault (16 rows), and
an instruction whose page is mapped by the handler and which is then restarted ends in the state of one uninterrupted
step (16 rows). ⛔ A reader may NOT take from this model what a fault handler, another thread or a device sees between the
two.

## MAXVL = 512: the ZMM upper bits are state (Z1-0, D481), class B's fifteen EVEX forms (Z1-2, Z1-3; D483, D484), and class A's families A1 to A8 (Z1-4 to Z1-10; D485, D487, D488, D489, D490, D492, D493, D494), and class C's families C4, C3, C1, C2, C5, C6, C7, C8, C11a, C11b, C11c, C9, C10a and C10b (Z3-C4, Z3-C3, Z3-C1, Z3-C2, Z3-C5, Z3-C6, Z3-C7, Z3-C8, Z3-C11a, Z3-C11b, Z3-C11c, Z3-C9, Z3-C10a, Z3-C10b; D522, D525, D526, D527, D529, D531, D532, D534, D536, D537, D538, D540, D542, D543)

`Xmms.zhi` holds bits 511:256 of ZMM0-15 and `Xmms.zext` all of ZMM16-31. A VEX.128 or VEX.256 write zeroes its
register's bits 511:128 or 511:256, and a legacy SSE write keeps them, the rule of an AVX-512 machine (SDM Vol. 1
§14.1.2 at MAXVL = 512). Until Z1-0 the model's VEX claims were true for MAXVL = 256, an AVX2 machine (D341).
**Declared, not modelled:** every EVEX form but class B's fifteen (D483: `vmovdqa32/64` and `vmovdqu32/64`, set AT;
D484: the eight logic spellings, `vinserti32x4`, `vextracti32x4`, `vbroadcasti32x4`, set AU), its two byte and word moves
(D578: `vmovdqu8` and `vmovdqu16`, set BZ) and family A1's 56 (D485:
the `vbinApply` kinds, each an EVEX spelling of a VEX.256 row computed per 128-bit lane, set AV) and family A2's 13
shifts (D487: `vshiftApply`, `vshiftvApply`, `vshiftdqApply` per 128-bit lane, an xmm or m128 count being ONE count,
bits 63:0, for every lane; VPSRAQ is class C and halts; set AW) and family A3's 3 moves (D488: D483's arms at
`EvexMovKind` `ups`, `aps` and `ntdq`, the last a store only, `aps` and `ntdq` aligned at their length; set AX) and
family A4's 6 broadcasts (D489: `bcast sz` on every lane, from an xmm register 0-31, from memory or, EVEX-only, from a
GPR; set AY) and family A5's 13 in-lane imm shuffles, dups, abs and clmul (D490: the VEX.256 rows' own lane functions,
one imm8 for every lane except VSHUFPD's imm8[2i+1:2i]; set AZ, which also needs VPCLMULQDQ) and family A6's 4
cross-lane permutes (D492, NOT lane reuse: VPERMQ/VPERMPD by imm8 are VEX.256's `vpermqApply` on each 256-bit half, and
the variable VPERMD, VPERMPS, VPERMQ and VPERMPD are one fold, `vpermvAux`, over len/w elements, index from EVEX.vvvv;
no EVEX.128 form; set BA) and family A7's 12 widening moves (D493, NOT lane reuse: all 12 VPMOVSX/VPMOVZX kinds at
every length on one fold, `vpmovxAux512`, the source's elements in order; set BB) and family A8's 49 FP kinds (D494:
VADDP/VSUBP/VMULP S/D, the 36 packed FMA3 kinds and the 7 packed conversions, MXCSR.RC read and the sticky flags the OR
over every lane; lane reuse but the widening and narrowing conversions, one fold `cvtpkEvex`; VDIVPS/VDIVPD came later, with D597;
an unmasked exception and MXCSR.DAZ/FTZ refuse, as at VEX; set BC; `docs/COVERAGE.md`'s `EVEX lane:` line names them
all) and class C's family C4 (D522: 15 VEX.128-only mnemonics at EVEX.128 by seven `EvexOp` arms, each its VEX.128
twin's meaning with bits 511:128 zeroed, and at registers 0-15 its twin by `rfl`, `X86.C4.*_lo`; set BD, whose probe
also reads RAX and R9 and runs vmovq's two memory forms in both assemblers' encodings, D522 §11; the `EVEX 128:` line
names all 15) and class C's family C3 (D525: 25 mnemonics by twelve `EvexOp` arms over three spelling types: the 128-bit
block moves under their other spellings, each its i32x4 arm at EVEX.256 and .512 by `rfl`, `X86.C3.*_eq`; the same moves
on a 256-bit half at EVEX.512 over `zhalf`/`zhalves`; the block shuffles, one function of the lane index, `shufLane`; set
BE, every row derived twice; `siliconTable` rows carrying class B's EVEX token) and class C's family C1 (D526: the VNNI
dot products `vpdpwssd` and `vpdpbusd` by two `EvexOp` arms over `EvexDpKind`, the destination read as the
accumulator; vpdpwssd's lane IS `vpaddd` of the accumulator and `vpmaddwd` of the sources by `rfl`, `X86.C1.dpLane_wssd`;
set BF under CPUID AVX512_VNNI, every row derived twice, the second derivation of vpdpwssd being set AV's own two
textbooks composed) and class C's family C2 (D527: the 14 full-width variable permutes by four `EvexOp`
arms; vpermb and vpermw ARE D492's `vpermvAux` at widths 8 and 16, `X86.C2.permbw_eq` and `permv_eq`; the
two-table forms one new fold, `vperm2Aux`; set BG under CPUID AVX512_VBMI, every row derived twice) and class C's
family C5 (D529: `vpternlogd` and `vpternlogq` by two `EvexOp` arms, one truth table `ternlogAux` over every bit,
eight minterms; `X86.C5.ternlogAux_getLsbD` proves the SDM's per-bit rule and `ternlog_d_eq_q` that, without a mask,
the two spellings take the same step; set BH, every row derived twice, each vpternlogq row a vpternlogd twin) and
class C's family C6 (D531: `vpshld{w,d,q}` and `vpshrd{w,d,q}` by two `EvexOp` arms over a width and a direction,
one new function `shdLane`, the SDM's concat as written, at n = imm8 mod w; `X86.C6.shdLane_left`/`shdLane_right`
prove it equals the or-of-shifts for every width and count below it; set BI under CPUID AVX512_VBMI2, every row
derived twice) and class C's family C7 (D532: the eighteen down-converts by two `EvexOp` arms, to a register and as a
store, one element function `dnLane` over truncation, signed and unsigned-source saturation and one fold;
`X86.C7.dnLane_ssat_dw`/`_wb` prove its signed saturation IS packssdw's and packsswb's; set BJ, every row derived
twice, every edge of every width pair run) and class C's family C8 (D534: the variable word shifts by one `EvexOp`
arm over `vshiftvAt`, the dword rows' rule with the width a parameter, `X86.C8.vshiftvAt_32` proving it IS
`vshiftvApply` at 32; the immediate rotates by two arms over Lean's `rotateLeft`/`rotateRight`,
`X86.C8.rotLane_left`/`_right` proving the SDM's or-of-shifts; set BK, every row derived twice, every named count and
imm8 run) and class C's family C11a (D536: `vpmullq` by Lean's `BitVec` product, `X86.C11a.mullqLane_toNat` its low
quadword; `vpmultishiftqb` by a rotation's low byte, `X86.C11a.mshiftByte_bit` the SDM's cyclic field bit by bit; set BL
under AVX512_VBMI, every row derived twice) and class C's family C11b (D537: `vgf2p8affineqb` by the SDM's `affine_byte`
as written, a parity of matrix rows, `X86.C11b.gfAffine_identity` the identity matrix over all 256 bytes; set BM under
GFNI, every row derived twice) and class C's family C11c (D538: `vpconflictd` by the SDM's two loops over the WHOLE
vector, `X86.C11c.conflictVec_distinct` that distinct dwords give 0; `vplzcntd` by the SDM's count, `X86.C11c.lzcnt32_pow`
that 2^n gives 31 − n; set BN under AVX512CD, D538's EBX guard, every row derived twice) and class C's family C9
(D540: `valignq` by the SDM's 2VL-bit shift over the WHOLE concatenation, `X86.C9.qwordAt_alignqVec` every quadword
for every k ≤ 8 and every shift; set BO under set AT's four features, every row derived twice) and class C's family
C10a (D542: `vrndscalepd` at scale 0 by VROUNDPD's lane on every quadword; set BP in set BC's FP frame, every row derived twice;
every other scale came later, with D596) and class C's family
C10b (D543: `vrcp14pd/ps` and `vrsqrt14pd/ps` on the T-bound tier at the SDM's strict 2^-14, binary64 and binary32,
`X86.Bound14`'s four `…Canon_within` theorems, a denormal above the very-small row and VRCP14's underflow region halting,
`X86.C10b.bound14_halts`; register sources only; set BQ refereed by a RANGE in set BC's frame, its regions derived
twice) and Z2-8's exponent extracts (D584: `vgetexpps` and `vgetexppd`, floor(log2 |x|) exact, a NaN's sign kept; set CD in
set BC's FP frame, every element derived twice) and Z2-10's minima, maxima and mantissas (D586: `vminps/pd` and `vmaxps/pd` by the VEX
rows' lane, `vgetmantps/pd` exact at every imm8[3:0]; set CF in the same frame, 642 rows on three Intel and two AMD models) and the last arithmetic (D595: `vpmaxud`, set CM, 198 rows; D596: `vrndscaleps/pd` at every
scale, `vreduceps/pd` and `vrangeps/pd`, set CN, 868 rows; D597: `vscalefps/pd` and `vdivps/pd`, set CO, 369 rows; every row derived twice and read on Intel and AMD
parts. Processors refuted two sealed rules on the way, when VREDUCE raises PE and whether VSCALEF raises DE, and the sets were corrected to the processors' answer),
each at the EVEX lengths the SDM defines for it and registers 0-31, unmasked, refereed by silicon
alone; every masked spelling but Z2-3b's (D579, below), Z2-12's (D589: `Op.evexkm`, embedded rounding, `{sae}` or a broadcast under a write mask, the
modifier's own step and then Z2-3a's select, no flag written whatever the mask selects, a broadcast that would write one HALTING
(`X86.Z31.evexkm_flagged_bcst_halts`), and a modifier with an opmask on a form with no vector-register destination halting (`unimplemented`, D589); set CH, 580 rows on two Intel and two AMD models), Z2-13's (D594: `vaddps/pd`, `vsubps/pd` and `vmulps/pd` under a write mask with no modifier, the sources' masked-off elements zeroed first, which raises nothing for these three and would for a division, `X86.Z33.zeros_are_silent`; set CL, 432 rows on two Intel and two AMD models) and Z2-3a's (D571: `Op.evexk`, the unmasked arm's result selected per element against the destination's old value, merge, or zero, `{z}`, at the element-width table's mask width; a register destination and an arm that enters no `withSimd` only; set BW, its 52 layer rows pinned by `decide` and its 362 width rows, one pair per credited mnemonic, held on an Intel and an AMD part), `{sae}` alone on any mnemonic but six, D585's compares, D586's six and D596's five (`vrndscaleps`, `vreduceps/pd`, `vrangeps/pd`) (D584: `Op.evexs`, the register arm at EVEX.512 run on an MXCSR view with every exception masked and RC kept, then MXCSR restored; set CD, 152 rows, held on three Intel and two AMD parts; `vrndscalepd`'s `{sae}` is not among them: set CN reads it), and every form that reads or writes the opmask registers but the moves, logic and flags, the results into a mask, the selects, the gathers and the scatters (k0-7 is state since Z2-0, D566: `Cpu.kmask`; since Z2-1, D567, `kmovb`/`kmovw`/`kmovd`/`kmovq` between k registers, GPRs and memory, `stepKOp`, refereed by silicon alone, set BU, 60 rows; since Z2-2, D569, `kand`/`kandn`/`kor`/`kxor`/`kxnor`/`kadd`, `knot`, `kshiftl`/`kshiftr`, `kunpck`, `kortest` and `ktest` at every width the SDM defines, refereed by silicon alone, set BV, 237 rows on three Intel and two AMD models (D590); since Z2-4a, D573, the results into a mask, `vpcmp[u]` with an imm8 predicate, the named `vpcmpeq`/`vpcmpgt`, `vptestm`/`vptestnm` and `vpmov*2m`, a k destination written below len/w and zeroed above, under a write mask or none, `stepKCmp`, refereed by silicon alone, set BX, 180 rows, all of them read on two Intel models and one AMD model, and the 159 older ones on three Intel and two AMD models, a broadcast compare excepted; since Z2-9, D585, the
floating-point compares `vcmpps`/`vcmppd` at all 32 predicates, the VEX rows' lane on every element, MXCSR's flags the OR over the
length, plain and with `{sae}` (no flag written, no #XM), a write mask HALTING (`X86.Z29.fcmp_masked_halts`), set CE, 444 rows on
three Intel and two AMD models; since Z2-11, D588, the bit shuffle `vpshufbitqmb` and the FP classes `vfpclassps`/`vfpclasspd`, plain and under a write mask,
VFPCLASS reading MXCSR.DAZ where every arithmetic form halts on it, set CG, 368 rows on two Intel and one AMD model; since Z2-13, D592, an integer compare or test of doublewords or quadwords and such a blend with an embedded broadcast (`Op.kbcst`, the form's own step on a memory view holding the one element replicated, as `Op.evexb`'s; a floating-point compare or `vfpclassps`/`vfpclasspd` with an embedded broadcast HALTS (`X86.Z32.kbcst_fcmp_halts` and `unimplemented`, D592)), set CJ, 465 rows, and, D593, the compressions `vpcompressd/q` and `vcompressps/pd` to a register, set CK, 152 rows, both on two Intel and two AMD models; since Z2-5a, D574, the selects, the blends `vpblendm{b,w,d,q}`/`vblendmp{s,d}` (element j from the second source where the write mask's bit j is set, every element without one, else from the first source or zero under `{z}`) and the masks into a vector `vpmovm2*`/`vpbroadcastm*`, `stepKSel`, refereed by silicon alone, set BY, 62 rows on two Intel models and an AMD EPYC 9V45, a broadcast blend excepted; since Z2-3b, D579, the masked stores of the eight EVEX moves that take an opmask, element i of memory written where bit i is set and left as it was where it is clear, `stepEvexMask`'s `.store` branch, and the alignment rule of every masked move, `EvexOp.maskAlign`: an aligned kind at a misaligned address is #GP exactly when its mask selects an element; refereed by silicon alone, set CA; since Z2-7, D581, the eight EVEX gathers and the eight scatters, which exist only under an opmask: each selected element at an address of its own, a gather's unselected elements kept and its destination zeroed above them, a scatter's elements written from the lowest up, the whole opmask register zero at the end, `stepEvexGather` and `stepEvexScatter`, refereed by silicon alone, set CC, 416 rows on an Intel Xeon 6975P-C and an AMD EPYC 9V45 and 9V74; every other masked form but Z2-3a's is wave Z2's).
⛔ *This read "but the moves, logic and flags and the results into a mask" until Z2-5a.* ⛔ *This read "but the moves, logic and flags" and "every masked form but Z2-3a's" until Z2-4a.* ⛔ *This read "every masked spelling, `{sae}` alone" and "every masked form is wave Z2's" until Z2-3a.* ⛔ *This read "but the four moves … every other k form is wave Z2's" until Z2-2.* ⛔ *This read "and the opmask register (k0-7 is wave Z2's)" until Z2-0.* ⛔ *This read "no EVEX-encoded form …
and no form that reads or writes ZMM16-31" until Z1-2.* The differential compares bits 511:256 of ZMM0-15 on both sides (`zmmhiN=`). ZMM16-31 are not in the
record; `vzeroall` and `vzeroupper` keeping them is a theorem (`z1_vzeroall_keeps_zext`, `z1_vzeroupper_keeps_zext`).
**Stepped on more forms than a processor has read: embedded rounding and broadcast.** `Op.evexr` (D557: the unbroadcast register arm at
EVEX.512 run under the instruction's rounding control on an MXCSR view with every exception masked, the input's MXCSR then restored,
so no flag is written) steps `{er}` on every form `EvexOp.erOk` admits, 49 mnemonics. Processors have read 24: the 20 of Z4-R
(set BS, 480 rows, on an Intel and an AMD part) and D597's four (`vscalefps/pd`, `vdivps/pd`, set CO). The other 25, 24 FMA3
spellings and `vcvtps2dq`, have no referee, and `X86/Coverage.lean` says so in each of their rows. `Op.evexb` (D556: the element at
the address replicated over a memory view and the unbroadcast arm run unchanged) steps `{1toN}` on every memory form that has a
broadcast width in `EvexOp.elem`. Credit and the unmasked sets BR (400 rows, on an Intel and an AMD part) and CM cover the 20
mnemonics of `evexBcstTable`; on every other, `vaddps` and `vporq` among them, no processor has read the answer. `Op.evexkm`
steps some of these under a write mask too.
⛔ *Until the review of #285 (D630), the list above named `{er}` "on any mnemonic but the 20 of Z4-R and D597's four" and `{1toN}`
"on any mnemonic but the 19 of Z4-B and D595's `vpmaxud`" as declared and not modelled. Both compute on more forms than that.*

## What is validated, not proven
Agreement with ACL2 x86isa is EVIDENCE gathered by execution (the differential runs recorded in
`docs/DIFFERENTIAL-*.md`), never a theorem about that system.
Where the two differ on a DEFINED value, the difference is declared in `knownDivergences` (`Main.lean`), by vector, field and pre-state,
and both values are computed a second time from the pre-state (`scripts/check_declared_values.py`, D673), with the independent source that agrees with this model. README's status block has the number of these differing fields over the main table's cases
(a case can differ in several), and `scripts/check_readme_snapshot.py` holds it to the newest record. A declared entry that stops diverging fails the run, as an undeclared difference does.
⛔ *This paragraph read "Agreement with ACL2 x86isa, with K, and with real hardware is EVIDENCE
gathered by execution (differential and co-simulation runs recorded per form)" until 2026-09-12.*
**Two of its three sources have never been run:** K is READ — for coverage, and to arbitrate a
disagreement, as each `knownDivergences` entry's source field shows — and has never been executed by
this project; no hardware co-simulation of `step`, one instruction at a time, has been run (`docs/COSIM-DESIGN.md` is a design; whole
routines have been compared with a processor, in SaltBench, and README says what that run was). A policy
sentence that names evidence categories reads as a statement that the evidence exists.
⚠️ *Since 2026-09-17 processors HAVE been read, and for rules rather than for this model:* (A processor, or a number
of models, named on this page is what the decision beside it read, with the rows as they were then. Which processor has
read which set, by the rows as they stand, is in `hwprobe/READINGS.tsv`.)
`hwprobe/` ran 174 SDM-derived rows on an AMD EPYC 7763 (D266 §5) and on an Intel Core i7-8700B
(D267 §10), and both agreed with all of them; with B2's 110 add, sub and divide rows added, both read
all 284, their outputs byte-identical (D269). B3's 77 `cvtsd2ss` rows make 361, read with byte-identical outputs on
the EPYC, the i7-8700B and an Intel Xeon Platinum 8370C (D272). ubuntu-latest drew the Xeon on one run and the EPYC on
another, so the processor belongs to a RUN, not to the runner label. B4's 127 integer-conversion rows make 488, read with
byte-identical outputs on the EPYC and the i7-8700B (D274). The 155 rows the differential cannot carry are kernel
pins in `Tests/Anchors.lean` (D267 §2, D268, D271, D273), so for those rows the model is checked against rules
processors confirmed (two for B0–B2's rows, three for B3's). That is still not a co-simulation of `step`.
⚠️ *Added 2026-12-08 (paper's read, NOTE 2): the paragraph above stops at D274.* From D330 on, whole waves of
forms that x86isa refuses to execute or stalls on are refereed by processors ALONE: rows derived from the SDM's
rules, run by `hwprobe/` on hosted x86-64 runners, with the model pinned to the same rows by `decide` in the
`Tests/Anchors*.lean` units, but for five EVEX sets that no unit pins: BW-W, CP and CS (forms under a write mask, D571
and D608), CB (the EVEX forms at registers 0-15, D580) and CW (forms that had one row, asked again, D771: its pins are owed); and but for 48 rows of set CA, which fault at a guard page or stop short of one (D579),
and 48 of set CC, its order, resume and EVEX.b rows (D581): memory here is total, a step is whole, and set CC's EVEX.b rows were pinned before
`Op.evexkm` (D589) could spell them; it halts them. Sets BR and BS are pinned on a declared half of their rows (BR at two of four offsets,
200 of 400; BS at registers 17-19, 240 of 480), and set BQ's 69 rows with a halting lane are not pinned. What the kernel holds of the masked ones is two theorems
about the model, that a masked step is a select of the unmasked step (`d612_masked_is_a_select` and
`d612_masked_mod_is_a_select`), and the pins of the unmasked forms; of CB's, the pins of the same step at registers the
other sets name. That the processor's masked step is that select too is what those sets read on silicon. For those forms a processor, not x86isa, is the only referee, and still for rules
rather than for `step`. README's "Refereed by a processor, not differentially" counts them, from `docs/COVERAGE.md`.
Ten sets have their rows written by hand in C, or taken from a differential run (`BY_HAND` in `scripts/harvest_readings.py`). No generated unit pins those rows; what the kernel holds of their forms is in theorems written by hand.

## What the public numbers rest on besides the model
A theorem rests on the kernel and the three axioms. The counts in `README.md`, `docs/COVERAGE.md` and `docs/EVIDENCE.md` rest also on programs and tables of this repository:

- **The axiom gate** (`AxiomGate.lean`, `scripts/axiom_gate.sh`) reads the libraries `X86` and `Tests`. It does not read `Main.lean`, which runs the differential, nor `X86Native`. It asks which axioms a proof uses.
  `@[extern]` and `@[implemented_by]` are none: they would leave each theorem as it is and give the compiled model, which the differential runs, another meaning. The tree has neither, and
  `scripts/check_flag_vecs.py` refuses one in the files that `step` is built from.
- **One rule writes the expected row and its pin.** `hwprobe/mk_*_rows.py` derives what a processor must give, and `hwprobe/mk_*_anchors.py` writes the same rows as theorems. A wrong rule is found by the
  processor. A field that neither the probe nor the pin compares is found by nobody.
- **Tables kept by hand.** `X86/Coverage.lean` says what is claimed of each instruction, `Tests/Vectors*.lean` which cases the differential runs, `p1/roster.tsv` what is on the list, and
  `scripts/oracle_revision.txt` which x86isa is asked. Gates ask whether these agree with each other and with the runs. Whether a sentence in them says the right thing is for a reader.

## Kernel cost
Kernel time is measured in CI and gated at a registered ceiling; a blowup on a composite is a stop
condition, posted, never worked around by defeq.

P0 MEASUREMENT (`scripts/kernel_cost.py`, the §3.3 measurement): **606 ms of kernel (type-checking)
time across the whole development**, 18 modules, on the three-axiom route. The measurement is
reported, not obeyed — the axiom base was fixed by ruling, not by this number. Ceilings are
registered per module at 3x baseline with a 50 ms floor (docs/DECISIONS.md D8).
