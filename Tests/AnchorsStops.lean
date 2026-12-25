/-
# Tests.AnchorsStops — D655 (row 395): a theorem for each stop of `step` that no other holds

`step` stops with a reason: `.illegalOperands` (no encoding, or one that is #UD in every state), `.unimplemented` (an
instruction that this model does not have) or `.byDesign` (the instruction's meaning is to fault). A stop that nothing
states can be turned into a step, or lose its reason, and every gate stays green. paris-gemini's census (its items 28
and 33) found 59 of them: 57 can be reached, and the two others stand behind a condition that all 87 kinds meet
(`vexbin_every_kind_taken`, D638 §4). That census counted reasons. Several stand at more than one place, so the places
that share a reason have their own rows: a red names the place.

D665 (row 404): `scripts/check_stop_reasons.py` asks that of every stop of the model now, and the `d665_` theorems are the 27 that it found: a stop
that other theorems hold as a stop (`.stopped = true`) and whose reason nothing stated.

Each row is an instruction and the reason. The claim is of EVERY live state (`{ s with ms := none }`), and of the whole
of it: the step leaves it as it was and halts it, so a stop that has already written a register or moved RIP is refused
too. (A pin at one state would not do: in the default state a stop that first writes a zero looks like one that writes
nothing.) One stop does move RIP first, and has a theorem of its own below; the unmasked exception depends on the
operands, and is one state.

LANE. Personal lane, public sources only.
-/
import X86

set_option maxRecDepth 100000

namespace X86.Tests.Stops
open X86

/-- Every instruction of the list leaves `s` as it was, but for the halt with the reason beside it. -/
def StopAt (s : Cpu) : List (Instr × MsErr) → Prop
  | [] => True
  | (i, e) :: r => step i s = s.halt e ∧ StopAt s r

/-- 9 instructions that exist and that the model does not have. -/
theorem d655_not_modelled (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.vex (.vexparithm .div false .x0 .x1 { base := some .rbx }), 5⟩,
      .unimplemented "vdivps/vdivpd m128: a VEX memory twin not taken (D361, D434)"),
    (⟨.vex (.vexparithm256 .div false .x0 .x1 { base := some .rbx }), 5⟩,
      .unimplemented "vdivps/vdivpd m256: a VEX.256 memory twin not taken (D361, D434)"),
    (⟨.vex (.vexbinm .minps .x0 .x1 { base := some .rbx }), 5⟩, .unimplemented "vminps m128: a VEX memory twin not taken (D342)"),
    (⟨.vex (.vexbinm256 .maxps .x0 .x1 { base := some .rbx }), 5⟩, .unimplemented "vmaxps m256: a VEX.256 memory twin not taken (D350)"),
    (⟨.evex (.bin .xor .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩, .unimplemented "vpxor: no EVEX register-file form modelled (D485 §3.2)"),
    (⟨.evexkm .k1 false .bcst (.ext32x4m .l512 { base := some .rbx } (.lo .x1) 0), 7⟩,
      .unimplemented "vextracti32x4: a modifier and an opmask on a store, a narrowing move, a gather or a scatter is not modelled (D589)"),
    (⟨.evexk .k1 false (.ext32x4m .l512 { base := some .rbx } (.lo .x1) 0), 7⟩,
      .unimplemented "vextracti32x4: an opmask on a form without a vector-register destination of its own width is not modelled (D579)"),
    (⟨.pcmpstr .istri 0xFF .x0 .x1, 6⟩, .unimplemented "pcmpistri imm8 255: outside D438 F3 (A)'s demanded subset"),
    (⟨.evex (.shifti .sra .w64 .l512 (.lo .x0) (.lo .x1) 3), 7⟩, .unimplemented "VPSRAQ is class C (D487 §2.2), not modelled") ] := by
  simp only [StopAt]
  repeat' constructor

/-- 26 operand combinations with no encoding, outside the EVEX forms. -/
theorem d655_no_encoding (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.vex (.vgather256 false false false .x2 .x1 { base := .rbx, index := .x1, scale := .s4 }), 5⟩,
      .illegalOperands "a gather's destination, mask and index must be three distinct registers (#UD)"),
    (⟨.bextr .w .rax (.reg .rbx false) .rcx, 5⟩, .illegalOperands "bextr at an 8- or 16-bit operand size (no encoding)"),
    (⟨.blsx false .w .rax (.reg .rbx false), 5⟩, .illegalOperands "blsmsk/blsr at an 8- or 16-bit operand size (no encoding)"),
    (⟨.bzhi .w .rax (.reg .rbx false) .rcx, 5⟩, .illegalOperands "bzhi at an 8- or 16-bit operand size (no encoding)"),
    (⟨.cmpxchg8b (.reg .rax false), 4⟩, .illegalOperands "cmpxchg8b: memory destination required"),
    (⟨.cmpxchg .q (.imm 0) .rbx, 4⟩, .illegalOperands "cmpxchg: immediate destination"),
    (⟨.movnti .w (.mem { base := some .rbx }) .rax, 4⟩, .illegalOperands "movnti at an 8- or 16-bit operand size (no encoding)"),
    (⟨.pbits false .w .rax .rbx (.reg .rcx false), 5⟩, .illegalOperands "pdep/pext at an 8- or 16-bit operand size (no encoding)"),
    (⟨.vextr false .b (.imm 0) .x0 1, 6⟩, .illegalOperands "pextr* with an immediate destination"),
    (⟨.vextr false .b (.reg .rax true) .x0 1, 6⟩,
      .illegalOperands "pextr*'s destination is r32/r64 or memory, never a high-byte register"),
    (⟨.vinsr .b .x0 (.imm 0) 1, 6⟩, .illegalOperands "pinsr* with an immediate source"),
    (⟨.vinsr .b .x0 (.reg .rax true) 1, 6⟩, .illegalOperands "pinsr*'s source is r32/r64 or memory, never a high-byte register"),
    (⟨.mmpinsrw .m0 (.imm 0) 1, 5⟩, .illegalOperands "pinsrw with an immediate source"),
    (⟨.mmpinsrw .m0 (.reg .rax true) 1, 5⟩, .illegalOperands "pinsrw's source is r32 or m16, never a high-byte register"),
    (⟨.dshift .shld .q (.imm 0) .rax (.imm8 1), 5⟩, .illegalOperands "shld/shrd: immediate destination"),
    (⟨.bitcnt .bsf .b .rax (.reg .rbx false), 4⟩,
      .illegalOperands "the bit-counting group has no 8-bit form, and blsi has no 16-bit form"),
    (⟨.vex (.vexshiftx .sll .w8 .x0 .x1 .x2), 5⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.bin .add .q (.mem { base := some .rbx }) (.mem { base := some .rbx }), 4⟩, .illegalOperands "two memory operands"),
    (⟨.vex (.vexfmas .maddsub .o213 false .x0 .x1 .x2), 5⟩, .illegalOperands "vfmaddsub/vfmsubadd have no scalar form (D435 F2)"),
    (⟨.vex (.vexload .ntdq .x0 { base := some .rbx }), 5⟩, .illegalOperands "vmovntdq has no load form"),
    (⟨.vex (.vexmov .ntdq .x0 .x1), 5⟩, .illegalOperands "vmovntdq has no register form"),
    (⟨.vex (.vexstore .lddqu { base := some .rbx } .x0), 5⟩, .illegalOperands "vlddqu has no store form"),
    (⟨.xadd .q (.imm 0) .rax, 4⟩, .illegalOperands "xadd: immediate destination"),
    (⟨.xchg .q (.imm 0) (.reg .rax false), 4⟩, .illegalOperands "xchg: immediate operand"),
    (⟨.xchg .q (.mem { base := some .rbx }) (.mem { base := some .rbx }), 4⟩, .illegalOperands "xchg: two memory operands"),
    (⟨.vstore .lddqu { base := some .rbx } .x0, 4⟩, .illegalOperands "lddqu has no store form") ] := by
  simp only [StopAt]
  repeat' constructor

/-- 19 EVEX operand combinations with no encoding, or #UD in every state. -/
theorem d655_no_evex_encoding (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.evex (.shifti .sll .w8 .l512 (.lo .x0) (.lo .x1) 1), 7⟩, .illegalOperands "there is no packed byte shift"),
    (⟨.evex (.bcast true .q .l128 (.lo .x0) (.lo .x1)), 6⟩, .illegalOperands "no such EVEX broadcast (D489 §2.2)"),
    (⟨.evex (.bcast32x4 .l128 (.lo .x0) { base := some .rbx }), 6⟩, .illegalOperands "vbroadcasti32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.bcast128 .f32x4 .l128 (.lo .x0) { base := some .rbx }), 6⟩, .illegalOperands "vbroadcastf32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.ext32x4 .l128 (.lo .x0) (.lo .x1) 0), 7⟩, .illegalOperands "vextracti32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.ext128 .f32x4 .l128 (.lo .x0) (.lo .x1) 0), 7⟩, .illegalOperands "vextractf32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.ins32x4 .l128 (.lo .x0) (.lo .x1) (.lo .x2) 0), 7⟩, .illegalOperands "vinserti32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.ins128 .f32x4 .l128 (.lo .x0) (.lo .x1) (.lo .x2) 0), 7⟩, .illegalOperands "vinsertf32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.extr false .b (.imm 0) (.lo .x0) 1), 7⟩, .illegalOperands "vpextr* with an immediate destination"),
    (⟨.evex (.extr false .b (.reg .rax true) (.lo .x0) 1), 7⟩,
      .illegalOperands "vpextr*'s destination is r32/r64 or memory, never a high-byte register"),
    (⟨.evex (.insr .b (.lo .x0) (.lo .x1) (.imm 0) 1), 7⟩, .illegalOperands "vpinsr* with an immediate source"),
    (⟨.evex (.insr .b (.lo .x0) (.lo .x1) (.reg .rax true) 1), 7⟩,
      .illegalOperands "vpinsr*'s source is r32/r64 or memory, never a high-byte register"),
    (⟨.evex (.shuf128 .i32x4 .l128 (.lo .x0) (.lo .x1) (.lo .x2) 0), 7⟩, .illegalOperands "vshufi32x4 has no EVEX.128 form (#UD)"),
    (⟨.kbcst (.cmp .k0 (.pcmp .eq false .d .l512 .k1 (.lo .x1) (.lo .x2))), 7⟩,
      .illegalOperands "vpcmpeqd: EVEX.b on a form with no broadcast or no memory source (#UD)"),
    (⟨.ksel .k0 true (.blendm .d .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩,
      .illegalOperands "vpblendmd: EVEX.z with EVEX.aaa = 0 is not an encoding (#UD, XED BAD_EVEX_Z_NO_MASKING)"),
    (⟨.kcmp .k1 (.pmov2m .d .l512 .k2 (.lo .x1)), 6⟩, .illegalOperands "vpmovd2m: an opmask on a form that takes none (#UD)"),
    (⟨.evexb (.bin .addd .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩,
      .illegalOperands "vpaddd: EVEX.b on a form with no broadcast or no memory source (#UD)"),
    (⟨.evexr 0 (.bin .addd .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩,
      .illegalOperands "vpaddd: embedded rounding on a form that takes none (#UD)"),
    (⟨.evexk .k1 false (.shiftdq false .l512 (.lo .x0) (.lo .x1) 1), 7⟩,
      .illegalOperands "vpsrldq: an opmask on a form that takes none (#UD)") ] := by
  simp only [StopAt]
  repeat' constructor

/-- 23 more, outside the EVEX forms: the other places where a reason above is given (a memory or 256-bit twin, the other half of a condition). -/
theorem d655_same_reason_elsewhere (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.vmov .lddqu .x0 .x1, 4⟩, .illegalOperands "lddqu has no register form"),
    (⟨.vex (.vexmov .lddqu .x0 .x1), 5⟩, .illegalOperands "vlddqu has no register form"),
    (⟨.vex (.vexmov256 .ntdq .x0 .x1), 5⟩, .illegalOperands "vmovntdq has no register form"),
    (⟨.vex (.vexload256 .ntdq .x0 { base := some .rbx }), 5⟩, .illegalOperands "vmovntdq has no load form"),
    (⟨.vex (.vexstore256 .lddqu { base := some .rbx } .x0), 5⟩, .illegalOperands "vlddqu has no store form"),
    (⟨.vex (.vexfmasm .maddsub .o213 false .x0 .x1 { base := some .rbx }), 5⟩,
      .illegalOperands "vfmaddsub/vfmsubadd have no scalar form (D435 F2)"),
    (⟨.vex (.vexinsr .b .x0 .x1 (.imm 0) 1), 6⟩, .illegalOperands "vpinsr* with an immediate source"),
    (⟨.vex (.vexinsr .b .x0 .x1 (.reg .rax true) 1), 6⟩,
      .illegalOperands "vpinsr*'s source is r32/r64 or memory, never a high-byte register"),
    (⟨.vex (.vexextr false .b (.imm 0) .x0 1), 6⟩, .illegalOperands "vpextr* with an immediate destination"),
    (⟨.vex (.vexextr false .b (.reg .rax true) .x0 1), 6⟩,
      .illegalOperands "vpextr*'s destination is r32/r64 or memory, never a high-byte register"),
    (⟨.mmbinm .addq .m0 { base := some .rbx }, 4⟩, .unimplemented "mmx paddq"),
    (⟨.mmbinm .shufb .m0 { base := some .rbx }, 4⟩, .illegalOperands "mmx pshufb"),
    (⟨.vex (.vexshiftx256 .sll .w8 .x0 .x1 .x2), 5⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vex (.vexshifti .sll .w8 .x0 .x1 1), 5⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vex (.vexshifti256 .sll .w8 .x0 .x1 1), 5⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vex (.vexshiftxm .sll .w8 .x0 .x1 { base := some .rbx }), 5⟩,
      .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vex (.vexshiftxm256 .sll .w8 .x0 .x1 { base := some .rbx }), 5⟩,
      .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.mmshifti .sll .w8 .m0 1, 4⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.mmshiftx .sll .w8 .m0 .m1, 3⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.mmshiftm .sll .w8 .m0 { base := some .rbx }, 3⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vshifti .sll .w8 .x0 1, 5⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vshiftx .sll .w8 .x0 .x1, 4⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512"),
    (⟨.vshiftm .sll .w8 .x0 { base := some .rbx }, 4⟩, .illegalOperands "there is no packed byte shift, and no psraq outside AVX-512") ] := by
  simp only [StopAt]
  repeat' constructor

/-- 15 more among the EVEX forms. -/
theorem d655_same_reason_elsewhere_evex (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.evex (.ins32x4m .l128 (.lo .x0) (.lo .x1) { base := some .rbx } 0), 7⟩,
      .illegalOperands "vinserti32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.ext32x4m .l128 { base := some .rbx } (.lo .x0) 0), 7⟩, .illegalOperands "vextracti32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.binm .xor .l512 (.lo .x0) (.lo .x1) { base := some .rbx }), 6⟩,
      .unimplemented "vpxor: no EVEX register-file form modelled (D485 §3.2)"),
    (⟨.evex (.shiftim .sll .w8 .l512 (.lo .x0) { base := some .rbx } 1), 7⟩, .illegalOperands "there is no packed byte shift"),
    (⟨.evex (.shiftx .sll .w8 .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩, .illegalOperands "there is no packed byte shift"),
    (⟨.evex (.shiftxm .sll .w8 .l512 (.lo .x0) (.lo .x1) { base := some .rbx }), 6⟩, .illegalOperands "there is no packed byte shift"),
    (⟨.evex (.bcastm true .q .l128 (.lo .x0) { base := some .rbx }), 6⟩, .illegalOperands "no such EVEX broadcast (D489 §2.2)"),
    (⟨.evex (.ins128m .f32x4 .l128 (.lo .x0) (.lo .x1) { base := some .rbx } 0), 7⟩,
      .illegalOperands "vinsertf32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.ext128m .f32x4 .l128 { base := some .rbx } (.lo .x0) 0), 7⟩, .illegalOperands "vextractf32x4 has no EVEX.128 form (#UD)"),
    (⟨.evex (.shuf128m .i32x4 .l128 (.lo .x0) (.lo .x1) { base := some .rbx } 0), 7⟩,
      .illegalOperands "vshufi32x4 has no EVEX.128 form (#UD)"),
    (⟨.kbcst (.sel .k0 false (.blendm .d .l512 (.lo .x0) (.lo .x1) (.lo .x2))), 6⟩,
      .illegalOperands "vpblendmd: EVEX.b on a form with no broadcast or no memory source (#UD)"),
    (⟨.ksel .k1 false (.pmovm2 .d .l512 (.lo .x0) .k2), 6⟩, .illegalOperands "vpmovm2d: an opmask or zeroing on a form that takes none (#UD)"),
    (⟨.ksel .k0 true (.compress .d .l512 (.lo .x0) (.lo .x1)), 6⟩,
      .illegalOperands "vpcompressd: EVEX.z with EVEX.aaa = 0 is not an encoding (#UD, XED BAD_EVEX_Z_NO_MASKING)"),
    (⟨.evexkm .k1 false .bcst (.shiftdq false .l512 (.lo .x0) (.lo .x1) 1), 7⟩,
      .illegalOperands "vpsrldq: an opmask on a form that takes none (#UD)"),
    (⟨.evexk .k0 false (.bin .addd .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩,
      .illegalOperands "vpaddd: EVEX.aaa = 0 is unmasked, so k0 is not a mask (#UD)") ] := by
  simp only [StopAt]
  repeat' constructor

/-- T2's two stops at 8 bits, which came after the census of 59 (reader-gemini at 0f69e9b2): RDRAND and RDSEED have no 8-bit form. -/
theorem d663_random_at_8_bits (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.env (.rdrand .b .rax), 3⟩, .illegalOperands "rdrand or rdseed at 8 bits"),
    (⟨.env (.rdseed .b .rax), 3⟩, .illegalOperands "rdrand or rdseed at 8 bits") ] := by
  simp only [StopAt]
  repeat' constructor

/-- 23 stops that `X86/Theorems.lean` holds as a stop and no more (`.stopped = true`), or that nothing held: each with its reason (D665). -/
theorem d665_with_its_reason (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.evex (.mov .ntdq .l512 (.lo .x0) (.lo .x1)), 6⟩, .illegalOperands "vmovntdq is a store only (D488 §2.1)"),
    (⟨.evex (.load .ntdq .l512 (.lo .x0) { base := some .rbx }), 6⟩, .illegalOperands "vmovntdq is a store only (D488 §2.1)"),
    (⟨.evex (.permi false .l128 (.lo .x0) (.lo .x1) 0), 7⟩, .illegalOperands "vpermq has no EVEX.128 form (#UD)"),
    (⟨.evex (.permim true .l128 (.lo .x0) { base := some .rbx } 0), 7⟩, .illegalOperands "vpermpd has no EVEX.128 form (#UD)"),
    (⟨.evex (.permv .d .l128 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩, .illegalOperands "vpermd has no EVEX.128 form (#UD)"),
    (⟨.evex (.permvm .ps .l128 (.lo .x0) (.lo .x1) { base := some .rbx }), 6⟩, .illegalOperands "vpermps has no EVEX.128 form (#UD)"),
    (⟨.evexs (.pgetexp true .l256 (.lo .x0) (.lo .x1)), 6⟩,
      .illegalOperands "vgetexppd: suppress-all-exceptions on a form that takes none (#UD)"),
    (⟨.kcmp .k1 (.pcmp .gt true .b .l512 .k2 (.lo .x0) (.lo .x1)), 7⟩,
      .illegalOperands "vpcmpgtub: VPCMPGT is signed alone, so this names no instruction"),
    (⟨.kcmp .k0 (.pcmpm .gt true .q .l128 .k2 (.lo .x0) { base := some .rbx }), 7⟩,
      .illegalOperands "vpcmpgtuq: VPCMPGT is signed alone, so this names no instruction"),
    (⟨.kcmp .k0 (.fcmp true 0 true .l256 .k2 (.lo .x0) (.lo .x1)), 7⟩,
      .illegalOperands "vcmpeqpd: suppress-all-exceptions below EVEX.512 names no encoding"),
    (⟨.kcmp .k1 (.fcmp true 0 false .l512 .k2 (.lo .x0) (.lo .x1)), 7⟩,
      .unimplemented "vcmpeqpd under a write mask: its flags are the selected elements', not modelled (D585 §1)"),
    (⟨.kcmp .k1 (.fcmpm false 0 .l512 .k2 (.lo .x0) { base := some .rbx }), 7⟩,
      .unimplemented "vcmpeqps under a write mask: its flags are the selected elements', not modelled (D585 §1)"),
    (⟨.kbcst (.cmp .k0 (.fcmpm false 0 .l512 .k2 (.lo .x0) { base := some .rbx })), 7⟩,
      .unimplemented "vcmpeqps with an embedded broadcast: not modelled (D592 §2)"),
    (⟨.evexk .k1 false (.parith .div false .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩,
      .unimplemented "vdivps: this MXCSR form under an opmask is not modelled (D571; D594 models vadd/vsub/vmul only)"),
    (⟨.evexkm .k0 false .bcst (.binm .addd .l512 (.lo .x0) (.lo .x1) { base := some .rbx }), 6⟩,
      .illegalOperands "vpaddd: EVEX.aaa = 0 is unmasked, so k0 is not a mask (#UD)"),
    (⟨.evexkm .k1 false .bcst (.parithm .mul false .l512 (.lo .x0) (.lo .x1) { base := some .rbx }), 6⟩,
      .unimplemented "vmulps: an MXCSR form under a broadcast and an opmask is not modelled (Z2-3c, D589)"),
    (⟨.imulr .b .rax (.reg .rbx false) none, 4⟩, .illegalOperands "imul's two- and three-operand forms have no 8-bit encoding"),
    (⟨.adx false .w .rax (.reg .rbx false), 5⟩, .illegalOperands "adcx/adox at an 8- or 16-bit operand size (no encoding exists)"),
    (⟨.mulx .w .rax .rcx (.reg .rbx false), 5⟩, .illegalOperands "mulx at an 8- or 16-bit operand size (VEX.W selects 32 or 64 only)"),
    (⟨.andn .w .rax .rcx (.reg .rbx false), 5⟩, .illegalOperands "andn at an 8- or 16-bit operand size (no encoding)"),
    (⟨.rorx .w .rax (.reg .rbx false) 1, 6⟩, .illegalOperands "rorx at an 8- or 16-bit operand size (no encoding)"),
    (⟨.movnti .q (.reg .rax false) .rbx, 4⟩, .illegalOperands "movnti requires a memory destination (0F C3 /r)"),
    (⟨.dshift .shld .b (.reg .rax false) .rbx (.imm8 1), 4⟩, .illegalOperands "shld/shrd have no 8-bit encoding") ] := by
  simp only [StopAt]
  repeat' constructor

/-- A call whose target is not canonical stops before it pushes: the relative form. (The indirect one is `step_call_indirect_noncanonical`.) -/
theorem d665_call_rel_noncanonical (s : Cpu) (d : Val) (n : Nat) (h : canonical (s.rip + BitVec.ofNat 64 n + d) = false) :
    step ⟨.call (.rel d), n⟩ { s with ms := none }
      = { s with ms := none }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, h]

/-! Three more branches come to `Cpu.setRipChecked`, the helper in which this stop stands. The stop gate holds a stop in a helper once for all its callers, so an arm
that no longer calls the helper loses the refusal and the gate stays green (gemini, D665 §9): each of these arms has its own theorem. -/

/-- A relative jump whose target is not canonical stops where it is. -/
theorem d665_jmp_rel_noncanonical (s : Cpu) (d : Val) (n : Nat) (h : canonical (s.rip + BitVec.ofNat 64 n + d) = false) :
    step ⟨.jmp (.rel d), n⟩ { s with ms := none }
      = { s with ms := none }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, Cpu.setRipChecked, h]

/-- A conditional jump that is taken does the same. -/
theorem d665_jcc_noncanonical (s : Cpu) (c : Cc) (d : Val) (n : Nat) (hc : c.eval s.flags = true)
    (h : canonical (s.rip + BitVec.ofNat 64 n + d) = false) :
    step ⟨.jcc c d, n⟩ { s with ms := none }
      = { s with ms := none }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, Cpu.setRipChecked, hc, h]

/-- LOOP, LOOPE and LOOPNE with a 64-bit count, when the branch is taken. ⚠️ The model has written the counter by then: the state that it stops in holds RCX less one. -/
theorem d665_loop_noncanonical (s : Cpu) (k : LoopKind) (d : Val) (n : Nat) (hz : s.regs.get .rcx ≠ 1)
    (hk : match k with | .loop => True | .loope => s.flags.zf = true | .loopne => s.flags.zf = false)
    (h : canonical (s.rip + BitVec.ofNat 64 n + d) = false) :
    step ⟨.loop k false d, n⟩ { s with ms := none }
      = { s with ms := none, regs := s.regs.set .rcx (s.regs.get .rcx - 1) }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  have hz' : ¬ (s.regs.get .rcx - 1#64 = 0#64) := fun e => hz (by rw [BitVec.sub_eq_iff_eq_add] at e; simpa using e)
  cases k <;> simp_all [step, Cpu.setRipChecked, Cpu.setReg, Cpu.getReg, Value.trunc_q, Value.writeView]

/-- The hypotheses of the three can hold: from RIP 0, a displacement of 2^47 leaves the canonical range. -/
theorem d665_branches_noncanonical_witness :
    step ⟨.jmp (.rel 0x800000000000), 5⟩ { ({} : Cpu) with ms := none }
      = { ({} : Cpu) with ms := none }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")
    ∧ step ⟨.jcc .ne 0x800000000000, 6⟩ { ({} : Cpu) with ms := none }
      = { ({} : Cpu) with ms := none }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")
    ∧ (step ⟨.loop .loop false 0x800000000000, 2⟩ { ({ regs := { rcx := 5 } } : Cpu) with ms := none }).regs.get .rcx = 4 :=
  ⟨d665_jmp_rel_noncanonical {} 0x800000000000 5 (by decide), d665_jcc_noncanonical {} .ne 0x800000000000 6 (by decide) (by decide),
   (congrArg (·.regs.get .rcx) (d665_loop_noncanonical { regs := { rcx := 5 } } .loop 0x800000000000 2 (by decide) trivial (by decide))).trans (by decide)⟩

/-- LDMXCSR of a value with a reserved bit: a fault where every vendor reserves it, and not modelled where the bit is 17 alone (D432 §9). -/
theorem d665_ldmxcsr_reserved (s : Cpu) (a nr : BitVec 64) (v : BitVec 32) (hv : (s.readMem .d a).setWidth 32 = v) :
    (v &&& 0xFFFD0000#32 ≠ 0#32 → mxcsrMove false s a nr
      = s.halt (.byDesign "ldmxcsr of a value with a bit of 31:18 or bit 16 set, reserved on every vendor (#GP(0))"))
    ∧ (v &&& 0xFFFD0000#32 = 0#32 → v &&& 0x00020000#32 ≠ 0#32 → mxcsrMove false s a nr
      = s.halt (.unimplemented "ldmxcsr of a value whose only reserved bit is 17: #GP(0) on Intel, AMD's MM where \
CPUID 8000_0001h ECX[7] (MisAlignSse) is set; vendor-dependent, not modelled (D432 §9)")) := by
  subst hv
  constructor
  · intro h; simp [mxcsrMove, h]
  · intro h g; simp [mxcsrMove, h, g]

/-- VRCP14 and VRSQRT14 stop where a lane has no claimed value (D543 §2), with their reason. -/
theorem d665_bound14 (rsq dbl : Bool) (len : EvexLen) (dst src : ZReg) (s : Cpu) (nr : BitVec 64)
    (h : X86.Bound14.bound14Vec rsq dbl (len.bits / (if dbl then 64 else 32)) (s.getZmm src).toNat = none) :
    stepEvex (.pbound14 rsq dbl len dst src) s nr
      = s.halt (.unimplemented "vrcp14/vrsqrt14 of a denormal source or in VRCP14's underflow region: not modelled (D543 §2)") := by
  simp only [stepEvex, h]

/-- The kinds whose legacy XMM form exists and is not modelled, one by one: another kind moved among them, or one of them moved out, is red (D665 §7). -/
theorem d665_xmm_stops : [VBinKind.cmpgtq, .maxsb, .cmpeqq].map VBinKind.xmmStop
    = [.unimplemented "xmm pcmpgtq", .unimplemented "xmm pmaxsb", .unimplemented "xmm pcmpeqq"] := by decide

/-- The same for the MMX forms. -/
theorem d665_mmx_stops : [VBinKind.addq, .subq, .muludq, .signb, .signd, .haddw, .haddd, .haddsw].map VBinKind.mmxStop
    = [.unimplemented "mmx paddq", .unimplemented "mmx psubq", .unimplemented "mmx pmuludq", .unimplemented "mmx psignb",
       .unimplemented "mmx psignd", .unimplemented "mmx phaddw", .unimplemented "mmx phaddd", .unimplemented "mmx phaddsw"] := by decide

/-- VFPCLASS from memory under an embedded broadcast. -/
theorem d665_fpclass_bcst_stop : (KCmp.fpclassm false 0 .l512 .k1 { base := some .rbx }).bcstHalt
    = .unimplemented "vfpclassps with an embedded broadcast: not modelled (D592 §2)" := by decide

/-- VPSRAQ at the three arms beside `.shifti` (D665 §7). -/
theorem d665_vpsraq_elsewhere (s : Cpu) : StopAt { s with ms := none }
  [ (⟨.evex (.shiftim .sra .w64 .l512 (.lo .x0) { base := some .rbx } 3), 7⟩, .unimplemented "VPSRAQ is class C (D487 §2.2), not modelled"),
    (⟨.evex (.shiftx .sra .w64 .l512 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩, .unimplemented "VPSRAQ is class C (D487 §2.2), not modelled"),
    (⟨.evex (.shiftxm .sra .w64 .l512 (.lo .x0) (.lo .x1) { base := some .rbx }), 6⟩,
      .unimplemented "VPSRAQ is class C (D487 §2.2), not modelled") ] := by
  simp only [StopAt]
  repeat' constructor

/-- The hypothesis can hold: from RIP 0, a displacement of 2^47 leaves the canonical range. -/
theorem d665_call_rel_noncanonical_witness :
    step ⟨.call (.rel 0x800000000000), 5⟩ { ({} : Cpu) with ms := none }
      = { ({} : Cpu) with ms := none }.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") :=
  d665_call_rel_noncanonical {} 0x800000000000 5 (by decide)

/-- The default state with a value for MXCSR at address 0. -/
def mxcsrAt (v : Val) : Cpu := { ({} : Cpu) with mem := ({} : Cpu).mem.writeSize .d 0 v }

/-- Both cases are reached: bit 16 is reserved on every vendor, and bit 17 alone is the vendor's. -/
theorem d665_ldmxcsr_reserved_witness :
    mxcsrMove false (mxcsrAt 0x10000) 0 4 = (mxcsrAt 0x10000).halt
      (.byDesign "ldmxcsr of a value with a bit of 31:18 or bit 16 set, reserved on every vendor (#GP(0))")
    ∧ mxcsrMove false (mxcsrAt 0x20000) 0 4 = (mxcsrAt 0x20000).halt
      (.unimplemented "ldmxcsr of a value whose only reserved bit is 17: #GP(0) on Intel, AMD's MM where \
CPUID 8000_0001h ECX[7] (MisAlignSse) is set; vendor-dependent, not modelled (D432 §9)") :=
  ⟨(d665_ldmxcsr_reserved (mxcsrAt 0x10000) 0 4 0x10000#32 (by decide)).1 (by decide),
   (d665_ldmxcsr_reserved (mxcsrAt 0x20000) 0 4 0x20000#32 (by decide)).2 (by decide) (by decide)⟩

/-- A denormal lane has no claimed value. -/
theorem d665_bound14_witness :
    let s := ({} : Cpu).setZmmEvex .l512 (.lo .x2) 0x00400000
    stepEvex (.pbound14 false false .l128 (.lo .x1) (.lo .x2)) s 0
      = s.halt (.unimplemented "vrcp14/vrsqrt14 of a denormal source or in VRCP14's underflow region: not modelled (D543 §2)") :=
  d665_bound14 false false .l128 (.lo .x1) (.lo .x2) (({} : Cpu).setZmmEvex .l512 (.lo .x2) 0x00400000) 0 (by decide)

/-- MXCSR with the underflow exception unmasked, and two normal factors whose product, `1.5 * 2^-149`, is tiny and not exact. -/
def underflows : Cpu := (({ mxcsr := 0x1780 } : Cpu).setXmm .x1 0x1AC00000).setXmm .x2 0x1A000000

/-- An unmasked SIMD exception stops the instruction before it writes. -/
theorem d655_unmasked_simd : StopAt underflows
  [ (⟨.evex (.parith .mul false .l128 (.lo .x0) (.lo .x1) (.lo .x2)), 6⟩, .byDesign "unmasked SIMD floating-point exception (#XM)") ] := by
  simp only [StopAt]
  repeat' constructor

/-- The one stop of these that has moved RIP: a `mov` to an immediate is refused by the write, after the fetch. No
instruction has this form, so no program can tell. -/
theorem d655_mov_to_an_immediate (s : Cpu) : step ⟨.mov .q (.imm 0) (.reg .rbx false), 4⟩ { s with ms := none }
    = { s with ms := none, rip := s.rip + 4 }.halt (.illegalOperands "immediate destination") := rfl

end X86.Tests.Stops
