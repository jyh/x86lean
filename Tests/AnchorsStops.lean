/-
# Tests.AnchorsStops — D655 (row 395): a theorem for each stop of `step` that no other holds

`step` stops with a reason: `.illegalOperands` (no encoding, or one that is #UD in every state), `.unimplemented` (an
instruction that this model does not have) or `.byDesign` (the instruction's meaning is to fault). A stop that nothing
states can be turned into a step, or lose its reason, and every gate stays green. paris-gemini's census (its items 28
and 33) found 59 of them: 57 can be reached, and the two others stand behind a condition that all 87 kinds meet
(`vexbin_every_kind_taken`, D638 §4). That census counted reasons. Several stand at more than one place, so the places
that share a reason have their own rows: a red names the place.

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
      .unimplemented "vextracti32x4: a modifier and an opmask on a form with no vector-register destination (D589)"),
    (⟨.evexk .k1 false (.ext32x4m .l512 { base := some .rbx } (.lo .x1) 0), 7⟩,
      .unimplemented "vextracti32x4: an opmask on a form with no vector-register destination is not modelled (D579)"),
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
      .illegalOperands "vpaddd: EVEX.b on a register form that takes no embedded rounding (#UD)"),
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
    (⟨.ksel .k1 false (.pmovm2 .d .l512 (.lo .x0) .k2), 6⟩, .illegalOperands "vpmovm2d: an opmask on a form that takes none (#UD)"),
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
