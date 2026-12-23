/-
# Tests.TheoremsUsed — D666 (row 409), D668: each of the fifty theorems that had a hypothesis and no use, and two more, used at one state

A theorem whose hypotheses can never hold together is accepted by the kernel like any other. Each theorem here takes one of
them to a concrete state, discharges every hypothesis there, and reads one value off the result: a register, a flag, a
byte of memory, RIP, or the whole state where the claim is a stop. The value is worked out by the kernel from the
theorem's right side, not from `step`, so a right side with another value there would be red here.

⚠️ ONE POINT EACH. A use says that the hypotheses can hold, never that the theorem is the one wanted: the anchors and the
vectors say that. LANE. Personal lane, public sources only. See CLAUDE.md.
-/
import X86
import Tests.Logic
import Tests.AnchorsEvexA
import Tests.AnchorsEvexKd

namespace X86.Tests.Used

/-- One live state: RAX 12, RBX 10, RCX 0, RSP 0x1000, RSI 0x2000 with 7 there, RDI not canonical, 1.0 and 2.0 in XMM4 and XMM5. -/
def w : Cpu :=
  ((({ regs := { rax := 12, rbx := 10, rsp := 0x1000, rsi := 0x2000, rdi := 0x800000000000 }, rip := 0x100,
       mem := ({} : Cpu).mem.writeSize .q 0x2000 7 } : Cpu).setXmm .x2 5).setXmm .x4 0x3F800000).setXmm .x5 0x40000000

/-- The operand `(%rsi)`. -/
def at_rsi : Ea := { base := some .rsi }

/-! ### Registers, flags and memory -/

theorem step_sub_reg_reg_used : (step ⟨.bin .sub .q (.reg .rax) (.reg .rbx), 3⟩ w).regs.get .rax = 2 :=
  (congrArg (·.regs.get .rax) (step_sub_reg_reg .q .rax .rbx rfl)).trans (by decide)
theorem step_or_reg_reg_used : (step ⟨.bin .or .q (.reg .rax) (.reg .rbx), 3⟩ w).regs.get .rax = 14 :=
  (congrArg (·.regs.get .rax) (step_or_reg_reg .q .rax .rbx rfl)).trans (by decide)
theorem step_xor_reg_reg_used : (step ⟨.bin .xor .q (.reg .rax) (.reg .rbx), 3⟩ w).regs.get .rax = 6 :=
  (congrArg (·.regs.get .rax) (step_xor_reg_reg .q .rax .rbx rfl)).trans (by decide)
theorem step_sub_reg_imm_used : (step ⟨.bin .sub .q (.reg .rax) (.imm 5), 4⟩ w).regs.get .rax = 7 :=
  (congrArg (·.regs.get .rax) (step_sub_reg_imm .q .rax 5 rfl)).trans (by decide)
theorem step_add_reg_op_used : (step ⟨.bin .add .q (.reg .rax) (.imm 5), 4⟩ w).regs.get .rax = 17 :=
  (congrArg (·.regs.get .rax) (step_add_reg_op .q .rax false (.imm 5) rfl rfl)).trans (by decide)
theorem step_neg_reg_used : (step ⟨.un .neg .q (.reg .rbx), 3⟩ w).regs.get .rbx = 0xFFFFFFFFFFFFFFF6 :=
  (congrArg (·.regs.get .rbx) (step_neg_reg .q .rbx rfl)).trans (by decide)
theorem step_xadd_reg_reg_used : (step ⟨.xadd .q (.reg .rax) .rbx, 4⟩ w).regs.get .rax = 22 :=
  (congrArg (·.regs.get .rax) (step_xadd_reg_reg rfl)).trans (by decide)
theorem step_setcc_reg_used : (step ⟨.setcc .ne (.reg .rax), 3⟩ w).regs.get .rax = 1 :=
  (congrArg (·.regs.get .rax) (step_setcc_reg .ne .rax rfl)).trans (by decide)
/-- A count of 64 at 64 bits is a count of zero: RAX stays. -/
theorem step_dshift_zero_count_used :
    (step ⟨.dshift .shld .q (.reg .rax) .rbx (.imm8 64), 5⟩ w).regs.get .rax = 12 :=
  (congrArg (·.regs.get .rax) (step_dshift_zero_count .shld 64 rfl (by decide) (by decide))).trans (by decide)
/-- `pop %rsp` leaves what it read (zero), not the stepped pointer (0x1008). -/
theorem step_pop_rsp_used : (step ⟨.pop .q (.reg .rsp), 1⟩ w).regs.get .rsp = 0 :=
  (congrArg (·.regs.get .rsp) (step_pop_rsp .q rfl)).trans (by decide)
theorem step_cmp_reg_imm_used : (step ⟨.bin .cmp .q (.reg .rax) (.imm 12), 4⟩ w).flags.zf = true :=
  (congrArg (·.flags.zf) (step_cmp_reg_imm .q .rax 12 rfl)).trans (by decide)
theorem step_cmp_mem_imm_used : (step ⟨.bin .cmp .q (.mem at_rsi) (.imm 7), 4⟩ w).flags.zf = true :=
  (congrArg (·.flags.zf) (step_cmp_mem_imm .q at_rsi 7 rfl rfl)).trans (by decide)
theorem step_test_reg_op_used : (step ⟨.bin .test .q (.reg .rax) (.imm 1), 7⟩ w).flags.zf = true :=
  (congrArg (·.flags.zf) (step_test_reg_op .q .rax false (.imm 1) rfl rfl)).trans (by decide)
theorem step_bt_mem_reg_used : (step ⟨.bit .bt .q (.mem at_rsi) (.reg .rcx), 4⟩ w).flags.cf = true :=
  (congrArg (·.flags.cf) (step_bt_mem_reg .q at_rsi .rcx false rfl rfl (by decide))).trans (by decide)
theorem step_clc_used : (step ⟨.flagop .clc, 1⟩ { w with flags := { w.flags with cf := true } }).flags.cf = false :=
  congrArg (·.flags.cf) (step_clc rfl)
theorem step_std_used : (step ⟨.flagop .std, 1⟩ w).flags.df = true := congrArg (·.flags.df) (step_std rfl)
theorem step_sub_mem_imm_used :
    (step ⟨.bin .sub .q (.mem at_rsi) (.imm 2), 4⟩ w).mem.readSize .q 0x2000 = 5 :=
  (congrArg (·.mem.readSize .q 0x2000) (step_sub_mem_imm .q at_rsi 2 rfl rfl)).trans (by decide)
theorem step_setcc_mem_used : (step ⟨.setcc .ne (.mem at_rsi), 3⟩ w).mem.readSize .b 0x2000 = 1 :=
  (congrArg (·.mem.readSize .b 0x2000) (step_setcc_mem .ne at_rsi rfl rfl)).trans (by decide)
theorem step_emms_used : (step ⟨.emms, 2⟩ { w with mmx := { w.mmx with fpTop := 3 } }).mmx.fpTop = 0 :=
  congrArg (·.mmx.fpTop) (step_emms rfl)

/-- A segment prefix on `lea` changes nothing: with GS's base at 0x100, `lea %gs:(%rsi)` is still 0x2000. -/
theorem step_lea_ignores_seg_used :
    (step ⟨.lea .q .rax { at_rsi with seg := some .gs }, 4⟩ { w with gsBase := 0x100 }).regs.get .rax = 0x2000 :=
  (congrArg (·.regs.get .rax) (step_lea_ignores_seg .q .rax at_rsi (some .gs) none rfl)).trans (by decide)
/-- 2^62 times 4 is over 64 bits, so OF is set. -/
theorem step_imulr_of_used :
    (step ⟨.imulr .q .rax (.reg .rbx) (some 4), 4⟩ { w with regs := { w.regs with rbx := 0x4000000000000000 } }).flags.of = true :=
  (step_imulr_of .q .rax (.reg .rbx) (some 4) rfl rfl rfl).trans (by decide)

/-! ### Where control goes -/

theorem step_nop_used : (step ⟨.nop none, 1⟩ w).rip = 0x101 := (congrArg (·.rip) (step_nop none rfl rfl)).trans (by decide)
theorem step_endbr64_used : (step ⟨.endbr64, 4⟩ w).rip = 0x104 := (congrArg (·.rip) (step_endbr64 rfl)).trans (by decide)
theorem step_jmp_rel_used : (step ⟨.jmp (.rel 0x10), 2⟩ w).rip = 0x112 :=
  (congrArg (·.rip) (step_jmp_rel 0x10 rfl (by decide))).trans (by decide)
theorem step_jmp_indirect_reg_used : (step ⟨.jmp (.indirect (.reg .rsi)), 2⟩ w).rip = 0x2000 :=
  (congrArg (·.rip) (step_jmp_indirect_reg .rsi rfl (by decide))).trans (by decide)
theorem step_call_rel_used : (step ⟨.call (.rel 0x10), 5⟩ w).rip = 0x115 :=
  (congrArg (·.rip) (step_call_rel 0x10 rfl (by decide))).trans (by decide)
/-- The return address is on the stack. -/
theorem step_call_indirect_reg_used : (step ⟨.call (.indirect (.reg .rsi)), 2⟩ w).mem.readSize .q 0xFF8 = 0x102 :=
  (congrArg (·.mem.readSize .q 0xFF8) (step_call_indirect_reg .rsi rfl (by decide))).trans (by decide)
theorem step_repstrop_rcx_zero_used : (step ⟨.repstrop .rep .movs .b, 2⟩ w).rip = 0x102 :=
  (congrArg (·.rip) (step_repstrop_rcx_zero rfl rfl rfl)).trans (by decide)

/-! ### The stops, each with the whole state -/

theorem step_jmp_indirect_noncanonical_used : step ⟨.jmp (.indirect (.reg .rdi)), 2⟩ w =
    { w with ms := some (.unimplemented "non-canonical branch target (#GP(0) in hardware)") } :=
  step_jmp_indirect_noncanonical .rdi rfl (by decide)
theorem step_call_indirect_noncanonical_used : step ⟨.call (.indirect (.reg .rdi)), 2⟩ w =
    { w with ms := some (.unimplemented "non-canonical branch target (#GP(0) in hardware)") } :=
  step_call_indirect_noncanonical .rdi rfl (by decide)
theorem step_mov_mem_mem_used : step ⟨.mov .q (.mem at_rsi) (.mem at_rsi), 3⟩ w =
    { w with ms := some (.illegalOperands "mov: two memory operands") } := step_mov_mem_mem .q at_rsi at_rsi rfl rfl rfl
theorem step_ud1_used : step ⟨.ud1 (.reg .rax), 3⟩ w =
    { w with ms := some (.byDesign "ud1: #UD is the instruction's meaning") } := step_ud1 rfl rfl
theorem step_ud2_used : step ⟨.ud2, 2⟩ w =
    { w with ms := some (.byDesign "ud2: #UD is the instruction's meaning") } := step_ud2 rfl
/-- A trap: RIP is past it. -/
theorem step_int3_used : step ⟨.int3, 1⟩ w =
    { w with rip := 0x101, ms := some (.byDesign "int3: #BP, a trap, delivered with RIP past it") } := step_int3 rfl
theorem step_incssp_faults_used : step ⟨.incssp .rax, 5⟩ w =
    { w with ms := some (.byDesign "INCSSP with shadow stacks off (#UD)") } := step_incssp_faults .rax rfl
theorem step_div_refused_frame_used : step ⟨.muldiv .div .q (.reg .rcx), 3⟩ w =
    { w with ms := some (.byDesign "div: #DE is the instruction's meaning at this divisor") } :=
  step_div_refused_frame rfl rfl (by decide)
theorem step_idiv_refused_frame_used : step ⟨.muldiv .idiv .q (.reg .rcx), 3⟩ w =
    { w with ms := some (.byDesign "idiv: #DE is the instruction's meaning at this divisor") } :=
  step_idiv_refused_frame rfl rfl (by decide)
theorem step_dshift_mem_undefined_refuses_used : step ⟨.dshift .shld .w (.mem at_rsi) .rax (.imm8 17), 5⟩ w =
    { w with ms := some (.unimplemented "shld/shrd: an undefined RESULT in memory (16-bit operand, count > 16)") } :=
  step_dshift_mem_undefined_refuses .shld at_rsi 17 rfl (by decide) rfl

/-! ### Vectors and opmasks -/

theorem step_vload_aligned_used : (step ⟨.vload .aps .x1 at_rsi, 3⟩ w).getXmm .x1 = 7 :=
  (congrArg (·.getXmm .x1) (step_vload_aligned .aps .x1 at_rsi rfl rfl rfl (by decide))).trans (by decide)
theorem vshuf_reads_only_the_source_used :
    (step ⟨.vshuf .d .x1 .x2 0, 5⟩ w).getXmm .x1 = 0x00000005000000050000000500000005 :=
  (congrArg (·.getXmm .x1) (Batch14.vshuf_reads_only_the_source .d .x1 .x2 0 rfl)).trans (by decide)
/-- The larger of 1.0 and 2.0. -/
theorem step_vbin_minmax_used : (step ⟨.vbin .maxps .x4 .x5, 3⟩ w).getXmm .x4 = 0x40000000 :=
  (congrArg (·.getXmm .x4) (step_vbin_minmax .maxps .x4 .x5 rfl rfl rfl (by decide) (by decide))).trans (by decide)
/-- The identity matrix and the constant 0x63, at byte 2 of the lane. -/
theorem gfAffineLane_byte_used :
    (gfAffineLane 0x63 0x0706050403020100 0x0102040810204080 >>> (8 * 2)).setWidth 8 = 0x61#8 :=
  (C11b.gfAffineLane_byte 0x63 0x0706050403020100 0x0102040810204080 2 (by decide)).trans (by decide)
theorem getK_setK_other_used : ((w.setK .k2 3).setK .k1 9).getK .k2 = 3 :=
  (Cpu.getK_setK_other _ .k1 .k2 9 (by decide)).trans (by decide)
theorem stepEvexGather_k_used :
    (stepEvexGather .k1 false false false .l512 (.lo .x1) { base := .rsi, index := .lo .x2 } (w.setK .k1 0xF) 0x106).getK .k1 = 0 :=
  stepEvexGather_k .k1 false false .l512 (.lo .x1) { base := .rsi, index := .lo .x2 } (w.setK .k1 0xF) 0x106 (by decide)
/-- Element 0 goes to 0x2005; the byte below it keeps its 0. -/
theorem stepEvexScatter_frame_used :
    (stepEvexScatter .k1 false false false .l512 { base := .rsi, index := .lo .x2 } (.lo .x4) (w.setK .k1 1) 0x106).mem.read 0x2000 = 7 :=
  (stepEvexScatter_frame .k1 false false false .l512 { base := .rsi, index := .lo .x2 } (.lo .x4) (w.setK .k1 1) 0x106 0x2000
    (by decide)).trans (by decide)
theorem d485_guard_admits_only_the_table_used :
    (evexLaneTable.take 56 ++ evexMinMaxTable.drop 4).any (fun r => r.mnemonic == "vpaddd") = true :=
  EvexA.d485_guard_admits_only_the_table .addd rfl
theorem memSame_window_used : EvexMov.emMem { w with rip := 5 } 0x2000 = EvexMov.emMem w 0x2000 :=
  EvexMov.memSame_window (by decide) 0x2000
theorem zeros_are_silent_used : ((varithCall .add SoftFloat.binary32 0 0 0).2 == 0) = true :=
  Z33.zeros_are_silent false 0 .add (by simp)

/-- Opmask bit 0 alone, and 9 in the second lane of the destination. -/
def masked : Cpu := (w.setXmm .x1 0x900000000).setK .k1 1
set_option maxRecDepth 8000 in
/-- Lane 0 is 5 + 5; lane 1 keeps its 9, where the unmasked sum is 0. -/
theorem d612_masked_is_a_select_used :
    (stepEvexMask .k1 false (.bin .addd .l128 (.lo .x1) (.lo .x2) (.lo .x2)) masked 0x106).getZmm (.lo .x1) = 0x90000000A :=
  (congrArg (·.getZmm (.lo .x1)) (EvexKd.d612_masked_is_a_select .k1 false (.bin .addd .l128 (.lo .x1) (.lo .x2) (.lo .x2)) masked 0x106
    32 .l128 (.lo .x1) (by decide) (by decide) (by decide) (by decide) (by decide))).trans (by decide)
set_option maxRecDepth 8000 in
/-- The same under `{rn-sae}`: 1.0 + 1.0 in lane 0, the 9 kept in lane 1. -/
theorem d612_masked_mod_is_a_select_used :
    (stepEvexMaskMod .k1 false (.er 0) (.parith .add false .l512 (.lo .x1) (.lo .x4) (.lo .x4)) masked 0x106).getZmm (.lo .x1) = 0x940000000 :=
  (congrArg (·.getZmm (.lo .x1)) (EvexKd.d612_masked_mod_is_a_select .k1 false (.er 0) (.parith .add false .l512 (.lo .x1) (.lo .x4) (.lo .x4))
    masked 0x106 32 .l512 (.lo .x1) (by decide) (by decide) (by decide) (by decide) (by decide))).trans (by decide)

/-! ### Programs -/

/-- A byte outside the image, the message and the return slot does not end the hypotheses of a run. -/
theorem hyps_local_used : Hyps {} 0 ⟨[]⟩ [] 0 0 0 { ({} : Cpu) with mem := ({} : Cpu).mem.write 0x10 7 } :=
  hyps_local {} 0 ⟨[]⟩ [] 0 0 0 0x10 7 {} _root_.Tests.Logic.hyps_default (by rintro ⟨_, h, _⟩; cases h)
    (by rintro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero i)) (by decide)

/-- `call` to a `ret`, then `je`: one iteration of a driver whose step returns at once. -/
def loopOnce : Program := ⟨[(0x100, ⟨.call (.rel 0x10), 5⟩), (0x105, ⟨.jcc .e 0x20, 2⟩), (0x115, ⟨.ret, 1⟩)]⟩
/-- ZF is clear, so the run comes to the instruction after the `je`. -/
theorem driver_iteration_used : ∃ n, (runP loopOnce n w).rip = 0x107 := by
  obtain ⟨n, u, hB, h⟩ := driver_iteration (p := loopOnce) (s := w) (len := 5) (rl := 1) (jlen := 2) 0x10
    (· = step ⟨.call (.rel 0x10), 5⟩ w) [] .e 0x20 rfl rfl (by decide)
    ⟨0, rfl, by decide, by rfl, by decide, by decide⟩ (by rintro u rfl; exact ⟨by decide, by rfl, trivial⟩)
  exact ⟨n, by rw [h, hB]; decide⟩

end X86.Tests.Used
