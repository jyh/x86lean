/-
# Tests.TheoremsUsed3 — D671 (row 411): the last hundred of `X86/Theorems.lean` that had a hypothesis and no use, each used at one state

The form, the states `u` and `f` and the limits are `Tests/TheoremsUsed2.lean`'s. `o` has drawn five undefined bits, so that a theorem on the
oracle reads a number; `m` has a 9 in MM1 and TOP at 3, so that the MMX forms have something to copy and to reset.

⚠️ ONE POINT EACH. A use says that the hypotheses can hold, never that the theorem is the one wanted. LANE. Personal lane, public sources only.
-/
import Tests.TheoremsUsed2

namespace X86.Tests.Used3
open X86.Tests.Used2 (u f at_rsi shaA shaB)

def o : Cpu := { u with oracle := { u.oracle with cursor := 5 } }
def m : Cpu := { u with mmx := { u.mmx with mm1 := 9, fpTop := 3 } }

/-! ### The flags that stay -/

theorem step_strop_movs_flags_used : (step ⟨.strop .movs .b, 1⟩ f).flags.zf = true := (congrArg (·.zf) (step_strop_movs_flags rfl)).trans (by decide)
theorem step_strop_stos_flags_used : (step ⟨.strop .stos .b, 1⟩ f).flags.zf = true := (congrArg (·.zf) (step_strop_stos_flags rfl)).trans (by decide)
theorem step_strop_lods_flags_used : (step ⟨.strop .lods .b, 1⟩ f).flags.zf = true := (congrArg (·.zf) (step_strop_lods_flags rfl)).trans (by decide)
theorem step_jcc_flags_used : (step ⟨.jcc .ne 0x10, 2⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_jcc_flags .ne 0x10 rfl (fun _ => by decide))).trans (by decide)
theorem step_nop_flags_used : (step ⟨.nop none, 1⟩ f).flags.zf = true := (congrArg (·.zf) (step_nop_flags none rfl rfl)).trans (by decide)
theorem step_bswap_flags_used : (step ⟨.bswap .q .rax, 3⟩ f).flags.zf = true := (congrArg (·.zf) (step_bswap_flags .q .rax rfl)).trans (by decide)
theorem step_endbr64_flags_used : (step ⟨.endbr64, 4⟩ f).flags.zf = true := (congrArg (·.zf) (step_endbr64_flags rfl)).trans (by decide)
theorem step_mov_flags_used : (step ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_mov_flags .q .rax .rbx rfl)).trans (by decide)
theorem step_lea_flags_used : (step ⟨.lea .q .rax at_rsi, 3⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_lea_flags .q .rax at_rsi rfl rfl)).trans (by decide)
theorem step_movx_flags_used : (step ⟨.movx .zero .q .b .rax (.reg .rbx), 4⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_movx_flags .zero .q .b .rax .rbx rfl)).trans (by decide)
theorem step_movx_memsrc_flags_used : (step ⟨.movx .sign .q .b .rax (.mem at_rsi), 4⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_movx_memsrc_flags .sign .q .b .rax at_rsi rfl rfl)).trans (by decide)
theorem step_vbin_flags_used : (step ⟨.vbin .addd .x4 .x5, 4⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_vbin_flags .addd .x4 .x5 rfl)).trans (by decide)
theorem step_leave_flags_used : (step ⟨.leave, 1⟩ f).flags.zf = true := (congrArg (·.zf) (step_leave_flags rfl)).trans (by decide)
theorem step_vmovgst_flags_used : (step ⟨.vmovgst .d at_rsi .x2, 4⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_vmovgst_flags .d at_rsi .x2 rfl rfl)).trans (by decide)
theorem step_mulx_flags_used : (step ⟨.mulx .q .rax .rbx (.reg .rsi), 5⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_mulx_flags rfl .rax .rbx .rsi (.inr rfl))).trans (by decide)
theorem step_vsha_flags_used : (step ⟨.vsha .msg1 .x2 .x4, 4⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_vsha_flags rfl .msg1 .x2 .x4)).trans (by decide)
theorem step_cext_flags_used : (step ⟨.cext .cdqe, 2⟩ f).flags.zf = true := (congrArg (·.zf) (step_cext_flags .cdqe rfl)).trans (by decide)
theorem step_cld_leaves_cf_used : (step ⟨.flagop .cld, 1⟩ f).flags.cf = true := (step_cld_leaves_cf rfl).trans (by decide)
theorem step_clc_leaves_df_used : (step ⟨.flagop .clc, 1⟩ { f with flags := { f.flags with df := true } }).flags.df = true :=
  (step_clc_leaves_df rfl).trans (by decide)
theorem step_inc_preserves_cf_used : (step ⟨.un .inc .q (.reg .rax), 3⟩ f).flags.cf = true := (step_inc_preserves_cf .q .rax rfl).trans (by decide)
theorem step_cmc_cmc_restores_cf_used : (step ⟨.flagop .cmc, 1⟩ (step ⟨.flagop .cmc, 1⟩ f)).flags.cf = true :=
  (step_cmc_cmc_restores_cf 1 rfl rfl).trans (by decide)

/-! ### The flags that are written -/

theorem step_bextr_flags_used : (step ⟨.bextr .q .rax (.reg .rbx) .rcx, 5⟩ f).flags.cf = false := (step_bextr_flags rfl .rax .rbx .rcx (.inr rfl)).2.1
/-- A source of zero: CF, here and in the next one ZF too. -/
theorem step_blsmsk_flags_used : (step ⟨.blsx true .q .rax (.reg .rcx), 5⟩ u).flags.cf = true :=
  (step_blsmsk_flags rfl .rax .rcx (.inr rfl)).2.2.trans (by decide)
theorem step_blsr_flags_used : (step ⟨.blsx false .q .rax (.reg .rcx), 5⟩ u).flags.zf = true :=
  (step_blsr_flags rfl .rax .rcx (.inr rfl)).1.trans (by decide)
/-- An index of 64 at 64 bits is past the end. -/
theorem step_bzhi_cf_used : (step ⟨.bzhi .q .rax (.reg .rbx) .rcx, 5⟩ { u with regs := { u.regs with rcx := 64 } }).flags.cf = true :=
  (step_bzhi_cf rfl .rax .rbx .rcx (.inr rfl)).trans (by decide)
/-- An odd source, so the count is zero. -/
theorem step_tzcnt_zf_used : (step ⟨.bitcnt .tzcnt .q .rax (.reg .rbx), 5⟩ { u with regs := { u.regs with rbx := 1 } }).flags.zf = true :=
  (step_tzcnt_zf rfl (by decide) rfl).trans (by decide)
theorem step_blsi_cf_used : (step ⟨.bitcnt .blsi .q .rax (.reg .rbx), 5⟩ u).flags.cf = true := (step_blsi_cf rfl (by decide) rfl).trans (by decide)
theorem step_bsr_zf_used : (step ⟨.bitcnt .bsr .q .rax (.reg .rcx), 4⟩ u).flags.zf = true := (step_bsr_zf rfl (by decide) rfl).trans (by decide)

/-! ### How many undefined bits a step draws -/

theorem step_adx_oracle_used : (step ⟨.adx false .q .rax (.reg .rbx), 6⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_adx_oracle false rfl .rax .rbx (.inr rfl))).trans (by decide)
theorem step_add_oracle_used : (step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_add_oracle .q .rax .rbx rfl)).trans (by decide)
theorem step_movx_oracle_used : (step ⟨.movx .zero .q .b .rax (.reg .rbx), 4⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_movx_oracle .zero .q .b .rax .rbx rfl)).trans (by decide)
theorem step_flagop_oracle_used : (step ⟨.flagop .stc, 1⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_flagop_oracle .stc rfl)).trans (by decide)
theorem step_movx_memsrc_oracle_used : (step ⟨.movx .sign .q .b .rax (.mem at_rsi), 4⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_movx_memsrc_oracle .sign .q .b .rax at_rsi rfl rfl)).trans (by decide)
theorem step_loop_oracle_used : (step ⟨.loop .loop false 0x10, 2⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_loop_oracle .loop false 0x10 rfl)).trans (by decide)
theorem step_cext_oracle_used : (step ⟨.cext .cdqe, 2⟩ o).oracle.cursor = 5 := (congrArg (·.cursor) (step_cext_oracle .cdqe rfl)).trans (by decide)
theorem step_mulx_oracle_used : (step ⟨.mulx .q .rax .rbx (.reg .rsi), 5⟩ o).oracle.cursor = 5 :=
  (congrArg (·.cursor) (step_mulx_oracle rfl .rax .rbx .rsi (.inr rfl))).trans (by decide)
/-- AF after AND is undefined: one bit. -/
theorem step_and_oracle_used : (step ⟨.bin .and .q (.reg .rax) (.reg .rbx), 3⟩ o).oracle.cursor = 6 :=
  (step_and_oracle .q .rax .rbx rfl).trans (by decide)

/-! ### Registers and RIP -/

theorem step_cqto_leaves_rax_used : (step ⟨.cext .cqo, 2⟩ u).regs.get .rax = 12 := (step_cqto_leaves_rax rfl).trans (by decide)
theorem step_loop_q_counter_used : (step ⟨.loop .loop false 0x10, 2⟩ { u with regs := { u.regs with rcx := 5 } }).regs.get .rcx = 4 :=
  (step_loop_q_counter .loop 0x10 rfl).trans (by decide)
theorem step_strop_stos_rsi_used : (step ⟨.strop .stos .b, 1⟩ u).regs.get .rsi = 0x2000 := (step_strop_stos_rsi rfl).trans (by decide)
theorem step_strop_scas_rsi_used : (step ⟨.strop .scas .b, 1⟩ u).regs.get .rsi = 0x2000 := (step_strop_scas_rsi rfl).trans (by decide)
theorem step_strop_lods_rdi_used : (step ⟨.strop .lods .b, 1⟩ u).regs.get .rdi = 0x800000000000 := (step_strop_lods_rdi rfl).trans (by decide)
theorem step_leave_rbp_used : (step ⟨.leave, 1⟩ { u with regs := { u.regs with rbp := 0x2000 } }).regs.get .rbp = 7 :=
  (step_leave_rbp rfl).trans (by decide)
theorem step_repstrop_decrements_rcx_used :
    (step ⟨.repstrop .rep .movs .b, 2⟩ { u with regs := { u.regs with rcx := 2, rdi := 0x3000 } }).regs.get .rcx = 1 :=
  (step_repstrop_decrements_rcx rfl rfl (by decide)).trans (by decide)
/-- RAX is 12 and RBX is 10: RAX takes the 10, and RBX keeps it. -/
theorem step_cmpxchg_unequal_writes_acc_used : (step ⟨.cmpxchg .q (.reg .rbx) .rsi, 4⟩ u).regs.get .rax = 10 :=
  (step_cmpxchg_unequal_writes_acc rfl (by decide) (by decide)).trans (by decide)
theorem step_cmpxchg_unequal_leaves_dest_used : (step ⟨.cmpxchg .q (.reg .rbx) .rsi, 4⟩ u).regs.get .rbx = 10 :=
  (step_cmpxchg_unequal_leaves_dest rfl (by decide) (by decide)).trans (by decide)
theorem step_cmpxchg_equal_used : (step ⟨.cmpxchg .q (.reg .rbx) .rsi, 4⟩ { u with regs := { u.regs with rax := 10 } }).regs.get .rbx = 0x2000 :=
  (congrArg (·.get .rbx) (step_cmpxchg_equal rfl (by decide) (by decide))).trans (by decide)
theorem step_flagop_regs_used : (step ⟨.flagop .stc, 1⟩ u).regs.get .rax = 12 := (congrArg (·.get .rax) (step_flagop_regs .stc rfl)).trans (by decide)
theorem step_vmovgst_regs_used : (step ⟨.vmovgst .d at_rsi .x2, 4⟩ u).regs.get .rax = 12 :=
  (congrArg (·.get .rax) (step_vmovgst_regs .d at_rsi .x2 rfl rfl)).trans (by decide)
theorem step_vbin_regs_used : (step ⟨.vbin .addd .x4 .x5, 4⟩ u).regs.get .rax = 12 :=
  (congrArg (·.get .rax) (step_vbin_regs .addd .x4 .x5 rfl)).trans (by decide)
theorem step_vcomism_regs_used : (step ⟨.vcomism false .d .x4 at_rsi, 3⟩ u).regs.get .rax = 12 :=
  (congrArg (·.get .rax) (step_vcomism_regs false .d .x4 at_rsi rfl rfl)).trans (by decide)
/-- No 8-bit POPCNT exists. -/
theorem step_bitcnt_declined_used : (step ⟨.bitcnt .popcnt .b .rax (.reg .rbx), 4⟩ u).regs.get .rax = 12 :=
  (congrArg (·.get .rax) (step_bitcnt_declined .popcnt rfl (by decide)).1).trans (by decide)
theorem step_rorx_reg_used : (step ⟨.rorx .q .rax (.reg .rbx) 1, 6⟩ u).regs.get .rax = 5 :=
  (congrArg (·.regs.get .rax) (step_rorx_reg rfl .rax .rbx 1 (.inr rfl))).trans (by decide)
/-- 2^62 times 10 is 2^65 and 2^63: the high half is 2. -/
theorem step_mulx_same_dest_is_high_used :
    (step ⟨.mulx .q .rax .rax (.reg .rbx), 5⟩ { u with regs := { u.regs with rdx := 0x4000000000000000 } }).getReg .q .rax = 2 :=
  (step_mulx_same_dest_is_high rfl .rax .rbx (.inr rfl)).trans (by decide)
theorem step_imul3_ignores_dest_used : (step ⟨.imulr .q .rax (.reg .rbx) (some 3), 4⟩ (u.setReg .q .rax 99)).getReg .q .rax = 30 :=
  (step_imul3_ignores_dest rfl .rax .rbx (by decide) 3 99 (by decide)).trans (by decide)
theorem step_rdssp_nop_used : (step ⟨.rdssp .rax, 5⟩ u).rip = 0x105 := (congrArg (·.rip) (step_rdssp_nop .rax rfl)).trans (by decide)
/-- One iteration, and RIP is still at the instruction. -/
theorem step_rep_rip_unmoved_used : (step ⟨.repstrop .rep .movs .b, 2⟩ { u with regs := { u.regs with rcx := 1, rdi := 0x3000 } }).rip = 0x100 :=
  (step_rep_rip_unmoved rfl rfl (by decide)).trans (by decide)

/-! ### Memory -/

theorem step_vbin_mem_used : (step ⟨.vbin .addd .x4 .x5, 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_vbin_mem .addd .x4 .x5 rfl)).trans (by decide)
theorem step_adc_reg_op_mem_used : (step ⟨.bin .adc .q (.reg .rax) (.imm 1), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_adc_reg_op_mem .q .rax false (.imm 1) rfl rfl)).trans (by decide)
theorem step_sbb_reg_op_mem_used : (step ⟨.bin .sbb .q (.reg .rax) (.imm 1), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_sbb_reg_op_mem .q .rax false (.imm 1) rfl rfl)).trans (by decide)
theorem step_xor_reg_op_mem_used : (step ⟨.bin .xor .q (.reg .rax) (.imm 1), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_xor_reg_op_mem .q .rax false (.imm 1) rfl rfl)).trans (by decide)
theorem step_test_reg_reg_mem_used : (step ⟨.bin .test .q (.reg .rax) (.reg .rbx), 3⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_test_reg_reg_mem .q .rax .rbx rfl)).trans (by decide)
theorem step_not_reg_mem_used : (step ⟨.un .not .q (.reg .rbx), 3⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_not_reg_mem .q .rbx rfl)).trans (by decide)
theorem step_shift_reg_zero_mem_used : (step ⟨.shift .shl .q (.reg .rax) (.imm8 0), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_shift_reg_zero_mem .shl .q .rax 0 rfl (by decide))).trans (by decide)
theorem step_shift_reg_nonzero_mem_used : (step ⟨.shift .shl .q (.reg .rax) (.imm8 3), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_shift_reg_nonzero_mem .shl .q .rax 3 rfl (by decide))).trans (by decide)
theorem step_strop_scas_mem_used : (step ⟨.strop .scas .b, 1⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_strop_scas_mem rfl)).trans (by decide)
theorem step_strop_cmps_mem_used : (step ⟨.strop .cmps .b, 1⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_strop_cmps_mem rfl)).trans (by decide)
theorem step_movx_mem_used : (step ⟨.movx .zero .q .b .rax (.reg .rbx), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_movx_mem .zero .q .b .rax .rbx rfl)).trans (by decide)
theorem step_movx_memsrc_mem_used : (step ⟨.movx .sign .q .b .rax (.mem at_rsi), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_movx_memsrc_mem .sign .q .b .rax at_rsi rfl rfl)).trans (by decide)
theorem step_loop_mem_used : (step ⟨.loop .loop false 0x10, 2⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_loop_mem .loop false 0x10 rfl)).trans (by decide)
theorem step_xchg_mem_reg_used : (step ⟨.xchg .q (.mem at_rsi) (.reg .rax), 3⟩ u).mem.readSize .q 0x2000 = 12 :=
  (congrArg (·.mem.readSize .q 0x2000) (step_xchg_mem_reg .q at_rsi .rax rfl)).trans (by decide)

/-! ### What stops, and what does not -/

/-- VPERMILPS has no legacy encoding. -/
theorem step_vbin_not_xmm_taken_used : (step ⟨.vbin .permilps .x1 .x2, 5⟩ u).stopped = true :=
  step_vbin_not_xmm_taken .permilps .x1 .x2 rfl (by decide)
theorem vbinm_not_xmm_taken_used : (step ⟨.vbinm .permilps .x1 at_rsi, 5⟩ u).stopped = true :=
  vbinm_not_xmm_taken .permilps .x1 at_rsi rfl rfl (by decide)
theorem step_div_refuses_iff_used : (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ u).stopped = true := (step_div_refuses_iff rfl rfl).2 (by decide)
theorem step_adx_narrow_refuses_used : (step ⟨.adx false .b .rax (.reg .rbx), 6⟩ u).stopped = true :=
  step_adx_narrow_refuses false .rax (.reg .rbx) rfl (.inl rfl)
theorem step_andn_narrow_refuses_used : (step ⟨.andn .w .rax .rbx (.reg .rcx), 5⟩ u).stopped = true :=
  step_andn_narrow_refuses .rax .rbx (.reg .rcx) rfl (.inr rfl)
theorem step_vmov_store_only_used : (step ⟨.vmov .ntps .x1 .x2, 3⟩ u).stopped = true := step_vmov_store_only .ntps .x1 .x2 rfl rfl
theorem step_imulr_b_refuses_used : (step ⟨.imulr .b .rax (.reg .rbx) none, 4⟩ u).stopped = true := step_imulr_b_refuses rfl .rax none
theorem vload_unaligned_movdqu_runs_used : (step ⟨.vload .dqu .x1 { base := some .rsi, disp := 1 }, 4⟩ u).stopped = false :=
  vload_unaligned_movdqu_runs .dqu .x1 { base := some .rsi, disp := 1 } rfl rfl rfl
theorem vbinm_aligned_runs_used : (step ⟨.vbinm .addd .x2 at_rsi, 4⟩ u).stopped = false :=
  Batch15.vbinm_aligned_runs .addd .x2 at_rsi rfl rfl (by decide) (by decide) (by decide)

/-! ### Vectors -/

/-- The control's bytes are 00 00 80 3F and zeros: byte 0 of the 5 but for a zero at byte 2 (top bit) and byte 15 at byte 3. -/
theorem vexbin_shufb_is_vexshufb_used : (step ⟨.vex (.vexbin .shufb .x1 .x2 .x4), 5⟩ u).getXmm .x1 = 0x05050505050505050505050500000505 :=
  (congrArg (·.getXmm .x1) (vexbin_shufb_is_vexshufb .x1 .x2 .x4 rfl)).trans (by decide)
/-- The control is the 7 in memory: byte 7 of the 5, then byte 0 fifteen times. -/
theorem vexbinm_shufb_is_vexshufbm_used : (step ⟨.vex (.vexbinm .shufb .x1 .x2 at_rsi), 5⟩ u).getXmm .x1 = 0x05050505050505050505050505050500 :=
  (congrArg (·.getXmm .x1) (vexbinm_shufb_is_vexshufbm .x1 .x2 at_rsi rfl rfl)).trans (by decide)
theorem vmovq_zeroes_upper_used : (step ⟨.vmovq .x4 .x2, 4⟩ (u.setXmm .x2 0x90000000000000005)).getXmm .x4 = 5 :=
  (vmovq_zeroes_upper .x4 .x2 rfl).trans (by decide)
theorem step_vinsr_reg_used : (step ⟨.vinsr .d .x2 (.reg .rbx) 1, 6⟩ u).getXmm .x2 = 0xA00000005 :=
  (congrArg (·.getXmm .x2) (step_vinsr_reg rfl .x2 .rbx 1 (.inl rfl))).trans (by decide)
theorem vmovsld_zeroes_upper_used : (step ⟨.vmovsld .d .x4 at_rsi, 4⟩ (u.setXmm .x4 0x900000000000000000)).getXmm .x4 = 7 :=
  (vmovsld_zeroes_upper .d .x4 at_rsi rfl rfl).trans (by decide)
theorem vmovg_to_xmm_zeroes_upper_used : (step ⟨.vmovg true .q .x4 .rbx, 5⟩ (u.setXmm .x4 0x900000000000000000)).getXmm .x4 = 10 :=
  (vmovg_to_xmm_zeroes_upper .q .x4 .rbx rfl).trans (by decide)
theorem vmovs_low_from_src_used : ((step ⟨.vmovs .d .x4 .x5, 4⟩ u).getXmm .x4).getLsbD 30 = true :=
  (vmovs_low_from_src .d .x4 .x5 rfl 30 (by decide)).trans (by decide)
theorem step_vextr_narrow_zero_extends_used :
    (step ⟨.vextr false .b (.reg .rax) .x2 0, 6⟩ { u with regs := { u.regs with rax := 0xFFFFFFFFFFFFFFFF } }).regs.get .rax = 5 :=
  (congrArg (·.regs.get .rax) (step_vextr_narrow_zero_extends .rax .x2 0 rfl (.inl rfl))).trans (by decide)
theorem vbinm_is_vbin_with_a_loaded_operand_used : (step ⟨.vbinm .addd .x2 at_rsi, 4⟩ u).xmm.get .x2 = 12 :=
  (Batch15.vbinm_is_vbin_with_a_loaded_operand .addd .x2 at_rsi rfl rfl (by decide) (by decide) (by decide)).trans (by decide)
/-- The second operand has a bit at 32, which the form does not read. -/
theorem sha256msg1_reads_src2_low_used : shaApply .msg1 shaA 0x100000002 0 = 0x04008004080100030600C00204008001 :=
  (sha256msg1_reads_src2_low shaA 0x100000002 2 0 (by decide)).trans (by decide)
/-- The low two dwords of the second operand are 2 and 1, which the form does not read. -/
theorem sha256msg2_reads_src2_high_used : shaApply .msg2 shaA shaB 0 = 0x980140F55400A08C0003C00200022001 :=
  (sha256msg2_reads_src2_high shaA shaB 0x00000006000000050000000000000000 0 (by decide) (by decide)).trans (by decide)

/-! ### MMX -/

theorem mmovq_copies_used : (step ⟨.mmovq .m0 .m1, 3⟩ m).getMm .m0 = 9 := (mmovq_copies .m0 .m1 rfl).trans (by decide)
theorem mmovg_to_mm_zero_extends_used : (step ⟨.mmovg true .d .m0 .rbx, 3⟩ m).getMm .m0 = 10 :=
  (mmovg_to_mm_zero_extends .d .m0 .rbx rfl).trans (by decide)
theorem mmovg_to_mm_touches_x87_used : (step ⟨.mmovg true .d .m0 .rbx, 3⟩ m).mmx.fpTop = 0 := (mmovg_to_mm_touches_x87 .d .m0 .rbx rfl).2
theorem mmpextrw_touches_x87_used : (step ⟨.mmpextrw .rax .m1 0, 4⟩ m).mmx.fpTop = 0 := (mmpextrw_touches_x87 .rax .m1 0 rfl).2
theorem mmovqst_touches_x87_used : (step ⟨.mmovqst at_rsi .m1, 3⟩ m).mmx.fpTop = 0 := (mmovqst_touches_x87 at_rsi .m1 rfl rfl).2
theorem mmovmskb_touches_x87_used : (step ⟨.mmovmskb .rax .m1, 3⟩ m).mmx.fpTop = 0 := (mmovmskb_touches_x87 .rax .m1 rfl).2
theorem mmovx_touches_x87_used : (step ⟨.mmovx true .m0 .x2, 4⟩ m).mmx.fpTop = 0 := (mmovx_touches_x87 true .m0 .x2 rfl).2

/-! ### Values -/

theorem ssatW_high_used : ssatW 0x8000 = 0x7FFF := ssatW_high (by decide) (by decide)
theorem bextr_start_past_used : Value.bextr .q 5 64 = 0 := bextr_start_past 5 64 (by decide)

end X86.Tests.Used3
