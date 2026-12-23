/-
# Tests.TheoremsUsed2 — D671 (row 411): fifty more theorems that had a hypothesis and no use, each used at one state

The form is `Tests/TheoremsUsed.lean`'s (D666): each theorem here takes one theorem of `X86/Theorems.lean` to a concrete state, discharges
every hypothesis there, and reads one value off the result. The fifty stood on the adoption list of the vacuity census (D518), and their
rows leave it with this file.

Most are FRAME theorems (`flags = s.flags`), and the state has to be able to show a broken frame: `f` has CF and ZF set, memory holds a 7
at 0x2000, RAX holds 12. A frame theorem whose right side were the empty state would be red here.

⚠️ ONE POINT EACH. A use says that the hypotheses can hold, never that the theorem is the one wanted: the anchors and the vectors say
that. LANE. Personal lane, public sources only. See CLAUDE.md.
-/
import X86

namespace X86.Tests.Used2

/-- One live state: RAX 12, RBX 10, RCX 0, RSP 0x1000, RSI 0x2000 with 7 there, RDI not canonical, 5 in XMM2, 1.0 and 2.0 in XMM4 and XMM5. -/
def u : Cpu :=
  ((({ regs := { rax := 12, rbx := 10, rsp := 0x1000, rsi := 0x2000, rdi := 0x800000000000 }, rip := 0x100,
       mem := ({} : Cpu).mem.writeSize .q 0x2000 7 } : Cpu).setXmm .x2 5).setXmm .x4 0x3F800000).setXmm .x5 0x40000000

/-- The same with CF and ZF set, for the theorems that say a flag stays or goes. -/
def f : Cpu := { u with flags := { u.flags with cf := true, zf := true } }

/-- The operand `(%rsi)`. -/
def at_rsi : Ea := { base := some .rsi }

/-! ### The flags that stay -/

theorem step_vmovs_flags_used : (step ⟨.vmovs .d .x4 .x5, 4⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_vmovs_flags .d .x4 .x5 rfl)).trans (by decide)
theorem step_vextr_flags_used : (step ⟨.vextr false .d (.reg .rax) .x2 0, 6⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_vextr_flags rfl .rax .x2 0 (.inl rfl))).trans (by decide)
theorem step_not_flags_used : (step ⟨.un .not .q (.reg .rbx), 3⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_not_flags .q .rbx rfl)).trans (by decide)
theorem step_xchg_flags_used : (step ⟨.xchg .q (.reg .rax) (.reg .rbx), 3⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_xchg_flags .q .rax .rbx rfl)).trans (by decide)
theorem step_loop_flags_used : (step ⟨.loop .loop false 0x10, 2⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_loop_flags .loop false 0x10 rfl)).trans (by decide)
theorem step_pbits_flags_used : (step ⟨.pbits false .q .rax .rbx (.reg .rcx), 5⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_pbits_flags false rfl .rax .rbx .rcx (.inr rfl)).1).trans (by decide)
theorem step_rorx_flags_used : (step ⟨.rorx .q .rax (.reg .rbx) 3, 6⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_rorx_flags rfl .rax .rbx 3 (.inr rfl)).1).trans (by decide)
theorem step_vmov_flags_used : (step ⟨.vmov .aps .x4 .x5, 3⟩ f).flags.zf = true :=
  (congrArg (·.zf) (step_vmov_flags .aps .x4 .x5 rfl rfl rfl)).trans (by decide)
/-- ADCX writes CF alone, so ZF stays; ADOX writes OF alone, so CF does. -/
theorem step_adcx_keeps_other_flags_used : (step ⟨.adx false .q .rax (.reg .rbx), 6⟩ f).flags.zf = true :=
  (step_adcx_keeps_other_flags rfl .rax .rbx (.inr rfl)).2.2.1.trans (by decide)
theorem step_adox_keeps_other_flags_used : (step ⟨.adx true .q .rax (.reg .rbx), 6⟩ f).flags.cf = true :=
  (step_adox_keeps_other_flags rfl .rax .rbx (.inr rfl)).1.trans (by decide)

/-! ### The flags that are written -/

/-- A source of zero: CF. -/
theorem step_lzcnt_cf_used : (step ⟨.bitcnt .lzcnt .q .rax (.reg .rcx), 5⟩ u).flags.cf = true :=
  (step_lzcnt_cf rfl (by decide) rfl).trans (by decide)
/-- The top bit set, so the count is zero: ZF. -/
theorem step_lzcnt_zf_used :
    (step ⟨.bitcnt .lzcnt .q .rax (.reg .rbx), 5⟩ { u with regs := { u.regs with rbx := 0x8000000000000000 } }).flags.zf = true :=
  (step_lzcnt_zf rfl (by decide) rfl).trans (by decide)
theorem step_bsf_zf_used : (step ⟨.bitcnt .bsf .q .rax (.reg .rcx), 4⟩ u).flags.zf = true :=
  (step_bsf_zf rfl (by decide) rfl).trans (by decide)
theorem step_popcnt_clears_used : (step ⟨.bitcnt .popcnt .q .rax (.reg .rbx), 5⟩ f).flags.cf = false :=
  (step_popcnt_clears rfl (by decide) rfl).1
theorem step_andn_cf_of_used : (step ⟨.andn .q .rax .rbx (.reg .rcx), 5⟩ f).flags.cf = false :=
  (step_andn_cf_of rfl .rax .rbx .rcx (.inr rfl)).1

/-! ### Registers and values -/

theorem step_vmovs_regs_used : (step ⟨.vmovs .d .x4 .x5, 4⟩ u).regs.get .rax = 12 :=
  (congrArg (·.get .rax) (step_vmovs_regs .d .x4 .x5 rfl)).trans (by decide)
theorem setMdPair_wide_writes_rdx_used : (u.setMdPair .q 3 4).getReg .q .rdx = 4 :=
  (setMdPair_wide_writes_rdx u .q 3 4 (by decide)).trans (by decide)
theorem step_leave_rsp_used : (step ⟨.leave, 1⟩ { u with regs := { u.regs with rbp := 0x1800 } }).regs.get .rsp = 0x1808 :=
  (step_leave_rsp rfl).trans (by decide)
/-- An index past the width clears nothing but what the width cuts off. -/
theorem bzhi_index_past_used : Value.bzhi .d 0x10000000F 40 = 0xF :=
  (bzhi_index_past (sz := .d) 0x10000000F 40 (by decide)).trans (by decide)
theorem ssatW_low_used : ssatW 0xFFFF0000 = 0x8000 := ssatW_low (by decide)
theorem mmxAlignr_ge16_used : mmxAlignr 1 2 16 = 0 := mmxAlignr_ge16 1 2 16 (by decide)
theorem valignr_past_used : valignrApply 5 7 32 = 0 := valignr_past 5 7 32 (by decide)

/-! ### Memory -/

theorem step_vmovs_mem_used : (step ⟨.vmovs .d .x4 .x5, 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_vmovs_mem .d .x4 .x5 rfl)).trans (by decide)
theorem step_bitcnt_mem_used : (step ⟨.bitcnt .popcnt .q .rax (.reg .rbx), 5⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_bitcnt_mem .popcnt rfl)).trans (by decide)
theorem step_and_reg_op_mem_used : (step ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_and_reg_op_mem .q .rax false (.imm 1) rfl rfl)).trans (by decide)
theorem step_or_reg_op_mem_used : (step ⟨.bin .or .q (.reg .rax) (.imm 1), 4⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_or_reg_op_mem .q .rax false (.imm 1) rfl rfl)).trans (by decide)
theorem step_flagop_mem_used : (step ⟨.flagop .stc, 1⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_flagop_mem .stc rfl)).trans (by decide)
theorem step_xchg_mem_used : (step ⟨.xchg .q (.reg .rax) (.reg .rbx), 3⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_xchg_mem .q .rax .rbx rfl)).trans (by decide)
theorem step_leave_mem_used : (step ⟨.leave, 1⟩ u).mem.readSize .q 0x2000 = 7 :=
  (congrArg (·.readSize .q 0x2000) (step_leave_mem rfl)).trans (by decide)
/-- The low dword of XMM2 goes to memory, over the 7. -/
theorem step_vextr_mem_used : (step ⟨.vextr false .d (.mem at_rsi) .x2 0, 6⟩ u).mem.readSize .d 0x2000 = 5 :=
  (congrArg (·.mem.readSize .d 0x2000) (step_vextr_mem rfl at_rsi .x2 0 rfl (.inl rfl))).trans (by decide)
theorem step_movnti_used : (step ⟨.movnti .q (.mem at_rsi) .rax, 4⟩ u).mem.readSize .q 0x2000 = 12 :=
  (congrArg (·.mem.readSize .q 0x2000) (step_movnti rfl at_rsi rfl .rax (.inr rfl))).trans (by decide)
/-- One byte from (%rsi) to (%rdi): with RCX 1 the prefixed form does what the bare one does. -/
theorem step_repstrop_iterates_like_strop_used :
    (step ⟨.repstrop .rep .movs .b, 2⟩ { u with regs := { u.regs with rcx := 1, rdi := 0x3000 } }).mem.readSize .b 0x3000 = 7 :=
  (congrArg (·.readSize .b 0x3000) (step_repstrop_iterates_like_strop rfl rfl (by decide)).1).trans (by decide)

/-! ### Where control goes, and what stops -/

theorem step_leave_rip_used : (step ⟨.leave, 1⟩ u).rip = 0x101 := (step_leave_rip rfl).trans (by decide)
/-- The return address on the stack is not canonical: RIP stays. -/
theorem step_ret_refused_frame_used :
    (step ⟨.ret, 1⟩ { u with mem := u.mem.writeSize .q 0x1000 0x800000000000 }).rip = 0x100 :=
  (step_ret_refused_frame rfl (by decide)).2.1.trans (by decide)
theorem step_bt_mem_reg_noncanonical_used : (step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx), 4⟩ u).stopped = true :=
  (congrArg (·.stopped) (step_bt_mem_reg_noncanonical .q { base := some .rdi } .rcx false rfl rfl (by decide))).trans (by decide)
theorem step_idiv_refuses_iff_used : (step ⟨.muldiv .idiv .q (.reg .rcx), 3⟩ u).stopped = true :=
  (step_idiv_refuses_iff rfl rfl).2 (by decide)
theorem step_mulx_narrow_refuses_used : (step ⟨.mulx .b .rax .rbx (.reg .rcx), 5⟩ u).stopped = true :=
  step_mulx_narrow_refuses .rax .rbx (.reg .rcx) rfl (.inl rfl)
theorem step_rorx_narrow_refuses_used : (step ⟨.rorx .w .rax (.reg .rbx) 3, 6⟩ u).stopped = true :=
  step_rorx_narrow_refuses .rax (.reg .rbx) 3 rfl (.inr rfl)
theorem step_movnti_reg_refuses_used : (step ⟨.movnti .q (.reg .rax) .rbx, 4⟩ u).stopped = true :=
  step_movnti_reg_refuses .rax .rbx false rfl
theorem step_dshift_b_refuses_used : (step ⟨.dshift .shld .b (.reg .rax) .rbx (.imm8 1), 4⟩ u).stopped = true :=
  step_dshift_b_refuses .shld (.reg .rax) (.imm8 1) rfl
/-- `rep` on a compare: the prefix there is `repe` or `repne`. -/
theorem step_repstrop_declined_used : (step ⟨.repstrop .rep .cmps .b, 2⟩ u).stopped = true := step_repstrop_declined rfl rfl
theorem vshiftm_aligned_runs_used : (step ⟨.vshiftm .sll .w32 .x2 at_rsi, 4⟩ u).stopped = false :=
  Batch14.vshiftm_aligned_runs .sll .w32 .x2 at_rsi rfl rfl rfl (by decide)
theorem vshufm_aligned_runs_used : (step ⟨.vshufm .d .x1 at_rsi 0, 5⟩ u).stopped = false :=
  Batch14.vshufm_aligned_runs .d .x1 at_rsi 0 rfl rfl (by decide)

/-! ### Vectors -/

/-- Bit 100 of the destination is over the dword that is written. -/
theorem vmovs_preserves_upper_used :
    ((step ⟨.vmovs .d .x4 .x5, 4⟩ (u.setXmm .x4 0x10000000000000000000000000)).getXmm .x4).getLsbD 100 = true :=
  (vmovs_preserves_upper .d .x4 .x5 rfl 100 (by decide)).trans (by decide)
/-- XMM2 : XMM4 shifted down by four bytes: the 5 comes to the top dword. -/
theorem step_valignr_used : (step ⟨.valignr .x2 .x4 4, 6⟩ u).getXmm .x2 = 0x5000000000000000000000000 :=
  (congrArg (·.getXmm .x2) (step_valignr rfl .x2 .x4 4)).trans (by decide)
/-- The control's bytes are 00 00 80 3F and twelve zeros: byte 0 of the 5, but a zero at byte 2 (the top bit) and byte 15 at byte 3. -/
theorem step_vshufb_used : (step ⟨.vshufb .x2 .x4, 5⟩ u).getXmm .x2 = 0x05050505050505050505050500000505 :=
  (congrArg (·.getXmm .x2) (step_vshufb rfl .x2 .x4)).trans (by decide)
theorem vmovgld_zeroes_upper_used : (step ⟨.vmovgld .d .x4 at_rsi, 4⟩ (u.setXmm .x4 0x900000000000000000)).getXmm .x4 = 7 :=
  (vmovgld_zeroes_upper .d .x4 at_rsi rfl rfl).trans (by decide)
/-- W0 = 5 and W4 = 7: the low dword is 5 + σ0(0), the top one 0 + σ0(7), which is 7 rotated right by 7 and by 18. -/
theorem step_vsham_aligned_used : (step ⟨.vsham .msg1 .x2 at_rsi, 4⟩ u).getXmm .x2 = 0x0E01C000000000000000000000000005 :=
  (congrArg (·.getXmm .x2) (step_vsham_aligned .msg1 .x2 at_rsi rfl rfl (by decide))).trans (by decide)
/-- Two operands for the SHA forms, with every dword that a form reads its own number. The values below were worked out from FIPS 180-4's functions, away from
the model, by a script that gives SHA-256 of `abc` from the same three instructions. -/
abbrev shaA : BitVec 128 := 0x00000004000000030000000200000001
abbrev shaB : BitVec 128 := 0x00000006000000050000000200000001
/-- XMM0 has a bit at 64, which the form does not read. -/
theorem sha256rnds2_reads_xmm0_low_used : shaApply .rnds2 shaA shaB 0x10000000400000003 = 0x86F4EF70887019091CC08B8C08400107 :=
  (sha256rnds2_reads_xmm0_low shaA shaB 0x10000000400000003 0x400000003 (by decide) (by decide)).trans (by decide)
theorem sha_msg_ignores_xmm0_used : shaApply .msg1 shaA 2 9 = 0x04008004080100030600C00204008001 :=
  (sha_msg_ignores_xmm0 .msg1 (by decide) shaA 2 9 0).trans (by decide)

end X86.Tests.Used2
