/-
# Tests.TheoremsUsed4 — D671 (row 411): 37 theorems of the model's other modules that had a hypothesis and no use, each used at one point

The form, the state `u` and the limits are `Tests/TheoremsUsed2.lean`'s. The thirteen on `lockIllegal` take a memory operand without the prefix: a
register would meet their hypothesis whatever it said. `agreeOutside_rfl` and `agreeOutside_trans` are used inside one use, on a memory with two writes.

Two theorems of `X86/Program.lean` are NOT here: `loaded_empty` and `holdsBytes_nil` speak of every member of an empty list, so their hypothesis can
never hold, on purpose. Their use is the one place that wants them, `hyps_default` in `Tests/Logic.lean`.

⚠️ ONE POINT EACH. A use says that the hypotheses can hold, never that the theorem is the one wanted. LANE. Personal lane, public sources only.
-/
import Tests.TheoremsUsed2

namespace X86.Tests.Used4
open X86.Tests.Used2 (u at_rsi)

/-! ### The LOCK prefix -/

theorem lockIllegal_rorx_used : (Op.rorx .q .rax (.mem at_rsi) 3).lockIllegal = false := lockIllegal_rorx .q .rax (.mem at_rsi) 3 rfl
theorem lockIllegal_dshift_used : (Op.dshift .shld .q (.mem at_rsi) .rax .cl).lockIllegal = false := lockIllegal_dshift .shld .q (.mem at_rsi) .rax .cl rfl
theorem lockIllegal_muldiv_used : (Op.muldiv .div .q (.mem at_rsi)).lockIllegal = false := lockIllegal_muldiv .div .q (.mem at_rsi) rfl
theorem lockIllegal_blsx_used : (Op.blsx true .q .rax (.mem at_rsi)).lockIllegal = false := lockIllegal_blsx true .q .rax (.mem at_rsi) rfl
theorem lockIllegal_vinsr_used : (Op.vinsr .q .x1 (.mem at_rsi) 0).lockIllegal = false := lockIllegal_vinsr .q .x1 (.mem at_rsi) 0 rfl
theorem lockIllegal_mulx_used : (Op.mulx .q .rax .rbx (.mem at_rsi)).lockIllegal = false := lockIllegal_mulx .q .rax .rbx (.mem at_rsi) rfl
theorem lockIllegal_imulr_used : (Op.imulr .q .rax (.mem at_rsi) none).lockIllegal = false := lockIllegal_imulr .q .rax (.mem at_rsi) none rfl
theorem lockIllegal_bzhi_used : (Op.bzhi .q .rax (.mem at_rsi) .rcx).lockIllegal = false := lockIllegal_bzhi .q .rax (.mem at_rsi) .rcx rfl
theorem lockIllegal_andn_used : (Op.andn .q .rax .rbx (.mem at_rsi)).lockIllegal = false := lockIllegal_andn .q .rax .rbx (.mem at_rsi) rfl
theorem lockIllegal_pbits_used : (Op.pbits false .q .rax .rbx (.mem at_rsi)).lockIllegal = false := lockIllegal_pbits false .q .rax .rbx (.mem at_rsi) rfl
theorem lockIllegal_bextr_used : (Op.bextr .q .rax (.mem at_rsi) .rcx).lockIllegal = false := lockIllegal_bextr .q .rax (.mem at_rsi) .rcx rfl
theorem lockIllegal_bitcnt_used : (Op.bitcnt .popcnt .q .rax (.mem at_rsi)).lockIllegal = false := lockIllegal_bitcnt .popcnt .q .rax (.mem at_rsi) rfl
theorem lockIllegal_adx_used : (Op.adx false .q .rax (.mem at_rsi)).lockIllegal = false := lockIllegal_adx false .q .rax (.mem at_rsi) rfl

/-! ### State and values -/

theorem withSimd_zero_used : (u.withSimd 0#32 (·.setRip 5)).rip = 5 := congrArg (·.rip) (Cpu.withSimd_zero u (·.setRip 5) (by decide))
theorem getReg_setReg_ne_used : (u.setReg .q .rbx 99).getReg .q .rax = 12 :=
  (Cpu.getReg_setReg_ne u .q .q .rbx .rax 99 (by decide)).trans (by decide)
/-- The first reason stays. -/
theorem halt_of_stopped_used : ({ u with ms := some (.byDesign "first") }.halt (.byDesign "second")).ms = some (.byDesign "first") :=
  congrArg (·.ms) (Cpu.halt_of_stopped { u with ms := some (.byDesign "first") } (.byDesign "second") (.byDesign "first") rfl)
theorem get_set_ne_used : (({ mm1 := 9 } : Mmxs).set .m0 5).get .m1 = 9 := (Mmxs.get_set_ne { mm1 := 9 } .m0 .m1 5 (by decide)).trans (by decide)
theorem addr_of_no_seg_used : at_rsi.addr u 0x103 = 0x2000 := (Ea.addr_of_no_seg at_rsi u 0x103 rfl).trans (by decide)
theorem writeView_d_clears_high_used : (Value.writeView .d 0xFFFFFFFFFFFFFFFF 0).getLsbD 40 = false :=
  Value.writeView_d_clears_high 0xFFFFFFFFFFFFFFFF 0 40 (by decide)
theorem writeView_low_used : (Value.writeView .b 0 1).getLsbD 0 = true :=
  (Value.writeView_low .b (.inr rfl) 0 1 0 (by decide)).trans (by decide)
theorem writeView_preserves_high_used : (Value.writeView .b 0x100 0).getLsbD 8 = true :=
  (Value.writeView_preserves_high .b (.inr rfl) 0x100 0 8 (by decide)).trans (by decide)
theorem trunc_getLsbD_low_used : (Value.trunc .b 0x80).getLsbD 7 = true := (Value.trunc_getLsbD_low .b 0x80 7 (by decide)).trans (by decide)

/-! ### Vectors -/

/-- XMM2 with a 9 in the upper half of its YMM register. -/
def y : Cpu := { u with xmm := { u.xmm with hi := u.xmm.hi.set .x2 9 } }
theorem setVex128_hi_ne_used : (y.xmm.setVex128 .x1 3).hi.get .x2 = 9 := (Xmms.setVex128_hi_ne y.xmm .x1 .x2 3 (by decide)).trans (by decide)
theorem getXmm_setXmmVex128_ne_used : (y.setXmmVex128 .x1 3).getXmm .x2 = 5 := (Cpu.getXmm_setXmmVex128_ne y .x1 .x2 3 (by decide)).trans (by decide)
theorem getYmmHi_setXmmVex128_ne_used : (y.setXmmVex128 .x1 3).getYmmHi .x2 = 9 :=
  (Cpu.getYmmHi_setXmmVex128_ne y .x1 .x2 3 (by decide)).trans (by decide)
/-- 1.0 as a single, for the two bounds. -/
theorem rcpCanon_within_used : Bound.rcpWithin 0x3F800000 (Bound.rcpCanon 0x3F800000) = true :=
  Bound.rcpCanon_within 0x3F800000 (by decide) (by decide) (by decide)
theorem rsqrtCanon_within_used : Bound.rsqrtWithin 0x3F800000 (Bound.rsqrtCanon 0x3F800000) = true :=
  Bound.rsqrtCanon_within 0x3F800000 (by decide) (by decide)

/-! ### Programs -/

/-- One instruction, `stc`, at `u`'s RIP. -/
def one : Program := ⟨[(0x100, ⟨.flagop .stc, 1⟩)]⟩
theorem runP_block_then_used : (runP one (1 + 0) u).flags.cf = true :=
  (congrArg (·.flags.cf) (runP_block_then one [⟨.flagop .stc, 1⟩] u 0 ⟨by rfl, by rfl, trivial⟩)).trans (by decide)
/-- The second step stops, at 0x101, and five more change nothing. -/
theorem runP_final_used : (runP one (2 + 5) u).rip = 0x101 := (congrArg (·.rip) (runP_final (p := one) (s := u) 2 5 (by decide))).trans (by decide)
/-- No step of `one` moves a register, from any state: `stc` runs, and off the program it stops. -/
theorem runP_safe_used : (runP one 3 u).regs.get .rax = 12 :=
  runP_safe one (·.regs = u.regs) (·.regs.get .rax = 12)
    (fun s h => by
      show (stepP one s).regs = u.regs
      unfold stepP
      split
      · exact h
      · next hs =>
        split
        · next i hi =>
          have e : i = ⟨.flagop .stc, 1⟩ := by
            first
            | (simp [one, Program.at?] at hi; exact hi.2.symm)
            | (simp only [one, Program.at?, List.find?] at hi; split at hi <;> simp_all)
          rw [e, step_flagop_regs _ (live_of_not_stopped hs)]; exact h
        · rw [halt_regs]; exact h)
    (fun s h => by rw [h]; decide) 3 u rfl
theorem region_disjoint_below_used : ¬ Below 0x1000 0x2004 :=
  region_disjoint_below (rsp0 := 0x1000) (b := 0x2000) (len := 8) (by decide) (by decide) 0x2004 ⟨4, by decide, by decide⟩
theorem region_disjoint_of_le'_used : ¬ Region 0x3000 8 0x2004 :=
  region_disjoint_of_le' (b1 := 0x2000) (b2 := 0x3000) (n1 := 8) (n2 := 8) (by decide) (by decide) (by decide) 0x2004 ⟨4, by decide, by decide⟩
/-- The last byte of a table of 256 dwords. -/
theorem table_entry_in_region_used : Region 0x2000 1024 (0x2000 + BitVec.ofNat 64 (4 * 255) + BitVec.ofNat 64 3) :=
  table_entry_in_region 0x2000 255 (by decide) 3 (by decide)
/-- `u`'s memory after one write below 0x1000, and after a second. -/
def low1 : Mem := u.mem.write 0xFF8 1
def low2 : Mem := low1.write 0xFF0 2
/-- The second write is there, and the 7 at 0x2000 came through both. -/
theorem read_of_agreeOutside_disjoint_used : low2.read 0xFF0 = 2 ∧ low2.read 0x2000 = 7 :=
  ⟨by decide,
   (read_of_agreeOutside_disjoint
      (agreeOutside_trans (agreeOutside_write (a := 0xFF8) (v := 1) (agreeOutside_rfl (Below 0x1000) u.mem) (by unfold Below; decide))
        (agreeOutside_write (a := 0xFF0) (v := 2) (agreeOutside_rfl (Below 0x1000) low1) (by unfold Below; decide)))
      (region_disjoint_below (b := 0x2000) (len := 8) (by decide) (by decide)) 0x2000 ⟨0, by decide, by decide⟩).symm.trans (by decide)⟩
theorem calleeSaved_rfl_used : u.getReg .q .rbx = 10 := (calleeSaved_rfl u .rbx (by simp)).trans (by decide)

end X86.Tests.Used4
