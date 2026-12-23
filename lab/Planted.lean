/-
# Tests.TheoremsUsedX87 — D659 §6: the x87 theorems that have a hypothesis and had no use, each used at one state

The form is `Tests/TheoremsUsed.lean`'s (D666). The vacuity census called 25 theorems of this branch new and unused; most say that an x87 step
stops, over every state that meets five hypotheses, and nothing said that a state can meet the five. Each is taken to one here: the hypotheses are
discharged there, and one value is read off the result, for a stop the whole state.

⚠️ ONE POINT EACH. A use says that the hypotheses can hold, never that the theorem is the one wanted: the silicon pins say that. LANE. Personal
lane, public sources only. See CLAUDE.md.
-/
import X86
import Tests.X87Stops
import Tests.AnchorsX87X1
import Tests.AnchorsX87X2
import Tests.AnchorsX87Guards

namespace X86.Tests.UsedX87

/-- The operand `(%rsi)`. -/
def at_rsi : Ea := { base := some .rsi }

/-- One live state: RAX 12, RSI 0x2000 with 7 there, every x87 register empty, and the invalid-operation exception unmasked (FCW 0x037E). -/
def e : Cpu :=
  { regs := { rax := 12, rsi := 0x2000 }, rip := 0x100, mem := ({} : Cpu).mem.writeSize .q 0x2000 7, x87 := { fcw := 0x037E } }
/-- The same with every x87 register full. -/
def fl : Cpu := { e with mmx := { fpTag := 0 } }
/-- The same with ST(0) full and every other register empty: an exchange stops when EITHER of its two is. -/
def h : Cpu := { e with mmx := { fpTag := 0xFFFC } }
/-- Every exception masked, IE and SF set in the status word, 1.0 in ST(0) and 3.0 in ST(1), and only R7 empty. -/
def st : Cpu :=
  { e with mmx := { mm0 := 0x8000000000000000, mm1 := 0xC000000000000000, fpTag := 0xC000 }, x87 := { hi0 := 0x3FFF, hi1 := 0x4000, fsw := 0x0041 } }

/-! ### The stops, each with the whole state -/

theorem step_x87_fldMem_overflow_halts_used : step ⟨.x87 (.fldMem .f80 at_rsi), 2⟩ fl =
    { fl with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fldMem_overflow_halts .f80 at_rsi 2 fl rfl rfl (by decide) (by decide) (by decide)
theorem step_x87_fild_overflow_halts_used : step ⟨.x87 (.fild .i32 at_rsi), 2⟩ fl =
    { fl with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fild_overflow_halts .i32 at_rsi 2 fl rfl rfl (by decide) (by decide) (by decide)
theorem step_x87_fldConst_overflow_halts_used : step ⟨.x87 (.fldConst .pi), 2⟩ fl =
    { fl with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fldConst_overflow_halts .pi 2 fl rfl (by decide) (by decide) (by decide)
/-- A signalling NaN in memory, and room on the stack. -/
theorem step_x87_fldMem_f32_exc_halts_used :
    step ⟨.x87 (.fldMem .f32 at_rsi), 2⟩ { e with mem := e.mem.writeSize .d 0x2000 0x7F800001 } =
    { e with mem := e.mem.writeSize .d 0x2000 0x7F800001, ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fldMem_f32_exc_halts at_rsi 2 { e with mem := e.mem.writeSize .d 0x2000 0x7F800001 } rfl rfl (by decide) (by decide) (by decide)
theorem step_x87_fldMem_f64_exc_halts_used :
    step ⟨.x87 (.fldMem .f64 at_rsi), 2⟩ { e with mem := e.mem.writeSize .q 0x2000 0x7FF0000000000001 } =
    { e with mem := e.mem.writeSize .q 0x2000 0x7FF0000000000001, ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fldMem_f64_exc_halts at_rsi 2 { e with mem := e.mem.writeSize .q 0x2000 0x7FF0000000000001 } rfl rfl (by decide) (by decide)
    (by decide)
theorem step_x87_fldSt_underflow_halts_used : step ⟨.x87 (.fldSt 0), 2⟩ e =
    { e with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fldSt_underflow_halts 0 2 e rfl (by decide) (by decide) (by decide)
theorem step_x87_fldSt_overflow_halts_used : step ⟨.x87 (.fldSt 0), 2⟩ fl =
    { fl with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fldSt_overflow_halts 0 2 fl rfl (by decide) (by decide) (by decide) (by decide)
theorem step_x87_fstpSt_underflow_halts_used : step ⟨.x87 (.fstpSt 1), 2⟩ e =
    { e with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fstpSt_underflow_halts 1 2 e rfl (by decide) (by decide) (by decide)
theorem step_x87_fstpMem80_underflow_halts_used : step ⟨.x87 (.fstpMem80 at_rsi), 2⟩ e =
    { e with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fstpMem80_underflow_halts at_rsi 2 e rfl rfl (by decide) (by decide) (by decide)
/-- ST(0) is full and ST(1) is empty: one of the two is enough. -/
theorem step_x87_fxch_underflow_halts_used : step ⟨.x87 (.fxch 1), 2⟩ h =
    { h with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fxch_underflow_halts 1 2 h rfl (by decide) (by decide) (by decide)
theorem step_x87_fcmov_underflow_halts_used : step ⟨.x87 (.fcmov .e 1), 2⟩ h =
    { h with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fcmov_underflow_halts .e 1 2 h rfl (by decide) (by decide) (by decide)
theorem step_x87_fabs_underflow_halts_used : step ⟨.x87 .fabs, 2⟩ e =
    { e with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fabs_underflow_halts 2 e rfl (by decide) (by decide) (by decide)
theorem step_x87_fchs_underflow_halts_used : step ⟨.x87 .fchs, 2⟩ e =
    { e with ms := some (.byDesign "x87 unmasked floating-point exception (#XF)") } :=
  X87Stops.step_x87_fchs_underflow_halts 2 e rfl (by decide) (by decide) (by decide)

/-! ### The status word -/

/-- IE and SF are set before, and after. -/
theorem step_x87_sticky_mask_preserved_used : ((step ⟨.x87 .fabs, 2⟩ st).x87.fsw &&& (st.x87.fsw &&& 0x007F#16)) = 0x40 :=
  (X87Stops.step_x87_sticky_mask_preserved .fabs 2 st ⟨nofun, nofun, fun _ => nofun⟩).trans (by decide)
theorem d643_fxam_preserves_sticky_used : ((step ⟨.x87 .fxam, 2⟩ st).x87.fsw &&& 0x007F#16) = 0x40 :=
  (X87Guards.d643_fxam_preserves_sticky 2 st rfl (by decide)).2.1.trans (by decide)
/-- A control word of all ones: the reserved bits do not get in. -/
theorem d643_fldcw_preserves_top_and_fsw_sticky_used :
    (step ⟨.x87 (.fldcw at_rsi), 2⟩ { st with mem := st.mem.writeSize .w 0x2000 0xFFFF }).x87.fcw = 0x1f7e :=
  (X87Guards.d643_fldcw_preserves_top_and_fsw_sticky at_rsi 2 { st with mem := st.mem.writeSize .w 0x2000 0xFFFF } rfl rfl
    (by decide)).2.2.2.2.1.trans (by decide)
theorem d643_fnstswMem_stores_fswFull_used :
    ((step ⟨.x87 (.fnstswMem at_rsi), 2⟩ st).readMem .w (at_rsi.addr st (st.rip + BitVec.ofNat 64 2))).setWidth 16 = 0x40#16 :=
  (X87Guards.d643_fnstswMem_stores_fswFull at_rsi 2 st rfl rfl).2.2.1.trans (by decide)
/-- The status word of the image is at +4: TOP is its bits 13 to 11. -/
theorem d643_fldenv_loads_status_and_top_used :
    (step ⟨.x87 (.fldenv at_rsi), 2⟩ { st with mem := st.mem.writeSize .w 0x2004 0x3841 }).mmx.fpTop = 0x6 :=
  (X87Guards.d643_fldenv_loads_status_and_top at_rsi 2 { st with mem := st.mem.writeSize .w 0x2004 0x3841 } rfl rfl
    (by decide)).2.2.2.1.trans (by decide)
/-- TOP is 3: bits 13 to 11 of what AX gets. -/
theorem step_fnstswAx_frame_used :
    ((step ⟨.x87 .fnstswAx, 2⟩ { st with mmx := { st.mmx with fpTop := 3 } }).getReg .q .rax).setWidth 16 = 0x1840#16 :=
  (X87X2.step_fnstswAx_frame 2 { st with mmx := { st.mmx with fpTop := 3 } } rfl).2.2.1.trans (by decide)
/-- An exception is pending and unmasked, and FNCLEX runs. -/
theorem step_x87_nonwaiting_runs_used : (step ⟨.x87 .fnclex, 2⟩ { e with x87 := { fcw := 0x037E, fsw := 1 } }).ms = some (.byDesign "x") :=
  X87X2.step_x87_nonwaiting_runs .fnclex 2 { e with x87 := { fcw := 0x037E, fsw := 1 } } rfl rfl rfl

/-! ### What a step leaves alone -/

theorem step_x87_frame_used : (step ⟨.x87 .fabs, 2⟩ st).regs.get .rax = 0xd :=
  (congrArg (·.get .rax) (X87X1.step_x87_frame .fabs 2 st nofun).1).trans (by decide)
theorem step_x87_mem_nonstore_used : (step ⟨.x87 .fabs, 2⟩ st).mem.readSize .q 0x2000 = 0x6 :=
  (congrArg (·.readSize .q 0x2000) (X87X1.step_x87_mem_nonstore .fabs 2 st rfl)).trans (by decide)
/-- The store is ten bytes long, and the eleventh keeps its 9. -/
theorem step_x87_fstpMem80_mem_used :
    (step ⟨.x87 (.fstpMem80 at_rsi), 2⟩ { st with mem := st.mem.write 0x200A 9 }).mem.read 0x200A = 0x8 :=
  (X87X1.step_x87_fstpMem80_mem at_rsi 2 { st with mem := st.mem.write 0x200A 9 } 0x200A (by decide)).trans (by decide)
/-- Two exchanges with ST(1), and 1.0 is back in R0. -/
theorem step_fxch_twice_used :
    X87Op.getReg80 (step ⟨.x87 (.fxch 1), 2⟩ (step ⟨.x87 (.fxch 1), 2⟩ st)) .m0 = (0x3ffe#16, 0x8000000000000000#64) :=
  ((X87X1.step_fxch_twice 1 2 2 st rfl (by decide) (by decide) (by decide)).2.2.2 .m0).trans (by decide)
theorem step_fld0_fstp1_used :
    X87Op.getReg80 (step ⟨.x87 (.fstpSt 1), 2⟩ (step ⟨.x87 (.fldSt 0), 2⟩ st)) .m1 = (0x4001#16, 0xC000000000000000#64) :=
  ((X87X1.step_fld0_fstp1 2 2 st rfl (by decide) (by decide) (by decide)).2.2.2 .m1 (by decide)).trans (by decide)

end X86.Tests.UsedX87
