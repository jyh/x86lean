/-
# X86.Serialize — the canonical state record the differential harness compares

Plan v1 §4.3: "(form, random + adversarial state) executed on Lean (compiled),
x86isa, K; FULL-DELTA compare; every disagreement filed with its class."

THE FORMAT IS DELIBERATELY DULL: space-separated `key=value` on one line, hex
without underscores, lowercase.  It has to be written by Lean and read by Common
Lisp (ACL2), and later by whatever drives the hardware co-simulation, so every
clever encoding is a second parser to keep honest.  A dull format is the cheapest
thing in this file.

WHAT A RECORD OBSERVES: the sixteen GPRs, RIP, the seven flags, the model-state
field, and the bytes in the vector's declared WATCH WINDOWS.  Memory is watched
by window rather than by whole-memory diff because the two models do not share a
representation — ours is a finite map with a zero background, x86isa's is its
own — so "the whole of memory" is not a comparable object, while "these bytes"
is.  A window that is too small hides a disagreement, so the generator makes
each vector's windows cover its operands' spans plus a margin, and the margin
being non-empty is itself a check: a store that ran off the end of its span
shows up as a difference in the margin.

LANE. Personal lane, public sources only.
-/
import X86.Semantics

namespace X86

/-- Lowercase hex, no prefix, fixed width in nibbles. -/
def hexPad (v : BitVec 64) (nib : Nat) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (i : Nat) (acc : List Char) : List Char :=
    match i with
    | 0 => acc
    | k + 1 =>
      let d := ((v >>> (4 * k)).toNat % 16)
      go k (acc ++ [digits[d]!])
  String.ofList (go nib [])

def hex64 (v : BitVec 64) : String := hexPad v 16
def hex8 (v : BitVec 8) : String := hexPad (v.setWidth 64) 2

/-- A memory window to observe: a base address and a byte count. -/
structure Window where
  base : BitVec 64
  len : Nat
  deriving Repr, Inhabited

/-- Render the watched bytes of one window. -/
def renderWindow (m : Mem) (w : Window) : String :=
  let bytes := (List.range w.len).map (fun i => hex8 (m.read (w.base + BitVec.ofNat 64 i)))
  s!"mem@{hex64 w.base}={String.intercalate "" bytes}"

/-- ⭐ THE WIRE FORMAT, FOLDED OVER `flagFields` (D30).

This string used to hand-enumerate the seven flags, and it is the one place in
the model where a missing flag is INVISIBLE: absent from the record, absent from
the diff, and therefore reported as agreement on every case for ever.  It now
reads the single table, whose completeness is a compile-time arity check
(`flagFields_covers_Flags`).  The rendered bytes are unchanged — the table's
order IS this function's old order, and the batch that made this change proved
it by diffing 40482 emitted records before and after. -/
def Flags.render (f : Flags) : String :=
  let b (x : Bool) : String := if x then "1" else "0"
  String.intercalate " " (flagFields.map (fun r => s!"{r.name}={b (r.get f)}"))

/-- ⭐ T1 (D636): IF, IOPL, NT and ID, the fields of RFLAGS outside `Flags`, on every case from both sides. The privilege level is
not here: no form writes it on either side, so a printed one would agree for ever (D27). -/
def Sys.render (y : Sys) : String :=
  let b (x : Bool) : String := if x then "1" else "0"
  s!"if={b y.if_} iopl={y.iopl.toNat} nt={b y.nt} id={b y.id}"

def Cpu.renderRegs (s : Cpu) : String :=
  String.intercalate " "
    (GPR.all.map (fun r => s!"{r.name .q}={hex64 (s.regs.get r)}"))

/-- ⭐⭐⭐ THE VECTOR REGISTERS IN THE WIRE FORMAT (P2 vector wave, batch 0).

⛔ THIS IS THE POINT OF THE WHOLE BATCH.  The oracle EXECUTES the vector forms —
measured, not assumed — but `x86l-post` reported 16 GPRs, RIP, the flags and two
memory windows, so a vector form run on both sides would have been compared on
NONE of its results.  **An unobserved region does not report "unknown"; it
reports AGREEMENT.**  Until this line existed, a P2 vector batch's `unexplained=0`
would have been a statement about the harness and not about the model.

⚠️ EACH REGISTER IS 128 BITS AND IS PRINTED AS TWO 64-BIT HALVES, high first.
`hexPad` takes a `BitVec 64`, and widening it would touch the flag and window
renderers that already use it; splitting here keeps the one format function this
file has and makes the wire text trivially readable from the Lisp side, which
has to produce the identical string with no shared code. -/
def Cpu.renderXmms (s : Cpu) : String :=
  String.intercalate " "
    (XmmReg.all.map (fun r =>
      let v := s.xmm.get r
      let hi : BitVec 64 := (v >>> 64).setWidth 64
      let lo : BitVec 64 := v.setWidth 64
      s!"{r.name}={hex64 hi}{hex64 lo}"))

/-- ⭐⭐⭐ V3 (D341): BITS 255:128 OF EACH YMM REGISTER, as `ymmhiN=<32 hex>`, after
the sixteen `xmmN=` fields.  The driver prints the same fields from x86isa's ZMM
file (`x86l-ymmhis`, `rz256`), and `scripts/check_xmm_format.py` holds the two
together.  ⛔ Without this field the VEX.128 zeroing rule and the legacy
preservation rule are both UNOBSERVED, and an unobserved region reports agreement. -/
def Cpu.renderYmmHis (s : Cpu) : String :=
  String.intercalate " "
    (XmmReg.all.map (fun r =>
      let v := s.xmm.hi.get r
      let hi : BitVec 64 := (v >>> 64).setWidth 64
      let lo : BitVec 64 := v.setWidth 64
      s!"ymmhi{r.index.val}={hex64 hi}{hex64 lo}"))

/-- ⭐⭐ Z1-0 (D481): BITS 511:256 OF ZMM0-15, as `zmmhiN=<64 hex>` (four 64-bit words, high first), after the
`ymmhiN=` fields. The driver prints the same fields from x86isa's ZMM file (`x86l-zmmhis`, `rz512 >> 256`), and
`scripts/check_xmm_format.py` holds the two together. ⛔ Without it the MAXVL = 512 rule (a VEX write zeroes these
bits, a legacy SSE write keeps them) is UNOBSERVED, and an unobserved region reports agreement. -/
def Cpu.renderZmmHis (s : Cpu) : String :=
  String.intercalate " "
    (XmmReg.all.map (fun r =>
      let v := s.xmm.zhi.get r
      let a : BitVec 64 := (v >>> 192).setWidth 64
      let b : BitVec 64 := (v >>> 128).setWidth 64
      let c : BitVec 64 := (v >>> 64).setWidth 64
      let d : BitVec 64 := v.setWidth 64
      s!"zmmhi{r.index.val}={hex64 a}{hex64 b}{hex64 c}{hex64 d}"))

/-- ⭐⭐ MXCSR IN THE WIRE FORMAT (sub-group B0, D266): ONE KEY PER STICKY FLAG, and the
control half (RC, the masks, DAZ, FZ) as one hex field.

⛔ NOT ONE HEX FIELD FOR THE WHOLE REGISTER. A declared oracle divergence is keyed on
`(vector, field)` and excuses every disagreement there, so a single `mxcsr=` would let
the COMIS-at-QNaN divergence (D266 §1) excuse a wrong DE as well. Per-flag keys make
the declaration exactly one bit wide. -/
def mxcsrFlagNames : List (String × Nat) :=
  [("ie", 0), ("de", 1), ("ze", 2), ("oe", 3), ("ue", 4), ("pe", 5)]

def Cpu.renderMxcsr (s : Cpu) : String :=
  String.intercalate " "
    ((mxcsrFlagNames.map fun (n, i) => s!"mxcsr.{n}={if s.mxcsr.getLsbD i then "1" else "0"}")
      ++ [s!"mxcsr.ctl={hexPad ((s.mxcsr &&& 0xFFC0).setWidth 64) 4}"])

/-- ⭐⭐ THE MMX CHANNEL (row 77 step b, D401): `mm0=`…`mm7=` (16 hex digits each), then
`fptag=` (the full 16-bit x87 tag word, 4 hex) and `fptop=` (TOP, 1 hex digit). The driver prints
the same keys from x86isa's `mmx`, `fp-tag` and `fp-status` (`x86l-mmxs`), and
`scripts/check_mmx_format.py` holds the two together.
⛔ The tag word and TOP are in the record because every MMX form WRITES them (tag 0, TOP 0) and
EMMS writes tag 0xFFFF: without the keys the x87 alias is an unobserved region, which reports
agreement (D27). Bits 79:64 of each register are a declared limit: nothing in the roster reads them. -/
def Cpu.renderMmx (s : Cpu) : String :=
  String.intercalate " "
    ((s.mmx.regs.zipIdx.map fun (v, i) => s!"mm{i}={hex64 v}")
      ++ [s!"fptag={hexPad (s.mmx.fpTag.setWidth 64) 4}",
          s!"fptop={hexPad (s.mmx.fpTop.setWidth 64) 1}"])

def MsErr.render : MsErr → String
  | .illegalOperands w => s!"illegal-operands:{w}"
  | .unimplemented w => s!"unimplemented:{w}"
  | .byDesign w => s!"by-design:{w}"
  | .outsideProgram w => s!"outside-program:{w}"

/-- One state, on one line.

⚠️ THE RECORD CARRIES `refused=0|1`, NOT THE REASON.  Both models can decline to
give an instruction a meaning, but they say so in their own vocabulary: this one
sets `Cpu.ms` with a string, while ACL2 x86isa raises `#GP(0)` into its `fault`
field with a keyword.  Comparing the REASONS would report a disagreement on
every refusal, which is the opposite of the truth — the two models are agreeing
that the instruction faults.  What is comparable is the REFUSAL ITSELF, so that
is what the record carries; the reason stays in `Cpu.ms` for a human reading a
single case. -/
def Cpu.render (s : Cpu) (ws : List Window) : String :=
  String.intercalate " "
    ([s.renderRegs, s.renderXmms, s.renderYmmHis, s.renderZmmHis, s!"rip={hex64 s.rip}", s.flags.render, s.sys.render, s.renderMxcsr, s.renderMmx,
      s!"refused={if s.ms.isSome then "1" else "0"}"]
      ++ ws.map (renderWindow s.mem))

/-! ### The undefined mask, DERIVED rather than declared

The set of flags this model refuses to commit to, for a given (instruction,
state), is computed by running the SAME step under the all-zero and the all-ones
oracle and seeing which flags moved.  Deriving it means the harness's notion of
"undefined here" cannot drift from the semantics' notion — there is only one
notion, and it is the semantics'.  A declared list in the harness would be a
second source of truth and would go stale the first time a form changed tier. -/

def zeroOracle : Oracle := { bits := fun _ => false }
def onesOracle : Oracle := { bits := fun _ => true }

/-- The names of the flags that differ between the two oracle runs. -/
def undefinedFlags (i : Instr) (s : Cpu) : List String :=
  let a := (step i { s with oracle := zeroOracle }).flags
  let b := (step i { s with oracle := onesOracle }).flags
  flagFields.filterMap (fun r => if r.get a == r.get b then none else some r.name)

/-! ### ⛔⛔ P1 BATCH 14 — AN UNDEFINED REGISTER, AND HOW THE LEAK CHECK KEPT ITS
TEETH

Until this batch every undefined region in the model was a FLAG, and the leak
check could be stated in one line: the two oracle runs must agree on everything
that is not a flag.  `bsf`/`bsr` at a zero source broke that — the SDM then left
the DESTINATION REGISTER undefined (it is unmodified since D346; the forms that need
this now are the ones that `declaredUndefParts` names: SHLD and SHRD above the width,
RDTSC, RDTSCP, CPUID, XGETBV, RDRAND and RDSEED) — and the tempting repair was to
widen the derived set to registers and be done.

⛔ THAT REPAIR WOULD HAVE GUTTED THE CHECK.  If the undefined registers are
DERIVED from the same two runs the check compares, then no register can ever
leak: an oracle bit reaching `rcx` by mistake would be re-read as "`rcx` is
undefined here", the differential would classify the resulting disagreement as
`undefined-region`, and a real spec bug would be filed as an explained one.  The
check would report a pass in exactly the case it exists to catch.

⇒ SO THERE ARE TWO SOURCES AND THEY MUST AGREE.  `declaredUndefRegs` reads the
AST and the SDM rule (`declaredUndefParts`).
`undefinedRegs` runs the two oracles and reports what actually moved.  The leak
check is their EQUALITY, which has teeth in both directions:

* a register that moves and is NOT declared is the old leak, unchanged — an
  oracle bit somewhere nothing admits;
* a register that is declared and does NOT move is a FALSE UNDEFINED CLAIM, and
  that is the new hazard this batch introduced: it would license the harness to
  explain away a genuine disagreement in that register for ever.

Neither direction existed as a possibility before this batch.  ⛔ This comment said both were probed by "the
`bsf`/`bsr` arms of `scripts/axiom_gate_selftest.sh`"; that script has no such arms (found at D346). Both directions
are now asked on concrete cases in `Tests/Nonvacuity.lean` (`bsf_zero_source_declares_and_moves_no_register`,
`shld_w_bad_count_declares_and_moves_its_destination`), and on every differential case by `LEAK`. -/

/-- ⭐ The registers a form DECLARES undefined, each with the number of low bits that it draws, read from the AST and the SDM rule rather than from the
model's behaviour; it commits to the rest (D637). Named whole, such a register would excuse a model that kept bits 63:32 of RAX after `rdtsc`, or one that
cleared bits 63:16 after a 16-bit `shld`: the comparator would never look at them. -/
def declaredUndefParts (i : Instr) (s : Cpu) : List (GPR × Nat) :=
  match i.op with
  -- ⛔ D346: BSF/BSR are not here: at a zero source the destination is UNMODIFIED, and `bitScanStep` writes nothing there.
  -- Declaring it would be the FALSE UNDEFINED CLAIM described above, and `undefinedLeaked` would red on it.
  -- ⭐⭐ P1 BATCH 18 — THE SECOND UNDEFINED DESTINATION, AND IT IS UNDEFINED FOR
  -- A DIFFERENT REASON THAN THE FIRST WAS.  `bsf`/`bsr`'s destination was read as
  -- undefined when the SOURCE VALUE is zero (until D346); `shld`/`shrd`'s is undefined when the COUNT
  -- OPERAND, after masking, exceeds the operand size — a property of a different
  -- operand, and one that can only happen at `.w`, where a 5-bit mask reaches 31
  -- and the operand is 16 wide.  Over this harness's eighty-two pre-states a
  -- CL-driven count lands there in THIRTY-FIVE.
  --
  -- ⚠️ THE MEMORY DESTINATION IS NOT HERE, AND ITS ABSENCE IS THE MODEL'S
  -- REFUSAL RATHER THAN AN OMISSION: `step` halts on that combination
  -- (`dshiftMemUndefined`), so there is no undefined memory to declare and
  -- `undefinedLeaked`'s demand that the two oracle runs agree on every watched
  -- byte is left with its full teeth.  The day this model answers for it, THIS
  -- is one of the two places that has to grow, and the other is
  -- `undefinableFields` in the comparator.
  -- ⭐ D679: ONLY `sz.bits` BITS OF IT, which is 16. Until then this form named the whole register, and nothing compared bits 63:16 in 171 cases.
  | .dshift _ sz dst _ amt =>
      let cnt : BitVec 8 :=
        match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.shiftCount sz cnt
      if dshiftEncodable sz && !dshiftMemUndefined sz dst.isMem n && sz.bits < n then
        (match dst with | .reg r _ => [(r, sz.bits)] | _ => [])
      else []
  | .env .rdtsc => [(.rax, 32), (.rdx, 32)]
  | .env .rdtscp => [(.rax, 32), (.rdx, 32), (.rcx, 32)]
  | .env .cpuid => [(.rax, 32), (.rbx, 32), (.rcx, 32), (.rdx, 32)]
  | .env .xgetbv => if (s.regs.get .rcx).setWidth 32 = (0 : BitVec 32) then [(.rax, 32), (.rdx, 32)] else []
  | .env (.rdrand sz r) | .env (.rdseed sz r) => if sz = .b then [] else [(r, sz.bits)]
  | _ => []

/-- The name a record gives the low `n` bits of a register: `rax.lo32`, or `rax` when `n` is the whole of it. -/
def partName (r : GPR) (n : Nat) : String := if n = 64 then r.name .q else s!"{r.name .q}.lo{n}"

/-- The same set as NAMES, in `GPR.all` order so that it and `undefinedRegs`
are comparable as lists rather than needing a set equality the kernel would
have to work harder for. -/
def declaredUndefRegs (i : Instr) (s : Cpu) : List String :=
  let ps := declaredUndefParts i s
  GPR.all.filterMap (fun r => (ps.lookup r).map (partName r))

/-- The low `n` bits set. -/
def lowOnes (n : Nat) : BitVec 64 := BitVec.allOnes 64 >>> (64 - n)

/-- The registers that differ between two post-states, in `GPR.all` order. One that `ps` lists has the name of its low part when
ALL `n` declared bits differ and none above them does (D728). Any other difference is `rax.part`, which no declaration can have, so it is a leak:
a declared bit that does not move is a bit that the comparator excuses and nothing compares. -/
def movedRegs (ps : List (GPR × Nat)) (a b : Cpu) : List String :=
  GPR.all.filterMap (fun r =>
    let x := a.regs.get r
    let y := b.regs.get r
    if x == y then none
    else match ps.lookup r with
      | some n => some (if x ^^^ y == lowOnes n then partName r n else s!"{r.name .q}.part")
      | none => some (r.name .q))

/-- The registers that actually MOVE between the two opposite oracle runs. -/
def undefinedRegs (i : Instr) (s : Cpu) : List String :=
  movedRegs (declaredUndefParts i s) (step i { s with oracle := zeroOracle }) (step i { s with oracle := onesOracle })

/-- Do the two oracle runs of `stepFn` agree on everything the model does not
DECLARE undefined?  `undefinedLeaked` below is this at `step`, and it is the
check; the step is a parameter only so that `x86lean-diff undefined-column` can
plant a wrong model in THIS definition rather than in a copy of it (D226). -/
def undefinedLeakedBy (stepFn : Instr → Cpu → Cpu) (i : Instr) (s : Cpu)
    (ws : List Window) : Bool :=
  let a := stepFn i { s with oracle := zeroOracle }
  let b := stepFn i { s with oracle := onesOracle }
  -- ⭐⭐⭐ THE VECTOR REGISTERS JOIN THE LEAK CHECK ON THE DAY THEY EXIST
  -- (P2 vector wave, batch 0), and BEFORE any form can write one.
  --
  -- ⛔ There is no `declaredUndefXmms` and there must not be one yet: nothing in
  -- this roster draws an oracle bit into a vector register, so the honest rule
  -- is the ABSOLUTE one — the two opposite oracle runs must agree on every XMM
  -- register, with no declaration channel to explain a difference away.  The
  -- day a form legitimately leaves a vector register undefined, THIS is one of
  -- the two places that has to grow, and the other is `undefinableFields` in
  -- the comparator; batch 14 wrote that lesson about `bsf`/`bsr` and the
  -- registers, and it is cheaper to widen the check now than to discover the
  -- gap from a leak that classified itself as explained.
  --
  -- ⭐ D226 — THE CURSOR JOINS IT (the harness change D213 left owed).  The draw
  -- rule is that a step's number of draws may depend on its operands but never
  -- on the bits it draws, because the two runs compared here must take the same
  -- branch or the derived undefined set reports a difference of CONTROL.  Until
  -- this line that rule had one example theorem and no check.  What it catches:
  -- a step whose draw COUNT depends on a drawn bit.  What it cannot: a branch on
  -- a drawn bit that changes only the value a FLAG receives — flags are the
  -- one derived channel, so that is filed as undefined (D6's hazard), and this
  -- conjunct cannot see it.  Every other field is still compared as below.
  -- ⛔ D728: AND TWO RUNS ARE NOT EVERY ORACLE.  A step that writes a register when two drawn bits DIFFER is silent here:
  -- they are equal under all-zero and under all-one.  No draw of today's step does it (read at each of the 73).
  --
  -- ⭐ D723: THE OPMASK REGISTERS AND THE TWO SEGMENT BASES JOIN IT.  Until then the sentence above was false of those
  -- three fields.  `Tests/LeakParts.lean` says it as a theorem now (`silent_check_fixes_the_state`: a field that joins
  -- `Cpu` and not this conjunction turns it red), and has a wrong step for each of the twelve parts.
  !(a.xmm == b.xmm
    && a.mxcsr == b.mxcsr
    && a.mmx == b.mmx
    && a.sys == b.sys
    && a.kmask == b.kmask
    && a.fsBase == b.fsBase
    && a.gsBase == b.gsBase
    && movedRegs (declaredUndefParts i s) a b == declaredUndefRegs i s
    && a.rip == b.rip
    && a.oracle.cursor == b.oracle.cursor
    && (match a.ms, b.ms with | none, none => true | some x, some y => x == y | _, _ => false)
    && (ws.map (renderWindow a.mem)) == (ws.map (renderWindow b.mem)))

/-- Do the two oracle runs agree on everything the model does not DECLARE
undefined?  If they do not, an undefined bit has leaked into a register no form
admits, or into RIP, memory or the model state — a defect of a different and
worse kind than an undefined flag, because nothing in the tier table admits it.
A declared register that does not move is reported here too, for the reason in
the note above.  The harness checks this on every vector. -/
def undefinedLeaked (i : Instr) (s : Cpu) (ws : List Window) : Bool :=
  undefinedLeakedBy step i s ws

end X86
