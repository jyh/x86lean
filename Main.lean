/-
# x86lean-diff — the differential harness driver

Plan v1 §4.3 and the P0 EXIT CRITERION: one differential run of the twenty
scalar forms against ACL2 x86isa with ZERO UNEXPLAINED disagreements, every
disagreement filed with its class.

WHAT "EXPLAINED" MEANS HERE, since the exit criterion turns on it.  A
disagreement is EXPLAINED exactly when it lies entirely inside the set of flags
this model marks undefined for that (instruction, state) — and that set is not
declared in the harness, it is DERIVED by running the same step under two
opposite oracles (`X86.undefinedFlags`).  There is therefore one notion of
"undefined" in the system, the semantics', and the harness cannot drift from it.
Everything else is UNEXPLAINED and is a finding.

MODES
  emit <out>            run the Lean model over every vector × pre-state
  emit-asm <out>        the assembly source, for the encoder cross-check
  compare <a> <b>       classify the disagreements between two record files
  selftest              drive the comparator with DELIBERATELY WRONG models
  coverage <out>        regenerate the coverage table
  runs <out>            regenerate the vector run-index certificate (D105)
  stats                 vector and case counts

⭐ ON `selftest`.  Plan v1 §7 lists "the harness's own bugs" as a risk and names
the mitigation: a selftest with a deliberately wrong model.  A comparator that
has only ever been run on two agreeing models is not known to detect anything.
`selftest` injects one deliberately wrong model per entry of `selftestArms`
(twenty-seven at P1 batch 11; the count is READ FROM THE TABLE and never typed,
because both stale literals this file used to carry — "nineteen" here and
"twenty-three" in the banner — outlived the lists they described).  Among them:
an `inc` that clobbers CF, a
`movl` that fails to zero-extend, a shift that forgets to mask its count, an `adc`
that drops the carry-in, an `adc` whose carry-OUT forgets the carry-in, a `cmp`
that writes its result back, and a `cmp` that writes back ONLY to a memory
destination, a memory read-modify-write that drops its store, and one that
stores the right value at the wrong WIDTH, a `jcxz` with an inverted test, and a
`jecxz` that ignores the address-size prefix, an inverted `setcc`, and a `cmov`
that skips its write on a false condition, a `sar` that brings in zeros, and a
`sar` given SHL/SHR's undefined-CF rule, a backwards `rol`, and a rotate whose CF
write keys on the reduced count, an off-by-one `bts`, and a bit-test that
recomputes ZF, a `movsx` that zero-extends, an `xchg` that copies instead of
swapping, a `cltd` that merges where it must zero-extend, and a width-changing
move that bounds its VALUE instead of its WRITE — and REQUIRES the comparator to
catch each one.

⭐ THE PATTERN THE LAST FOUR MAKE, since it is now deliberate rather than
accidental: each batch plants a PAIR, an easy half that almost any pre-state
catches and a hard half that only the batch's own new coverage can see.  Batch
2's pair turns on the carry boundary in the PRE-STATES; batch 3's turns on a
memory operand in the DESTINATION, which no vector had before it.  The hard half
is the arm that says the batch's new coverage is load-bearing, and it is the one
to run when asking whether some of that coverage could be dropped.

LANE. Personal lane, public sources only.
-/
import X86
import Tests.Vectors
import Std.Data.HashMap
import Std.Data.HashSet

open X86
open X86.Tests

/-! ## Record emission -/

/-- The pre-state seed of every emission: the ACL2 cases, the records, the
`undefined` column and D226's plant all walk the same pre-states because they
all name this constant (it was a literal at three sites until D226 added a
fourth). -/
def preStateSeed : UInt64 := 0x9E3779B97F4A7C15

/-- One emitted case. -/
def caseLines (v : Vec) (idx : Nat) (pre : Cpu) (stepFn : Instr → Cpu → Cpu) : List String :=
  let post := stepFn v.instr pre
  -- ⛔ P1 BATCH 14: the undefined SET, not the undefined FLAGS.  A form can leave
  -- a REGISTER undefined (`bsf`/`bsr` at a zero source until D346, `shld`/`shrd`
  -- above the width since batch 18), and a record that named only flags would have
  -- made every such case an unexplained disagreement in a register — the
  -- differential's gate failing on the model being
  -- RIGHT.  `undefinedRegs` is cross-checked against the AST-level declaration
  -- by `undefinedLeaked`, so widening the record here does not widen what can
  -- be explained away; see the note in `X86/Serialize.lean`.
  let und := undefinedFlags v.instr pre ++ undefinedRegs v.instr pre
  let leak := undefinedLeaked v.instr pre windows
  [ s!"CASE id={v.id}/{idx} mnemonic={v.mnemonic} bytes={v.bytes} len={v.instr.len}"
  , s!"PRE {pre.render windows}"
  , s!"POST {post.render windows}"
  , s!"UNDEF {if und.isEmpty then "-" else String.intercalate "," und}"
  , s!"LEAK {if leak then "1" else "0"}" ]

def emitAll (stepFn : Instr → Cpu → Cpu) (nRandom : Nat) : List String :=
  -- ⭐ V3 (D341): `allVectors` — the main table's vectors, then the VEX twins' (`vexVectors`).
  -- ⭐ D432 F4 (C): each vector's OWN states (`statesFor`): the 88 for every vector, and for the four MXCSR moves the
  -- eight designed load states after them. Every other vector's cases are byte-identical.
  (allVectors.flatMap fun v =>
    (statesFor v preStateSeed nRandom).zipIdx.flatMap fun (pre, i) =>
      caseLines v i pre stepFn)

/-- ⭐ D432 F4 (C): the case count of an emission, summed per vector, since the vectors no longer share one state list.
The count lines below print it beside the old product, so a reader sees both. -/
def caseCount (nRandom : Nat) : Nat :=
  allVectors.foldl (fun acc v => acc + (statesFor v preStateSeed nRandom).length) 0

/-! ## Emission for the ACL2 side

⭐ THE LISP SIDE PARSES NOTHING.  Rather than teach ACL2 to read the record
format, the harness EMITS ACL2 SOURCE: a `defconst` holding the cases as
ordinary Lisp data.  A parser on the oracle side would be a second
implementation of the format, in a language chosen for theorem proving rather
than for string handling, and every bug in it would look exactly like a
disagreement — which is the one thing this harness must never confuse. -/

/-- Split a hex string into its byte pairs. -/
def hexPairs : List Char → List String
  | a :: b :: rest => s!"{a}{b}" :: hexPairs rest
  | _ => []

/-- The instruction's bytes, as a list of Lisp hex literals. -/
def bytesToLisp (hexStr : String) : String :=
  "(" ++ String.intercalate " " ((hexPairs hexStr.toList).map (fun p => s!"#x{p}")) ++ ")"

/-- ⭐⭐⭐ THE XMM ALIST, by register index (P2 vector wave, batch 0).

The oracle's XMM registers are not an argument of `init-x86-state-64`, so the
driver writes them after initialising — the same shape the segment bases take,
and for the same reason: the VALUES travel from here and the x86isa API
(`wx128`) stays on the Lisp side.  Each value is one 128-bit natural, which
ACL2 reads as an ordinary integer literal. -/
def xmmsToLisp (s : Cpu) : String :=
  "(" ++ String.intercalate " "
    (XmmReg.all.map (fun r =>
      let v := s.xmm.get r
      let hi : BitVec 64 := (v >>> 64).setWidth 64
      let lo : BitVec 64 := v.setWidth 64
      s!"({r.index.val} . #x{hex64 hi}{hex64 lo})")) ++ ")"

/-- ⭐⭐⭐ V3 (D341): bits 255:128 of each YMM register, by index, for the driver's
`x86l-set-ymmhis`, which writes them AFTER `:xmms` through `wz256` so the low half
is kept. -/
def ymmhisToLisp (s : Cpu) : String :=
  "(" ++ String.intercalate " "
    (XmmReg.all.map (fun r =>
      let v := s.xmm.hi.get r
      let hi : BitVec 64 := (v >>> 64).setWidth 64
      let lo : BitVec 64 := v.setWidth 64
      s!"({r.index.val} . #x{hex64 hi}{hex64 lo})")) ++ ")"

/-- ⭐⭐ Z1-0 (D481): bits 511:256 of ZMM0-15, by index, for the driver's `x86l-set-zmmhis`, which writes them AFTER
`:ymmhis` through `wz512` so bits 255:0 are kept. -/
def zmmhisToLisp (s : Cpu) : String :=
  "(" ++ String.intercalate " "
    (XmmReg.all.map (fun r =>
      let v := s.xmm.zhi.get r
      let a : BitVec 64 := (v >>> 192).setWidth 64
      let b : BitVec 64 := (v >>> 128).setWidth 64
      let c : BitVec 64 := (v >>> 64).setWidth 64
      let d : BitVec 64 := v.setWidth 64
      s!"({r.index.val} . #x{hex64 a}{hex64 b}{hex64 c}{hex64 d})")) ++ ")"

/-- ⭐⭐ THE MMX ALIST (row 77 step b, D401), by register index, for the driver's
`x86l-set-mmxs` (x86isa's `!mmx`, which also sets bits 79:64 to 0xFFFF). The tag word and TOP
travel as `:fptag` and `:fptop`, and the driver loads all three on EVERY case: x86isa's
`fp-tag` stobj field starts at 0 and `init-x86-state-64` resets none of them, so one case's
value would otherwise be the next case's pre-state (the MXCSR lesson, D265 §4). -/
def mmxsToLisp (s : Cpu) : String :=
  "(" ++ String.intercalate " "
    (s.mmx.regs.zipIdx.map fun (v, i) => s!"({i} . #x{hex64 v})") ++ ")"

/-- The GPR alist, by x86isa register index. -/
def gprsToLisp (s : Cpu) : String :=
  "(" ++ String.intercalate " "
    (GPR.all.map (fun r => s!"({r.index.val} . #x{hex64 (s.regs.get r)})")) ++ ")"

/-- RFLAGS as a 32-bit word.  Bit 1 is the architecturally reserved one
(SDM Vol. 1 Figure 3-8); x86isa initialises through `!rflags`, so the value has
to be a real RFLAGS image rather than seven loose booleans. -/
def rflagsToLisp (s : Cpu) : String :=
  -- ⭐ D636: the model's own image (`rflagsImage`), so the harness and `pushfq` cannot disagree about a position. Until then
  -- this was a second fold over `flagFields`, without IF: every case started x86isa with IF = 0, and no form could see it.
  s!"#x{hexPad (rflagsImage s.flags s.sys) 8}"

/-- The memory alist: the instruction's own bytes at RIP, then every byte the
watch windows cover.  The windows are written explicitly (rather than only the
non-zero bytes of our representation) so that the two models start from
BYTE-IDENTICAL memory over the whole compared region — a zero we did not write
and a zero x86isa did not write are the same value but not the same evidence. -/
def memToLisp (v : Vec) (s : Cpu) (ws : List Window) : String :=
  let insn := (hexPairs v.bytes.toList).zipIdx.map (fun (b, i) =>
    s!"(#x{hex64 (s.rip + BitVec.ofNat 64 i)} . #x{b})")
  let win := ws.flatMap fun w =>
    (List.range w.len).map fun i =>
      let a := w.base + BitVec.ofNat 64 i
      s!"(#x{hex64 a} . #x{hex8 (s.mem.read a)})"
  -- ⛔⛔ D331: THE ORACLE'S MEMORY PERSISTS BETWEEN CASES, AND UNTIL THE BIT STRING NO
  -- CASE READ OUTSIDE THE WINDOWS.  `x86l-run-all` threads ONE x86 state through every
  -- case and `init-x86-state-64` writes only the bytes listed here, so a byte a case
  -- reads outside the windows holds whatever an EARLIER case wrote there.  The first
  -- bit-string run measured it: `bts_mr_w` at pre-state 27 (offset 0x7fff, byte 0x2fff,
  -- outside both windows) read CF = 1 from the oracle, where the Lean pre-state (an
  -- unwritten byte reads 0) says 0 — and `bt_mr_*`, which run first, never did.  So the
  -- byte a bit-string form addresses is written into the pre-state explicitly, with the
  -- Lean pre-state's own value — skipped when it is non-canonical (both models refuse,
  -- and the oracle cannot be initialised there) or already inside a window.
  let nr := s.rip + BitVec.ofNat 64 v.instr.len
  let inWin (a : BitVec 64) : Bool := ws.any fun w => (a - w.base).toNat < w.len
  let extra : List String :=
    match v.instr.op with
    | .bit _ sz (.mem ea) (.reg r h8) =>
        let ba := bitStringByte s sz ea r h8 nr
        if canonical ba && !inWin ba then [s!"(#x{hex64 ba} . #x{hex8 (s.mem.read ba)})"]
        else []
    | _ => []
  "(" ++ String.intercalate " " (insn ++ win ++ extra) ++ ")"

/-- ⭐⭐ P2 ITEM 1: THE SEGMENT BASES TRAVEL AS VALUES AND THE *INDICES* STAY IN
THE LISP.  x86isa keeps FS's and GS's 64-bit bases in the IA32_FS_BASE and
IA32_GS_BASE MSRs, addressed by ITS OWN internal indices
(`*ia32_fs_base-idx*`) — numbers that mean nothing outside that model.  Emitting
them from here would put an x86isa implementation detail in a Lean source file
and would be a second place to keep it right; emitting the VALUES and letting
`scripts/x86isa_driver.lisp` name the registers keeps each side saying what it
alone knows.  The same reasoning `gprsToLisp` uses for `r.index`, one level up:
there the encoding is architectural and shared, here it is not. -/
def acl2Case (v : Vec) (idx : Nat) (pre : Cpu) (ws : List Window) : String :=
  s!"  (:id \"{v.id}/{idx}\" :rip #x{hex64 pre.rip} :len {v.instr.len}\n\
   :bytes {bytesToLisp v.bytes}\n\
   :gprs {gprsToLisp pre}\n\
   :fsbase #x{hex64 pre.fsBase} :gsbase #x{hex64 pre.gsBase}\n\
   :xmms {xmmsToLisp pre}\n\
   :ymmhis {ymmhisToLisp pre}\n\
   :zmmhis {zmmhisToLisp pre}\n\
   :mxcsr #x{hexPad (pre.mxcsr.setWidth 64) 8}\n\
   :mmxs {mmxsToLisp pre} :fptag #x{hexPad (pre.mmx.fpTag.setWidth 64) 4} :fptop {pre.mmx.fpTop.toNat}\n\
   :rflags {rflagsToLisp pre}\n\
   :mem {memToLisp v pre ws})"

/-! ## The comparator -/

structure Rec where
  id : String
  mnemonic : String
  post : List (String × String)
  undef : List String
  leak : Bool
  deriving Inhabited

def parseKV (s : String) : List (String × String) :=
  (s.splitOn " ").filterMap fun tok =>
    match tok.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none

/-- ⭐ Row 130 (systems' CI census, 2026-11-06): the records accumulate in an
`Array` and the result is `toList`.  The old body grew a `List` by `out ++ [rec]`,
which copies the whole prefix at every record: quadratic in the case count, and
the case count only grows.  The order of the returned list is unchanged. -/
def parseRecords (lines : List String) : List Rec := Id.run do
  let mut out : Array Rec := #[]
  let mut cur : Option (String × String) := none
  let mut post : List (String × String) := []
  let mut und : List String := []
  let mut leak := false
  for l in lines do
    if l.startsWith "CASE " then
      match cur with
      | some (id, mn) => out := out.push { id, mnemonic := mn, post, undef := und, leak }
      | none => pure ()
      let kv := parseKV (l.drop 5).toString
      cur := some ((kv.lookup "id").getD "?", (kv.lookup "mnemonic").getD "?")
      post := []; und := []; leak := false
    else if l.startsWith "POST " then
      post := parseKV (l.drop 5).toString
    else if l.startsWith "UNDEF " then
      let t := (l.drop 6).trimAscii.toString
      und := if t == "-" then [] else t.splitOn ","
    else if l.startsWith "LEAK " then
      leak := (l.drop 5).trimAscii.toString == "1"
  match cur with
  | some (id, mn) => out := out.push { id, mnemonic := mn, post, undef := und, leak }
  | none => pure ()
  return out.toList

/-- A disagreement, with its class. -/
structure Disagreement where
  id : String
  mnemonic : String
  field : String
  lhs : String
  rhs : String
  /-- `undefined-region` (EXPLAINED) · `spec` · `halt` · `harness`. -/
  cls : String

/-- The seven flag names. -/
def flagNames : List String := flagFields.map (·.name)

/-- ⛔ THE FIELDS THAT MAY BE EXPLAINED AS UNDEFINED AT ALL.

This list used to be `flagNames`, and the comment beside it read "so a
disagreement in a flag can be tested against the undefined set while a
disagreement in a register never is".  P1 BATCH 14 made that false: a form can
leave its DESTINATION REGISTER undefined (`bsf`/`bsr` at a zero source until D346,
`shld`/`shrd` above the width since batch 18), so a register disagreement can be
legitimate.

⚠️ IT IS STILL A CLOSED LIST, and deliberately.  Dropping the guard entirely and
testing only `a.undef.contains k` would give the same answer today — the record
carries nothing but flag and register names — and would silently start
explaining away `rip`, `refused`, or a memory window the day one of those
reached the undefined set.  RIP and memory are exactly what `undefinedLeaked`
refuses to let the oracle touch, and this list is the second place that refusal
is written down. -/
def undefinableFields : List String := flagNames ++ GPR.all.map (·.name .q)

/-- ⭐ D637 — A DRAWN LOW PART. The undefined set may name `rax.lo32`: the two values may then differ in bits 31:0 and must agree
above them. Until D637 a register was excused whole or not at all, so a model that kept bits 63:32 of RAX after `rdtsc` would
have agreed in every case. The values are 16 hex digits, 4 bits each. -/
def excusedLowPart (und : List String) (k x y : String) : Bool :=
  GPR.all.any (fun r => r.name .q == k) && [16, 32].any fun n =>
    und.contains s!"{k}.lo{n}" && x.length == 16 && y.length == 16
      && x.toList.take (16 - n / 4) == y.toList.take (16 - n / 4)

#guard excusedLowPart ["rax.lo32"] "rax" "0000000012345678" "00000000ffffffff"
#guard !excusedLowPart ["rax.lo32"] "rax" "ffffffff12345678" "00000000ffffffff"
#guard !excusedLowPart ["rax.lo32"] "rdx" "0000000012345678" "00000000ffffffff"
#guard !excusedLowPart ["rax.lo16"] "rax" "0000000012345678" "00000000ffff5678"
#guard excusedLowPart ["rsi.lo16"] "rsi" "ffffffffffff5678" "ffffffffffff0001"
#guard !excusedLowPart ["rip.lo32"] "rip" "0000000012345678" "00000000ffffffff"

/-- ⭐ WHEN BOTH MODELS REFUSE, THEY AGREE.

A refused instruction has no post-state either model is claiming, so comparing
the registers, RIP and memory after a refusal compares two pieces of debris.
The claim being made is "this faults", and on that the two agree. Anything else
would make the fix for the non-canonical-branch gap look like eighty new
disagreements instead of eighty resolved ones.

A refusal on ONE side only is the real finding and gets its own class. -/
def bothRefused (a b : Rec) : Bool :=
  (a.post.lookup "refused" == some "1") && (b.post.lookup "refused" == some "1")

/-- ⭐⭐⭐ THE KNOWN-ORACLE-DIVERGENCE LIST (P2 vector wave, batch 6).

⛔ WHY THIS EXISTS, AND WHY IT IS THE MOST DANGEROUS LIST IN THE REPOSITORY.

Twice now the differential has been RIGHT and the ORACLE wrong: `movdqa` at an
unaligned address, which x86isa does not fault on (D91, oracle INCOMPLETE), and
`movd`/`movq` into an XMM register, which x86isa MERGES where the SDM and K both
say CLEAR (D93, oracle WRONG). Both times the remedy was to DELETE the vector,
and deleting a vector stops that test **permanently and silently**: if x86isa is
fixed tomorrow, nothing notices, and the model's own rule goes back to being
carried by a theorem alone.

⇒ A declared divergence keeps the case RUNNING. It is compared on every run, it
is reported in its own class and counted, and — the half that makes it safe —
**it is gated in BOTH directions**: an entry that stops diverging is a FAILURE,
not a quiet success, because it means either the oracle was fixed (delete the
entry) or this model drifted into agreeing with a known-wrong answer (find out
why, urgently).

⚠️ EVERY ENTRY CARRIES ITS THIRD SOURCE, and that is the admission price. A
two-model disagreement names no culprit (D93); an entry here asserts that some
*independent* public authority — K's semantics, the SDM by section — agrees with
THIS model against the oracle. Without that, this list is just a place to hide
red.

⚠️ AND IT IS DELIBERATELY NARROW: an entry names ONE VECTOR by its id, ONE FIELD
and (D673) THE PRE-STATES. It cannot excuse a whole vector, and it cannot excuse a
field or a state the entry did not name. It does not say what either side should have
read there: `scripts/check_declared_values.py` computes that. `undefinableFields` is the only comparable mechanism here and its
own comment warns what a broad explaining-away list costs. -/
structure KnownDivergence where
  /-- The vector id, without the `/n` pre-state suffix. -/
  vec : String
  /-- The single field this model and the oracle are known to differ in. -/
  field : String
  /-- The INDEPENDENT authority that agrees with this model. Not optional. -/
  source : String
  /-- The decision note recording the measurement. -/
  note : String
  /-- ⭐ D266: when set, the entry excuses ONLY a disagreement whose two values END in
  this (x86lean, oracle) pair and agree on everything before it. A one-bit field names
  the whole value; a register names its low lane. A divergence measured in one shape
  cannot then excuse a defect of another. -/
  pair : Option (String × String) := none
  /-- ⭐ D331: when non-empty, the entry excuses its field ONLY at these pre-state
  indices (the `/n` suffix of a case id), and `compare` FAILS if any listed state does
  not diverge.  A defect that depends on the operand VALUE (x86isa's bit number for a
  negative bit-string offset) diverges at some states of a vector and not others; an
  entry naming the whole vector would also excuse every other disagreement in that
  field — including the very plant the vector exists to catch.

  ⛔ D673: NO DEFAULT, AND AN EMPTY LIST EXCUSES NOTHING. Until then a missing list read as "every state": 44 entries had none
  and excused 2,635 cases that never differed, the eight packed shifts 92 of 93 each, so a model wrong at every one of them
  read `unexplained=0`. What each side reads at a listed state is asked by `scripts/check_declared_values.py`. -/
  states : List Nat
  /-- ⭐ D441 §13: when set, `pair` is read LANE-WISE (`lanePairMatches`): the two values, cut into lanes of the pair's
  width from the right, may differ ONLY at lanes where this model reads `pair.1` and the oracle `pair.2`, and every
  other lane must agree. Without it `pair` names the LOW lane alone (D266). Opt-in, so no entry written for the low lane
  widens: x86isa's sign-less indefinite at an UPPER lane of a packed square root (D295 §2) is the case it exists for. -/
  anyLane : Bool := false
  deriving Repr, Inhabited

/-- D432 F5's one source string, shared by its 88 entries. -/
def d432Source : String :=
  "SDM Vol. 2B LDMXCSR: #GP(0) when the value sets a bit outside MXCSR_MASK; set AD (hwprobe 46784616631 at 63dea15) FAULTS at every such value on Intel i7-8700B and AMD EPYC 9V74; x86isa fp/mxcsr.lisp:54 (c8897a34) loads all 32 bits with no #GP"

/-- ⭐⭐ D432 F5 (A) — THE RESERVED-BIT #GP, DECLARED AT THE DERIVED STATES. The model halts (#GP(0)) where x86isa
loads a value with a reserved bit, so each such case disagrees in `refused`, `rip` and every MXCSR field the load
would change. One pair-scoped entry per (vector, field, x86lean value, oracle value), its states the run's own:
GENERATED from the D432 run's records (`run/lean.txt`, `run/oracle.txt` at 42d83fd), 86 entries over 82 cases;
REGENERATED at the merge with #222 (D453 §7: its 3 pre-states make the designed states 91 on), 88 entries
over 84 cases (ldmxcsr_m 44, ldmxcsr_m4 40, the designed states 97 and 98 and the new pre-state(s) [88] included), never typed. `compare` fails if a listed
state stops diverging (D331). -/
def d432MxcsrDivergences : List KnownDivergence :=
  [ { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "0000"), states := [12]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "0f00"), states := [72, 76]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "11c0"), states := [84]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "5540"), states := [52]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "6940"), states := [88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "e280"), states := [80]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("1f80", "ffc0"), states := [32, 36, 44, 48, 64]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "0000"), states := [45]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "0f00"), states := [77]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "1f80"), states := [97]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "8080"), states := [85]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "8d80"), states := [81]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "aa80"), states := [37]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "f0c0"), states := [73]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("3f80", "ffc0"), states := [13, 17, 65]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "0f00"), states := [70, 74]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "1000"), states := [86]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "1f80"), states := [98]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "5540"), states := [38]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "aa80"), states := [18]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "ab00"), states := [82]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("5f80", "ffc0"), states := [30, 34, 46, 50]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "0000"), states := [31]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "1100"), states := [79]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "1f00"), states := [83]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "43c0"), states := [87]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "5540"), states := [19]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "aa80"), states := [51]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "f0c0"), states := [71, 75]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ctl", pair := some ("7f80", "ffc0"), states := [11, 15, 67]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.de", pair := some ("0", "1"), states := [11, 13, 17, 18, 32, 34, 36, 37, 44, 48, 50, 51, 64, 65, 67, 72, 74, 76, 77, 80, 81, 83, 85]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.de", pair := some ("1", "0"), states := [31, 38, 71]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ie", pair := some ("0", "1"), states := [11, 17, 19, 30, 32, 34, 36, 38, 44, 46, 48, 50, 52, 64, 65, 67, 70, 72, 74, 76, 80, 82, 83, 84, 86]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ie", pair := some ("1", "0"), states := [31, 37, 45, 71, 79, 85]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.oe", pair := some ("0", "1"), states := [11, 13, 15, 17, 18, 30, 32, 34, 36, 37, 44, 46, 48, 50, 51, 64, 65, 67, 70, 72, 74, 76, 77, 80, 81, 84, 85, 86, 87, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.pe", pair := some ("0", "1"), states := [11, 17, 18, 30, 32, 34, 37, 44, 48, 50, 51, 64, 65, 67, 71, 73, 75, 87, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.pe", pair := some ("1", "0"), states := [12, 31, 38, 76, 77, 79, 86]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ue", pair := some ("0", "1"), states := [11, 13, 15, 17, 19, 32, 34, 46, 48, 50, 52, 64, 65, 67, 71, 73, 75, 79, 82, 84, 85, 86, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ue", pair := some ("1", "0"), states := [12, 31, 37, 70, 76]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ze", pair := some ("0", "1"), states := [11, 13, 15, 17, 19, 32, 34, 48, 50, 64, 65, 67, 72, 74, 77, 81, 82, 85, 87]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "mxcsr.ze", pair := some ("1", "0"), states := [12]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "refused", pair := some ("1", "0"), states := [11, 12, 13, 15, 17, 18, 19, 30, 31, 32, 34, 36, 37, 38, 44, 45, 46, 48, 50, 51, 52, 64, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 97, 98]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m", field := "rip", pair := some ("0000000000400000", "0000000000400003"), states := [11, 12, 13, 15, 17, 18, 19, 30, 31, 32, 34, 36, 37, 38, 44, 45, 46, 48, 50, 51, 52, 64, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 97, 98]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "0000"), states := [16]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "0f00"), states := [72, 76]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "2d00"), states := [88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "4e80"), states := [80]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "5540"), states := [52]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "79c0"), states := [84]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "bec0"), states := [68]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("1f80", "ffc0"), states := [36, 48, 64]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "0000"), states := [49]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "0f00"), states := [77]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "1f80"), states := [97]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "a9c0"), states := [81]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "aa80"), states := [37]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "bec0"), states := [69]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "c480"), states := [85]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "f0c0"), states := [73]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("3f80", "ffc0"), states := [17, 65]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "0f00"), states := [70, 74]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "1f80"), states := [98]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "5540"), states := [38]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "74c0"), states := [82]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "99c0"), states := [86]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "aa80"), states := [18]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("5f80", "ffc0"), states := [34, 50]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "0000"), states := [35]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "1100"), states := [79]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "5040"), states := [87]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "5540"), states := [19]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "8540"), states := [83]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "aa80"), states := [51]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "f0c0"), states := [71, 75]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ctl", pair := some ("7f80", "ffc0"), states := [15, 67]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.de", pair := some ("0", "1"), states := [17, 18, 34, 36, 37, 48, 50, 51, 64, 65, 67, 68, 69, 72, 74, 76, 77, 81, 82, 83, 85]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.de", pair := some ("1", "0"), states := [38, 71, 79, 86, 87]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ie", pair := some ("0", "1"), states := [17, 19, 34, 36, 38, 48, 50, 52, 64, 65, 67, 68, 70, 72, 74, 76, 80, 81, 82, 83]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ie", pair := some ("1", "0"), states := [37, 71]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.oe", pair := some ("0", "1"), states := [15, 17, 18, 34, 36, 37, 48, 50, 51, 64, 65, 67, 68, 69, 70, 72, 74, 76, 77, 82, 84, 85, 86, 87, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.pe", pair := some ("0", "1"), states := [17, 18, 34, 37, 48, 50, 51, 64, 65, 67, 68, 71, 73, 75, 82, 87, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.pe", pair := some ("1", "0"), states := [38, 76, 77, 79]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ue", pair := some ("0", "1"), states := [15, 17, 19, 34, 48, 50, 52, 64, 65, 67, 71, 73, 75, 79, 81, 82, 84, 85, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ue", pair := some ("1", "0"), states := [37, 68, 69, 70, 76]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ze", pair := some ("0", "1"), states := [15, 17, 19, 34, 48, 50, 64, 65, 67, 69, 72, 74, 77, 80, 82, 83, 88]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "mxcsr.ze", pair := some ("1", "0"), states := [84, 86]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "refused", pair := some ("1", "0"), states := [15, 16, 17, 18, 19, 34, 35, 36, 37, 38, 48, 49, 50, 51, 52, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 97, 98]
    , source := d432Source, note := "D432" }
  , { vec := "ldmxcsr_m4", field := "rip", pair := some ("0000000000400000", "0000000000400004"), states := [15, 16, 17, 18, 19, 34, 35, 36, 37, 38, 48, 49, 50, 51, 52, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 97, 98]
    , source := d432Source, note := "D432" }
  ]

/-- D673: the pre-states of a vector that adds none of its own (`statesFor`), for an entry that differs at every one. A number and
not a count of `preStates`: a state that is added is excused nowhere until somebody has read it. -/
def everyState : List Nat := List.range 93

/-- D357, D673: where IE is clear, an operand is a quiet NaN and none is a signalling one, by the operands' width. -/
def quietNaN64 : List Nat := [17, 34, 36, 48, 50, 64, 65, 67]
def quietNaN32 : List Nat := [11, 17, 30, 32, 34, 36, 44, 46, 48, 50, 64, 65, 67]

def knownDivergences : List KnownDivergence :=
  [ -- ⛔⛔ D409 — x86isa's MMX PACKSSWB/PACKSSDW saturate UNSIGNED, against their own documented rule and against silicon on
  -- two vendors, which read the model's SIGNED rule. Declared at the derived diverging states (D331): all 88 of each vector
  -- diverged in the run (352 = 4 × 88), and `compare` fails if a listed state stops diverging.
  { vec := "mmx_packsswb_rr", field := "mm0", states := everyState
    , source := "x86isa instructions/pack.lisp:161-198 (c8897a34): packss-spec-one, documented as signed saturation, computes UNSIGNED saturation (a negative chunk to 0, a large one to 2^h-1, the body of packus-spec-one); x86-packsswb-mmx calls it at :417 and x86-packssdw-mmx at :499. hwprobe run 46398285280 at 46b746f: AMD EPYC 7763 and Intel Core i7-8700B read the model's signed rule at 88 of 88 rows for each (hwprobe/packss_mm_probe.c; the plant read ORACLE 88 of 88)"
    , note := "D409" }
  , { vec := "mmx_packsswb_rm", field := "mm2", states := everyState
    , source := "x86isa instructions/pack.lisp:161-198 (c8897a34): packss-spec-one, documented as signed saturation, computes UNSIGNED saturation (a negative chunk to 0, a large one to 2^h-1, the body of packus-spec-one); x86-packsswb-mmx calls it at :417 and x86-packssdw-mmx at :499. hwprobe run 46398285280 at 46b746f: AMD EPYC 7763 and Intel Core i7-8700B read the model's signed rule at 88 of 88 rows for each (hwprobe/packss_mm_probe.c; the plant read ORACLE 88 of 88)"
    , note := "D409" }
  , { vec := "mmx_packssdw_rr", field := "mm0", states := everyState
    , source := "x86isa instructions/pack.lisp:161-198 (c8897a34): packss-spec-one, documented as signed saturation, computes UNSIGNED saturation (a negative chunk to 0, a large one to 2^h-1, the body of packus-spec-one); x86-packsswb-mmx calls it at :417 and x86-packssdw-mmx at :499. hwprobe run 46398285280 at 46b746f: AMD EPYC 7763 and Intel Core i7-8700B read the model's signed rule at 88 of 88 rows for each (hwprobe/packss_mm_probe.c; the plant read ORACLE 88 of 88)"
    , note := "D409" }
  , { vec := "mmx_packssdw_rm", field := "mm2", states := everyState
    , source := "x86isa instructions/pack.lisp:161-198 (c8897a34): packss-spec-one, documented as signed saturation, computes UNSIGNED saturation (a negative chunk to 0, a large one to 2^h-1, the body of packus-spec-one); x86-packsswb-mmx calls it at :417 and x86-packssdw-mmx at :499. hwprobe run 46398285280 at 46b746f: AMD EPYC 7763 and Intel Core i7-8700B read the model's signed rule at 88 of 88 rows for each (hwprobe/packss_mm_probe.c; the plant read ORACLE 88 of 88)"
    , note := "D409" }
  , -- ⛔⛔ D405 — x86isa's MMX PMADDWD multiplies 8-bit halves (chunk size 16 where its own doc says 32), and silicon on
  -- two vendors reads the model's word-pair rule. Declared only at the derived diverging states (D331).
  { vec := "mmx_pmaddwd_rr", field := "mm0", states := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]
    , source := "x86isa instructions/pmadd.lisp:173: x86-pmaddwd-mmx calls (simd-muladd-spec (* 8 operand-size) 16 src1 src2), chunk 16, where simd-muladd-spec's own doc gives chunk 32 for the MMX form · processor: hwprobe pmaddwd_mm_probe (D405), AMD EPYC 7763 and Intel Core i7-8700B, run 44211387625: VERDICT model 6 of 6 on each"
    , note := "D405" }
  , { vec := "mmx_pmaddwd_rm", field := "mm2", states := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]
    , source := "x86isa instructions/pmadd.lisp:173: x86-pmaddwd-mmx calls (simd-muladd-spec (* 8 operand-size) 16 src1 src2), chunk 16, where simd-muladd-spec's own doc gives chunk 32 for the MMX form · processor: hwprobe pmaddwd_mm_probe (D405), AMD EPYC 7763 and Intel Core i7-8700B, run 44211387625: VERDICT model 6 of 6 on each"
    , note := "D405" }
  , -- ⛔⛔ D403 — x86isa's MMX STORES LEAVE THE x87 STATE, against its own documented rule and against
  -- silicon on two vendors (`hwprobe/mmx87_probe.c`). The model applies the rule. `fptag` is declared at
  -- its one pair (x86lean 0000, oracle ffff); `fptop` only at the 53 pre-states whose TOP is non-zero
  -- (derived from the emitted records), so the entry FAILS if any of them stops diverging (D331).
  { vec := "mmx_movd_from", field := "fptag", pair := some ("0000", "ffff"), states := everyState
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movd_from", field := "fptop", states := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 65, 67, 71, 75, 81, 82, 83, 84, 85, 86, 87, 89, 90]
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movq_from", field := "fptag", pair := some ("0000", "ffff"), states := everyState
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movq_from", field := "fptop", states := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 65, 67, 71, 75, 81, 82, 83, 84, 85, 86, 87, 89, 90]
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movd_st", field := "fptag", pair := some ("0000", "ffff"), states := everyState
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movd_st", field := "fptop", states := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 65, 67, 71, 75, 81, 82, 83, 84, 85, 86, 87, 89, 90]
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movq_st", field := "fptag", pair := some ("0000", "ffff"), states := everyState
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "mmx_movq_st", field := "fptop", states := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 65, 67, 71, 75, 81, 82, 83, 84, 85, 86, 87, 89, 90]
    , source := "x86isa move-mmx.lisp at the pin: x86-movq-to-mmx/mem (0F 7F) and x86-movd/movq-from-mmx (0F 7E) never call mmx-instruction-updates, whose own doc covers all MMX instructions except EMMS · processor: hwprobe mmx87_probe (D403), AMD EPYC 7763 and Intel Core i7-8700B, run 44194743241: after each store form no x87 register is empty and TOP is 0"
    , note := "D403" }
  , { vec := "movd_to_x", field := "xmm0", states := everyState.filter (!([0, 20, 40, 62, 63] : List Nat).contains ·)
    , source := "K `movd_xmm_r32.k`: concatenateMInt(mi(96,0), …); SDM Vol. 2B MOVD: DEST[127:32] <- 0 · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form, zero the upper destination bits — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D93" }
  , { vec := "movq_to_x", field := "xmm0", states := everyState.filter (!([0, 20, 40, 62, 63, 64, 65, 67] : List Nat).contains ·)
    , source := "K `movq_xmm_r64.k`: concatenateMInt(mi(64,0), …); SDM Vol. 2B MOVQ: DEST[127:64] <- 0 · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form, zero the upper destination bits — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D93" }
  -- ⛔ D356: D93's x86isa merge, reached through MEMORY. `movd m32, xmm` decodes to the same
  -- `x86-movd/movq-to-xmm` (`66 0f 6e`), whose `!xmmi-size operand-size` writes 4 bytes and keeps
  -- bits 127:32; the SDM, K and the processors clear them (D93). The `movq` load (`f3 0f 7e`) is a
  -- different x86isa function that zero-extends, and is NOT declared.
  , { vec := "movd_ld_x0", field := "xmm0", states := everyState.filter (!([0, 20, 40, 62, 63] : List Nat).contains ·)
    , source := "SDM Vol. 2B MOVD: DEST[127:32] <- 0 · x86isa machine/instructions/move-sse.lisp x86-movd/movq-to-xmm: (!xmmi-size operand-size ...) writes 4 bytes and merges · K and processor evidence for the same opcode: D93, D221"
    , note := "D356" }
  , { vec := "movd_ld_x9", field := "xmm9", states := everyState
    , source := "SDM Vol. 2B MOVD: DEST[127:32] <- 0 · x86isa machine/instructions/move-sse.lisp x86-movd/movq-to-xmm: (!xmmi-size operand-size ...) writes 4 bytes and merges · K and processor evidence for the same opcode: D93, D221"
    , note := "D356" }
  -- ⛔⛔⛔ P2 BATCH 13 (D108) — ACL2 x86isa READS THE PACKED-SHIFT COUNT FROM ALL
  -- 128 BITS OF THE COUNT REGISTER, where the SDM and K both read SRC[63:0].
  --
  -- Found by the differential, not by reading: 8 unexplained disagreements, all
  -- at the ONE pre-state whose `xmm1` has a small low quadword and a NON-ZERO
  -- upper one. Isolated to a single bit: flipping one bit of the count
  -- register's upper quadword — a bit the SDM says is not part of the count —
  -- flips the oracle's answer from `shift by 3` to `all zeros`.
  --
  -- ⭐⭐ AND THE ORACLE CONTRADICTS ITSELF, which is what makes this a finding
  -- rather than an interpretation. The MEMORY-count shape of the SAME mnemonic,
  -- given the SAME 128-bit count value, returns the SDM's answer:
  --     psllw %xmm1,%xmm0   count 0xbfbe…b9b8_0000000000000003  ⇒  0  (wrong)
  --     psllw (%rbx),%xmm0  the same 128 bits in memory         ⇒  shift by 3
  -- so x86isa's own memory path already implements the 64-bit rule that its
  -- register path does not. `vshiftm` is therefore NOT declared here: it agrees,
  -- and declaring it would be an entry that never diverges — which this channel
  -- fails, by design.
  --
  -- ⚠️ EIGHT ENTRIES AND NOT ONE WILDCARD. The channel names a vector prefix and
  -- ONE field; a single broad entry would excuse the whole group, including any
  -- future disagreement about a lane width or a sign fill that has nothing to do
  -- with the count's width.
  , { vec := "psllw_x", field := "xmm0", states := [79]
    , source := "K `psllw_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,15))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSLLW: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "pslld_x", field := "xmm0", states := [79]
    , source := "K `pslld_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,31))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSLLD: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "psllq_x", field := "xmm0", states := [79]
    , source := "K `psllq_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,63))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSLLQ: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "psrlw_x", field := "xmm0", states := [79]
    , source := "K `psrlw_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,15))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSRLW: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "psrld_x", field := "xmm0", states := [79]
    , source := "K `psrld_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,31))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSRLD: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "psrlq_x", field := "xmm0", states := [79]
    , source := "K `psrlq_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,63))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSRLQ: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "psraw_x", field := "xmm0", states := [79]
    , source := "K `psraw_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,15))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSRAW: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  , { vec := "psrad_x", field := "xmm0", states := [79]
    , source := "K `psrad_xmm_xmm.k`: the saturation test is `ugtMInt(extractMInt(getParentValue(R1),192,256), mi(64,31))` — bits 192..256 of the 256-bit parent are SRC[63:0], and the upper quadword is not read; SDM Vol. 2B PSRAD: COUNT <- COUNT_SOURCE[63:0] · processor: libLISA's semantics synthesized on 5 machines, on the VEX.128 form (the manual's same count rule), depend on SRC[63:0] and on none of the upper quadword — docs/LIBLISA-HARDWARE-CHECK-2026-09-12.md, D221"
    , note := "D108" }
  -- ⛔⛔ D266 §1 — x86isa RUNS COMIS AS UCOMIS: `inst-listing.lisp` dispatches COMISS and
  -- COMISD with OPERATION #x9 (`*OP-UCOMI*`), so a QNaN operand raises no IE there.  The
  -- SDM's COMISS/COMISD list "Invalid (if SNaN or QNaN operands)".  ONE BIT, ONE
  -- DIRECTION: x86lean 1, x86isa 0.  A model that FORGETS IE (0 against 1) stays `spec`.
  , { vec := "comisd_x1_x0", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN64
    , source := "SDM Vol. 2A COMISD: SIMD exceptions Invalid (if SNaN or QNaN operands) · x86isa inst-listing.lisp:5146 dispatches COMISD with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe (D266 §4)"
    , note := "D266" }
  , { vec := "comisd_x0_x0", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN64
    , source := "SDM Vol. 2A COMISD: SIMD exceptions Invalid (if SNaN or QNaN operands) · x86isa inst-listing.lisp:5146 dispatches COMISD with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe (D266 §4)"
    , note := "D266" }
  , { vec := "comiss_x1_x0", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN32
    , source := "SDM Vol. 2A COMISS: SIMD exceptions Invalid (if SNaN or QNaN operands) · x86isa inst-listing.lisp:5140 dispatches COMISS with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe (D266 §4)"
    , note := "D266" }
  , { vec := "comiss_x5_x3", field := "mxcsr.ie", pair := some ("1", "0"), states := [18, 51]
    , source := "SDM Vol. 2A COMISS: SIMD exceptions Invalid (if SNaN or QNaN operands) · x86isa inst-listing.lisp:5140 dispatches COMISS with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe (D266 §4)"
    , note := "D266" }
  -- ⭐ D357: the same x86isa dispatch, reached through the MEMORY source. The states are where IE is
  -- clear, an operand is a NaN and none is signalling: 13 at each `comiss`, 8 at each `comisd` (derived).
  , { vec := "comiss_m_x1", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN32
    , source := "SDM Vol. 2A COMISS/COMISD: SIMD exceptions Invalid (if SNaN or QNaN operands), the memory form included · x86isa inst-listing.lisp dispatches COMISS/COMISD (every ModR/M) with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe on the register form (D266); the rule does not depend on where the second operand lives"
    , note := "D357" }
  , { vec := "comiss_m_x9", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN32
    , source := "SDM Vol. 2A COMISS/COMISD: SIMD exceptions Invalid (if SNaN or QNaN operands), the memory form included · x86isa inst-listing.lisp dispatches COMISS/COMISD (every ModR/M) with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe on the register form (D266); the rule does not depend on where the second operand lives"
    , note := "D357" }
  , { vec := "comisd_m_x1", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN64
    , source := "SDM Vol. 2A COMISS/COMISD: SIMD exceptions Invalid (if SNaN or QNaN operands), the memory form included · x86isa inst-listing.lisp dispatches COMISS/COMISD (every ModR/M) with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe on the register form (D266); the rule does not depend on where the second operand lives"
    , note := "D357" }
  , { vec := "comisd_m_x9", field := "mxcsr.ie", pair := some ("1", "0"), states := quietNaN64
    , source := "SDM Vol. 2A COMISS/COMISD: SIMD exceptions Invalid (if SNaN or QNaN operands), the memory form included · x86isa inst-listing.lisp dispatches COMISS/COMISD (every ModR/M) with OPERATION #x9 = *OP-UCOMI* · processor: hwprobe on the register form (D266); the rule does not depend on where the second operand lives"
    , note := "D357" }
  ] ++
  -- ⛔⛔ D266 §4 — x86isa CONVERTS INTEGER 0 TO −0 UNDER ROUND-DOWN: `sse-cvt-int-to-fp`
  -- (`cvt-spec.lisp`) gives a zero result the sign `(if (int= rc #.*rc-rd*) 1 0)`.  The
  -- conversion is exact, and a converted zero integer is +0 in every mode.  Every
  -- `cvtsi2sdl` vector whose source reaches 0 in a round-down pre-state, and only the
  -- low lane's sign.
  ([("cvtsi2sdl_ecx_x0", "xmm0", [33, 49, 53, 61]), ("cvtsi2sdl_ecx_x9", "xmm9", [33, 49, 53, 61]),
    ("cvtsi2sdl_edx_x0", "xmm0", [13, 17, 33, 37, 53, 57, 61]), ("cvtsi2sdl_m", "xmm0", [33, 49, 53, 61])].map fun (v, f, st) =>
    { vec := v, field := f, pair := some ("0000000000000000", "8000000000000000"), states := st
    , source := "SDM Vol. 2B CVTSI2SD (exact for a 32-bit source; no rounding) · x86isa cvt-spec.lisp sse-cvt-int-to-fp: sign of a zero result is 1 when RC = round-down · processor: hwprobe (D266 §4)"
    , note := "D266" }) ++
  -- ⛔⛔ B4 (D276) — THE SAME x86isa DEFECT, REACHED BY THE THREE NEW PAIRINGS.  The rule
  -- above is in `sse-cvt-int-to-fp`, which serves EVERY source width and BOTH destination
  -- formats, so making the other three pairings statable necessarily reached it again.
  -- ⚠️ THE PAIR IS PER-FORMAT, AND THAT IS THE WHOLE REASON THIS IS A SECOND BLOCK RATHER
  -- THAN FOUR MORE IDS IN THE ONE ABOVE: a binary64 lane diverges in its 64-bit
  -- (`0…0` / `8000000000000000`) and a binary32 lane in its 32-bit (`00000000` /
  -- `80000000`).  `pairMatches` requires the values to END in the pair and AGREE before it,
  -- so the 64-bit pair cannot match a `cvtsi2ss` record and would have declared nothing.
  -- ⛔ ONLY THE VECTORS THAT ACTUALLY REACH ZERO AT RC=down ARE DECLARED — four, the same
  -- rule the block above follows (which is why `cvtsi2sdl_mN3` is absent from it).  The two
  -- `-0x1e(%rbx)` memory forms do NOT reach a zero source in a round-down pre-state and are
  -- deliberately NOT declared: a declaration that can never fire is an untested claim.
  ([("cvtsi2sdq_rcx_x0", "0000000000000000", "8000000000000000", [53, 61])].map
    fun (v, ours, theirs, st) =>
    { vec := v, field := "xmm0", pair := some (ours, theirs), states := st
    , source := "SDM Vol. 2B CVTSI2SD (a converted zero integer is +0 in every rounding mode) · x86isa cvt-spec.lisp sse-cvt-int-to-fp: sign of a zero result is 1 when RC = round-down · processor: hwprobe, integer 0 -> +0 at every mode including RC=down (D274 §3)"
    , note := "D276" }) ++
  ([("cvtsi2ssl_ecx_x0", [33, 49, 53, 61]), ("cvtsi2ssl_m", [33, 49, 53, 61]), ("cvtsi2ssq_rcx_x0", [53, 61])].map fun (v, st) =>
    { vec := v, field := "xmm0", pair := some ("00000000", "80000000"), states := st
    , source := "SDM Vol. 2B CVTSI2SS (a converted zero integer is +0 in every rounding mode) · x86isa cvt-spec.lisp sse-cvt-int-to-fp: sign of a zero result is 1 when RC = round-down · processor: hwprobe, integer 0 -> +0 at every mode including RC=down (D274 §3)"
    , note := "D276" }) ++
  -- ⛔⛔ D265 §3 / D271 — x86isa's QNaN FLOATING-POINT INDEFINITE HAS NO SIGN BIT: `rtl::indef`
  -- (`rtl/rel11/lib/defs.lisp`) builds it from `expw + 1` ones, so 0/0 reads `7ff8…`/`7fc00000`
  -- where the SDM's indefinite, and both processors, read `fff8…`/`ffc00000`.  B1 met it only
  -- in pins (no vector reaches ∞ × 0); B2's `divsd_m10` and `divss_m12` reach 0/0 in 4 and 7 of
  -- the 88 pre-states.  ONE PAIR PER FORMAT, and only the low lane: every bit above it must agree.
  ([("divsd_m10", "fff8000000000000", "7ff8000000000000", [0, 16, 62, 63]),
    ("divss_m12", "ffc00000", "7fc00000", [0, 12, 14, 16, 49, 62, 63])].map
    fun (v, ours, theirs, st) =>
    { vec := v, field := "xmm0", pair := some (ours, theirs), states := st
    , source := "SDM Vol. 1 §4.8.3.7 (the QNaN floating-point indefinite: sign 1) · x86isa rtl/rel11/lib/defs.lisp indef: no sign bit (D265 §3) · processor: hwprobe divsd_zero_zero on an AMD EPYC 7763 and an Intel i7-8700B (D269)"
    , note := "D271" }) ++
  -- ⛔⛔ D292 §2 — THE SAME SIGN-LESS INDEFINITE, reached by SQRT OF A NEGATIVE SOURCE (D287 §4: x86isa's `sse-sqrt` is
  -- `rtl::sse-sqrt-spec`).  Only the vectors whose source is negative in some pre-state are declared: %xmm0 and %xmm15
  -- at both formats.  The memory vectors (-0x20(%rbx)) never meet a negative source and are deliberately NOT declared.
  ([("sqrtsd_x0_x1", "xmm1", "fff8000000000000", "7ff8000000000000", [18, 37, 51, 68, 69, 71, 73, 75, 80, 81, 86, 87]),
    ("sqrtsd_x15_x2", "xmm2", "fff8000000000000", "7ff8000000000000", [19, 38, 52, 70, 72, 74, 76, 77, 79, 82, 83, 84, 85, 88]),
    ("sqrtss_x0_x1", "xmm1", "ffc00000", "7fc00000", [18, 37, 51, 71, 73, 75, 80, 82, 84, 85, 87]),
    ("sqrtss_x15_x2", "xmm2", "ffc00000", "7fc00000", [19, 38, 52, 70, 72, 74, 76, 77, 79, 81, 83, 86, 88])].map
    fun (v, f, ours, theirs, st) =>
    { vec := v, field := f, pair := some (ours, theirs), states := st
    , source := "SDM Vol. 1 §4.8.3.7 (the QNaN floating-point indefinite: sign 1) · x86isa rtl sse-sqrt-spec: rtl::indef, no sign bit (D265 §3) · processor: hwprobe sqrtsd_negone / sqrtss_negone on an AMD EPYC 7763 and an Intel i7-8700B read the signed indefinite (D287 §4)"
    , note := "D292" }) ++
  -- ⛔⛔ D441 §13 — THE SAME SIGN-LESS INDEFINITE at ANY LANE of a packed square root, where D266's low-lane `pair`
  -- cannot reach (D295 §2's fork, now taken on arm (A)): declared LANE-WISE (`anyLane`), so every other lane is still
  -- compared, and at the DERIVED states only (D331: `compare` fails if a listed state does not diverge). The states are
  -- those whose source has a negative non-zero non-NaN lane, computed from record 55's emission of the 88 before the run
  -- (a census script kept on the seat's shelf, off this repo); no pre-state sets DAZ or FTZ, so none halts.
  (let s32 : List Nat := [18, 37, 38, 51, 58, 68, 69, 71, 73, 75, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89]
   let s64x0 : List Nat := [18, 37, 38, 51, 58, 68, 69, 71, 73, 75, 79, 80, 81, 85, 86, 87, 89]
   let s64x10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27,
     28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61,
     62, 63, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90]
   [("sqrtps_x0_x1", "xmm1", "ffc00000", "7fc00000", s32),
    ("sqrtps_x0_x0", "xmm0", "ffc00000", "7fc00000", s32),
    -- D711: the 16 bytes at RBX hold a negative lane in every one of the 93 states, read off the emitted cases before the run; 56 of them hold a positive one beside it
    ("sqrtps_m", "xmm0", "ffc00000", "7fc00000", List.range 93),
    ("sqrtpd_x0_x1", "xmm1", "fff8000000000000", "7ff8000000000000", s64x0),
    ("sqrtpd_x10_x13", "xmm13", "fff8000000000000", "7ff8000000000000", s64x10)].map
    fun (v, f, ours, theirs, st) =>
    { vec := v, field := f, pair := some (ours, theirs), anyLane := true, states := st
    , source := "SDM Vol. 1 §4.8.3.7 (the QNaN floating-point indefinite: sign 1) · x86isa rtl sse-sqrt-spec: rtl::indef, no sign bit (D265 §3, D292) · processor: hwprobe b7 rows sqrtps_indef@3 and sqrtps_negden_de on an AMD EPYC 7763 and an Intel i7-8700B read the signed indefinite at an UPPER lane (D294)"
    , note := "D441 §13" }) ++
  -- ⛔⛔ D600 — THE SAME SIGN-LESS INDEFINITE at any lane of DIVPS from registers, the operand shape no vector had run: 0/0 (or ∞/∞) in a lane. Declared lane-wise and at the
  -- DERIVED states only: those where some lane of XMM0 and of XMM1 are both zero or both infinite, computed from the emitted operands and equal to the 48 that diverge.
  ([("fm_divps_rr", "xmm0", "ffc00000", "7fc00000",
     ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 62, 63, 64, 65, 67, 90] : List Nat))].map
    fun (v, f, ours, theirs, st) =>
    { vec := v, field := f, pair := some (ours, theirs), anyLane := true, states := st
    , source := "SDM Vol. 1 §4.8.3.7 (the QNaN floating-point indefinite: sign 1) · x86isa rtl/rel11/lib/defs.lisp indef: no sign bit (D265 §3) · processor: hwprobe divsd_zero_zero on an AMD EPYC 7763 and an Intel i7-8700B (D269), the scalar function each lane runs"
    , note := "D600" }) ++
  -- ⛔⛔ D331 — x86isa's BIT-STRING BIT NUMBER IS `(mod (abs offset) 8)`: right for a
  -- non-negative offset, and for a negative one it selects the wrong bit of the right
  -- byte unless |offset| ≡ 0 or 4 (mod 8) — offset −1 is bit 7 of byte EA−1 by the SDM
  -- and bit 1 by x86isa.  The divergence depends on the operand VALUE, so every entry
  -- names its PRE-STATES (`states`) and excuses its field nowhere else; the states are
  -- D331's prediction, from simulating both rules over the 88 pre-states before the run.
  -- `cf` diverges where the two bits differ; the data window where BTS/BTR/BTC change a
  -- different bit (BTS only where the SDM's bit was clear).
  (let negCf : List Nat := [1, 4, 21, 24, 41, 44]
   let rdxMem : List (String × List Nat) :=
     [("w", [0, 1, 2, 4, 6, 12, 14, 16, 20, 21, 22, 24, 26, 32, 34, 36, 40, 41, 42, 44, 46, 52, 54, 56, 62, 63, 64, 65, 67]),
      ("l", [0, 1, 2, 4, 6, 14, 16, 20, 21, 22, 24, 26, 34, 36, 40, 41, 42, 44, 46, 54, 56, 62, 63, 64, 65, 67]),
      ("q", [0, 1, 2, 4, 6, 20, 21, 22, 24, 26, 40, 41, 42, 44, 46, 62, 63, 64, 65, 67])]
   let rcxMem : List (String × List Nat) :=
     [("w", [10, 11, 13, 15, 17, 29, 30, 32, 34, 36, 43, 44, 46, 48, 50, 64, 65, 67]),
      ("l", [13, 15, 17, 32, 34, 36, 46, 48, 50, 64, 65, 67]),
      ("q", [17, 36, 50, 64, 65, 67])]
   let src := "SDM Vol. 2A §3.1.1.9 and Table 3-2 (a memory bit base with a register offset: bit offset MOD 8, non-negative, of the byte at BitBase + offset DIV 8, rounding toward negative infinity) · K memoryInstructions/bt*_m*_r*.k: the bit number is the offset's low three bits, extractMInt(…, 61, 64) (K's ADDRESS term is a logical shift and is not cited) · x86isa machine/instructions/bit.lisp: bitNumber = (mod (abs bitOffset) 8) · processor: Rosetta 2 x86-64 translation on an Apple M4 Pro (NOT silicon) selects the SDM's bit at 20 offsets incl. −1, −3, −5, −7, −129 (D331)"
   let mem := "mem@0000000000001fe0"
   let mk (v f : String) (st : List Nat) : KnownDivergence :=
     { vec := v, field := f, source := src, note := "D331", states := st }
   (["w", "l", "q"].flatMap fun w =>
      [mk s!"bt_mr_neg_{w}" "cf" negCf,
       mk s!"bts_mr_neg_{w}" "cf" negCf, mk s!"bts_mr_neg_{w}" mem negCf,
       mk s!"btr_mr_neg_{w}" "cf" negCf, mk s!"btc_mr_neg_{w}" "cf" negCf]) ++
   (rdxMem.flatMap fun (w, st) => [mk s!"btr_mr_neg_{w}" mem st, mk s!"btc_mr_neg_{w}" mem st]) ++
   (rcxMem.flatMap fun (w, st) => [mk s!"btr_mr_{w}" mem st, mk s!"btc_mr_{w}" mem st]) ++
   [mk "lock_btsl_neg" "cf" negCf, mk "lock_btsl_neg" mem negCf] ++
   -- D619 §4: `lock btrq %rcx, (%rbx)`, at `btr_mr_q`'s address and RCX, so its states.
   (rcxMem.filter (·.1 == "q")).map (fun (_, st) => mk "lock_btr_mr_q" mem st) ++
   -- ⛔ D355: the same x86isa rule reached through `%gs:`. `btr_gs_q` addresses the byte `btr_mr_q` does
   -- (gsBase − 0x1fe8 + RBX = 0x2000) with the same RCX, so its states are `btr_mr_q`'s; found by the run
   -- (6 unexplained, exactly these), not predicted. `bt_gs_q` writes nothing and, like `bt_mr_q`, needs none.
   (rcxMem.filter (·.1 == "q")).flatMap fun (_, st) => [mk "btr_gs_q" mem st]) ++
  -- ⛔⛔ V6 (D344) — ACL2 x86isa COMPUTES XOR FOR VEX.256 VANDPS. Its `inst-listing.lisp` row for
  -- `VANDPS` with `:VEX '(:0F :NDS :256)` passes `(operation . #x5)`, and `#x5` is `*OP-XOR*`
  -- (`portcullis/sharp-dot-constants.lisp`), where every other AND row, including VANDPS VEX.128 and
  -- VANDPD VEX.256, passes `#.*OP-AND*`. Found by the differential: 88 of 88 cases of `vandps_yyy`
  -- disagree in both lanes of ymm0, by exactly SRC1 XOR SRC2, and nowhere else. The entry names the two
  -- fields of the one vector that carries the form, so `compare` alone sees a model defect in VANDPS VEX.256
  -- only through the shared `vbinApply .andps` (agreeing at VEX.128) and the lane rule (agreeing on
  -- the other 38 VEX.256 vectors). Since D673 `check_declared_values.py` computes the AND and the XOR itself.
  (["xmm0", "ymmhi0"].map fun f =>
    { vec := "vandps_yyy", field := f, states := everyState
    , source := "SDM Vol. 2B ANDPS, VEX.256 encoded version: DEST[255:0] ← SRC1[255:0] BITWISE AND SRC2[255:0] · x86isa's own VEX.128 VANDPS and VEX.256 VANDPD rows, which pass *OP-AND* · processor: Rosetta 2 x86-64 translation on an Apple M4 Pro (NOT silicon) computes AND in both lanes on case 0's operands (D344)"
    , note := "D344" }) ++
  -- ⛔ V9a (D353) — THE SAME x86isa ROW, REACHED BY THE MEMORY FORM. `vandps m256, ymm, ymm` (`c5 ec 54 /r`, mod != 11)
  -- dispatches through the one VEX.256 VANDPS entry, so it inherits `#x5`: 88 of 88 cases of each of the two VEX.256
  -- memory vectors disagree in both lanes of the destination by exactly SRC1 XOR m256, and nowhere else (D353 result).
  -- The four entries name those fields alone. `compare` alone sees a model defect in the VEX.256 VANDPS memory form only
  -- through the shared `vbinApply .andps` (agreeing at VEX.128, memory form included) and the shared `vexbinm256`
  -- lane rule (agreeing on the other 50 VEX.256 memory vectors). D673 computes both values, as above.
  ([("vandps_yym", "xmm0"), ("vandps_yym", "ymmhi0"), ("vandps_y9y13m_u", "xmm9"), ("vandps_y9y13m_u", "ymmhi9")].map
    fun (v, f) =>
    { vec := v, field := f, states := everyState
    , source := "SDM Vol. 2B ANDPS, VEX.256 encoded version: DEST[255:0] ← SRC1[255:0] BITWISE AND SRC2[255:0], SRC2 a ymm register or m256 · x86isa's VEX.256 VANDPS row is the one D344 declares (`(operation . #x5)`); the memory form takes the same row · x86isa's own VEX.128 VANDPS memory form and VEX.256 VANDPD memory form compute AND (D353)"
    , note := "D353" })
  -- ⭐⭐ D432 F5 (A): the reserved-bit #GP, at the derived states (`d432MxcsrDivergences`, generated from the run).
  ++ d432MxcsrDivergences

/-- ⭐ D331: the pre-state index of a case id, the number after its `/` (`bt_mr_w/17` ⇒
17).  An id with no such suffix reads as a number no `states` list contains. -/
def caseState (id : String) : Nat :=
  ((id.dropWhile (· != '/')).drop 1).toString.toNat?.getD 1000000000

/-- ⭐ D266: does a declared pair describe this disagreement? The two values must end in
the pair and agree before it. -/
def pairMatches (p : String × String) (x y : String) : Bool :=
  x.endsWith p.1 && y.endsWith p.2
    && (x.take (x.length - p.1.length)).toString == (y.take (y.length - p.2.length)).toString

/-- ⭐ D441 §13: does a declared pair describe this disagreement LANE BY LANE? Both values the same length, a whole
number of the pair's lanes; every lane either agrees or is exactly (`p.1`, `p.2`). A lane differing in any other way,
or a pair of unequal widths, is not described. -/
def lanePairMatches (p : String × String) (x y : String) : Bool :=
  let w := p.1.length
  w > 0 && p.2.length == w && x.length == y.length && x.length % w == 0
    && (List.range (x.length / w)).all fun i =>
      let a := ((x.drop (i * w)).toString.take w).toString
      let b := ((y.drop (i * w)).toString.take w).toString
      a == b || (a == p.1 && b == p.2)

/-! ### `lanePairMatches`' arms (D441 §13), checked at every build of this file. Each red when its clause is removed. -/
-- an UPPER lane at the pair, the rest agreeing: described (the case the form exists for)
#guard lanePairMatches ("ffc00000", "7fc00000") "3f800000ffc000004000000040400000" "3f8000007fc000004000000040400000"
-- the same disagreement is NOT described by the low-lane form (the reason the form exists)
#guard !pairMatches ("ffc00000", "7fc00000") "3f800000ffc000004000000040400000" "3f8000007fc000004000000040400000"
-- two lanes at the pair: described
#guard lanePairMatches ("ffc00000", "7fc00000") "ffc00000ffc000004000000040400000" "7fc000007fc000004000000040400000"
-- a second lane differing in another way: NOT described
#guard !lanePairMatches ("ffc00000", "7fc00000") "3f800000ffc000004000000040400001" "3f8000007fc000004000000040400000"
-- the pair reversed at a lane (this model the sign-less one): NOT described
#guard !lanePairMatches ("ffc00000", "7fc00000") "3f8000007fc000004000000040400000" "3f800000ffc000004000000040400000"
-- a pair straddling two lanes (the same bytes, misaligned): NOT described
#guard !lanePairMatches ("ffc00000", "7fc00000") "3f80ffc0000000004000000040400000" "3f807fc0000000004000000040400000"
-- values of unequal length: NOT described
#guard !lanePairMatches ("ffc00000", "7fc00000") "ffc00000" "7fc000000"
-- an empty pair describes nothing
#guard !lanePairMatches ("", "") "ffc00000" "7fc00000"

/-- ⭐⭐ D432 §13: THE ONE SHAPE OF REFUSAL A DECLARATION MAY EXCUSE.

`classify` gave `refused` the class `refusal` BEFORE it consulted the list, so a
`refused` entry could never match. D432 F5 (A) generated two of them (the reserved-bit
#GP of `ldmxcsr`, where x86isa loads and the SDM and both vendors' silicon fault, set
AD) and the run read `unexplained=82` and "DECLARED … DID NOT OCCUR" for both: the
fork's REC assumed a mechanism this function did not have.

The branch is narrower than the general match on purpose. An entry excuses a
`refused` disagreement only when ALL of these hold:
* the MODEL refuses and the ORACLE executes (`x = "1"`, `y = "0"`). The other
  direction is how an oracle STALL shows (D433: x86isa writes no POST for movmsk), and
  a stall is never declarable;
* the entry's `pair` is exactly `("1", "0")`, written, not defaulted;
* the entry's `states` lists this case's pre-state (since D673 every entry must).

The other fields of a refused case (`rip`, and whatever the halted post renders) still
need their own entries. D331's both-direction gate covers this branch as every other:
if x86isa gains the #GP, the entry stops occurring and `compare` FAILS. The `#guard`s
below this function are its arms, each red when one clause is removed. -/
def refusedDeclared (id x y : String) (d : KnownDivergence) : Bool :=
  d.vec == id.takeWhile (· != '/') && d.field == "refused"
    && x == "1" && y == "0" && d.pair == some ("1", "0")
    && d.states.contains (caseState id)

/-- D673: does this entry excuse this disagreement? The one predicate that `classify` and `deadStates` both ask. Until then the
search for a stale entry asked its vector, field and state and not its `pair`. -/
def excuses (id field x y : String) (d : KnownDivergence) : Bool :=
  if field == "refused" then refusedDeclared id x y d
  else d.vec == id.takeWhile (· != '/') && d.field == field
    && (d.pair.map (fun p => if d.anyLane then lanePairMatches p x y else pairMatches p x y)).getD true
    && d.states.contains (caseState id)

/-- ⚠️ `divs` IS A PARAMETER, NOT A GLOBAL, AND THE SCOPING IS THE POINT.  A
declared divergence is a statement about **this model against the ORACLE**. The
selftest's `driveWrong` compares this model against a deliberately WRONG COPY OF
ITSELF, where an oracle's defect is irrelevant — so it passes `[]` and an arm
that lands on a divergent field still counts as a catch. Passing the same list to
both would have let a declared oracle divergence quietly excuse a planted bug. -/
def classify (divs : List KnownDivergence) (a b : Rec) : List Disagreement :=
  if bothRefused a b then [] else
  let keys := (a.post.map Prod.fst) ++ (b.post.map Prod.fst).filter
    (fun k => !(a.post.map Prod.fst).contains k)
  keys.filterMap fun k =>
    let x := (a.post.lookup k).getD "<missing>"
    let y := (b.post.lookup k).getD "<missing>"
    if x == y then none
    else
      let cls :=
        if x == "<missing>" || y == "<missing>" then "harness"
        else if k == "refused" then
          if divs.any (excuses a.id k x y) then "oracle-divergence" else "refusal"
        else if undefinableFields.contains k && (a.undef.contains k || excusedLowPart a.undef k x y) then "undefined-region"
        -- ⭐ A DECLARED DIVERGENCE IS ITS OWN CLASS. It is NOT "matched" and NOT
        -- "explained": it is a disagreement this repository has measured, named
        -- and attributed to the oracle, and it is counted and reported on every
        -- run so it can never become invisible.
        else if divs.any (excuses a.id k x y) then "oracle-divergence"
        else "spec"
      some { id := a.id, mnemonic := a.mnemonic, field := k, lhs := x, rhs := y, cls }

/-! ### `refusedDeclared`'s arms (D432 §13), checked at every build of this file

One fixture pair, a case `v/3` whose model side refused and whose oracle side ran, and
one entry scoped to it. Each guard below changes ONE thing and must leave the case in
`refusal`; the first must class it as declared. Removing any clause of
`refusedDeclared` makes exactly the guard that names it fail. -/

private def refusedFixture (id r : String) : Rec :=
  { id, mnemonic := "fixture", post := [("refused", r)], undef := [], leak := false }

private def refusedEntry : KnownDivergence :=
  { vec := "v", field := "refused", pair := some ("1", "0"), states := [3],
    source := "fixture", note := "D432 §13" }

/-- The class `classify` gives the fixture's one disagreement. -/
private def refusedClass (divs : List KnownDivergence) (id x y : String) : List String :=
  (classify divs (refusedFixture id x) (refusedFixture id y)).map (·.cls)

-- the scoped entry excuses its case
#guard refusedClass [refusedEntry] "v/3" "1" "0" == ["oracle-divergence"]
-- no entry: a one-sided refusal stays a finding
#guard refusedClass [] "v/3" "1" "0" == ["refusal"]
-- another pre-state of the same vector
#guard refusedClass [refusedEntry] "v/4" "1" "0" == ["refusal"]
-- another vector
#guard refusedClass [refusedEntry] "w/3" "1" "0" == ["refusal"]
-- a whole-vector entry (no states) excuses nothing
#guard refusedClass [{ refusedEntry with states := [] }] "v/3" "1" "0" == ["refusal"]
-- an entry with no pair excuses nothing
#guard refusedClass [{ refusedEntry with pair := none }] "v/3" "1" "0" == ["refusal"]
-- the oracle refusing where the model runs (a stall's shape) is never excused, whatever the entry says
#guard refusedClass [{ refusedEntry with pair := some ("0", "1") }] "v/3" "0" "1" == ["refusal"]
#guard refusedClass [refusedEntry] "v/3" "0" "1" == ["refusal"]
-- an entry for another field does not reach `refused`
#guard refusedClass [{ refusedEntry with field := "rip" }] "v/3" "1" "0" == ["refusal"]

/-! ### `anyLane` through `classify` (D441 §13): one fixture, an upper lane at the indefinite pair, `xmm1` of case `v/3`. -/

private def laneFixture (r : String) : Rec :=
  { id := "v/3", mnemonic := "fixture", post := [("xmm1", r)], undef := [], leak := false }

private def laneEntry (any : Bool) : KnownDivergence :=
  { vec := "v", field := "xmm1", pair := some ("ffc00000", "7fc00000"), states := [3], anyLane := any,
    source := "fixture", note := "D441 §13" }

private def laneClass (divs : List KnownDivergence) (x y : String) : List String :=
  (classify divs (laneFixture x) (laneFixture y)).map (·.cls)

-- the lane-wise entry declares an upper-lane indefinite
#guard laneClass [laneEntry true] "3f800000ffc000004000000040400000" "3f8000007fc000004000000040400000" == ["oracle-divergence"]
-- the same entry without `anyLane` does not (D266's low lane only)
#guard laneClass [laneEntry false] "3f800000ffc000004000000040400000" "3f8000007fc000004000000040400000" == ["spec"]
-- a defect in another lane beside the indefinite is still `spec`
#guard laneClass [laneEntry true] "3f800000ffc000004000000040400001" "3f8000007fc000004000000040400000" == ["spec"]
-- outside its states the entry declares nothing
#guard laneClass [{ laneEntry true with states := [4] }] "3f800000ffc000004000000040400000" "3f8000007fc000004000000040400000" == ["spec"]

-- D673: an entry with no states excuses nothing (it excused every state)
#guard laneClass [{ laneEntry true with states := [] }] "3f800000ffc000004000000040400000" "3f8000007fc000004000000040400000" == ["spec"]

/-- D673: the listed states at which an entry excused nothing, each disagreement given to the FIRST entry that excuses it. So of two
entries that say the same thing the second is dead, and an entry whose `pair` never occurred is dead although another entry of its
field did fire there. An entry with no states is dead whole. -/
def deadStates (divs : List KnownDivergence) (ds : List Disagreement) : List (KnownDivergence × List Nat) :=
  let used := ds.foldl (fun (s : Std.HashSet (Nat × Nat)) d =>
    if d.cls == "oracle-divergence" then
      match divs.findIdx? (excuses d.id d.field d.lhs d.rhs) with
      | some i => s.insert (i, caseState d.id)
      | none => s
    else s) {}
  divs.zipIdx.filterMap fun (d, i) =>
    -- D679: and a state that the same entry has listed already
    let dead := d.states.zipIdx.filterMap fun (n, j) => if !used.contains (i, n) || (d.states.take j).contains n then some n else none
    if d.states.isEmpty || !dead.isEmpty then some (d, dead) else none

/-! ### `deadStates`' arms (D673): the lane fixture's one disagreement at `v/3`, and what is dead beside it. -/

private def deadHere (divs : List KnownDivergence) : List (KnownDivergence × List Nat) :=
  deadStates divs (classify divs (laneFixture "3f800000ffc000004000000040400000") (laneFixture "3f8000007fc000004000000040400000"))

private def deadOf (divs : List KnownDivergence) : List (List Nat) := (deadHere divs).map (·.2)

-- an entry that fires at its one state is not dead
#guard deadOf [laneEntry true] == []
-- a listed state that did not diverge is named, the live one is not
#guard deadOf [{ laneEntry true with states := [3, 4] }] == [[4]]
-- two entries of one field and state: the one whose pair never occurred is dead (the search asked no pair)
#guard deadOf [laneEntry true, { laneEntry true with pair := some ("ffc00001", "7fc00000") }] == [[3]]
#guard deadOf [{ laneEntry true with pair := some ("ffc00001", "7fc00000") }, laneEntry true] == [[3]]
-- the same entry twice: the second is dead
#guard deadOf [laneEntry true, laneEntry true] == [[3]]
#guard (deadHere [laneEntry true, { laneEntry true with note := "again" }]).map (·.1.note) == ["again"]
-- a state listed twice is dead the second time (D679)
#guard deadOf [{ laneEntry true with states := [3, 3] }] == [[3]]
-- an entry with no states is dead
#guard deadOf [laneEntry true, { laneEntry true with states := [] }] == [[]]

structure Report where
  cases : Nat := 0
  matched : Nat := 0
  explained : Nat := 0
  unexplained : Nat := 0
  /-- Disagreements matching a declared `knownDivergences` entry. -/
  diverged : Nat := 0
  leaks : Nat := 0
  missing : Nat := 0
  details : List Disagreement := []

/-- ⛔ THE REFERENCE, KEPT ON PURPOSE.  This is `compareRecs` as it stood until
row 130: a linear `bs.find?` for every record of `as`, i.e. O(|as|·|bs|).  At
n = 8 that was 95.5 % of a selftest arm's time (a 10 s `sample` of a live arm:
7,359 of 7,706 main-thread samples in `List.find?` at `compareRecs`).  It stays
because `compare-index-selftest` asserts that the indexed `compareRecs` renders
BYTE-EQUAL to it, and a contract checked against a copy of itself is no check. -/
def compareRecsListRef (divs : List KnownDivergence) (as bs : List Rec) : Report := Id.run do
  let mut r : Report := {}
  for a in as do
    r := { r with cases := r.cases + 1 }
    if a.leak then r := { r with leaks := r.leaks + 1 }
    match bs.find? (fun b => b.id == a.id) with
    | none => r := { r with missing := r.missing + 1 }
    | some b =>
      let ds := classify divs a b
      if ds.isEmpty then r := { r with matched := r.matched + 1 }
      else
        let expl := ds.filter (fun d => d.cls == "undefined-region")
        let dvg := ds.filter (fun d => d.cls == "oracle-divergence")
        let unex := ds.filter (fun d => d.cls != "undefined-region"
                                        && d.cls != "oracle-divergence")
        r := { r with
          explained := r.explained + expl.length
          diverged := r.diverged + dvg.length
          unexplained := r.unexplained + unex.length
          details := r.details ++ ds }
  return r

/-- The first record carrying each id, keyed by id.  ⭐ FIRST-MATCH, BECAUSE
`List.find?` IS FIRST-MATCH: the insert is skipped when the id is already
present, so a duplicate id resolves to the EARLIER record exactly as the linear
search did.  The ids were unique when this landed: 0 duplicates in the
105,424 cases of an `emit` run (n = 8, the row 130 census, 2026-11-06), and
`compare-index-selftest` counts and prints the duplicates of the n = 4 set it
reads (126,168 cases at master 1c4b114).  So the rule changes nothing now; it is
what keeps the index result-identical if a duplicate ever appears.  The same
selftest holds it with a duplicate-id fixture and a last-match mutant. -/
def firstById (bs : List Rec) : Std.HashMap String Rec :=
  bs.foldl (fun m b => if m.contains b.id then m else m.insert b.id b) {}

/-- ⭐ Row 130: one hash lookup per record instead of a linear search, and the
disagreements accumulate in an `Array` (the old `details ++ ds` copied the
growing list at every disagreeing case).  The contract is `compareRecsListRef`'s
output, byte for byte through `renderReport`; `compare-index-selftest` checks
it over real model pairs. -/
def compareRecsBy (idx : Std.HashMap String Rec) (divs : List KnownDivergence)
    (as : List Rec) : Report := Id.run do
  let mut r : Report := {}
  let mut details : Array Disagreement := #[]
  for a in as do
    r := { r with cases := r.cases + 1 }
    if a.leak then r := { r with leaks := r.leaks + 1 }
    match idx.get? a.id with
    | none => r := { r with missing := r.missing + 1 }
    | some b =>
      let ds := classify divs a b
      if ds.isEmpty then r := { r with matched := r.matched + 1 }
      else
        let expl := ds.filter (fun d => d.cls == "undefined-region")
        let dvg := ds.filter (fun d => d.cls == "oracle-divergence")
        let unex := ds.filter (fun d => d.cls != "undefined-region"
                                        && d.cls != "oracle-divergence")
        r := { r with
          explained := r.explained + expl.length
          diverged := r.diverged + dvg.length
          unexplained := r.unexplained + unex.length }
        details := details ++ ds.toArray
  return { r with details := details.toList }

/-- The comparator every caller uses: `compareRecsBy` over the first-match index. -/
def compareRecs (divs : List KnownDivergence) (as bs : List Rec) : Report :=
  compareRecsBy (firstById bs) divs as

def renderReport (r : Report) : String :=
  let head := s!"cases={r.cases} matched={r.matched} explained={r.explained} \
unexplained={r.unexplained} oracle-divergence={r.diverged} \
oracle-leaks={r.leaks} missing={r.missing}"
  let byClass := ["spec", "refusal", "harness", "undefined-region",
                  "oracle-divergence"].map fun c =>
    s!"  {c}: {(r.details.filter (fun d => d.cls == c)).length}"
  let sample := (r.details.filter (fun d => d.cls != "undefined-region"
                                              && d.cls != "oracle-divergence")).take 20
  let lines := sample.map fun d =>
    s!"  [{d.cls}] {d.id} ({d.mnemonic}) {d.field}: lean={d.lhs} oracle={d.rhs}"
  String.intercalate "\n" ([head] ++ byClass ++
    (if lines.isEmpty then [] else ["first unexplained disagreements:"] ++ lines))

/-! ## The deliberately wrong models (plan v1 §7)

Each is a REAL x86 modelling bug, not a random perturbation:
* `wrongInc` clobbers CF, which is the single most-cited `inc`-vs-`add` error;
* `wrongMovD` preserves the upper 32 bits on a 32-bit write, i.e. models the
  32-bit rule as if it were the 16-bit one;
* `wrongShiftMask` shifts by the unmasked count, so `shlq $64` zeroes the
  register instead of being a no-op.
If the comparator misses any of these it is not a comparator. -/

def wrongInc (i : Instr) (s : Cpu) : Cpu :=
  let out := step i s
  match i.op with
  | .un .inc _ _ => { out with flags := { out.flags with cf := !s.flags.cf } }
  | _ => out

def wrongMovD (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .mov .d (.reg r _) src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let v := s.readOperand .d nr src
      -- the BUG: merge instead of zero-extend
      let old := s.regs.get r
      { s with regs := s.regs.set r ((old &&& ~~~(Size.mask .d)) ||| Value.trunc .d v),
               rip := nr }
  | _ => step i s

/-- SURGICAL: everything as the correct model does it, except that the shift
count is not masked.  The first draft of this function also dropped the flag
computation, which made it a DIFFERENT bug — and it still produced hundreds of
disagreements, so it looked like a pass.  A wrong model that is wrong in more
ways than the one being tested cannot tell you the comparator found the one you
planted; that is why this one recomputes the flags exactly. -/
def wrongShiftMask (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .shift k sz dst amt =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cnt : BitVec 8 := match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := cnt.toNat            -- the BUG: no masking to 5 or 6 bits
      let a := s.readOperand sz nr dst
      let res := match k with
        | .shl => Value.trunc sz (a <<< n)
        | .shr => (Value.trunc sz a) >>> n
        | .sar => Value.sar sz a n
      if n = 0 then (s.writeOperand sz nr dst res).setRip nr
      else
        let (cfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let s := s.setFlags (Flags.shiftFlags k sz a res n cfU ofU afU s.flags)
        (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 2's PLANTED BUG, and the reason it is here rather than in a
comment.  This model is `adc` with the carry-in DROPPED — i.e. `adc` implemented
as `add`, which is the single most likely way to get a carry-propagating form
wrong and the one a reviewer is least likely to see, because the two agree on
every operand pair that does not sit on the carry boundary.

It is SURGICAL in the sense P0's `wrongShiftMask` had to be taught: the flags are
recomputed by the same route, so the only difference is the carry.

⚠️ THIS ONE IS THE EASY HALF, AND SAYING SO IS THE POINT.  Any pre-state with CF
set catches it, because dropping the carry moves the RESULT by one on almost
every operand pair — 630 disagreements, from three sweeps that were already
there.  `wrongAdcCarryOutCF` below is the hard half, and it is the one that says
whether `carryBoundary` earns its place. -/
def wrongAdcNoCarry (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bin .adc sz dst src =>
      if !wellFormed2 dst src then s.halt (.illegalOperands "two memory operands")
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr dst
        let b := s.readOperand sz nr src
        -- the BUG: `false` where the model reads `s.flags.cf`
        let res := Flags.adcResult sz a b false
        let s := s.setFlags (Flags.adc sz a b false s.flags)
        (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND THE ONE THE CARRY BOUNDARY EXISTS FOR.  This model
computes the RESULT correctly — carry-in and all — and gets only the CARRY-OUT
wrong, by asking `adcCF` for the carry of `a + b` instead of `a + b + CF`.

Every operand pair on which `a + b` already carries, or already does not, gives
the same CF either way. The two models differ ONLY where the incoming carry is
what pushes the sum over the top: `0xFF + 0x00 + 1` at width b, and its siblings
at the other three widths. That is one point in the state space, and P0's three
sweeps do not contain it — the diagonal has every flag clear, and the two
rotated sweeps pair each adversarial value with something far from zero.

⛔ AND THE PARAGRAPH THAT STOOD HERE CLAIMED SOMETHING THE PROBE REFUTED.  It
said that deleting `carryBoundary` from `Tests/Vectors.lean` would make this arm
catch nothing.  Deleting it was tried, and this arm still caught the bug — 62
disagreements instead of 76.  P0's three sweeps DO cross the carry boundary,
twice over and both times by accident: `0xAAAA…` and `0x5555…` sit next to each
other in the adversarial list and are exact complements, so `a + b + 1` wraps at
width q; and truncating `0x100000000` to a byte gives zero, so several pairs
become `0xFF + 0x00` at width b.

Which leaves the honest reason `carryBoundary` stays, stated as what it is:
⇒ **COVERAGE THAT ARISES INCIDENTALLY FROM A LIST WRITTEN FOR ANOTHER PURPOSE IS
COVERAGE NOBODY IS MAINTAINING.**  Reordering `adversarial`, or dropping one of
those two constants, would silently remove the only states that exercise this
rule, and no gate would say so.  `Tests/Coverage.lean`'s
`pre_states_cross_the_carry_boundary` is what turns the accident into an
assertion; `carryBoundary` is what makes the assertion cheap to keep true. -/
def wrongAdcCarryOutCF (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bin .adc sz dst src =>
      if !wellFormed2 dst src then s.halt (.illegalOperands "two memory operands")
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr dst
        let b := s.readOperand sz nr src
        let cin := s.flags.cf
        let res := Flags.adcResult sz a b cin            -- correct
        let f := Flags.adc sz a b cin s.flags
        -- the BUG, and nothing else: the carry OUT forgets the carry IN
        let s := s.setFlags { f with cf := Flags.adcCF sz a b false }
        (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 3's PLANTED BUG, EASY HALF: a `cmp` that WRITES ITS RESULT BACK.

This is the single most likely way to get `cmp` wrong — it is `sub` with the
result discarded, and the discarding is one line that is easy not to write.  At
a REGISTER destination any pre-state whose operands differ catches it, which is
why this arm expects `rax` and is labelled the easy half. -/
def wrongCmpWritesBack (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bin .cmp sz dst src =>
      if !wellFormed2 dst src then s.halt (.illegalOperands "two memory operands")
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr dst
        let b := s.readOperand sz nr src
        let s := s.setFlags (Flags.sub sz a b s.flags)
        -- the BUG: `cmp` is `sub` with the result DISCARDED, and here it is not
        (s.writeOperand sz nr dst (Flags.subResult sz a b)).setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND THE ARM THAT SAYS WHETHER THIS BATCH'S NEW VECTORS
EARN THEIR PLACE.  This model discards the result exactly as the correct one
does at every REGISTER destination, and writes it back only when the destination
is MEMORY.

Before P1 batch 3 there was no vector in this repository with a memory operand in
a `cmp` or `test` destination, so this model was IDENTICAL to the correct one on
every case the harness ran — a whole class of wrongness with nothing pointed at
it.  The arm expects the data window rather than a register, because a register
is precisely where this bug is invisible. -/
def wrongCmpMemWriteBack (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bin .cmp sz dst src =>
      if !wellFormed2 dst src then s.halt (.illegalOperands "two memory operands")
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr dst
        let b := s.readOperand sz nr src
        let s := s.setFlags (Flags.sub sz a b s.flags)
        -- the BUG, and only here: a memory destination is written back
        if dst.isMem then (s.writeOperand sz nr dst (Flags.subResult sz a b)).setRip nr
        else s.setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 4's PLANTED BUG, EASY HALF: a read-modify-write to MEMORY that
sets its flags correctly and never performs the STORE.

`andq %rax, (%rbx)` is the first shape in this repository that reads a memory
location, computes, and writes it back.  A model that computed the flags and
forgot the store would look completely correct in every register and every flag
— which is most of what the record carries. -/
def wrongMemStoreDropped (i : Instr) (s : Cpu) : Cpu :=
  let out := step i s
  match i.op with
  | .bin k _ (.mem _) _ =>
      -- `cmp`/`test` legitimately write nothing, so leaving them alone keeps the
      -- bug surgical: exactly one thing is wrong with this model.
      if k == .cmp || k == .test then out else { out with mem := s.mem }
  | .un _ _ (.mem _) => { out with mem := s.mem }
  | _ => out

/-- ⭐ THE HARD HALF, AND THE ONE ALL FOUR WIDTHS EXIST FOR.  This model stores
the RIGHT VALUE at the RIGHT ADDRESS and gets the WIDTH of the store wrong: it
writes eight bytes where the operand is one, two or four.

At width q it is IDENTICAL to the correct model.  At a REGISTER destination it
is identical too, because the register path truncates in `setReg` and never
touches a neighbour.  It differs only in the bytes ABOVE the operand inside the
data window — which is exactly what `memory_window_margin_is_fixed` keeps
patterned, and exactly what no batch before this one had a vector to look at.

The claim that `and_mr_b`/`_w`/`_l` and their siblings are load-bearing is
tested by deleting them and re-running this arm, not asserted
(docs/DIFFERENTIAL-P1-BATCH4.md). -/
def wrongMemStoreWidth (i : Instr) (s : Cpu) : Cpu :=
  let out := step i s
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .bin k sz (.mem ea) _ =>
      if k == .cmp || k == .test then out
      else
        let a := ea.addr s nr
        -- the BUG: the value the model stored, re-stored eight bytes wide
        { out with mem := out.mem.writeSize .q a (out.mem.readSize sz a) }
  | .un _ sz (.mem ea) =>
      let a := ea.addr s nr
      { out with mem := out.mem.writeSize .q a (out.mem.readSize sz a) }
  | _ => out

/-- ⭐ P1 BATCH 5's PLANTED BUG, EASY HALF: a `jcxz` whose test is INVERTED.
Any pre-state at all catches it, in `rip`. -/
def wrongJcxzInverted (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .jcxz addr32 d =>
      let c := if addr32 then Value.trunc .d (s.regs.get .rcx) else s.regs.get .rcx
      -- the BUG: the sense of the test
      if c != 0 then s.setRipChecked (nr + d) else s.setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND THE ONE THE ADDRESS-SIZE PREFIX EXISTS FOR.  This model
implements `jecxz` by reading ALL 64 BITS of RCX — that is, it writes the
instruction ONCE and lets `jrcxz`'s width stand for both, which is the obvious
way to get this pair wrong and the way a reviewer is least likely to see.

The two agree on every state except one shape: RCX non-zero with its low 32 bits
zero.

⛔ AND THE FIRST VERSION OF THIS COMMENT NAMED `0x1_00000000` AS THE VALUE THAT
REACHES IT, WHICH WAS TOO SPECIFIC AND WAS REFUTED THE SAME WAY BATCH 2's CLAIM
WAS.  Deleting that constant from `adversarial` left this arm still catching the
bug — 3 disagreements instead of 6 — because `0x8000000000000000` is also
non-zero with a zero low half, and is also in the list. TWO constants reach the
point and either alone suffices.

⭐ SO THE THING TO SAY IS ABOUT THE GATE, NOT THE CONSTANT.  With BOTH removed
this arm catches ZERO — and `pre_states_separate_rcx_from_ecx` in
Tests/Coverage.lean FIRES.  That assertion was written before the probe, against
D13's and D14's law, and this is the first time in this repository that such an
assertion has caught a coverage loss PROSPECTIVELY rather than being written
after one was found. It does not care which constant supplies the point, which
is exactly why it is the right thing to have. -/
def wrongJecxzWidth (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .jcxz _ d =>
      -- the BUG, and only here: the address-size prefix is ignored
      if s.regs.get .rcx == 0 then s.setRipChecked (nr + d) else s.setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 6's PLANTED BUG, EASY HALF: a `setcc` that writes 1 and 0 the
wrong way round.  Any pre-state catches it. -/
def wrongSetccInverted (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .setcc c dst =>
      -- the BUG: the sense of the condition
      (s.writeOperand .b nr dst (if c.eval s.flags then 0 else 1)).setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND THE REASON EVERY `cmov` VECTOR IS AT WIDTH `l`.  This
model implements CMOVcc the way the mnemonic reads — *if the condition holds,
move; otherwise do nothing* — which is correct at widths w and q and WRONG at
width d.

A 32-bit write zero-extends (SDM Vol. 1 §3.4.1.1), and CMOVcc writes its
destination unconditionally: only the VALUE is conditional.  So `cmovel %ecx,
%eax` with ZF clear moves nothing and still clears the upper half of RAX, and a
model that skipped the write leaves it intact.  The two differ only at width d,
and only when the destination's upper 32 bits are non-zero. -/
def wrongCmovSkipsWrite (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .cmov c sz dst src =>
      -- the BUG: no write at all on a false condition
      if c.eval s.flags then ((s.setReg sz dst (s.readOperand sz nr src)).setRip nr)
      else s.setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 7's PLANTED BUG, EASY HALF: a SAR that brings in ZEROS — i.e.
`sar` implemented as `shr`, which is what happens when the arithmetic shift is
written as the logical one.  Any negative operand catches it. -/
def wrongSarLogical (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .shift .sar sz dst amt =>
      let cnt : BitVec 8 := match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.shiftCount sz cnt
      let a := s.readOperand sz nr dst
      -- the BUG: a logical shift where an arithmetic one belongs
      let res := (Value.trunc sz a) >>> n
      if n = 0 then (s.writeOperand sz nr dst res).setRip nr
      else
        let (cfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let s := s.setFlags (Flags.shiftFlags .sar sz a res n cfU ofU afU s.flags)
        (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND IT IS A MISREADING OF THE SDM RATHER THAN A TYPO.  This
model gives SAR the CF rule that SHL and SHR have — *undefined when the count is
at or above the operand width*, so it DRAWS AN ORACLE BIT there — which is what
a reader who saw one sentence about three mnemonics would write.

The SDM's undefined clause names only "SHL and SHR instructions"; SAR has no
such clause, because shifting right past the width still has an answer and it is
the sign.  The two models therefore agree everywhere except at a count ≥ the
width, which in this vector table is `sar_b9` and nothing else, and only when
the operand is negative.  `sar_covered_at_count_ge_width` is the assertion that
keeps such a vector present. -/
def wrongSarCfUndefinedAtLargeCount (i : Instr) (s : Cpu) : Cpu :=
  let out := step i s
  match i.op with
  | .shift .sar sz dst amt =>
      let cnt : BitVec 8 := match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.shiftCount sz cnt
      if n = 0 || n < sz.bits then out
      else
        -- the BUG, and only here: SHL/SHR's undefined rule applied to SAR
        { out with flags := { out.flags with cf := s.oracle.bits s.oracle.cursor } }
  | _ => step i s

/-- ⭐ P1 BATCH 8's PLANTED BUG, EASY HALF: a `rol` that rotates RIGHT.  Any
non-symmetric operand catches it. -/
def wrongRolDirection (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .rot .rol sz dst amt =>
      let cnt : BitVec 8 := match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.rotMasked sz cnt
      let t := Flags.rotReduced .rol sz n
      let a := s.readOperand sz nr dst
      -- the BUG: the other direction
      let res := Flags.rotResult .ror sz a s.flags.cf t
      if n = 0 then (s.writeOperand sz nr dst res).setRip nr
      else
        let (ofU, s) := s.undefBit
        let s := s.setFlags (Flags.rotFlags .rol sz a res n t ofU s.flags)
        (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND IT IS THE MOST NATURAL WAY TO WRITE THIS INSTRUCTION
WRONG.  This model asks "did the data move?" — the REDUCED count — where the SDM
asks "was the count non-zero?" — the MASKED one.  So it skips `rol`'s and
`ror`'s CF write whenever the masked count is a non-zero multiple of the width.

Everywhere else the two counts are both zero or both non-zero and the models are
identical.  `rol_b8` is the one vector in this table where they differ, and
`rotates_reach_a_full_turn` in Tests/Coverage.lean is what keeps such a case
present. -/
def wrongRotCfKeyedOnReducedCount (i : Instr) (s : Cpu) : Cpu :=
  let out := step i s
  match i.op with
  | .rot k sz _ amt =>
      let cnt : BitVec 8 := match amt with
        | .imm8 v => v
        | .cl => (s.getReg .b .rcx).setWidth 8
      let n := Flags.rotMasked sz cnt
      let t := Flags.rotReduced k sz n
      match k with
      | .rol | .ror =>
          -- the BUG: CF left alone when the data did not move, though n ≠ 0
          if n ≠ 0 && t = 0 then { out with flags := { out.flags with cf := s.flags.cf } }
          else out
      | _ => out
  | _ => step i s

/-- ⭐ P1 BATCH 9's PLANTED BUG, EASY HALF: a `bts` that sets the bit ABOVE the
one it tested.  CF is right and the destination is wrong. -/
def wrongBtsOffByOne (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .bit .bts sz dst off =>
      let a := s.readOperand sz nr dst
      let n := (s.readOperand sz nr off).toNat % sz.bits
      let bit := a.getLsbD n
      -- the BUG: n + 1
      let res := Value.trunc sz (a ||| (BitVec.ofNat 64 1 <<< (n + 1)))
      let (pfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (sfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      let s := s.setFlags { s.flags with
        cf := bit, pf := pfU, af := afU, sf := sfU, of := ofU }
      (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND IT IS THE ONE FLAG THE HARNESS CAN STILL SEE.

The bit-test group leaves ZF ALONE (SDM Vol. 2A: "the ZF flag is unaffected")
and leaves OF, SF, AF and PF UNDEFINED.  A model that recomputed ZF from the
result — which is what every other read-modify-write in this model does, so it
is the natural thing to write — differs from the correct one only in ZF.

⚠️ AND THAT IS EXACTLY WHY THIS ARM IS SHARP RATHER THAN LUCKY.  A disagreement
in PF, AF, SF or OF would be classified EXPLAINED, because those flags are in
the undefined set for these forms and the comparator absorbs them by design.
ZF is the only flag of the six whose disagreement can be unexplained here, so
this bug is visible through a very narrow window — and a model that got several
of these flags wrong at once would still be caught only by the ZF one. -/
def wrongBitRecomputesZf (i : Instr) (s : Cpu) : Cpu :=
  let out := step i s
  match i.op with
  | .bit _ sz dst _ =>
      -- the BUG: ZF from the post-state destination, as an ALU op would
      { out with flags := { out.flags with
          zf := (out.readOperand sz (s.rip + BitVec.ofNat 64 i.len) dst) == 0 } }
  | _ => step i s

/-- ⭐⭐ D331's PLANT, AND THE ONE D23 FEARED: the bit-string `m,r` shape run with the
modulo rule of the other shapes — the operand-size word AT the effective address, the
offset taken unsigned and modulo the width.  It is self-consistent and agrees with the
correct rule whenever the offset lies in [0, width), so it is caught only by a vector
whose offset leaves the addressed word, in either direction. -/
def wrongBitStringModulo (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .bit k sz (.mem ea) (.reg r h8) =>
      let dst : Operand := .mem ea
      let a := s.readOperand sz nr dst
      -- the BUG: no displacement, and the offset reduced modulo the operand width
      let n := (s.getReg sz r h8).toNat % sz.bits
      let bit := a.getLsbD n
      let res : Val :=
        match k with
        | .bt  => a
        | .bts => Value.trunc sz (a ||| (BitVec.ofNat 64 1 <<< n))
        | .btr => Value.trunc sz (a &&& ~~~(BitVec.ofNat 64 1 <<< n))
        | .btc => Value.trunc sz (a ^^^ (BitVec.ofNat 64 1 <<< n))
      let (pfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (sfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      let s := s.setFlags { s.flags with
        cf := bit, pf := pfU, af := afU, sf := sfU, of := ofU }
      match k with
      | .bt => s.setRip nr
      | _ => (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 10's PLANTED BUG, EASY HALF: a `movsx` that ZERO-extends — that
is, `movsx` implemented as `movzx`, which is what happens when the two are
written from one template and the extension is the parameter someone forgot to
thread.  Any pre-state whose source has its sign bit set catches it, which is
most of the adversarial list.

The two extensions agree exactly when the source is non-negative, so this arm is
also what says `movx_reaches_a_negative_source` in Tests/Coverage.lean is about
something real: without a negative source in the pre-states, `movsx` and `movzx`
are the same function under test and this bug is invisible. -/
def wrongMovsxZeroExtends (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .movx .sign dsz ssz dst src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let v := s.readOperand ssz nr src
      -- the BUG: zero where the sign belongs
      ((s.setReg dsz dst (Value.zext ssz v)).setRip nr)
  | _ => step i s

/-- ⭐ P1 BATCH 10's SECOND EASY HALF: an `xchg` that COPIES instead of swapping
— it writes the second operand into the first and leaves the second alone.  This
is what a half-written swap looks like, and no other form in this repository
could catch it because no other form writes two destinations.

Surgical in the sense P0's `wrongShiftMask` had to be taught: the first write is
exactly the correct one, at the correct width, so the only difference is the
write that is missing. -/
def wrongXchgCopies (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xchg sz a b =>
      if a.isMem || b.isMem || a.isImm || b.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let vb := s.readOperand sz nr b
        -- the BUG: the second write never happens
        ((s.writeOperand sz nr a vb).setRip nr)
  | _ => step i s

/-- ⭐ THE HARD HALF, AND THE ONE THE NEW PRE-STATE EXISTS FOR.  This model gives
the `99` trio — `cwtd`/`cltd`/`cqto` — ONE write rule: merge the computed value
into the register the way a 16-bit write does.  That is correct for `cwtd`
(whose write really is 16 bits) and correct for `cqto` (where the merge mask is
empty), and WRONG for `cltd`, whose write is 32 bits and therefore CLEARS RDX's
upper half (SDM Vol. 1 §3.4.1.1).

⚠️ It is the same shape as batch 7's SAR bug: one rule read off one sentence and
applied to three mnemonics, right for two of them.  And it is invisible unless
RDX starts with something in its upper half — which it never did before this
batch, in any of the seventy-four pre-states.  `mkPre` now gives RDX the
complement of RAX; deleting that line makes this arm catch ZERO and makes
`pre_states_give_rdx_a_nonzero_upper_half` fail. -/
def wrongCdqMerges (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cext k =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.regs.get .rax
      let merge (sz : Size) (v : Val) : Cpu :=
        -- the BUG: the 16-bit merge rule, applied at every width of the trio
        let old := s.regs.get .rdx
        let nv := (old &&& ~~~sz.mask) ||| Value.trunc sz v
        { s with regs := s.regs.set .rdx nv }
      match k with
      | .cwd => ((merge .w (if Value.msb .w a then Size.mask .w else 0)).setRip nr)
      | .cdq => ((merge .d (if Value.msb .d a then Size.mask .d else 0)).setRip nr)
      | .cqo => ((merge .q (if Value.msb .q a then Size.mask .q else 0)).setRip nr)
      | _ => step i s
  | _ => step i s

/-- ⭐ THE SECOND HARD HALF, AND THE ONE THE `bw` VECTORS EXIST FOR.  This model
applies the destination width to the VALUE and not to the WRITE: it truncates
the extension to `dsz` and then writes all sixty-four bits.

At `.d` that is exactly right, because a 32-bit write zero-extends and this
zero-fills.  At `.q` it is right because the write is the whole register.  At
`.w` it is WRONG, because a 16-bit write PRESERVES what is above it and this
clears it — and `movzbw`/`movsbw` are the only two vectors in the table with a
16-bit destination.  Two rows of thirty-three, and without them a whole rule of
the SDM's three-way write asymmetry goes untested. -/
def wrongMovxFullWidthWrite (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .movx k dsz ssz dst src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let v := s.readOperand ssz nr src
      let e := match k with
        | .zero => Value.zext ssz v
        | .sign => Value.sext ssz v
      -- the BUG: the width bounds the VALUE and not the WRITE
      ({ s with regs := s.regs.set dst (Value.trunc dsz e) }).setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 11's PLANTED BUG, EASY HALF: a `loop` that tests the counter
BEFORE decrementing it rather than after.  This is the reading the mnemonic
invites — "loop while the counter is non-zero" — and it is wrong at exactly two
counter values: 1, which must fall through after decrementing to zero, and 0,
which must branch after wrapping to all-ones.  Everywhere else the two readings
agree, which is why it needs those two values in the pre-state set and gets them
from `adversarial`.

The counter write-back is left CORRECT, so the only difference is the test. -/
def wrongLoopTestsOldCounter (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .loop k addr32 d =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let sz : Size := if addr32 then .d else .q
      let zf := s.flags.zf
      let cnt := s.getReg sz .rcx
      let cnt' := Value.trunc sz (cnt - 1)
      let s := s.setReg sz .rcx cnt'
      -- the BUG: the test reads the counter as it was BEFORE the decrement
      let taken :=
        match k with
        | .loop   => cnt != 0
        | .loope  => cnt != 0 && zf
        | .loopne => cnt != 0 && !zf
      if taken then s.setRipChecked (nr + d) else s.setRip nr
  | _ => step i s

/-- ⭐ THE HARD HALF, AND THE ONE THE CONDITIONAL LOOPS EXIST FOR.  This model
decrements and writes the counter back ONLY when it branches — "if the condition
holds, decrement and jump" — which is how the instruction reads if you take the
branch to be the instruction and the counter to be its bookkeeping.

⚠️ WHAT MAKES IT HARD IS WHICH VECTOR CATCHES IT.  Plain `loop` falls through at
exactly ONE counter value (1), so a table of `loop` alone would rest the whole
bug on whether `adversarial` happens to contain 1.  `loope`/`loopne` fall
through whenever ZF has the wrong polarity — half the pre-states — so the bug is
caught broadly, but only because the conditional predicates are in the table.
⇒ A form's coverage can depend on a SIBLING form's presence rather than on its
own vectors. -/
def wrongLoopNoWritebackOnFallthrough (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .loop k addr32 d =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let sz : Size := if addr32 then .d else .q
      let zf := s.flags.zf
      let cnt := s.getReg sz .rcx
      let cnt' := Value.trunc sz (cnt - 1)
      let taken :=
        match k with
        | .loop   => cnt' != 0
        | .loope  => cnt' != 0 && zf
        | .loopne => cnt' != 0 && !zf
      -- the BUG: the counter is written back only on the taken path
      if taken then (s.setReg sz .rcx cnt').setRipChecked (nr + d) else s.setRip nr
  | _ => step i s

/-- ⭐ THE SECOND HARD HALF, AND THE ONE `loopCounterStates` EXISTS FOR.  This
model writes the counter back at the RIGHT width — 32 bits under `addr32`,
zero-extending — and TESTS the full 64-bit RCX.  Splitting the width across the
read/write and the test is the natural slip when a single `addr32` flag has to
reach three places.

⚠️ It is invisible unless the low 32 bits of RCX are 1 while the upper half is
not zero, which is the ONLY state where `ECX - 1` is zero and `RCX - 1` is not.
Not one of the seventy-four pre-states was such a state; `loopCounterStates` is.
Deleting it makes this arm catch ZERO and makes
`pre_states_reach_ecx_one_over_a_nonzero_upper_half` fail. -/
def wrongLoopAddr32TestsFullWidth (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .loop k addr32 d =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let sz : Size := if addr32 then .d else .q
      let zf := s.flags.zf
      let cnt := s.getReg sz .rcx
      let cnt' := Value.trunc sz (cnt - 1)
      let s' := s.setReg sz .rcx cnt'
      -- the BUG: the TEST always reads the full register, whatever the prefix said
      let test := s.regs.get .rcx - 1
      let taken :=
        match k with
        | .loop   => test != 0
        | .loope  => test != 0 && zf
        | .loopne => test != 0 && !zf
      if taken then s'.setRipChecked (nr + d) else s'.setRip nr
  | _ => step i s

/-- ⭐ P1 BATCH 11's SECOND EASY HALF, AND THE ONE THAT WAS NOT CATCHABLE AT ALL
UNTIL THIS BATCH TOUCHED THE PRE-STATES.  This model implements `cld` as a
no-op — which is what an unwritten case in a five-way `match` amounts to.

⛔ AGAINST THE PRE-STATE SET AS IT STOOD, THIS BUG IS INVISIBLE.  DF was `false`
in all seventy-four states and nothing could write it, so "clear DF" and "do
nothing" are the same function and the comparator — which has diffed `df` since
P0 — would have reported agreement.  `dfStates` is what makes the arm catch;
deleting it makes it catch ZERO and makes `pre_states_set_df` fail. -/
def wrongCldIsNoOp (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .flagop .cld =>
      -- the BUG: the flag is never written
      s.setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ### P1 BATCH 12's four arms -/

/-- ⭐ THE HARD HALF OF THE NOP PAIR: every `nop` advances RIP by ONE.

That is what a model written against the bare `0x90` looks like when the
multi-byte `0F 1F /0` forms arrive — the semantics are genuinely "do nothing", so
the length is the ONLY thing left to get wrong, and a `step` that ignored
`i.len` would be right on the one-byte form and wrong on the other four.  It is
caught only by the multi-byte vectors, which is what says they are not
redundant spellings of `nop`. -/
def wrongNopFixedLength (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .nop _ => s.setRip (s.rip + 1)
  | _ => step i s

/-- The easy half: `ud2` treated as a no-op rather than a fault.  Caught by
`refused` in every state — which is the point of an easy half, and of `ud2`
being in the table at all: a form whose entire content is that it REFUSES is the
only kind of vector that tests the refusal channel itself. -/
def wrongUd2Executes (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .ud2 => s.setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- T0 (D635): INT3 and UD1 executed as no-ops. Caught by `refused`, as `ud2`'s is. ⚠️ The mutants D635 cares about
(INT3 halting at its start, UD1 past itself) are NOT here: `bothRefused` hides every field after a refusal, so the
differential cannot catch them, and their arms are `step_int3`, `step_ud1` and silicon (D635 P4). -/
def wrongT0Executes (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .int3 | .ud1 _ => s.setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- T1 (D636), at ring 0: `popfq` that keeps IF, as ring 3 does. -/
def wrongPopfKeepsIf (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .sysflag .popfq => let t := step i s; { t with sys := { t.sys with if_ := s.sys.if_ } }
  | _ => step i s

/-- T1 (D636): `sti` that does nothing. It is seen only where IF starts at 0. -/
def wrongStiIsNoOp (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .sysflag .sti => s.setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- T1 (D636): `pushfq` that pushes `g` of the image: the three arms leave out bit 1, exchange IOPL's two bits, and exchange SF
with OF, which the shared states cannot see (D651). -/
def wrongImage (g : BitVec 64 → BitVec 64) (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .sysflag .pushfq => (s.push .q (g (rflagsImage s.flags s.sys))).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⭐ T2 (D637): `rdtsc` that merges its two draws into RAX and RDX and keeps bits 63:32. The arm that the whole-register excuse
could not catch. -/
def wrongRdtscKeepsUpper (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .env .rdtsc =>
      let t := step i s
      let keep (r : GPR) : BitVec 64 := (s.regs.get r &&& 0xFFFFFFFF00000000#64) ||| t.regs.get r
      { t with regs := (t.regs.set .rax (keep .rax)).set .rdx (keep .rdx) }
  | _ => step i s

/-- T2 (D637): `cpuid` that leaves RBX alone. -/
def wrongCpuidKeepsRbx (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .env .cpuid => let t := step i s; { t with regs := t.regs.set .rbx (s.regs.get .rbx) }
  | _ => step i s

/-- D653: an IMUL whose overflow test is symmetric about 0, so a product of exactly -2^(w-1) counts as one that does not fit. The truncated
product is -2^(w-1) with CF clear in that case alone. No state before D653 gave that product at any width. -/
def wrongImulSymmetricOverflow (i : Instr) (s : Cpu) : Cpu :=
  let fix (sz : Size) (r : GPR) : Cpu :=
    let t := step i s
    if !t.flags.cf && Value.uval sz (t.regs.get r) == 2 ^ (sz.bits - 1) then { t with flags := { t.flags with cf := true, of := true } } else t
  match i.op with
  | .muldiv .imul sz _ => fix sz .rax
  | .imulr sz dst _ _ => fix sz dst
  | _ => step i s

/-- D653: `movq %r64, %xmm` that leaves the low half. In the shared states XMM0's low half is RCX already. -/
def wrongMovqLeavesLow (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovg true .q x _ =>
      let t := step i s
      t.setXmm x ((t.getXmm x &&& ~~~0xFFFFFFFFFFFFFFFF#128) ||| (s.getXmm x &&& 0xFFFFFFFFFFFFFFFF#128))
  | _ => step i s

/-- D653: a step that reads 32 bits of RIP, so the next instruction, a relative target and an address relative to RIP come from the low half. RIP is
0x400000 before every step but in the second uncoupled state. (A step that cuts the RIP it WRITES was seen before: 38 indirect transfers of the
shared states end above 2^32.) -/
def wrongReadsRipLow32 (i : Instr) (s : Cpu) : Cpu := step i { s with rip := s.rip &&& 0xFFFFFFFF#64 }

/-- D653: SHL and SHR of a byte whose count from CL keeps six bits, so 32 moves everything out where the processor moves nothing. At .d the shared
states tell the two apart (`shll` by an all-ones CL); at .b every count of theirs with bit 5 set moves everything out either way. -/
def wrongByteShiftSixBits (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .shift .shl .b (.reg r) .cl | .shift .shr .b (.reg r) .cl =>
      if s.regs.rcx.toNat % 64 ≥ 32 then (step i s).setReg .b r 0 else step i s
  | _ => step i s

/-- D677: XADD that writes its sum before the source register. The two part only where both operands are the same register, which then keeps the old
value. No vector before D677 had that. -/
def wrongXaddSumFirst (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xadd sz (.reg d false) r => if d == r then (step i s).setReg sz r (s.getReg sz r) else step i s
  | _ => step i s

/-- D677: XADD as it stood before D676: the source register is written first, and the store's address is formed after it. -/
def wrongXaddLoadsFirst (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xadd sz (.mem ea) r =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.readOperand sz nr (.mem ea)
      let b := s.getReg sz r
      let t := (s.setFlags (Flags.add sz a b s.flags)).setReg sz r a
      (t.writeOperand sz nr (.mem ea) (Flags.addResult sz a b)).setRip nr
  | _ => step i s

/-- D677: XCHG as it stood before D676, with the register named first and the memory operand second. -/
def wrongXchgRegisterFirst (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xchg sz (.reg r h) (.mem ea) =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let t := s.setReg sz r (s.readOperand sz nr (.mem ea)) h
      (t.writeOperand sz nr (.mem ea) (s.getReg sz r h)).setRip nr
  | _ => step i s

/-- D678: the canonical rule at `n` bits of linear address, `n` between 2 and 64: bits 63 down to `n - 1` are all equal. `canonical` is `n = 48`. -/
def canonicalAt (n : Nat) (v : BitVec 64) : Bool :=
  (v >>> (n - 1)) == 0 || (~~~v >>> (n - 1)) == 0

/-- D678: an indirect jump, call or return that takes its target for a 57-bit address, the rule of a processor with five-level paging on. No target of
record 66 tells it from `step`. -/
def wrongBranch57 (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let gap (t : BitVec 64) : Bool := !canonical t && canonicalAt 57 t
  match i.op with
  | .jmp (.indirect o) =>
      let t := s.readOperand .q nr o
      if gap t then { s with rip := t } else step i s
  | .call (.indirect o) =>
      let t := s.readOperand .q nr o
      if gap t then { s.push .q nr with rip := t } else step i s
  | .ret =>
      let sp := s.regs.get .rsp
      let t := s.readMem .q sp
      if gap t then { s.setReg .q .rsp (sp + 8) with rip := t } else step i s
  | _ => step i s

/-- D678: a bit string whose byte is checked as a 49-bit address. At 55 bits and more the vectors with a negative offset showed it already. -/
def wrongBitString49 (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bit _ sz (.mem ea) (.reg r h8) =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let ba := bitStringByte s sz ea r h8 nr
      if !canonical ba && canonicalAt 49 ba then s.setRip nr else step i s
  | _ => step i s

/-- D679: SHLD and SHRD at .w that clear bits 63:16 of the destination where the result is undefined. The record named the whole register undefined there. -/
def wrongDshiftClearsUpper (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .dshift _ .w (.reg r _) _ amt =>
      let t := step i s
      let n := Flags.shiftCount .w (match amt with | .imm8 v => v | .cl => (s.getReg .b .rcx).setWidth 8)
      if n > 16 then { t with regs := t.regs.set r (t.regs.get r &&& 0xFFFF) } else t
  | _ => step i s

/-- D681: a packed logical shift of dwords or quadwords that takes the last count in range, 31 or 63, for too large. -/
def wrongPackedLastCount (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vshiftx op w _ c =>
      let n := s.getXmm c
      if op != .sra && w != .w16 && n == BitVec.ofNat 128 (w.bits - 1) then (step i (s.setXmm c 64)).setXmm c n else step i s
  | _ => step i s

/-- D681: a byte shift whose CF is 0 at a count of 7, where the manual still defines it. -/
def wrongByteLastCount (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .shift _ .b _ .cl =>
      let t := step i s
      if s.regs.rcx.toNat % 32 == 7 then { t with flags := { t.flags with cf := false } } else t
  | _ => step i s

/-- D683: a scalar product or quotient in the largest binade comes out infinite, as if the largest exponent were one less. (Where the overflow is real and the round gives the
largest value, OE is set and nothing changes.) -/
def wrongTopBinade (i : Instr) (s : Cpu) : Cpu :=
  let f (sz : Size) (dst : XmmReg) : Cpu :=
    let t := step i s
    let low : BitVec 128 := if sz == .q then 0x7FFFFFFFFFFFFFFF else 0x7FFFFFFF
    let inf : BitVec 128 := if sz == .q then 0x7FF0000000000000 else 0x7F800000
    let top : BitVec 128 := if sz == .q then 0x7FE0000000000000 else 0x7F000000
    let x := t.getXmm dst
    if (x &&& inf) == top && !t.mxcsr.getLsbD 3 then t.setXmm dst ((x &&& ~~~low) ||| inf) else t
  match i.op with
  | .varith .mul sz dst _ => f sz dst
  | .varith .div sz dst _ => f sz dst
  | _ => step i s

/-- D683: an overflow that the round alone makes sets no OE. The exact value is then below the next power of two, so the same operation rounded toward zero has no overflow. -/
def wrongRoundOverflowSilent (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .varith .. =>
      let t := step i s
      if (step i { s with mxcsr := s.mxcsr ||| 0x6000 }).mxcsr.getLsbD 3 then t else { t with mxcsr := t.mxcsr &&& 0xFFFFFFF7 }
  | _ => step i s

/-- D683: a truncating conversion takes 2^31 or 2^63 for an integer in range: the same bits come out, without IE. -/
def wrongTruncFirstOut (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vcvtt2si dbl wide _ src =>
      let v := s.getXmm src
      let hit := if dbl then v.setWidth 64 == (if wide then 0x43E0000000000000#64 else 0x41E0000000000000#64)
        else v.setWidth 32 == (if wide then 0x5F000000#32 else 0x4F000000#32)
      let t := step i s
      if hit then { t with mxcsr := s.mxcsr } else t
  | _ => step i s

/-- `v` with bits `a` and `b` exchanged. -/
def swapBits (a b : Nat) (v : BitVec 64) : BitVec 64 :=
  (v &&& ~~~(1#64 <<< a ||| 1#64 <<< b)) ||| bitAt (v.getLsbD a) b ||| bitAt (v.getLsbD b) a

/-- ⭐⭐⭐ D651 — THE CONDITIONS READ AS THEIR NEIGHBOURS ON THE 91. `jl` never taken and `jge` always, `le` as `e`, `g` as `ne`,
`o` as `s` and `s` as `o`, each with its negation; the other eight are right. No state of `preStates` can tell this model from
`step`, because SF = OF in all of them; `flagStates` can, at the 8 or 16 points where each pair parts. The arm's field is
`rip`, which only the conditional jumps of these move apart. ADOX adds SF in it, which the 91 cannot see either. -/
def wrongCcNeighbours (i : Instr) (s : Cpu) : Cpu :=
  let f := { s.flags with sf := s.flags.of }
  let g := { s.flags with of := s.flags.sf }
  let wrong (c : Cc) : Flags := match c with
    | .s | .ns => f
    | .o | .no | .l | .ge | .le | .g => g
    | _ => s.flags
  match i.op with
  | .jcc c _ | .setcc c _ | .cmov c _ _ _ =>
      let r := step i { s with flags := wrong c }
      { r with flags := s.flags }
  | .adx true .. => step i { s with flags := g }
  | _ => step i s

/-- ⭐⭐ THE HARD HALF OF THE BATCH, AND THE ARM THAT PRICES `frameStates`.

This `retq` jumps to the return address WITHOUT POPPING IT — RSP is left where it
was.  ⛔ Against the seventy-eight pre-states that existed before this batch the
bug is INVISIBLE, and not because the states are weak: the stack window's
background pattern makes the eight bytes at RSP read as `0x3736353433323130`,
which is not canonical, so `retq` REFUSES in every one of them and never reaches
the line the bug is on.  Only the two `frameStates` put a returnable address on
the stack.  Deleting them makes this arm catch ZERO.

It is D27's shape a third time — after a constant FLAG and an unreached
COMBINATION, a constant WINDOW CONTENT — and the first time the batch that would
have been fooled looked for it in advance. -/
def wrongRetNoPop (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .ret =>
      let tgt := s.readMem .q (s.regs.get .rsp)
      if canonical tgt then { s with rip := tgt }   -- the BUG: RSP never moves
      else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")
  | _ => step i s

/-- `leaveq` with its two steps in the wrong order: the pop happens first, from
the OLD RSP, and only then is RSP set from RBP.  This is the single most likely
way to write LEAVE wrongly, because "set RSP to RBP, then POP RBP" reads as two
independent assignments and it is only the ORDER that makes the pop read the
frame rather than the caller's stack. -/
def wrongLeaveWrongOrder (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .leave =>
      let (v, s') := s.popValue .q
      ((s'.setReg .q .rsp (s.regs.get .rbp)).setReg .q .rbp v).setRip
        (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ### P1 BATCH 13 — the flagless shifts and the byte-swapping move

Three arms.  The first is the DEFINING property of `sarx`/`shlx`/`shrx` — they
compute a shift and write no flag — and it is the arm that would be missing if
the batch had been priced as "the shifts again with a different encoding".

⚠️ THE OTHER TWO ARE BOTH ABOUT WIDTH, because that is where `movbe` can be
wrong while looking right: a model that byte-reverses 64 bits and truncates is
CORRECT at `.q`, and a store that writes the wrong number of bytes is invisible
unless the margin around it is watched. -/

/-- `shlx`/`shrx`/`sarx` writing the flags an ordinary shift writes — the exact
bug a model gets by routing the new mnemonics through the old `.shift` case.
"Flags Affected: None" (SDM Vol. 2A, SARX/SHLX/SHRX). -/
def wrongShiftxWritesFlags (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .shiftx k sz dst src cnt =>
      match sz with
      | .d | .q =>
          let n := Flags.shiftCount sz ((s.getReg .b cnt).setWidth 8)
          let a := s.readOperand sz (s.rip + BitVec.ofNat 64 i.len) src
          let res : Val :=
            match k with
            | .shl => Value.trunc sz (a <<< n)
            | .shr => (Value.trunc sz a) >>> n
            | .sar => Value.sar sz a n
          if n = 0 then (s.setReg sz dst res).setRip (s.rip + BitVec.ofNat 64 i.len)
          else
            let (cfU, s) := s.undefBit
            let (ofU, s) := s.undefBit
            let (afU, s) := s.undefBit
            let s := s.setFlags (Flags.shiftFlags k sz a res n cfU ofU afU s.flags)
            (s.setReg sz dst res).setRip (s.rip + BitVec.ofNat 64 i.len)
      | _ => step i s
  | _ => step i s

/-- ⭐ `movbe` REVERSING AT 64 BITS AND TRUNCATING AFTERWARDS — the model that is
RIGHT AT `.q` and wrong at `.w` and `.d`.  It is the most likely wrong `movbe`
because `Value.bswap` reads as a whole-register operation and the width looks
like a detail of the write rather than of the reversal. -/
def wrongMovbeFullWidth (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .movbe sz dst src =>
      if !(dst.isMem != src.isMem) || dst.isImm || src.isImm then step i s
      else match sz with
      | .w | .d | .q =>
          let nr := s.rip + BitVec.ofNat 64 i.len
          let a := s.readOperand sz nr src
          (s.writeOperand sz nr dst (Value.byteRev 8 a)).setRip nr
      | .b => step i s
  | _ => step i s

/-- `movbe` moving the bytes without reversing them — a byte-swapping move that
forgot the swap, i.e. an ordinary `mov`.  Invisible on a palindrome and loud
everywhere else, which is what the sweeping data window provides. -/
def wrongMovbeNoReversal (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .movbe sz dst src =>
      if !(dst.isMem != src.isMem) || dst.isImm || src.isImm then step i s
      else match sz with
      | .w | .d | .q =>
          let nr := s.rip + BitVec.ofNat 64 i.len
          (s.writeOperand sz nr dst (s.readOperand sz nr src)).setRip nr
      | .b => step i s
  | _ => step i s

/-! ### P1 BATCH 14 — the bit-counting group

⭐ THE ZERO SOURCE HAS AN ARM SINCE D346: `wrongBitScanZeroUpper`.  Until D346 the
destination was undefined there, so a model that wrote another value was not
WRONG: `classify` files such a disagreement as `undefined-region`, `driveWrong`
excludes that class from its hits by design, and an arm could only ever have
reported a pass.  Now `bsf` and `bsr` write no register at a zero source, a model
that writes one is wrong, and `Tests/Nonvacuity.lean` says so by theorem
(`bsf_dest_unmodified_at_zero_source` and its three neighbours). -/

/-- BSF AND BSR CLEARING BITS 63:32 OF THE DESTINATION AT A ZERO SOURCE, in the
32-bit form alone: the one other rule that the manual names (SDM Vol. 2A, BSF,
footnote 1, "some older processors").  A 32-bit write clears the upper half, so
this is also what a model gets that writes the old value back instead of writing
nothing. -/
def wrongBitScanZeroUpper (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bitcnt k .d dst src =>
      let t := step i s
      if (k == .bsf || k == .bsr) && Value.isZero .d (s.readOperand .d (s.rip + BitVec.ofNat 64 i.len) src)
      then t.setReg .d dst (t.getReg .d dst)
      else t
  | _ => step i s

/-- ⭐⭐ BSR REPORTING THE COUNT OF LEADING ZEROS INSTEAD OF THE INDEX OF THE
TOP SET BIT — the confusion the encoding invites, because `lzcnt` IS `bsr` with
an F3 prefix and a CPU without the feature runs one as the other.  The two sum
to the width minus one, so they agree only where that sum is symmetric and
differ on almost every source; batch 13's ACL2 probe measured the witness
(`0x123456789ABCDEF0`: `lzcnt` 3, `bsr` 60). -/
def wrongBsrIsLzcnt (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bitcnt .bsr sz dst src =>
      if !(bitcntEncodable .bsr sz) then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr src
        let (cfU, s) := s.undefBit
        let (pfU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let (sfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let s := s.setFlags (Flags.bitScan sz a cfU pfU afU sfU ofU s.flags)
        if Value.isZero sz a then
          -- D346: the model's own zero-source rule (the destination unmodified), so the
          -- plant differs from `step` in the branch below and nowhere else
          s.setRip nr
        else
          -- the BUG, and only here
          (s.setReg sz dst (BitVec.ofNat 64 (Value.clz sz a))).setRip nr
  | _ => step i s

/-- ⭐ LZCNT SETTING ZF FROM THE SOURCE — `bsf`/`bsr`'s rule, applied to the
instruction one prefix byte away.  "ZF ← (DEST = 0)" and "ZF ← (SRC = 0)" have
the same answer for every source EXCEPT those whose top bit is set, where the
count is zero and the source is not.  `adversarial` is full of them. -/
def wrongLzcntZfFromSource (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bitcnt .lzcnt sz dst src =>
      if !(bitcntEncodable .lzcnt sz) then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr src
        let res : Val := BitVec.ofNat 64 (Value.clz sz a)
        let (pfU, s) := s.undefBit
        let (afU, s) := s.undefBit
        let (sfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        ((s.setFlags { Flags.bitCount sz a res pfU afU sfU ofU s.flags with
            zf := Value.isZero sz a }).setReg sz dst res).setRip nr
  | _ => step i s

/-- BLSI's CF the usual way up — set when the source IS zero.  The SDM has it
the other way (`IF SRC = 0 THEN CF ← 0 ELSE CF ← 1`), which makes `blsi` the one
instruction in this batch whose CF disagrees with `lzcnt`/`tzcnt`'s on every
state rather than on some of them. -/
def wrongBlsiCfSense (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bitcnt .blsi sz dst src =>
      if !(bitcntEncodable .blsi sz) then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr src
        let res := Value.blsi sz a
        let (pfU, s) := s.undefBit
        let (afU, s) := s.undefBit
        ((s.setFlags { Flags.blsi sz a res pfU afU s.flags with
            zf := Value.isZero sz res, cf := Value.isZero sz a }).setReg sz dst res).setRip nr
  | _ => step i s

/-- ⚠️ POPCNT COUNTING THE WHOLE REGISTER RATHER THAN THE OPERAND.  Correct at
`.q` and wrong at `.w` and `.d` whenever the bits above the operand are set —
the same shape as `wrongMovbeFullWidth` in batch 13, and the reason the narrow
widths are in the vector table at all. -/
def wrongPopcntFullWidthSource (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .bitcnt .popcnt sz dst src =>
      if !(bitcntEncodable .popcnt sz) then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr src
        let full := match src with
          | .reg r _ => s.regs.get r
          | _ => s.readOperand .q nr src
        let res : Val := BitVec.ofNat 64 (Value.popCount .q full)
        ((s.setFlags (Flags.popcnt sz a s.flags)).setReg sz dst res).setRip nr
  | _ => step i s

/-! ## Main -/

def writeLines (path : String) (ls : List String) : IO Unit :=
  IO.FS.writeFile path (String.intercalate "\n" ls ++ "\n")

def readLines (path : String) : IO (List String) := do
  let s ← IO.FS.readFile path
  return (s.splitOn "\n").filter (fun l => !l.trimAscii.toString.isEmpty)

/-! ### ⭐⭐ P1 BATCH 14 — THE `undefined` COLUMN, GATED AT LAST

⛔ UNTIL THIS BATCH THE COLUMN WAS CHECKED ONLY AGAINST THE TIER.
`frame_tier_iff_undefined_bits` says a row is `T-frame` exactly when its
`undefined` list is non-empty — so a row naming the WRONG flags, or four of the
five it should, read exactly like a correct one.  It is the published statement
of where this model declines to commit, it is what a reader checks a proof's
strength against, and nothing compared it to the model.

⇒ **A COLUMN NO GATE READS IS WRONG WHEREVER NOBODY LOOKED.**  This is the same
defect as D15 (a shapes column asserting coverage nothing checked) in the column
next to it, found while adding the first row whose undefined region is not a
flag.

⚠️ THE COMPARISON IS ON TOKENS, NOT ON THE STRINGS.  Existing rows write real
conditions — `CF (count ≥ width)`, `OF (count > 1)` — and those conditions are
worth keeping in the published table.  So the gate extracts the flag NAMES a row
mentions and compares that SET against the set the model actually draws, over
every emitted case.  It does not police the prose; it polices the claim inside
it.  Until D654 a row could still carry a wrong CONDITION; `columnConditionFails`
below asks that now. -/

/-- The flag (and `DEST`) tokens a coverage row's `undefined` column mentions. -/
def undefinedColumnTokens (r : Row) : List String :=
  ["CF", "PF", "AF", "ZF", "SF", "OF", "DEST"].filter
    (fun t => r.undefined.any (fun e => (e.splitOn t).length > 1))

/-- The tokens the MODEL actually draws, per mnemonic, over every vector and
pre-state.  A register in the undefined set is reported as `DEST`: the only
register any form declares undefined is its own destination, which
`X86.undefinedLeaked` enforces case by case. -/
def measuredUndefinedTokens (n : Nat) : List (String × List String) := Id.run do
  let mut acc : List (String × List String) := []
  for v in vectors do
    for pre in statesFor v preStateSeed n do
      let fs := (undefinedFlags v.instr pre).map String.toUpper
      let rs := if (undefinedRegs v.instr pre).isEmpty then [] else ["DEST"]
      let cur := (acc.lookup v.mnemonic).getD []
      acc := acc.filter (fun kv => kv.1 != v.mnemonic)
             ++ [(v.mnemonic, (cur ++ fs ++ rs).eraseDups)]
  return acc

/-- ⭐ D654 (row 386): an entry of the `undefined` column as its token, whether it is conditioned on the count, and the masked counts `n` at width
`w` that it names. A note in brackets that is not about the count holds in every case. `none`: a count condition that this reader does not know. -/
def undefEntry (e : String) : Option (String × Bool × (Nat → Nat → Bool)) :=
  match e.splitOn " (" with
  | [] => none
  | [tok] => some (tok, false, fun _ _ => true)
  | tok :: rest =>
    match ((" (".intercalate rest).splitOn ")").headD "" |>.splitOn " " with
    | ["count", op, k] =>
        let rel : Option (Nat → Nat → Bool) := match op with
          | "≠" => some (fun a b => a != b)
          | ">" => some (fun a b => decide (a > b))
          | "≥" => some (fun a b => decide (a ≥ b))
          | _ => none
        rel.bind fun r =>
          if k == "width" || k == "size" then some (tok, true, r) else k.toNat?.map fun m => (tok, true, fun n _ => r n m)
    | "count" :: _ => none
    | _ => some (tok, false, fun _ _ => true)

/-- D654: the masked count and the width of a form that counts. -/
def countOf (i : Instr) (s : Cpu) : Option (Nat × Nat) :=
  let c (a : ShiftAmt) : BitVec 8 := match a with | .imm8 v => v | .cl => (s.regs.get .rcx).setWidth 8
  match i.op with
  | .shift _ sz _ a | .dshift _ sz _ _ a => some (Flags.shiftCount sz (c a), sz.bits)
  | .rot _ sz _ a => some (Flags.rotMasked sz (c a), sz.bits)
  | _ => none

/-- D654: the register form of a counting mnemonic at one width and count, for the sweep; `none` where there is no such form. -/
def countForm (mn : String) (sz : Size) (n : Nat) : Option Instr :=
  let a : ShiftAmt := .imm8 (BitVec.ofNat 8 n)
  let op : Option Op := match mn with
    | "shl" => some (.shift .shl sz (.reg .rax) a) | "shr" => some (.shift .shr sz (.reg .rax) a) | "sar" => some (.shift .sar sz (.reg .rax) a)
    | "rol" => some (.rot .rol sz (.reg .rax) a) | "ror" => some (.rot .ror sz (.reg .rax) a)
    | "rcl" => some (.rot .rcl sz (.reg .rax) a) | "rcr" => some (.rot .rcr sz (.reg .rax) a)
    | "shld" => if sz == .b then none else some (.dshift .shld sz (.reg .rax) .rdx a)
    | "shrd" => if sz == .b then none else some (.dshift .shrd sz (.reg .rax) .rdx a)
    | _ => none
  op.map fun o => ⟨o, 1⟩

/-- D654: the tokens that `stepFn` draws in one case, and `none` where it stops: a stop draws nothing whatever the row says. -/
def drawnTokens (stepFn : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) : Option (List String) :=
  let a := stepFn i { s with oracle := zeroOracle }
  let b := stepFn i { s with oracle := onesOracle }
  if a.stopped then none else
  some ((flagFields.filterMap fun r => if r.get a.flags == r.get b.flags then none else some r.name.toUpper)
    ++ (if GPR.all.any fun r => a.regs.get r != b.regs.get r then ["DEST"] else []))

/-- ⭐ D654 (row 386): where the CONDITIONS of the column are wrong. Every case of `vs` is asked, and then every masked count at every width for each row that
has a condition on it: the vectors alone never hold a count of 8 at .b before D653, or of 16 at .w by CL, where `≥ width` and `> width` part. -/
def columnConditionFails (stepFn : Instr → Cpu → Cpu) (rows : List Row) (vs : List Vec) (n : Nat) : Array String := Id.run do
  let mut out := #[]
  let mut known : List (String × List (String × Bool × (Nat → Nat → Bool))) := []
  for r in rows do
    if r.undefined.isEmpty then continue
    for e in r.undefined do
      if (undefEntry e).isNone then out := out.push s!"{r.mnemonic}: cannot read the condition in {e}"
    known := (r.mnemonic, r.undefined.filterMap undefEntry) :: known
  let ask (es : List (String × Bool × (Nat → Nat → Bool))) (i : Instr) (s : Cpu) : Option String :=
    (drawnTokens stepFn i s).bind fun got =>
      let want := es.filterMap fun (t, _, f) => match countOf i s with
        | some (c, w) => if f c w then some t else none
        | none => some t
      if want.all got.contains && got.all want.contains then none
      else some s!"count {repr (countOf i s)}: the column says {want}, the step draws {got}"
  for v in vs do
    let some es := known.lookup v.mnemonic | continue
    for s in statesFor v preStateSeed n do
      if let some m := ask es v.instr s then out := out.push s!"{v.id}, {m}"
  for (mn, es) in known do
    if !es.any (·.2.1) then continue
    let mut asked := 0
    for sz in [Size.b, .w, .d, .q] do
      for c in List.range (if sz == .q then 64 else 32) do
        let some i := countForm mn sz c | continue
        asked := asked + 1
        if let some m := ask es i (mkPre 0x0123456789ABCDEF 0 0) then out := out.push s!"{mn}, {m}"
    if asked == 0 then out := out.push s!"{mn}: a condition on the count, and no form to sweep"
  return out

/-- D654: a step that draws OF at a masked count of 1 too, where the manual defines it. The tokens alone cannot see it. -/
def stepDrawsOfAtOne (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match countOf i s with
  | some (1, _) => if t.stopped then t else let (b, t) := t.undefBit; { t with flags := { t.flags with of := b } }
  | _ => t

/-- ⭐ AND IT IS CHECKED IN BOTH DIRECTIONS.  A row naming a flag the model never
draws OVER-claims — it advertises a weaker model than the one shipped.  A row
missing a flag the model does draw UNDER-claims, which is worse: a reader takes
a bit for committed that the oracle chooses. -/
def checkUndefinedColumn (n : Nat) : IO Bool := do
  let measured := measuredUndefinedTokens n
  let mut ok := true
  for r in tableP0 do
    let claimed := undefinedColumnTokens r
    let got := (measured.lookup r.mnemonic).getD []
    let over := claimed.filter (fun t => !got.contains t)
    let under := got.filter (fun t => !claimed.contains t)
    if !over.isEmpty || !under.isEmpty then
      ok := false
      IO.println s!"  ⛔ {r.mnemonic}: column says {claimed}, model draws {got} \
(over-claims {over}, under-claims {under})"
  if ok then
    IO.println s!"  ✔ undefined column: all {tableP0.length} rows match what the model draws"
  -- ⭐ D654 (row 386): and the conditions, case by case and over every count; then its two red arms, by the sweep alone
  let fails := columnConditionFails step tableP0 vectors n
  for m in fails.toList.take 10 do IO.println s!"  ⛔ undefined column, a condition: {m}"
  if fails.isEmpty then IO.println "  ✔ undefined column: every condition on a count holds in every case and at every masked count"
  let mutant := (columnConditionFails stepDrawsOfAtOne tableP0 [] n).size
  let old := tableP0.map fun r => { r with undefined := r.undefined.map fun e => if e == "OF (count > 1)" then "OF (count ≠ 1)" else e }
  let plant := (columnConditionFails step old [] n).size
  -- nine mnemonics, seven of them at four widths and two at three: one count each
  let redOk := mutant == 34 && plant == 34
  IO.println s!"  {if redOk then "✔" else "⛔"} undefined column, red arms: a step that draws OF at count 1 fails at {mutant} of 34, \
the old condition `count ≠ 1` at {plant} of 34 (count 0)"
  return ok && fails.isEmpty && redOk

/-- ⭐ D226's PLANT, and the wrong model the leak check is driven against:
`step` with ONE defect — when the first bit a step draws is set, it draws one
more.  Every field it writes is `step`'s, so the oracle cursor is the only place
it differs, and only under an oracle whose drawn bit is 1: a draw count that
depends on a drawn bit, which is what the draw rule forbids.
`driveWrong` cannot reach it — it compares rendered post-states, and no record
renders the cursor. -/
def wrongDrawCountReadsDrawnBit (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  if s.oracle.cursor < t.oracle.cursor && s.oracle.bits s.oracle.cursor then
    { t with oracle := { t.oracle with cursor := t.oracle.cursor + 1 } }
  else t

/-- Over the same cases as `emitAll step n`: how many there are, how many draw
at least one bit, and on how many the leak check fires against the plant.  The
expectation is EXACT — fires = draws — because the plant differs from `step`
only on a drawing case, and `step` itself leaks nowhere (checked beside it). -/
def cursorPlantCounts (n : Nat) : Nat × Nat × Nat := Id.run do
  let mut cases := 0
  let mut draws := 0
  let mut fires := 0
  -- ⭐ V3 (D341): `allVectors`, the same population `emitAll` walks, so the count is comparable.
  for v in allVectors do
    for pre in statesFor v preStateSeed n do
      cases := cases + 1
      if (step v.instr { pre with oracle := zeroOracle }).oracle.cursor != 0 then
        draws := draws + 1
      if undefinedLeakedBy wrongDrawCountReadsDrawnBit v.instr pre windows then
        fires := fires + 1
  return (cases, draws, fires)

/-! ### ⭐ D729 (row 480): two runs are not every oracle

The leak check runs a step under all-zero and all-one. A step that writes a register when two drawn bits DIFFER is silent there. Here bit `n` of the
oracle is bit `k` of the number `n`, or its complement: two different numbers under 128 differ in one of seven bits, so any two drawn bits take the values
0 1 and 1 0 as well. What it does not ask: three drawn bits together. -/

/-- The oracles for the first `c` drawn bits. -/
def pairOracles (c : Nat) : List Oracle :=
  ((List.range 7).filter (fun k => 2 ^ k < c)).flatMap fun k => [{ bits := fun n => n.testBit k }, { bits := fun n => !n.testBit k }]

/-- `stepFn` as the leak check asks it, but the run under all-one is made under `o`. A declared part may hold any bits there, so it is given those of the run
under all-one; everything else is the run's own. So the ONE check in `X86/Serialize.lean` judges it, field for field. -/
def underOracle (o : Oracle) (stepFn : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) : Cpu :=
  if s.oracle.bits 0 then
    let t := stepFn i { s with oracle := o }
    let u := stepFn i { s with oracle := onesOracle }
    { t with regs := (declaredUndefParts i s).foldl (fun g (r, n) => g.set r ((g.get r &&& ~~~(lowOnes n)) ||| (u.regs.get r &&& lowOnes n))) t.regs }
  else stepFn i s

/-- Does a pair of drawn bits reach what the instruction does not declare, or a flag that the two opposite runs leave alone? -/
def pairLeaks (stepFn : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) (c : Nat) : Bool :=
  let a := stepFn i { s with oracle := zeroOracle }
  let u := stepFn i { s with oracle := onesOracle }
  (pairOracles c).any fun o =>
    undefinedLeakedBy (underOracle o stepFn) i s windows
      || (let t := stepFn i { s with oracle := o }
          flagFields.any fun r => r.get a.flags == r.get u.flags && r.get t.flags != r.get a.flags)

/-- The plants: `step`, and K7 (or a flag) written when the first and the last bit it drew DIFFER. -/
def wrongReadsAPair (w : Cpu → Cpu) (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  if s.oracle.cursor + 1 < t.oracle.cursor && s.oracle.bits s.oracle.cursor != s.oracle.bits (t.oracle.cursor - 1) then w t else t

/-- Over the cases of `emitAll step n`: how many draw two bits or more, the most that one draws, how many leak through a pair, on how many the check of two
runs sees the K7 plant (none is wanted), and on how many the pairs see it and the flag plant (all are). The flag is one that the case does not leave undefined. -/
def pairCounts (n : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut pairs := 0; let mut most := 0; let mut leaks := 0; let mut old := 0; let mut k7 := 0; let mut fl := 0; let mut flAsked := 0
  let k7Plant := wrongReadsAPair fun t => { t with kmask := { t.kmask with k7 := t.kmask.k7 ^^^ 1 } }
  let dfPlant := wrongReadsAPair fun t => { t with flags := { t.flags with df := !t.flags.df } }
  for v in allVectors do
    for pre in statesFor v preStateSeed n do
      let c := (step v.instr { pre with oracle := zeroOracle }).oracle.cursor
      if c < 2 then continue
      pairs := pairs + 1; most := max most c
      if pairLeaks step v.instr pre c then leaks := leaks + 1
      if undefinedLeakedBy k7Plant v.instr pre windows then old := old + 1
      if pairLeaks k7Plant v.instr pre c then k7 := k7 + 1
      flAsked := flAsked + 1
      if pairLeaks dfPlant v.instr pre c then fl := fl + 1
  return (pairs, most, leaks, old, k7, fl, flAsked)

/-- Run one wrong model against the correct one and REQUIRE a catch. -/
def driveWrong (name : String) (wrong : Instr → Cpu → Cpu) (expectField : String) :
    IO Bool := do
  let good := parseRecords (emitAll step 4)
  let bad := parseRecords (emitAll wrong 4)
  let r := compareRecs [] good bad
  -- ⭐ D33: THE FILTER USED TO READ `d.cls == "spec"`, AND THAT MADE ONE CHANNEL
  -- OF THE COMPARATOR UNTESTABLE BY CONSTRUCTION.  `classify` gives a
  -- disagreement in `refused` the class **"refusal"**, not "spec" — so an arm
  -- whose bug shows in the refusal channel could never register a hit, however
  -- loudly the comparator caught it.  `ud2` is the first form whose whole
  -- content is that it refuses, and its arm is what walked into it: the
  -- comparator found all seventy-six disagreements and the SELFTEST reported
  -- "fires on the wrong thing".
  --
  -- ⛔ The gap survived because nothing had asked.  Thirty arms, none of them on
  -- `refused` — the same shape as DF (D27), one level up: not a constant in the
  -- STATE this time but an unexercised branch in the INSTRUMENT.  `bothRefused`
  -- was written for this channel and the selftest could not plant a bug in it.
  --
  -- What is excluded is exact rather than convenient: `undefined-region` is an
  -- EXPLAINED disagreement and must never count as catching a bug, and
  -- `harness` means a field went missing from a record, which is an instrument
  -- failure rather than a caught model bug.  Everything else — `spec` and
  -- `refusal` — is the comparator doing its job.
  let hits := r.details.filter
    (fun d => d.field == expectField && d.cls != "undefined-region" && d.cls != "harness")
  -- ⭐ FLUSHED AFTER EVERY ARM, and the reason is a three-hour silence.
  --
  -- This binary's stdout is BLOCK-BUFFERED when it is not a tty, so the full
  -- 73-arm selftest — 3 h 44 m at the P1 seal — wrote NOTHING until it exited.
  -- A watcher could see the process was alive (CPU advancing) but not where it
  -- was, so a stuck run and a slow one looked identical from outside, which is
  -- the defect bench reported on the fleet bus at 13:41 (*"a watch built on
  -- END-OF-UNIT events cannot tell a long unit from a dead one"*) arriving in
  -- this repository's own longest-running gate.
  -- ⇒ 🔑 LIVENESS IS NOT PROGRESS.  One flush per arm turns a three-hour
  -- silence into 73 events, and costs one syscall against ~161 seconds of work.
  let say (msg : String) : IO Unit := do
    IO.println msg
    (← IO.getStdout).flush
  if r.unexplained == 0 then
    say s!"  ⛔ {name}: comparator reported ZERO unexplained disagreements against a \
KNOWN-WRONG model. The comparator does not work."
    return false
  else if hits.isEmpty then
    say s!"  ⛔ {name}: {r.unexplained} unexplained disagreements, but NONE in the \
field the bug is in ({expectField}). The comparator fires on the wrong thing."
    return false
  else
    say s!"  ✔ {name}: caught — {hits.length} disagreement(s) in `{expectField}` \
(total unexplained {r.unexplained}, explained {r.explained})"
    return true

/-! ### P1 BATCH 15 — the string group's planted defects

Each of these is a mistake the group actually invites, and each is written so it
is RIGHT somewhere: an arm that is wrong on every case would be caught by any
vector and says nothing about the sweep. -/

/-- ⭐ DF IGNORED — the pointer always advances forward.  ⚠️ THIS IS CORRECT ON
78 OF THE 80 PRE-STATES: only `dfStates` sets DF, so this arm is a direct
measurement of whether batch 11's two DF states are still doing work.  Before
those states existed, this defect was invisible. -/
def wrongStringNoDF (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .strop k sz =>
      let d : BitVec 64 := BitVec.ofNat 64 sz.bytes   -- DF never consulted
      let nr := s.rip + BitVec.ofNat 64 i.len
      let si := s.regs.get .rsi
      let di := s.regs.get .rdi
      match k with
      | .movs =>
          let v := s.readMem sz si
          let s := s.writeMem sz di v
          (((s.setReg .q .rsi (si + d)).setReg .q .rdi (di + d))).setRip nr
      | .stos => ((s.writeMem sz di (s.getReg sz .rax)).setReg .q .rdi (di + d)).setRip nr
      | .lods => ((s.setReg sz .rax (s.readMem sz si)).setReg .q .rsi (si + d)).setRip nr
      | .cmps =>
          let s := s.setFlags (Flags.sub sz (s.readMem sz si) (s.readMem sz di) s.flags)
          (((s.setReg .q .rsi (si + d)).setReg .q .rdi (di + d))).setRip nr
      | .scas =>
          let s := s.setFlags (Flags.sub sz (s.getReg sz .rax) (s.readMem sz di) s.flags)
          (s.setReg .q .rdi (di + d)).setRip nr
  | _ => step i s

/-- ⭐ THE POINTER UPDATE ROUTED THROUGH THE OPERAND-WIDTH RULE.  `setReg sz`
instead of `setReg .q`, which is the natural mistake because every OTHER write
in this model goes through the width rule.  ⚠️ It is RIGHT at `.q` (a 64-bit
write) and RIGHT at `.d` (a 32-bit write zero-extends, and the pointers here are
below 2^32), and WRONG only at `.b` and `.w`, the two widths where `setReg`
MERGES — so it is caught by a quarter of the group's vectors and by no other. -/
def wrongStringPointerWidth (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .strop k sz =>
      let step' : BitVec 64 := BitVec.ofNat 64 sz.bytes
      let d : BitVec 64 := if s.flags.df then 0 - step' else step'
      let nr := s.rip + BitVec.ofNat 64 i.len
      let si := s.regs.get .rsi
      let di := s.regs.get .rdi
      match k with
      | .movs =>
          let v := s.readMem sz si
          let s := s.writeMem sz di v
          (((s.setReg sz .rsi (si + d)).setReg sz .rdi (di + d))).setRip nr
      | .stos => ((s.writeMem sz di (s.getReg sz .rax)).setReg sz .rdi (di + d)).setRip nr
      | .lods => ((s.setReg sz .rax (s.readMem sz si)).setReg sz .rsi (si + d)).setRip nr
      | .cmps =>
          let s := s.setFlags (Flags.sub sz (s.readMem sz si) (s.readMem sz di) s.flags)
          (((s.setReg sz .rsi (si + d)).setReg sz .rdi (di + d))).setRip nr
      | .scas =>
          let s := s.setFlags (Flags.sub sz (s.getReg sz .rax) (s.readMem sz di) s.flags)
          (s.setReg sz .rdi (di + d)).setRip nr
  | _ => step i s

/-- ⭐ THE COPY HAPPENS AT THE ALREADY-ADVANCED POINTERS.  ⚠️ Its REGISTER
results are identical to the correct model's — the pointers end in the same
place — so this arm can only ever be caught in the MEMORY window, which is why
it names one.  It is the arm that says the widened window is load-bearing: with
DF set it writes eight bytes BELOW `rdi`, at 0x2008, and before batch 15 that
address was still inside the old window but the SOURCE it reads with DF clear
(0x1ff0) and the address it writes forward (0x2018) were not both watched. -/
def wrongMovsPreIncrement (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .strop .movs sz =>
      let step' : BitVec 64 := BitVec.ofNat 64 sz.bytes
      let d : BitVec 64 := if s.flags.df then 0 - step' else step'
      let nr := s.rip + BitVec.ofNat 64 i.len
      let si := (s.regs.get .rsi) + d
      let di := (s.regs.get .rdi) + d
      let v := s.readMem sz si
      let s := s.writeMem sz di v
      (((s.setReg .q .rsi si).setReg .q .rdi di)).setRip nr
  | _ => step i s

/-- ⭐⭐ THE OPERAND-ORDER TRAP, WRITTEN OUT.  `[rdi] − [rsi]`, which is exactly
what AT&T prints (`cmpsq %es:(%rdi), (%rsi)`) and exactly the reverse of what
the instruction computes.  ⚠️ It agrees with the correct model whenever the two
operands are EQUAL, and this batch's pre-states make that reachable on purpose,
so the arm is not vacuously distinguished either. -/
def wrongCmpsOperandOrder (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .strop .cmps sz =>
      let step' : BitVec 64 := BitVec.ofNat 64 sz.bytes
      let d : BitVec 64 := if s.flags.df then 0 - step' else step'
      let nr := s.rip + BitVec.ofNat 64 i.len
      let si := s.regs.get .rsi
      let di := s.regs.get .rdi
      let s := s.setFlags (Flags.sub sz (s.readMem sz di) (s.readMem sz si) s.flags)
      (((s.setReg .q .rsi (si + d)).setReg .q .rdi (di + d))).setRip nr
  | _ => step i s

/-- ⭐ THE POINTER SWAP.  `scas` reads `[rsi]`, not `[rdi]` — the confusion the
whole group invites, since three of the five use RSI and two use RDI and the
names differ by one letter.  ⚠️ It still advances RDI correctly, so only the
FLAGS give it away. -/
def wrongScasUsesRsi (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .strop .scas sz =>
      let step' : BitVec 64 := BitVec.ofNat 64 sz.bytes
      let d : BitVec 64 := if s.flags.df then 0 - step' else step'
      let nr := s.rip + BitVec.ofNat 64 i.len
      let di := s.regs.get .rdi
      let s := s.setFlags
        (Flags.sub sz (s.getReg sz .rax) (s.readMem sz (s.regs.get .rsi)) s.flags)
      (s.setReg .q .rdi (di + d)).setRip nr
  | _ => step i s

/-- ⭐ `lods` MERGING AT 32 BITS.  The accumulator write is the one place in the
group where the ordinary width rule is WANTED, and this arm bypasses it in the
direction that looks harmless: it preserves RAX's upper half at `.d` instead of
clearing it (SDM Vol. 1 §3.4.1.1).  ⚠️ Correct at `.b`, `.w` and `.q`; wrong at
`.d` alone, and only when RAX's upper half is non-zero — which `adversarial`
supplies. -/
def wrongLodsNoZeroExtend (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .strop .lods sz =>
      let step' : BitVec 64 := BitVec.ofNat 64 sz.bytes
      let d : BitVec 64 := if s.flags.df then 0 - step' else step'
      let nr := s.rip + BitVec.ofNat 64 i.len
      let si := s.regs.get .rsi
      let v := s.readMem sz si
      let old := s.regs.get .rax
      let merged : Val := match sz with
        | .d => (old &&& 0xFFFFFFFF00000000) ||| (Value.trunc .d v)
        | _  => Value.writeView sz old v
      let s := s.setReg .q .rax merged
      (s.setReg .q .rsi (si + d)).setRip nr
  | _ => step i s

/-- ⭐⭐ P1 BATCH 16'S CENTRAL ARM: THE MODEL A CAREFUL READER WOULD WRITE.
Decrement RCX, notice it has reached zero, fall through — which is the SDM's
loop read as a single step, and it is wrong about x86isa.  ⚠️ IT IS RIGHT
EVERYWHERE EXCEPT RCX = 1: at RCX = 0 no iteration happens in either model, and
at RCX ≥ 2 the count does not reach zero.  One value of one register separates
it from the truth, `adversarial` contains that value, and the arm is caught. -/
def wrongRepAdvanceOnCountZero (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .repstrop r k sz =>
      if !repApplies r k then s.halt (.unimplemented "declined") else
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cx := s.regs.get .rcx
      if cx == 0 then s.setRip nr
      else
        let s' := (stringIter k sz s).setReg .q .rcx (cx - 1)
        -- the extra disjunct is the whole defect
        s'.setRip (if r.terminates s'.flags.zf || cx - 1 == 0 then nr else s.rip)
  | _ => step i s

/-- The count consulted AFTER its own decrement, so a repeat with RCX = 1 does
nothing at all.  ⚠️ Distinct from the arm above: that one performs the right
work and stops too early, this one performs no work at RCX = 1. -/
def wrongRepDecrementFirst (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .repstrop r k sz =>
      if !repApplies r k then s.halt (.unimplemented "declined") else
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cx := s.regs.get .rcx - 1
      if s.regs.get .rcx == 0 then s.setRip nr
      else if cx == 0 then (s.setReg .q .rcx cx).setRip nr
      else
        let s' := (stringIter k sz s).setReg .q .rcx cx
        s'.setRip (if r.terminates s'.flags.zf then nr else s.rip)
  | _ => step i s

/-- The count decremented through the OPERAND-width rule, exactly as batch 15's
POINTERS were in `wrongStringPointerWidth`.  ⚠️ The same defect in the one
register batch 15 did not write — and the same blind spot applies: it is
invisible unless RCX's decrement CARRIES across the operand width, which is why
`adversarial`'s `0x100000000` and `0x10` matter here. -/
def wrongRepCountWidth (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .repstrop r k sz =>
      if !repApplies r k then s.halt (.unimplemented "declined") else
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cx := s.regs.get .rcx
      if cx == 0 then s.setRip nr
      else
        let s' := (stringIter k sz s).setReg sz .rcx (cx - 1)
        s'.setRip (if r.terminates s'.flags.zf then nr else s.rip)
  | _ => step i s

/-- The exit predicate reading the flags the instruction STARTED with.  A repeat
whose termination lags one iteration behind its own comparison. -/
def wrongRepZfIncoming (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .repstrop r k sz =>
      if !repApplies r k then s.halt (.unimplemented "declined") else
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cx := s.regs.get .rcx
      if cx == 0 then s.setRip nr
      else
        let s' := (stringIter k sz s).setReg .q .rcx (cx - 1)
        s'.setRip (if r.terminates s.flags.zf then nr else s.rip)
  | _ => step i s

/-- The decrement applied on the RCX = 0 path too, so a zero count WRAPS to
all-ones.  ⚠️ The one arm here whose damage is invisible in RIP — both models
fall through — and visible only in RCX, which is why its watched field is
`rcx` and not `rip`. -/
def wrongRepDecrementAtZero (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .repstrop r k sz =>
      if !repApplies r k then s.halt (.unimplemented "declined") else
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cx := s.regs.get .rcx
      if cx == 0 then (s.setReg .q .rcx (cx - 1)).setRip nr
      else
        let s' := (stringIter k sz s).setReg .q .rcx (cx - 1)
        s'.setRip (if r.terminates s'.flags.zf then nr else s.rip)
  | _ => step i s


/-! ### P1 BATCH 17 — the multiply-divide arms

⭐ SEVEN ARMS, AND THE SHAPE OF THE BATCH DICTATES THEM.  Measured before any of
this existed: `div` and `idiv` REFUSE in 51%–84% of the eighty-two pre-states.
A refusal is agreement that says nothing about the quotient, so this group's
danger is not a wrong answer — it is a model that is never asked.  Three of the
seven attack the fault predicate directly, one from each side and one from the
middle, and the rest attack the arithmetic that only runs when the fault does
not fire. -/

/-- ⭐ IMUL TAKING MUL's OVERFLOW RULE — the single most plausible wrong model in
this batch, and it is CORRECT on every non-negative product.  MUL sets CF when
the high half is non-zero; IMUL sets it when the full product differs from the
sign-extension of the low half.  `-1 * 1` at `.b` has high half `0xFF` and no
overflow, and this model claims one. -/
def wrongImulUsesMulOverflow (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .muldiv .imul sz src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.readOperand sz nr src
      let lo := s.getReg sz .rax
      let (l, h) := Value.imulPair sz lo a
      let ovf := (Value.imulPair sz lo a).2 != 0
      let (sfU, s) := s.undefBit
      let (zfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (pfU, s) := s.undefBit
      ((s.setFlags (Flags.mulFlags ovf sfU zfU afU pfU s.flags)).setMdPair sz l h).setRip nr
  | _ => step i s

/-- ⭐⭐ IDIV ROUNDING THE WRONG WAY — `Int`'s `/` and `%`, which in Lean are the
EUCLIDEAN pair, in place of `tdiv`/`tmod`.  The machine truncates toward zero;
this rounds toward negative infinity, so `-7 / 2` is `-4` here and `-3` on the
machine.  ⚠️ INVISIBLE ON EVERY NON-NEGATIVE DIVIDEND, which is most of
`adversarial` at `.b`, and invisible whenever the division is exact at any
width. -/
def wrongIdivFloorDivision (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .muldiv .idiv sz src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.readOperand sz nr src
      let lo := s.getReg sz .rax
      let dv := Value.sval sz a
      if dv == 0 then s.halt (.byDesign "idiv: #DE") else
      let n := Value.dividendS sz (s.mdHi sz) lo
      let q := n / dv
      let lim : Int := 2 ^ (sz.bits - 1)
      if q < -lim || q > lim - 1 then s.halt (.byDesign "idiv: #DE") else
      let qv : Val := BitVec.ofNat 64 ((q % (2 ^ sz.bits : Int)).toNat)
      let rv : Val := BitVec.ofNat 64 (((n % dv) % (2 ^ sz.bits : Int)).toNat)
      let (cfU, s) := s.undefBit
      let (pfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (zfU, s) := s.undefBit
      let (sfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      ((s.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s.flags)).setMdPair
        sz qv rv).setRip nr
  | _ => step i s

/-- ⛔ DIV THAT FAULTS ONLY ON A ZERO DIVISOR, truncating an over-wide quotient
instead of refusing.  Half the fault predicate, deleted.  ⚠️ It is the half a
reader is likeliest to forget: "#DE if the source operand is 0" is the sentence
everybody knows, and "if the quotient is too large for the designated register"
is the one beside it. -/
def wrongDivNoQuotientOverflow (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .muldiv .div sz src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.readOperand sz nr src
      let lo := s.getReg sz .rax
      let dv := Value.uval sz a
      if dv == 0 then s.halt (.byDesign "div: #DE") else
      let n := Value.dividendU sz (s.mdHi sz) lo
      let (cfU, s) := s.undefBit
      let (pfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (zfU, s) := s.undefBit
      let (sfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      ((s.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s.flags)).setMdPair
        sz (BitVec.ofNat 64 (n / dv)) (BitVec.ofNat 64 (n % dv))).setRip nr
  | _ => step i s

/-- ⭐⭐ THE ARM THAT PROVES THE QUOTIENT IS OBSERVED AT ALL: a `div` that
refuses on EVERY divisor.  It agrees with the oracle on the 51%–84% of
pre-states that genuinely fault and must be caught by the rest.

⚠️ WITHOUT THIS ARM THE BATCH WOULD HAVE NO EVIDENCE THAT THE NON-FAULTING PATH
IS TESTED.  A group whose forms mostly refuse is the mirror of batch 12's
`retq`, where the model was unobserved because every pre-state refused — and
there the refusal was the MODEL's, here it is the ORACLE's too, so the two agree
and the agreement means nothing. -/
def wrongDivAlwaysRefuses (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .muldiv .div _ _ => s.halt (.byDesign "div: #DE")
  | _ => step i s

/-- ⛔ THE BYTE MULTIPLY WRITING `DX:AX` INSTEAD OF `AH:AL`.  Correct at `.w`,
`.d` and `.q` — it is the same function there — and at `.b` it clobbers RDX and
leaves AH holding whatever it held.  ⚠️ This is the arm `Cpu.setMdPair` exists
to make hard: with the pair addressed inline at four call sites, the `.b`
special case is four chances to forget it. -/
def wrongMulBytePairInRdx (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .muldiv .mul sz src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.readOperand sz nr src
      let lo := s.getReg sz .rax
      let (l, h) := Value.mulPair sz lo a
      let ovf := Value.mulOverflow sz lo a
      let (sfU, s) := s.undefBit
      let (zfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (pfU, s) := s.undefBit
      (((s.setFlags (Flags.mulFlags ovf sfU zfU afU pfU s.flags)).setReg sz .rax l).setReg
        sz .rdx h).setRip nr
  | _ => step i s

/-- ⛔ IMUL's THREE-OPERAND FORM MULTIPLYING ITS DESTINATION.  `imul $7, %rcx,
%rax` is `rax := rcx * 7`; this model computes `rax := rax * 7` and ignores the
source entirely.  ⚠️ It agrees wherever RAX and the source happen to be equal —
which is the whole `diag` sweep, twenty of the eighty-two pre-states. -/
def wrongImul3ReadsDest (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .imulr sz dst src (some im) =>
      if !(imulrEncodable sz) then step i s else
      let nr := s.rip + BitVec.ofNat 64 i.len
      let _ := s.readOperand sz nr src
      let x := s.getReg sz dst
      let y := Value.trunc sz im
      let (l, _) := Value.imulPair sz x y
      let ovf := Value.imulOverflow sz x y
      let (sfU, s) := s.undefBit
      let (zfU, s) := s.undefBit
      let (afU, s) := s.undefBit
      let (pfU, s) := s.undefBit
      ((s.setFlags (Flags.mulFlags ovf sfU zfU afU pfU s.flags)).setReg sz dst l).setRip nr
  | _ => step i s

/-- ⛔ IDIV's REMAINDER TAKING THE DIVISOR's SIGN rather than the dividend's.
`Int.emod` in place of `Int.tmod` on the remainder ALONE — the quotient is left
correct, so this is the half of the rounding rule that `wrongIdivFloorDivision`
gets for free and this one gets on its own.  Invisible whenever the division is
exact, and whenever dividend and divisor share a sign. -/
def wrongIdivRemainderSign (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .muldiv .idiv sz src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := s.readOperand sz nr src
      let lo := s.getReg sz .rax
      match Value.divPairS sz (s.mdHi sz) lo a with
      | none => s.halt (.byDesign "idiv: #DE")
      | some (q, _) =>
          let n := Value.dividendS sz (s.mdHi sz) lo
          let dv := Value.sval sz a
          let rv : Val := BitVec.ofNat 64 (((n % dv) % (2 ^ sz.bits : Int)).toNat)
          let (cfU, s) := s.undefBit
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let (zfU, s) := s.undefBit
          let (sfU, s) := s.undefBit
          let (ofU, s) := s.undefBit
          ((s.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s.flags)).setMdPair
            sz q rv).setRip nr
  | _ => step i s

/-! ### P1 BATCH 18 — the compare-exchange pair and the double shifts

⭐⭐ TWO OF THESE EIGHT ARMS ARE THE MODEL THIS BATCH ACTUALLY SHIPPED FIRST.
`wrongCmpxchgSdmWriteBack` and `wrongDshiftZeroCountWritesNothing` are the SDM
read literally — the first writes `DEST := TEMP` on the unequal branch, the
second performs the manual's "no operation" — and the differential run rejected
both, 80 disagreements and 51.  Planting them here turns two one-off findings
into a standing probe: if either rule is ever "corrected" back to what the
manual says, the selftest goes red instead of the differential going red two
hundred vectors later.  See docs/DECISIONS.md D53 and D54.

⭐ AND TWO OF THEM EXIST TO PRICE THE OBSERVATION, not to be plausible.
`cmpxchg`'s answer is a CHOICE, so an arm that always takes one branch agrees
with the model on every case of that branch — whatever catches it is exactly the
evidence that the OTHER branch is reached.  Both directions are here, because one
alone would leave half the instruction unmeasured while reporting agreement. -/

/-- ⭐ THE EQUAL BRANCH, ALWAYS — never writes the accumulator.  Correct on every
case where the values match, so what catches it measures the UNEQUAL branch. -/
def wrongCmpxchgAlwaysStores (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg sz dst src =>
      if dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let acc := s.getReg sz .rax
        let tmp := s.readOperand sz nr dst
        let s := s.setFlags (Flags.sub sz acc tmp s.flags)
        (s.writeOperand sz nr dst (s.getReg sz src)).setRip nr
  | _ => step i s

/-- ⭐ THE UNEQUAL BRANCH, ALWAYS — never stores the source.  Correct on every
case where the values differ, so what catches it measures the EQUAL branch, and
the pair of arms together says both are reached. -/
def wrongCmpxchgNeverStores (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg sz dst src =>
      if dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let acc := s.getReg sz .rax
        let tmp := s.readOperand sz nr dst
        let s := s.setFlags (Flags.sub sz acc tmp s.flags)
        ((s.setReg sz .rax tmp)).setRip nr
  | _ => step i s

/-- ⛔⛔ THE SDM, READ LITERALLY: `DEST := TEMP` on the unequal branch.  It looks
like a no-op and is not one at `.d`, where a 32-bit register write zero-extends —
so this arm clears the destination's upper half on every unequal 32-bit case and
agrees with the shipped model at every other width.  D53. -/
def wrongCmpxchgSdmWriteBack (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg sz dst src =>
      if dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let acc := s.getReg sz .rax
        let tmp := s.readOperand sz nr dst
        let s := s.setFlags (Flags.sub sz acc tmp s.flags)
        if Value.trunc sz acc == Value.trunc sz tmp then
          (s.writeOperand sz nr dst (s.getReg sz src)).setRip nr
        else
          ((s.setReg sz .rax tmp).writeOperand sz nr dst tmp).setRip nr
  | _ => step i s

/-- XADD AS AN ORDINARY ADD — the sum reaches the destination and the source is
left alone.  Invisible wherever the destination already held what the source is
about to get, and loud everywhere else. -/
def wrongXaddNoSourceWrite (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xadd sz dst src =>
      if dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let a := s.readOperand sz nr dst
        let b := s.getReg sz src
        let res := Flags.addResult sz a b
        let s := s.setFlags (Flags.add sz a b s.flags)
        (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⛔⛔ THE SDM, READ LITERALLY, A SECOND TIME: "IF COUNT = 0 THEN no
operation".  Both public executable models write the destination anyway, and K's
rule for this case carries the comment `// Intel Bug`.  Observable at `.d` alone.
D54. -/
def wrongDshiftZeroCountWritesNothing (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .dshift _ sz dst _ amt =>
      if !(dshiftEncodable sz) || dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let cnt : BitVec 8 :=
          match amt with
          | .imm8 v => v
          | .cl => (s.getReg .b .rcx).setWidth 8
        if Flags.shiftCount sz cnt = 0 then s.setRip nr else step i s
  | _ => step i s

/-- ⭐ THE BOUNDARY OFF BY ONE: "the count is GREATER than the operand size" read
as "greater than or equal".  A count EQUAL to the width is legal and its answer
is the source; this arm calls it undefined and draws.  It is wrong at exactly one
count, reachable only at `.w`, and `adversarial` contains `0x10` — so the five
pre-states whose CL masks to 16 are the whole of its evidence. -/
def wrongDshiftBadAtWidth (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .dshift _ sz dst _ amt =>
      if !(dshiftEncodable sz) || dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let cnt : BitVec 8 :=
          match amt with
          | .imm8 v => v
          | .cl => (s.getReg .b .rcx).setWidth 8
        let n := Flags.shiftCount sz cnt
        if dshiftMemUndefined sz dst.isMem n || n != sz.bits then step i s
        else
          let (cfU, s) := s.undefBit
          let (pfU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let (zfU, s) := s.undefBit
          let (sfU, s) := s.undefBit
          let (ofU, s) := s.undefBit
          let (u, s) := s.undefVal sz.bits
          ((s.setFlags (Flags.dshiftBadFlags cfU pfU afU zfU sfU ofU s.flags)).writeOperand
            sz nr dst u).setRip nr
  | _ => step i s

/-- SHRD FILLING FROM THE SOURCE'S TOP BITS — `shld`'s fill, applied to the
other direction.  The two agree only where the source's top `n` bits equal its
bottom `n`, which `adversarial`'s alternating patterns make rare and its
all-ones entries make certain, so the arm is right somewhere and wrong mostly. -/
def wrongShrdFillsFromSourceTop (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .dshift .shrd sz dst src amt =>
      if !(dshiftEncodable sz) || dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let cnt : BitVec 8 :=
          match amt with
          | .imm8 v => v
          | .cl => (s.getReg .b .rcx).setWidth 8
        let n := Flags.shiftCount sz cnt
        let a := s.readOperand sz nr dst
        if dshiftMemUndefined sz dst.isMem n || n = 0 || sz.bits < n then step i s
        else
          let b := s.getReg sz src
          let res := Value.trunc sz
            (((Value.trunc sz a) >>> n) ||| ((Value.trunc sz b) >>> (sz.bits - n)))
          let (ofU, s) := s.undefBit
          let (afU, s) := s.undefBit
          let s := s.setFlags (Flags.dshiftFlags .shrd sz a res n ofU afU s.flags)
          (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-- ⭐ CF READ OFF THE RESULT INSTEAD OF THE ORIGINAL DESTINATION — one
substitution, and it is the mistake the definition invites, because in the result
the bit at that position holds an incoming SOURCE bit.  The two agree exactly
where the two operands happen to match at one bit, so roughly half the cases. -/
def wrongDshiftCfFromResult (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .dshift k sz dst src amt =>
      if !(dshiftEncodable sz) || dst.isImm then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let cnt : BitVec 8 :=
          match amt with
          | .imm8 v => v
          | .cl => (s.getReg .b .rcx).setWidth 8
        let n := Flags.shiftCount sz cnt
        let a := s.readOperand sz nr dst
        if dshiftMemUndefined sz dst.isMem n || n = 0 || sz.bits < n then step i s
        else
          let b := s.getReg sz src
          let res := Flags.dshiftRes k sz a b n
          let (ofU, s) := s.undefBit
          let (afU, s) := s.undefBit
          -- the BUG: `res` where the rule says the ORIGINAL destination
          let s := s.setFlags (Flags.dshiftFlags k sz res res n ofU afU s.flags)
          (s.writeOperand sz nr dst res).setRip nr
  | _ => step i s

/-! ### P1 BATCH 20 — the four arms pointed at claims nothing was pointed at

⭐ THE 71 SHAPE VECTORS OF THIS BATCH PASSED THE DIFFERENTIAL ON THE FIRST RUN,
and that is exactly the result that has to be distrusted rather than enjoyed.
No line of `X86/Semantics.lean` changed for them, so a green run is what the
design predicted — but "the code is already validated" is a claim about code the
new vectors mostly do not reach on any path the old ones did not.

⛔ AND LOOKING FOUND TWO CLAIMS IN `step` THAT NOTHING COULD SEE.  `.push` reads
its source BEFORE RSP moves; `.pop` computes its destination address AFTER RSP
moves.  Both sentences are in the semantics, both have been since P0, and
against every push/pop vector that existed — including this batch's own, which
address memory through RBX — a model with either order reversed is BIT-IDENTICAL.
⇒ **A CLAIM THE VECTORS CANNOT DISTINGUISH IS NOT TESTED BY THEM**, however many
of them there are.  The four vectors `push_rsp`, `pop_rsp`, `push_m_rsp` and
`pop_m_rsp` exist to give these three arms something to bite on, and the arms
exist so that the vectors' load-bearingness is CHECKED and not asserted. -/

/-- P1 BATCH 20: `push` reads its source AFTER the stack pointer has moved.

Caught only by a source that MOVES with RSP: `pushq %rsp` pushes 0x7ff8 instead
of 0x8000, and `pushq (%rsp)` reads the wrong quadword.  Against `push_r`
(RAX), `push_i_q` (an immediate) and `push_m_q` (RBX) this model is exactly the
right one, which is what keeps the bug surgical. -/
def wrongPushValueAfterDecrement (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .push sz src =>
      -- the state the SDM says the source is NOT read in
      let moved := s.setReg .q .rsp (s.regs.get .rsp - BitVec.ofNat 64 sz.bytes)
      (s.push sz (moved.readOperand sz nr src)).setRip nr
  | _ => step i s

/-- P1 BATCH 20: `pop` computes its destination's effective address BEFORE the
stack pointer is incremented (SDM Vol. 2A, POP: the address is computed after).

Caught only by a destination whose address moves with RSP: `popq (%rsp)` stores
at 0x8000 instead of 0x8008.  Both addresses are inside the watched stack window,
which is what makes the difference observable rather than merely real. -/
def wrongPopAddressBeforeIncrement (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .pop sz (.mem ea) =>
      let (v, s') := s.popValue sz
      -- the BUG: the address comes from the PRE-increment state
      { s' with mem := s'.mem.writeSize sz (ea.addr s nr) v }.setRip nr
  | _ => step i s

/-- P1 BATCH 20: `pop` into a REGISTER writes the loaded value first and the
stack-pointer increment second, so `popq %rsp` ends holding RSP+8 rather than
the value it loaded.

⚠️ THIS IS A SEPARATE ARM FROM THE ONE ABOVE AND NOT A GENERALISATION OF IT.
The memory arm is about an ADDRESS and shows in the stack window; this one is
about WHICH WRITE WINS and shows in `rsp`.  A single arm covering both would have
been caught by either vector and would not have said which claim was tested. -/
def wrongPopRegisterOrder (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .pop sz (.reg r h) =>
      let sp := s.regs.get .rsp
      let v := s.readMem sz sp
      -- the BUG: the destination write happens first, so the RSP update
      -- overwrites it when the destination IS RSP
      let s := s.writeOperand sz nr (.reg r h) v
      (s.setReg .q .rsp (sp + BitVec.ofNat 64 sz.bytes)).setRip nr
  | _ => step i s

/-- P1 BATCH 20: an INDIRECT branch jumps to the address of its memory operand
instead of to the value stored there — `jmp *(%rbx)` going to 0x2000 rather than
to `[0x2000]`.

⭐ It is the classic indirect-branch confusion, and until this batch there was no
vector with an indirect memory target for it to be wrong about.  ⚠️ It is
DELIBERATELY VISIBLE IN THE REFUSAL CHANNEL TOO: `[0x2000]` is non-canonical in
26 of the 82 pre-states and 0x2000 never is, so the wrong model BRANCHES where
this one refuses — which is the half of the disagreement a comparator that only
diffed committed states would miss. -/
def wrongIndirectBranchUsesAddress (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .jmp (.indirect (.mem ea)) => s.setRipChecked (ea.addr s nr)
  | .call (.indirect (.mem ea)) =>
      let tgt := ea.addr s nr
      if canonical tgt then (s.push .q nr).setRip tgt
      else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")
  | _ => step i s

/-! ### P1 BATCH 21 — CMPXCHG8B

⭐ FIVE ARMS, AND TWO OF THEM PRICE THE OBSERVATION RATHER THAN BEING PLAUSIBLE.
This instruction chooses a branch, and — measured on the oracle before the
constructor existed — the EQUAL branch is reached in ONE of the 82 inherited
pre-states.  So an arm that always takes one branch agrees with the model on
every case of that branch, and whatever catches it is exactly the evidence that
the OTHER branch is reached.  `cmpxchg8bStates` is what makes the second of the
two catchable at all; deleting those four states and re-running the arm is the
check that they are load-bearing (D64).
-/

/-- ⭐ THE EQUAL BRANCH, ALWAYS.  Correct wherever the values match, so what
catches it measures how often they do NOT. -/
def wrongCmpxchg8bAlwaysStores (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg8b dst =>
      if !dst.isMem then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let src := (s.getReg .d .rcx) <<< 32 ||| s.getReg .d .rbx
        ((s.writeOperand .q nr dst src).setFlags { s.flags with zf := true }).setRip nr
  | _ => step i s

/-- ⭐ THE UNEQUAL BRANCH, ALWAYS.  Correct wherever the values differ, so what
catches it is the evidence that the equal branch is REACHED — and before this
batch's four purpose-built pre-states, exactly one case in the whole run could
have caught it. -/
def wrongCmpxchg8bNeverStores (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg8b dst =>
      if !dst.isMem then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let tmp := s.readOperand .q nr dst
        let s := s.setReg .d .rdx (tmp >>> 32)
        let s := s.setReg .d .rax tmp
        (s.setFlags { s.flags with zf := false }).setRip nr
  | _ => step i s

/-- ⛔ THE COMPARISON, THIRTY-TWO BITS WIDE — EAX against `[m][31:0]`, ignoring
EDX.  It differs from this model exactly where the two operands agree in their
low half and differ in their high half.  ⚠️ MEASURED: 21 of the 82 INHERITED
pre-states are already such a state — `mkPre` puts RCX in the memory operand and
`~RAX` in RDX, so the whole diagonal matches in the low half by construction — so
this arm is caught with or without batch 21's `delta` states, and the comment
that first stood here claimed otherwise.  See `cmpxchg8bStates`. -/
def wrongCmpxchg8bCompares32 (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg8b dst =>
      if !dst.isMem then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let tmp := s.readOperand .q nr dst
        if Value.trunc .d tmp == s.getReg .d .rax then
          let src := (s.getReg .d .rcx) <<< 32 ||| s.getReg .d .rbx
          ((s.writeOperand .q nr dst src).setFlags { s.flags with zf := true }).setRip nr
        else
          let s := s.setReg .d .rdx (tmp >>> 32)
          let s := s.setReg .d .rax tmp
          (s.setFlags { s.flags with zf := false }).setRip nr
  | _ => step i s

/-- ⛔⛔ `EDX:EAX := DEST` AS A MERGE INSTEAD OF A ZERO-EXTENSION — D53's defect,
in the form this instruction invites.  Every register write here is 32 bits
wide, so both writes clear bits 63:32; a model that preserved them is correct on
every state whose RAX and RDX already had zero up there, and this harness has
plenty. -/
def wrongCmpxchg8bMergesRegisters (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg8b dst =>
      if !dst.isMem then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let tmp := s.readOperand .q nr dst
        let acc := (s.getReg .d .rdx) <<< 32 ||| s.getReg .d .rax
        if tmp == acc then
          let src := (s.getReg .d .rcx) <<< 32 ||| s.getReg .d .rbx
          ((s.writeOperand .q nr dst src).setFlags { s.flags with zf := true }).setRip nr
        else
          let keep (old v : Val) : Val := (old &&& 0xFFFFFFFF00000000) ||| (v &&& 0xFFFFFFFF)
          let s := { s with regs := (s.regs.set .rdx (keep (s.regs.get .rdx) (tmp >>> 32))) }
          let s := { s with regs := (s.regs.set .rax (keep (s.regs.get .rax) tmp)) }
          (s.setFlags { s.flags with zf := false }).setRip nr
  | _ => step i s

/-- ⛔ THE STORED PAIR, SWAPPED — `EBX:ECX` instead of `ECX:EBX`.  ⚠️ RBX is this
harness's fixed data-window pointer, so EBX is 0x2000 in every pre-state and
only ECX sweeps; this arm is caught by the half that DOES move, and the case
that no state here can catch is named beside `cmpxchg8bStates`. -/
def wrongCmpxchg8bStoresSwapped (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .cmpxchg8b dst =>
      if !dst.isMem then step i s
      else
        let nr := s.rip + BitVec.ofNat 64 i.len
        let acc := (s.getReg .d .rdx) <<< 32 ||| s.getReg .d .rax
        let tmp := s.readOperand .q nr dst
        if tmp == acc then
          let src := (s.getReg .d .rbx) <<< 32 ||| s.getReg .d .rcx
          ((s.writeOperand .q nr dst src).setFlags { s.flags with zf := true }).setRip nr
        else
          let s := s.setReg .d .rdx (tmp >>> 32)
          let s := s.setReg .d .rax tmp
          (s.setFlags { s.flags with zf := false }).setRip nr
  | _ => step i s

/-! ### ⭐⭐ P2 ITEM 1 (BATCH 22) — the segment base's four planted defects

Four arms, and they are four DIFFERENT claims rather than four spellings of one.
Dropping the base, swapping the two bases, adding the base where the SDM says
not to, and adding it to the load but not the store are each a model somebody
would plausibly write, and each leaves the other three claims correct — so no
one of them is caught by another's vector.

⛔ THE FIRST ARM IS THE ONE THIS BATCH WAS MOST LIKELY TO HAVE SHIPPED, and it
is also what says the pre-states earn their keep.  `%fs:0x28` with the base
dropped is address 0x28, outside both watched windows — so if the vectors'
displacements had been chosen for realism alone and not for where they LAND,
this arm would have been an unobserved difference on the load side and an
invisible store on the write side, and would have registered as agreement.

⚠️ THE FIRST TWO ARMS PERTURB THE PRE-STATE RATHER THAN THE SEMANTICS, which is
a different technique from every other arm in this file and is the honest one
here: "the base is ignored" IS "the base is zero", and writing a second
`Ea.addr` to say so would have planted a defect in a copy of the code rather
than in the model under test. -/

/-- ⛔ A SEGMENT OVERRIDE IS IGNORED — the effective address is used as the
linear address, which is correct for CS/DS/ES/SS in 64-bit mode and wrong for
exactly the two registers this batch added. -/
def wrongSegBaseIgnored (i : Instr) (s : Cpu) : Cpu :=
  step i { s with fsBase := 0, gsBase := 0 }

/-- ⛔ FS AND GS READ EACH OTHER'S BASE.  Caught only because the two bases
DIFFER in every pre-state (`mkPre`); with one base for both, this arm would be
silent and the batch would have shipped an untested half. -/
def wrongSegFsGsSwapped (i : Instr) (s : Cpu) : Cpu :=
  step i { s with fsBase := s.gsBase, gsBase := s.fsBase }

/-- ⛔ D600 §5: THE SEGMENT'S BASE IS ADDED ONLY BESIDE A DISPLACEMENT, on a load's or a store's operand. Every segmented vector had a
displacement until the two loads `%fs:(%rbx)` and `%fs:0x0`, so this passed the whole table. `step` runs on the altered operand. -/
def wrongSegOnlyBesideDisp (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .mov sz dst (.mem ea) => step { i with op := .mov sz dst (.mem (if ea.disp == 0 then { ea with seg := none } else ea)) } s
  | _ => step i s

/-- ⛔⛔ `lea` ADDS THE SEGMENT BASE.  The one arm about the SPLIT rather than
about the base: it plants the model in which `Ea.offset` and `Ea.addr` are the
same function — which is what this repository had before this batch — and
`leaq %fs:0x28, %rax` is the only vector that can see it. -/
def wrongLeaAddsSegBase (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .lea sz dst ea =>
      if s.stopped then s
      else (s.setReg sz dst (ea.addr s nr)).setRip nr
  | _ => step i s

/-- ⛔ THE BASE REACHES THE LOAD BUT NOT THE STORE.  A `mov` to a segmented
memory destination writes at the effective address — the shape a model takes
when the base is added in `readOperand` alone, which is the natural place to put
it first. -/
def wrongSegStoreUnsegmented (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov sz (.mem ea) src =>
      if s.stopped then s
      else
        let v := s.readOperand sz nr src
        (s.writeMem sz (ea.offset s nr) v).setRip nr
  | _ => step i s

/-! ### ⭐⭐ P2 ITEM 2 (BATCH 23) — the LOCK vocabulary's four planted defects

⛔ THE HARD PART OF THIS BATCH IS THAT LOCK HAS NO ARITHMETIC.  A single-step,
single-threaded semantics computes exactly the same result locked or unlocked,
so `lock addq %rcx, (%rbx)` and `addq %rcx, (%rbx)` are the same function and no
arm can distinguish a model that "implements LOCK" from one that ignores it in
the value channel.  What IS observable is the two edges: the forms the prefix
makes ILLEGAL, and the form the vocabulary UN-DECLINED.  All four arms live on
those edges, and each leaves the other three claims correct.

⚠️ AND TWO OF THEM MOVE THE LOCKABLE LIST IN OPPOSITE DIRECTIONS, deliberately.
A widened list and a narrowed one are caught by DIFFERENT vectors — the widened
one by `lock_mov_m_q_ud`, the narrowed one by `lock_xadd_m_q` and its siblings —
so neither can stand in for the other. -/

/-- ⛔ THE PREFIX IS IGNORED ENTIRELY: no form is #UD, so `lock movq %rax,(%rbx)`
stores instead of faulting.  The model this batch was most likely to have
shipped, because the value channel gives no reason to write the rule at all. -/
def wrongLockIgnored (i : Instr) (s : Cpu) : Cpu :=
  let strip (e : Ea) : Ea := { e with lock := false }
  let stripOp (o : Operand) : Operand :=
    match o with | .mem e => .mem (strip e) | x => x
  match i.op with
  | .mov sz d src => step ⟨.mov sz (stripOp d) (stripOp src), i.len⟩ s
  | .bin k sz d src => step ⟨.bin k sz (stripOp d) (stripOp src), i.len⟩ s
  | .un k sz d => step ⟨.un k sz (stripOp d), i.len⟩ s
  | .bit k sz d off => step ⟨.bit k sz (stripOp d) (stripOp off), i.len⟩ s
  | .lea sz d ea => step ⟨.lea sz d (strip ea), i.len⟩ s
  | _ => step i s

/-- ⛔ THE LOCKABLE LIST IS WIDENED to "anything with a memory destination" —
the derivation `Op.lockable`'s note says a reader would reach for, and which
quietly admits `mov`, the shifts and `cmp`.  Caught by the #UD vector. -/
def wrongLockableIsAnyMemDest (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .mov sz d src =>
      if d.isMem then
        let strip (o : Operand) : Operand :=
          match o with | .mem e => .mem { e with lock := false } | x => x
        step ⟨.mov sz (strip d) (strip src), i.len⟩ s
      else step i s
  | _ => step i s

/-- ⛔ THE LOCKABLE LIST IS NARROWED: the read-modify-write pair `xadd` and
`cmpxchg8b` fall off it, so their LEGAL locked forms fault.  The opposite
direction from the arm above, and caught by different vectors. -/
def wrongLockableOmitsRmw (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xadd _ dst _ =>
      if dst.isMem && (X86.Op.eas i.op).any Ea.lock then
        s.halt (.byDesign "lock prefix on a form the SDM does not permit it on (#UD)")
      else step i s
  | .cmpxchg8b dst =>
      if dst.isMem && (X86.Op.eas i.op).any Ea.lock then
        s.halt (.byDesign "lock prefix on a form the SDM does not permit it on (#UD)")
      else step i s
  | _ => step i s

/-- D619: does a locked two-operand form (`add`'s group, `xadd`, `cmpxchg`) fall off a narrower lockable list? `at64` keeps the prefix
at 64 bits alone, `regOnly` keeps it on a register source alone; the model before D619's vectors could have been either. -/
def wrongLockNarrower (at64 regOnly : Bool) (i : Instr) (s : Cpu) : Cpu :=
  let off := s.halt (.byDesign "lock prefix on a form the SDM does not permit it on (#UD)")
  let drop (sz : Size) (dst : Operand) (src : Option Operand) : Bool :=
    dst.locked && ((at64 && sz != .q) || (regOnly && (match src with | some (.imm _) => true | _ => false)))
  match i.op with
  | .bin _ sz dst src => if drop sz dst (some src) then off else step i s
  | .xadd sz dst _ => if drop sz dst none then off else step i s
  | .cmpxchg sz dst _ => if drop sz dst none then off else step i s
  | _ => step i s

/-- ⛔ `xchg` AT MEMORY STILL REFUSES — the model as it stood before this batch.
It is the arm that proves the un-decline is OBSERVED rather than merely written:
without a vector at that shape, deleting D25's decline would have changed
nothing any gate could see. -/
def wrongXchgMemStillRefuses (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .xchg _ a b =>
      if a.isMem || b.isMem then
        s.halt (.unimplemented "xchg with a memory operand (implicit LOCK)")
      else step i s
  | _ => step i s

/-- ⭐⭐ P2 ITEM 3 (BATCH 24) — `movabs` TAKES THE `imm32` PATH.

⛔ THIS IS THE ONLY THING ABOUT `movabs` THAT CAN BE WRONG IN THIS MODEL, and
saying so is the batch's honesty.  `Operand.imm` has carried a full `BitVec 64`
since P0 and the decoder is trusted to have done any extension, so `movabsq
$imm64` and `movq $imm32` reach `step` as the same shape and no semantics
distinguishes them.  What a wrong DECODER would do is re-derive the value
through the 32-bit immediate path — truncate and sign-extend — and that is what
this plants.

⚠️ IT IS KEYED ON THE VALUE, NOT ON THE LENGTH.  Keying on `i.len == 10` would
plant a defect in the decoder's output rather than in a model of it, and would
be indistinguishable from a typo.  Truncate-and-sign-extend is IDENTITY on every
immediate that fits in a signed 32 bits — which is every other `mov r,imm`
vector in the table — so the arm fires on exactly the three vectors whose values
cannot be reached by extending anything. -/
def wrongMovabsImm32Path (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .mov sz dst (.imm v) =>
      let v32 : Val := BitVec.signExtend 64 (v.truncate 32)
      step ⟨.mov sz dst (.imm v32), i.len⟩ s
  | _ => step i s

/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 2 — the wrong models for the PACKED forms.

Batch 0's arm could only clobber a register, because no instruction wrote one.
These are the first arms that can be WRONG RULES about vector arithmetic, and
they are chosen to be the mistakes a model would actually make. -/

/-- ⛔⛔ THE LANE WIDTH, WHICH IS THE WHOLE OF "PACKED".  This model computes
every packed add and subtract at 64-bit lanes, whatever the mnemonic says — so
`paddd` carries out of bit 31 into bit 32 instead of wrapping inside its lane.

⚠️ THIS IS THE ARM THAT COULD SILENTLY PASS, and it is the reason the batch is
not sealed on `unexplained=0` alone. A wrong lane width is invisible unless some
lane actually CARRIES across its boundary in some pre-state: if every xmm lane
in the pre-state pattern were small, `paddd` and `paddq` would agree on every
case and the differential would report agreement about a rule it never tested.
Running this arm is how the batch learns which it is. -/
def wrongVbinLaneWidth (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vbin k d s' =>
      let k' : VBinKind := match k with
        | .addb | .addw | .addd => .addq
        | .subb | .subw | .subd => .subq
        | other => other
      step ⟨.vbin k' d s', i.len⟩ s
  | _ => step i s

/-- ⛔ THE OPERAND ORDER OF A NON-COMMUTATIVE PACKED OP: `SRC - DEST` instead of
`DEST - SRC`. The adds and the bitwise trio are commutative and cannot see this,
so it is a claim about `psub*` alone — which is why it is a separate arm from
the lane width rather than folded into it. -/
def wrongVbinSubReversed (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vbin k d s' =>
      match k with
      | .subb | .subw | .subd | .subq =>
          (s.setXmm d (vbinApply k (s.getXmm s') (s.getXmm d))).setRip
            (s.rip + BitVec.ofNat 64 i.len)
      | _ => step i s
  | _ => step i s

/-- ⛔ THE REGISTER FIELDS, IGNORED: every `movdqa`/`movdqu` moves xmm1 into
xmm0 regardless of what it encodes. Thirteen of the fourteen new vectors DO
write xmm0 from xmm1, so this arm is caught by exactly one of them —
`paddd_x2x3`'s sibling reasoning, and the reason that row exists. -/
def wrongVmovFixedRegisters (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmov a _ _ => step ⟨.vmov a .x0 .x1, i.len⟩ s
  | _ => step i s

/-- ⛔⛔⛔ P2 BATCH 13, ARM 1 — THE COUNT TAKEN **MODULO** THE LANE WIDTH.

This is the wrong model a reader would actually write, and it is BIT-IDENTICAL
to the right one at every count below the lane width.  `psrlw $3` cannot tell
them apart; `psrlw $0x10` can, and the difference is maximal — the SDM says all
zeros, this says the operand unchanged.

⚠️ IT IS SPELLED AS A REAL SHIFT, not as a `halt`: an arm that refuses is caught
by the frame and says nothing about the RULE. -/
def wrongVshiftModuloCount (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vshifti op w dst cnt =>
      if !(vshiftEncodable op w) then step i s
      else (s.setXmm dst (vshiftApply op w (s.getXmm dst) (cnt.toNat % w.bits))).setRip nr
  | .vshiftx op w dst src =>
      if !(vshiftEncodable op w) then step i s
      else
        let c := ((s.getXmm src).setWidth 64).toNat
        (s.setXmm dst (vshiftApply op w (s.getXmm dst) (c % w.bits))).setRip nr
  | _ => step i s

/-- ⛔⛔ P2 BATCH 13, ARM 2 — THE COUNT READ AS **EIGHT BITS**, not sixty-four.

`psrad %xmm1,%xmm0` takes SRC[63:0] as its count.  A model that truncated to a
byte agrees with this one on every count below 256 — and the immediate forms
CANNOT distinguish it at all, because an `imm8` never exceeds 255.  Only the
`_x` and `_m` vectors can catch this, which is why the batch has them and why
`shift_count_reaches_both_regimes` insists the sweep reaches large counts.

⚠️ Deliberately NOT applied to `vshifti`: an arm that is wrong on a shape the
vectors cannot distinguish would be caught by the OTHER shape and read as
covering both. -/
def wrongVshiftLowByteCount (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vshiftx op w dst src =>
      if !(vshiftEncodable op w) then step i s
      else
        let c := ((s.getXmm src).setWidth 8).toNat
        (s.setXmm dst (vshiftApply op w (s.getXmm dst) c)).setRip nr
  | .vshiftm op w dst ea =>
      if !(vshiftEncodable op w) then step i s
      else
        let a := ea.addr s nr
        let c := ((s.readMem128 a).setWidth 8).toNat
        (s.setXmm dst (vshiftApply op w (s.getXmm dst) c)).setRip nr
  | _ => step i s

/-- ⛔⛔ P2 BATCH 13, ARM 3 — `pslldq`/`psrldq` MODELLED AS THEIR OPCODE
NEIGHBOURS.  They share opcode byte `73` with `psllq`/`psrlq` and differ only in
the ModRM `/r` field, so treating them as a 64-bit-lane shift is the confusion
the encoding invites — and it also shifts by BITS where the real form shifts by
BYTES, so the arm is wrong twice in the same direction a careless reading is. -/
def wrongVshiftdqIsLaneWise (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vshiftdq left dst cnt =>
      (s.setXmm dst (vshiftApply (if left then .sll else .srl) .w64
        (s.getXmm dst) cnt.toNat)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ P2 BATCH 13, ARM 4 — THE ARITHMETIC SHIFT MADE LOGICAL.  `psraw`/`psrad`
shift the lane's own SIGN BIT in; this shifts zeros.  Invisible at any pre-state
whose lanes are all non-negative, which is why `xmmPattern`'s high half carries
`a` and the adversarial sweep reaches negative lanes. -/
def wrongVshiftAritheticIsLogical (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vshifti .sra w dst cnt =>
      if !(vshiftEncodable .sra w) then step i s
      else (s.setXmm dst (vshiftApply .srl w (s.getXmm dst) cnt.toNat)).setRip
             (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ A PACKED OPERATION THAT WRITES A FLAG — the mistake of reaching for
`BinKind`'s machinery by analogy. "Flags Affected: None" on every SDM entry in
the group, so ZF moving at all is a disagreement. -/
def wrongVbinWritesFlags (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vbin .. => let t := step i s; t.setFlags { t.flags with zf := true }
  | _ => step i s

/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 3 — the wrong models for the MEMORY forms.

⛔ AND ONE ARM IS DELIBERATELY ABSENT, WHICH IS WORTH MORE THAN ITS PRESENCE.
The obvious arm — "`movdqa` ignores its alignment requirement" — CANNOT BE
CAUGHT by this table, because there is no unaligned `movdqa` vector and there
cannot be one: ACL2 x86isa does not implement the check, so such a vector would
be a one-sided refusal in every pre-state. Adding the arm anyway would put a
permanently-silent entry in a list whose whole value is that every entry fires.
The rule is carried by `vload_unaligned_faults` instead, and D91 records that it
has no second source. ⇒ **AN ARM THAT NO VECTOR CAN DISTINGUISH IS NOT A WEAK
TEST, IT IS A FALSE ENTRY IN THE GATE'S OWN INVENTORY.** -/

/-- ⛔ A vector load that reads only EIGHT bytes and zeroes the top half — the
mistake of reusing the 64-bit path. The high eight bytes at `(%rbx)` are
baseMem's 0xB8…0xBF, non-zero and all distinct, so this differs in every
pre-state. -/
def wrongVload8Bytes (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vload _ d ea =>
      let a := ea.addr s (s.rip + BitVec.ofNat 64 i.len)
      (s.setXmm d ((s.readMem .q a).setWidth 128)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ A vector store that writes only the low eight bytes, leaving the rest of
the window as it was. -/
def wrongVstore8Bytes (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vstore _ ea r =>
      let a := ea.addr s (s.rip + BitVec.ofNat 64 i.len)
      (s.writeMem .q a ((s.getXmm r).setWidth 64)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ### ⭐⭐ P2 BATCH 20 — the wrong models for MOVHPS.

All three are about WHICH HALF, because that is the whole content of the form.
⚠️ They share the substring `movhps`, so ONE filter selects all three — D117's
rule, written after a filter ran half a batch's arms and printed PASS. -/

/-- ⛔ THE LOAD WRITES THE **LOW** QUADWORD instead of the high one. The plain
misreading of "MOVHPS moves 64 bits", and it is caught wherever the loaded value
and the destination's own halves differ. -/
def wrongMovhpsLoadsLow (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vloadq .hi _ d ea =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      let hi := (((s.getXmm d) >>> 64).setWidth 64).setWidth 128 <<< 64
      (s.setXmm d (hi ||| ((s.readMem .q a).setWidth 128))).setRip nr
  | _ => step i s

/-- ⛔⛔ THE ARM THIS BATCH EXISTS FOR: the load CLEARS `dst[63:0]` instead of
PRESERVING it. It writes the right bits into the right half and is bit-identical
to the real model at every pre-state whose low quadword is already zero — so what
refutes it is not the instruction but `xmmPattern`'s non-zero low half, and its
score is a joint fact about the model and the pre-states (D117).

⭐ It is the MIRROR of D93: there ACL2 x86isa MERGED where the SDM clears; here
the SDM PRESERVES, so the plausible wrong model is the one that zeroes. -/
def wrongMovhpsClearsLow (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vloadq .hi _ d ea =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      (s.setXmm d (((s.readMem .q a).setWidth 128) <<< 64)).setRip nr
  | _ => step i s

/-- ⛔ THE STORE WRITES THE **LOW** QUADWORD. The store-side twin of
`wrongMovhpsLoadsLow`, and it needs its own arm because the load arms cannot
reach `vstoreq` at all. -/
def wrongMovhpsStoresLow (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vstoreq .hi _ ea r =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      (s.writeMem .q a ((s.getXmm r).setWidth 64)).setRip nr
  | _ => step i s

/-! ### ⭐⭐ P2 BATCH 36 — the wrong models for the LOW half-moves and the cross moves.

⚠️ THE `.hi` ARMS ABOVE CANNOT REACH THESE FORMS. Each is pinned to a specific
`VHalf`, so a `.lo` vector falls through them to `step` and they agree — which is
correct behaviour for an arm named `movhps …`, and is exactly why the low half
needs arms of its own rather than inheriting the high half's.

⛔ AND THE PLAUSIBLE MISTAKE INVERTS FOR `movddup`. Every other form here writes
one half and preserves the other, so the wrong model ZEROES what it should keep;
`movddup` writes both, so its wrong model KEEPS what it should overwrite. An arm
list that only ever tested for zeroing would be blind to it. -/

/-- ⛔ THE LOAD CLEARS `dst[127:64]` instead of PRESERVING it — the mirror of
`wrongMovhpsClearsLow`, one half up. Bit-identical to the real model at every
pre-state whose HIGH quadword is already zero, so what refutes it is
`xmmPattern`'s `hi := a + i`. -/
def wrongMovlpsClearsHigh (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vloadq .lo _ d ea =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      (s.setXmm d ((s.readMem .q a).setWidth 128)).setRip nr
  | _ => step i s

/-- ⛔ THE LOAD WRITES THE **HIGH** QUADWORD — i.e. a model that read `0f 12` as
`0f 16`. The plainest way to get the `mod`-selected mnemonic wrong. -/
def wrongMovlpsLoadsHigh (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vloadq .lo _ d ea =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      let hi := ((s.readMem .q a).setWidth 128) <<< 64
      (s.setXmm d (hi ||| ((s.getXmm d).setWidth 64).setWidth 128)).setRip nr
  | _ => step i s

/-- ⛔ THE STORE WRITES THE **HIGH** QUADWORD. Its own arm because the load arms
cannot reach `vstoreq` at all. -/
def wrongMovlpsStoresHigh (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vstoreq .lo _ ea r =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      (s.writeMem .q a (((s.getXmm r) >>> 64).setWidth 64)).setRip nr
  | _ => step i s

/-- ⛔⛔ THE ARM THE CROSS MOVES EXIST FOR: the model reads the DESTINATION'S half
rather than the source's opposite one — `movhlps` taking `src[63:0]` instead of
`src[127:64]`. It is the misreading the mnemonics invite, since `movhlps` writes
the LOW half and a reader who matches half-to-half gets it backwards. Refuted
only because `xmmPattern` fills per register INDEX, so xmm0 ≠ xmm1 everywhere. -/
def wrongMovhlReadsSameHalf (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovhl d dst src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let cur := s.getXmm dst
      let sv := s.getXmm src
      match d with
      | .lo => (s.setXmm dst ((((cur >>> 64).setWidth 64).setWidth 128 <<< 64)
                              ||| (sv.setWidth 64).setWidth 128)).setRip nr
      | .hi => (s.setXmm dst (((((sv >>> 64).setWidth 64).setWidth 128) <<< 64)
                              ||| (cur.setWidth 64).setWidth 128)).setRip nr
  | _ => step i s

/-- ⛔ `movddup` PRESERVES the high half instead of writing it — the model that
treats it as one more half-move. This is the batch's inverted arm: everywhere
else the mistake is zeroing a preserved half, and here it is preserving a half
that must be overwritten. -/
def wrongMovddupPreservesHigh (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vddupR dst src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let lo := ((s.getXmm src).setWidth 64).setWidth 128
      (s.setXmm dst (((((s.getXmm dst) >>> 64).setWidth 64).setWidth 128 <<< 64) ||| lo)).setRip nr
  | .vddupM dst ea =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let a := ea.addr s nr
      let m := (s.readMem .q a).setWidth 128
      (s.setXmm dst (((((s.getXmm dst) >>> 64).setWidth 64).setWidth 128 <<< 64) ||| m)).setRip nr
  | _ => step i s

/-- ⛔ `movddup` duplicates the **HIGH** quadword. Invisible on any source whose
two halves are equal, which no `xmmPattern` register is. ⚠️ It reaches only the
REGISTER form: the memory form's operand is 64 bits and has no other half to
take, so an arm for it would be one no vector can distinguish (D91). -/
def wrongMovddupDupsHigh (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vddupR dst src =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      let hi := (((s.getXmm src) >>> 64).setWidth 64).setWidth 128
      (s.setXmm dst ((hi <<< 64) ||| hi)).setRip nr
  | _ => step i s

/-! ### ⭐⭐ P2 BATCH 22 — the wrong models for PREFETCHh.

⛔⛔ **THERE ARE TWO, AND THERE IS DELIBERATELY NO THIRD.** The obvious candidate —
*"prefetch ignores its locality hint"* — is architecturally INVISIBLE, so no vector
that can exist would distinguish it, and an arm no vector can distinguish is a
FALSE ENTRY in this list rather than a weak test (D91, which cost this repository
exactly that). The hint is held apart by `check_encodings.py` instead: it assembles
each `asm` and compares bytes, which is the instrument that can see a `/reg` field.

⚠️ What remains is everything a "do nothing" model can still get WRONG, and both
are real mistakes a reader might make from the SDM's word "hint". -/

/-- ⛔ PREFETCH FAULTS on an address it may not touch. The plainest misreading:
treating a named memory operand as an ACCESS. PREFETCHh never faults — not on an
unmapped address, not on a misaligned one — so this halts where the real model
runs. -/
def wrongPrefetchFaults (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .prefetch _ _ => s.halt (.byDesign "prefetch treated as a faulting access")
  | _ => step i s

/-- ⛔ PREFETCH READS ITS OPERAND INTO A REGISTER — the "it's a load" model. It
changes `rax`, which the differential watches, so it is caught wherever the
prefetched window is non-zero. ⚠️ This is the arm that gives the batch its only
positive content: without it, "both sides changed nothing" would be a claim no
wrong model was ever tested against. -/
def wrongPrefetchLoads (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .prefetch _ ea =>
      let nr := s.rip + BitVec.ofNat 64 i.len
      ((s.setReg .q .rax (s.readMem .q (ea.addr s nr))).setRip nr)
  | _ => step i s

/-! ### ⭐⭐ P2 BATCH 23 — the wrong models for PMOVMSKB.

All three share the substring `pmovmskb`, so ONE filter selects them (D117). Each
is a different way to get "gather one bit per byte" wrong, and each is
bit-identical to the real model on some pre-state, which is why all three are
needed. -/

/-- ⛔ READS THE LOW BIT of each byte instead of the sign bit. The plainest
misreading of "a mask of the bytes", and it agrees with the real model on any byte
whose top and bottom bits happen to match. -/
def wrongPmovmskbLowBit (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovmsk _ dst src =>
      let v := s.getXmm src
      let mask : Val := (List.range 16).foldl
        (fun acc k => acc ||| (((v >>> (8 * k)) &&& 1).setWidth 64 <<< k)) 0
      (s.setReg .d dst mask).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ REVERSES THE LANE ORDER — bit 0 takes byte 15. A byte-order confusion that
is invisible on any source whose mask is a palindrome, and identical on an
all-zero or all-ones source. -/
def wrongPmovmskbReversed (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovmsk _ dst src =>
      let v := s.getXmm src
      let mask : Val := (List.range 16).foldl
        (fun acc k => acc ||| (((v >>> (8 * (15 - k) + 7)) &&& 1).setWidth 64 <<< k)) 0
      (s.setReg .d dst mask).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ MERGES INTO THE DESTINATION instead of clearing bits 63:16 — the `movd`
defect of D93 in its natural place. ⚠️ It is invisible unless the destination
already holds something above bit 15, so what refutes it is the pre-state's
register contents and not the instruction. -/
def wrongPmovmskbMerges (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovmsk _ dst src =>
      let v := s.getXmm src
      let mask : Val := (List.range 16).foldl
        (fun acc k => acc ||| (((v >>> (8 * k + 7)) &&& 1).setWidth 64 <<< k)) 0
      let old := s.getReg .q dst
      (s.setReg .q dst ((old &&& (0xffffffffffff0000 : BitVec 64)) ||| mask)).setRip
        (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ### ⭐⭐⭐ P2 BATCH 32 — the wrong models for the FP COMPARES.

All four share the substring `comis`, so ONE filter selects them (D117).  Each is
a different way to get an IEEE-754 ordering wrong, and — the property that makes
them worth running — **every one of them agrees with the real model on two
ordinary positive normals.**  What separates them is exactly the pre-states that
carry a NaN, a negative, a zero, or a non-zero destination. -/

/-- ⛔ NaN IS "LESS THAN" instead of UNORDERED — the model you get by writing the
comparison with `<` and never reading the SDM's fourth case.  It sets CF and
clears PF where the truth sets both, so it is caught by any NaN pre-state and by
nothing else. -/
def wrongComisNaNIsLess (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vcomis _ sz dst src =>
      let f := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
      let a := (s.getXmm dst).setWidth 64
      let b := (s.getXmm src).setWidth 64
      let r := if f.isNaN a || f.isNaN b then SoftFloat.FCmp.lt else SoftFloat.fcmp f a b
      (s.setFlags (Flags.fcmpFlags r s.flags)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ A SIGNED COMPARISON OF THE WHOLE WORD — the single most natural wrong
model, because for positive floats the bit pattern order IS the value order and
it looks right everywhere you first test it.  It gets both negatives backwards
and calls `-0 < +0`. -/
def wrongComisSigned (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vcomis _ sz dst src =>
      let w := if sz == .q then 64 else 32
      let a := ((s.getXmm dst).setWidth 64) &&& ((1 <<< w) - 1)
      let b := ((s.getXmm src).setWidth 64) &&& ((1 <<< w) - 1)
      let r := if a == b then SoftFloat.FCmp.eq
               else if a.slt b then SoftFloat.FCmp.lt else SoftFloat.FCmp.gt
      (s.setFlags (Flags.fcmpFlags r s.flags)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⭐ D683 — +0 AND -0 COMPARE UNEQUAL: the rule's `±0` case deleted and the rest right. P2 batch 32 wrote this arm and took it out again, because no state held two zeros of
opposite sign and an arm that can not fire is a false entry in the list of arms. That was true of the shared states, whose registers differ by one nibble repeated; until D683 the
case was held by `fcmp_ieee_binary64` and `fcmp_ieee_binary32` (Tests/Anchors.lean) alone. `fpZeroStates` holds the two zeros in both orders. (D687: the memory forms too.) -/
def wrongComisSignedZero (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let wrong (sz : Size) (a b : BitVec 64) : Cpu :=
    let m : BitVec 64 := if sz == .q then 0x7FFFFFFFFFFFFFFF else 0x7FFFFFFF
    let g : BitVec 64 := m + 1
    if (a &&& m) == 0 && (b &&& m) == 0 && ((a ^^^ b) &&& g) != 0 then
      let r := if (a &&& g) == 0 then SoftFloat.FCmp.gt else SoftFloat.FCmp.lt
      (s.setFlags (Flags.fcmpFlags r s.flags)).setRip nr
    else step i s
  match i.op with
  | .vcomis _ sz dst src => wrong sz ((s.getXmm dst).setWidth 64) ((s.getXmm src).setWidth 64)
  | .vcomism _ sz dst ea => wrong sz ((s.getXmm dst).setWidth 64) (s.readMem sz (ea.addr s nr))
  | _ => step i s

/-- ⛔ IT ALSO WRITES THE DESTINATION REGISTER, as an ALU op would.  The compare
writes EFLAGS and nothing else; this arm exists because "writes only flags" is a
claim about what does NOT change, and an absence is exactly what a differential
records only if something is watching the register. -/
def wrongComisWritesDst (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vcomis _ sz dst src =>
      let f := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
      let a := (s.getXmm dst).setWidth 64
      let b := (s.getXmm src).setWidth 64
      let s := s.setFlags (Flags.fcmpFlags (SoftFloat.fcmp f a b) s.flags)
      (s.setXmm dst (s.getXmm src)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ### ⭐⭐⭐ P2 BATCH 38 — the wrong models for MIN / MAX (D253).

Every label carries `minmax`, so ONE filter selects all four (D116 §5).  Each
agrees with the real model on two ordered values of the same sign; what separates
them is a NaN, a zero pair, a negative, or the bits above the lane. -/

/-- The scalar/packed min/max step with its lane rule swapped out — so each arm
below states ONLY the defect it plants, and the rest is `step`'s own code. -/
def wrongMinmaxWith (lane : Bool → SoftFloat.Fmt → BitVec 64 → BitVec 64 → BitVec 64)
    (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let low (mx : Bool) (sz : Size) (d : BitVec 128) (b : BitVec 64) : BitVec 128 :=
    let f := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
    let n := sz.bits
    ((d >>> n) <<< n) ||| (((lane mx f (d.setWidth 64) b).setWidth n).setWidth 128)
  let ps (mx : Bool) (a b : BitVec 128) : BitVec 128 :=
    vlanes 32 (fun x y => (lane mx SoftFloat.binary32 (x.setWidth 64) (y.setWidth 64)).setWidth 32) a b
  match i.op with
  | .vminmax mx sz dst src =>
      (s.setXmm dst (low mx sz (s.getXmm dst) ((s.getXmm src).setWidth 64))).setRip nr
  | .vminmaxm mx sz dst ea =>
      (s.setXmm dst (low mx sz (s.getXmm dst) (s.readMem sz (ea.addr s nr)))).setRip nr
  | .vbin .minps dst src => (s.setXmm dst (ps false (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbin .maxps dst src => (s.setXmm dst (ps true (s.getXmm dst) (s.getXmm src))).setRip nr
  | _ => step i s

/-- ⛔ SYMMETRIC ON THE EXCEPTIONS: the DESTINATION wins a NaN or a tie, where the
SDM gives the SOURCE.  It is `a < b ? a : b` read as "keep `a` unless `b` is
smaller" — the same function on every ordered pair of distinct values. -/
def wrongMinmaxDestOnUnordered (i : Instr) (s : Cpu) : Cpu :=
  wrongMinmaxWith (fun mx f a b =>
    let r := SoftFloat.fcmp f a b
    if (if mx then r == .lt else r == .gt) then b else a) i s

/-- ⛔ A SIGNED COMPARISON OF THE WHOLE WORD, as `wrongComisSigned`: right for two
positives, backwards for two negatives. -/
def wrongMinmaxSigned (i : Instr) (s : Cpu) : Cpu :=
  wrongMinmaxWith (fun mx f a b =>
    let xs : BitVec 64 := (a.setWidth f.w).signExtend 64
    let ys : BitVec 64 := (b.setWidth f.w).signExtend 64
    if (if mx then ys.slt xs else xs.slt ys) then a else b) i s

/-- ⛔ THE ±0 RULE READ AS IEEE-754 minNum: `min` returns the NEGATIVE zero of a
zero pair.  Wrong only when the destination is `-0` and the source `+0` for
`min` — which `xmmPattern` cannot produce between two registers and the memory
source at `0x10(%rbx)` produces at exactly one pre-state per format.  This is the
arm D140 had to delete for `comis`, reachable here because of that vector. -/
def wrongMinmaxNegativeZero (i : Instr) (s : Cpu) : Cpu :=
  wrongMinmaxWith (fun mx f a b =>
    if f.isZero a && f.isZero b && !mx then (if f.sign a then a else b)
    else (if mx then SoftFloat.fmax else SoftFloat.fmin) f a b) i s

/-- ⛔ THE SCALAR FORM ZEROES THE BITS ABOVE ITS LANE, as `movss` does from memory.
The legacy SSE rule keeps them; this is invisible wherever they were zero. -/
def wrongMinmaxZeroesUpper (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let z (mx : Bool) (sz : Size) (d : BitVec 128) (b : BitVec 64) : BitVec 128 :=
    let f := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
    ((((if mx then SoftFloat.fmax else SoftFloat.fmin) f (d.setWidth 64) b).setWidth sz.bits).setWidth 128)
  match i.op with
  | .vminmax mx sz dst src =>
      (s.setXmm dst (z mx sz (s.getXmm dst) ((s.getXmm src).setWidth 64))).setRip nr
  | .vminmaxm mx sz dst ea =>
      (s.setXmm dst (z mx sz (s.getXmm dst) (s.readMem sz (ea.addr s nr)))).setRip nr
  | _ => step i s

/-! ### ⭐⭐⭐ P2 BATCH 39 — the wrong models for the EXACT WIDENINGS (D258).

Every label carries `cvt`, so ONE filter selects all eight (D116 §5).  Each is
right on most inputs: a normal binary32, a small non-negative int32, or a
destination whose upper half is already zero.  What separates them is a
signalling NaN, a payload, a denormal, a negative, a wide magnitude, INT32_MIN,
the upper half of the source register, or the upper half of the destination —
and the vectors' sources were chosen so that each of those is reached. -/

/-- ⭐⭐ THE CORRECT INTEGER CONVERSION AT ANY PAIRING — what an arm below returns
wherever its own defect is not expressible.  It is `cvtsi2Low`'s value half with
the write geometry left out, so an arm that declines to plant cannot drift from
the real model by accident. -/
def cvtIlOk (dbl wide : Bool) (rc : Nat) (b : BitVec 64) : BitVec 64 :=
  (SoftFloat.i2f (if dbl then SoftFloat.binary64 else SoftFloat.binary32) wide rc b).1

/-- The conversion step with its two lane rules swapped out, and the upper-half
rule selectable — so each arm below states ONLY the defect it plants.

⭐⭐ **B4's FOLD GAVE `vcvtsi2` ITS `dbl`/`wide` FLAGS AND THIS FAMILY KEPT THE OLD
SHAPE**, which is the whole content of the repair here.  Before it, the source was
read at a HARD-CODED 32 bits and the destination was written with a HARD-CODED
binary64 geometry, both correct at the one pairing every landed vector spelled
(`dbl=T wide=F`) and wrong in up to three simultaneous ways at the three this
batch adds.  ⛔ That would have made every arm wrong in a SECOND way — which
`wrongCvtWholeRegister`'s own docstring forbids, and which inflates a score
through a mechanism the arm's label does not name.

✅ **THE SHAPE IS THE SIBLING FAMILY'S, NOT A NEW INVENTION:** `wrongCvttWith`
(batch 40) already binds `dbl`/`wide` from the constructor and hands them to its
lane function, because `vcvtt2si` carried those flags from the start.  This makes
the two families the same shape again.

⚠️ **THE SOURCE READ AND THE DESTINATION WRITE ARE NOW ALWAYS CORRECT HERE.** An
arm plants its defect in the CONVERSION alone (`il`/`fl`), or in `keep`.  A defect
about the source WIDTH is expressed by converting at the other width — never by
reading the wrong number of bytes, which would also move the memory trace. -/
def wrongCvtWith (keep : Bool) (fl : BitVec 64 → BitVec 64)
    (il : Bool → Bool → Nat → BitVec 64 → BitVec 64) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let rc := mxcsrRC s.mxcsr
  -- ⭐ MIRRORS `cvtsi2Low`'s GEOMETRY EXACTLY (X86/Semantics.lean): a binary64
  -- result occupies the low 64 bits and keeps everything above them; a binary32
  -- result occupies the low 32 and keeps everything above THOSE.  `keep=false`
  -- zeroes whatever the pairing's own lane would have preserved, so that arm
  -- states one defect at all four pairings rather than four different ones.
  let lane (dbl : Bool) (d : BitVec 128) (r : BitVec 64) : BitVec 128 :=
    if dbl then (if keep then (d >>> 64) <<< 64 else 0) ||| r.setWidth 128
    else (if keep then (d >>> 32) <<< 32 else 0) ||| ((r.setWidth 32).setWidth 128)
  match i.op with
  | .vcvtss2sd dst src =>
      (s.setXmm dst (lane true (s.getXmm dst) (fl ((s.getXmm src).setWidth 64)))).setRip nr
  | .vcvtsi2 dbl wide dst src =>
      (s.setXmm dst (lane dbl (s.getXmm dst)
        (il dbl wide rc (s.getReg (if wide then .q else .d) src)))).setRip nr
  | .vcvtss2sdm dst ea =>
      (s.setXmm dst (lane true (s.getXmm dst) (fl (s.readMem .d (ea.addr s nr))))).setRip nr
  | .vcvtsi2m dbl wide dst ea =>
      (s.setXmm dst (lane dbl (s.getXmm dst)
        (il dbl wide rc (s.readMem (if wide then .q else .d) (ea.addr s nr))))).setRip nr
  | _ => step i s

/-- ⛔ A SIGNALLING NaN PASSES THROUGH UNQUIETED: the payload is shifted up and
bit 51 is left clear.  Only a signalling NaN separates it, and `-0x3(%rbx)` holds
one in 28 of 88 states.  ⚠️ It plants in the FLOAT path, so `vcvtss2sd` is what
catches it; the integer path is left correct at every pairing. -/
def wrongCvtSnanUnquieted : Instr → Cpu → Cpu :=
  wrongCvtWith true (fun x =>
    let r := SoftFloat.f32to64 x
    if SoftFloat.binary32.isNaN x && !(x.getLsbD 22) then r &&& ~~~((1 : BitVec 64) <<< 51) else r)
    cvtIlOk

/-- ⛔ EVERY NaN BECOMES THE DEFAULT NaN (x86's "QNaN floating-point indefinite",
`0xFFF8000000000000`): the sign and payload are dropped.  Right only for a NaN
that already is that value after quieting. -/
def wrongCvtDefaultNaN : Instr → Cpu → Cpu :=
  wrongCvtWith true (fun x =>
    if SoftFloat.binary32.isNaN x then 0xFFF8000000000000 else SoftFloat.f32to64 x)
    cvtIlOk

/-- ⛔ A DENORMAL IS RE-BIASED AS IF IT WERE NORMAL: the field `0` becomes
`0 + 896` and the mantissa is shifted up, with no normalisation.  Right on every
normal, wrong on every denormal. -/
def wrongCvtDenormNotNormalised : Instr → Cpu → Cpu :=
  wrongCvtWith true (fun x =>
    let f := SoftFloat.binary32
    if f.expo x == 0 && f.mant x != 0 then
      (if f.sign x then (1 : BitVec 64) <<< 63 else 0) |||
        (BitVec.ofNat 64 896 <<< 52) ||| (f.mant x <<< 29)
    else SoftFloat.f32to64 x)
    cvtIlOk

/-- ⛔ THE BITS ABOVE THE CONVERTED LANE ARE ZEROED, as `movsd`/`movss` do from
memory.  The legacy SSE rule keeps them; this is invisible wherever they were
zero.  ⭐ The lane it zeroes above is the PAIRING's — 64 bits at `cvtsi2sd`, 32 at
`cvtsi2ss` — so this is one defect at all four pairings, not four. -/
def wrongCvtZeroesUpper : Instr → Cpu → Cpu :=
  wrongCvtWith false SoftFloat.f32to64 cvtIlOk

/-- ⛔ THE INTEGER SOURCE IS READ UNSIGNED: right on every non-negative source.
⭐ Expressed as the ZERO-EXTENDED value converted at the 64-bit width, which is
exactly the unsigned reading of an int32 and targets whichever format the pairing
asks for.  ⚠️ SCOPED TO `wide=false` AND SAYING SO: at `wide` the source occupies
all 64 bits and there is no spare width to zero-extend into, so the defect is not
expressible and this arm returns the CORRECT value there rather than inventing a
second wrongness. `wrongCvtIgnoresRexW` is what covers `wide`. -/
def wrongCvtUnsigned : Instr → Cpu → Cpu :=
  wrongCvtWith true SoftFloat.f32to64 (fun dbl wide rc x =>
    if wide then cvtIlOk dbl wide rc x
    else cvtIlOk dbl true rc ((x.setWidth 32).setWidth 64))

/-- ⛔ ONLY 24 SIGNIFICANT BITS OF THE INTEGER SURVIVE, as if it had gone through
a binary32 first (truncated here rather than rounded; either is wrong exactly
where the magnitude needs more than 24 bits).  ⚠️ SCOPED TO `wide=false`, as
`wrongCvtUnsigned` is and for the same reason. -/
def wrongCvtSingleSignificand : Instr → Cpu → Cpu :=
  wrongCvtWith true SoftFloat.f32to64 (fun dbl wide rc x =>
    if wide then cvtIlOk dbl wide rc x
    else
      let v := x.setWidth 32
      if v == 0 then 0
      else
        let neg := v.getLsbD 31
        let m := (if neg then -v else v).setWidth 64
        let p := 63 - Value.clzN m 64
        let m' := if p > 23 then (m >>> (p - 23)) <<< (p - 23) else m
        cvtIlOk dbl true rc (if neg then -m' else m'))

/-- ⛔ INT32_MIN's MAGNITUDE IS TAKEN AS INT32_MAX, as a saturating `abs` would
give.  Wrong at exactly one source value, which three pre-states reach.
⚠️ SCOPED TO `wide=false`: at `wide` the boundary value is INT64_MIN and this arm
does not claim it. -/
def wrongCvtIntMinSaturates : Instr → Cpu → Cpu :=
  wrongCvtWith true SoftFloat.f32to64 (fun dbl wide rc x =>
    if wide then cvtIlOk dbl wide rc x
    else if x.setWidth 32 == 0x80000000#32 then cvtIlOk dbl true rc (-(0x7FFFFFFF : BitVec 64))
    else cvtIlOk dbl wide rc x)

/-- ⛔ THE WHOLE 64-BIT SOURCE IS CONVERTED, as if REX.W were always set (the low
bits of a wide magnitude truncated).  Right wherever the upper half of the source
is the sign extension of the lower; `%ecx` differs from that in 40 states.

⭐⭐ **AT `wide` THIS IS NOT A DEFECT AND THE CODE NOW SAYS SO IN ONE LINE:**
converting the whole 64-bit register IS what REX.W does, so the same expression
that plants at `wide=false` is simply CORRECT at `wide=true`.  It needs no case
split, and the arm's label stays true at every pairing.

⭐ It is the exact mirror of `wrongCvtIgnoresRexW` below — always read 64 against
always read 32 — and together they are the cvt family's counterpart to
`wrongCvttIgnoresRexW` in the truncation family.

⚠️ **REGISTER FORM ONLY, AND THAT IS NOT A SIMPLIFICATION.** Routed through
`wrongCvtWith` it would also plant on the MEMORY form, where reading a 4-byte
operand as 64 bits is the ZERO-EXTENDED reading — i.e. byte-identical to
`wrongCvtUnsigned` there, two arms with one meaning (a duplicate born in
agreement).  ⛔ It no longer hand-rolls its own encoder: the old body existed to
dodge `SoftFloat.toBinary64`'s 32-bit top-bit search, and `cvtIlOk` at `wide=true`
has no such limit — so the second-wrongness hazard its old docstring warned about
is now absent by construction rather than by care. -/
def wrongCvtWholeRegister (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let rc := mxcsrRC s.mxcsr
  match i.op with
  | .vcvtsi2 dbl _ dst src =>
      let r := cvtIlOk dbl true rc (s.getReg .q src)
      let d := s.getXmm dst
      (s.setXmm dst (if dbl then ((d >>> 64) <<< 64) ||| r.setWidth 128
                     else ((d >>> 32) <<< 32) ||| ((r.setWidth 32).setWidth 128))).setRip nr
  | _ => step i s

/-- ⛔ REX.W IS IGNORED: a wide source is converted as if only its low 32 bits
were the integer.  Right wherever the int32 and int64 readings agree — every
source whose upper half is the sign extension of its lower — and wrong at every
wide magnitude.  ⭐ NEW WITH B4's VECTORS, and it is the arm that gives the two
`wide` pairings a detector at all: every other integer-path arm above is scoped
to `wide=false`, so without this one a `wide` vector would carry no mutation
coverage while reading as fully covered. -/
def wrongCvtIgnoresRexW : Instr → Cpu → Cpu :=
  wrongCvtWith true SoftFloat.f32to64 (fun dbl _ rc x => cvtIlOk dbl false rc x)

/-! ### ⭐⭐⭐ P2 BATCH 40 — the wrong models for the TRUNCATIONS (D261).

Every label carries `cvtt`, so ONE filter selects all eight (D116 §5), and every
arm reads `rax`: nine of the thirteen vectors write it, at both widths and both
source shapes.  Each model is right on most inputs, because a fraction below ½,
a NaN or a zero hides every one of them.  What separates them is a fraction of
at least ½, a negative fraction, an out-of-range source, a NaN, a result past
what an int32 holds, a negative int32, the destination's upper half, or a
binary64 source. -/

/-- The truncation with its rules made switchable, so each arm below states ONLY
the defect it plants: `rnd` rounds half away from zero, `flr` rounds toward −∞,
`sat` saturates an out-of-range or infinite value instead of returning the
indefinite, and `nanZero` sends a NaN to 0.  With all four false it is
`SoftFloat.truncToInt` restated, which the first arm below does not rely on. -/
def cvttWrongLane (rnd flr sat nanZero : Bool) (f : SoftFloat.Fmt) (w : Nat)
    (x : BitVec 64) : BitVec 64 :=
  let e := (f.expo x).toNat
  let m := f.mant x
  let bias := 2 ^ (f.ew - 1) - 1
  let ind : BitVec 64 := 1 <<< (w - 1)
  let neg := f.sign x
  let over : BitVec 64 :=
    if sat then (if neg then ((-ind).setWidth w).setWidth 64 else ind - 1) else ind
  let fin (n : BitVec 64) (half sticky : Bool) : BitVec 64 :=
    let n := n + (if rnd && half then 1 else 0) + (if flr && neg && sticky then 1 else 0)
    if neg then (if n.ule ind then ((-n).setWidth w).setWidth 64 else over)
    else (if n.ult ind then n else over)
  if e == 2 ^ f.ew - 1 then (if m != 0 then (if nanZero then 0 else ind) else over)
  else if e == 0 && m == 0 then 0
  else if e < bias then fin 0 (e + 1 == bias) true
  else
    let k := e - bias
    if w ≤ k then over
    else
      let sig := m ||| (1 <<< f.mw)
      if f.mw ≤ k then fin (sig <<< (k - f.mw)) false false
      else
        let fr := f.mw - k
        fin (sig >>> fr) ((sig >>> (fr - 1)) &&& 1 == 1) (sig &&& ((1 <<< fr) - 1) != 0)

/-- The truncation step with its lane rule and its GPR write swapped out. -/
def wrongCvttWith (lane : Bool → Bool → BitVec 64 → BitVec 64)
    (write : Cpu → Bool → GPR → BitVec 64 → Cpu) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vcvtt2si dbl wide dst src =>
      (write s wide dst (lane dbl wide ((s.getXmm src).setWidth 64))).setRip nr
  | .vcvtt2sim dbl wide dst ea =>
      (write s wide dst
        (lane dbl wide (s.readMem (if dbl then .q else .d) (ea.addr s nr)))).setRip nr
  | _ => step i s

/-- The GPR write this model uses: `setReg` at the REX.W width. -/
def cvttWrite (s : Cpu) (wide : Bool) (dst : GPR) (v : BitVec 64) : Cpu :=
  s.setReg (if wide then .q else .d) dst v

def cvttFmt (dbl : Bool) : SoftFloat.Fmt :=
  if dbl then SoftFloat.binary64 else SoftFloat.binary32

/-- ⛔ ROUNDS HALF AWAY FROM ZERO instead of truncating. Only an in-range value
with a fraction of at least ½ separates it: `xmm4` and `xmm12` hold one in 6 and
5 states, and a value in [½, 1) turns 0 into 1. -/
def wrongCvttRounds : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl wide b => cvttWrongLane true false false false (cvttFmt dbl)
    (if wide then 64 else 32) b) cvttWrite

/-- ⛔ ROUNDS TOWARD −∞ (a `floor`). Only a negative non-integer separates it,
including every negative fraction, which floors to −1 rather than truncating
to 0. -/
def wrongCvttFloors : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl wide b => cvttWrongLane false true false false (cvttFmt dbl)
    (if wide then 64 else 32) b) cvttWrite

/-- ⛔ SATURATES an out-of-range or infinite source to INT_MAX / INT_MIN instead
of returning the indefinite. A negative overflow gives the same bits as the
indefinite, so only a POSITIVE overflow separates it: `%xmm5` at a 32-bit
destination holds one in 60 states. -/
def wrongCvttSaturates : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl wide b => cvttWrongLane false false true false (cvttFmt dbl)
    (if wide then 64 else 32) b) cvttWrite

/-- ⛔ A NaN BECOMES 0 instead of the indefinite. -/
def wrongCvttNanZero : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl wide b => cvttWrongLane false false false true (cvttFmt dbl)
    (if wide then 64 else 32) b) cvttWrite

/-- ⛔ IGNORES REX.W: the result is always an int32, zero-extended into the
64-bit register. It is right wherever the int32 and int64 answers agree, which
is every zero and every small non-negative result. -/
def wrongCvttIgnoresRexW : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl _ b => cvttLane dbl false b) cvttWrite

/-- ⛔ READS EVERY SOURCE AS BINARY32: `cvttsd2si` truncates the low 32 bits of
its lane as if it were `cvttss2si`. -/
def wrongCvttAlwaysSingle : Instr → Cpu → Cpu :=
  wrongCvttWith (fun _ wide b => cvttLane false wide b) cvttWrite

/-- ⛔ SIGN-EXTENDS an int32 result into the 64-bit register instead of
zero-extending it. Only a negative int32 separates it, and the indefinite
`0x80000000` is one. -/
def wrongCvttSignExtends : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl wide b => cvttLane dbl wide b) (fun s wide dst v =>
    if wide then s.setReg .q dst v else s.setReg .q dst ((v.setWidth 32).signExtend 64))

/-- ⛔ AN int32 WRITE KEEPS the destination's upper 32 bits. -/
def wrongCvttKeepsUpper : Instr → Cpu → Cpu :=
  wrongCvttWith (fun dbl wide b => cvttLane dbl wide b) (fun s wide dst v =>
    if wide then s.setReg .q dst v
    else s.setReg .q dst ((s.getReg .q dst &&& 0xFFFFFFFF00000000) ||| (v &&& 0xFFFFFFFF)))

/-! ### ⭐⭐⭐ SUB-GROUP B0 — the wrong models for the STICKY EXCEPTION FLAGS (D266 §6.7).

Every label carries `mxcsr`, so ONE filter selects all five (D116 §5).  Each arm reads one
per-flag key, and each is right wherever its defect's condition is absent: no preset sticky bit,
no denormal beside a NaN, no QNaN at a `ucomis`, no QNaN at a min/max, no fraction at a `cvtt`.
The pre-states vary MXCSR by index (`mxcsrFor`), which is what gives the first arm anything to see.

⛔ **"COMIS RUNS AS UCOMIS" IS NOT AN ARM HERE.** x86isa runs it that way, so no vector can refute
it; `Tests.b0_comis_pins` does. -/

/-- The landed FP forms with the flag machinery made switchable, so each arm below states ONLY
the defect it plants: `raise` is how flags reach MXCSR, `cmp` gives a compare's flags from its
`ordered` bit, `mm` a min/max's, `cvt` a `cvtss2sd`'s, `trunc` a truncation's, and `arith` the scalar
arithmetic's write-and-flags pair PER OPERATION (B1's multiply, D268; B2's add, sub and divide, D271).
With `Cpu.withSimd`, `SoftFloat.preFlags`
(quiet NaNs signalling for `cmp` only when `ordered`, always for `mm`, never for `cvt`),
`SoftFloat.truncFlags` and `varithLow`, it is `step` restated.  Every other form, the integer packed
kinds included, is `step`. -/
def wrongSimdWith (raise : Cpu → BitVec 32 → (Cpu → Cpu) → Cpu)
    (cmp : SoftFloat.Fmt → Bool → BitVec 64 → BitVec 64 → BitVec 32)
    (mm : SoftFloat.Fmt → BitVec 64 → BitVec 64 → BitVec 32)
    (cvt : BitVec 64 → BitVec 32)
    (trunc : SoftFloat.Fmt → Nat → BitVec 64 → BitVec 32)
    (arith : VArithOp → Size → Nat → BitVec 128 → BitVec 64 → BitVec 128 × BitVec 32) (i : Instr)
    (s : Cpu) :
    Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let fmt (sz : Size) := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32
  let packed (a b : BitVec 128) : BitVec 32 :=
    (List.range 4).foldl (fun acc j => acc ||| mm SoftFloat.binary32
      ((a >>> (32 * j)).setWidth 64) ((b >>> (32 * j)).setWidth 64)) 0#32
  match i.op with
  | .vcomis o sz dst src =>
      let a := (s.getXmm dst).setWidth 64
      let b := (s.getXmm src).setWidth 64
      raise s (cmp (fmt sz) o a b) fun s =>
        (s.setFlags (Flags.fcmpFlags (SoftFloat.fcmp (fmt sz) a b) s.flags)).setRip nr
  | .vminmax mx sz dst src =>
      let b := (s.getXmm src).setWidth 64
      raise s (mm (fmt sz) ((s.getXmm dst).setWidth 64) b) fun s =>
        (s.setXmm dst (vminmaxLow mx sz (s.getXmm dst) b)).setRip nr
  | .vminmaxm mx sz dst ea =>
      let b := s.readMem sz (ea.addr s nr)
      raise s (mm (fmt sz) ((s.getXmm dst).setWidth 64) b) fun s =>
        (s.setXmm dst (vminmaxLow mx sz (s.getXmm dst) b)).setRip nr
  | .vbin k dst src =>
      if k.isMinMax then
        raise s (packed (s.getXmm dst) (s.getXmm src)) fun s =>
          (s.setXmm dst (vbinApply k (s.getXmm dst) (s.getXmm src))).setRip nr
      else step i s
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if k.isMinMax && aligned16 a then
        let b := s.readMem128 a
        raise s (packed (s.getXmm dst) b) fun s =>
          (s.setXmm dst (vbinApply k (s.getXmm dst) b)).setRip nr
      else step i s
  | .vcvtss2sd dst src =>
      let b := (s.getXmm src).setWidth 64
      raise s (cvt b) fun s => (s.setXmm dst (vcvt2sdLow (s.getXmm dst) b)).setRip nr
  | .vcvtss2sdm dst ea =>
      let b := s.readMem .d (ea.addr s nr)
      raise s (cvt b) fun s => (s.setXmm dst (vcvt2sdLow (s.getXmm dst) b)).setRip nr
  -- ⚠️ `raise s 0` IS KEPT: on every landed vector the TRUE flags are 0, because an
  -- int32 into binary64 is exact, so this arm's recorded score cannot move. At B4's
  -- inexact pairings 0 becomes a genuine flag-wrongness, which is this arm's job.
  | .vcvtsi2 dbl wide dst src =>
      let p := cvtsi2Low dbl wide (mxcsrRC s.mxcsr) (s.getXmm dst)
                 (s.getReg (if wide then .q else .d) src)
      raise s 0 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtsi2m dbl wide dst ea =>
      let b := s.readMem (if wide then .q else .d) (ea.addr s nr)
      let p := cvtsi2Low dbl wide (mxcsrRC s.mxcsr) (s.getXmm dst) b
      raise s 0 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtt2si dbl wide dst src =>
      let b := (s.getXmm src).setWidth 64
      raise s (trunc (cvttFmt dbl) (if wide then 64 else 32) b) fun s =>
        (s.setReg (if wide then .q else .d) dst (cvttLane dbl wide b)).setRip nr
  | .vcvtt2sim dbl wide dst ea =>
      let b := s.readMem (if dbl then .q else .d) (ea.addr s nr)
      raise s (trunc (cvttFmt dbl) (if wide then 64 else 32) b) fun s =>
        (s.setReg (if wide then .q else .d) dst (cvttLane dbl wide b)).setRip nr
  -- ⛔⛔ `arith` IS CHOSEN PER OPERATION, AND EACH CALLER SAYS WHICH OPERATIONS IT PLANTS.
  -- `wrongMulWith` swaps the MULTIPLY alone and `wrongArithWith` add, sub and div alone, so
  -- neither family's pre-registered scores move when the other is added (D270 §5 read B1's
  -- nine to the case on the fold; D271 re-reads them).  B0's model-wide arms pass the
  -- TRUE rule, or `deAlways` over it, for ALL FOUR — they are model-wide by design.
  | .varith op sz dst src =>
      let f := arith op sz
      let p := f (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      raise s p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .varithm op sz dst ea =>
      let f := arith op sz
      let p := f (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem sz (ea.addr s nr))
      raise s p.2 fun s => (s.setXmm dst p.1).setRip nr
  -- SUB-GROUP B3: the narrowing conversion, at its TRUE rule, so that only an arm that swaps
  -- `raise` reaches it (the sticky-bit replacement, +60 in `mxcsr.ze`: D273).  One operand, never a
  -- NaN beside a denormal, so the `deAlways` arm has nothing to add here.
  | .vcvtsd2ss dst src =>
      let p := vcvtsd2ssLow (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      raise s p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtsd2ssm dst ea =>
      let p := vcvtsd2ssLow (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem .q (ea.addr s nr))
      raise s p.2 fun s => (s.setXmm dst p.1).setRip nr
  -- SUB-GROUP B5: the packed arithmetic, at its TRUE rule, as B3 is — only an arm that swaps `raise`
  -- reaches it until B5's own lane arms exist (D282).  The memory form's misaligned case is `step`'s.
  | .vparith op dbl dst src =>
      let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src)
      raise s p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vparithm op dbl dst ea =>
      let a := ea.addr s nr
      if aligned16 a then
        let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem128 a)
        raise s p.2 fun s => (s.setXmm dst p.1).setRip nr
      else step i s
  | _ => step i s

/-- The right parts, so each arm names only the one it swaps. -/
def simdCmp : SoftFloat.Fmt → Bool → BitVec 64 → BitVec 64 → BitVec 32 := SoftFloat.preFlags
def simdMm (f : SoftFloat.Fmt) : BitVec 64 → BitVec 64 → BitVec 32 := SoftFloat.preFlags f true
def simdCvt (b : BitVec 64) : BitVec 32 := SoftFloat.preFlags SoftFloat.binary32 false b b
def simdFmt (sz : Size) : SoftFloat.Fmt := if sz == .q then SoftFloat.binary64 else SoftFloat.binary32

/-- DE on any denormal operand, NaN or no NaN: the reading D266 §1 refuted on the data. -/
def deAlways (f : SoftFloat.Fmt) (a b : BitVec 64) (fl : BitVec 32) : BitVec 32 :=
  fl ||| (if f.isDenormal a || f.isDenormal b then SoftFloat.fDE else 0)

/-- ⛔ THE FLAGS REPLACE THE STICKY BITS instead of being ORed into them: MXCSR's low six bits
become exactly what this instruction raised.  Only a pre-state with a sticky bit already set
separates it, and the one it is read on is ZE.  Until B2 no landed form raised ZE; a divide raises it
at x/0 (D271), and there the replaced bit is the right one, so those states do not separate it. -/
def wrongSimdReplaces : Instr → Cpu → Cpu :=
  wrongSimdWith (fun s fl k => s.withSimd fl fun t => k { t with mxcsr := (s.mxcsr &&& ~~~0x3F#32) ||| fl })
    simdCmp simdMm simdCvt SoftFloat.truncFlags varithLow

/-- ⛔ DE IS NOT SUPPRESSED UNDER A NaN: a denormal beside a NaN raises DE as well as IE. -/
def wrongSimdDeUnderNaN : Instr → Cpu → Cpu :=
  wrongSimdWith Cpu.withSimd (fun f o a b => deAlways f a b (simdCmp f o a b))
    (fun f a b => deAlways f a b (simdMm f a b)) simdCvt SoftFloat.truncFlags
    (fun op sz rc d b => let p := varithLow op sz rc d b; (p.1, deAlways (simdFmt sz) (d.setWidth 64) b p.2))

/-- ⛔ UCOMIS RAISES IE ON A QNaN, as COMIS does.  Only a `ucomis` vector at a QNaN separates it,
and those vectors reach one in 3–15 of 88 pre-states (D266 §2). -/
def wrongSimdUcomisQuietIE : Instr → Cpu → Cpu :=
  wrongSimdWith Cpu.withSimd (fun f _ a b => simdCmp f true a b) simdMm simdCvt SoftFloat.truncFlags
    varithLow

/-- ⛔ MIN/MAX RAISE IE ON AN SNaN ONLY, as UCOMIS does; the SDM's MINSD lists "including QNaN
source operand".  No min/max vector reaches an SNaN, so every catch is at a QNaN. -/
def wrongSimdMinmaxSignalOnly : Instr → Cpu → Cpu :=
  wrongSimdWith Cpu.withSimd simdCmp (fun f a b => SoftFloat.preFlags f false a b) simdCvt
    SoftFloat.truncFlags varithLow

/-- ⛔ A TRUNCATION DROPS PE: an in-range value with a fraction raises nothing. -/
def wrongSimdCvttDropsPE : Instr → Cpu → Cpu :=
  wrongSimdWith Cpu.withSimd simdCmp simdMm simdCvt
    (fun f w x => SoftFloat.truncFlags f w x &&& ~~~SoftFloat.fPE) varithLow

/-! ### ⭐⭐⭐ SUB-GROUP B1 — the wrong models for the MULTIPLY (D268).

Every label begins `mulsd/mulss`, so ONE filter selects all nine (D116 §5); `mul ` alone would also
select P1's `imul` arm.  Each is right on most
inputs: the nearest mode, an exact or in-range product, one NaN, same signs, no overflow.  Their
scores were predicted before the run from `hwprobe/mk_rows.py`'s rules over the operands of
driveWrong's 84 states, a pass that never reads `X86/SoftFloat.lean`.

⛔ **TININESS BEFORE ROUNDING IS NOT AN ARM HERE.** No pre-state separates it from tininess after
rounding (D268 §2), so no vector can refute it; `Tests.b1_mul_pins` does. -/

/-- The multiply step with its write-and-flags pair swapped out: `varithLow` gives `step`. -/
def wrongMulWith (rule : Size → Nat → BitVec 128 → BitVec 64 → BitVec 128 × BitVec 32) :
    Instr → Cpu → Cpu :=
  wrongSimdWith Cpu.withSimd simdCmp simdMm simdCvt SoftFloat.truncFlags
    (fun op => if op == .mul then rule else varithLow op)

/-- The lane `r` written over `d`'s low lane, the bits above it kept (`varithLow`'s write). -/
def mulKeep (sz : Size) (d : BitVec 128) (r : BitVec 64) : BitVec 128 :=
  ((d >>> sz.bits) <<< sz.bits) ||| ((r.setWidth sz.bits).setWidth 128)

def mulOE : BitVec 32 := 0x08
def mulUE : BitVec 32 := 0x10

/-- ⛔ MXCSR.RC IS NOT READ: every product rounds to nearest. -/
def wrongMulIgnoresRC : Instr → Cpu → Cpu :=
  wrongMulWith fun sz _ d b => varithLow .mul sz 0 d b

/-- ⛔ RC's TWO BITS READ IN THE WRONG ORDER, so round-down and round-up are exchanged. -/
def wrongMulSwapsRC : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b => varithLow .mul sz (if rc == 1 then 2 else if rc == 2 then 1 else rc) d b

/-- ⛔ WHEN BOTH OPERANDS ARE NaNs, THE SOURCE'S WINS.  The SDM gives the first source, the
destination (SDM Vol. 1 Table 4-8). -/
def wrongMulSourceNaN : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let f := simdFmt sz
    if f.isNaN (d.setWidth 64) && f.isNaN b then
      let p := SoftFloat.fmul f rc b (d.setWidth 64)
      (mulKeep sz d p.1, p.2)
    else varithLow .mul sz rc d b

/-- ⛔ THE SCALAR FORM ZEROES THE BITS ABOVE ITS LANE. -/
def wrongMulZeroesUpper : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let p := varithLow .mul sz rc d b
    ((p.1.setWidth sz.bits).setWidth 128, p.2)

/-- ⛔ AN OVERFLOW IS ±∞ IN EVERY MODE.  Toward zero, and toward the other infinity, the SDM's
result is the largest finite value (Vol. 1 §4.9.1.4). -/
def wrongMulOverflowInf : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let f := simdFmt sz
    let p := varithLow .mul sz rc d b
    if p.2 &&& mulOE != 0 then
      let r := p.1.setWidth 64
      (mulKeep sz d ((r &&& (1 <<< (f.ew + f.mw))) ||| (((1 <<< f.ew) - 1) <<< f.mw)), p.2)
    else p

/-- ⛔ UE ON A TINY RESULT THAT IS EXACT.  With underflow masked, UE needs the result to be
inexact as well (SDM Vol. 1 §4.9.1.5). -/
def wrongMulUEWhenExact : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let f := simdFmt sz
    let p := varithLow .mul sz rc d b
    let r := p.1.setWidth 64
    (p.1, if f.expo r == 0 && f.mant r != 0 then p.2 ||| mulUE else p.2)

/-- ⛔ AN OVERFLOW RAISES OE WITHOUT PE.  A masked overflow's result is inexact, so both are set. -/
def wrongMulOverflowNoPE : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let p := varithLow .mul sz rc d b
    (p.1, if p.2 &&& mulOE != 0 then p.2 &&& ~~~SoftFloat.fPE else p.2)

/-- ⛔ THE PRODUCT TAKES THE DESTINATION'S SIGN.  Right whenever the signs agree. -/
def wrongMulDestSign : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let f := simdFmt sz
    let a := d.setWidth 64
    let p := varithLow .mul sz rc d b
    if f.isNaN a || f.isNaN b then p
    else
      let sb : BitVec 64 := 1 <<< (f.ew + f.mw)
      (mulKeep sz d (((p.1.setWidth 64) &&& ~~~sb) ||| (a &&& sb)), p.2)

/-- ⛔ IE ON A QUIET NaN, as COMIS and MIN/MAX raise it.  MULSD's is invalid on an SNaN only. -/
def wrongMulQuietIE : Instr → Cpu → Cpu :=
  wrongMulWith fun sz rc d b =>
    let f := simdFmt sz
    let p := varithLow .mul sz rc d b
    (p.1, if f.isNaN (d.setWidth 64) || f.isNaN b then p.2 ||| SoftFloat.fIE else p.2)

/-! ### ⭐⭐⭐ SUB-GROUP B2 — the wrong models for ADD, SUB and DIVIDE (D271).

Every label begins `adds/subs/divs`, so ONE filter selects all thirteen (D116 §5).  Each swaps the rule
for add, sub and div ALONE: the multiply keeps its true rule, so B1's nine scores cannot move.  The
predictions were computed by `hwprobe/mk_rows.py`'s `arith` over driveWrong's 84 states, from a pass
that prints inputs only and never reads `X86/SoftFloat.lean`, and posted before the run (09/18 00:13).

⛔ **NOTHING HERE PLANTS ∞ − ∞, x/∞ OR DE BESIDE ∞.** No pre-state holds an infinity (D271 §2), so no
vector can refute them; `Tests.b2_*_pins` do. -/

/-- Add, sub and div with their write-and-flags pair swapped out: `varithLow` gives `step`. -/
def wrongArithWith (rule : VArithOp → Size → Nat → BitVec 128 → BitVec 64 → BitVec 128 × BitVec 32) :
    Instr → Cpu → Cpu :=
  wrongSimdWith Cpu.withSimd simdCmp simdMm simdCvt SoftFloat.truncFlags
    (fun op => if op == .mul then varithLow .mul else rule op)

/-- ⛔ MXCSR.RC IS NOT READ: every sum and quotient rounds to nearest. -/
def wrongArithIgnoresRC : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz _ d b => varithLow op sz 0 d b

/-- ⛔ RC's TWO BITS READ IN THE WRONG ORDER, so round-down and round-up are exchanged. -/
def wrongArithSwapsRC : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b => varithLow op sz (if rc == 1 then 2 else if rc == 2 then 1 else rc) d b

/-- ⛔ WHEN BOTH OPERANDS ARE NaNs, THE SOURCE'S WINS.  The SDM gives the first source (SDM Vol. 1 Table 4-8). -/
def wrongArithSourceNaN : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    if f.isNaN (d.setWidth 64) && f.isNaN b then (mulKeep sz d (b ||| (1 <<< (f.mw - 1))), p.2) else p

/-- ⛔ THE SCALAR FORM ZEROES THE BITS ABOVE ITS LANE. -/
def wrongArithZeroesUpper : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let p := varithLow op sz rc d b
    ((p.1.setWidth sz.bits).setWidth 128, p.2)

/-- ⛔ ROUND-DOWN's ZERO SUM IS +0.  An exact zero sum of operands that are not both zeros is −0 under
round-down and +0 otherwise (IEEE 754 §6.3); only round-down separates this model. -/
def wrongArithCancelPlus : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    let r : BitVec 64 := (p.1.setWidth sz.bits).setWidth 64
    if op != .div && rc == 1 && r == 1 <<< (f.ew + f.mw) && !(f.isZero (d.setWidth 64) && f.isZero b) then
      (mulKeep sz d 0, p.2)
    else p

/-- ⛔ SUB AND DIV WITH THEIR OPERANDS REVERSED: the source minus, or over, the destination. -/
def wrongArithReversed : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    if op == .add then varithLow op sz rc d b
    else
      let f := simdFmt sz
      let q := if op == .sub then SoftFloat.faddsub f rc true b (d.setWidth 64)
        else SoftFloat.fdiv f rc b (d.setWidth 64)
      (mulKeep sz d q.1, q.2)

/-- ⛔ A DIVIDE BY ZERO RAISES DE AS WELL AS ZE.  SDM Vol. 1 §4.9.2 ranks divide-by-zero above the
denormal-operand exception, so a denormal dividend over zero raises ZE alone (D269, two processors). -/
def wrongArithZeroDivDE : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    if op == .div && f.isZero b then (p.1, deAlways f (d.setWidth 64) b p.2) else p

/-- ⛔ A FINITE NON-ZERO DIVIDEND OVER ZERO GIVES THE INDEFINITE.  It is ±∞ (with ZE). -/
def wrongArithZeroDivIndef : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let a := d.setWidth 64
    let p := varithLow op sz rc d b
    if op == .div && f.isZero b && !f.isZero a && !f.isNaN a && !f.isInf a then
      (mulKeep sz d ((1 <<< (f.ew + f.mw)) ||| (((1 <<< f.ew) - 1) <<< f.mw) ||| (1 <<< (f.mw - 1))), p.2)
    else p

/-- ⛔ AN OVERFLOW RAISES OE WITHOUT PE.  A masked overflow's result is inexact, so both are set. -/
def wrongArithOverflowNoPE : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let p := varithLow op sz rc d b
    (p.1, if p.2 &&& mulOE != 0 then p.2 &&& ~~~SoftFloat.fPE else p.2)

/-- ⛔ IE ON A QUIET NaN, as COMIS and MIN/MAX raise it.  ADDSD's is invalid on an SNaN only. -/
def wrongArithQuietIE : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    (p.1, if f.isNaN (d.setWidth 64) || f.isNaN b then p.2 ||| SoftFloat.fIE else p.2)

/-- ⛔ UE ON A TINY RESULT THAT IS EXACT.  Every tiny sum is exact, so add and sub never raise UE. -/
def wrongArithUEWhenExact : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    let r := p.1.setWidth 64
    (p.1, if f.expo r == 0 && f.mant r != 0 then p.2 ||| mulUE else p.2)

/-- ⛔ AN OVERFLOW IS ±∞ IN EVERY MODE.  Toward zero, and toward the other infinity, it is the largest
finite value (SDM Vol. 1 §4.9.1.4). -/
def wrongArithOverflowInf : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    if p.2 &&& mulOE != 0 then
      let r := p.1.setWidth 64
      (mulKeep sz d ((r &&& (1 <<< (f.ew + f.mw))) ||| (((1 <<< f.ew) - 1) <<< f.mw)), p.2)
    else p

/-- ⛔ 0/0 RAISES ZE INSTEAD OF IE.  It is invalid (the indefinite, IE), not a divide by zero. -/
def wrongArithZeroZeroZE : Instr → Cpu → Cpu :=
  wrongArithWith fun op sz rc d b =>
    let f := simdFmt sz
    let p := varithLow op sz rc d b
    if op == .div && f.isZero (d.setWidth 64) && f.isZero b then (p.1, SoftFloat.fZE) else p

/-! ### ⭐⭐⭐ SUB-GROUP B3 — CVTSD2SS's ARMS (D273).
Every label begins `cvtsd2ss`, so ONE filter selects all twelve.  Each swaps the narrowing conversion's
write-and-flags pair ALONE, so no landed arm's score can move.  The predictions were computed by
`hwprobe/mk_rows.py`'s `cvtsd2ss` over driveWrong's 84 states, from a pass that prints inputs only and never
reads `X86/SoftFloat.lean`, and posted before the Lean existed (09/19).

⛔ **NOTHING HERE PLANTS ±∞ OR TININESS BEFORE ROUNDING.** No pre-state holds an infinity, and no zero-free
source lands in the one band where the two tininess rules differ (D273 §1). `Tests.b3_cvtsd2ss_pins` does. -/

/-- The narrowing conversion with its write-and-flags pair swapped out: `vcvtsd2ssLow` gives `step`. -/
def wrongNarrowWith (rule : Nat → BitVec 128 → BitVec 64 → BitVec 128 × BitVec 32) (i : Instr) (s : Cpu) :
    Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vcvtsd2ss dst src =>
      let p := rule (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtsd2ssm dst ea =>
      let p := rule (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem .q (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | _ => step i s

/-- The binary32 lane `r` written over `d`'s low 32 bits, bits 127:32 kept (`vcvtsd2ssLow`'s write). -/
def narrowKeep (d : BitVec 128) (r : BitVec 64) : BitVec 128 :=
  ((d >>> 32) <<< 32) ||| ((r.setWidth 32).setWidth 128)

/-- A binary32 result that is subnormal and not zero. -/
def narrowSubnormal (r : BitVec 64) : Bool := r &&& 0x7F800000 == 0 && r &&& 0x7FFFFF != 0

/-- ⛔ MXCSR.RC IS NOT READ: every conversion rounds to nearest. -/
def wrongNarrowIgnoresRC : Instr → Cpu → Cpu :=
  wrongNarrowWith fun _ d b => vcvtsd2ssLow 0 d b

/-- ⛔ RC's TWO BITS READ IN THE WRONG ORDER, so round-down and round-up are exchanged. -/
def wrongNarrowSwapsRC : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b => vcvtsd2ssLow (if rc == 1 then 2 else if rc == 2 then 1 else rc) d b

/-- ⛔ THE CONVERSION ZEROES BITS 127:32.  Legacy SSE writes the low 32 bits only. -/
def wrongNarrowZeroesUpper : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc _ b => let p := SoftFloat.f64to32 rc b; ((p.1.setWidth 32).setWidth 128, p.2)

/-- ⛔ AN OVERFLOW IS ±∞ IN EVERY MODE.  Toward zero, and toward the other infinity, it is ±FLT_MAX. -/
def wrongNarrowOverflowInf : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := SoftFloat.f64to32 rc b
    if p.2 &&& mulOE != 0 then (narrowKeep d ((p.1 &&& 0x80000000) ||| 0x7F800000), p.2)
    else (narrowKeep d p.1, p.2)

/-- ⛔ A SUBNORMAL RESULT IS FLUSHED TO ±0, as MXCSR.FZ would, with FZ clear. -/
def wrongNarrowFlushesTiny : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := SoftFloat.f64to32 rc b
    (narrowKeep d (if narrowSubnormal p.1 then p.1 &&& 0x80000000 else p.1), p.2)

/-- ⛔ EVERY NaN BECOMES THE QNaN INDEFINITE, dropping its sign and payload. -/
def wrongNarrowIndefNaN : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := SoftFloat.f64to32 rc b
    (narrowKeep d (if SoftFloat.binary64.isNaN b then 0xFFC00000 else p.1), p.2)

/-- ⛔ A SIGNALLING NaN PASSES THROUGH UNQUIETED: its truncated payload, quiet bit clear. -/
def wrongNarrowSnanUnquieted : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := SoftFloat.f64to32 rc b
    (narrowKeep d (if SoftFloat.binary64.isSNaN b then p.1 &&& ~~~0x400000 else p.1), p.2)

/-- ⛔ A NEGATIVE VALUE THAT UNDERFLOWS TO ZERO GIVES +0.  Rounding keeps the sign: it is −0. -/
def wrongNarrowNegZeroPlus : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := SoftFloat.f64to32 rc b
    (narrowKeep d (if p.1 == 0x80000000 && !SoftFloat.binary64.isZero b then 0 else p.1), p.2)

/-- ⛔ AN OVERFLOW RAISES OE WITHOUT PE.  A masked overflow's result is inexact, so both are set. -/
def wrongNarrowOverflowNoPE : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := vcvtsd2ssLow rc d b
    (p.1, if p.2 &&& mulOE != 0 then p.2 &&& ~~~SoftFloat.fPE else p.2)

/-- ⛔ UE ON A TINY RESULT THAT IS EXACT.  With underflow masked, UE needs the result to be inexact too. -/
def wrongNarrowUEWhenExact : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let r := SoftFloat.f64to32 rc b
    let p := vcvtsd2ssLow rc d b
    (p.1, if narrowSubnormal r.1 && r.2 &&& SoftFloat.fPE == 0 then p.2 ||| mulUE else p.2)

/-- ⛔ NO DE ON A DENORMAL SOURCE.  CVTSD2SS lists Denormal, and both processors raise it (D272). -/
def wrongNarrowNoDE : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b => let p := vcvtsd2ssLow rc d b; (p.1, p.2 &&& ~~~SoftFloat.fDE)

/-- ⛔ IE ON A QUIET NaN.  CVTSD2SS is invalid on a signalling NaN only. -/
def wrongNarrowQuietIE : Instr → Cpu → Cpu :=
  wrongNarrowWith fun rc d b =>
    let p := vcvtsd2ssLow rc d b
    (p.1, if SoftFloat.binary64.isNaN b then p.2 ||| SoftFloat.fIE else p.2)

/-! ### ⭐⭐⭐ SUB-GROUP B5 — THE PACKED ARITHMETIC's ARMS (D283).
`wrongPackedWith` swaps `vparithAll` ALONE and leaves every other form to `step`, so no landed arm family's
recorded score moves when these are added: `wrongSimdWith`, which every earlier family goes through, is not
touched. The plants are the wrong models D281's rows were built to separate. Each score was predicted before
the run over driveWrong's 84 states (taken as the first 84 of the differential's 88, an assumption the reading
tests), by `hwprobe/mk_rows.py`'s `packed` in a pass that never reads `X86/SoftFloat.lean`. -/

/-- The packed arithmetic with its write-and-flags pair swapped out; every other form is `step`. -/
def wrongPackedWith (rule : VArithOp → Bool → Nat → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 32)
    (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vparith op dbl dst src =>
      let p := rule op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vparithm op dbl dst ea =>
      let a := ea.addr s nr
      if aligned16 a then
        let p := rule op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem128 a)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
      else step i s
  | _ => step i s

/-- Lane 0's own result and flags, by the scalar form's call. -/
def packedLane0 (op : VArithOp) (dbl : Bool) (rc : Nat) (a b : BitVec 128) : BitVec 64 × BitVec 32 :=
  varithCall op (if dbl then SoftFloat.binary64 else SoftFloat.binary32) rc (a.setWidth 64) (b.setWidth 64)

/-- ⛔ THE FLAGS ARE LANE 0's ALONE — the other lanes' exceptions are dropped (D281 `loud@k`). -/
def wrongPackedLane0Flags : Instr → Cpu → Cpu :=
  wrongPackedWith fun op dbl rc a b => ((vparithAll op dbl rc a b).1, (packedLane0 op dbl rc a b).2)

/-- ⛔ A NaN IN ANY LANE SUPPRESSES DE IN EVERY LANE — DE-SUPPRESS applied to the register, not the lane
(D281 `de_split`). -/
def wrongPackedGlobalDE : Instr → Cpu → Cpu :=
  wrongPackedWith fun op dbl rc a b =>
    let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
    let w := if dbl then 64 else 32
    let p := vparithAll op dbl rc a b
    let nan := (List.range (128 / w)).any fun i =>
      f.isNaN ((a >>> (w * i)).setWidth 64) || f.isNaN ((b >>> (w * i)).setWidth 64)
    (p.1, if nan then p.2 &&& ~~~SoftFloat.fDE else p.2)

/-- ⛔ THE SCALAR RULE ON A PACKED FORM: lane 0 computed, every lane above it KEPT from the destination. -/
def wrongPackedLowLane : Instr → Cpu → Cpu :=
  wrongPackedWith fun op dbl rc a b =>
    let w := if dbl then 64 else 32
    let p := packedLane0 op dbl rc a b
    (((a >>> w) <<< w) ||| ((p.1.setWidth w).setWidth 128), p.2)

/-- ⛔ MXCSR.RC IS NOT READ: every lane rounds to nearest. -/
def wrongPackedIgnoresRC : Instr → Cpu → Cpu :=
  wrongPackedWith fun op dbl _ a b => vparithAll op dbl 0 a b

/-! ### ⭐⭐⭐ SUB-GROUP B6a — CVTS?2SI's ARMS (D289).
`wrongCvt2siWith` swaps `cvt2siLow` ALONE and hands every other form to `step`, so no landed family's score moves.
Each score was predicted before the run over driveWrong's own 84 states (`run/b6a_states.lean` dumps
`preStates 0x9E3779B97F4A7C15 4`, which D283 §3 learned is not the differential's 88) by `hwprobe/mk_rows.py`'s
`cvt2si`, which never reads `X86/SoftFloat.lean`.
⛔ **A NEAREST-ONLY ARM IS NOT HERE, AND THAT IS A FINDING (D289 §2):** over those states it fails on EXACTLY the
truncation arm's 56 cases in every destination. No pre-state puts a fraction ≥ 1/2 under RC = nearest for binary64,
so no vector can tell rounding to nearest from truncation there. The kernel pins carry that distinction. -/

/-- CVTS?2SI with its rule swapped out; every other form is `step`. -/
def wrongCvt2siWith (rule : Bool → Bool → Nat → BitVec 64 → BitVec 64 × BitVec 32) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vcvt2si dbl wide dst src =>
      let p := rule dbl wide (mxcsrRC s.mxcsr) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setReg (if wide then .q else .d) dst p.1).setRip nr
  | .vcvt2sim dbl wide dst ea =>
      let p := rule dbl wide (mxcsrRC s.mxcsr) (s.readMem (if dbl then .q else .d) (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setReg (if wide then .q else .d) dst p.1).setRip nr
  | _ => step i s

/-- ⛔ THE `t` FORM'S RULE ON THE ROUNDING FORM: MXCSR.RC is not read and the lane is truncated toward zero. -/
def wrongCvt2siTruncates : Instr → Cpu → Cpu :=
  wrongCvt2siWith fun dbl wide _ b => (cvttLane dbl wide b, cvttFlags dbl wide b)

/-- ⛔ DE ON A DENORMAL SOURCE, which the SDM does not list and silicon does not raise (D287 §4). -/
def wrongCvt2siRaisesDE : Instr → Cpu → Cpu :=
  wrongCvt2siWith fun dbl wide rc b =>
    let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32
    let p := cvt2siLow dbl wide rc b
    (p.1, if f.isDenormal b then p.2 ||| SoftFloat.fDE else p.2)

/-- ⛔ REX.W IS NOT READ: the lane is rounded to an int32 whatever the destination's width. -/
def wrongCvt2siIgnoresRexW : Instr → Cpu → Cpu :=
  wrongCvt2siWith fun dbl _ rc b => cvt2siLow dbl false rc b

/-! ### ⭐⭐⭐ SUB-GROUP B6b — SQRTS?'s ARMS (D292). `wrongSqrtWith` swaps `vsqrtLow` ALONE. Each score was predicted
before the run over driveWrong's own 84 states (`run/b6b_states.lean`) by `hwprobe/mk_rows.py`'s `fsqrt`. -/

/-- SQRTS? with its write-and-flags pair swapped out; every other form is `step`. -/
def wrongSqrtWith (rule : Size → Nat → BitVec 128 → BitVec 64 → BitVec 128 × BitVec 32) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vsqrt sz dst src =>
      let p := rule sz (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vsqrtm sz dst ea =>
      let p := rule sz (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem sz (ea.addr s nr))
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | _ => step i s

/-- ⛔ MXCSR.RC IS NOT READ: every root rounds to nearest. -/
def wrongSqrtIgnoresRC : Instr → Cpu → Cpu :=
  wrongSqrtWith fun sz _ d b => vsqrtLow sz 0 d b

/-- ⛔ NO DE ON A DENORMAL SOURCE. -/
def wrongSqrtNoDE : Instr → Cpu → Cpu :=
  wrongSqrtWith fun sz rc d b => let p := vsqrtLow sz rc d b; (p.1, p.2 &&& ~~~SoftFloat.fDE)

/-- ⛔ THE BITS ABOVE THE LANE ARE ZEROED, as a VEX form with a zero source would, not KEPT. -/
def wrongSqrtZeroesUpper : Instr → Cpu → Cpu :=
  wrongSqrtWith fun sz rc d b => vsqrtLow sz rc 0 b

/-! ### ⭐⭐⭐ SUB-GROUP B7 — CVTPD2PS's ARMS (D295), predicted over driveWrong's 84 states (`run/b7_states.lean`). -/

/-- CVTPD2PS with its write-and-flags pair swapped out; every other form is `step`. -/
def wrongCvtpd2psWith (rule : Nat → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 32) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vcvtpd2ps dst src =>
      let p := rule (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vcvtpd2psm dst ea =>
      let a := ea.addr s nr
      if aligned16 a then
        let p := rule (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem128 a)
        s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
      else step i s
  | _ => step i s

/-- ⛔ MXCSR.RC IS NOT READ. -/
def wrongCvtpd2psIgnoresRC : Instr → Cpu → Cpu :=
  wrongCvtpd2psWith fun _ _ b => vcvtpd2psAll 0 b

/-- ⛔ BITS 127:64 OF THE DESTINATION ARE KEPT, not zeroed. -/
def wrongCvtpd2psKeepsUpper : Instr → Cpu → Cpu :=
  wrongCvtpd2psWith fun rc d b => let p := vcvtpd2psAll rc b; (((d >>> 64) <<< 64) ||| p.1, p.2)

/-- ⛔ ONLY LANE 0 IS NARROWED; the second binary32 lane is left zero. -/
def wrongCvtpd2psLane0 : Instr → Cpu → Cpu :=
  wrongCvtpd2psWith fun rc _ b => let p := vcvtpd2psAll rc b; (p.1 &&& 0xFFFFFFFF, p.2)

/-- ⛔ `movdqu` APPLIES THE ALIGNMENT CHECK TOO — i.e. a model that made both
mnemonics fault. This is the arm `movdqu_load_unal` exists for: it is the only
vector in the table at an address that is not 16-byte aligned, so without it this
wrong model would be indistinguishable from the right one. -/
def wrongVmovduAlsoAligns (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vload _ d ea => step ⟨.vload .dqa d ea, i.len⟩ s
  | .vstore _ ea r => step ⟨.vstore .dqa ea r, i.len⟩ s
  | _ => step i s

/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 5 — the wrong models for MOVD/MOVQ.

All three are about ZEROING, because that is all these forms do beyond moving
bits, and each one is bit-identical to the right model whenever the bits it fails
to clear were already zero — which is exactly why batch 0's XMM pre-state pattern
is deliberately non-zero and non-constant. -/

/-- ⛔ `movd`/`movq` INTO an XMM register MERGE instead of clearing: the bits
above the written width keep whatever the destination held. ⚠️ THIS IS EXACTLY
THE DEFECT ACL2 x86isa HAS (D93) — which is why it is planted against the Lean
model rather than the oracle, and why `driveWrong` passes an EMPTY divergence
list: a declared oracle divergence must never excuse a planted bug. -/
def wrongVmovgPreservesUpper (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovg true sz x r =>
      let old := s.getXmm x
      let v := (s.getReg sz r).setWidth 128
      let keep : BitVec 128 := old &&& (BitVec.allOnes 128 <<< (sz.bits))
      (s.setXmm x (v ||| keep)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ `movq %xmm1,%xmm0` behaves like `movdqa` — it copies all 128 bits instead
of moving the low quadword and ZEROING the upper one. -/
def wrongVmovqCopiesAll (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovq dst src => (s.setXmm dst (s.getXmm src)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ `movd %xmm0,%ecx` writes 32 bits WITHOUT zero-extending, preserving the
GPR's upper half — the `.d`-width mistake this model has caught before in the
scalar forms, now on the other side of the register-file boundary. -/
def wrongVmovgFromXNoZeroExtend (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovg false sz x r =>
      if sz == .d then
        let old := s.getReg .q r
        let lo := (s.getXmm x).setWidth 64 &&& 0xFFFFFFFF
        (s.setReg .q r ((old &&& 0xFFFFFFFF00000000) ||| lo)).setRip
          (s.rip + BitVec.ofNat 64 i.len)
      else step i s
  | _ => step i s

/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 11 — the wrong models for the MOVE FAMILY.

⛔⛔ THE FIRST TWO ARE THE BATCH, AND THEY POINT IN OPPOSITE DIRECTIONS.
`movss`/`movsd` PRESERVE the destination's upper bits from a register and CLEAR
them from memory, so there are exactly two ways to be wrong by being consistent —
always merge, or always zero — and each is bit-identical to this model on HALF
the vectors.  A gate that planted only one of them would report a green that
means "this model is not the other one", which is not the claim.

⚠️ AND BOTH ARE ALSO INDISTINGUISHABLE FROM THE RIGHT MODEL AT ANY PRE-STATE
WHOSE DESTINATION XMM REGISTER IS ZERO.  That is a property of the PRE-STATES,
not of the model, and the caught-counts below are what measure it — batch 0's
deliberately non-zero pattern is the reason there is anything to count. -/

/-- ⛔ THE SCALAR MOVE ZEROES WHAT IT SHOULD PRESERVE: `movss %xmm1,%xmm0` clears
bits 127:32 instead of leaving them.  This is `vmovq`'s rule applied to a form
that does not have it — the mistake five previous batches of "XMM writes clear
the rest" make natural. -/
def wrongVmovsZeroesUpper (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovs sz d s' =>
      (s.setXmm d (((s.getXmm s').setWidth sz.bits).setWidth 128)).setRip
        (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ AND THE OPPOSITE: the scalar LOAD merges into the destination instead of
clearing it — the SDM's register clause applied to its memory clause.  ⚠️ This is
the direction a reader is LESS likely to plant, because "a load overwrites the
register" feels obviously true; what it overwrites is the whole point. -/
def wrongVmovsldMergesUpper (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovsld sz d ea =>
      let a := ea.addr s (s.rip + BitVec.ofNat 64 i.len)
      let keep := ((s.getXmm d) >>> sz.bits) <<< sz.bits
      let low  := ((s.readMem sz a).setWidth sz.bits).setWidth 128
      (s.setXmm d (keep ||| low)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ THE SCALAR MOVE IGNORES ITS REGISTER FIELDS — every `movss`/`movsd`
between registers moves xmm1 into xmm0.  ⚠️ `movss_x4x5` and `movsd_x4x5` exist
FOR this arm, and batch 5 is why they exist BEFORE the run rather than after it:
with only x0←x1 vectors this wrong model is bit-identical to the right one and
the arm would report a green about operands nothing decoded. -/
def wrongVmovsFixedRegisters (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovs sz _ _ => step ⟨.vmovs sz .x0 .x1, i.len⟩ s
  | _ => step i s

/-- ⛔ THE SCALAR MOVE USES THE WRONG WIDTH — `movss` moves 64 bits and `movsd`
32.  ⚠️ Without this arm the two mnemonics are distinguished only by a `Size`
field nothing reads back: a model that collapsed them would agree with this one
wherever the source's bits 63:32 happened to match the destination's. -/
def wrongVmovsWidthSwapped (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovs sz d s' => step ⟨.vmovs (if sz == .d then .q else .d) d s', i.len⟩ s
  | .vmovsld sz d ea => step ⟨.vmovsld (if sz == .d then .q else .d) d ea, i.len⟩ s
  | .vmovsst sz ea r => step ⟨.vmovsst (if sz == .d then .q else .d) ea r, i.len⟩ s
  | _ => step i s

/-- ⛔ THE SCALAR STORE WRITES THE WHOLE REGISTER — 16 bytes where the SDM says 4
or 8.  The bytes above the lane in the memory window are `baseMem`'s, non-zero
and all distinct, so an over-wide store differs in every pre-state. -/
def wrongVmovsstStoresAll (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vmovsst _ ea r =>
      let a := ea.addr s (s.rip + BitVec.ofNat 64 i.len)
      (s.writeMem128 a (s.getXmm r)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ⛔ `movaps` APPLIES NO ALIGNMENT CHECK — i.e. a model that read `VMovKind`'s
new members as unaligned by default.  ⚠️ THIS ARM CANNOT FIRE, AND IT IS NOT IN
THE LIST BELOW FOR EXACTLY THAT REASON: there is no unaligned `movaps` vector,
because the oracle does not implement the check (D91), so the arm would be a
permanently-silent entry in an inventory whose whole value is that every entry
fires.  The rule is carried by `vload_unaligned_faults`, which is now stated over
`k.aligned` and therefore covers `movaps` as well as `movdqa`.  ⇒ The comment
above `wrongVmovduAlsoAligns` said this once for two mnemonics; it says it for
four now, and the theorem that replaced the arm grew with them. -/

/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 7 — the wrong models for the UNPACK group.

Both are about WHICH BITS, not about arithmetic — an unpack computes nothing, it
only chooses. -/

/-- ⛔ `punpckl` reads the HIGH half of each operand and `punpckh` the LOW one.
⚠️ THIS ARM MEASURES SOMETHING ABOUT THE PRE-STATES, not only about the model:
`punpckl` and `punpckh` read DISJOINT halves, so any pre-state whose two halves
happened to agree could not tell them apart. If this arm fires in far fewer cases
than the others, that is a fact about the XMM pattern and not about the rule. -/
def wrongUnpackHalf (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vbin k d s' =>
      let k' : VBinKind := match k with
        | .unpcklb => .unpckhb | .unpcklw => .unpckhw
        | .unpckld => .unpckhd | .unpcklq => .unpckhq
        | .unpckhb => .unpcklb | .unpckhw => .unpcklw
        | .unpckhd => .unpckld | .unpckhq => .unpcklq
        -- ⛔⛔ P2 BATCH 37 — THE FOUR NEW SPELLINGS ARE FLIPPED HERE TOO, and
        -- adding them is not cosmetic.  The catch-all below would have taken
        -- them, so this arm would have been SELECTED for the four new vectors
        -- (their mnemonics contain `unpck`), RUN, and been bit-identical to the
        -- good model on every one — scoring 0 and reading exactly like an arm
        -- that was exercised and found nothing.  ⇒ 🔑 a catch-all is where a new
        -- member goes to be silently exempted from the gate that covers its
        -- family. [[feedback-a-declared-list-inherits-its-default]]
        -- [[feedback-an-implied-assertion-is-not-a-second-gate]]
        | .unpcklps => .unpckhps | .unpckhps => .unpcklps
        | .unpcklpd => .unpckhpd | .unpckhpd => .unpcklpd
        | other => other
      step ⟨.vbin k' d s', i.len⟩ s
  | _ => step i s

/-- ⛔ THE ORDER WITHIN EACH PAIR IS REVERSED — source lane low, destination lane
high. The SDM and objdump both give destination first
(`xmm0 = xmm0[0],xmm1[0],…`), and this is the mistake a reader makes by reading
the AT&T operand order instead of the operation's. -/
def wrongUnpackOrder (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vbin k d s' =>
      match k with
      -- ⛔ P2 BATCH 37 adds the four spellings HERE TOO.  This match names its
      -- members and falls to `| _ => step i s` — the GOOD model — so an omitted
      -- kind is not a compile error but a silently inert arm, the same defect as
      -- `wrongUnpackHalf`'s catch-all one screenful up and found by grepping for
      -- the shape rather than by noticing it.
      -- [[feedback-naming-a-defect-is-not-finding-its-siblings]]
      | .unpcklb | .unpcklw | .unpckld | .unpcklq
      | .unpckhb | .unpckhw | .unpckhd | .unpckhq
      | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd =>
          -- swap the two operands: `vunpack` puts its FIRST argument low
          (s.setXmm d (vbinApply k (s.getXmm s') (s.getXmm d))).setRip
            (s.rip + BitVec.ofNat 64 i.len)
      | _ => step i s
  | _ => step i s

/-! ### ⭐⭐⭐ P2 BATCH 37 — the wrong models for the TWO-SOURCE shuffles.

Both share the substring `Shufp`, so ONE filter selects them (D117).  Each is a
different way to get "reads both operands" wrong, and both are bit-identical to
the real model on any state where the two operands agree — which is why the
pre-states matter and why `s_shufp`'s two registers share no lane value. -/

/-- ⛔⛔ EVERY LANE FROM THE SOURCE — i.e. the model in which `shufps` is `pshufd`
with a wider selector, and the destination is written without being read.

⭐ THIS IS THE DESIGN D167 REFUSED, PLANTED SO THE REFUSAL IS TESTED RATHER THAN
ASSERTED.  Putting these two mnemonics on `VShufKind` would have produced exactly
this function, and no theorem in the tree would have contradicted it — the roster
`note` would have said "two from each operand" while the code read one. -/
def wrongShufpAllFromSource (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vshufp k dst src sel =>
      let v := s.getXmm src
      (s.setXmm dst (vshufpApply k v v sel)).setRip (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-- ⛔ THE OPERANDS EXCHANGED: lanes 0-1 taken from the SOURCE and 2-3 from the
DESTINATION.  `vshufpsAux`'s `if i < 2 then a else b` is the single line that
decides this, and `shufps_is_not_its_operand_swap` is its theorem — the arm is
what says the DIFFERENTIAL can see it too, at the pre-states the table has. -/
def wrongShufpOperandSwap (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vshufp k dst src sel =>
      (s.setXmm dst (vshufpApply k (s.getXmm src) (s.getXmm dst) sel)).setRip
        (s.rip + BitVec.ofNat 64 i.len)
  | _ => step i s

/-! ### ⭐⭐⭐ P2 VECTOR WAVE, BATCH 0 — the harness's own red arm

⛔ THIS BATCH ADDS NO SEMANTICS, SO ITS ARM CANNOT BE A WRONG RULE.  Nothing in
the roster writes a vector register; what the batch claims is that the CHANNEL
exists and is compared, and the only way to test a channel with nothing flowing
through it is to push something through it deliberately.

⇒ The arm CLOBBERS one XMM register on every step.  If it is caught, the sixteen
new fields are genuinely being read, rendered, transported to the oracle,
rendered again on the far side and diffed.  If it were not caught — and before
this batch it could not have been, because the field did not exist — then a P2
vector run would have reported `unexplained=0` about a region nobody looked at.

⚠️ IT PICKS xmm3 AND NOT xmm0, deliberately: `xmm0` is the register a
half-initialised file is most likely to have right by accident, and the first
element of a walk is the one an off-by-one still reaches. -/
def wrongXmmClobbered (i : Instr) (s : Cpu) : Cpu :=
  (step i s).setXmm .x3 0

/-- ⭐⭐ ROW 77 STEP b (D401) — THE MMX CHANNEL'S OWN RED ARMS, one per new kind of key. No form in
the roster writes the MMX file yet, so by D27 the channel watches a constant per case, and these
arms are its only teeth: a register (mm3), the tag word, and TOP. Each must be CAUGHT in the
record before the first MMX form is written. -/
def wrongMmxClobbered (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  { t with mmx := { t.mmx with mm3 := 0 } }

/-- The x87 tag word written as all-VALID (0), what every MMX form but EMMS writes, on a form
that is not MMX. The pre-state tag is 0xFFFF, so every case shows it. -/
def wrongFpTagClobbered (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  { t with mmx := { t.mmx with fpTag := 0 } }

/-- TOP forced to 0 on a form that is not MMX. It shows only where the pre-state's TOP
(`fseed % 8`) is non-zero, which is why `mmxPattern` sweeps it. -/
def wrongFpTopClobbered (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  { t with mmx := { t.mmx with fpTop := 0 } }

/-- ⭐⭐ D402 ARM 1 — `movd r32, mm` MERGES into the MMX register instead of zero-extending:
bits 63:32 of the destination are kept. Caught because `mmxPattern`'s registers are non-zero there. -/
def wrongMmovdMerges (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmovg true .d m r =>
      let keep := ((s.getMm m) >>> 32) <<< 32
      (s.setMm m (keep ||| ((s.getReg .d r).setWidth 32).setWidth 64)).setRip nr
  | _ => step i s

/-- D402 ARM 2 — `movd mm, r32` MERGES into the 64-bit GPR instead of zero-extending it. -/
def wrongMmovdFromMerges (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmovg false .d m r =>
      let keep := ((s.getReg .q r) >>> 32) <<< 32
      ((s.setReg .q r (keep ||| ((s.getMm m).setWidth 32).setWidth 64)).mmxTouch).setRip nr
  | _ => step i s

/-- D402 ARM 3 — an MMX LOAD that forgets the x87 side effect (tag and TOP left as they were). -/
def wrongMmxLoadNoTouch (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match i.op with
  | .mmovg true .. | .mmovgld .. | .mmovqld .. | .mmovq .. | .mmbin .. | .mmbinm .. => { t with mmx := { t.mmx with fpTag := s.mmx.fpTag, fpTop := s.mmx.fpTop } }
  | _ => t

/-- D402 ARM 4 — an MMX STORE that leaves the x87 state alone: x86isa's behaviour at the pin
(D402 §1). An arm, so a run shows these vectors tell the model and that behaviour apart; which one
is right is silicon's question (D402 §2.2), not this arm's. -/
def wrongMmxStoreNoTouch (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match i.op with
  | .mmovg false .. | .mmovgst .. | .mmovqst .. => { t with mmx := { t.mmx with fpTag := s.mmx.fpTag, fpTop := s.mmx.fpTop } }
  | _ => t

/-- D402 ARM 5 — `movq mm, mm` copies its DESTINATION (a no-op that still touches x87). -/
def wrongMmovqReadsDst (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmovq dst _ => (s.setMm dst (s.getMm dst)).setRip nr
  | _ => step i s

/-- ⭐⭐ D404 d1 ARM 1 — an MMX low unpack that consumes the HIGH halves (bits 63:32) of both operands: the 64-bit
analogue of reading the wrong half, and the mistake D404 §1 says the high unpacks would make under reuse. -/
def wrongMmxUnpackHigh (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let hiOf (v : BitVec 64) : BitVec 128 := (v >>> 32).setWidth 128
  match i.op with
  | .mmbin k dst src =>
      if k == .unpcklb || k == .unpcklw || k == .unpckld then
        (s.setMm dst ((vbinApply k (hiOf (s.getMm dst)) (hiOf (s.getMm src))).setWidth 64)).setRip nr
      else step i s
  | _ => step i s

/-- D404 d1 ARM 2 — MMX `pandn` complements the SOURCE instead of the destination. -/
def wrongMmxAndnSource (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmbin .andn dst src => (s.setMm dst ((s.getMm dst) &&& ~~~(s.getMm src))).setRip nr
  | _ => step i s

/-- ⭐⭐ D405 ARM — an MMX SATURATING form that WRAPS instead (paddsw as paddw, psubsw as psubw, psubus{b,w} as
psub{b,w}): the plausible wrong model for four of the seven twins. -/
def wrongMmxSatWraps (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let wrapOf : VBinKind → Option VBinKind
    | .addsw => some .addw | .subsw => some .subw | .subusb => some .subb | .subusw => some .subw
    -- ⭐ D409 prediction 2: paddus* WRAPPING.
    | .addusb => some .addb | .addusw => some .addw | _ => none
  match i.op with
  | .mmbin k dst src =>
      match wrapOf k with
      | some w => (s.setMm dst (mmxApply w (s.getMm dst) (s.getMm src))).setRip nr
      | none => step i s
  | _ => step i s

/-- ⭐⭐ D404 d2 ARM (D404 §2 prediction 2) — the high unpacks and the pack built by the REUSE rule that D404 §1 says does
not reach them: low64(XMM(zext a, zext b)). It reads zeros as the high halves, and drops the source from the pack. -/
def wrongMmxReuseXmm (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let reuse (k : VBinKind) (a b : BitVec 64) : BitVec 64 := (vbinApply k (a.setWidth 128) (b.setWidth 128)).setWidth 64
  -- ⭐ D409 prediction 2: packssdw and packsswb by the reuse rule too (they take packuswb's placement).
  let high (k : VBinKind) : Bool := k == .unpckhb || k == .unpckhw || k == .unpckhd || k == .packuswb
    || k == .packssdw || k == .packsswb
  match i.op with
  | .mmbin k dst src => if high k then (s.setMm dst (reuse k (s.getMm dst) (s.getMm src))).setRip nr else step i s
  | .mmbinm k dst ea =>
      if high k then (s.setMm dst (reuse k (s.getMm dst) (s.readMem .q (ea.addr s nr)))).setRip nr else step i s
  | _ => step i s

/-- D404 d1 ARM 3 — a packed MMX operation that ignores its DESTINATION operand (computes as if it were zero). -/
def wrongMmxIgnoresDst (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmbin k dst src =>
      if k.mmxTaken then (s.setMm dst ((vbinApply k 0 ((s.getMm src).setWidth 128)).setWidth 64)).setRip nr
      else step i s
  | _ => step i s

/-- ⭐ D409 ARM — `paddsb`/`psubsb` that saturate UNSIGNED (as `paddusb`/`psubusb`): the signedness of the saturation is
what separates the two pairs, and they agree wherever no lane saturates. -/
def wrongMmxSignedSatUnsigned (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let unsOf : VBinKind → Option VBinKind
    | .addsb => some .addusb | .subsb => some .subusb | _ => none
  match i.op with
  | .mmbin k dst src =>
      match unsOf k with
      | some u => (s.setMm dst (mmxApply u (s.getMm dst) (s.getMm src))).setRip nr
      | none => step i s
  | .mmbinm k dst ea =>
      match unsOf k with
      | some u => (s.setMm dst (mmxApply u (s.getMm dst) (s.readMem .q (ea.addr s nr)))).setRip nr
      | none => step i s
  | _ => step i s

/-- ⭐ D409 ARM — an MMX signed pack with its operands' roles SWAPPED (the source's half low): the order is the content of
every pack, and a model that read it from the operand list rather than the SDM would write this. -/
def wrongMmxPackSwapped (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let pack (k : VBinKind) : Bool := k == .packssdw || k == .packsswb
  match i.op with
  | .mmbin k dst src =>
      if pack k then (s.setMm dst (mmxApply k (s.getMm src) (s.getMm dst))).setRip nr else step i s
  | .mmbinm k dst ea =>
      if pack k then (s.setMm dst (mmxApply k (s.readMem .q (ea.addr s nr)) (s.getMm dst))).setRip nr else step i s
  | _ => step i s

/-! ⭐ D409's ARM `wrongXmmGateComputes` (an XMM form of a kind `xmmTaken` does not name computes instead of refusing) was
RETIRED at D419 §8 with the gate vectors it was caught on, when D419 named D409's five and left no `false` kind. Later
batches added five `false` kinds (`.shufb` D423, `.permilps` D431, `.cmpgtq`/`.maxsb`/`.cmpeqq` D441); the gate
(`xmmTaken` exhaustive) and its theorem (`step_vbin_not_xmm_taken`) stay live for them. -/

/-- ⭐⭐ D406 ARM (a) — an MMX shift by immediate that takes its count MODULO the lane width instead of saturating. -/
def wrongMmxShiftModulo (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmshifti op w dst cnt =>
      (s.setMm dst ((vshiftApply op w ((s.getMm dst).setWidth 128) (cnt.toNat % w.bits)).setWidth 64)).setRip nr
  | _ => step i s

/-- D406 ARM (b) — MMX `psraw`/`psrad` filling ZEROS (the logical shift) where the lane's sign bit belongs. -/
def wrongMmxSraZeroFill (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmshifti .sra w dst cnt =>
      (s.setMm dst ((vshiftApply .srl w ((s.getMm dst).setWidth 128) cnt.toNat).setWidth 64)).setRip nr
  | _ => step i s

/-- D406 ARM (c) — an MMX shift that forgets the x87 side effect (tag and TOP left as they were). -/
def wrongMmxShiftNoTouch (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match i.op with
  | .mmshifti .. => { t with mmx := { t.mmx with fpTag := s.mmx.fpTag, fpTop := s.mmx.fpTop } }
  | _ => t

/-- D406 ARM (d) — an MMX word or dword shift applied to the whole 64-bit register as ONE lane. -/
def wrongMmxShiftOneLane (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmshifti op w dst cnt =>
      if w == .w64 then step i s
      else
        let c := if cnt.toNat ≥ w.bits then 64 else cnt.toNat
        (s.setMm dst ((vshiftApply op .w64 ((s.getMm dst).setWidth 128) c).setWidth 64)).setRip nr
  | _ => step i s

/-- ⭐⭐ D416 — the pieces of an MMX shift by a register or m64 count: kind, width, destination, and the 64-bit count; `none` for
every other op. Each D416 arm below changes ONE thing about how the count is read or applied, and shares the rest. -/
def d416Count (i : Instr) (s : Cpu) : Option (VShiftOp × VShiftW × MmReg × BitVec 64) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mmshiftx op w dst src => some (op, w, dst, s.getMm src)
  | .mmshiftm op w dst ea => some (op, w, dst, s.readMem .q (ea.addr s nr))
  | _ => none

/-- D416 — the model's result for a D416 form at a given count (no encodability check: the arms run only on the vectors). -/
def d416Apply (i : Instr) (s : Cpu) (op : VShiftOp) (w : VShiftW) (dst : MmReg) (cnt : Nat) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  (s.setMm dst ((vshiftApply op w ((s.getMm dst).setWidth 128) cnt).setWidth 64)).setRip nr

/-- D416 ARM (a) — the count read from its low BYTE, the immediate form's width. -/
def wrongMmxShiftCountLowByte (i : Instr) (s : Cpu) : Cpu :=
  match d416Count i s with
  | some (op, w, d, c) => d416Apply i s op w d (c.setWidth 8).toNat
  | none => step i s

/-- D416 ARM (b) — the count taken MODULO the lane width instead of saturating. -/
def wrongMmxShiftCountModulo (i : Instr) (s : Cpu) : Cpu :=
  match d416Count i s with
  | some (op, w, d, c) => d416Apply i s op w d (c.toNat % w.bits)
  | none => step i s

/-- D416 ARM (c) — psraw/psrad by a register or m64 count filling ZEROS. -/
def wrongMmxShiftCountSraZeroFill (i : Instr) (s : Cpu) : Cpu :=
  match d416Count i s with
  | some (.sra, w, d, c) => d416Apply i s .srl w d c.toNat
  | _ => step i s

/-- D416 ARM (d) — the count read from the DESTINATION (the operands' roles swapped). At a saturating count in both registers the
two readings agree, so this arm is read on the memory vectors (`mm2`), where shiftCountStates' first state puts the count at 3. -/
def wrongMmxShiftCountFromDest (i : Instr) (s : Cpu) : Cpu :=
  match d416Count i s with
  | some (op, w, d, _) => d416Apply i s op w d (s.getMm d).toNat
  | none => step i s

/-- D416 ARM (f) — the count read from its low 32 bits. SEALED AS "NOT CAUGHT" (D416 §7 3′) and REFUTED before it ran: the m64
count mirrors RCX, and the adversarial pre-states put 2^63 and 2^32-sized values there (low 32 bits under w), so it is read on the
memory vectors (`mm2`). An independent computation of the SDM rule over the case file found 64 differing cases (D416 §9). -/
def wrongMmxShiftCountLow32 (i : Instr) (s : Cpu) : Cpu :=
  match d416Count i s with
  | some (op, w, d, c) => d416Apply i s op w d (c.setWidth 32).toNat
  | none => step i s

/-- D416 ARM (e) — an MMX shift by a register or m64 count that forgets the x87 side effect. -/
def wrongMmxShiftCountNoTouch (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match i.op with
  | .mmshiftx .. | .mmshiftm .. => { t with mmx := { t.mmx with fpTag := s.mmx.fpTag, fpTop := s.mmx.fpTop } }
  | _ => t

/-- ⛔⛔ P2 BATCH 14, ARM 1 — THE PERMUTE'S FIELD ORDER REVERSED.  Destination
lane `j` takes the immediate's field `3-j` instead of field `j`.

⚠️ THIS IS THE ONE MISTAKE THE GROUP INVITES, because the SDM prints the fields
most-significant-first (`ORDER[7:6]`, `ORDER[5:4]`, `ORDER[3:2]`, `ORDER[1:0]`)
while the LANES it assigns them to run least-significant-first.  A reader
transcribing the pseudocode top to bottom writes exactly this.
⚠️ AND IT IS INVISIBLE AT A PALINDROMIC SELECTOR — `$0x1b` is a reversal, so the
wrong model returns the IDENTITY there rather than a scrambled register, which
looks like a plausible answer.  `$0x93` is in the table for that reason. -/
def wrongVshufReversedFields (i : Instr) (s : Cpu) : Cpu :=
  let rev (sel : BitVec 8) : BitVec 8 :=
    ((sel &&& 3) <<< 6) ||| (((sel >>> 2) &&& 3) <<< 4)
      ||| (((sel >>> 4) &&& 3) <<< 2) ||| ((sel >>> 6) &&& 3)
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vshuf k dst src sel =>
      (s.setXmm dst (vshufApply k (s.getXmm src) (rev sel))).setRip nr
  | .vshufm k dst ea sel =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (vshufApply k (s.readMem128 a) (rev sel))).setRip nr
  | _ => step i s

/-- ⛔⛔ P2 BATCH 14, ARM 2 — THE PERMUTE AS A READ-MODIFY-WRITE.  It permutes the
DESTINATION instead of the source, which is the shape every packed constructor
before this batch has (`vbin`, `vshifti`, `vshiftx` all read `dst`).

⚠️ BIT-IDENTICAL TO THE RIGHT MODEL ON ANY VECTOR WHOSE DESTINATION ALREADY HOLDS
ITS SOURCE — and every register vector in this repository before batch 5 was
`x0 ← x1`, which is not that, but is one small step from it.  `pshufd_x2x3` and
the memory forms are what separate them. -/
def wrongVshufPermutesInPlace (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vshuf k dst _ sel =>
      (s.setXmm dst (vshufApply k (s.getXmm dst) sel)).setRip nr
  | _ => step i s

/-- ⛔⛔⛔ P2 BATCH 14, ARM 3 — `pshuflw`/`pshufhw` PERMUTING ALL EIGHT WORDS.
This is the `vlanes` reflex written out: derive the lane count from the WIDTH
(`128 / 16 = 8`) rather than from the SELECTOR (`8 / 2 = 4`), and apply the same
four 2-bit fields twice, once to each half.

⛔ It destroys exactly the half the SDM says to copy through, and it leaves
`pshufd` — where `128 / 32` and `8 / 2` are both 4 — COMPLETELY UNTOUCHED.  So an
arm that only ran `pshufd` vectors would pass this model, which is the reason the
word forms carry vectors of their own rather than riding on the doubleword's. -/
def wrongVshufWholeRegisterWords (i : Instr) (s : Cpu) : Cpu :=
  let both (src : BitVec 128) (sel : BitVec 8) : BitVec 128 :=
    vselect 16 src sel.toNat 0 ||| vselect 16 src sel.toNat 4
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vshuf k dst src sel =>
      match k with
      | .d => step i s
      | _ => (s.setXmm dst (both (s.getXmm src) sel)).setRip nr
  | .vshufm k dst ea sel =>
      match k with
      | .d => step i s
      | _ =>
        let a := ea.addr s nr
        if !aligned16 a then step i s
        else (s.setXmm dst (both (s.readMem128 a) sel)).setRip nr
  | _ => step i s

/-- ⭐⭐⭐ P2 BATCH 15, THE ARM D91 RECORDED AS IMPOSSIBLE — a packed binary
operation that IGNORES its 16-byte alignment requirement.

⛔ D91 wrote: *"`movdqa` ignores its alignment requirement` cannot be caught by
any vector that can exist, and an arm no vector can distinguish is not a weak
test but a FALSE ENTRY in the gate's own inventory."* That was true, and it was
true of every alignment rule in this repository for nine batches.

⭐ It stops being true here for three of the nineteen. `pand_m_unal`,
`por_m_unal` and `pxor_m_unal` are addresses at which BOTH models refuse — and a
model that executes instead disagrees in `refused`, which `classify` reports in
the `refusal` class (D33's channel). ⚠️ THIS ARM IS WHAT PRICES THOSE THREE
VECTORS: two sides refusing looks exactly like two sides broken, and without a
planted model that does NOT refuse, their agreement would be silence
([[a-refusing-form-needs-a-refuse-always-control]]).

⚠️ It reports in `refused` and not in `xmm0`, because at an unaligned address the
wrong model WRITES where the right one halts — and it is the halt, not the value,
that the vectors are testing. -/
def wrongVbinmIgnoresAlignment (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      (s.setXmm dst (vbinApply k (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⭐⭐⭐ D478 (record 58): the four constructors whose aligned branch D478's six unaligned vectors reach, each with its
16-byte check removed, so the branch's own body runs at any address. They report in `refused`, as
`wrongVbinmIgnoresAlignment` does: at 0x2008 the right model halts and these write. Every other memory vector of the
four is aligned, so each plant disagrees on its own vectors' rows alone (D478 P4). -/
def wrongVparithmIgnoresAlignment (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vparithm op dbl dst ea =>
      let a := ea.addr s nr
      let p := vparithAll op dbl (mxcsrRC s.mxcsr) (s.getXmm dst) (s.readMem128 a)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | _ => step i s

/-- D478: SQRTPS m128 with its 16-byte check removed (see `wrongVparithmIgnoresAlignment`). -/
def wrongVsqrtpsmIgnoresAlignment (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vsqrtpsm dst ea =>
      let a := ea.addr s nr
      let p := vsqrtpsAll (mxcsrRC s.mxcsr) (s.readMem128 a)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | _ => step i s

/-- D478: CVTPD2PS m128 with its 16-byte check removed (see `wrongVparithmIgnoresAlignment`). -/
def wrongVcvtpd2psmIgnoresAlignment (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vcvtpd2psm dst ea =>
      let a := ea.addr s nr
      let p := vcvtpd2psAll (mxcsrRC s.mxcsr) (s.readMem128 a)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | _ => step i s

/-- D478: the PACKED compares' m128 with its 16-byte check removed; the scalar form (no alignment rule) is `step`'s. -/
def wrongVcmpmIgnoresAlignment (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vcmpm false dbl p dst ea =>
      let a := ea.addr s nr
      let r := cmpAll dbl (p.setWidth 5) (s.getXmm dst) (s.readMem128 a)
      s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
  | _ => step i s

/-- ⭐⭐ D600 (record 59): LEA with its effective address read through a wrong `g`. LEA writes `Ea.offset` whole, so a
slip in the base, the index, the scale or the displacement is a different RAX with no memory to be mapped. `step` itself
runs on the altered instruction, so nothing here copies the model. Every plant of this group reports in `rax`. -/
def wrongLeaEa (g : Ea → Ea) (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .lea sz dst ea => step { i with op := .lea sz dst (g ea) } s
  | _ => step i s

/-- D600: an index's scale `a` read as `b` (see `wrongLeaEa`). Before record 59 one vector's LEA had an index, at scale
4, so for `a` = 1, 2 and 8 the plant passed the whole table. -/
def eaScaleReadAs (a b : Scale) (ea : Ea) : Ea :=
  if ea.index.isSome && ea.scale == a then { ea with scale := b } else ea

/-- D600: the index dropped (see `wrongLeaEa`). -/
def eaNoIndex (ea : Ea) : Ea := { ea with index := none, ripWf := fun h => ⟨(ea.ripWf h).1, rfl⟩ }

/-- D600: the base dropped (see `wrongLeaEa`). -/
def eaNoBase (ea : Ea) : Ea := { ea with base := none, ripWf := fun h => ⟨rfl, (ea.ripWf h).2⟩ }

/-- D600: the displacement dropped beside an index (see `wrongLeaEa`). -/
def eaNoDispBesideIndex (ea : Ea) : Ea := if ea.index.isSome then { ea with disp := 0 } else ea

/-- D600: the base and the index exchanged where an address has both (see `wrongLeaEa`). -/
def eaBaseIndexSwapped (ea : Ea) : Ea :=
  if ea.base.isSome && ea.index.isSome then
    { ea with base := ea.index, index := ea.base, ripWf := fun h => (ea.ripWf h).symm } else ea

/-- ⭐ D600 §7 (record 59): a MEMORY ACCESS whose index scale `a` is misread. `step` runs with the index register moved by the
misreading's own ratio `f` (1 as 2, 2 as 4 and 4 as 8 double it; 8 as 4 halves it), which is the address the wrong scale gives, and
the register is put back after the step. No vector reads its index register as data or writes it, so nothing else moves. LEA is not
here: it has no memory operand, and `wrongLeaEa` reads it. -/
def wrongAccessScale (a : Scale) (f : BitVec 64 → BitVec 64) (i : Instr) (s : Cpu) : Cpu :=
  let idx := (opOperands i.op).filterMap fun o =>
    match o with
    | .mem e => if e.scale == a then e.index else none
    | _ => none
  match idx with
  | x :: _ => (step i (s.setReg .q x (f (s.regs.get x)))).setReg .q x (s.regs.get x)
  | [] => step i s

/-- ⛔⛔ P2 BATCH 15, ARM 2 — THE OPERANDS SWAPPED. `vbinApply k dst mem` becomes
`vbinApply k mem dst`.

⚠️ INVISIBLE AT ELEVEN OF THE NINETEEN. `pand`/`por`/`pxor` and the eight
add/subtract... no: the ELEVEN that commute are the three bitwise and the four
adds, four of them — `psub*` does not commute and neither does an unpack, whose
`a` argument is the DESTINATION and takes the low lane of every pair. So the arm
is caught only by `psub*` and `punpck*`, which is twelve of the nineteen vectors,
and that is the number to read: an arm caught by a MINORITY of a group's vectors
is one whose group needed those vectors. -/
def wrongVbinmOperandsSwapped (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (vbinApply k (s.readMem128 a) (s.getXmm dst))).setRip nr
  | _ => step i s

/-- ⛔⛔⛔ P2 BATCH 34, ARM 1 — `ANDN` COMPLEMENTS ITS SOURCE INSTEAD OF ITS
DESTINATION: `a &&& (~~~b)` where the SDM says `(NOT DEST) AND SRC`.

⚠️ THIS IS NOT A STRAWMAN — it is what the mnemonic reads like. "AND NOT" puts
the negation next to the second operand in English and in AT&T's operand order
the second operand is the DESTINATION, so both readings are available and only
one is the instruction.

⛔ AND THE PARAGRAPH THAT STOOD HERE WAS WRONG. It said this arm is invisible on
the whole diagonal of `preStates`, because `diag` sets xmm0 = xmm1 and both
models then return zero. `diag` equalises the two GPR operand values; the XMM
file is filled by `xmmPattern`, which gives register `r` the value
`(a + r.index) : (c XOR r.index * 0x1111…)` — distinct per register BY
CONSTRUCTION. Computed over the twenty diagonal states: xmm0 = xmm1 in NONE of
them and this arm disagrees with the model in ALL of them.
⇒ so the diagonal is not where this arm goes blind, and any figure below the
maximum is about something else.

⭐ MEASURED, not predicted: this arm is caught in **504 disagreements**. ⛔ AND THE
PER-VECTOR DECOMPOSITION IS NOT MEASURED, so none is asserted here — writing one
would be the same defect as the paragraph this replaced, arriving a second time
by the same route. The register shapes carry operands that differ by
construction; the memory shapes compare a register against a memory value and
nothing here has checked how often those coincide. If a successor wants the
split, run the arm per vector; do not read it off this comment. -/
def wrongAndnComplementsSource (i : Instr) (s : Cpu) : Cpu :=
  let an (k : VBinKind) (a b : BitVec 128) : BitVec 128 :=
    match k with
    | .andn | .andnps | .andnpd => a &&& (~~~b)
    | _ => vbinApply k a b
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbin k dst src => (s.setXmm dst (an k (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (an k (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⛔⛔ P2 BATCH 34, ARM 2 — `ANDN` READ AS `NAND`: `~~~(a &&& b)`, the negation
applied to the RESULT rather than to the destination.

⚠️ The other available misreading of the same three letters, and one that does
not depend on operand order at all.

⛔⛔ **BUT IT IS NOT AN INDEPENDENT DETECTOR ON THIS TABLE, AND THE RUN SAID SO.**
A first draft of this paragraph called the two arms "complementary by
construction", because arm 1 was believed blind on the diagonal. Both halves were
wrong. Measured, over all 60 register-shape pre-states: arm 1 fires on 60, arm 2
fires on 60, and the INTERSECTION is 60 — **they are refuted on exactly the same
cases**, and both report `504` disagreements in `xmm0` because that count is a
property of how many ANDN cases the vector table executes, not of either arm's
discrimination.
⇒ What the pair buys is the refutation of two DISTINCT misreadings; what it does
NOT buy is a second set of covered cases. Identical counts in identical fields
are the signature to check, not to celebrate
([[feedback-two-arms-that-agree-to-the-case]]), and here the check says the
duplication is in the COVERAGE and not in the models.

⛔ NO LANE-WIDTH ARM IS PLANTED FOR THIS GROUP, AND THAT IS A STATEMENT, NOT AN
OMISSION. Every member is bit-independent, so a model that computed `andps` over
four 32-bit lanes, or `andpd` over two 64-bit ones, is not merely hard to catch —
it is the SAME FUNCTION, and no pre-state can distinguish it. An arm no input can
reach is not a second gate ([[feedback-an-implied-assertion-is-not-a-second-gate]]),
so the budget goes to arms that can fire. This is also the reason the nine kinds
may share three arms in `vbinApply`: the sharing is forced by the semantics, not
chosen for brevity. -/
def wrongAndnNand (i : Instr) (s : Cpu) : Cpu :=
  let an (k : VBinKind) (a b : BitVec 128) : BitVec 128 :=
    match k with
    | .andn | .andnps | .andnpd => ~~~(a &&& b)
    | _ => vbinApply k a b
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbin k dst src => (s.setXmm dst (an k (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (an k (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⛔⛔⛔ P2 BATCH 17, ARM 1 — `pcmpgt` COMPARED AS UNSIGNED. Lean's `<` on
`BitVec` IS unsigned, so this is not a strawman: it is what a model written
without noticing the SDM's word "signed" compiles to, and it type-checks.

⚠️ IT AGREES WITH THE RIGHT MODEL WHEREVER BOTH LANES ARE NON-NEGATIVE — 61 of 88
pre-states for `pcmpgtb %xmm1,%xmm0`, and **88 of 88 for `pcmpgtb %xmm3,%xmm2`**,
which is why the register-field control cannot stand in for the signedness one.
⛔ And it is invisible at every `pcmpeq` vector, because equality is the same
relation signed or unsigned. -/
def wrongVcmpUnsigned (i : Instr) (s : Cpu) : Cpu :=
  let un (k : VBinKind) (a b : BitVec 128) : BitVec 128 :=
    match k with
    | .cmpgtb => vlanes 8  (fun x y => if y < x then -1 else 0) a b
    | .cmpgtw => vlanes 16 (fun x y => if y < x then -1 else 0) a b
    | .cmpgtd => vlanes 32 (fun x y => if y < x then -1 else 0) a b
    | _ => vbinApply k a b
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbin k dst src => (s.setXmm dst (un k (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (un k (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⛔⛔ P2 BATCH 17, ARM 2 — THE COMPARE RESULT AS A FLAG RATHER THAN A MASK: a
lane becomes `1` instead of all ones.

⚠️ BIT-IDENTICAL IN THE LOW BIT OF EVERY LANE, which is the bit a reader coming
from `Flags` is thinking about. Measured: it agrees at 34-53 of 88 pre-states at
the register shape and at 0-8 at the memory shape, so the memory vectors are
carrying this arm and the register ones are barely carrying it at all. -/
def wrongVcmpBooleanNotMask (i : Instr) (s : Cpu) : Cpu :=
  let bl (k : VBinKind) (a b : BitVec 128) : BitVec 128 :=
    match k with
    | .cmpeqb => vlanes 8  (fun x y => if x == y then 1 else 0) a b
    | .cmpeqw => vlanes 16 (fun x y => if x == y then 1 else 0) a b
    | .cmpeqd => vlanes 32 (fun x y => if x == y then 1 else 0) a b
    | .cmpgtb => vlanes 8  (fun x y => if y.slt x then 1 else 0) a b
    | .cmpgtw => vlanes 16 (fun x y => if y.slt x then 1 else 0) a b
    | .cmpgtd => vlanes 32 (fun x y => if y.slt x then 1 else 0) a b
    | _ => vbinApply k a b
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbin k dst src => (s.setXmm dst (bl k (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbinm k dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (bl k (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⛔⛔⛔ P2 BATCH 18, ARM 1 — `packuswb` TRUNCATING INSTEAD OF SATURATING.
Keeping the low byte of each word is BIT-IDENTICAL at every in-range value, which
is every value a vector table written without adversarial constants contains. It
is the model this group exists to refute. -/
def wrongPackuswbTruncates (i : Instr) (s : Cpu) : Cpu :=
  let tr (dst src : BitVec 128) : BitVec 128 :=
    let byteOf (v : BitVec 128) (k : Nat) : BitVec 128 :=
      ((v.extractLsb' (k * 16) 16).setWidth 8).setWidth 128
    (List.range 8).foldl (fun acc k =>
      acc ||| (byteOf dst k <<< (k * 8)) ||| (byteOf src k <<< ((8 + k) * 8))) 0
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbin .packuswb dst src => (s.setXmm dst (tr (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbinm .packuswb dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (tr (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⛔⛔ P2 BATCH 18, ARM 2 — `packuswb` READING ITS SOURCE AS UNSIGNED, so a
negative word clamps to 255 instead of to 0 — the OPPOSITE END of the range.

⚠️ It agrees with the right model at 32 of 88 pre-states at the register shape and
0 of 88 at the memory shape, so the memory vector is what carries this arm. -/
def wrongPackuswbUnsignedSource (i : Instr) (s : Cpu) : Cpu :=
  let un (dst src : BitVec 128) : BitVec 128 :=
    let byteOf (v : BitVec 128) (k : Nat) : BitVec 128 :=
      let w := v.extractLsb' (k * 16) 16
      (((if 255 < w.toNat then (255 : BitVec 8) else w.setWidth 8)).setWidth 128)
    (List.range 8).foldl (fun acc k =>
      acc ||| (byteOf dst k <<< (k * 8)) ||| (byteOf src k <<< ((8 + k) * 8))) 0
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vbin .packuswb dst src => (s.setXmm dst (un (s.getXmm dst) (s.getXmm src))).setRip nr
  | .vbinm .packuswb dst ea =>
      let a := ea.addr s nr
      if !aligned16 a then step i s
      else (s.setXmm dst (un (s.getXmm dst) (s.readMem128 a))).setRip nr
  | _ => step i s

/-- ⭐⭐⭐ D432 §5.4 — THE MXCSR MOVES' ARMS. `wrongMxcsrWith ld st` is `mxcsrMove` with the LOAD's result
replaced by `ld s v` and the STORE's write by `st s a`; the #GP and the bit-17 refusal are kept, so only the arm under
test differs. Every other form is `step`. -/
def wrongMxcsrWith (ld : Cpu → BitVec 32 → BitVec 32) (st : Cpu → BitVec 64 → Cpu) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  if s.stopped || i.op.lockIllegal then step i s else
  match i.op with
  | .mxcsr store ea =>
      let a := ea.addr s nr
      if store then (st s a).setRip nr
      else
        let v := (s.readMem .d a).setWidth 32
        if v &&& 0xFFFF0000#32 != 0#32 then step i s
        else ({ s with mxcsr := ld s v } : Cpu).setRip nr
  | _ => step i s

/-- (a) ldmxcsr loads bits 5:0 only (the flags), every control bit cleared. -/
def wrongLdmxcsrFlagsOnly : Instr → Cpu → Cpu :=
  wrongMxcsrWith (fun _ v => v &&& 0x3F#32) (fun s a => s.writeMem .d a (s.mxcsr.setWidth 64))

/-- (b) ldmxcsr keeps the pre-state's control half and takes only the flags. -/
def wrongLdmxcsrKeepsControl : Instr → Cpu → Cpu :=
  wrongMxcsrWith (fun s v => (s.mxcsr &&& ~~~0x3F#32) ||| (v &&& 0x3F#32))
    (fun s a => s.writeMem .d a (s.mxcsr.setWidth 64))

/-- (c) ldmxcsr forces the LOADED RC to 0. ⛔ The 88 cannot catch it (RC is 0 at every legal m32 there, D432 F4); only
`mxcsrLoadStates`' RC 1-3 states can, which is what F4 (C) bought. -/
def wrongLdmxcsrRcZero : Instr → Cpu → Cpu :=
  wrongMxcsrWith (fun _ v => v &&& ~~~0x6000#32) (fun s a => s.writeMem .d a (s.mxcsr.setWidth 64))

/-- (d) stmxcsr stores the power-up value 0x1F80, not MXCSR. -/
def wrongStmxcsrPowerUp : Instr → Cpu → Cpu :=
  wrongMxcsrWith (fun _ v => v) (fun s a => s.writeMem .d a 0x1F80)

/-- (e) stmxcsr stores EIGHT bytes, MXCSR zero-extended. -/
def wrongStmxcsrEightBytes : Instr → Cpu → Cpu :=
  wrongMxcsrWith (fun _ v => v) (fun s a => s.writeMem .q a (s.mxcsr.setWidth 64))

/-- ⭐⭐⭐ D436 part A — THE LEGACY COMPARES' ARMS (§4's (c)-(g) and (j)-(l), the ones that apply at a 3-bit predicate,
and (m), IE on an SNaN at a quiet predicate). `wrongCmpWith lane zeroHi lane0Only psForPd` is the legacy compare with its
lane rule replaced by `lane`, the scalar form's bits 127:w zeroed (`zeroHi`), only lane 0's flags kept (`lane0Only`) and
binary64 read as binary32 (`psForPd`); the alignment #GP and `withSimd` are kept, so only the arm under test differs.
⚠️ (a) bit 4 ignored and (b) bit 3 ignored cannot be wrong at the legacy encoding, whose predicate is imm8 bits 2:0 (both
bits are 0), and (h)/(i) are VEX writes: set AH's processors carry those. -/
def wrongCmpWith (lane : SoftFloat.Fmt → Nat → BitVec 5 → BitVec 64 → BitVec 64 → BitVec 128 × BitVec 32)
    (zeroHi lane0Only psForPd : Bool) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let fw (dbl : Bool) : SoftFloat.Fmt × Nat :=
    if dbl && !psForPd then (SoftFloat.binary64, 64) else (SoftFloat.binary32, 32)
  let all (dbl : Bool) (p : BitVec 5) (a b : BitVec 128) : BitVec 128 × BitVec 32 :=
    let (f, w) := fw dbl
    (List.range (128 / w)).foldl (fun (acc : BitVec 128 × BitVec 32) k =>
      let q := lane f w p ((a >>> (w * k)).setWidth 64) ((b >>> (w * k)).setWidth 64)
      (acc.1 ||| (q.1 <<< (w * k)), if lane0Only && k != 0 then acc.2 else acc.2 ||| q.2)) (0, 0)
  let low (dbl : Bool) (p : BitVec 5) (d : BitVec 128) (b : BitVec 64) : BitVec 128 × BitVec 32 :=
    let (f, w) := fw dbl
    let q := lane f w p (d.setWidth 64) b
    ((if zeroHi then 0 else (d >>> w) <<< w) ||| q.1, q.2)
  if s.stopped || i.op.lockIllegal then step i s else
  match i.op with
  | .vcmp sc dbl p dst src =>
      let r := if sc then low dbl (p.setWidth 5) (s.getXmm dst) ((s.getXmm src).setWidth 64)
               else all dbl (p.setWidth 5) (s.getXmm dst) (s.getXmm src)
      s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
  | .vcmpm sc dbl p dst ea =>
      let a := ea.addr s nr
      if sc then
        let r := low dbl (p.setWidth 5) (s.getXmm dst) (s.readMem (if dbl then .q else .d) a)
        s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
      else if !aligned16 a then step i s
      else
        let r := all dbl (p.setWidth 5) (s.getXmm dst) (s.readMem128 a)
        s.withSimd r.2 fun s => (s.setXmm dst r.1).setRip nr
  | _ => step i s

/-- A lane built from a comparison `c`, a holds rule `h` and a flags rule `fl`, each replaceable by one arm. -/
def cmpLaneBy (c : SoftFloat.Fmt → BitVec 64 → BitVec 64 → SoftFloat.FCmp)
    (h : BitVec 5 → SoftFloat.FCmp → Bool) (fl : SoftFloat.Fmt → BitVec 5 → BitVec 64 → BitVec 64 → BitVec 32)
    (f : SoftFloat.Fmt) (w : Nat) (p : BitVec 5) (x y : BitVec 64) : BitVec 128 × BitVec 32 :=
  ((if h p (c f x y) then ((1 : BitVec 128) <<< w) - 1 else 0), fl f p x y)

/-- The right flags rule, `cmpLane`'s. -/
def cmpFlagsRight (f : SoftFloat.Fmt) (p : BitVec 5) (x y : BitVec 64) : BitVec 32 :=
  SoftFloat.preFlags f (cmpSignals p) x y

/-- (c) the predicate signals on a QNaN when imm8 bit 0 is set (LT, UNORD, NLT, ORD), not when bits 1:0 are 1 or 2. -/
def wrongCmpSignalsBit0 : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp cmpHolds (fun f p x y => SoftFloat.preFlags f (p.getLsbD 0) x y))
    false false false

/-- (d) unordered is false at every predicate (UNORD, NEQ, NLT and NLE are true there). -/
def wrongCmpUnordFalse : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp (fun p r => r != .unord && cmpHolds p r) cmpFlagsRight) false false false

/-- (e) ±0 compared by their bits: −0 below +0. ⛔ No pre-state of the 88 presents ±0 against ∓0 in a compare lane;
`cmpStates` 8 and 9 do. -/
def wrongCmpSignedZeros : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy (fun f x y =>
      if f.isZero x && f.isZero y && f.sign x != f.sign y then (if f.sign x then .lt else .gt)
      else SoftFloat.fcmp f x y) cmpHolds cmpFlagsRight) false false false

/-- (f) two negatives compared by their magnitudes, as if positive. -/
def wrongCmpNegMagnitude : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy (fun f x y =>
      if f.sign x && f.sign y then SoftFloat.fcmp f (f.mag x) (f.mag y) else SoftFloat.fcmp f x y)
    cmpHolds cmpFlagsRight) false false false

/-- (g) DE raised on a denormal beside a NaN. ⛔ No pre-state of the 88 has one in a compare lane; `cmpStates` 5-7 do. -/
def wrongCmpDeBesideNaN : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp cmpHolds (fun f p x y =>
      cmpFlagsRight f p x y ||| (if f.isDenormal x || f.isDenormal y then SoftFloat.fDE else 0)))
    false false false

/-- (m) an SNaN raises IE only where the predicate signals: EQ, UNORD, NEQ and ORD stay silent. ⛔ No pre-state of the
88 carries an SNaN in a compare lane; `cmpStates` 1-4 and 7 do. -/
def wrongCmpSnanQuiet : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp cmpHolds (fun f p x y =>
      if cmpSignals p then cmpFlagsRight f p x y else cmpFlagsRight f p x y &&& ~~~SoftFloat.fIE))
    false false false

/-- (j) the scalar form zeroes bits 127:w. -/
def wrongCmpScalarZeroesHi : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp cmpHolds cmpFlagsRight) true false false

/-- (k) only lane 0's flags reach MXCSR. -/
def wrongCmpLane0Flags : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp cmpHolds cmpFlagsRight) false true false

/-- (l) binary64 read as binary32. -/
def wrongCmpPdAsPs : Instr → Cpu → Cpu :=
  wrongCmpWith (cmpLaneBy SoftFloat.fcmp cmpHolds cmpFlagsRight) false false true

/-- ⭐⭐⭐ D437 part A — MINPD/MAXPD's ARMS. `wrongMinmaxPdWith lane flags psForPd` is the binary64 packed min/max with its
lane rule replaced by `lane` (`mx` true for max), its MXCSR flags by `flags`, and binary64 read as binary32 (`psForPd`);
the alignment #GP and `withSimd` are kept, so only the arm under test differs. Every other instruction is `step`'s. -/
def wrongMinmaxPdWith (lane : Bool → SoftFloat.Fmt → BitVec 64 → BitVec 64 → BitVec 64)
    (flags : VBinKind → BitVec 128 → BitVec 128 → BitVec 32) (psForPd : Bool) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let res (mx : Bool) (a b : BitVec 128) : BitVec 128 :=
    if psForPd then
      vlanes 32 (fun x y => (lane mx SoftFloat.binary32 (x.setWidth 64) (y.setWidth 64)).setWidth 32) a b
    else vlanes 64 (fun x y => lane mx SoftFloat.binary64 x y) a b
  if s.stopped || i.op.lockIllegal then step i s else
  match i.op with
  | .vbin k dst src =>
      if k == .minpd || k == .maxpd then
        let a := s.getXmm dst
        let b := s.getXmm src
        s.withSimd (flags k a b) fun s => (s.setXmm dst (res (k == .maxpd) a b)).setRip nr
      else step i s
  | .vbinm k dst ea =>
      if k == .minpd || k == .maxpd then
        let ad := ea.addr s nr
        if !aligned16 ad then step i s else
        let a := s.getXmm dst
        let b := s.readMem128 ad
        s.withSimd (flags k a b) fun s => (s.setXmm dst (res (k == .maxpd) a b)).setRip nr
      else step i s
  | _ => step i s

/-- The right lane, `fmin`/`fmax`'s. -/
def minmaxLaneRight (mx : Bool) (f : SoftFloat.Fmt) (a b : BitVec 64) : BitVec 64 :=
  (if mx then SoftFloat.fmax else SoftFloat.fmin) f a b

/-- (a) the DESTINATION is returned on a NaN or a tie, where the SDM gives the SOURCE. -/
def wrongMinmaxPdDest : Instr → Cpu → Cpu :=
  wrongMinmaxPdWith (fun mx f a b =>
    let r := SoftFloat.fcmp f a b
    if (if mx then r == .lt else r == .gt) then b else a) vbinFlags false

/-- (b) binary64 read as binary32: four lanes, not two. -/
def wrongMinmaxPdAsPs : Instr → Cpu → Cpu :=
  wrongMinmaxPdWith minmaxLaneRight vbinFlags true

/-- (c) only lane 0's flags reach MXCSR. ⛔ `minmaxStates` 9 (a denormal in lane 1 alone) and 10 (an SNaN in lane 1
alone) are the designed states for it. -/
def wrongMinmaxPdLane0Flags : Instr → Cpu → Cpu :=
  wrongMinmaxPdWith minmaxLaneRight
    (fun _ a b => SoftFloat.preFlags SoftFloat.binary64 true (a.setWidth 64) (b.setWidth 64)) false

/-- (d) an SNaN SOURCE is returned QUIETED, where the SDM returns it as it is. ⛔ No pre-state of the 88 carries an SNaN
in a binary64 min/max lane (D437 §12); `minmaxStates` 1, 2 and 10 do. -/
def wrongMinmaxPdQuietsSnan : Instr → Cpu → Cpu :=
  wrongMinmaxPdWith (fun mx f a b =>
    let r := minmaxLaneRight mx f a b
    if f.isSNaN r then r ||| ((1 : BitVec 64) <<< (f.mw - 1)) else r) vbinFlags false

/-- (e) a zero pair read as IEEE-754 minNum/maxNum: `min` the negative zero, `max` the positive. ⛔ The 88 present ONE
opposite-sign pair, at lane 0 of the memory shape (D437 §12); `minmaxStates` 7 and 8 present one in each lane. -/
def wrongMinmaxPdSignedZeros : Instr → Cpu → Cpu :=
  wrongMinmaxPdWith (fun mx f a b =>
    if f.isZero a && f.isZero b && f.sign a != f.sign b then (if f.sign a == !mx then a else b)
    else minmaxLaneRight mx f a b) vbinFlags false

/-- ⭐ D437 part A — (f) a fence or PAUSE writes ZF, where each changes nothing but RIP. Every other instruction is
`step`'s. -/
def wrongHintopWritesZf (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .hintop _ => let t := step i s; t.setFlags { t.flags with zf := !t.flags.zf }
  | _ => step i s

/-! ### ⭐ D441 §13 — SQRTPS / SQRTPD / VPCMPEQQ's ARMS. ⚠️ EVERY NAME CONTAINS `D441 b4`, so one filter selects all. -/

/-- SQRTPS/SQRTPD with the write-and-flags rule swapped out (`dbl` true for SQRTPD); every other form is `step`. -/
def wrongSqrtpWith (rule : Bool → Nat → BitVec 128 → BitVec 128 × BitVec 32) (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vsqrtps dst src =>
      let p := rule false (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | .vsqrtpd dst src =>
      let p := rule true (mxcsrRC s.mxcsr) (s.getXmm src)
      s.withSimd p.2 fun s => (s.setXmm dst p.1).setRip nr
  | _ => step i s

/-- The right rule, for the arms that change one thing. -/
def sqrtpRight (dbl : Bool) (rc : Nat) (b : BitVec 128) : BitVec 128 × BitVec 32 :=
  if dbl then vsqrtpdAll rc b else vsqrtpsAll rc b

/-- ⛔ SQRTPD READ AS BINARY32: four lanes, not two. -/
def wrongSqrtpdAsPs : Instr → Cpu → Cpu :=
  wrongSqrtpWith fun _ rc b => vsqrtpsAll rc b

/-- ⛔ SQRTPD ROOTS LANE 0 ONLY; the high binary64 lane is left zero. -/
def wrongSqrtpdLane0 : Instr → Cpu → Cpu :=
  wrongSqrtpWith fun dbl rc b =>
    let p := sqrtpRight dbl rc b
    if dbl then (p.1 &&& 0xFFFFFFFFFFFFFFFF, p.2) else p

/-- ⛔ MXCSR.RC IS NOT READ (both mnemonics). -/
def wrongSqrtpIgnoresRC : Instr → Cpu → Cpu :=
  wrongSqrtpWith fun dbl _ b => sqrtpRight dbl 0 b

/-- ⛔ x86isa's SIGN-LESS INDEFINITE RETURNED at every lane (both mnemonics): the defect the `anyLane` entries excuse
against the ORACLE must still be observable to the harness, which passes `driveWrong` no declarations. -/
def wrongSqrtpSignlessIndef : Instr → Cpu → Cpu :=
  wrongSqrtpWith fun dbl rc b =>
    let p := sqrtpRight dbl rc b
    let w := if dbl then 64 else 32
    let ind : BitVec 128 := if dbl then 0xfff8000000000000 else 0xffc00000
    let sl : BitVec 128 := if dbl then 0x7ff8000000000000 else 0x7fc00000
    let m : BitVec 128 := if dbl then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
    ((List.range (128 / w)).foldl (fun acc k =>
      let lane := (p.1 >>> (w * k)) &&& m
      acc ||| ((if lane == ind then sl else lane) <<< (w * k))) 0, p.2)

/-- ⛔ Z1-0 (D481) P5, MUTANT 1: A VEX WRITE KEEPS BITS 511:256, the MAXVL = 256 behaviour the model had before Z1-0.
Every pre-state seeds `zhi` non-zero (`zmmHiPattern`), so a VEX form that writes a register differs in its `zmmhiN`. -/
def wrongVexKeepsZmmHi (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match i.op with
  | .vex _ => { t with xmm := { t.xmm with zhi := s.xmm.zhi } }
  | _ => t

/-- ⛔ Z1-0 (D481) P5, MUTANT 2: A LEGACY SSE WRITE ZEROES BITS 511:256 of its destination (the VEX rule applied to a
legacy form). The destination is read as the register whose bits 127:0 changed. -/
def wrongLegacyZeroesZmmHi (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match i.op with
  | .vex _ => t
  | _ => { t with xmm := { t.xmm with zhi := XmmReg.all.foldl (fun zs r =>
            if t.xmm.get r != s.xmm.get r then zs.set r 0 else zs) t.xmm.zhi } }

/-- ⛔ VPCMPEQQ COMPARES DWORDS (`cmpeqd`'s rule) at VEX.128 and VEX.256. The patterned states' high quadwords agree in
their top dword alone, so it differs there. -/
def wrongVpcmpeqqDwords (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .vex (.vexbin .cmpeqq d a b) => step { i with op := .vex (.vexbin .cmpeqd d a b) } s
  | .vex (.vexbin256 .cmpeqq d a b) => step { i with op := .vex (.vexbin256 .cmpeqd d a b) } s
  | _ => step i s

/-- ⛔ VPCMPEQQ AT VEX.256 IS NEVER EQUAL: every quadword 0. Only `vpcmpeqq_y1y1y0` (src1 = src) reaches the all-ones
branch, so it alone can catch this (D441 §13). -/
def wrongVpcmpeqqNeverEqual (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vex (.vexbin256 .cmpeqq d _ _) => (s.setYmm d 0 0).setRip nr
  | _ => step i s

/-- ⛔ VPCMPEQQ AT VEX.256 KEEPS THE DESTINATION'S HIGH LANE instead of comparing the high halves. -/
def wrongVpcmpeqqKeepsHigh (i : Instr) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vex (.vexbin256 .cmpeqq d a b) =>
      (s.setYmm d (vbinApply .cmpeqq (s.getXmm a) (s.getXmm b)) (s.getYmmHi d)).setRip nr
  | _ => step i s

/-! ### ⭐⭐ D413 — THE REGISTER-ENCODING ARMS
Each plants one defect a decoder or a register file can have and that master's vectors
cannot see, because no integer vector there names rbp, rsi, rdi or r8–r15, and in every
pre-state but `extRegStates` those registers are 0 or a fixed address. Each remaps only
the integer constructors vir's S3 emits (mov, bin, un, shift, muldiv, imulr, setcc, jcc)
and hands every other form to `step` unchanged, so no landed family's score moves.
Red backwards (D413 §3 prediction 4): each was run on master's vectors first. -/

/-- r8–r15 read as rax–rdi: the low three bits of the encoding, REX.R/REX.B dropped. -/
def d413LowGpr (r : GPR) : GPR := GPR.ofIndex ⟨r.index.val % 8, by omega⟩

/-- (a) REX.R / REX.B IGNORED: an operand register r8–r15 is read and written as rax–rdi. -/
def wrongExtRegAlias (i : Instr) (s : Cpu) : Cpu :=
  let lo : Operand → Operand
    | .reg r h => .reg (d413LowGpr r) h
    | o => o
  let op' : Op := match i.op with
    | .mov sz d src => .mov sz (lo d) (lo src)
    | .bin k sz d src => .bin k sz (lo d) (lo src)
    | .un k sz d => .un k sz (lo d)
    | .shift k sz d a => .shift k sz (lo d) a
    | .muldiv k sz src => .muldiv k sz (lo src)
    | .imulr sz d src imm => .imulr sz (d413LowGpr d) (lo src) imm
    | .setcc c d => .setcc c (lo d)
    | o => o
  step { i with op := op' } s

/-- (b) THE BARE REX IGNORED: a byte operand at spl/bpl/sil/dil (encodings 4–7, which
need a REX prefix) is read and written as ah/ch/dh/bh, the same field's meaning without
one (SDM Vol. 2A §2.2.1.2). -/
def wrongByteRegLegacy (i : Instr) (s : Cpu) : Cpu :=
  let hb : Operand → Operand
    | .reg r false =>
        if 4 ≤ r.index.val ∧ r.index.val < 8 then
          .reg (GPR.ofIndex ⟨r.index.val - 4, by omega⟩) true
        else .reg r false
    | o => o
  let op' : Op := match i.op with
    | .mov .b d src => .mov .b (hb d) (hb src)
    | .bin k .b d src => .bin k .b (hb d) (hb src)
    | .un k .b d => .un k .b (hb d)
    | .shift k .b d a => .shift k .b (hb d) a
    | .setcc c d => .setcc c (hb d)
    | o => o
  step { i with op := op' } s

/-- (c) A 6-byte jcc's rel32 taken UNSIGNED: zero-extended instead of sign-extended. -/
def wrongRel32Unsigned (i : Instr) (s : Cpu) : Cpu :=
  match i.op with
  | .jcc c d =>
      if i.len == 6 then step { i with op := .jcc c (d &&& 0xFFFFFFFF) } s else step i s
  | _ => step i s

/-- THE ARMS, AS DATA: name, wrong model, and the field the bug must show in.
Named once so the filtered probe mode and the full selftest cannot drift apart —
a probe that ran a different set from the gate would be the exact defect the
coverage table kept making (D15).

⛔ AND FOR ONE BATCH THAT SENTENCE WAS FALSE, WHICH IS WHY IT IS STILL HERE WITH
THIS NOTE UNDER IT.  Batch 10 added this table and wired only the FILTERED mode
to it; the no-argument `selftest` — the form CI runs — kept its own hand-written
sequence of twenty-three `driveWrong` calls. The two lists drifted immediately
and silently, and the comment above is what made the drift invisible: it
described the intended design as though it were the built one.

Both readers now fold over THIS list, so the claim is structural rather than
aspirational — there is no second list to disagree with. D29. -/
def selftestArms : List (String × (Instr → Cpu → Cpu) × String) :=
  [ ("inc clobbers CF", wrongInc, "cf")
  -- ⭐⭐⭐ P2 BATCH 32 — the FP compares.  `pf` is the field to watch: it is the
  -- flag that says UNORDERED, and three of these four get it wrong somewhere.
  , ("comis calls NaN less-than instead of unordered", wrongComisNaNIsLess, "pf")
  , ("comis compares the bit patterns as signed integers", wrongComisSigned, "cf")
  , ("comis also writes its destination register", wrongComisWritesDst, "xmm0")
  -- ⭐⭐⭐ P2 BATCH 38 — min/max.  `xmm0` is the field: every form writes it.
  , ("minmax returns the destination on a NaN or a tie", wrongMinmaxDestOnUnordered, "xmm0")
  , ("minmax compares the bit patterns as signed integers", wrongMinmaxSigned, "xmm0")
  , ("minmax returns the negative zero of a zero pair (IEEE minNum)",
     wrongMinmaxNegativeZero, "xmm0")
  , ("minmax zeroes the bits above the scalar lane", wrongMinmaxZeroesUpper, "xmm0")
  -- ⭐⭐⭐ P2 BATCH 39 — the exact widenings.  `xmm0` is the field: seven of the
  -- ten vectors write it.
  , ("cvt passes a signalling NaN through unquieted", wrongCvtSnanUnquieted, "xmm0")
  , ("cvt returns the default NaN, dropping sign and payload", wrongCvtDefaultNaN, "xmm0")
  , ("cvt re-biases a denormal without normalising it", wrongCvtDenormNotNormalised, "xmm0")
  , ("cvt zeroes the bits above the converted lane", wrongCvtZeroesUpper, "xmm0")
  , ("cvt reads the int32 source as unsigned", wrongCvtUnsigned, "xmm0")
  , ("cvt keeps only 24 significant bits of the int32", wrongCvtSingleSignificand, "xmm0")
  , ("cvt takes INT32_MIN's magnitude as INT32_MAX", wrongCvtIntMinSaturates, "xmm0")
  , ("cvt converts the whole 64-bit source register", wrongCvtWholeRegister, "xmm0")
  -- ⭐ B4: the mirror of the arm above, and the ONLY integer-path detector at the
  -- two `wide` pairings — every other one is scoped to `wide=false`.
  , ("cvt ignores REX.W and converts only the low 32 bits", wrongCvtIgnoresRexW, "xmm0")
  , ("cvtt rounds half away from zero instead of truncating", wrongCvttRounds, "rax")
  , ("cvtt rounds toward minus infinity", wrongCvttFloors, "rax")
  , ("cvtt saturates instead of returning the indefinite", wrongCvttSaturates, "rax")
  , ("cvtt returns 0 for a NaN", wrongCvttNanZero, "rax")
  , ("cvtt ignores REX.W and writes an int32", wrongCvttIgnoresRexW, "rax")
  , ("cvtt reads a binary64 source as binary32", wrongCvttAlwaysSingle, "rax")
  , ("cvtt sign-extends an int32 result", wrongCvttSignExtends, "rax")
  , ("cvtt keeps the upper half of a 32-bit destination", wrongCvttKeepsUpper, "rax")
  -- ⭐⭐⭐ SUB-GROUP B0 — the sticky exception flags (D266).  Each reads one flag's key.
  , ("mxcsr flags replace the sticky bits instead of ORing into them", wrongSimdReplaces, "mxcsr.ze")
  , ("mxcsr DE is raised beside a NaN", wrongSimdDeUnderNaN, "mxcsr.de")
  , ("mxcsr ucomis raises IE on a quiet NaN", wrongSimdUcomisQuietIE, "mxcsr.ie")
  , ("mxcsr min/max raise IE on a signalling NaN only", wrongSimdMinmaxSignalOnly, "mxcsr.ie")
  , ("mxcsr cvtt drops the precision flag", wrongSimdCvttDropsPE, "mxcsr.pe")
  -- ⭐⭐⭐ SUB-GROUP B1 — the multiply (D268).  `xmm0` or one flag's key: every vector writes xmm0.
  , ("mulsd/mulss ignores MXCSR.RC and rounds to nearest", wrongMulIgnoresRC, "xmm0")
  , ("mulsd/mulss reads RC with round-down and round-up exchanged", wrongMulSwapsRC, "xmm0")
  , ("mulsd/mulss returns the source's NaN when both operands are NaNs", wrongMulSourceNaN, "xmm0")
  , ("mulsd/mulss zeroes the bits above the scalar lane", wrongMulZeroesUpper, "xmm0")
  , ("mulsd/mulss overflows to infinity in every rounding mode", wrongMulOverflowInf, "xmm0")
  , ("mulsd/mulss gives the product the destination's sign", wrongMulDestSign, "xmm0")
  , ("mulsd/mulss raises OE without PE", wrongMulOverflowNoPE, "mxcsr.pe")
  , ("mulsd/mulss raises IE on a quiet NaN", wrongMulQuietIE, "mxcsr.ie")
  , ("mulsd/mulss raises UE on an exact tiny result", wrongMulUEWhenExact, "mxcsr.ue")
  -- ⭐⭐⭐ SUB-GROUP B2 — add, sub and divide (D271).  The multiply keeps its true rule in every one.
  , ("adds/subs/divs ignores MXCSR.RC and rounds to nearest", wrongArithIgnoresRC, "xmm0")
  , ("adds/subs/divs reads RC with round-down and round-up exchanged", wrongArithSwapsRC, "xmm0")
  , ("adds/subs/divs returns the source's NaN when both operands are NaNs", wrongArithSourceNaN, "xmm0")
  , ("adds/subs/divs zeroes the bits above the scalar lane", wrongArithZeroesUpper, "xmm0")
  , ("adds/subs/divs gives round-down's zero sum as +0", wrongArithCancelPlus, "xmm0")
  , ("adds/subs/divs subtracts and divides with the operands reversed", wrongArithReversed, "xmm0")
  , ("adds/subs/divs raises DE beside ZE on a divide by zero", wrongArithZeroDivDE, "mxcsr.de")
  , ("adds/subs/divs returns the indefinite for a finite dividend over zero", wrongArithZeroDivIndef, "xmm0")
  , ("adds/subs/divs raises OE without PE", wrongArithOverflowNoPE, "mxcsr.pe")
  , ("adds/subs/divs raises IE on a quiet NaN", wrongArithQuietIE, "mxcsr.ie")
  , ("adds/subs/divs raises UE on an exact tiny result", wrongArithUEWhenExact, "mxcsr.ue")
  , ("adds/subs/divs overflows to infinity in every rounding mode", wrongArithOverflowInf, "xmm0")
  , ("adds/subs/divs raises ZE instead of IE on 0/0", wrongArithZeroZeroZE, "mxcsr.ie")
  -- ⭐⭐⭐ SUB-GROUP B3 — cvtsd2ss (D273).  `xmm0` or one flag's key: every vector writes xmm0.
  , ("cvtsd2ss ignores MXCSR.RC and rounds to nearest", wrongNarrowIgnoresRC, "xmm0")
  , ("cvtsd2ss reads RC with round-down and round-up exchanged", wrongNarrowSwapsRC, "xmm0")
  , ("cvtsd2ss zeroes bits 127:32", wrongNarrowZeroesUpper, "xmm0")
  , ("cvtsd2ss overflows to infinity in every rounding mode", wrongNarrowOverflowInf, "xmm0")
  , ("cvtsd2ss flushes a subnormal result to zero", wrongNarrowFlushesTiny, "xmm0")
  , ("cvtsd2ss returns the indefinite for every NaN", wrongNarrowIndefNaN, "xmm0")
  , ("cvtsd2ss passes a signalling NaN through unquieted", wrongNarrowSnanUnquieted, "xmm0")
  , ("cvtsd2ss gives a negative underflow to zero as +0", wrongNarrowNegZeroPlus, "xmm0")
  , ("cvtsd2ss raises OE without PE", wrongNarrowOverflowNoPE, "mxcsr.pe")
  , ("cvtsd2ss raises UE on an exact tiny result", wrongNarrowUEWhenExact, "mxcsr.ue")
  , ("cvtsd2ss raises no DE on a denormal source", wrongNarrowNoDE, "mxcsr.de")
  , ("cvtsd2ss raises IE on a quiet NaN", wrongNarrowQuietIE, "mxcsr.ie")
  -- ⭐⭐⭐ SUB-GROUP B5 — the packed arithmetic (D283).  Only `vparithAll` is swapped in each.
  , ("mulps..divpd raises lane 0's flags alone", wrongPackedLane0Flags, "mxcsr.pe")
  , ("mulps..divpd suppresses DE in every lane when any lane holds a NaN", wrongPackedGlobalDE, "mxcsr.de")
  , ("mulps..divpd computes lane 0 and keeps the lanes above it", wrongPackedLowLane, "xmm0")
  , ("mulps..divpd ignores MXCSR.RC and rounds to nearest", wrongPackedIgnoresRC, "xmm0")
  -- ⭐⭐⭐ SUB-GROUP B6a — the rounding conversion to an integer (D289).  Only `cvt2siLow` is swapped in each.
  , ("cvts?2si truncates instead of reading MXCSR.RC", wrongCvt2siTruncates, "rax")
  , ("cvts?2si raises DE on a denormal source", wrongCvt2siRaisesDE, "mxcsr.de")
  , ("cvts?2si ignores REX.W and rounds to an int32", wrongCvt2siIgnoresRexW, "rax")
  -- ⭐⭐⭐ SUB-GROUP B6b — the square roots (D292).  Only `vsqrtLow` is swapped in each.
  , ("sqrts? ignores MXCSR.RC and rounds to nearest", wrongSqrtIgnoresRC, "xmm1")
  , ("sqrts? raises no DE on a denormal source", wrongSqrtNoDE, "mxcsr.de")
  , ("sqrts? zeroes the bits above the lane", wrongSqrtZeroesUpper, "xmm1")
  -- ⭐⭐⭐ SUB-GROUP B7 — the packed narrowing (D295).
  , ("cvtpd2ps ignores MXCSR.RC", wrongCvtpd2psIgnoresRC, "xmm1")
  , ("cvtpd2ps keeps bits 127:64 of the destination", wrongCvtpd2psKeepsUpper, "xmm1")
  , ("cvtpd2ps narrows lane 0 only", wrongCvtpd2psLane0, "xmm1")
  , ("movl fails to zero-extend", wrongMovD, "rax")
  , ("shift forgets to mask its count", wrongShiftMask, "rax")
  , ("adc drops the carry-in", wrongAdcNoCarry, "rax")
  , ("adc's carry-OUT forgets the carry-in", wrongAdcCarryOutCF, "cf")
  , ("cmp writes its result back", wrongCmpWritesBack, "rax")
  , ("cmp writes back ONLY to a memory destination", wrongCmpMemWriteBack,
     "mem@0000000000001fe0")
  , ("a memory read-modify-write drops its STORE", wrongMemStoreDropped,
     "mem@0000000000001fe0")
  , ("a memory store ignores its operand WIDTH", wrongMemStoreWidth,
     "mem@0000000000001fe0")
  -- P1 BATCH 20.  The first three catch in the STACK window and in `rsp`, not
  -- in the data window: they are about the order of two writes, not about a
  -- value.
  , ("push reads its source AFTER the stack pointer moves",
     wrongPushValueAfterDecrement, "mem@0000000000007fe0")
  , ("pop computes its destination address BEFORE the increment",
     wrongPopAddressBeforeIncrement, "mem@0000000000007fe0")
  , ("pop into a register lets the RSP update overwrite the loaded value",
     wrongPopRegisterOrder, "rsp")
  , ("an indirect branch uses the ADDRESS of its operand, not the value",
     wrongIndirectBranchUsesAddress, "rip")
  , ("jcxz inverts its test", wrongJcxzInverted, "rip")
  , ("jecxz ignores the address-size prefix and reads all 64 bits", wrongJecxzWidth, "rip")
  , ("setcc inverts its condition", wrongSetccInverted, "rax")
  , ("cmov skips the write when the condition is false", wrongCmovSkipsWrite, "rax")
  , ("sar brings in zeros instead of the sign", wrongSarLogical, "rax")
  , ("sar takes SHL/SHR's undefined-CF rule at a large count",
     wrongSarCfUndefinedAtLargeCount, "cf")
  , ("rol rotates the wrong way", wrongRolDirection, "rax")
  , ("a rotate keys its CF write on the REDUCED count", wrongRotCfKeyedOnReducedCount, "cf")
  , ("bts sets the bit above the one it tested", wrongBtsOffByOne, "rax")
  , ("a bit-test recomputes ZF instead of leaving it alone", wrongBitRecomputesZf, "zf")
  , ("a bit-string bt* takes its offset modulo the width at the addressed word (D23's approximation)",
     wrongBitStringModulo, "cf")
  , ("movsx zero-extends (movsx written as movzx)", wrongMovsxZeroExtends, "rax")
  , ("xchg copies instead of swapping", wrongXchgCopies, "rcx")
  , ("the cwtd/cltd/cqto trio merges where cltd must zero-extend", wrongCdqMerges, "rdx")
  , ("a width-changing move bounds the VALUE and not the WRITE",
     wrongMovxFullWidthWrite, "rax")
  , ("loop tests the counter before decrementing it", wrongLoopTestsOldCounter, "rip")
  , ("loop writes the counter back only when it branches",
     wrongLoopNoWritebackOnFallthrough, "rcx")
  , ("addr32 loop tests the full 64-bit counter", wrongLoopAddr32TestsFullWidth, "rip")
  , ("cld is a no-op (the flag nothing could write)", wrongCldIsNoOp, "df")
  , ("every nop advances RIP by one byte", wrongNopFixedLength, "rip")
  , ("ud2 executes instead of faulting", wrongUd2Executes, "refused")
  , ("int3 and ud1 execute instead of stopping (D635)", wrongT0Executes, "refused")
  , ("the signed conditions read as their neighbours, SF for OF (D651)", wrongCcNeighbours, "rip")
  , ("popfq at ring 0 keeps IF (D636)", wrongPopfKeepsIf, "if")
  , ("sti is a no-op (D636)", wrongStiIsNoOp, "if")
  , ("the flags image without bit 1 (D636)", wrongImage (· &&& ~~~2#64), "mem@0000000000007fe0")
  , ("the flags image with IOPL's two bits exchanged (D636)", wrongImage (swapBits 12 13), "mem@0000000000007fe0")
  , ("the flags image with SF and OF exchanged (D636)", wrongImage (swapBits 7 11), "mem@0000000000007fe0")
  , ("rdtsc keeps the upper halves of RAX and RDX (D637)", wrongRdtscKeepsUpper, "rax")
  , ("cpuid leaves RBX alone (D637)", wrongCpuidKeepsRbx, "rbx")
  , ("imul's overflow test is symmetric about zero (D653)", wrongImulSymmetricOverflow, "cf")
  , ("movq to an xmm register leaves its low half (D653)", wrongMovqLeavesLow, "xmm0")
  , ("a step reads 32 bits of RIP (D653)", wrongReadsRipLow32, "rip")
  , ("a byte shift's count from CL keeps six bits (D653)", wrongByteShiftSixBits, "rax")
  , ("xadd writes its sum before the source (D677)", wrongXaddSumFirst, "rax")
  , ("xadd loads the register before it stores (D677)", wrongXaddLoadsFirst, "mem@0000000000001fe0")
  , ("xchg writes the register before the memory (D677)", wrongXchgRegisterFirst, "mem@0000000000001fe0")
  , ("an indirect branch checks its target at 57 bits (D678)", wrongBranch57, "refused")
  , ("a bit string checks its byte at 49 bits (D678)", wrongBitString49, "refused")
  , ("a 16-bit shld of more than 16 clears the rest of the register (D679)", wrongDshiftClearsUpper, "rax")
  , ("a packed shift takes its last count for too large (D681)", wrongPackedLastCount, "xmm0")
  , ("a byte shift clears CF at a count of 7 (D681)", wrongByteLastCount, "cf")
  , ("a product or quotient in the largest binade is infinite (D683)", wrongTopBinade, "xmm0")
  , ("an overflow that the round alone makes sets no OE (D683)", wrongRoundOverflowSilent, "mxcsr.oe")
  , ("a truncating conversion takes 2^31 or 2^63 for in range (D683)", wrongTruncFirstOut, "mxcsr.ie")
  , ("comis makes +0 and -0 compare unequal (D683)", wrongComisSignedZero, "zf")
  , ("retq jumps without popping (the state nothing could reach)", wrongRetNoPop, "rsp")
  , ("leaveq pops before it moves RSP", wrongLeaveWrongOrder, "rbp")
  -- P1 BATCH 13.  ⚠️ `wrongMovbeNoReversal`'s field is the DATA WINDOW and not
  -- `rax`, deliberately: the store direction is the half a register field
  -- cannot see, and the load direction is caught by the other two arms.
  , ("shlx/shrx/sarx write the flags a shift writes", wrongShiftxWritesFlags, "cf")
  , ("movbe reverses 64 bits at every width", wrongMovbeFullWidth, "rax")
  , ("movbe moves without reversing", wrongMovbeNoReversal,
     "mem@0000000000001fe0")
  -- P1 BATCH 14.  The two opcode-pair confusions, the inverted CF, and the
  -- width the narrow vectors exist to defend.
  , ("bsr reports leading zeros instead of the top bit's index",
     wrongBsrIsLzcnt, "rax")
  , ("bsf and bsr clear the upper half at a zero source (D346)", wrongBitScanZeroUpper, "rax")
  , ("lzcnt takes ZF from the source, as bsf does", wrongLzcntZfFromSource, "zf")
  , ("blsi sets CF when the source IS zero", wrongBlsiCfSense, "cf")
  , ("popcnt counts the whole register, not the operand",
     wrongPopcntFullWidthSource, "rax")
  -- P1 BATCH 15 — the string group.  Six arms, and every one of them is a
  -- defect that would leave some other width or some other flag correct, so
  -- none of them can be caught by a single case.
  , ("a string op ignores DF and always moves forward", wrongStringNoDF, "rdi")
  , ("a string pointer is updated at the OPERAND width, not 64 bits",
     wrongStringPointerWidth, "rdi")
  , ("movs advances its pointers BEFORE the copy", wrongMovsPreIncrement,
     "mem@0000000000001fe0")
  , ("cmps subtracts destination from source, as AT&T prints it",
     wrongCmpsOperandOrder, "cf")
  , ("scas compares against rsi instead of rdi", wrongScasUsesRsi, "cf")
  , ("lods merges into the accumulator instead of zero-extending at 32 bits",
     wrongLodsNoZeroExtend, "rax")
  -- P1 BATCH 16 — the repeat prefixes.  Five arms, and the FIRST of them is the
  -- model this batch was most likely to have written.
  , ("rep advances rip when the decrement drives rcx to zero",
     wrongRepAdvanceOnCountZero, "rip")
  , ("rep decrements rcx before the string operation reads it",
     wrongRepDecrementFirst, "rip")
  , ("the repeat count is decremented at the OPERAND width",
     wrongRepCountWidth, "rcx")
  , ("repe/repne test the INCOMING zf instead of the comparison's own",
     wrongRepZfIncoming, "rip")
  , ("rep decrements rcx even when it is already zero",
     wrongRepDecrementAtZero, "rcx")
  -- P1 BATCH 17 — the multiply-divide group.  Seven arms; three of them are
  -- about the FAULT rather than the arithmetic, because a group that refuses in
  -- most pre-states is a group whose agreement is mostly silence.
  , ("imul takes MUL's overflow rule", wrongImulUsesMulOverflow, "cf")
  , ("idiv rounds toward negative infinity instead of toward zero",
     wrongIdivFloorDivision, "rax")
  , ("div forgets that an over-wide quotient is also #DE",
     wrongDivNoQuotientOverflow, "refused")
  , ("div refuses on every divisor (the arm that proves the quotient is observed)",
     wrongDivAlwaysRefuses, "refused")
  , ("the byte multiply writes DX:AX instead of AH:AL", wrongMulBytePairInRdx, "rdx")
  , ("imul's three-operand form multiplies its destination", wrongImul3ReadsDest, "rax")
  , ("idiv's remainder takes the divisor's sign", wrongIdivRemainderSign, "rdx")
  -- P1 BATCH 18 — the compare-exchange pair and the double shifts.  Eight arms.
  -- ⭐ TWO OF THEM ARE THE SDM READ LITERALLY, and both were this batch's own
  -- first model: the differential rejected them with 80 and 51 disagreements
  -- before either became an arm.
  -- ⭐ AND TWO ARE THE OBSERVATION CONTROLS for `cmpxchg`'s two branches: each
  -- agrees with the model on every case of one branch, so what catches it is
  -- exactly the evidence that the other branch is reached.
  , ("cmpxchg always stores (the arm that proves the unequal branch is reached)",
     wrongCmpxchgAlwaysStores, "rax")
  , ("cmpxchg never stores (the arm that proves the equal branch is reached)",
     wrongCmpxchgNeverStores, "rcx")
  , ("cmpxchg writes DEST := TEMP on the unequal branch, as the SDM's pseudo-code says",
     wrongCmpxchgSdmWriteBack, "rcx")
  , ("xadd forgets to write its source", wrongXaddNoSourceWrite, "rcx")
  , ("shld/shrd perform the SDM's \"no operation\" at a count of zero",
     wrongDshiftZeroCountWritesNothing, "rax")
  , ("shld/shrd call a count EQUAL to the operand size bad parameters",
     wrongDshiftBadAtWidth, "rax")
  , ("shrd fills from the source's top bits, as shld does", wrongShrdFillsFromSourceTop, "rax")
  , ("shld/shrd take CF from the result instead of the original destination",
     wrongDshiftCfFromResult, "cf")
  -- P1 BATCH 21 — the eight-byte compare-exchange.  Five arms; the first two are
  -- the branch-observation pair, and the second of them is the reason
  -- `cmpxchg8bStates` exists.
  , ("cmpxchg8b always stores (the arm that proves the unequal branch is reached)",
     wrongCmpxchg8bAlwaysStores, "mem@0000000000001fe0")
  , ("cmpxchg8b never stores (the arm that proves the equal branch is reached)",
     wrongCmpxchg8bNeverStores, "mem@0000000000001fe0")
  , ("cmpxchg8b compares EAX alone against the low half of the memory operand",
     wrongCmpxchg8bCompares32, "zf")
  , ("cmpxchg8b merges EDX:EAX into RDX:RAX instead of zero-extending",
     wrongCmpxchg8bMergesRegisters, "rdx")
  , ("cmpxchg8b stores EBX:ECX instead of ECX:EBX",
     wrongCmpxchg8bStoresSwapped, "mem@0000000000001fe0")
  -- ⭐⭐ P2 ITEM 1 (BATCH 22) — the segment base.  Four arms; the note above
  -- their definitions says why they are four claims and not four spellings.
  , ("a segment override is ignored", wrongSegBaseIgnored, "rax")
  , ("fs and gs read each other's base", wrongSegFsGsSwapped, "rax")
  , ("lea adds the segment base (the split that is the whole item)",
     wrongLeaAddsSegBase, "rax")
  , ("a segmented STORE lands at the effective address", wrongSegStoreUnsegmented,
     "mem@0000000000001fe0")
  -- ⭐⭐ P2 ITEM 2 (BATCH 23) — the LOCK vocabulary.  Four arms on the two
  -- OBSERVABLE edges (which forms are #UD, and the un-declined `xchg`), because
  -- the value channel cannot distinguish locked from unlocked at all.
  , ("the lock prefix is ignored, so an illegal lock executes", wrongLockIgnored,
     "mem@0000000000001fe0")
  , ("the lockable list is widened to any memory destination",
     wrongLockableIsAnyMemDest, "mem@0000000000001fe0")
  , ("the lockable list drops xadd and cmpxchg8b", wrongLockableOmitsRmw, "refused")
  , ("xchg at memory still refuses (the model before this batch)",
     wrongXchgMemStillRefuses, "refused")
  -- ⭐⭐ P2 ITEM 3 (BATCH 24) — the 64-bit immediate.  ONE arm, because there is
  -- exactly one thing about this form the model could get wrong.
  , ("movabs re-derives its immediate through the imm32 path",
     wrongMovabsImm32Path, "rax")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 2 — the first arms that are wrong RULES about
  -- vector arithmetic rather than a clobbered channel.
  , ("a packed add/subtract uses 64-bit lanes whatever the mnemonic says",
     wrongVbinLaneWidth, "xmm0")
  , ("psub computes SRC - DEST", wrongVbinSubReversed, "xmm0")
  , ("movdqa/movdqu ignore their register fields", wrongVmovFixedRegisters, "xmm4")
  , ("a packed operation writes ZF", wrongVbinWritesFlags, "zf")
  -- ⭐⭐ P2 VECTOR WAVE, BATCH 3 — the memory forms.
  , ("a vector load reads only eight bytes", wrongVload8Bytes, "xmm0")
  , ("a vector store writes only eight bytes", wrongVstore8Bytes,
     "mem@0000000000001fe0")
  , ("movdqu applies movdqa's alignment check", wrongVmovduAlsoAligns, "refused")
  -- ⭐⭐ P2 BATCH 20 — MOVHPS. All three share the substring `movhps` (D117).
  , ("movhps loads into the LOW quadword", wrongMovhpsLoadsLow, "xmm0")
  , ("movhps CLEARS the low half instead of preserving it", wrongMovhpsClearsLow,
     "xmm0")
  , ("movhps stores the LOW quadword", wrongMovhpsStoresLow,
     "mem@0000000000001fe0")
  -- ⭐⭐ P2 BATCH 36. The three `movlps` arms share that substring (D117); the
  -- cross-move and `movddup` arms are named for their own mnemonics.
  , ("movlps CLEARS the high half instead of preserving it", wrongMovlpsClearsHigh,
     "xmm0")
  , ("movlps loads into the HIGH quadword", wrongMovlpsLoadsHigh, "xmm0")
  , ("movlps stores the HIGH quadword", wrongMovlpsStoresHigh,
     "mem@0000000000001fe0")
  , ("movhlps/movlhps read the destination's own half", wrongMovhlReadsSameHalf,
     "xmm0")
  , ("movddup PRESERVES the high half instead of writing it",
     wrongMovddupPreservesHigh, "xmm0")
  , ("movddup duplicates the HIGH quadword", wrongMovddupDupsHigh, "xmm0")
  -- ⭐⭐ P2 BATCH 22 — PREFETCHh. Two arms, and no third: see the comment above
  -- `wrongPrefetchFaults` for why the hint field gets none.
  , ("prefetch faults on its operand", wrongPrefetchFaults, "refused")
  , ("prefetch loads its operand into rax", wrongPrefetchLoads, "rax")
  -- ⭐⭐ P2 BATCH 23 — PMOVMSKB. Three arms, one shared substring (D117).
  , ("pmovmskb reads the LOW bit of each byte", wrongPmovmskbLowBit, "rax")
  , ("pmovmskb reverses the lane order", wrongPmovmskbReversed, "rax")
  , ("pmovmskb merges instead of clearing 63:16", wrongPmovmskbMerges, "rax")
  -- ⭐⭐ P2 VECTOR WAVE, BATCH 5 — the cross-file moves, all three about ZEROING.
  -- ⭐ RESTORED WITH ITS VECTORS (D95).  It was removed at batch 5 when the two
  -- into-XMM vectors went, because an arm no vector can distinguish is a false
  -- entry in this list. `knownDivergences` brought the vectors back, so the arm
  -- has a subject again — and note that it plants EXACTLY the mistake x86isa
  -- makes, which is why it must be compared against the Lean model and not the
  -- oracle: `driveWrong` passes `[]` for the divergence list.
  , ("movd/movq into XMM merge instead of clearing the upper bits",
     wrongVmovgPreservesUpper, "xmm0")
  , ("movq xmm,xmm copies all 128 bits instead of zeroing the upper quadword",
     wrongVmovqCopiesAll, "xmm0")
  , ("movd out of XMM does not zero-extend its 32-bit GPR write",
     wrongVmovgFromXNoZeroExtend, "rcx")
  -- ⭐⭐ P2 VECTOR WAVE, BATCH 7 — the unpack group: which bits, not what value.
  -- ⭐⭐⭐ P2 BATCH 37 — the two-source shuffles.  The first is the design the
  -- batch's own decision record REFUSED; planting it is what tests the refusal.
  , ("shufps/shufpd take every lane from the source (the pshufd reading)",
     wrongShufpAllFromSource, "xmm0")
  , ("shufps/shufpd exchange their two operands", wrongShufpOperandSwap, "xmm0")
  , ("punpckl and punpckh read each other's half", wrongUnpackHalf, "xmm0")
  , ("an unpack interleaves source-first instead of destination-first",
     wrongUnpackOrder, "xmm0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 11 — the move family.  The first two are the
  -- batch's claim in its two directions; neither alone would say it.
  , ("movss/movsd from a register ZERO the upper bits instead of preserving them",
     wrongVmovsZeroesUpper, "xmm0")
  , ("movss/movsd from memory MERGE into the upper bits instead of clearing them",
     wrongVmovsldMergesUpper, "xmm0")
  , ("movss/movsd ignore their register fields", wrongVmovsFixedRegisters, "xmm4")
  , ("movss and movsd swap widths", wrongVmovsWidthSwapped, "xmm0")
  , ("a scalar store writes all sixteen bytes", wrongVmovsstStoresAll,
     "mem@0000000000001fe0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 0 — the harness.  One arm, and it is the whole
  -- claim: a planted XMM difference must be CAUGHT before one line of vector
  -- semantics is written.
  , ("an XMM register is clobbered (the harness's own red arm)",
     wrongXmmClobbered, "xmm3")
  -- ⭐⭐ ROW 77 STEP b (D401) — the MMX channel: one arm per new kind of key.
  , ("an MMX register is clobbered (the MMX channel's red arm)", wrongMmxClobbered, "mm3")
  , ("the x87 tag word is written as all-valid", wrongFpTagClobbered, "fptag")
  , ("the x87 TOP is forced to 0", wrongFpTopClobbered, "fptop")
  -- ⭐⭐ D402 — the MMX moves (row 77 batch 1).
  , ("movd into an MMX register merges instead of zero-extending", wrongMmovdMerges, "mm0")
  , ("movd out of an MMX register merges into the 64-bit GPR", wrongMmovdFromMerges, "rcx")
  , ("an MMX load leaves the x87 tag word as it was", wrongMmxLoadNoTouch, "fptag")
  , ("an MMX store leaves the x87 tag word as it was (x86isa's behaviour, D402 §2.2)", wrongMmxStoreNoTouch, "fptag")
  , ("movq mm, mm copies its destination", wrongMmovqReadsDst, "mm0")
  -- ⭐⭐ D404 d1 — the packed MMX binary operations.
  , ("an MMX low unpack consumes the high halves", wrongMmxUnpackHigh, "mm0")
  , ("MMX pandn complements the source", wrongMmxAndnSource, "mm0")
  -- ⭐⭐ D404 d2 — D404 §2 prediction 2: the reuse rule on the forms it does not reach.
  , ("the MMX high unpacks and pack reuse the XMM rule", wrongMmxReuseXmm, "mm0")
  -- ⭐⭐ D405 — the MMX twins of processor-refereed rows.
  , ("an MMX saturating twin wraps instead", wrongMmxSatWraps, "mm0")
  , ("a packed MMX operation ignores its destination", wrongMmxIgnoresDst, "mm0")
  -- ⭐⭐ D409 — the six MMX forms x86isa executes, and the XMM gate (D409 §3 prediction 2; the wrapping and reuse arms
  -- above were widened to paddus* and the two signed packs).
  , ("MMX paddsb/psubsb saturate unsigned", wrongMmxSignedSatUnsigned, "mm0")
  , ("an MMX signed pack swaps its operands' roles", wrongMmxPackSwapped, "mm0")
  -- ⭐⭐ D406 — the MMX shifts by immediate (D406 §3 prediction 2).
  , ("an MMX shift by immediate takes its count modulo the lane width", wrongMmxShiftModulo, "mm0")
  , ("MMX psra fills zeros", wrongMmxSraZeroFill, "mm0")
  , ("an MMX shift by immediate leaves the x87 tag word as it was", wrongMmxShiftNoTouch, "fptag")
  , ("an MMX word or dword shift treats the register as one lane", wrongMmxShiftOneLane, "mm0")
  -- ⭐⭐ D416 — the MMX shifts by a register or m64 count (D416 §7 prediction 3′).
  , ("an MMX shift by register/m64 count reads only the count's low byte", wrongMmxShiftCountLowByte, "mm0")
  , ("an MMX shift by register/m64 count takes it modulo the lane width", wrongMmxShiftCountModulo, "mm0")
  , ("MMX psra by register/m64 count fills zeros", wrongMmxShiftCountSraZeroFill, "mm0")
  , ("an MMX shift by m64 count reads the count from the destination", wrongMmxShiftCountFromDest, "mm2")
  , ("an MMX shift by register/m64 count leaves the x87 tag word as it was", wrongMmxShiftCountNoTouch, "fptag")
  , ("an MMX shift by m64 count reads only the count's low 32 bits", wrongMmxShiftCountLow32, "mm2")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — THE PACKED SHIFTS.  Four arms, and the
  -- first two are the batch: each is a model a careful reader would write, and
  -- each is bit-identical to the right one over a whole regime of counts.
  , ("a packed shift takes its count MODULO the lane width",
     wrongVshiftModuloCount, "xmm0")
  , ("a packed shift reads only the low BYTE of a register/memory count",
     wrongVshiftLowByteCount, "xmm0")
  , ("pslldq/psrldq are modelled as 64-bit-lane bit shifts",
     wrongVshiftdqIsLaneWise, "xmm0")
  , ("psraw/psrad shift in zeros instead of the sign bit",
     wrongVshiftAritheticIsLogical, "xmm0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 14 — THE PERMUTE GROUP.  Three arms, one per way
  -- the group can be got wrong that a green run would otherwise hide.
  --
  -- ⛔ THERE IS NO FOURTH ARM FOR THE ALIGNMENT RULE, AND ITS ABSENCE IS STATED
  -- RATHER THAN LEFT AS A GAP: every memory vector in this table is at a
  -- 16-byte-aligned address, so a model with the `#GP` branch deleted agrees
  -- with this one on all of them.  That rule is gated by the kernel
  -- (`vshufm_unaligned_faults`, `vshiftm_unaligned_faults`) and its red
  -- direction was demonstrated by deleting each branch in turn — each took its
  -- OWN theorem down and no other.
  , ("the permute's immediate fields are read in reverse order",
     wrongVshufReversedFields, "xmm0")
  , ("the permute reads its DESTINATION instead of its source",
     wrongVshufPermutesInPlace, "xmm2")
  , ("pshuflw/pshufhw permute all eight words instead of four",
     wrongVshufWholeRegisterWords, "xmm0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 15 — and the FIRST of these two is the arm D91
  -- recorded as impossible to write.  It reports in `refused`, not in a value.
  , ("a packed binary operation ignores its 16-byte alignment requirement",
     wrongVbinmIgnoresAlignment, "refused")
  , ("the packed binary memory form has its operands swapped",
     wrongVbinmOperandsSwapped, "xmm0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 17 — the packed compares.
  , ("pcmpgt compares its lanes as UNSIGNED",
     wrongVcmpUnsigned, "xmm0")
  , ("a packed compare writes 1 instead of an all-ones MASK",
     wrongVcmpBooleanNotMask, "xmm0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 18 — `packuswb`.  ⚠️ BOTH ARM NAMES CONTAIN
  -- `packuswb`, so one filter selects both — the defect batch 17 hit, where two
  -- arms of one batch shared no substring and `selftest` ran half of them and
  -- said PASS (D116 §5).
  , ("packuswb truncates instead of saturating",
     wrongPackuswbTruncates, "xmm0")
  , ("packuswb reads its source as UNSIGNED, clamping negatives to 255",
     wrongPackuswbUnsignedSource, "xmm0")
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 34 — the bitwise complement.  ⚠️ BOTH NAMES
  -- CONTAIN `andn`, so one filter selects both, which is the D116 §5 rule.
  , ("andn complements its SOURCE instead of its destination",
     wrongAndnComplementsSource, "xmm0")
  , ("andn is read as NAND, complementing the result instead of the destination",
     wrongAndnNand, "xmm0")
  -- ⭐⭐⭐ D432 §5.4 — the MXCSR moves, arms (a)-(e). ⚠️ EVERY NAME CONTAINS `mxcsr`, so one filter selects all five
  -- (D116 §5); (c) is caught ONLY at `mxcsrLoadStates` (F4 (C)), and (f) (no #GP) and (g) (the DAZ/FTZ guard) are not
  -- differential arms: set AD's plant and a theorem carry them.
  , ("ldmxcsr loads the flags only (bits 5:0), every control bit cleared", wrongLdmxcsrFlagsOnly, "mxcsr.ctl")
  , ("ldmxcsr keeps the pre-state's control half", wrongLdmxcsrKeepsControl, "mxcsr.ctl")
  , ("ldmxcsr forces the loaded RC to 0", wrongLdmxcsrRcZero, "mxcsr.ctl")
  , ("stmxcsr stores the power-up 0x1F80", wrongStmxcsrPowerUp, "mem@0000000000001fe0")
  , ("stmxcsr stores eight bytes", wrongStmxcsrEightBytes, "mem@0000000000001fe0")
  -- ⭐⭐⭐ D436 part A — the legacy compares, arms (c)-(g), (j)-(l) and (m). ⚠️ EVERY NAME CONTAINS `D436 cmp`, so one
  -- filter selects all nine (`cmp` alone would also select the cmpxchg arms). (e), (g) and (m) are caught only at
  -- `cmpStates` (F7 (A)): the 88 never present the lanes they need.
  , ("D436 cmp: a QNaN signals at imm8 bit 0, not at bits 1:0 = 1 or 2", wrongCmpSignalsBit0, "mxcsr.ie")
  , ("D436 cmp: unordered is false at every predicate", wrongCmpUnordFalse, "xmm0")
  , ("D436 cmp: ±0 compared by their bits", wrongCmpSignedZeros, "xmm0")
  , ("D436 cmp: two negatives compared by magnitude", wrongCmpNegMagnitude, "xmm0")
  , ("D436 cmp: DE beside a NaN", wrongCmpDeBesideNaN, "mxcsr.de")
  , ("D436 cmp: an SNaN is silent at a quiet predicate", wrongCmpSnanQuiet, "mxcsr.ie")
  , ("D436 cmp: the scalar form zeroes bits 127:w", wrongCmpScalarZeroesHi, "xmm0")
  , ("D436 cmp: only lane 0's flags reach MXCSR", wrongCmpLane0Flags, "mxcsr.de")
  , ("D436 cmp: binary64 read as binary32", wrongCmpPdAsPs, "xmm0")
  -- ⭐⭐⭐ D437 part A — MINPD/MAXPD and the fences. ⚠️ EVERY NAME CONTAINS `D437 partA`, so one filter selects all six.
  -- (d) and (e)'s lane 1 are caught only at `minmaxStates` (D437 §12: the 88 never present those lanes).
  , ("D437 partA: minpd/maxpd return the destination on a NaN or a tie", wrongMinmaxPdDest, "xmm0")
  , ("D437 partA: minpd/maxpd read binary64 as binary32", wrongMinmaxPdAsPs, "xmm0")
  , ("D437 partA: minpd/maxpd raise only lane 0's flags", wrongMinmaxPdLane0Flags, "mxcsr.de")
  , ("D437 partA: minpd/maxpd return an SNaN source quieted", wrongMinmaxPdQuietsSnan, "xmm0")
  , ("D437 partA: minpd/maxpd read a zero pair as minNum/maxNum", wrongMinmaxPdSignedZeros, "xmm0")
  , ("D437 partA: a fence or PAUSE writes ZF", wrongHintopWritesZf, "zf")
  -- ⭐ D441 §13 — the packed square roots and VPCMPEQQ. ⚠️ EVERY NAME CONTAINS `D441 b4`, so one filter selects all seven.
  , ("D441 b4: sqrtpd reads binary64 as binary32", wrongSqrtpdAsPs, "xmm1")
  , ("D441 b4: sqrtpd roots lane 0 only", wrongSqrtpdLane0, "xmm1")
  , ("D441 b4: sqrtps/sqrtpd ignore MXCSR.RC", wrongSqrtpIgnoresRC, "xmm1")
  , ("D441 b4: sqrtps/sqrtpd return the sign-less indefinite", wrongSqrtpSignlessIndef, "xmm1")
  , ("D441 b4: vpcmpeqq compares dwords", wrongVpcmpeqqDwords, "xmm0")
  , ("D441 b4: vpcmpeqq at ymm is never equal", wrongVpcmpeqqNeverEqual, "xmm0")
  , ("D441 b4: vpcmpeqq at ymm keeps the high lane", wrongVpcmpeqqKeepsHigh, "ymmhi0")
  -- ⭐⭐ D413 — the register-encoding arms; each is silent on master's vectors (red backwards).
  , ("D413 (a) r8-r15 operands alias rax-rdi (REX.R/REX.B ignored)", wrongExtRegAlias, "r8")
  , ("D413 (b) spl/bpl/sil/dil read as ah/ch/dh/bh (bare REX ignored)", wrongByteRegLegacy, "rsi")
  , ("D413 (c) jcc rel32 zero-extended instead of sign-extended", wrongRel32Unsigned, "rip")
  -- ⭐⭐ D478 (record 58) — the 16-byte rule at six more reference-model functions, priced in `refused`. ⚠️ EVERY NAME
  -- CONTAINS `D478`, so one filter selects all four.
  , ("D478 ADDPS/ADDPD m128 ignore the 16-byte alignment rule", wrongVparithmIgnoresAlignment, "refused")
  , ("D478 SQRTPS m128 ignores the 16-byte alignment rule", wrongVsqrtpsmIgnoresAlignment, "refused")
  , ("D478 CVTPD2PS m128 ignores the 16-byte alignment rule", wrongVcvtpd2psmIgnoresAlignment, "refused")
  , ("D478 packed CMPPS/CMPPD m128 ignore the 16-byte alignment rule", wrongVcmpmIgnoresAlignment, "refused")
  -- ⭐ Z1-0 (D481) P5: the MAXVL = 512 rule, each direction. ⚠️ BOTH NAMES CONTAIN `Z1-0`, so one filter selects them.
  , ("Z1-0: a VEX write keeps ZMM bits 511:256", wrongVexKeepsZmmHi, "zmmhi0")
  , ("Z1-0: a legacy SSE write zeroes ZMM bits 511:256", wrongLegacyZeroesZmmHi, "zmmhi0")
  -- ⭐⭐ D600 (record 59) — the effective address, read whole by LEA. ⚠️ EVERY NAME CONTAINS `D600`, so one filter selects all twelve.
  , ("D600 LEA reads an index scale of 1 as 2", wrongLeaEa (eaScaleReadAs .s1 .s2), "rax")
  , ("D600 LEA reads an index scale of 2 as 4", wrongLeaEa (eaScaleReadAs .s2 .s4), "rax")
  , ("D600 LEA reads an index scale of 8 as 4", wrongLeaEa (eaScaleReadAs .s8 .s4), "rax")
  , ("D600 LEA drops the index", wrongLeaEa eaNoIndex, "rax")
  , ("D600 LEA drops the base", wrongLeaEa eaNoBase, "rax")
  , ("D600 LEA drops the displacement beside an index", wrongLeaEa eaNoDispBesideIndex, "rax")
  , ("D600 LEA exchanges the base and the index", wrongLeaEa eaBaseIndexSwapped, "rax")
  , ("D600 a load adds the segment base only beside a displacement", wrongSegOnlyBesideDisp, "rax")
  , ("D600 an access reads an index scale of 1 as 2", wrongAccessScale .s1 (· <<< 1), "rax")
  , ("D600 an access reads an index scale of 2 as 4", wrongAccessScale .s2 (· <<< 1), "rax")
  , ("D600 an access reads an index scale of 4 as 8", wrongAccessScale .s4 (· <<< 1), "rax")
  , ("D600 an access reads an index scale of 8 as 4", wrongAccessScale .s8 (· >>> 1), "rax")
  -- ⭐ D619 (row 340): two narrower lockable lists, each ZERO on the table before its 15 vectors.
  , ("D619 a lock is taken at 64 bits alone", wrongLockNarrower true false, "refused")
  , ("D619 a lock is taken from a register source alone", wrongLockNarrower false true, "refused") ]

/-- ⭐⭐ THE SHARD SELECTION, DEFINED ONCE.  `selftest-shard` runs the arms these
indices name, and `selftest-shards` checks these indices — so the gate exercises
the SAME function the shards do.

⛔ A FIRST DRAFT HAD THE GATE RECOMPUTE `i % n == j` FOR ITSELF, which is a
tautology wearing a gate's clothes: it agreed with the shard because both were
written from the same sentence, and it would have gone on agreeing if the shard's
rule changed underneath it.  That is the identical defect this session had
already made once, in `scripts/check_driver_cr4.py`'s selftest — a red arm that
cannot fail.  Naming a class confers no immunity from it.  One function, two
callers.

⚠️ STRIDE rather than contiguous block: arms differ in cost (the string group's
are dearer than the flag singles'), so a contiguous split would leave the
wall-clock decided by whichever shard inherited the expensive neighbours. -/
def shardIndices (k n : Nat) : List Nat :=
  (List.range selftestArms.length).filter (fun i => i % n == k - 1)

/-! ## The indexed comparator's own gate (row 130)

`compareRecs` was linear search until row 130 and is a first-match hash index
now.  These checks hold the new body to the old one's output, so the speed-up
cannot change a verdict. -/

/-- Every disagreement, one line each, in order: a stricter receipt than
`renderReport`, which shows counts and the first twenty only. -/
def renderAllDetails (r : Report) : String :=
  String.intercalate "\n" (r.details.map fun d =>
    s!"[{d.cls}] {d.id} ({d.mnemonic}) {d.field}: {d.lhs} | {d.rhs}")

/-- ⛔ THE MUTANT, KEPT IN THE BINARY SO THE GATE PROVES IT CAN FAIL: the index
built LAST-match, i.e. a plain overwriting insert.  The duplicate-id arm must
tell it from `firstById`. -/
def lastByIdMutant (bs : List Rec) : Std.HashMap String Rec :=
  bs.foldl (fun m b => m.insert b.id b) {}

/-- The duplicate-id fixture: one record in `as`, two records with its id in
`bs`, the FIRST equal to it and the second differing in `rax`.  First-match
reads it matched; last-match reads one unexplained `spec` disagreement. -/
def dupIdFixture : List Rec × List Rec :=
  let a : Rec := { id := "fixture.dup/0", mnemonic := "fixture",
                   post := [("rax", "0x1")], undef := [], leak := false }
  (([a] : List Rec), ([a, { a with post := [("rax", "0x2")] }] : List Rec))

/-- The duplicate-id arm, over a given index builder: does the fixture read
first-match (matched 1, no details), as `compareRecsListRef` reads it? -/
def dupIdArm (build : List Rec → Std.HashMap String Rec) : Bool :=
  let (as, bs) := dupIdFixture
  let r := compareRecsBy (build bs) [] as
  let ref := compareRecsListRef [] as bs
  r.matched == 1 && r.details.isEmpty && renderReport r == renderReport ref
    && renderAllDetails r == renderAllDetails ref

/-- ⭐ paper's LOW 1 on #176: the declared divergences classed 0 cases in every pair,
because no selftest arm lands on a `knownDivergences` entry, so the indexed path's
handling of an `oracle-divergence` (the `diverged` count and its details) was never
compared with the reference.  This plants three entries built from the pair's OWN
first three disagreements, one per matching branch of `classify`: (1) restricted to
the disagreement's pre-state (`states`), (2) restricted to its value pair (`pair`) as well,
(3) every pre-state at which that vector and field disagree (D673: an entry without states
excuses nothing).  Empty when the pair has fewer than three. -/
def plantedDivergences (ds : List Disagreement) : List KnownDivergence :=
  let vecOf (d : Disagreement) : String := toString (d.id.takeWhile (· != '/'))
  let mk (d : Disagreement) (st : List Nat) : KnownDivergence :=
    { vec := vecOf d, field := d.field, source := "compare-index-selftest plant",
      note := "planted, not a measurement", states := st }
  -- ⭐ paper's LOW on #181: entry 3 matches a whole (vector, field), so if it shared d1's or
  -- d2's it would also class their cases and mask a broken narrower branch.  d3 is therefore
  -- the first later disagreement whose (vector, field) is NEITHER d1's NOR d2's.
  let key (d : Disagreement) : String × String := (vecOf d, d.field)
  match ds with
  | d1 :: d2 :: rest =>
    match rest.find? (fun d => key d != key d1 && key d != key d2) with
    | some d3 =>
      [ mk d1 [caseState d1.id],
        { mk d2 [caseState d2.id] with pair := some (d2.lhs, d2.rhs) },
        mk d3 ((ds.filter (fun d => key d == key d3)).map (caseState ·.id)) ]
    | none => []
  | _ => []

/-- The planted entry, by position, that classes NO case when run ALONE (the fast path), or
`none` when every entry classes at least one.  The combined run shows the classing fires; this
shows that EACH form of entry (pre-state, pair, every state of a vector+field) does (paper's LOW on
#181). -/
def firstUnclassedEntry (planted : List KnownDivergence) (as bs : List Rec) : Option Nat :=
  (planted.zipIdx.find? (fun (e, _) => (compareRecs [e] as bs).diverged == 0)).map (·.2)

/-- Run the gate.  Arms: (1) the duplicate-id fixture reads first-match;
(2) the last-match mutant FAILS arm 1, so the arm can fail; (3) over three
wrong models, the indexed comparator renders byte-equal to the reference, in
both directions, with no divergences, with the declared ones, and with three
PLANTED from the pair's own disagreements (`plantedDivergences`), on a case set
that holds every disagreeing case plus a stride sample, against a REVERSED `bs` so
no lookup lands at the front by luck; each pair must disagree at least once, and
the planted pair must class at least one case as `oracle-divergence`.  The
declared list classes 0 cases at this case set; the planted one is what exercises
the classing.

⚠️ LIMIT, printed beside the PASS line too: the case set is every disagreement
the INDEXED comparator finds, plus a 1-in-`stride` sample (~1000 cases).  A case
the indexed path wrongly reads as matched, outside the sample, is in neither
report, so equality cannot see it: a defect at a rate under ~1/1000 of the
non-disagreeing cases is invisible here.  The full reference would close that and
costs the old quadratic time (2,255.8 s for one pair on yukon), so it is declared
rather than run. -/
def compareIndexSelftest : IO Bool := do
  let mut ok := true
  if dupIdArm firstById then
    IO.println "  ✔ duplicate id: the index keeps the FIRST record, as `find?` did"
  else
    IO.println "  ⛔ duplicate id: the index does not read first-match"; ok := false
  if dupIdArm lastByIdMutant then
    IO.println "  ⛔ mutant: a LAST-match index passes the duplicate-id arm, so the arm \
cannot fail"; ok := false
  else
    IO.println "  ✔ mutant: a LAST-match index FAILS the duplicate-id arm (the arm can fail)"
  let good := parseRecords (emitAll step 4)
  let dupGood := good.length - (firstById good).size
  IO.println s!"  ids: {good.length} cases in the correct model's records, \
{dupGood} duplicate id(s)"
  -- ⛔ D405 §7: the three arms are chosen BY NAME, never by position. They were `[0, n / 2, n - 1]`, and D404/D405
  -- appended wrong models to `selftestArms`, so `n / 2` slid from `every nop advances RIP by one byte` onto `retq
  -- jumps without popping`, whose 2 disagreements cannot be planted from, and the selftest reddened on a list that only
  -- grew. These are the three arms master 4db7305's CI run 44983477008 ran (read from its log, not re-derived from
  -- this file: an offline count of the list named the wrong middle arm); a name not in the list is REFUSED.
  let pickNames := ["inc clobbers CF", "every nop advances RIP by one byte",
    "andn is read as NAND, complementing the result instead of the destination"]
  let mut pairs := 0
  let mut entryRuns := 0
  for pick in pickNames do
    match selftestArms.find? (·.1 == pick) with
    | none => IO.println s!"  ⛔ no selftest arm named `{pick}`"; ok := false
    | some (name, wrong, _) =>
      let bad := parseRecords (emitAll wrong 4)
      for (lbl, xs, ys) in [("good→wrong", good, bad), ("wrong→good", bad, good)] do
        -- the disagreeing ids, found with the FAST comparator, then re-checked by the
        -- reference over the chosen set.  ⚠️ This cannot see a case the fast path
        -- misreads as MATCHED outside the stride sample (see the LIMIT above).
        let hotDs := (compareRecs [] xs ys).details
        let hot := hotDs.map (·.id)
        let hotSet := hot.foldl (fun (m : Std.HashMap String Unit) k => m.insert k ()) {}
        let stride := max 1 (xs.length / 1000)
        let chosen := (xs.zipIdx).filterMap fun (x, k) =>
          if hotSet.contains x.id || k % stride == 0 then some x else none
        let ysRev := ys.reverse
        -- paper's LOW 1 on #188: classify assigns harness / refusal / undefined-region BEFORE the divergence test,
        -- so an entry planted from one of those would class 0 alone with nothing wrong (a false RED).  Plant from
        -- the `spec` disagreements only: the class a declared divergence can re-class.  (Since D432 §13 a refusal
        -- is re-classed too, but only by an entry in `refusedDeclared`'s shape, which `plantedDivergences` never
        -- builds; that branch's arms are the `#guard`s after `classify`.)
        let planted := plantedDivergences (hotDs.filter (·.cls == "spec"))
        if planted.isEmpty then
          IO.println s!"  ⛔ {name} {lbl}: fewer than three disagreements (the third on a \
(vector, field) neither of the first two has), nothing to plant"
          ok := false
        else
          entryRuns := entryRuns + 1
          let branches := ["pre-state", "pair", "vector+field"]
          match firstUnclassedEntry planted chosen ysRev with
          | some j =>
            IO.println s!"  ⛔ {name} {lbl}: planted entry {j + 1} ({branches[j]?.getD "?"}) \
classes 0 cases alone, so that branch of the classing is not shown to fire"; ok := false
          | none =>
            -- the arm can fail: an entry-1 mutant pinned to a pre-state no case has
            let mutant := match planted with
              | e :: rest => { e with states := [777777777] } :: rest
              | [] => []
            -- paper's LOW 2 on #188: the pair branch's own mutant, a pair no value ends in
            let mutant2 := match planted with
              | e1 :: e2 :: rest => e1 :: { e2 with pair := some ("<none>", "<none>") } :: rest
              | l => l
            match firstUnclassedEntry mutant chosen ysRev, firstUnclassedEntry mutant2 chosen ysRev with
            | some 0, some 1 =>
              IO.println s!"  ✔ {name} {lbl}: each planted entry classes ≥ 1 case alone; \
an entry-1 (pre-state) mutant and an entry-2 (pair) mutant that class nothing each FAIL this \
arm (the combined run still classes {(compareRecs mutant chosen ysRev).diverged} and \
{(compareRecs mutant2 chosen ysRev).diverged})"
            | r1, r2 =>
              IO.println s!"  ⛔ {name} {lbl}: a mutant that classes nothing passes the per-entry \
arm (entry-1 mutant → {r1}, entry-2 mutant → {r2}; wanted some 0 and some 1), so the arm \
cannot fail"; ok := false
        for (dl, divs) in [("no divs", ([] : List KnownDivergence)),
                           ("declared divs", knownDivergences),
                           ("planted divs", planted)] do
          let rNew := compareRecs divs chosen ysRev
          let sNew := renderReport rNew ++ "\n" ++ renderAllDetails rNew
          let rRef := compareRecsListRef divs chosen ysRev
          let sRef := renderReport rRef ++ "\n" ++ renderAllDetails rRef
          pairs := pairs + 1
          if sNew != sRef then
            IO.println s!"  ⛔ {name} {lbl} ({dl}): the indexed report DIFFERS from \
the reference over {chosen.length} cases"; ok := false
          else if rRef.details.isEmpty then
            IO.println s!"  ⛔ {name} {lbl} ({dl}): no disagreement in {chosen.length} \
cases, so equality here is vacuous"; ok := false
          else if dl == "planted divs" && rRef.diverged == 0 then
            IO.println s!"  ⛔ {name} {lbl} ({dl}): the planted entries classed 0 cases, \
so the classing is not compared"; ok := false
          else
            IO.println s!"  ✔ {name} {lbl} ({dl}): byte-equal over {chosen.length} of \
{xs.length} cases, {rRef.details.length} disagreements, \
{rRef.diverged} classed oracle-divergence"
  IO.println s!"  {pairs} report pairs compared"
  IO.println "  limit: the case set is every disagreement the indexed path finds plus a \
~1/1000 stride sample, so a misread-as-matched case outside the sample is not seen"
  IO.println "  limit: the per-entry arm shows each branch FIRES, and the pre-state and pair mutants show \
each restriction BINDS when it excludes everything; a branch that only PARTLY degrades still classes \
≥ 1 case and is not seen here"
  return ok && pairs == 3 * 2 * pickNames.length && entryRuns == 2 * pickNames.length

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", out] =>
      let n := 8
      writeLines out (emitAll step n)
      IO.println s!"emitted {allVectors.length} vectors × {(preStates 1 n).length} pre-states \
+ {caseCount n - allVectors.length * (preStates 1 n).length} designed cases (`statesFor`: the MXCSR loads, the compares, \
CVTPS2PD, MINPD/MAXPD, the forms that read a flag, multiply and divide, the counts from CL, the two uncoupled, and the edges of D678, D681 and D683) = {caseCount n} cases → {out}"
      return 0
  | ["emit-acl2", out] =>
      let n := 8
      let cases := allVectors.flatMap fun v =>
        (statesFor v preStateSeed n).zipIdx.map fun (pre, i) => acl2Case v i pre windows
      let hdr := ["; GENERATED by `x86lean-diff emit-acl2`. Do not edit.",
                  "; The differential cases as ACL2 data; scripts/x86isa_driver.lisp maps over it.",
                  "(in-package \"X86ISA\")", "", "(defconst *x86lean-cases*", " '("]
      writeLines out (hdr ++ cases ++ ["  ))"])
      IO.println s!"emitted {caseCount n} ACL2 cases → {out}"
      return 0
  -- ⭐ V3 (D341): the three encoding modes walk the MAIN table's `vectors` by default — the
  -- population `claimed_forms.py`, `primitive_census.py` and `asm_front.py` count — and
  -- `allVectors` (with the VEX twins') when given a trailing `all`, which is how
  -- `check_encodings.py` holds the VEX bytes against the assembler too.
  | "emit-asm" :: out :: rest =>
      let vs := if rest == ["all"] then allVectors else vectors
      let hdr := ["\t.text"]
      let body := vs.map (fun v => s!"{v.id}:\t{v.asm}")
      writeLines out (hdr ++ body ++ ["\tnop"])
      IO.println s!"wrote {vs.length} forms → {out}"
      return 0
  | "expected-lengths" :: out :: rest =>
      let vs := if rest == ["all"] then allVectors else vectors
      writeLines out (vs.map (fun v => s!"{v.id} {v.instr.len} {v.bytes}"))
      return 0
  -- ⭐⭐ P2 ITEM 1: THE AST'S OWN ANSWER TO "does this vector carry a segment
  -- override", emitted so `seg_findings` in `scripts/check_encodings.py` can hold THREE
  -- independent sources against each other — the hand-written AT&T text, the
  -- ASSEMBLER's bytes, and this.  It replaces a Lean theorem that compared the
  -- AST against the bytes over all 784 vectors and cost 4 200 ms of kernel time
  -- doing it, almost all of that in `String.toList` (measured: 7.9 s for the
  -- byte half alone against 0.4 s for the AST half).  Reading a string is what
  -- Python is for; deciding a `match` is exhaustive is what the compiler is for.
  | "segment-decls" :: out :: rest =>
      let vs := if rest == ["all"] then allVectors else vectors
      -- ⭐ P2 ITEM 2 ADDED THE THIRD COLUMN.  The LOCK prefix has exactly the
      -- shape the segment override had — an AT&T token, a prefix byte, and an
      -- AST field — and it acquired the same three-source cross-check for the
      -- same reason, plus one this batch found the hard way: objdump prints
      -- `f0` as its OWN instruction line, so an ungated harness reads a locked
      -- vector as a one-byte instruction and a model that DROPPED the prefix
      -- would agree with that reading.
      writeLines out (vs.map (fun v =>
        let eas := X86.Op.eas v.instr.op
        let segs := eas.filterMap Ea.seg
        s!"{v.id} {match segs with | [] => "-" | g :: _ => g.name} \
{if eas.any Ea.lock then "lock" else "-"}"))
      return 0
  -- D673: the declared list as this binary holds it, for `scripts/check_declared_values.py`: vector, field, states; the count last.
  | ["declared", out] =>
      writeLines out (knownDivergences.map (fun d =>
        s!"{d.vec}\t{d.field}\t{String.intercalate "," (d.states.map toString)}") ++ [s!"ENTRIES\t{knownDivergences.length}"])
      IO.println s!"wrote {knownDivergences.length} declared divergences → {out}"
      return 0
  | ["compare", a, b] =>
      let ra := parseRecords (← readLines a)
      let rb := parseRecords (← readLines b)
      let r := compareRecs knownDivergences ra rb
      IO.println (renderReport r)
      -- ⭐⭐ THE DIVERGENCE LIST, GATED IN THE OTHER DIRECTION.  A declared entry
      -- that produced NO disagreement in this run is a FAILURE, not a quiet
      -- success: either the oracle was fixed (delete the entry, and restore the
      -- vector to ordinary comparison) or THIS MODEL has drifted into agreeing
      -- with an answer the SDM and K say is wrong. Both need a human; neither
      -- may pass silently.
      --
      -- ⛔ WITHOUT THIS ARM THE LIST WOULD BE A PLACE TO HIDE RED — a declared
      -- divergence that no longer happens would go on excusing a field forever,
      -- and the excuse would be invisible because nothing prints an entry that
      -- never fires.
      -- ⭐ D331: a per-state declaration is a per-state claim, so ONE listed state that did not diverge is enough. D673: and the
      -- disagreement there must be one that THIS entry excuses (`deadStates`).
      let stale := deadStates knownDivergences r.details
      if !stale.isEmpty then
        IO.println "⛔ DECLARED ORACLE DIVERGENCES THAT DID NOT OCCUR:"
        for (d, dead) in stale do
          IO.println s!"   {d.vec} / {d.field} at states {dead} ({d.note}) — declared divergent \
against: {d.source}"
        IO.println "   Either the oracle was FIXED (delete the entry and let the \
field be compared again) or this model has drifted into agreeing with a \
known-wrong answer. A divergence list is only honest while every entry in it is \
still true."
        return 1
      if r.unexplained > 0 || r.missing > 0 || r.leaks > 0 then return 1 else return 0
  -- ⭐ `selftest <substring>` RUNS ONLY THE ARMS WHOSE NAME MATCHES, and it
  -- exists because of what a deletion probe costs.  Every batch here tests its
  -- "is this coverage load-bearing?" claim by DELETING the coverage and
  -- re-running the arm that depends on it (D13, D14, batch 5's constant, D21) —
  -- and a full `selftest` re-emits the whole vector table twice per arm,
  -- twenty-three times over, which at batch 10's size is about eleven minutes
  -- for a question about one arm.
  --
  -- ⚠️ IT IS A FILTER, NOT A SECOND SELFTEST.  The arms it runs are the same
  -- arms, driven by the same `driveWrong`, and the no-argument form is
  -- unchanged and is what CI runs.  A probe mode that could pass while the real
  -- gate failed would be worse than the eleven minutes.
  -- ⭐⭐⭐ THE SHARDED SELFTEST (P2 vector wave, batch 4 — a CI cost repair).
  --
  -- Step 9 of `ci.yml` runs every arm over every vector, and BOTH numbers grow
  -- every batch: 23 arms over 46,320 cases at P1 batch 14 became 90 over 70,950
  -- here, ~2.6 min per arm marginal, i.e. hours. It is the dominant cost of CI
  -- and it parallelises perfectly, because the arms are independent by
  -- construction.
  --
  -- ⛔ AND SHARDING A COVERAGE GATE IS EXACTLY HOW A COVERAGE GATE SILENTLY
  -- STOPS COVERING. If the shard arithmetic and the CI matrix ever disagree,
  -- some arms run twice (harmless) or NEVER (a gate reporting CLEAN about arms
  -- nobody ran) — the defect this repository keeps finding, introduced into the
  -- instrument that finds it. So the partition is computed HERE, from
  -- `selftestArms.length`, and never written down anywhere else: growing the arm
  -- list cannot leave an arm uncovered. `selftest-shards` is the gate that says
  -- so, and `scripts/check_ci_shards.py` is what holds the CI matrix to the same
  -- `n`.
  --
  -- ⚠️ THE SPLIT IS BY STRIDE, NOT BY CONTIGUOUS BLOCK: arms differ in cost (the
  -- string group's are dearer than the flag singles'), and a contiguous split
  -- would put the expensive neighbours in one shard and leave the wall-clock
  -- decided by that shard alone.
  | ["selftest-shard", ks, ns] =>
      match ks.toNat?, ns.toNat? with
      | some k, some n =>
        if n == 0 || k == 0 || k > n then
          IO.println s!"⛔ bad shard {k}/{n}: need 1 ≤ k ≤ n"; return 2
        else
          let arms := (shardIndices k n).filterMap (fun i => selftestArms[i]?)
          IO.println s!"harness selftest — SHARD {k} of {n}: \
{arms.length} of {selftestArms.length} arms"
          let mut ok := true
          for a in arms do
            let r ← driveWrong a.1 a.2.1 a.2.2
            ok := ok && r
          if ok then IO.println s!"shard {k}/{n}: PASS ({arms.length} arms)"; return 0
          else IO.println s!"shard {k}/{n}: FAIL"; return 1
      | _, _ => IO.println "⛔ selftest-shard takes two numbers: k n"; return 2

  -- ⭐ THE PARTITION GATE.  Runs NO arm — it is a property of the arithmetic
  -- alone — so it costs milliseconds and can be run on every push beside the
  -- shards it describes.  It asserts that shards 1..n TOGETHER name every arm
  -- EXACTLY ONCE: no arm missed (a silent coverage loss) and none duplicated
  -- (wasted wall-clock that would also hide a miss elsewhere in the count).
  | ["selftest-shards", ns] =>
      match ns.toNat? with
      | some n =>
        if n == 0 then IO.println "⛔ n must be ≥ 1"; return 2 else
        let total := selftestArms.length
        let covered := (List.range n).flatMap fun j => shardIndices (j + 1) n
        let sorted := covered.mergeSort (· ≤ ·)
        let expected := List.range total
        if sorted == expected then
          IO.println s!"shard partition gate: CLEAN — shards 1..{n} name all \
{total} arms exactly once"
          return 0
        else
          IO.println s!"⛔ shard partition gate: FAIL — shards 1..{n} name \
{sorted.length} arm slots for {total} arms; some arm is missed or duplicated"
          return 1
      | _ => IO.println "⛔ selftest-shards takes a number"; return 2

  -- ⭐ ROW 130: the indexed comparator's gate.  About 3.5 minutes (three wrong
  -- models emitted once each, plus the correct one); it calls no `driveWrong`.
  | ["compare-index-selftest"] =>
      IO.println "compare-index selftest — the indexed compareRecs against the linear reference:"
      if ← compareIndexSelftest then
        IO.println "compare-index selftest: PASS"; return 0
      else
        IO.println "compare-index selftest: FAIL"; return 1

  | ["selftest", pat] =>
      let arms := selftestArms.filter (fun a => ((a.1.splitOn pat).length > 1))
      if arms.isEmpty then
        IO.println s!"no selftest arm matches \"{pat}\" — names are:"
        for a in selftestArms do IO.println s!"  {a.1}"
        return 2
      IO.println s!"harness selftest (filtered by \"{pat}\") — {arms.length} of \
{selftestArms.length} arms:"
      let mut ok := true
      for a in arms do
        let r ← driveWrong a.1 a.2.1 a.2.2
        ok := ok && r
      if ok then IO.println "filtered selftest: PASS"; return 0
      else IO.println "filtered selftest: FAIL"; return 1
  -- P1 BATCH 14: the `undefined` column on its own, so the gate is CHEAP to
  -- probe.  A discipline expensive to exercise gets exercised less; the full
  -- selftest is twenty minutes and this is seconds.
  | ["undefined-column"] =>
      -- ⛔ AND THE LEAK CHECK RUNS HERE TOO, because the batch that added it
      -- could not probe it: `driveWrong` compares two models and never looks at
      -- `Report.leaks`, so an arm that broke `undefinedLeaked` still reported
      -- PASS. The leak count was reachable only through the no-argument
      -- selftest's control — twenty-one minutes — which is a discipline
      -- expensive enough to exercise that it stops being exercised.
      let ok ← checkUndefinedColumn 4
      let recs := parseRecords (emitAll step 4)
      let leaks := (recs.filter (·.leak)).length
      if leaks == 0 then
        IO.println s!"  ✔ oracle leaks: 0 of {recs.length} cases (every undefined \
register equals the AST-level declaration)"
      else
        IO.println s!"  ⛔ oracle leaks: {leaks} of {recs.length} cases — an oracle bit \
reached something no form declares undefined, or a declared register did not move"
      -- ⭐ D226: the leak check's own red arm.  Its cursor conjunct is new, and a
      -- conjunct no input can falsify is not a gate; the plant must fire on
      -- EXACTLY the cases that draw, and on at least one.
      let (pc, pd, pf) := cursorPlantCounts 4
      let plantOk := pc == recs.length && pd > 0 && pf == pd
      if plantOk then
        IO.println s!"  ✔ cursor plant: the leak check fires on {pf} of {pc} cases, \
exactly the {pd} that draw a bit (a draw count that reads a drawn bit is caught)"
      else
        IO.println s!"  ⛔ cursor plant: fires on {pf} of {pc} cases, but {pd} draw a bit \
(cases emitted: {recs.length}) — the leak check does not see the cursor"
      -- ⭐ D729: and under oracles in which any two drawn bits differ.
      let (np, most, pl, old, k7, fl, _) := pairCounts 4
      let pairOk := np > 0 && most ≤ 128 && pl == 0 && old == 0 && k7 == np && fl == np
      IO.println s!"  {if pairOk then "✔" else "⛔"} pairs of drawn bits: {pl} leaks in the {np} cases that draw two bits or more (at most {most}; 128 is what \
the seven patterns part); a step that reads whether two of them differ is seen in {k7} (K7) and {fl} (DF) of {np}, and by the two opposite runs in {old}"
      return (if ok && leaks == 0 && plantOk && pairOk then 0 else 1)
  | ["selftest"] =>
      -- ⛔ THIS BRANCH USED TO BE TWENTY-THREE HAND-WRITTEN `driveWrong` CALLS
      -- WITH TWENTY-THREE HAND-NAMED BINDINGS AND A TWENTY-THREE-TERM
      -- CONJUNCTION, while `selftestArms` — introduced one batch earlier for the
      -- filtered probe — carried a doc comment claiming the two "cannot drift
      -- apart".  They had already drifted: the table was read ONLY by the
      -- filtered mode, so an arm added to it ran in a probe and NEVER IN CI.
      -- P1 batch 11 added four arms, watched them pass under `selftest <pat>`,
      -- and found the no-argument form still announcing "twenty-three".
      -- ⇒ The literal in the banner was the honest half; the doc comment was the
      -- lie, and a reassuring comment is what lets a false claim survive.
      -- See docs/DECISIONS.md D29.
      IO.println s!"harness selftest — {selftestArms.length} deliberately wrong \
models, each must be caught:"
      let mut ok := true
      for (name, wrong, field) in selftestArms do
        let caught ← driveWrong name wrong field
        ok := ok && caught
      -- and the control: the correct model against itself must be SILENT
      let good := parseRecords (emitAll step 4)
      let r := compareRecs [] good good
      let silent := r.unexplained == 0 && r.explained == 0 && r.missing == 0 && r.leaks == 0
      if silent then
        IO.println s!"  ✔ control: the model against itself is silent ({r.matched}/{r.cases} \
cases identical, 0 oracle leaks)"
      else
        IO.println s!"  ⛔ control: the model DISAGREES WITH ITSELF — {renderReport r}"
      -- P1 BATCH 14: the published `undefined` column against what is drawn.
      let colOk ← checkUndefinedColumn 4
      if ok && silent && colOk then
        IO.println s!"harness selftest: PASS ({selftestArms.length} arms + control \
+ undefined-column)"
        return 0
      else
        IO.println "harness selftest: FAIL"
        return 1
  -- ⭐⭐ P1 BATCH 19: THE NUMBER BELOW IS NO LONGER A HAND-MAINTAINED LITERAL.
  -- `scripts/claimed_forms.py` DERIVES it, and `--check` gates the published
  -- sentence against the derivation on every push.  Everything from here to the
  -- coverage command is now HISTORY: eighteen batches of counting rules, kept
  -- because the way they failed is the reason the tool exists.
  --
  -- ⛔ HOW THEY FAILED.  Each rule was right about its own batch and none of
  -- them was ever checked against the others, so the sum was never audited in
  -- EITHER direction.  It was SIXTEEN LOW — and low is exactly the error
  -- that survives, because an over-claim reads as a mistake and an under-claim
  -- reads as modesty.  The base-name arithmetic could not have got it right:
  -- 143 of the 525 rows are ALIAS SPELLINGS of another row (`jz` for `je`,
  -- `sal` for `shl`), so `$4 ~ /^(je)$/` claims three rows and leaves three
  -- identical ones behind, and no amount of care with the pattern fixes a rule
  -- that counts spellings when the machine counts encodings.
  --
  -- ⚠️ THE HISTORY BELOW IS STILL WORTH READING, and batch 12
  -- nearly got the literal wrong by two.  THE COUNTING RULE, since it is not obvious and
  -- the roster does not state it: a "form" is a ROW of `p1/roster.tsv`, NOT a
  -- width-expanded form.  The file has 525 rows and 1193 width-expanded forms,
  -- and the widths column reads `lw` (two widths) on rows that count ONCE.
  -- Verified against batch 11, which claimed 15 and has exactly 15 rows.
  --
  --   awk -F'\t' 'NR>2 && $4 ~ /^(nop|ud2|retq|leaveq)$/' p1/roster.tsv | wc -l
  --
  -- P1 BATCH 13 ran it and got 8 — `sarx`, `shlx`, `shrx` and `movbe` at two
  -- shapes each — taking 388 to 396.  The shapes the roster names for them are
  -- `r,r,r`/`r,m,r` and `r,m`/`m,r`, and there is a vector for every one.
  --
  -- P1 BATCH 14 ran it for `popcnt|lzcnt|tzcnt|bsf|bsr|blsi` and got 12 — six
  -- mnemonics at `r,r` and `r,m` — taking 396 to 408.
  --
  -- ⭐ P1 BATCH 15 ran it for `movs|stos|lods|cmps|scas` and got 21, WHICH IS
  -- NOT THE NUMBER TO ADD.  Eleven of those rows carry a `rep`/`repe`/`repne`/
  -- `repnz`/`repz` PREFIX (column 3) and are loop control, not data movement;
  -- this batch claims only the ten unprefixed rows.  The filtered count is
  --
  --   awk -F'\t' 'NR>2 && $4 ~ /^(movs|stos|lods|cmps|scas)$/ && $3 == ""' \
  --     p1/roster.tsv | wc -l
  --
  -- ⚠️ and the unfiltered form of that command is exactly how this literal would
  -- have been over-stated by eleven.  The base-name rule alone is not the
  -- counting rule whenever a group has prefixed variants — the FIRST group in
  -- this roster that does.  408 to 418.
  --
  -- ⭐ P1 BATCH 16 CLAIMS THOSE ELEVEN, and the counting command is batch 15's
  -- with the filter INVERTED — `$3 != ""` rather than `$3 == ""` — so the two
  -- batches partition the twenty-one rows exactly and neither can double-count:
  --
  --   awk -F'\t' 'NR>2 && $4 ~ /^(movs|stos|lods|cmps|scas)$/ && $3 != ""' \
  --     p1/roster.tsv | wc -l
  --
  -- 3 `rep` + 2 each of `repe`/`repne`/`repnz`/`repz` = 11.  418 to 429.
  -- ⚠️ ELEVEN ROWS, THREE ROSTER MNEMONICS, TWENTY-EIGHT VECTORS: the three
  -- counts differ on purpose and each is right for its own question.  `repz`
  -- and `repnz` are roster rows with no mnemonic and no vector of their own
  -- (they assemble to bytes identical to `repe`/`repne`), and each mnemonic
  -- spans several string ops at four widths.
  --
  -- ⛔⛔ AND BATCH 14 FOUND THE SENTENCE BELOW A WHOLE BATCH STALE.  The
  -- per-batch narrative stopped at "12 — the near-free four" while this count
  -- already read 396, which INCLUDES batch 13: batch 13 updated the number and
  -- not the prose, and every gate stayed green because nothing read the prose.
  -- ⇒ The literal has this comment and a stated counting rule, and it survived
  -- thirteen batches; the sentence beside it had neither, and it did not.
  -- `scripts/check_coverage_prose.py` now gates the narrative against the
  -- `docs/DIFFERENTIAL-P1-BATCH<N>.md` files, which are a per-batch artifact
  -- maintained for another reason and therefore cannot drift in step with it.
  --
  --
  -- ⭐⭐ P1 BATCH 17 COUNTS BY BASE NAME AND *NOT* BY FAMILY, and the difference
  -- is a finding rather than a preference.  The handover named this batch as
  -- "families 14/23/27/24".  Family 23 was already discharged (it is eight of
  -- batch 16's eleven prefixed rows); `cmpxchg` and `xadd` occupy family 10 as
  -- well as 14; `shld` and `shrd` occupy family 40 as well as 24.  A batch
  -- scoped by family number would have claimed rows it did not implement and
  -- orphaned rows it did.
  --
  --   awk -F'\t' 'NR>2 && $4 ~ /^(mul|imul|div|idiv)$/' p1/roster.tsv | wc -l
  --
  -- 12 — eight in family 27 (`mul`/`imul` at six shapes) and four in family 24
  -- (`div`/`idiv` at `r` and `m`).  These four base names occur in NO other
  -- family, so the rule cannot double-count with any earlier batch, and it
  -- splits family 24 exactly as batches 15 and 16 split the string family:
  -- `shld` and `shrd` are that family's other EIGHT rows and are NOT claimed
  -- here.  429 to 441.
  -- ⚠️ TWELVE ROWS, FOUR ROSTER MNEMONICS, THIRTY-TWO VECTORS — three counts
  -- again, and `imul` is the reason the middle one is not eight: it is ONE
  -- roster base name spread over SIX shapes and TWO of this model's
  -- constructors.
  -- Making this derivable needs a claimed-forms table keyed to the roster's
  -- (base, shape) pairs — real work, and a better batch than a tack-on. Until
  -- then: COUNT THE ROWS with the command above and do not reason from widths.
  --
  -- ⭐ P1 BATCH 18 RE-DERIVED ITS OWN SCOPE RATHER THAN READING THE HANDOVER'S,
  -- which is D49's whole point, and the two agreed — the agreement being the
  -- result of the check and not a reason to have skipped it:
  --
  --   awk -F'\t' 'NR>2 && $4 ~ /^(xadd|cmpxchg|shld|shrd)$/' p1/roster.tsv | wc -l
  --
  -- 12 — FOUR base names spread over FOUR families (10 and 14 for `cmpxchg` and
  -- `xadd` at `m,r` and `r,r`; 24 and 40 for `shld`/`shrd` at `r,r,cl|imm` and
  -- `m,r,cl|imm`).  Family 24's other four rows are `div`/`idiv`, discharged by
  -- batch 17, so the base-name rule cannot double-count.  441 to 453.
  -- ⚠️ TWELVE ROWS, FOUR ROSTER MNEMONICS, FORTY-ONE VECTORS — the three counts
  -- again, and the reason the last one is large is that `shld`/`shrd`'s
  -- IMMEDIATE is not a sample but a BRANCH SELECTOR: 0, 1, 5, 16 and 20 pick out
  -- the no-operation, the OF-defined, the ordinary, the exact-boundary and the
  -- bad-parameters cases, and none of them can be reached from another.
  | ["coverage", out] =>
      let (e, f, ab) := tierCounts tableP0
      let hdr := "<!-- GENERATED by `lake exe x86lean-diff coverage`. Do not edit by hand. -->\n\n\
# x86lean coverage\n\n\
Roster: " ++ toString rosterSize ++ " mnemonics in " ++ toString vectors.length ++ " differentially tested forms, covering **504 of the 525 rows** in `p1/roster.tsv` — which are **355 of the 374 distinct machine forms** those rows describe, because 149 rows are alias SPELLINGS or narrowings of another row (`jz` for `je`, `sal` for `shl`, `stos m` for `stos -`, `cmp m,label` for `cmp m,imm`) and 2 describe no encoding at all. Of the 504, **379 are spelled by a vector** and 125 are the same encoding under a different spelling. ⭐ ALL SIX NUMBERS ARE GATED — `scripts/claimed_forms.py` DERIVES them from two independent sources (every vector's own AT&T text and every roster row's own encoding, assembled by clang) and CI fails if this sentence disagrees. ⚠️ They are written here and CHECKED there, not computed here: this sentence said `ARE DERIVED` until P2 batch 23, which is the stronger word and was not true of the literals in front of it. Until P1 batch 19 the first was neither derived nor gated, and it was SIXTEEN LOW.\n\n\
P0 shipped twenty scalar mnemonics. P1 has added, by batch: 1 — AND/OR/XOR to a \
register at every width and shape; 2 — ADC/SBB, the first forms whose RESULT \
reads a flag; 3 — CMP/TEST at every operand shape, the first memory operand in \
a destination that is read and never written, and the first RIP-relative \
vector; 4 — the ALU read-modify-write to memory; 5 — every condition at rel8 \
and rel32, plus JRCXZ/JECXZ; 6 — SETcc and CMOVcc, 120 roster forms over two \
`step` cases; 7 — the shift group at a memory destination, plus SAR; 8 — the \
rotate group, ROL/ROR/RCL/RCR; 9 — the bit-test group, BT/BTS/BTR/BTC (the \
bit-string `m,r` shape declined then, see D23, later modelled in D331); 10 — the width-changing and \
two-destination moves: MOVZX/MOVSX/MOVSXD, the six accumulator sign-extensions, \
XCHG and BSWAP, the first forms with a source width unlike their destination's \
and the first that write two registers, and the only batch so far that writes \
NO FLAG AT ALL (`xchg` at memory declined then, modelled since D76, and `bswap` at 16 bits declined, see D25); 11 — \
the loop group LOOP/LOOPE/LOOPNE at both counter widths and the five \
flag-control singles CLC/STC/CMC/CLD/STD, which between them added the first \
instructions able to write DF at all (see D27); 12 — the near-free four of \
family 7, NOP at its three shapes plus UD2, RETQ and LEAVEQ: the first form \
whose whole meaning is a FAULT, and the first two forms that needed a new \
PRE-STATE to be reachable at all (see D34); 13 — the flagless shifts \
SARX/SHLX/SHRX and the byte-swapping move MOVBE, the table's first \
three-operand rows, whose `r,m,r` shape broke a memory-destination gate that \
had been repaired twice (see D36, D37); 14 — the bit-counting group \
POPCNT/LZCNT/TZCNT/BSF/BSR/BLSI, six mnemonics on one operand shape whose flag \
rules agree on almost nothing, and the first UNDEFINED DESTINATION in the \
model: `bsf`/`bsr` at a zero source left the destination REGISTER undefined \
until D346 made it unmodified, so the oracle-leak check had to learn the difference \
between an oracle bit that is admitted and one that is not (see D40); 15 — the \
string group MOVS/STOS/LODS/CMPS/SCAS at all four widths, the first forms in \
the model with NO OPERAND FIELD (their addresses are RSI and RDI by opcode) and \
the first that READ DF, which had been a bit only `cld`/`std` could write since \
batch 11; the batch widened the data window so a pointer moving BACKWARD stays \
observable (see D42) and added the first pre-states in which a pointer update \
CARRIES across a width boundary (see D43); 16 — the REPEAT PREFIXES over that \
same data movement, REP/REPE/REPZ/REPNE/REPNZ, eleven roster rows in which the \
model's RIP is for the first time sometimes its OWN address: x86isa performs \
exactly one iteration per step and signals a repeat by NOT advancing RIP, and \
COUNT EXHAUSTION DOES NOT ADVANCE IT EITHER — the count is tested only on entry, \
so `rep movs` with RCX=1 copies, leaves RCX=0, and stays put (see D46).  The \
batch needed no new pre-state: `adversarial` already contains the single value \
of RCX that separates that rule from the obvious one; 17 — the multiply-divide \
group MUL/IMUL/DIV/IDIV, twelve roster rows over two constructors, whose \
results are TWICE the operand width and live in `RDX:RAX` — or, at eight bits \
alone, in `AH:AL`, one register — and whose two divisions are the first forms \
in this model to REFUSE ON THEIR OPERANDS rather than on their opcode: measured \
against the oracle on all eighty-two pre-states before a vector existed, `div` \
and `idiv` fault in 51%-84% of them, so the batch's danger was never a wrong \
answer but a quotient nothing asks for, and the arm that refuses on every \
divisor is what proves it is asked (see D49, D50); 18 — the compare-exchange \
pair CMPXCHG/XADD and the double-precision shifts SHLD/SHRD, twelve roster rows \
over three constructors and four families, in which the SDM's own pseudo-code \
was found WRONG TWICE ABOUT 64-BIT MODE and both times in the same place: a \
register write the manual describes as a no-op is not one at 32 bits, where \
every write zero-extends.  CMPXCHG's `DEST := TEMP` on the unequal branch does \
not happen (80 differential cases) and SHLD/SHRD's \"IF COUNT = 0 THEN no \
operation\" writes the destination anyway (51 more) — ACL2 x86isa and K agree \
against the manual on both, and K's rule for the second carries the comment \
`// Intel Bug`.  SHLD/SHRD also bring this model its SECOND undefined \
DESTINATION, undefined here because of the COUNT rather than the source, in \
thirty-five of the eighty-two pre-states at `.w`; the 16-bit MEMORY destination \
with a count above 16 is REFUSED rather than answered, because an oracle bit in \
memory is the one thing the leak check has no declaration channel for (see D52, \
D53, D54); 19 — NO NEW FORMS AT ALL. This batch made the coverage number \
DERIVED. It had been a hand-maintained literal whose value was a running sum of \
eighteen independent `awk` rules, one written in a comment at each batch that \
added to it, and nothing had ever checked that those rules PARTITION the \
roster — batch 18's handover could account for only 32 of the 72 rows it \
believed remained. `scripts/claimed_forms.py` now computes the claim from two \
sources that are not derived from each other: every vector's own AT&T text, \
parsed against the roster's shape vocabulary, and every roster row's own \
encoding, assembled by clang. A vector may claim only a row whose encoding it \
MATCHES, so a mis-parse dies rather than counting. The literal was SIXTEEN LOW, \
and the DIRECTION is the finding: an over-claim reads as a mistake and an \
under-claim reads as modesty, so nothing had ever looked. The same derivation \
answers the residue batch 18 could not close — 149 of the 525 rows are alias \
SPELLINGS of another row, which is why base-name arithmetic could never \
partition them — and it finds two rows that describe NO ENCODING AT ALL: \
`jecxz rel32` and `jrcxz rel32`, which the assembler refuses because those \
instructions have only an 8-bit displacement (see D56, D57, D58); 20 — the shapes this model could always EXPRESS and had never been asked: the \
memory-DESTINATION and accumulator-short forms of ADD/SUB/ADC/SBB, `mov m,imm`, \
`neg`/`not` at memory, `push imm/m`, `pop m`, and the indirect JMP/CALL through \
memory — 28 roster rows and 71 vectors, with NOT ONE LINE of `X86/Semantics.lean` \
changed, because `Op` is keyed by mnemonic with a SHARED operand pair and these \
shapes have been expressible since P0.  The batch's finding is what its own green \
run did not contain: `unexplained=0` on the FIRST run with every one of the 5822 \
new cases MATCHED, and THREE ORDER CLAIMS in `step` that nothing in the repository \
could distinguish — `.push` reads its source before RSP moves, `.pop` computes its \
destination address after, and `.call .indirect` reads its target before pushing.  \
Every push/pop/call vector that existed named an operand that does not move with \
RSP, so a model with any of the three orders reversed was BIT-IDENTICAL to this \
one, and nineteen batches of agreement said nothing whatever about those lines.  \
Two are now tested by four vectors and three arms, with the pairing checked by \
DELETING the vectors and re-running the arms; the third cannot be, because \
`callq *(%rsp)` is refused by x86isa in 80 of the 82 pre-states and agreement where \
both models refuse is agreement about nothing.  The batch also MEASURED a DECLARED \
list — `movnti` is NOT available work, 82/82 refused, confirmed twice over by an \
identical-shape control that executed 82/82 in the same run and by x86isa's own \
section doc — though it recorded that finding in prose and in no gate, so the \
tool went on printing `movnti` as available until batch 21 — and it replaced the \
`Tests.Coverage` kernel ceiling's UNIT: the \
per-ROW ceiling divides by a variable the cost is not linear in, and the \
per-DECLARATION repair that batch 17 recorded as blocked was blocked only in the \
design it considered (see D59, D60, D61, D62); 21 — CMPXCHG8B, the LAST \
claimable row of the roster, and the batch that closes AVAILABLE WORK to ZERO.  \
One constructor with no `Size` field and a memory-only destination, whose flag \
rule is the OPPOSITE of the `cmpxchg` beside it — ZF alone, measured against the \
oracle over all 82 pre-states with `cmpxchg` as a control in the same run, \
because two forms of one family with opposite flag rules is where a reader \
assumes.  Its EQUAL branch was reachable in exactly ONE of the 82 inherited \
pre-states, and that one by accident: `mkPre` puts `~a` in RDX and `c` at the \
memory operand, so the comparison succeeds only where `c = a` and `a`'s high half \
is the complement of its low half.  Four purpose-built states make both branches \
deliberate — and the FIRST design of them was refused by a gate, \
`memory_operand_mirrors_rcx`, which named the cheaper build: move the accumulator \
pair, not the memory, and batch 3's invariant survives untouched.  ⛔ The comment \
justifying two of the four was FALSE and was caught by counting rather than \
believing: it claimed no inherited state could tell a half-width comparison from a \
full one, and 21 of the 82 already could.  The batch also stopped the residue's \
unavailable list being DECLARED: it is MEASURED now, by executing one form per \
mnemonic on the oracle with two positive controls, gated in BOTH directions and \
driven red-first in six seconds — the repair D61 named a batch earlier and wrote \
into two documents and no gate.  And `Tests.Coverage` lost 42% of its kernel time \
to a fact nobody had measured: the kernel's reduction cache spans a DECLARATION \
and not two, so six theorems were re-reducing the same sweeps (see D63, D64, \
D65).\n\n\
P2 has added, by batch: 1 — THE FS/GS SEGMENT BASE IN `Ea`, the first of the \
three scalar capabilities ordered into P2 and the first addition in \
this repository priced by MEASURED DEMAND rather than by a roster row: 29,943 \
instructions of the census's assembly class carry an FS or GS override, 3.26% \
of the uncovered gap, and the commonest of them is the stack-protector load \
`movq %fs:0x28, %rax` in the prologue of most compiled functions.  It claims NO \
new roster row — a segment override is a PREFIX on rows already claimed — so \
the roster's 498 does not move; what moves is what the model can execute.  In \
64-bit mode CS/DS/ES/SS have no base and FS/GS keep a 64-bit MSR-loaded one \
(SDM Vol. 3A §3.2.4), so the whole addition is two fields on `Cpu`, one field on \
`Ea`, and a SPLIT: `Ea.offset` is the effective address that `lea` writes and \
`Ea.addr` is the linear address a memory access uses, because LEA adds no \
segment base and a single function would have been wrong for it.  The batch's \
two findings are both about COST and OBSERVABILITY rather than about \
semantics.  Two fields on `Cpu` — read by nothing else in the batch — blew the \
heartbeat limit on three inherited `bsf`/`bsr` frame proofs that closed by \
`rfl` over the whole record, because `undefVal` had never been given the frame \
lemmas `undefBit` has had since P0; the repair makes those proofs independent \
of the field count rather than raising a margin.  And the segment bases are \
INPUTS no instruction writes, so by D27 they are deliberately absent from the \
compared record and are observed only through the ADDRESS they produce — which \
is why every vector's displacement is chosen to land inside a watched window: \
`%fs:0x28` with the base dropped is address 0x28, where both models read zeros \
and would have agreed about nothing.  A third finding is a cost one that bought \
a stronger claim: the completeness check on the AST walk cost 4 200 ms of \
kernel time, almost all of it `String.toList` over 784 literals, and the \
ceiling's refusal replaced it with an EXHAUSTIVE `Op` match — the compiler \
answers completeness now, for every constructor rather than only the ones some \
vector uses — plus a three-source cross-check in the assembler gate (see D70, \
D71, D72, D73, D74); 2 — THE LOCK VOCABULARY, the second of the three \
additions and the one whose value is in what it UNBLOCKS rather than in its own \
frequency.  `Ea.lock`, `Op.lockable` — the SDM's nineteen-mnemonic list, \
TRANSCRIBED and not inferred, because a list derived from `the \
memory-destination forms we have` would have admitted `mov`, the shifts and \
every `cmp` — and ONE well-formedness test in `step`.  ⭐ It UN-DECLINES `xchg` \
at a memory operand: D25 refused that shape because its implicit LOCK is an \
atomicity claim a model with no vocabulary for it could neither make nor break, \
and the roster goes 498 -> 500 rows.  ⛔ THE ROSTER SAID IT WOULD UNBLOCK SIX \
ROWS AND IT UNBLOCKS TWO: the other four are D23's signed BIT-STRING shape, \
which no LOCK vocabulary touches, and that false sentence sat inside a document \
CI re-derives byte-for-byte — a derivation gate is a wrapper a false sentence \
can sit inside (D76).  ⛔ AND THE BATCH HAS NO ARITHMETIC: `lock addq` and \
`addq` are the same function in a single-step semantics, so what is observable \
is the two EDGES — which forms the prefix makes #UD, and the form it \
un-declined — and all four planted arms live there, two of them moving the \
lockable list in OPPOSITE directions.  The harness needed teaching too: objdump \
prints `f0` as its OWN instruction line, so a locked vector read as a ONE-BYTE \
instruction, and a model that silently DROPPED the prefix would have agreed \
with that one byte (D79) (see D76, D77, D78, D79, D80, D81, D82); 3 — `movabs`, \
THE 64-BIT IMMEDIATE MOVE, and the batch that is honest about being CHEAP.  \
`Operand.imm` has carried a full `BitVec 64` since P0 and the decoder is trusted \
to have done any extension, so `movabsq $imm64, %r64` reaches `step` as the same \
shape `movq $imm32, %r64` does and NO SEMANTICS CHANGES — P1 batch 20's finding \
again, a shape the model could always express and had never been asked.  What \
the three vectors DO test is the LENGTH path (ten bytes, the longest encoding in \
this table) and the DECODE-TRUST boundary at the one place it is tempting to \
re-derive: two of them carry values — `0x00000000ffffffff` and \
`0xffffffff00000000` — that no 32-bit immediate can sign-extend to, so the one \
plausible wrong decoder is caught and every other `mov r,imm` vector is \
unaffected.  ⛔ AND THE LENGTH PATH IS WHERE THE FINDING WAS: ten bytes fills \
objdump's byte column exactly, so its final byte abuts the TAB rather than a \
space, and `check_encodings.py` had been silently DROPPING THE LAST BYTE of any \
instruction that long — latent since P0, exposed only by the first form wide \
enough to reach it, and in the direction that matters: the gate would have read \
`len=9`, so a model that claimed 9 would have AGREED WITH IT (see D83, D84); 4 — \
THE VECTOR HARNESS, and NO INSTRUCTION AT ALL.  `x86l-post` reported 16 GPRs, \
RIP, the flags and two memory windows; the oracle EXECUTES the vector forms \
(measured, not assumed); so a vector form run on both sides would have been \
compared on NONE of its results — and an unobserved region does not report \
`unknown`, it reports AGREEMENT.  ⇒ `THE ORACLE EXECUTES IT` IS NOT `THE \
HARNESS CAN SEE THE ANSWER`, and the register file had to exist and be COMPARED \
before one line of vector semantics was written anywhere.  Sixteen 128-bit \
registers nested in ONE `Cpu` field (D71: a whole-record `rfl` costs \
O(fields), and sixteen flat ones would have cost eight times two), their frame \
lemmas written the day the field was added rather than when a proof needed \
them, a pre-state pattern that is deliberately NOT zero — all-zero on both \
sides is the unobserved-region trap in its purest form — and a cross-check \
across the language boundary with seven arms, including the two that catch a \
renderer which is defined and never CALLED.  ⚠️ Its claim is narrow on purpose: \
nothing in this roster writes XMM, so by D27 the registers are constants and \
the comparator is watching one; what the batch proves is that the CHANNEL \
exists, both models report it, they agree, and a planted difference is CAUGHT — \
64,746 cases for one clobbered register (see D85); 5 — THE FIRST VECTOR \
SEMANTICS: `movdqa`/`movdqu` register-to-register and the eleven packed integer \
operations PADDB/W/D/Q, PSUBB/W/D/Q, PXOR, PAND and POR, sixteen vectors that \
between them make batch 4's channel NON-VACUOUS — until this batch nothing \
wrote an XMM register, so by D27 the comparator was watching sixteen constants \
and agreeing about them.  `movdqa` and `movdqu` are ONE constructor with an \
`aligned` flag rather than one row: they are different OPCODES, so the model \
must not print one name for the other, and the flag is INERT between registers \
because the alignment rule is stated of a MEMORY operand — a claim, so a theorem \
(`vmov_aligned_irrelevant`) and not a comment.  The lane WIDTH lives in the kind \
and the lane COUNT is derived from it, never written beside it.  ⛔ THE BATCH'S \
FINDING IS AN ARM THAT DID NOT FIRE: `wrongVmovFixedRegisters` — every \
`movdqa`/`movdqu` moves xmm1 into xmm0 whatever it encodes — was BIT-IDENTICAL \
to the real model on every vector in the table, because both `vmov` vectors \
moved xmm1 into xmm0, so the comparator reported ZERO disagreements against a \
known-wrong model and `Op.vmov`'s register fields were decoded by nothing.  The \
comment on the arm ASSERTED it was covered, by a `.vbin` vector that cannot \
exercise `vmov`'s operands at all.  `movdqa_x4x5` and `movdqu_x4x5` exist \
because the arm failed, and the pairing is proven by the failure rather than \
claimed — P1 batch 20's rule again, asking what a predicted green does not \
contain.  ⚠️ And the arm that COULD have passed silently did not: a wrong LANE \
WIDTH is invisible unless some lane actually carries across its boundary, and \
computing every packed add at 64-bit lanes is caught in 355 cases, so the \
pre-state pattern does exercise the rule (see D90); 6 — THE VECTOR MEMORY \
FORMS, and the point at which `movdqa` and `movdqu` STOP BEING THE SAME \
INSTRUCTION: `Op.vload`/`Op.vstore` (two constructors rather than one over an \
operand pair, so `movdqa (%rax),(%rbx)` is UNREPRESENTABLE rather than checked), \
a 128-bit memory path composed from the 64-bit one every vector since P0 has \
exercised, and the 16-byte alignment rule.  ⛔ THE BATCH'S FINDING IS ABOUT THE \
ORACLE: an unaligned `movdqa` is #GP(0) in hardware, and ACL2 x86isa DOES NOT \
IMPLEMENT THE CHECK — measured by executing it at 0x2008 with CR4.OSFXSR set, \
where the oracle executes what silicon faults on.  A vector for it would be a \
ONE-SIDED REFUSAL in every pre-state, which `classify` rightly counts \
UNEXPLAINED, so the run would go red about a model that is RIGHT.  ⇒ THE ORACLE \
IS EVIDENCE, NOT THE SPECIFICATION, and this is the first time in this project \
that the difference has cost something: batch 18 found the SDM wrong twice and \
followed x86isa against it, and here the arrow reverses — the oracle is \
INCOMPLETE, and following it would make the model compute a result where \
hardware faults.  So the rule is carried by THEOREM instead of by run \
(`vload_unaligned_faults`, with `vload_unaligned_movdqu_runs` as the half that \
makes the pair discriminate), it is the weakest claim in the repository because \
it has NO SECOND SOURCE, and it is a named item for the hardware co-simulation \
lane where real silicon IS the oracle for it.  ⚠️ And one arm is DELIBERATELY \
ABSENT: `movdqa ignores its alignment requirement` cannot be caught by any \
vector that can exist, and an arm no vector can distinguish is not a weak test \
but a FALSE ENTRY in the gate's own inventory (see D91); 7 — MOVD and MOVQ \
ACROSS THE REGISTER FILES, rank 4 and rank 8 of the measured demand list, and \
THE BATCH IN WHICH THE DIFFERENTIAL FOUND A DEFECT IN THE ORACLE.  Five vectors \
were written and the run came back with 159 unexplained `spec` disagreements in \
exactly two of them: `movd %ecx,%xmm0` and `movq %rcx,%xmm0`, where **ACL2 \
x86isa (pin c8897a34; mended in acl2/acl2 fc777234c5, 2026-10-28) MERGES the destination's upper bits instead of CLEARING them** — the same \
wrong model this batch had already planted as an arm and caught in 151 cases \
against the Lean side.  ⭐ AND IT IS NOT THIS REPOSITORY'S WORD AGAINST THE \
ORACLE'S: K's semantics, vendored and public, give `movd r32 -> xmm` as \
`concatenateMInt(mi(96, 0), …)` — ninety-six zero bits and then the datum — and \
SDM Vol. 2B says `DEST[127:32] <- 0`.  ⇒ THE THIRD SOURCE IS WHAT TURNS A \
DISAGREEMENT INTO A FINDING: with two models a red run says only that one of \
them is wrong, and the tempting reading — the oracle has 500 roster rows of \
credibility behind it — is the wrong one here.  ⚠️ The defect is DIRECTIONAL, \
which sharpens it: x86isa gets `movq %xmm1,%xmm0` and both out-of-XMM \
directions right, so the other three vectors stay and remain validated, and \
failing exactly two is the signature of a specific defect rather than vagueness. \
The two into-XMM vectors are removed, their rule carried by \
`vmovg_to_xmm_zeroes_upper`, and the arm that guarded them is removed WITH them \
because an arm no vector can distinguish is a false entry in the gate's own \
inventory.  ⚠️ THE COST, STATED PLAINLY: this repository now has TWO rules its \
oracle cannot check — the alignment fault (oracle incomplete) and this one \
(oracle wrong) — both proved, neither differentially validated, and removing a \
vector stops the test PERMANENTLY AND SILENTLY.  Both point at the same next \
mechanism: a declared known-divergence channel carrying its third-source \
citation, gated in BOTH directions so it fires when the divergence disappears \
(see D93); 8 — THE KNOWN-DIVERGENCE CHANNEL, and NO INSTRUCTION AT ALL.  Twice \
the differential has been right and the ORACLE wrong — `movdqa` unaligned, which \
x86isa does not fault on, and `movd`/`movq` into XMM, which pinned x86isa c8897a34 MERGES (mended in acl2/acl2 fc777234c5, 2026-10-28) where the \
SDM and K both say CLEAR — and both times the remedy was to DELETE the vector, \
which stops that test PERMANENTLY AND SILENTLY: if x86isa were fixed tomorrow, \
nothing would notice.  `oracle-divergence` is now its own class in the header of \
every run, NOT matched and NOT explained, and the two deleted vectors are back \
in the table and compared again.  ⛔ A PLACE TO PUT DISAGREEMENTS IS A PLACE TO \
HIDE RED, so three things keep it honest: it is GATED IN THE OTHER DIRECTION (an \
entry that produces no disagreement FAILS, because either the oracle was fixed \
or this model has drifted into agreeing with a known-wrong answer); every entry \
carries an INDEPENDENT SOURCE by file and section, since a two-model \
disagreement names no culprit; and it is narrow by construction, one vector \
prefix and one field.  ⚠️ And `classify` takes the list as a PARAMETER — \
`driveWrong` passes the empty one, because the selftest compares this model \
against a deliberately wrong copy of ITSELF, where an oracle's defect is \
irrelevant, and the planted bug there is EXACTLY the mistake x86isa makes.  \
Probed both ways: a declared divergence that does not occur fails, and deleting \
a real entry brings its 81 disagreements straight back as `spec` (see D95); 9 — THE UNPACK \
(INTERLEAVE) GROUP, `punpckl` and `punpckh` at all four lane widths: the first \
vector operations here that COMPUTE NOTHING AND ONLY CHOOSE.  The rule is \
generalised once — `128/(2w)` pairs, each `dst[base+i] : src[base+i]` with the \
destination LOW, `base` selecting the low or high half — and as with `vlanes` \
the COUNT is derived from the width rather than passed beside it.  ⭐ Checked by \
EVALUATION before the oracle was asked: five hand-computed cases on a byte-ramp, \
with the expected values taken from objdump's own disassembly comment and from \
K's rule rather than from one reading of the manual.  ⚠️ AND ONE ARM MEASURES \
THE PRE-STATES RATHER THAN THE MODEL: `punpckl` and `punpckh` read DISJOINT \
halves, so a pre-state whose halves agreed could not tell them apart, and a \
green run would have said nothing about which half is read.  Written into the \
AST as a worry, then measured — both arms fire in 656 of 656 cases, so batch 0's \
pattern distinguishes the halves everywhere, and had the number come back small \
THAT would have been the finding (see D96); \
10 — THE MOVE FAMILY COMPLETED, `movaps`/`movups`/`movss`/`movsd`, ranks 2, 5, \
6 and 11 of the measured demand list — 59,840 instructions, 11.2% of the gap, \
the largest group available and NOT the one the candidate list ranked first.  \
⛔ THE BATCH'S FINDING IS THAT TWO OF THE TOP THREE RANKS COULD NOT BE BUILT AT \
ALL: `pmaddwd` (rank 1) and `psubusw` (rank 3) REFUSE on ACL2 x86isa, measured \
live with both controls behaving, and this repository had held that reading in \
`oracle_availability.py` since P2 batch 1 while the roster — which joins DEMAND \
against SUPPLY and consults no third artifact — went on ranking them.  ⇒ A \
ROSTER THAT PRICES DEMAND DOES NOT PRICE BUILDABILITY, and the two look the \
same in a ranked table; the roster now carries an ORACLE column, emitted and \
consumed in the same batch, whose first draft reproduced D100 in the opposite \
direction by keying a `%zmm` verdict onto a `%ymm` row until it was keyed by \
(mnemonic, ISA bucket) — the same key the demand is counted by.  ⭐ AND \
`EXECUTES` WAS NOT TAKEN FOR `IMPLEMENTS`: `movss`/`movsd` have TWO operation \
clauses under one mnemonic — from a REGISTER the upper bits are PRESERVED, from \
MEMORY they are CLEARED — so the RULE was probed on the oracle with three \
controls covering all three candidate behaviours, and x86isa returned the SDM's \
answer in all four discriminating cases, which is what makes this batch \
differentially validatable where batch 7's `movd` was not.  A model that always \
merged and one that always zeroed are each BIT-IDENTICAL to this one on half \
the vectors, so both are planted.  `aligned : Bool` became `VMovKind`, four \
mnemonics from which the alignment rule is DERIVED rather than stored beside \
it, and `vload_unaligned_faults` now quantifies over `k.aligned` so the theorem \
GREW WITH THE TYPE instead of being restated.  ⚠️ AND THE KERNEL-COST GATE \
REFUSED, naming a cheaper build: 96% of `memDestSweep` is walking `Row.shapes` \
character by character, so a documentation field a kernel-reduced predicate \
reads is NOT a place for prose — the explanation moved to the AST docstrings \
and 1,500 ms went with it.  ⛔ The pass is 95% of the ceiling and the next \
batch crosses again; the margin is written down rather than the verdict \
(see D101, D102); 11 — THE PACKED SHIFT GROUP, `psllw`/`pslld`/`psllq`, \
`psrlw`/`psrld`/`psrlq`, `psraw`/`psrad` at THREE COUNT SHAPES each, plus the \
two whole-register byte shifts `pslldq`/`psrldq`: ten roster rows, 39 vectors, \
no new state, and worth 32,882 instructions of the assembly class.  ⛔ THE \
BATCH IS THE SATURATION RULE: a count at or above the lane width does not \
wrap, it zeroes a logical shift and sign-fills an arithmetic one, and a model \
taking the count MODULO the lane width is BIT-IDENTICAL to this one at every \
in-range count — which is every count a casual vector table contains.  The \
handover asserted the oracle implemented that rule and NO ARTIFACT SAID SO, so \
three models were run against x86isa in one probe: 42 rows, all 42 agree with \
the SDM, and 20 of them DISCRIMINATING — the other 22 are printed as pricing \
NOTHING rather than counted as support.  ⛔⛔ AND THE GUARD HAS A SECOND \
REASON NO THEOREM CAN STATE: the unguarded LEFT shift at a count a register \
operand can hold is `INTERNAL PANIC: Nat.shiftl exponent is too big`, in the \
interpreter AND in the kernel, while both RIGHT shifts saturate quietly at any \
count — so removing the guard leaves every `psrl`/`psra` vector passing and \
takes the BUILD down only on `psll`.  A declaration that panics kills the \
process rather than failing to elaborate, so it is a probe that PLANTS the \
unguarded spelling, with a held-out arm for the two shifts whose silence is \
the defect's cover.  ⭐ The AST departs from `VBinKind` — a product with an \
encodability table rather than the lane in the kind — because the shifts have \
two HOLES that `VBinKind` never had: no packed byte shift, and no `psraq` \
outside AVX-512, and the declined set is stated as the four PAIRS rather than \
as a count.  ⭐⭐ The census and the roster then disagreed by 2,822 and the \
third fact reconciled them exactly: that many of the group's instructions are \
MMX-register forms this model has no register file for, so the batch is \
published at 32,882 and not at the 35,704 the roster ranks — a demand figure \
and a coverage gain are different quantities whenever the model declines a \
register file (see D106, D107); 12 — THE PERMUTE GROUP, `pshufd`/`pshuflw`/\
`pshufhw` at BOTH operand shapes: three roster rows, 14 vectors, no new state, \
12,064 buildable instructions of the assembly class (`pshufw` is a fourth \
prefix of the same opcode and is DECLINED, 642 of 642 MMX-register).  ⛔⛔ THE \
BATCH'S FINDING IS ONE SCREEN ABOVE ITS OWN ARM: batch 11's `vshiftm` carried \
`NO ALIGNMENT CHECK … the absence is the rule`, and the SDM says otherwise in \
three lines — PSHUFD, PAND and MOVDQU are all Table 2-21 (Type 4), and MOVDQU \
alone is granted an operand that `may be unaligned … WITHOUT causing a \
general-protection exception`.  AN EXEMPTION IS PROOF OF THE RULE IT EXEMPTS \
FROM, so Type 4 carries a 16-byte #GP for every member not exempted and the \
packed shifts are not.  ⛔⛔ AND IT WAS NOT INVISIBLE FOR WANT OF A \
VECTOR: `psraw 0x8(%rbx),%xmm5` is 0x2008, UNALIGNED, was added in the same \
commit as the defect, and PASSED at all 88 pre-states -- because x86isa \
implements the 16-byte rule in ONE file of its tree and not in `pshift.lisp`, \
so the model's missing check and the oracle's missing check are THE SAME \
OMISSION.  Repairing the arm is what surfaced it: 264 unexplained, every one \
that single vector.  ⇒ TWO DEFECTS THAT CANCEL SURVIVE EVERY GREEN RUN THAT \
COMPARES THEM TO EACH OTHER, and a differential is blind to exactly the errors \
its two sides share.  ⭐ The oracle \
cannot settle it and CONTRADICTS ITSELF trying: x86isa implements the check in \
exactly one file of its tree, so it refuses `pand 8(%rbx)` at all 88 \
pre-states and executes `pshufd`, `psrlw` and `movdqa` at the same address — \
one exception class, three answers, with `pand` serving as the positive \
control that the refusal is visible at all.  So the rule is a THEOREM at both \
groups, and each alignment branch was DELETED in turn to prove the gate has \
teeth: each took its own theorem down and no other.  ⭐⭐ And `pshuflw` at a \
register source discriminates in only 60 of 88 pre-states, structurally — \
`xmmPattern`'s low quadword has four identical WORDS wherever the swept \
constant does — so a word-level permutation is the first operation here whose \
correctness is invisible unless the source's lanes differ; the repair needed no \
new pre-state, only an aligned window whose sixteen bytes are all distinct \
(see D109, D110, D111); 13 — THE PACKED BINARY GROUP AT A MEMORY SOURCE, the \
nineteen operations `Op.vbin` has carried since batches 5 and 7, at their other \
operand shape: one constructor, 22 vectors, NO new roster row and NO new state. \
⛔⛔ THIS BATCH ADDS NO COVERAGE AND THAT IS THE POINT — the census counts by \
MNEMONIC, so all 182,286 instructions of these nineteen were ALREADY counted as \
covered, including the 7,705 whose source is memory and which this model could \
not execute at all.  The published number does not move; what moves is that \
4.63% of it stops being a lie.  That is `vshiftm`'s 0.85% trade (D107) one order \
of magnitude up, and AN OVER-CLAIM IS INVISIBLE TO THE INSTRUMENT THAT PRODUCES \
IT.  ⭐⭐⭐ AND THE 16-BYTE #GP IS DIFFERENTIALLY VALIDATED HERE FOR THE FIRST \
TIME: D91 recorded that no vector could test it and that the arm `movdqa \
ignores its alignment requirement` was a FALSE ENTRY in the gate's inventory \
because nothing could distinguish it — true for nine batches.  D110 found why \
and thereby found the exception: x86isa implements the check in exactly ONE \
file of its tree, and that file is `pand`/`por`/`pxor`.  The split was \
PREDICTED from the source before it was measured — `por 8(%rbx)` refuses at all \
88 pre-states while `paddd`, `psubw` and `punpcklbw` at the same address execute \
at all 88 — so at those three both models refuse, `bothRefused` reports \
agreement, and the rule is carried by a RUN.  ⚠️ AGREEMENT BY MUTUAL REFUSAL IS \
SILENCE UNLESS SOMETHING PRICES IT, so the arm D91 called impossible is now \
written and reports in `refused` rather than in a value.  ⚠️ And the operand \
ORDER is the content: eleven of the nineteen commute, and the swapped arm is \
caught by only twelve of the vectors — the number to read, because an arm caught \
by a minority of a group's vectors is one whose group needed exactly those \
(see D112, D113); 14 — THE PACKED COMPARES, `pcmpeq{b,w,d}` and \
`pcmpgt{b,w,d}` at both operand shapes: six roster rows, 13 vectors, NO new \
constructor — they join `VBinKind`, so `Op.vbin` and `Op.vbinm` carry them and \
the 16-byte alignment rule comes with them.  ⭐ THE GROUP WAS PICKED FROM A \
MEASUREMENT AND NOT FROM A RANK: every other candidate of this size in the \
residue REFUSES on the oracle (D115), so the compares are what is left — 7,454 \
buildable instructions.  ⛔⛔ WHAT EACH VECTOR PRICES IS NOT UNIFORM: `pcmpeq` \
prices NOTHING about signedness or operand order, because equality is the same \
relation either way and both wrong models agree with it at all 88 pre-states BY \
CONSTRUCTION; only `pcmpgt` carries those rules, and the MEMORY forms carry them \
hardest (the unsigned model survives 15 of 88 there against 67 at the register \
shape).  ⛔⛔⛔ AND THE REGISTER-FIELD CONTROL IS BLIND TO THE RULE THE BATCH IS \
ABOUT: `pcmpgtb %xmm3,%xmm2` agrees with the UNSIGNED model at ALL 88 pre-states \
where `pcmpgtb %xmm1,%xmm0` agrees at 61, because `xmmPattern` gives xmm2 and \
xmm3 byte lanes that never differ in sign.  ⇒ A CONTROL CAN SHARE THE BLIND SPOT \
OF THE THING IT CONTROLS — it is a good control for register FIELDS and worth \
zero for signedness, and only measuring the two separately showed it.  ⚠️ Lean's \
`<` on `BitVec` is UNSIGNED, so the wrong model is not a strawman but what a \
model written without noticing the SDM's word `signed` type-checks to; and the \
result is a MASK, not a flag, which is bit-identical in the low bit of every \
lane (see D116); 15 — `packuswb`, THE ONE MEMBER OF THE PACK GROUP THE ORACLE \
CAN EXECUTE: one roster row, 2 vectors, one new `VBinKind` constructor and one \
combinator, 5,105 buildable instructions.  ⛔⛔ THE GROUP IS ONE MNEMONIC WIDE \
AND THAT IS A MEASUREMENT: `packsswb` and `packssdw` REFUSE at every pre-state \
(D115), and `packssdw` is roster rank 15 at 5,613 instructions.  A batch sampled \
at `packuswb` — the group's natural representative, adjacent opcode, same \
shapes, 88 of 88 against the SDM — WOULD HAVE PASSED while two thirds of the \
group could not be run.  ⭐ The saturation is ASYMMETRIC and it is the \
instruction: source lanes SIGNED, result lanes UNSIGNED, so a negative word \
saturates to 0 and one above 255 to 255.  ⚠️ THE TRUNCATION MODEL SCORES 0 OF 88 \
AND THAT NUMBER IS A PROPERTY OF THE PRE-STATES, NOT OF THE INSTRUCTION — \
keeping the low byte is bit-identical at every IN-RANGE value, and what refutes \
it is `adversarial` reaching 0x8000/0xFFFF/0x7FFF, a P0 choice for SCALAR \
arithmetic doing the work here by inheritance.  A table of small positive \
constants would have scored it 88 of 88 and reported green about a model that \
does not saturate at all ⇒ A WRONG MODEL'S SCORE IS A JOINT FACT ABOUT THE MODEL \
AND THE PRE-STATES.  ⛔ And it is not `vlanes`: this is the first operation here \
that NARROWS, so lane i of the result is not a function of lane i of the \
operands (see D117); 16 — `movhps`, AND THE HALF THAT DOES NOT MOVE.  One roster row for BOTH directions (one mnemonic at two opcodes, `0f 16` and `0f 17`), 6 vectors, two constructors, NO new state, 3,672 instructions.  ⭐ THE FIRST MEMBER OF A GROUP THE RESIDUE HAD BEEN REPORTING AS ABSENT: batch 19 measured six never-asked scalar-SSE-FP mnemonics worth 26,757 instructions, which a bank's closing sentence had partitioned two ways — `refuses or VEX` — for a three-valued remainder, and a category with no slot in the sentence reads as EMPTY rather than as unhandled (D118).  `movhps` is the one of the six needing no floating-point arithmetic at all; the other five need a soft-float IEEE-754 layer over `BitVec` plus MXCSR, because Lean's `Float` is an opaque extern the kernel cannot reduce.  ⛔ THE CONTENT IS THE HALF THAT DOES NOT MOVE: the load writes `dst[127:64]` and PRESERVES `dst[63:0]`, so the plausible wrong model is the one that CLEARS the low half — the exact MIRROR of D93, where the oracle MERGED what the SDM clears, the direction of the plausible error reversing with the rule.  It is caught in 152 cases, and that number is a joint fact about the model and the PRE-STATES: what refutes it is `xmmPattern` giving xmm0 a non-zero low quadword, and a table that zeroed the destination would have scored it 0 and reported green about a model that destroys half the register on every load.  ⛔ NO ALIGNMENT RULE, MEASURED RATHER THAN ASSERTED: the operand is eight bytes (Type 5), and D110 is why that sentence is not left to a comment — there `NO ALIGNMENT CHECK … the absence is the rule` was written about a group that DID have one.  Both directions execute at 16-, 8- and 4-byte alignment in a run where `pand 0x8(%rbx)` REFUSES and `pand (%rbx)` EXECUTES, so the harness demonstrably CAN see an alignment refusal and this silence is a reading.  ⚠️ The unaligned vectors sit at displacement FOUR, not eight: eight is still 8-byte aligned and could not tell `no rule at all` from `an 8-byte rule` (see D119); 17 — `PREFETCHh`, THE FORM THAT CHANGES NOTHING.  `prefetchnta` and `prefetcht0` at a memory operand, two roster rows, 4 vectors, one constructor, no new state, 466 instructions — found by batch 21's CENSUS, which measured the unprobed remainder instead of declaring it empty, so nobody knew it was buildable.  ⚠️ WHAT THE VECTORS PROVE IS NARROW AND THE RECORD SAYS SO: the form changes no architectural state, so the differential can witness only that BOTH models leave every watched register, flag and window alone and advance RIP by the right length.  That is the claim `prefetch` makes, and a model that read the memory, faulted on it, or mis-computed the length breaks it — but a form that writes nothing is one whose vectors agree with almost any wrong model, so the two arms are what stop the agreement being vacuous.  ⛔ AND NO ARM IS PLANTED FOR THE LOCALITY HINT: it is architecturally invisible, so no vector that can exist would distinguish it, and an arm no vector can distinguish is a FALSE ENTRY in the gate's own inventory (D91).  The spellings are held apart by `check_encodings.py`, which assembles each `asm` and compares bytes — the instrument that can actually see a `/reg` field.  ⛔⛔ TWO ROWS AND NOT FOUR, AND THE KERNEL-COST GATE NAMED THE CHEAPER BUILD: four hints put `Tests.Coverage`'s residue 700 ms over its ceiling, and `prefetcht1`/`prefetcht2` have ZERO measured demand, so modelling them was completionism rather than demand — the instinct this roster declines at `pshufw`.  The refusal named a cheaper build and the cheaper build was the more honest one (see D121); 18 — `PMOVMSKB`, THE LAST FORM IN THE MEASURED RESIDUE NEEDING NO NEW VOCABULARY.  One roster row, 2 vectors, one constructor, no new state, 453 instructions.  ⭐⭐ NO WIDTH FIELD, ON TWO INDEPENDENT SOURCES: the SDM lists `r32` and `r64` rows, but K gives both the identical value and the ASSEMBLER emits the SAME BYTES (`660fd7c1`) for `%eax` and `%rax` — REX.W buys nothing when the result is zero-extended, so the two spellings are the same instruction and a width field would be one no encoding can set and no semantics can read.  The 32-bit write already zero-extends by SDM Vol. 1 3.4.1.1, so the rule is INHERITED rather than restated, and there is no r64 vector because it would be the first one under another name.  ⚠️ Two of its three arms score LOW for reasons about the PRE-STATES rather than the instruction — a reversed mask is invisible on a palindrome, and a merging model is invisible unless the destination already holds bits above 15.  ⛔⛔ IT WAS HELD OFF `master` BY AN IN-BAND RED — its differential was green and its kernel-cost gate refused, the `X86.Syntax` ceiling having TWO MILLISECONDS of headroom (the parent passing at 198 of 200) against a constructor costing eight.  ⚠️ IT HAS SINCE LANDED, and this sentence said otherwise for eleven batches: it read `THE BATCH IS NOT ON master` in the published coverage document while `pmovmskb` sat in the roster it tabulates.  A STATUS written in the past tense of a batch is a claim that keeps being asserted every time the document is generated, and nothing regenerates its truth — the absolute ceilings it appeals to were retired as a merge gate on 2026-09-04 and are readings now (see D122, D157); 19 — THE BITWISE COMPLEMENT, A GROUP THAT WAS NEVER BLOCKED.  `pandn`/`andnps`/`andnpd` and the `ps`/`pd` spellings of AND/OR/XOR: nine roster rows, 21 vectors, ONE new function, NO new constructor and NO new state, 3,556 instructions.  ⭐⭐⭐ THE GROUP WAS DERIVED AS THE COMPLEMENT OF A CORRECT PARTITION.  The P2 roster's ranked table prints its top FORTY rows, where every unclaimed row the oracle executes is either VEX or scalar FP, so the residue reads as blocked on one of two large additions.  It was not: of the 64 unclaimed SSE-legacy pairs that EXECUTE (47,965 instructions), 40 are the soft-float commission's, leaving 24 pairs and 11,040 instructions that need NO rounding rule at all ⇒ A CATEGORY NAMED FOR WHAT IT CONTAINS SAYS NOTHING ABOUT ITS COMPLEMENT, and these members read as FP in a ranked table only because their mnemonics end in `ps`/`pd`.  Being FP-TYPED is not being FP-VALUED: `xorps` reads no exponent and rounds nothing.  The split is DERIVED and GATED by `scripts/p2_residue.py`, whose third gate re-derives the commission's own published sub-group totals from the live census and refuses if they move.  ⛔⛔ `ANDN` IS ASYMMETRIC AND THAT IS THE WHOLE BATCH: `DEST <- (NOT DEST) AND SRC`, the DESTINATION complemented and not the source, confirmed on K before a line was written — `pandn_xmm_xmm.k` is `andMInt(negMInt(DEST), SRC)`, and `negMInt` is one's complement rather than arithmetic negation, read off `sbbb_rh_imm8.k` where `a + negMInt(b)` is the CF=1 arm of `a - b - CF`.  ⚠️ SIX OF THE NINE ARE NEW ENCODINGS OF AN OPERATION ALREADY HERE, separate KINDS because the BYTES differ (`pand` `66 0f db`, `andps` `0f 54`, `andpd` `66 0f 54`) — the `movdqa`/`movaps` rule and not the `pmovmskb` one, where identical bytes forbade a field.  Their semantics is shared by NOT branching, so nine kinds add three arms; and because NO differential vector tests a spelling against its sibling, the identity is a THEOREM, driven red by routing `.andps` to OR.  ⛔ AND THE BATCH'S OWN PROSE WAS WRONG ONCE, IN THE DIRECTION THAT EXPLAINS A MEASUREMENT NOT YET TAKEN: three comments said the swap arm is invisible on the DIAGONAL pre-states because `diag` sets xmm0 = xmm1.  `diag` equalises the two GENERAL-PURPOSE operand values; `xmmPattern` fills the XMM file per REGISTER INDEX, so xmm0 = xmm1 in ZERO of the twenty diagonal states and the swapped model disagrees in all twenty (see D157); 20 — THE `pd` SPELLINGS, AND A BATCH WHOSE OWN VECTORS ARE NOT ITS WITNESS.  `movapd` (`66 0f 28`/`66 0f 29`) and `movupd` (`66 0f 10`/`66 0f 11`), the packed-double spellings of the two 128-bit moves: two roster rows, 8 vectors, NO new constructor, NO new function and NO new state — two new `VMovKind` members, so `Op.vmov`/`vload`/`vstore` carried all three operand shapes already.  2,533 instructions of assembly-class demand (`movapd` 2,420 · `movupd` 113), a figure since RE-DERIVED from a corpus downloaded after the batch was written and reproducing EXACTLY.  ⛔⛔ THE DIFFERENTIAL IS GREEN AND IT IS ALMOST NO EVIDENCE ABOUT THIS BATCH: 86,680 cases, +704 of them new, every new case matched and the explained and divergence counts byte-identical to the run before — and a model that decoded `66 0f 28` as `movaps` would score IDENTICALLY on all 86,680, because the `66` selects a MNEMONIC and changes nothing the architecture can observe.  The witness is `check_encodings.py`, which assembles each vector's AT&T text and compares BYTES, and the `66` is exactly the byte it compares: CLEAN over 985 forms.  Same instrument and same reason as the `movdqa`/`movaps` spellings and the PREFETCHh hints.  ⭐⭐ AND THE BATCH'S REAL FINDING IS A GATE THAT SAID IT WAS EXHAUSTIVE AND WAS FOUR LITERALS: `Tests.vmov_alignment_is_by_kind` asserted the aligned/unaligned split over `dqa`/`aps`/`dqu`/`ups`, and its docstring said the claim was written about the derived flag rather than as four separate cases, SO A FIFTH MNEMONIC COULD NOT BE ADDED WITHOUT ANSWERING THE QUESTION.  A fifth and a sixth were added and the theorem stayed TRUE, GREEN and SILENT about both ⇒ PROSE ASSERTING THAT A CHECK IS EXHAUSTIVE READS AS THE EXHAUSTIVENESS CHECK, and a reader auditing whether the rule was gated would have read the sentence and stopped.  Repaired by quantifying over the TYPE — `VMovKind.all` with `vmov_kinds_are_all_listed`, proved by `cases`, which is exhaustive by construction — so a seventh kind now fails to COMPILE rather than passing silently; driven RED first by wiring a seventh kind through `aligned`/`mnemonic`/`all` so that only the gate under test could speak.; 21 — THE HALF-MOVE FAMILY, AND THE FIRST TIME THE ModRM `mod` FIELD SELECTS THE MNEMONIC.  `movhlps` (1,341) · `movhpd` (556) · `movddup` (506) · `movlhps` (340) · `movlpd` (274) · `movlps` (101) — six roster rows, 15 vectors, THREE new constructors and TWO NEW FIELDS on two existing ones, no new state, 3,118 instructions.  ⭐⭐ EVERY EARLIER SHARED OPCODE SHARED IT ACROSS OPERAND SHAPES OF ONE INSTRUCTION; THESE DO NOT: `0f 12` is FOUR mnemonics (`movlps` at memory, `movhlps` at a register, and both stores) and `0f 16` is two, so the `mod` field picks the instruction rather than the shape.  ⭐ AND THAT RETROACTIVELY JUSTIFIES A CHOICE ALREADY IN THE TREE: `movlps`/`movhps` have NO register-to-register encoding at all, so `vloadq`/`vstoreq` having no `x,x` shape is the ENCODING and not a convenience.  ⛔ THE FIELD CHANGE WAS PRICED BEFORE THE SEMANTICS WAS WRITTEN, as its own isolable commit, because the queue cited a hazard about two fields blowing three record proofs — and the citation was about a RECORD, where a whole-record `rfl` costs O(fields), while `vloadh` is a CONSTRUCTOR OF AN INDUCTIVE, where a match is compiled.  Measured: `X86.Syntax` −5.0, `X86.Semantics` −0.4, and `X86.Theorems` — the module holding the frame lemmas, the one place the hazard would have shown — −30.0.  The duplicated-rule fallback was not needed ⇒ A CITED HAZARD IS A CLAIM ABOUT A MECHANISM, AND A MECHANISM HAS A SUBJECT (see D160).  ⭐⭐ K DECIDED ALL EIGHT RULES BEFORE A LINE WAS WRITTEN, and its 256-bit parent shows the `ps` and `pd` members BIT-IDENTICAL IN ALL FOUR POSITIONS — which is the entire justification for `VQuadKind` being a kind, and simultaneously the reason no vector can witness it: a model decoding `66 0f 12` as `movlps` would score identically on all 88,000 cases.  So the spelling is held apart by `check_encodings.py` and held together by a THEOREM, `quad_spelling_is_inert`, over both types — batch 19's `andps`-routed-to-OR shape.  K also re-confirmed the INHERITED batch-16 `movhps` rule against a source that batch did not use.  ⭐⭐⭐ THE EVIDENCE IS SIX WRONG-MODEL ARMS, ALL CAUGHT (228 · 208 · 208 · 336 · 146 · 84), AND EVERY SILENT CASE IS DERIVED RATHER THAN SHRUGGED AT: `xmmPattern` gives register `r` the halves `a + index` and `c ^^^ (index * 0x1111111111111111)`, so the zeroing arm is blind exactly where `a = 0` (12 pre-states) and the two half-selection arms exactly where `a = c` (28 diagonal states, on the two vectors reading the window `mkPre` fills with `c`) ⇒ A COUNT WITH NO ACCOUNT OF ITS MISSES IS HALF A READING, and a predicate survives a later change to the pre-states where a bare total does not.  ⚠ TWO FINDINGS ABOUT THE INSTRUMENT RATHER THAN ABOUT x86: an arm's score is a LOWER BOUND on its reach, because `driveWrong` counts only its single declared `expectField` and one `movddup` vector writes %xmm5 (146 scored, 230 reached) — so `expectField` is a bet that every vector an arm reaches writes the same register, invisible while it holds; and D117's rule that a batch's arms share a substring has an unstated COST, since `driveWrong` recomputes the good model once per process, so naming these six after their own mnemonics made the batch need three filter invocations and pay that baseline three times; 22 — THE TWO-SOURCE SHUFFLES, FOUR INERT SPELLINGS, AND A FORM THE ORACLE NEVER RAN.  `shufps` (1,545) \u00b7 `shufpd` (70) \u00b7 `unpcklps` (64) \u00b7 `unpcklpd` (45) \u00b7 `unpckhps` (40) \u00b7 `unpckhpd` (16) \u2014 six roster rows, 12 vectors, one new kind, two new constructors, one new combinator, no new state, 1,780 instructions.  \u2b50\u2b50 FOUR OF THE SIX ARE BIT-IDENTICAL TO `VBinKind` MEMBERS ALREADY PRESENT and the identity is a THEOREM, because each spelling is tested only against the oracle and never against its sibling: a model decoding `0f 14` as `punpckldq` would score identically on all 89,056 cases.  \u26d4\u26d4 A TEXT DIFF OF K WOULD HAVE SPLIT THEM TWO AND TWO: whitespace-normalised, the `pd` pairs are byte-identical and the `ps` pairs differ at char 122 of 345, the difference being pure RE-ASSOCIATION of `concatenateMInt`, which is associative on bit strings.  Under the leaf-sequence normal form all four agree, with three controls differing \u21d2 A GENERATED FILE'S TEXT IS NOT ITS MEANING WHEN THE OPERATOR IS ASSOCIATIVE, and because the split fell along `ps`/`pd` a byte comparison offered a self-consistent WRONG design with its own explanation attached.  \u2b50 `shufps`/`shufpd` are 88% of the demand and the only new semantics; they needed a new CONSTRUCTOR and not a new `VShufKind` member, because every member of that kind selects from ONE source while these read BOTH operands \u2014 lanes 0-1 from the destination, 2-3 from the source.  K decided both and LLVM's disassembler confirmed the immediate's bit order independently.  \u26d4\u26d4\u26d4 AND THE BATCH'S SEVENTH MNEMONIC IS NOT HERE: `movmskps` (53) STALLS ON THE ORACLE \u2014 88/88 with RIP unadvanced and the refusal flag CLEAR, the only form in the table in that state \u2014 so the differential filed 464 field mismatches as this model being wrong about a rule x86isa never evaluated.  `pmovmskb` (same constructor, same shape) and `unpcklps` (also a NO-PREFIX SSE form) both executed 88/88 in the SAME run, so the stall is a fact about the MNEMONIC.  \u26d4 The gate built to prevent exactly this \u2014 `oracle_availability.py`, whose whole purpose is that the unavailable list be MEASURED rather than declared \u2014 reported `executes 88/88`, because its classifier was `if refused=1 then refused else EXECUTED` and `executed` was therefore a RESIDUAL \u21d2 A TWO-VALUED CLASSIFIER OVER A THREE-VALUED WORLD SCORES THE UNSEEN STATE AS WHICHEVER VALUE IS THE RESIDUAL, and here the residual was SUCCESS.  Repaired to three values (refuses \u00b7 executes \u00b7 stalls) with the ten BMI forms still reading `refuses` as the control; the model KEEPS `movmskps` and its five kernel-checked anchors but no longer CLAIMS it, because a roster row here means differentially tested (see D168, D169, D170); 23 — THE FP COMPARES, AND THE FIRST FLOATING-POINT SEMANTICS IN THIS MODEL — batch 32, built 2026-09-05 and held off `master` until 2026-09-15 by the drift ledger (see D251).  `comiss`/`comisd`/`ucomiss`/`ucomisd`: four roster rows, 8 vectors, one constructor, one new module, NO new state field, 2,256 instructions of assembly-class demand — sub-group A of the soft-float commission (D139), the part that needs no rounding.  ⛔ IT IS NOT `Float`: Lean's `Float` is a structure over `opaque floatSpec`, so the kernel has nothing to unfold, and propositional equality on it has no `Decidable` instance — so `native_decide` cannot close a `Float` equation either, and there is no route through it at ANY axiom price.  `X86/SoftFloat.lean` is Lean-core `BitVec` only, ONE `fcmp` serving both formats because `comiss` and `comisd` are the same ordering at different exponent and mantissa widths.  ⭐⭐ THE RULE WAS DIFFERENTIALLY VALIDATED AGAINST IEEE-754 BEFORE ANY INSTRUCTION USED IT: 818 kernel-decided cases, expectations computed from IEEE semantics rather than from the model, outcomes lt 304 · gt 294 · unord 188 · eq 32, `#print axioms` = [propext], and one expectation planted wrong so the green is not vacuous.  ⛔ THAT RUN WAS NEVER KEPT: no tracked file held it until 2026-09-15, when `fcmp_ieee_binary64`/`fcmp_ieee_binary32` in `Tests/Anchors.lean` replaced the citation, over the pairs the comis vectors cannot reach, executed on x86isa first (D254).  ⛔ THIS RECORD CLAIMED THAT `comis` AND `ucomis` WERE ONE FUNCTION HERE, and that was true only of a record with no MXCSR in it: they differ only in which NaN raises the invalid-operation flag, and since sub-group B0 the record carries that flag, so here they differ (record 27).  The EFLAGS half stands, checked not against a green run but against the ORACLE'S SOURCE, where `cmp-spec.lisp`'s NaN branch returns result 7 for both `*OP-COMI*` and `*OP-UCOMI*`, the identical EFLAGS — and where the listing dispatches COMIS as UCOMIS, which is why the IE half is pinned in the kernel (D266).  ⛔ WHAT THE VECTORS CANNOT REACH WAS COMPUTED BEFORE THE RUN: `xmmPattern` makes xmm0 and xmm1 differ by a fixed XOR, so `eq` is unreachable between them (lt 45 · gt 9 · unord 6 · eq 0) and `comisd_x0_x0` compares a register with ITSELF to reach that arm; `+0 = -0` needs two operands differing only in the sign bit and NO pre-state can produce one, so that branch is carried by the kernel differential and not by this table, which is said rather than left quiet (see D140).; 24 — MIN AND MAX, WITH THE VECTORS SHAPED BY WHAT THE PRE-STATES CAN REACH — batch 38 (D253).  `minss`/`minsd`/`maxss`/`maxsd`/`minps`/`maxps`: six roster rows, 15 vectors, two constructors and two packed kinds, NO new state field, 926 instructions of assembly-class demand — the min/max half of sub-group A.  The rule is ONE comparison on `fcmp` (`fmin` is `a` only when `a < b` strictly), and it is NOT COMMUTATIVE: a NaN in either operand, or two zeros of either sign, return the SOURCE.  ⛔ A REGISTER PAIR BELOW xmm8 NEVER PRESENTS OPPOSITE SIGNS — `xmmPattern`'s XOR is `(i^^^j)` in every nibble, and the sign differs only when `i^^^j ≥ 8` — so the second register pair is `x9,x1`, the first vectors here to name xmm8–xmm15; and a memory source at `0x10(%rbx)` holds `a ^^^ c`, which reaches −0/+0, NaN/NaN and opposite signs.  ⛔ NO SOURCE THESE VECTORS READ REACHES ±∞, a signalling NaN, or (+0, −0) (an unaligned offset does reach a signalling NaN — D258): those 80 pairs were EXECUTED on x86isa (160 cases, 0 disagreements with the SDM computed on IEEE values) and are pinned by two kernel `decide`s in `Tests/Anchors.lean`, planted wrong once.; 25 — THE EXACT WIDENINGS, AND AN ORACLE THAT CANNOT CONVERT ZERO — batch 39 (D258).  `cvtss2sd` and `cvtsi2sdl` (the census key for a 32-bit source at both shapes, D257): two roster rows, 10 vectors, three constructors, NO new state field, 4,385 instructions of assembly-class demand — the rest of sub-group A.  Both rules are EXACT, so neither reads MXCSR.RC, and ONE encoder (`SoftFloat.toBinary64`) places a non-zero integer significand at a known scale: a binary32 denormal is normalised by the same code as a normal, and an int32 goes through it too.  A signalling NaN is QUIETED and its payload shifted up.  ⛔⛔ x86isa's `cvtss2sd` AT A ±0 SOURCE IS AN ACL2 GUARD VIOLATION, AND INSIDE THE DIFFERENTIAL'S RUN LOOP IT ABORTS EVERY CASE AFTER IT — so every `cvtss2sd` source was chosen NON-ZERO IN ALL 88 PRE-STATES, and ±0 is carried by a kernel differential that was executed under Rosetta 2 as well as on x86isa's other rows.  ⭐ A SCALAR OPERAND HAS NO ALIGNMENT RULE, so the vectors read unaligned offsets: `-0x3(%rbx)` holds a signalling NaN in 28 of 88 states and `0xe(%rbx)` a denormal in 36 — classes the batch's own first reachability probe, reading two aligned offsets, had reported unreachable.  Nothing reaches ±∞; those rows are pinned by two kernel `decide`s in `Tests/Anchors.lean`, planted wrong once.; 26 — THE TRUNCATIONS, AND A RULE THE PRE-STATES CANNOT REACH — batch 40 (D261).  `cvttsd2si` and `cvttss2si`: two roster rows, each one census key at BOTH destination widths, 13 vectors, two constructors with a `wide` flag rather than a `Size` (the SDM lists exactly two widths), NO new state field, 930 instructions of assembly-class demand — the whole of sub-group A′, whose rounding the opcode fixes, so neither reads MXCSR.RC.  ONE function (`SoftFloat.truncToInt`) places the significand as an integer and shifts once; NaN, ±∞ and any result outside the destination's range give the integer indefinite, and INT_MIN itself is IN range.  ⛔⛔ THE RULE IS BARELY REACHABLE FROM THE PRE-STATES: over all 88, no source anywhere yields INT_MIN or INT_MAX, and a non-zero in-range binary64 result occurs in 3 states of one register — the random lanes are fractions or out of range.  So the binary64 truncation and both boundaries are pinned by two kernel `decide`s in `Tests/Anchors.lean` (44 values at two widths, executed on x86isa first, planted wrong once), and the vectors carry the indefinite, the zero, the REX.W width and the binary32 in-range rule.  ⭐ x86isa truncates at EVERY source, zeros included, unlike its `cvtss2sd` (D258).  ⭐ The census had filed the 32 memory-source forms under `GPR/other`, because their operands name no XMM register; D259 moved them before this batch was priced, so the price is 930 and not 898.; 27 — MXCSR IN THE RECORD, AND FOUR ORACLE DEFECTS FOUND BY VARYING IT — sub-group B0 (D266, D267).  NO NEW INSTRUCTION: one state field (`Cpu.mxcsr`), the sticky exception flags of all 14 landed FP mnemonics, and a record that prints each flag as its own key on both sides of the oracle boundary, so a declared divergence names ONE BIT.  The pre-states now vary the rounding mode and preset the sticky bits by index, and every earlier run had held both at their power-up values — so the same 1,058 vectors re-tested every landed FP form, and x86isa failed in two places no earlier pre-state could reach: `cvtss2sd` reads an accumulated OE as its own overflow, and `cvtsi2sd` of integer 0 gives −0 at round-down.  With COMIS dispatched as UCOMIS and a QNaN indefinite of the wrong sign (D265), that is four x86isa defects, and an AMD processor agreed with the SDM on every row where x86isa did not (174 of 174, `hwprobe/`).  ⛔ The comis IE and the zero sign are DECLARED DIVERGENCES AT EXACTLY THEIR SHAPE — an entry names the (x86lean, oracle) pair it excuses — so a model that forgot IE on a signalling NaN would still read `spec`.  ⛔ OE is never preset, because x86isa would turn every `cvtss2sd` into an overflow; every exception stays masked and DAZ/FZ stay clear, and TRUSTBASE says so.  The run moved exactly 50 cases from matched to declared divergence and nothing else.  What x86isa gets wrong or no vector reaches — COMIS at a QNaN, every signalling NaN at a comparison or min/max, a preset OE at `cvtss2sd`, integer 0 at round-down, INT_MIN exactly — is 40 kernel pins generated from the processor's rows, planted wrong once each.  ⛔ All 89 of those rows were pinned first and the kernel-cost gate refused them; 49 are rows the differential already carries (D267 §2).; 28 — THE SCALAR MULTIPLY, THE FIRST FORM HERE THAT ROUNDS UNDER MXCSR.RC — sub-group B1 (D268).  `mulss`/`mulsd`: two roster rows, 11 vectors, two constructors, NO new state field, 11,180 instructions of assembly-class demand.  One `Nat` multiply of the significands, rounded under MXCSR's two-bit RC field (no inductive) with no power above 256 on any path; PE, UE (tininess AFTER rounding), OE, IE and DE come out of the same pass as the value, and ∞ × 0 gives the indefinite with its sign bit SET.  ⭐ THE VECTORS WERE CHOSEN FROM WHAT THE PRE-STATES REACH, over every register pair and every window offset, before any was written: the random lanes overflow, underflow and round in most states, and RC is the state's index mod 4, so `mulsd %xmm1,%xmm0` alone is inexact in 68 of 88 states and moved by a non-nearest mode in 22.  ⛔ NO VECTOR REACHES ±∞, AND NO STATE SEPARATES TININESS BEFORE ROUNDING FROM AFTER: those, x86isa's POSITIVE indefinite, and every other class no vector reaches are 44 kernel pins generated from the processor's rows, planted wrong once each.  Nine wrong models, each scored before the run from the rules alone, were caught at exactly their predicted counts; the run added 968 cases and all 968 matched.  ⚠️ The table had reached the code generator's recursion limit, which any two new distinct vectors would have met; the limit is raised on that one declaration, with the measurement beside it.; 29 — ADD, SUBTRACT AND DIVIDE, THROUGH THE MULTIPLY's CONSTRUCTOR — sub-group B2 (D271).  `addss`/`addsd`/`subss`/`subsd`/`divss`/`divsd`: six roster rows, 29 vectors, NO new constructor (the fold of D270 already made them expressible) and NO new state field.  An exact zero sum is +0 and −0 under round-down; x/0 is ±∞ with ZE, and a denormal dividend over zero raises ZE and NOT DE, which two processors read before the batch (D269); 0/0, ∞/∞ and ∞ − ∞ give the indefinite with its sign bit SET.  ⭐ THE VECTORS WERE CHOSEN BY B1's RULE, UNCHANGED, and reach 0/0, x/0, a denormal over zero and cancellation to −0 at round-down.  ⛔ NO VECTOR REACHES ±∞: that, x86isa's POSITIVE indefinite, and every other class no vector reaches are 39 kernel pins of the processor's 110 rows, planted wrong and failing exactly their own theorems.  Thirteen wrong models, each scored before the run from the rules alone, were caught at exactly their predicted counts, and B1's nine read identically through the refactor that made them possible; the run added 2,552 cases, 2,541 matched, and the 11 at 0/0 are x86isa's unsigned indefinite, DECLARED with the one (x86lean, oracle) pair each format can show.; 30 — CVTSD2SS, THE FIRST CONVERSION THAT ROUNDS — sub-group B3 (D273).  One roster row, 3 vectors, and TWO constructors rather than a fifth `VArithOp` member, because it reads 64 bits, writes 32 and takes one operand.  A NaN keeps its sign and the top of its payload, quieted; a binary64 denormal raises DE; tininess is detected after rounding.  Three processors read all 77 of its rows before the batch (D272).  ⛔ x86isa aborts at a ±0 source, so every vector's source is zero-free in all 88 pre-states, and it reads a preset OE as overflow: those rows, ±∞ and every other class no vector reaches are 32 kernel pins, planted wrong and failing exactly their own rows.  Twelve wrong models, scored before the Lean existed, were caught at exactly their predicted counts; the run added 264 cases and all 264 matched.; 31 — THE THREE REMAINING cvtsi2 PAIRINGS, AND THE WRONG MODELS CATCHING UP WITH THEIR OWN CONSTRUCTOR — sub-group B4 (D276).  `cvtsi2sdq` (int64 -> binary64), `cvtsi2ssl` (int32 -> binary32) and `cvtsi2ssq` (int64 -> binary32): three roster rows, 6 vectors, NO new constructor and NO new state field — D275's fold had already built the shape and deliberately claimed no coverage for these three, because no vector spelled them.  All three ROUND under MXCSR.RC and raise PE, where `cvtsi2sdl` alone is exact.  ⭐ EVERY ENCODING WAS MEASURED RATHER THAN DERIVED — clang then objdump, with the three landed bytes as controls sought in the vector table itself and one needle confirmed absent first — and all four pairings are independently EXECUTED ON REAL SILICON by `hwprobe/sse_ops.S` (488/488, two vendors, D274), which is the corroboration, because an assembler and a disassembler built from the same tables are one mechanism in two directions.  ⛔⛔ THE FIRST RUN WAS NOT CLEAN: 12 unexplained `spec` disagreements, every one of them the SIGN OF ZERO (this model +0, x86isa -0 at round-down), which record 27 already declares for `cvtsi2sdl` — the batch plan PREDICTED them exactly, said they would land explained, and the edit that would have made that true was never made ⇒ A DECISION RECORDED IN A PLAN IS NOT A DECISION LANDED IN A TREE, AND THE PLAN READS THE SAME EITHER WAY.  The declaration is extended at its exact existing shape, in TWO blocks and not one, because `pairMatches` requires the two values to END in the declared pair: a binary64 lane diverges in its 64-bit pair and a binary32 lane in its 32-bit one, so the older pair could never have matched three of the four vectors and a single block would have moved `spec` from 12 to 10 and read as mostly fixed.  Only the four vectors that actually reach zero at round-down are declared; the two wide memory forms are left out because a declaration that cannot fire is an untested claim.  ⛔ AND THE WRONG-MODEL FAMILY WAS ONE BATCH BEHIND ITS CONSTRUCTOR: the fold gave `vcvtsi2` its `dbl`/`wide` flags and `wrongCvtWith` kept reading a hard-coded 32-bit source and writing a hard-coded binary64 geometry, the second of which is wrong at BOTH `cvtsi2ss` pairings and therefore wrong even for the four arms whose defect is in the float path.  Repaired by copying the sibling family's shape, `wrongCvttWith` having bound those flags since batch 40; three arms are scoped to `wide=false` where their defect is not expressible, and `wrongCvtIgnoresRexW` is added as `wrongCvtWholeRegister`'s mirror, because that scoping would otherwise have left the two wide pairings with NO integer-path detector while reading as fully covered.  ⛔ THE SELFTEST CANNOT SEE ANY OF THAT: `driveWrong` passes an arm whose hit list is non-empty and the COUNT is printed but not gated, so it asks whether an arm is caught SOMEWHERE and never whether it is caught WHERE IT CLAIMS — declared here rather than fixed, since making the count load-bearing changes every arm's contract.  The run added 528 cases, 516 matched, and the 12 are the declared zero-sign divergence.; 32 — S1: THE FIVE FORMS THE CRC-32 ROUTINE EXECUTES AND NO VECTOR COVERED (D278).  `mov .d` reg<-imm, `not .d` at a REGISTER, a base-less scaled-index LOAD and a POSITIVE rip-relative `lea`, plus the matching base-less scaled-index STORE — five vectors, NO new roster row and NO new coverage row, because every mnemonic was already carried, which is the batch’s whole point: this table binds at the MNEMONIC, so a full row set is not per-form evidence.  Each of the four absences was re-measured over the whole population with a firing control before a line was written, and the first parser used for that census saw 625 of 1,107 entries and nothing was read off it.  ⛔ THE INDEX IS RBX AND NOT THE ROUTINE’S RCX, AND IT IS FORCED: RCX carries a swept adversarial 64-bit value, so `rcx*4 + disp` lands outside both watched windows, where our `Mem` reads 0 and the driver renders an unmapped read as 00 — both models would agree on ZEROES and the vector would pass BY CONSTRUCTION, which is batch 12’s `leaveq` trap a third time.  RBX is fixed and the displacement compensates onto the swept data word, so the address is constant and the value loaded sweeps.  ⭐ The vectors also exposed a gap in `claimed_forms.py`: no addressing MODE could express a base-less scaled index, so two of them resolved to NO ROSTER ROW and the gate reported a finding about forms the roster genuinely covers; the mode is added with its index SPANNED rather than hard-coded, because the neighbouring mode freezes `%rcx` and the only pre-existing indexed vector happens to use `%rcx`, so that freeze had never been paid for.  Driven in isolation: 3 unresolved, then 1, then 0.  ⚠️ And `lea_rip_q` names `%rax` rather than the routine’s `%r8`, because REX.R is a prefix bit no register bank perturbs and is frozen in every skeleton — of 1,112 vectors exactly two name an extended register and the other is SIMD and exempt, so NO SCALAR VECTOR HAS EVER EXERCISED REX.R, declared here rather than covered.  The run added 440 cases: 396 matched and 44 explained, attributed per vector, the 44 being `xor`’s undefined AF in the half of its states where the two models happened to differ; 33 — THE PACKED ARITHMETIC, sub-group B5 (D281, D282, D283).  Eight roster rows (`mulps` `mulpd` `addps` `addpd` `subps` `subpd` `divps` `divpd`), 19 vectors, two new constructors `vparith`/`vparithm` over `VArithOp`, and 1,225 instructions.  Every lane is rounded by the scalar form's own `SoftFloat` call, factored out as `varithCall` so the two cannot disagree, and the flags are ORed across lanes (LANE-OR) with DE-SUPPRESS and ZE-BEFORE-DE held per lane (LANE-DE), both read on two x86-64 processors before any Lean existed, 84 packed rows at all 128 bits.  The vectors come from a reach census over the 88 pre-states, and every source is chosen to reach no indefinite, because x86isa's has no sign bit and a declared divergence can excuse only a low lane; that leaves `divps`'s IE, UE and ZE, and the packed indefinite itself, reached by no vector, declared rather than covered.  The run added 1,672 cases, all matched, 88 per vector on both sides and none refused; 34 — THE ROUNDING CONVERSIONS TO AN INTEGER, sub-group B6a (D287, D288, D289).  Two roster rows (`cvtsd2si` `cvtss2si`), 12 vectors, two new constructors `vcvt2si`/`vcvt2sim` beside the truncations, and 258 instructions.  `SoftFloat.cvtToInt` places the significand as `truncToInt` does and rounds the part shifted off by `roundsUp`, `roundPack`'s own decision; the range test comes after rounding, and IE alone, PE iff inexact, no DE, all read on an AMD and an Intel processor before any Lean (354 rows, 934/934).  ⛔ No pre-state puts a fraction of one half or more under RC = nearest for binary64, so no vector tells rounding to nearest from truncation; that direction is declared and left to the kernel pins, not claimed as covered.  The run added 1,056 cases, all matched, 88 per vector on both sides and none refused; 35 — THE SQUARE ROOTS, sub-group B6b (D287, D291, D292).  Two roster rows (`sqrtsd` `sqrtss`), 6 vectors, two new constructors `vsqrt`/`vsqrtm`, and 223 instructions.  `SoftFloat.fsqrt` hands a root with a sticky bit to `roundPack`, the rounding every B-form shares, and takes the root with a digit-by-digit square root that is STRUCTURAL so the kernel reduces it.  Every source that reaches DE or IE also reaches a negative one, where x86isa's indefinite has no sign bit, so the four register vectors carry a declared `pair` in the low lane, as `divsd_m10` does, and the two memory vectors meet no negative source at all.  The run added 528 cases, 480 matched and 48 declared divergences, 88 per vector on both sides and none refused; 36 — THE PACKED NARROWING, sub-group B7 (D294, D295).  One roster row (`cvtpd2ps`), 3 vectors, and constructors `vcvtpd2ps`/`vcvtpd2psm` folding CVTSD2SS's own call over the two binary64 lanes into the low half, bits 127:64 zeroed.  Every source avoids a zero lane, where x86isa aborts the run.  `sqrtps` has a shape and NO row: every source meets a negative lane above lane 0, where x86isa's sign-less indefinite cannot be declared, so sub-group B ends with 2 instructions named rather than claimed.; 37 — THE SIX WIDTH SIBLINGS THE PRIMITIVE CENSUS NAMED (D327).  `scripts/primitive_census.py` measured 57 public scalar primitives against the vectors' FORMS and found almost every scalar gap was a form already tested at another width; `cmovb`/`cmovae` at `.q`, `add`/`sub` reg-reg, `neg` and the by-one `shr` at `.d` take it from 23 to 40 ALL COVERED.  6 vectors, NO new row and NO constructor change — each resolves to its tested sibling's roster row — 88 per vector on both sides, `shr_r_one_d` 44 matched + 44 explained (AF), and a plant giving `add_d` the 64-bit rule reds 88 of 88.; 38 — THE FOUR REMAINING WIDTH SIBLINGS THE PRIMITIVE CENSUS NAMED (D329).  `movb imm,r8`, the by-one `roll`, `imull imm,m,r32` and `cmovnsq` — the last four forms the census marked as tested at another width — take it from 40 to 41 ALL COVERED (`xxh32`) and leave no width-sibling gap in its table.  4 vectors, NO new row and NO constructor change — each resolves to its tested sibling's roster row — 88 per vector on both sides; `imul3_ml` 0 matched cases with 176 explained disagreements (ZF and PF, undefined after `imul`, in every case, exactly as its `.q` sibling), and a plant giving `mov_ri_b` the zero-extending rule reds 59 of 88.  The run added 264 cases, all matched, 88 per vector on both sides and none refused; 39 — ADCX AND ADOX, AND MULX REFEREED BY A PROCESSOR (D330).  ACL2 x86isa was expected to refuse all three and was MEASURED: it executes `adcx` and `adox` (88 of 88) and refuses `mulx`.  So `adcx`/`adox` are two new rows over one constructor (`.adx`, keyed by which flag carries the chain), 8 vectors, 704 cases all matched; a plant carrying ADOX through CF reds 54 of 88.  `mulx` is modelled (`.mulx`) and is NOT a row: no vector can test it, so it is the one entry of the processor-refereed table below, checked by `hwprobe/` on an AMD EPYC 7763 and an Intel i7-8700B (384 of 384 rows each, identical) and pinned in the kernel row by row.  The census moves to 42 ALL COVERED (`vale-fadd`, after batch 38's `xxh32`); 40 — THE BIT STRING, D23 REVERSED (D331).  The four `m,r` rows of BT/BTS/BTR/BTC — a memory bit base with a REGISTER offset — are modelled: the offset is signed at the operand size and the bit is bit `offset AND 7` of the ONE byte at `EA + (offset SAR 3)`, read and (for BTS/BTR/BTC) written back, with a non-canonical byte address refused.  No new constructor: `step`'s `.bit` case dispatches on its operand pair.  28 vectors (RCX offsets at `(%rbx)`, RDX = ~RAX offsets at `0x10(%rbx)` that reach −1 … −256, three fixed far offsets of ±4096 and +1024 bytes, one LOCK form) take the residue from 25 to 21 and DECLINED to 0.  ⛔ The run found two things.  ACL2 x86isa selects bit `|offset| mod 8` for a negative offset, the wrong bit unless |offset| ≡ 0 or 4 (mod 8); a Rosetta 2 translation and the SDM agree with this model, and the 324 disagreements are declared per PRE-STATE (`KnownDivergence.states`, new), so the declaration excuses nothing at any other state.  And the oracle's memory PERSISTS between cases outside the watched windows: the first run read 284 out-of-window CFs as 1 that earlier cases had set, so the emitter now writes the bit-string byte into each case's pre-state.  Every per-vector prediction held on the second run, and the modulo plant D23 feared reds all 28 vectors; 41 — `endbr64`, THE CENSUS'S LARGEST UNCOVERED ROW (D347).  A NOP on every field this model carries (SDM Vol. 2A p. 3-288: a NOP when CET indirect branch tracking is not enabled), its own constructor so it prints and encodes as itself, one vector; the census covers 29,689 more instructions, each corpus by exactly its `endbr64` count, and a mutant writing RAX reds all 88 of its cases; 42 — THE SEGMENT-BASE REMAINDER (D355).  Twenty-three vectors and no model change: `sub` `cmp` `xchg` `test` through `%fs:`/`%gs:` (glibc's stack-canary check and errno test) and the kernel's per-CPU `inc` `dec` `xadd` `and` `or` `cmpxchg` `bt` `btr` `push` through `%gs:`, most of them segment base plus RIP-relative; the census's modelled memory-form figure rises by 20,542 user-space and 15,232 kernel, `btr_gs_q` meets D331's x86isa bit rule at `btr_mr_q`'s six states and is declared with them, and two plants (a swapped segment, a dropped RIP base) red only their own rows; 43 — `movd`/`movq` BETWEEN XMM AND MEMORY (D356).  Two constructors whose meaning is `vmovsld`'s and `vmovsst`'s, eight vectors; pinned x86isa c8897a34 merges at `66 0f 6e` (D93, now through memory; mended after pin in acl2/acl2 fc777234c5, 2026-10-28), so the two `movd` loads are declared in exactly the 83 and 88 states derived from the pre-states, and three mutants (a merging load, a 16-byte store, `movq` at 4 bytes) red the rows they name; the census's modelled memory-form figure rises by 41,343 user-space, and the `%xmm0` store rows are shown blind to their own store, which `%xmm9` carries; 44 — `comis*`/`ucomis*` WITH A MEMORY SOURCE (D357).  One constructor, eight vectors at `%xmm1`/`%xmm9` (never `%xmm0`), and x86isa's COMIS-as-UCOMIS IE gap declared in exactly the 42 states derived before the run; with it every corpus column's differential-class memory-form demand is modelled in full; 45 — THE `%xmm0` STORE BLIND SPOT (D358).  xmm0's low lane is the value at 0x2000 in every pre-state, so `movss`/`movsd`/`movlpd` stores from it could not see a dropped write; three `%xmm9` twins, and a dropped-store plant that reds them (and `movlps_store_x5`) at 88 of 88 while the four `%xmm0` rows read 0; 46 — THE MMX FILE AND ITS MOVES (D400–D403).  `Cpu` gains one nested `mmx` field (mm0–mm7, the x87 tag word, TOP), the record gains `mm0=`…`mm7=`, `fptag=` and `fptop=`, and six constructors model `movd`/`movq` between an MMX register and a GPR, memory, or another MMX register, every write through `setMm`.  The four store vectors disagree with x86isa in exactly the 564 places sealed beforehand: its two MMX store moves skip `mmx-instruction-updates`, and silicon on AMD and Intel reads the documented rule, so the 564 are declared; 47 — NINETEEN PACKED MMX OPERATIONS (D404 d1).  The price brief's `a width parameter` was checked per member against `vbinApply`: the lane-wise kinds and the low unpacks are the XMM function on zero-extended operands, low 64 bits kept, while `punpckh*` and `pack*` are not and are refused; 38 vectors agree with x86isa in every key, as sealed; 48 — THE MMX HIGH UNPACKS AND THE PACK (D404 d2).  The four forms the reuse rule reads or writes the wrong half of get their own placement in `mmxApply`, the arithmetic still `vbinApply`'s; the arm that builds them by the reuse rule is caught on every one of the eight vectors; 49 — THE MMX TWINS IN THE CENSUS, AND A TABLE OF THEIR OWN (D405).  The seven MMX twins of processor-refereed rows get their own roster name (`mm:<m>`) so the census files them differential, and D404's 23 MMX forms leave the main table's shapes column for `mmxTable`, because `memDestSweep` reads that column character by character; the differential and the census are unchanged; 50 — THE MMX SHIFTS BY IMMEDIATE (D406).  `low64 (vshiftApply op w (zext a) imm8)` for the eight kinds, 16 vectors that agree with x86isa in every key; the register- and memory-count forms get a census bucket of their own (D406 said x86isa has no handler for them; it has one, D416 §6), because the census first credited them by mnemonic (+2,822 where +2,671 was predicted); 51 — THE SIX MMX FORMS x86isa EXECUTES, AND THE TWO IT GETS WRONG (D409).  Five MMX-only kinds (packsswb paddusb paddusw paddsb psubsb) whose XMM forms the model refuses (`VBinKind.xmmTaken`), and packssdw's MMX twin; 14 vectors.  The four lane-wise forms agree with x86isa at every pre-state.  The two signed packs disagree at all 352 cases: x86isa's `packss-spec-one` saturates UNSIGNED against its own documentation, and a processor on each of two vendors reads the model's signed rule, so the 352 are declared divergences.  Census covered +578; 52 — THE MMX SHIFTS BY A REGISTER OR m64 COUNT (D416).  The eight shift rows gain `mm,mm` and `mm,m`, the count being the whole 64-bit source; 16 vectors that agree with x86isa in every key.  No pre-state puts an MMX register's count in range, so four SDM anchors by `decide` pin the register form's in-range lanes.  Census covered +151; 53 — `ldmxcsr` AND `stmxcsr`, AND THE FIRST DECLARED ONE-SIDED REFUSAL (D432).  The model's first write to MXCSR's control half: the load raises #GP(0) on a reserved bit, as the SDM and both vendors' processors do (set AD), and `withSimd` refuses under DAZ or FTZ, which no float arm implements.  Four vectors, each over the 88 pre-states and eight designed MXCSR values; pinned x86isa c8897a34 loads every reserved-bit value without a fault (mended after pin in acl2/acl2 1f486acd41, 2026-12-22), so its 82 cases are declared divergences, generated from the run.  Declaring them found the comparator could not: `classify` read a `refused` disagreement as a finding before it read the list, so `refusedDeclared` now admits exactly one shape, the model refusing where the oracle runs at listed pre-states, with nine compile-time arms.  `vldmxcsr` and `vstmxcsr` are refereed by silicon alone.  Census covered +313, silicon +72; 54 — THE LEGACY COMPARES AT PREDICATES 0-7, AND CVTPS2PD (D436 part A).  Thirty-two mnemonics, `cmp<pred>ps/pd/ss/sd`, through two constructors and one predicate rule stated by SDM Vol. 2A Table 1-2's structure, each at four shapes; CVTPS2PD's register form from x2 and x9.  The 88 pre-states never carry an SNaN in a compare lane nor a denormal beside a NaN, so the compares also run 24 designed states and CVTPS2PD six (every lane non-zero: x86isa aborts the run at a zero source).  157,204 cases, every new one matched.  The VEX compares at all 32 predicates and the packed int<->float conversions are refereed by silicon alone (sets AH, AI).  Census covered +344; 55 — MINPD AND MAXPD, THE LAST TWO PREFETCH HINTS, SFENCE, LFENCE AND PAUSE (D437 part A).  Seven mnemonics through constructors the model already had; the 88 pre-states never carry an SNaN, a register NaN source or a lane-1 zero pair at a binary64 min/max lane, so the five min/max vectors also run ten designed states.  158,310 cases, every new one matched.  MFENCE and part B's twenty are refereed by silicon alone (sets AK1, AK2).  Census covered +156; 56 — SQRTPS, SQRTPD AND VPCMPEQQ, the last both-vendor class's differential four (D441 §13).  x86isa's sign-less indefinite at an UPPER lane of a packed square root, inexpressible to the low-lane pair since D295, is declared LANE-WISE at its derived states (`anyLane`), so every other lane is still compared; VPCMPEQQ is a VEX row whose legacy twin x86isa refuses (`vexTwinRefused`).  158,926 cases, 128 declared divergences, 0 unexplained.  Census covered +3 and VEX +1; 57 — THE INTEGER FORMS AT THE REGISTERS NO VECTOR NAMED (D413).  Asked for vir's S3: its 39 forms were tested at the roster's grain and at no register but rax..rsp, r8–r15 were 0 in every pre-state and rbp in all but the two frame states, so batch 32's declared REX.R gap was the whole of it.  59 vectors (every byte string from clang) and three pre-states after the random tail; three arms (REX.B ignored, bare REX ignored, rel32 unsigned) are silent on the earlier vectors and caught on these; `claimed_forms.py` learns that REX's R/X/B bits are operand bits.  The first run made a documented model gap reachable: at a non-canonical rbp x86isa refuses `leaveq` and this model executes it (queued as its own model batch), so the states keep rbp canonical; 58 — THE 16-BYTE RULE BY RUN AT SIX MORE REFERENCE-MODEL FUNCTIONS (D478).  D456 asked x86isa by execution which code-only alignment forms it refuses only when unaligned: the PS and PD arithmetic bodies, SQRTPS, CMPPS, CMPPD and CVTPD2PS.  One vector each at 0x8(%rbx), where both sides refuse, and four plants that ignore the rule (`vparithm`, `vsqrtpsm`, `vcvtpd2psm`, packed `vcmpm`) are caught in `refused` on those rows and silent without them.  143,809 cases, 0 unexplained; no new coverage row; 59 — THE OPERAND SHAPES AND THE ADDRESS KINDS THE CORPUS USES AND NO VECTOR RAN (D600).  D599 measured the form level for the first time: 131,648 covered instances stood in 86 operand shapes no differential vector ran, and an index register occurred in 3 vectors of 1,835, each time at scale 4.  100 vectors, one a shape and one an address kind, twelve of them LEAs over two swept registers, because LEA writes the effective address whole, and two loads through FS with no displacement in states of their own.  152,909 cases, 0 unexplained; 48 more declared divergences, all x86isa's sign-less 0/0 at DIVPS from registers (D271).  Twelve wrong readings of the address are caught in `rax`, four of them a memory access's own scale; a scale of 1, 2 or 8 misread had passed the table as it stood, and so had a segment base added only beside a displacement.  No address kind of the corpus is left without a vector, and no shape but those that carry a LOCK prefix, which the form count had left out of the shape (D618) and batch 60 runs; no new coverage row; 60 — THE LOCKED FORMS THE CORPUS USES AND NO VECTOR RAN (D619).  31 vectors, each an unlocked vector's form with the prefix: 15 for the nine user-space columns, where 824 covered instances stood in a locked form that only an unlocked vector had, and 16 for the kernel's, where 2,613 did after those.  One processor cannot see a lock, so what they test is that each byte string is accepted as the locked form at its width and from its source.  155,730 cases, 0 unexplained; 6 more declared divergences, x86isa's bit number at a negative offset (D331) under the prefix.  Two narrower lockable lists, at 64 bits alone and from a register alone, had passed the table as it stood; no new coverage row; 61 — T0 OF SYSTEM MODE, THE TRAP AND THE SECOND #UD (D635).  `int3` and `ud1`, 2,112 of the kernel's instructions that no row credited, in `ud2`'s class: INT3 is a trap, so `step` moves RIP past it and halts, and UD1 a fault, halting at its start with its operand never read.  3 vectors, 273 cases, every one refused on both sides; `bothRefused` compares nothing after a refusal, so the kind and the RIP are pinned by theorem and refereed by silicon (`hwprobe/t0_probe.c`); 2 new coverage rows; 62 — THE 32 FLAG POINTS, BECAUSE THE SIGNED CONDITIONS HAD NEVER BEEN TOLD APART (D651).  SF equals OF in every one of the 91 shared pre-states, and only 6 of the 32 settings of CF, PF, ZF, SF and OF occur there.  So the run could not tell `jl` from a jump that is never taken, `jle` from `je`, or an ADOX that adds SF from one that adds OF.  The 285 vectors that read a flag now run one state for each setting.  9,120 cases, 0 unexplained, no new declared divergence; in x86isa's own post-states each of the 139 conditional vectors parts the 32 settings as the manual does; no new form and no new coverage row; 63 — T1 OF SYSTEM MODE, THE FLAGS IMAGE (D636).  `pushfq`, `popfq`, `cli` and `sti`, 1,355 of the kernel's instructions that no row credited, with the privilege level as state, because their meaning turns on it: at ring 0 all four do what they ask, and in a user process `cli` and `sti` are a fault while `popfq` keeps IF and IOPL without one.  x86isa answers them as ring 0 does, so the 4 vectors run there, on states of their own in which every two of the image's twelve bits meet in all four combinations: 396 cases, 0 unexplained.  Ring 3 is silicon's (`hwprobe/t1_probe.c`).  Every case of the run now carries IF, IOPL, NT and ID from both sides, and starts x86isa with IF set, as a user process has it; 4 new coverage rows; 64 — T2 OF SYSTEM MODE, DRAWS FROM OUTSIDE THE STATE (D637).  `rdtsc`, `cpuid` and `rdrand`, 337 instructions of the census, whose results are the machine's and not the state's: the model draws them, and what it claims is the frame.  5 vectors, 455 cases, 0 unexplained, on states whose RBX and RSI have upper halves that are not 0, because the shared ones never do.  A record names a drawn low half now (`rax.lo32`), so a step that kept bits 63:32 is a disagreement and no longer excused with the register.  pinned x86isa c8897a34's `rdrand` writes RSI whatever its operand is (mended after pin in acl2/acl2 be6b604fc7, 2026-12-22), so the vectors name `%rsi`; `rdtscp`, `rdseed` and `xgetbv`, which it refuses, are silicon's rows; 3 new coverage rows; 65 — INPUTS THAT NO LONGER MOVE TOGETHER, AND THE EDGES (D653).  In every shared state RCX, the quadword at RBX and XMM0's low half are one value and RIP is 0x400000.  Two states hold nineteen inputs apart, the second at a RIP above 2^32; twenty sit at the edges of multiply and divide, five at the counts from CL where a rule changes; and 10 vectors count by CL at the widths that had none.  6,226 new cases, 0 unexplained; no new coverage ROW; 66 — OPERANDS THAT ARE ONE REGISTER (D677).  In 212 of 252 instruction families no vector had two, and an error of XADD and XCHG stood behind that: with a register of its own address each stored at the address just loaded (D676, mended).  51 vectors: the forms with two writes, an implied register, a count from CL or the stack pointer.  5,104 new cases, 0 unexplained; no new coverage ROW; 67 — THE EDGES OF A CANONICAL ADDRESS, AND A REGISTER EXCUSED FOR ITS DRAWN BITS ALONE (D678, D679, D681).  No branch target of the run lay near the edge, so a rule of any width from 48 to 57 bits agreed with x86isa everywhere; six targets stand at the edges now, and one bit string's byte.  Thirty-two divides run at every width.  A 16-bit SHLD or SHRD with a count above 16 excused all of its register: bits 63:16 are compared now.  The last count in range of a packed shift, 31 or 63, and of a byte shift, 7, were in no case (D681).  992 new cases, 0 unexplained; no new vector and no new coverage ROW; 68 — THE LIMITS OF THE FLOATING-POINT RULES (D683).  Each number at which a rule of the SSE arithmetic, conversions and compares changes was moved by a step; 35 moves were seen by no case and by no row that a processor has read: the largest binade, an overflow or a tiny result that the round alone decides, ties of DIV and of CVTPD2PS, the ends of the range of CVTT, and +0 beside -0 in COMIS.  461 new cases, 0 unexplained; no new vector and no new coverage ROW; 69 — TWO SENTENCES OF RECORD 68 MADE TRUE (D687).  An exact and an inexact quotient below the normal range at each width, and +0 beside -0 for the compares of XMM1 with memory.  32 new cases, 0 unexplained; no new vector and no new coverage ROW; 70 — SIX FORMS WHOSE ONE VECTOR COULD NOT ASK THEM (D711).  A load, a byte store and a CMOV at (%rbx), SQRTPS from aligned memory, SHLD and SHRD on 16-bit memory by 16.  590 new cases, 0 unexplained; no new coverage ROW; 71 — THE LAST NUMBERS OF THE MODEL THAT NOTHING ASKED (D730).  A packed shift by 2^63, ADC at a sum of all ones, a tiny product that rounds up to a power of two, #XM by IE alone, and MOVQ mm, m64 as 0F 6E.  203 new cases, 0 unexplained; no new coverage ROW\n\n\
The mnemonic count is `rosterSize` rather than a literal, so it cannot drift \
from the AST the way the sentence it replaced had.\n\n\
Tiers: T-exact " ++ toString e ++ " · T-frame " ++ toString f ++ " · T-absent " ++
        toString ab ++ ".\n\n"
      let trust := "\n**Decode trust.** Every row reads `hand-written (trusted)` (it read `XED (trusted)` until \
D654; no output of XED was ever used). The AST of each vector is written by hand, and nothing in this \
repository proves that it is the instruction its bytes encode. The bytes and the length are clang's, assembled \
again in CI from the vector's `asm` string, and x86isa and a processor each decode the bytes themselves \
(TRUSTBASE.md, \"Decode trust\"). A Lean decoder with a proof is P4.\n"
      -- ⭐ D330 (W1b): the forms `step` implements that the differential CANNOT test,
      -- published beside the table rather than in it (`tableP0`'s rows are exactly the
      -- differentially tested ones, and `Tests/Coverage.lean` proves it).
      let silicon := "\n## Implemented, refereed by a processor, NOT differentially tested\n\n\
The reference model (ACL2 x86isa) refuses these forms at every pre-state, so no differential vector can \
test them. Each is checked instead by `hwprobe/` — rows derived from the SDM's rules in \
`hwprobe/mk_int_rows.py` and `hwprobe/mk_shuf_rows.py` (and, for the packed-integer arithmetic, `hwprobe/mk_simda_rows.py`; for SHA-NI, `hwprobe/mk_sha_rows.py`, whose known-answer rows come from a textbook FIPS 180-4 SHA-256; for AES-NI, VPCLMULQDQ and the VEX shuffles, `hwprobe/mk_aes_rows.py`, whose known-answer rows come from a textbook FIPS-197 AES-128 and a textbook carry-less product), run on a hosted runner's processor — and this model is checked against the same \
rows by `decide` in `Tests/Anchors.lean` (D330), `Tests/AnchorsBmi.lean` (D334), `Tests/AnchorsShuf.lean` (D336), `Tests/AnchorsSimd.lean` (D335), `Tests/AnchorsSha.lean` (D338) and `Tests/AnchorsAes.lean` (D342). Where the SDM leaves a flag undefined, neither the processor nor the kernel compares it. The rows are CHOSEN, not swept over the 88 pre-states, \
and they are not counted in the roster figure above.\n\n"
      -- ⭐⭐ D405 §6: the MMX forms of main-table mnemonics, published AFTER the main table and BEFORE the processor
      -- section, so the census's processor-section reader (which requires that section to be exactly `siliconTable`)
      -- never sees them, and its MMX reader (every row before the VEX section) does.
      let mmxMain := "\n## MMX forms of main-table mnemonics, differentially tested (D404, D405)\n\n" ++
        toString mmxTable.length ++ " mnemonics of the main table whose MMX (`mm`) form is also differentially tested, \
NOT counted again in the roster figure above. Each computes its main-table row's lane function on 64-bit operands. They \
are a table of their own because the main table's shapes column is read character by character by a kernel-checked \
theorem (D405 §6).\n\n"
      -- ⭐⭐ D405: the MMX twins of processor-refereed rows, published BETWEEN the processor section and the VEX one, so
      -- the census's processor-section reader sees them (they are silicon mnemonics) and its VEX reader does not.
      -- ⭐ D409: the twins with NO processor row, DERIVED from the two tables (never typed): their XMM forms are refused by
      -- the reference model and by this one (`VBinKind.xmmTaken`), so no XMM row exists anywhere. ⭐ D419 gave D409's five
      -- their processor rows, so the list is empty today and the sentence is not printed.
      let noXmmRows := (mmxTwinTable.filter fun r => !(siliconTable.any (·.mnemonic == r.mnemonic))).map (·.mnemonic)
      let noXmm := if noXmmRows.isEmpty then "" else
        toString noXmmRows.length ++ " (" ++ ", ".intercalate (noXmmRows.map (fun m => "`" ++ m ++ "`")) ++ ", D409) have \
NO XMM row: the reference model refuses their XMM forms and so does this model. "
      let mmxTwin := "\n## MMX register twins of processor-refereed rows, differentially tested (D405)\n\n" ++
        toString mmxTwinTable.length ++ " mnemonics in " ++ toString mmxTwinVectors.length ++ " differentially \
tested forms, NOT counted in the roster figure above. Where a row's mnemonic has an XMM form here, it is in the processor \
section, because the reference model refuses it; the reference model implements the MMX form, so the MMX form is \
differentially tested. " ++ noXmm ++ "Each row keeps one referee.\n\n"
      -- ⭐⭐ D407: the MMX forms neither reference model executes. The title is a CONTRACT with
      -- scripts/demand_census.py's MMX_SILICON_SECTION, which files these rows processor-refereed (class b).
      let mmxSil := "\n## MMX forms refereed by a processor (D407)\n\n" ++
        toString mmxSilTable.length ++ " mnemonics whose MMX form NEITHER reference model executes (x86isa's inst-listing \
names no handler for the NP form, or, for `emms`, its handler stalls: D410), NOT counted in the roster figure above. Each is \
refereed by a processor on the CI runners: hwprobe/mmxsil_probe.c, pinned row by row in Tests.AnchorsMmxSil (D407) and \
Tests.AnchorsMmxSilB (D408), Tests.AnchorsMmxSilC (D411) and Tests.AnchorsMmxSilD (D412); `emms` by hwprobe/mmx87_probe.c, characterized by `step_emms` and anchored in Tests.CoverageMmx \
(D410).\n\n"
      -- ⭐⭐⭐ V3 (D341): the VEX.128 twins, a THIRD population, published as their own table and
      -- their own count, never folded into the roster figure above.
      let vex := "\n## VEX.128 register twins, differentially tested (V3, D341)\n\n" ++
        toString vexTable.length ++ " mnemonics in " ++ toString vexVectors.length ++ " differentially \
tested forms, NOT counted in the roster figure above. Each is the VEX.128 twin of a row of the main \
table and computes that row's 128-bit function with VEX.vvvv's first source in the legacy \
destination's place; it ZEROES bits 255:128 of the destination's YMM register, where the legacy \
form preserves them, and the differential record compares those bits on both sides. Every register form is also \
differentially tested at VEX.256 (VEX.L = 1, V6, D344): " ++ toString vex256Vectors.length ++ " more forms, each \
computing the 128-bit function in each lane and WRITING bits 255:128. The MEMORY twins (an m128 or m256 second \
source, with no alignment check) are differentially tested for the 26 packed binary kinds of `VBinKind.vexMemTaken`, \
at VEX.128 and VEX.256: `vpxor`'s VEX.128 one since D342, and the rest since V9a (D353), in " ++ toString vexMemVectors.length ++ " more forms, aligned and misaligned. The six packed MOVES' memory forms (loads and stores, VEX.128 and \
VEX.256, V9b, D354) are differentially tested in " ++ toString vexMovVectors.length ++ " more forms: every kind aligned, \
and the three unaligned kinds also misaligned. The aligned kinds' #GP (16 bytes at VEX.128, 32 at VEX.256) is NOT \
differentially tested, because x86isa executes the misaligned forms; it is carried by theorem \
(`Tests/CoverageVexMov.lean`); a silicon wave is V9b's next step. Decode trust here is LLVM `objdump`'s, which decodes a \
legacy 66/REX prefix before VEX as the plain VEX form where the SDM says #UD — no vector carries \
one (D341).\n\n"
      -- ⭐ D367: the mnemonics with a vector whose `Op` is `lockable`, DERIVED here so the demand census
      -- can credit a LOCK-prefixed instruction without a hand-kept copy of the SDM's list. Computed from the
      -- vectors, so it names only forms the differential runs.
      let lockMns := ((vectors.filter (fun v => v.instr.op.lockable)).map Vec.mnemonic).eraseDups.mergeSort (· ≤ ·)
      let lock := "\n## Lockable mnemonics, derived from `Op.lockable` (D367)\n\n\
Each mnemonic below has at least one differentially tested vector whose form `Op.lockable` accepts, so a \
`lock` prefix on that form is legal and the model executes it. `scripts/demand_census.py` reads this line to \
credit LOCK-prefixed instructions; a mnemonic not listed stays in its residue.\n\n\
Lockable: " ++ String.intercalate " " (lockMns.map (fun m => "`" ++ m ++ "`")) ++ "\n"
      -- ⭐⭐ D449: the T-BOUND rows, a section of their own BEFORE the VEX one (the census reads every row after the VEX
      -- heading as a VEX row) and after the processor sections (each of which its reader ends at the next heading). The
      -- title is a CONTRACT with scripts/demand_census.py's BOUND_SECTION.
      let bound := "\n## Implemented to a BOUND, refereed by a processor (T-bound, D449)\n\n" ++
        toString boundTable.length ++ " mnemonics whose result the SDM BOUNDS and does not define (relative error at most \
1.5 · 2^-12; for the four EVEX rows of Z3-C10b, D543, less than 2^-14), so two vendors give two tables, NOT counted in the \
roster figure above nor in any exact figure. The model writes a canonical value (`X86/Bound.lean`, `X86/Bound14.lean`) and \
claims of a processor only that its value satisfies the bound; the special cases and the frame are exact. Both are checked \
on the CI runners by hwprobe/bound_probe.c, refereed by `hwprobe/mk_bound_rows.py --check` (a Python mirror of \
`X86.Bound`'s predicates, tied to the Lean definitions by `Tests/AnchorsBound.lean`), and for the EVEX rows by \
hwprobe/evexbound_probe.c, refereed by `hwprobe/mk_evexbound_rows.py --check` (`X86.Bound14`'s predicates at both \
formats); the canonical value of every claimed source is proved inside the bound (`Bound.rcpCanon_within`, \
`Bound.rsqrtCanon_within`, `Bound14.rcp14Canon32_within` and its three siblings). ⚠️ A program that depends on an \
estimate's last bits is not determined by this model.\n\n"
      -- ⭐ Z1-4 (D485 §7): the EVEX lane table as ONE line, LAST: a table-row section would be read by the census's row
      -- reader as names (and after the VEX heading as VEX rows). The line is a CONTRACT with demand_census.evex_lane_line.
      -- Z1-5 (D487): family A2's 13 shifts join after A1's 56, on their own helpers and set AW; Z1-6 (D488): A3's 3 moves;
      -- Z1-7 (D489): A4's 6 broadcasts; Z1-9 (D492): A6's 4 cross-lane permutes, the first family that is not lane reuse; Z1-9 (D493): A7's 12 widening moves;
      -- Z1-10 (D494): A8's 49 FP kinds, the first family that reads and writes MXCSR.
      let evexLane := "\n## Implemented at EVEX, refereed by a processor (class A, Z1-4 to Z1-10, D485, D487, D488, D489, D490, D492, D493 and D494)\n\n\
Each mnemonic below is a VEX.256 row of the model that it also computes at EVEX (at the EVEX lengths the SDM defines for \
it) and registers 0-31, unmasked, with bits 511:VL zeroed. In families A1 to A5 each 128-bit lane is the VEX.256 row's \
own function (lane reuse). The first 56 are family A1 (`vbinApply`; \
set AV, hwprobe/mk_evexa_rows.py; D485), the next 13 family A2, the shifts (`vshiftApply`, `vshiftvApply`, \
`vshiftdqApply`; one xmm or m128 count, bits 63:0, for every lane; set AW, hwprobe/mk_evexs_rows.py; D487), then 3 of \
family A3, the moves (D483's move arms at `EvexMovKind` `ups`, `aps` and `ntdq`, the identity on each lane; `aps` and \
`ntdq` aligned at their length, `ntdq` a store only; set AX, hwprobe/mk_evexmova_rows.py; D488), then 6 of family A4, \
the broadcasts (`bcast sz` on every lane, from an xmm register, from memory or, EVEX-only, from a GPR; set AY, \
hwprobe/mk_evexbc_rows.py; D489), then 13 of family A5, the in-lane imm shuffles, dups, abs and clmul (`vshufApply`, \
`vabsApply`, `vshufpApply`, `valignrApply`, `pclmulApply` and VMOVDDUP's lane, one imm8 for every lane except VSHUFPD's \
imm8[2i+1:2i]; set AZ, hwprobe/mk_evexsh_rows.py; D490), then 4 of family A6, the cross-lane permutes, which are NOT \
lane reuse (`vpermqApply` on each 256-bit half for VPERMQ and VPERMPD by imm8; one new fold, `vpermvAux`, for the \
variable VPERMD, VPERMPS, VPERMQ and VPERMPD; EVEX.256 and EVEX.512 only; set BA, hwprobe/mk_evexperm_rows.py; D492), \
then 12 of family A7, the widening moves, NOT lane reuse either (all 12 VPMOVSX/VPMOVZX kinds at every length on one new \
fold, `vpmovxAux512`, the source's elements in order; set BB, hwprobe/mk_evexpmovx_rows.py; D493), \
then 49 of family A8, FP arithmetic, the 36 packed FMA3 kinds and the 7 packed conversions, the first family that \
reads MXCSR.RC and writes its sticky flags (the OR over every lane; `vparithAll` and `fmaAll` per lane, `cvtpkAll` per \
unit, the widening and narrowing conversions on one new fold, `cvtpkEvex`; set BC, \
hwprobe/mk_evexfp_rows.py; D494), then the four packed minima and maxima, by the VEX rows' lane on every element (set CF, \
hwprobe/mk_evexmm_rows.py; Z2-10, D586), then VPMAXUD, by lane reuse as family A1 (set CM, hwprobe/mk_evexmd_rows.py; D595), \
and last the packed divisions, as family A8 (set CO, hwprobe/mk_evexsd_rows.py; D597). \
Refereed by silicon alone; x86isa refuses every EVEX encoding (D485 P1, D487 P1, D488 P1, D489 P1, D490 P1, D492 P1, D493 P1, D494 P1). Their AVX-512 instances are credited on the \
census's EVEX line, never in the figures above.\n\n\
EVEX lane: " ++ String.intercalate " " ((evexLaneTable ++ evexMinMaxTable).map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z3-C4 (D522): the EVEX.128 table as ONE line, after the lane line and for the same reason; a CONTRACT with
      -- demand_census.evex128_line.
      let evex128 := "\n## Implemented at EVEX.128, refereed by a processor (class C's family C4, Z3-C4, D522)\n\n\
Each mnemonic below is a VEX.128-only row of the model (a `siliconTable` row with no VEX.256 row) that it also computes \
at EVEX.128, registers 0-31, unmasked, with bits 511:128 zeroed: seven `EvexOp` arms, each its VEX.128 twin's meaning \
(`movg`, `movgld`, `movgst`, `loadq`, `storeq`, `extr`, `insr`), and at registers 0-15 each IS its twin (`X86.C4.*_lo`, \
by `rfl`). None has a 256- or 512-bit form. Refereed by silicon alone (set BD, hwprobe/mk_evexc4_rows.py, whose probe \
reads RAX and R9 beside the vector registers); x86isa refuses every EVEX encoding (D522 P1). Their AVX-512 instances \
are credited on the census's EVEX line, never in the figures above; their legacy and VEX.128 instances stay on the \
silicon line.\n\n\
EVEX 128: " ++ String.intercalate " " (evex128Table.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z4-B (D556 §6): the broadcast table as ONE line, after the EVEX.128 line and for the same reason; a CONTRACT with
      -- demand_census.evex_bcst_line.
      let evexBcst := "\n## Implemented with an embedded broadcast `{1toN}`, refereed by a processor (Z4-B, D556)\n\n\
Each mnemonic below is computed by the model at EVEX unbroadcast (an EVEX `siliconTable` row or an `evexLaneTable` row) \
and also with EVEX.b set on its memory source, the `{1toN}` spelling, at EVEX.128/256/512, registers 0-31, unmasked: \
`Op.evexb`, which replicates the element at the address (the row's broadcast width, D555's table) over a memory view and \
runs the unbroadcast form's own arm unchanged. Refereed by silicon alone, on both vendors (set BR, \
hwprobe/mk_evexbcst_rows.py, 400 rows derived twice; the last, VPMAXUD, set CM, hwprobe/mk_evexmd_rows.py, D595); x86isa refuses every EVEX encoding (D481 §1). Their unmasked \
`{1toN}` instances are credited on the census's EVEX line under the same key as their unbroadcast form, never in the \
figures above. Under a write mask, merge or zero, the same mnemonics are computed by `Op.evexkm` (Z2-12, D589; set CH, \
hwprobe/mk_evexkm_rows.py, and set CM) and credited under the same key.\n\n\
EVEX bcst: " ++ String.intercalate " " (evexBcstTable.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z4-R (D557 §7): the embedded-rounding table as ONE line, after the broadcast line; a CONTRACT with
      -- demand_census.evex_rnd_line.
      let evexRnd := "\n## Implemented with embedded rounding `{er}`, refereed by a processor (Z4-R, D557)\n\n\
Each mnemonic below is computed by the model at EVEX unbroadcast (an `evexLaneTable` row of family A8, or D597's four) and also with \
EVEX.b set on its register form, the `{er}` spelling, at EVEX.512, registers 0-31, unmasked: `Op.evexr`, which runs the \
unbroadcast form's own arm under the instruction's rounding control with every exception suppressed (an MXCSR view, \
then MXCSR restored: no flag written). Refereed by silicon alone (set BS, hwprobe/mk_evexer_rows.py, 480 rows over the \
four rounding controls, MXCSR read after; the last four set CO, hwprobe/mk_evexsd_rows.py, D597); x86isa refuses every EVEX encoding (D481 §1). Their unmasked `{er}` instances \
are credited on the census's EVEX line under the same key as their unbroadcast form, never in the figures above; a \
masked `{er}` is computed by `Op.evexkm`, no flag written whatever the mask selects, and credited the same way (Z2-12, D589; sets CH and CO); \
`{sae}` alone has its own line below.\n\n\
EVEX er: " ++ String.intercalate " " (evexRndTable.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z2-8 (D584): the `{sae}` table as ONE line, after the rounding line; a CONTRACT with demand_census.evex_sae_line.
      let evexSae := "\n## Implemented with `{sae}` alone, refereed by a processor (Z2-8, D584; Z2-10, D586; D596)\n\n\
Each mnemonic below is computed by the model at EVEX and also with EVEX.b set on its register form with no rounding control, \
the `{sae}` spelling, at EVEX.512, registers 0-31, unmasked: `Op.evexs`, which runs the plain form's own arm with every \
exception suppressed (an MXCSR view that keeps MXCSR.RC, then MXCSR restored: no flag written). Refereed by silicon alone, on \
both vendors (sets CD, CF and CN, hwprobe/mk_evexsae_rows.py, mk_evexmm_rows.py and mk_evexrs_rows.py, MXCSR read after); x86isa refuses every EVEX encoding (D481 §1). Their \
unmasked `{sae}` instances are credited on the census's EVEX line under the same key as their plain form, never in the figures \
above, and so are their masked ones, computed by `Op.evexkm` (Z2-12, D589; sets CH and CN); `{sae}` on any other mnemonic stays out of scope.\n\n\
EVEX sae: " ++ String.intercalate " " (evexSaeTable.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z2-1 (D567 §7): the opmask moves as ONE line, after the rounding line; a CONTRACT with demand_census.kmov_line.
      let kmov := "\n## Opmask moves, logic and flags, refereed by a processor (Z2-1, D567; Z2-2, D569)\n\n\
Each mnemonic below is computed by the model on the opmask registers: `Op.kop`, stepped by `stepKOp`. The list is the \
mnemonics compiled code in the demand corpus uses; the model steps, and silicon reads, every width the SDM defines, all four of \
`kxor` among them. The moves \
(`kmov`, between k registers, GPRs and memory): a k destination takes the source's low bits zero-extended to 64; a GPR \
destination is written at 32 bits, or 64 for `kmovq`; a store writes the operand's width. The logic and flags (`kand`, \
`kandn`, `kor`, `kxor`, `kxnor`, `kadd`, `knot`, `kshiftl`, `kshiftr`, `kunpck`, `kortest`, `ktest`): the result on the width's \
low bits and 0 above them, a shift 0 at a count at or past the width, and `kortest`/`ktest` writing ZF and CF and \
clearing OF, SF, AF and PF. Refereed by silicon alone, on an Intel and an AMD part (set BU, hwprobe/mk_kmask_rows.py, 60 \
rows; set BV, hwprobe/mk_klogic_rows.py, 237 rows over every width the SDM defines; each derived twice, all eight k \
registers read back); x86isa implements none of its K entries (D566 §2). Their instances are credited on the census's \
EVEX line under their own mnemonic, an opmask instruction having no register-file form, never in the figures above; a \
masked vector form stays out of scope.\n\n\
Opmask: " ++ String.intercalate " " (kmovTable.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z2-4a (D573 §9): the results into a mask as ONE line, after the opmask line; a CONTRACT with
      -- demand_census.kcmp_line.
      let kcmp := "\n## Results into a mask, refereed by a processor (Z2-4a, D573)\n\n\
Each mnemonic below is computed by the model with a k register as its destination: `Op.kcmp`, stepped by `stepKCmp`. \
Bit j of the destination is the instruction's predicate on element j of its sources (`vpcmp[u]` with an imm8 predicate, \
signed or unsigned; the named `vpcmpeq` and `vpcmpgt`; `vptestm` and `vptestnm`) or the top bit of element j \
(`vpmov*2m`), ANDed with bit j of the write mask (all ones without one), for j below len/w; every bit at and above is 0. \
The floating-point compares (`vcmp*pd` and `vcmp*ps`, all 32 predicates; Z2-9, D585) write the same bits, and MXCSR's flags \
over every element; with `{sae}` they write no flag; under a write mask the model halts. \
`vpshufbitqmb` gathers bits by byte indices, one result bit a byte, and `vfpclasspd`/`vfpclassps` test each element for the classes an \
imm8 names (Z2-11, D588); neither touches MXCSR's flags. \
Refereed by silicon alone (sets BX, CE and CG, hwprobe/mk_kcmp_rows.py, mk_evexkf_rows.py and mk_evexkc_rows.py: a row for every mnemonic \
below, memory rows among them, all eight k registers read back); x86isa refuses every EVEX encoding (D481 §1). An integer \
compare or test of doublewords or quadwords is computed with an embedded broadcast too, `{1toN}` on its memory source, under a \
write mask or none (`Op.kbcst`, stepped by `stepKBcst`; Z2-13, D592; set CJ, hwprobe/mk_evexkb_rows.py, every one of those \
mnemonics). All of these instances are credited on the census's EVEX line under `evex:<m>`, never in the figures above; a \
broadcast floating-point compare or class test and a write-masked floating-point compare stay out of scope.\n\n\
Opmask result: " ++ String.intercalate " " ((kcmpTable ++ kfcmpTable ++ kbitTable).map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z2-5a (D574 §8): the selects as ONE line, after the results into a mask; a CONTRACT with
      -- demand_census.ksel_line.
      let ksel := "\n## A blend selected by a mask, and a mask into a vector, refereed by a processor (Z2-5a, D574)\n\n\
Each mnemonic below is computed by the model as `Op.ksel`, stepped by `stepKSel`, writing a vector register (bits 511:len \
zero). A blend (`vpblendm{b,w,d,q}`, `vblendmp{s,d}`) takes element j from its second source where bit j of the write \
mask is set (every element without one), and otherwise from its first source, or zero under `{z}`; `vpmovm2*` writes \
element j all ones where bit j of its source k is set, and `vpbroadcastm*` the source's low 16 or 8 bits, zero-extended, \
into every element. A compression (`vpcompress{d,q}`, `vcompressp{s,d}` with a register destination; Z2-13, D593) packs the \
elements its write mask selects to the bottom, in order, and above them keeps its destination's own, or zero under `{z}`. \
Refereed by silicon alone (set BY, hwprobe/mk_ksel_rows.py, and for the compressions set CK, hwprobe/mk_evexcp_rows.py: rows \
for every mnemonic below, merge-masked, zero-masked and unmasked rows among them, all eight k registers read back); x86isa \
refuses every EVEX encoding (D481 §1). A doubleword or quadword blend is computed with an embedded broadcast too (`Op.kbcst`, \
Z2-13, D592; set CJ, hwprobe/mk_evexkb_rows.py). Their masked instances, a broadcast blend's and the mask-into-vector ones are \
credited on the census's EVEX line under `evex:<m>`, never in the figures above; a compression to memory stays out of scope.\n\n\
Opmask select: " ++ String.intercalate " " (kselTable.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      -- ⭐ Z2-7 (D581 §6): the gathers and scatters as ONE line, after the selects; a CONTRACT with demand_census.vsib_line.
      let vsib := "\n## Gathers and scatters under an opmask, refereed by a processor (Z2-7, D581)\n\n\
Each mnemonic below is computed by the model at EVEX.128, .256 and .512 as `Op.evexk` over `EvexOp.gather` or \
`EvexOp.scatter`. Each element the opmask selects has an address of its own: the base, plus the sign-extended index \
element times the scale, plus the displacement. A gather loads the selected elements, keeps the others and zeroes its \
destination above them; a scatter stores the selected elements from the lowest up, so the higher of two that overlap \
remains. Either leaves its whole opmask register at zero. The model halts (#UD) without an opmask, under `{z}`, and on a \
gather onto its own index. Refereed by silicon alone (set CC, hwprobe/mk_evexvs_rows.py: rows for every mnemonic below at \
every length, all eight k registers read back, and rows whose page fault is repaired and the instruction restarted); \
x86isa refuses every EVEX encoding (D481 §1). Their instances are credited on the census's EVEX line under `evex:<m>`, \
never in the figures above; the VEX gathers keep their own rows.\n\n\
Gathers and scatters: " ++ String.intercalate " " (vsibTable.map (fun r => "`" ++ r.mnemonic ++ "`")) ++ "\n"
      IO.FS.writeFile out (hdr ++ renderTable tableP0 ++ trust ++ mmxMain ++ renderTable mmxTable ++ silicon ++ renderTable siliconTable
        ++ mmxTwin ++ renderTable mmxTwinTable ++ mmxSil ++ renderTable mmxSilTable ++ bound ++ renderTable boundTable
        ++ vex ++ renderTable (vexTable.map (·.row)) ++ lock ++ evexLane ++ evex128 ++ evexBcst ++ evexRnd ++ evexSae ++ kmov ++ kcmp ++ ksel ++ vsib)
      IO.println s!"wrote coverage table ({tableP0.length} rows) → {out}"
      return 0
  -- ⭐⭐ P2 BATCH 12 (D105): THE RUN-INDEX CERTIFICATE.  `Tests/Coverage.lean`'s
  -- `vectorCoverage` used to prove its facts by SEARCHING: a dedup of the 854
  -- vector mnemonics (quadratic in the DISTINCT count, which is why collapsing
  -- duplicates first bought 8%) and two inclusion sweeps over the table.  2 250
  -- ms of kernel time against a 2 320 ms ceiling, crossed by any batch.
  --
  -- The kernel is asked to CHECK A CERTIFICATE instead: for each RUN of equal
  -- mnemonics in the vector table, the INDEX of the coverage-table row that run
  -- exercises.  Emitted here and gated byte-for-byte in CI exactly as the
  -- coverage table is.  ⛔ It is worth NOTHING on its own — the theorem that
  -- gives it meaning compares the mnemonics it names against the table's own,
  -- so a lying certificate fails in the KERNEL, not here.  990 ms, same facts.
  | ["runs", out] =>
      let mns := vectors.map Vec.mnemonic
      let tm := tableP0.map Row.mnemonic
      -- The runs, in the vector table's own order; adjacent equal mnemonics
      -- collapse to one entry, exactly as `X86.Tests.mnemonicRuns` does.
      let runs := mns.foldl
        (fun acc m => if acc.getLast? == some m then acc else acc ++ [m]) []
      let idx := runs.map (fun m => tm.idxOf m)
      -- sixteen to a line: a generated file a human can still read in a diff.
      let chunk : Nat → List Nat → List (List Nat) := fun n xs =>
        let rec go (xs : List Nat) (fuel : Nat) : List (List Nat) :=
          match fuel, xs with
          | 0, _ => []
          | _, [] => []
          | Nat.succ f, xs => xs.take n :: go (xs.drop n) f
        go xs (xs.length + 1)
      let rows := (chunk 16 idx).map (fun ch =>
        String.intercalate ", " (ch.map toString))
      let hdr := String.intercalate "\n"
        [ "-- GENERATED by `lake exe x86lean-diff runs`. Do not edit by hand."
        , "-- ⛔ A STALE FILE HERE BREAKS `Tests/Coverage.lean` AND NOTHING ELSE:"
        , "-- this executable imports `Tests.Vectors` and never `Tests.Coverage`,"
        , "-- so it can always be rebuilt to regenerate the file it invalidated."
        , "--     lake exe x86lean-diff runs Tests/VectorRuns.lean"
        , ""
        , "namespace X86.Tests"
        , ""
        , "/-- The coverage-table row index of each RUN of equal mnemonics in the"
        , "differential vector table, in the vector table's own order.  A"
        , "CERTIFICATE, not a claim: `X86.Tests.vectorCoverage` checks it against"
        , "both tables and every coverage fact published about the vectors is read"
        , "off that check.  " ++ toString runs.length ++ " runs over " ++
          toString vectors.length ++ " vectors and " ++ toString tm.length ++ " rows. -/"
        , "def vectorRunIdx : List Nat :="
        , "  [" ++ String.intercalate ",\n   " rows ++ "]"
        , ""
        , "end X86.Tests"
        , "" ]
      IO.FS.writeFile out hdr
      IO.println s!"wrote run-index ({runs.length} runs over {vectors.length} vectors) → {out}"
      return 0
  | ["stats"] =>
      let n := 8
      IO.println s!"vectors={vectors.length} mnemonics={(vectors.map Vec.mnemonic).eraseDups.length} \
vex-vectors={vexVectors.length} vex-mnemonics={(vexVectors.map Vec.mnemonic).eraseDups.length} \
vex256-vectors={vex256Vectors.length} vexmem-vectors={vexMemVectors.length} vexmov-vectors={vexMovVectors.length} \
pre-states={(preStates 1 n).length} cases={caseCount n}"
      return 0
  | _ =>
      IO.eprintln "usage: x86lean-diff (emit <out> | emit-asm <out> | expected-lengths <out> | \
compare <a> <b> | selftest [<arm-substring>] | coverage <out> | runs <out> | stats | emit-acl2 <out>)"
      return 2
