import X86
import Tests.Vectors
/-! The sweep of the `undefined` column, cut from Main.lean by a script, word for word. -/
open X86 X86.Tests
namespace Und
def preStateSeed : UInt64 := 0x9E3779B97F4A7C15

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

def countOf (i : Instr) (s : Cpu) : Option (Nat × Nat) :=
  let c (a : ShiftAmt) : BitVec 8 := match a with | .imm8 v => v | .cl => (s.regs.get .rcx).setWidth 8
  match i.op with
  | .shift _ sz _ a | .dshift _ sz _ _ a => some (Flags.shiftCount sz (c a), sz.bits)
  | .rot _ sz _ a => some (Flags.rotMasked sz (c a), sz.bits)
  | _ => none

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

def drawnTokens (stepFn : Instr → Cpu → Cpu) (i : Instr) (s : Cpu) : Option (List String) :=
  let a := stepFn i { s with oracle := zeroOracle }
  let b := stepFn i { s with oracle := onesOracle }
  if a.stopped then none else
  some ((flagFields.filterMap fun r => if r.get a.flags == r.get b.flags then none else some r.name.toUpper)
    ++ (if GPR.all.any fun r => a.regs.get r != b.regs.get r then ["DEST"] else []))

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

def stepDrawsOfAtOne (i : Instr) (s : Cpu) : Cpu :=
  let t := step i s
  match countOf i s with
  | some (1, _) => if t.stopped then t else let (b, t) := t.undefBit; { t with flags := { t.flags with of := b } }
  | _ => t
end Und
