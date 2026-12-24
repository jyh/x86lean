import FuzzCopies
import Std
import Pins.Tests_AlignProbeTheorems
import Pins.Tests_Anchors
import Pins.Tests_AnchorsAes
import Pins.Tests_AnchorsAesY
import Pins.Tests_AnchorsBitstr
import Pins.Tests_AnchorsBmi
import Pins.Tests_AnchorsBound
import Pins.Tests_AnchorsCmp
import Pins.Tests_AnchorsCvt
import Pins.Tests_AnchorsEvexA
import Pins.Tests_AnchorsEvexAlign
import Pins.Tests_AnchorsEvexB
import Pins.Tests_AnchorsEvexBcast
import Pins.Tests_AnchorsEvexBcst
import Pins.Tests_AnchorsEvexBlk
import Pins.Tests_AnchorsEvexBound
import Pins.Tests_AnchorsEvexC4
import Pins.Tests_AnchorsEvexCd
import Pins.Tests_AnchorsEvexDown
import Pins.Tests_AnchorsEvexEr
import Pins.Tests_AnchorsEvexFk
import Pins.Tests_AnchorsEvexFma
import Pins.Tests_AnchorsEvexFp
import Pins.Tests_AnchorsEvexGather
import Pins.Tests_AnchorsEvexGf
import Pins.Tests_AnchorsEvexKb
import Pins.Tests_AnchorsEvexKc
import Pins.Tests_AnchorsEvexKd
import Pins.Tests_AnchorsEvexKf
import Pins.Tests_AnchorsEvexKm
import Pins.Tests_AnchorsEvexMd
import Pins.Tests_AnchorsEvexMm
import Pins.Tests_AnchorsEvexMov
import Pins.Tests_AnchorsEvexMovA
import Pins.Tests_AnchorsEvexMovB
import Pins.Tests_AnchorsEvexPerm
import Pins.Tests_AnchorsEvexPerm2
import Pins.Tests_AnchorsEvexPmovx
import Pins.Tests_AnchorsEvexQmul
import Pins.Tests_AnchorsEvexRnd
import Pins.Tests_AnchorsEvexRs
import Pins.Tests_AnchorsEvexSae
import Pins.Tests_AnchorsEvexScatter
import Pins.Tests_AnchorsEvexSd
import Pins.Tests_AnchorsEvexShift
import Pins.Tests_AnchorsEvexShrot
import Pins.Tests_AnchorsEvexShuf
import Pins.Tests_AnchorsEvexTernlog
import Pins.Tests_AnchorsEvexVbmi2
import Pins.Tests_AnchorsEvexVnni
import Pins.Tests_AnchorsFma
import Pins.Tests_AnchorsGather
import Pins.Tests_AnchorsKcmp
import Pins.Tests_AnchorsKlogic
import Pins.Tests_AnchorsKmask
import Pins.Tests_AnchorsKmov
import Pins.Tests_AnchorsKsel
import Pins.Tests_AnchorsKstore
import Pins.Tests_AnchorsMmxMov
import Pins.Tests_AnchorsMmxSil
import Pins.Tests_AnchorsMmxSilB
import Pins.Tests_AnchorsMmxSilC
import Pins.Tests_AnchorsMmxSilD
import Pins.Tests_AnchorsMmxSilE
import Pins.Tests_AnchorsMmxSilF
import Pins.Tests_AnchorsMovmsk
import Pins.Tests_AnchorsMxcsr
import Pins.Tests_AnchorsPcmp
import Pins.Tests_AnchorsResFp
import Pins.Tests_AnchorsResid
import Pins.Tests_AnchorsSha
import Pins.Tests_AnchorsShuf
import Pins.Tests_AnchorsShufM
import Pins.Tests_AnchorsShufN
import Pins.Tests_AnchorsSimd
import Pins.Tests_AnchorsSimdB
import Pins.Tests_AnchorsSimdD
import Pins.Tests_AnchorsSimdE
import Pins.Tests_AnchorsSimdF
import Pins.Tests_AnchorsStops
import Pins.Tests_AnchorsTail
import Pins.Tests_AnchorsVex
import Pins.Tests_AnchorsVexFp
import Pins.Tests_AnchorsVexSil
import Pins.Tests_AnchorsVexSilAA
import Pins.Tests_AnchorsVexSilAB
import Pins.Tests_AnchorsVexSilAC
import Pins.Tests_AnchorsVexSilB
import Pins.Tests_AnchorsVexSilBM
import Pins.Tests_AnchorsVexSilC
import Pins.Tests_AnchorsVexSilD
import Pins.Tests_AnchorsVexSilE
import Pins.Tests_AnchorsVexSilF
import Pins.Tests_AnchorsVexSilG
import Pins.Tests_AnchorsVexSilH
import Pins.Tests_AnchorsVexSilI
import Pins.Tests_AnchorsVexSilJ
import Pins.Tests_AnchorsVexSilK
import Pins.Tests_AnchorsVexSilL
import Pins.Tests_AnchorsVexSilM
import Pins.Tests_AnchorsVexSilN
import Pins.Tests_AnchorsVexSilO
import Pins.Tests_AnchorsVexSilP
import Pins.Tests_AnchorsVexSilQ
import Pins.Tests_AnchorsVexSilR
import Pins.Tests_AnchorsVexSilS
import Pins.Tests_AnchorsVexSilT
import Pins.Tests_AnchorsVexSilU
import Pins.Tests_AnchorsVexSilV
import Pins.Tests_AnchorsVexSilW
import Pins.Tests_AnchorsVexSilX
import Pins.Tests_AnchorsVexSilY
import Pins.Tests_AnchorsVexSilZ
import Pins.Tests_Coverage
import Pins.Tests_CoverageMmx
import Pins.Tests_CoverageVex
import Pins.Tests_CoverageVex256
import Pins.Tests_CoverageVexMem
import Pins.Tests_CoverageVexMov
import Pins.Tests_EvexFpFrame
import Pins.Tests_FlagsKept
import Pins.Tests_Logic
import Pins.Tests_LogicKit
import Pins.Tests_LogicLoop
import Pins.Tests_LogicMemRel
import Pins.Tests_LogicRead
import Pins.Tests_Nonvacuity
import Pins.Tests_Numbers
import Pins.Tests_NumbersInst
import Pins.Tests_Program
import Pins.Tests_TheoremsUsed
import Pins.Tests_VectorRuns
import Pins.Tests_Vectors
import Moved.Drive
open X86 X86.Tests Moved
/-! Row 472 (D725): the moved models filed as "the same function", driven over the instructions of every vector and every pin (A) and their neighbours (B). -/
unsafe def pins : Array Pin := #[]
  ++ T_Tests_AlignProbeTheorems ()
  ++ T_Tests_Anchors ()
  ++ T_Tests_AnchorsAes ()
  ++ T_Tests_AnchorsAesY ()
  ++ T_Tests_AnchorsBitstr ()
  ++ T_Tests_AnchorsBmi ()
  ++ T_Tests_AnchorsBound ()
  ++ T_Tests_AnchorsCmp ()
  ++ T_Tests_AnchorsCvt ()
  ++ T_Tests_AnchorsEvexA ()
  ++ T_Tests_AnchorsEvexAlign ()
  ++ T_Tests_AnchorsEvexB ()
  ++ T_Tests_AnchorsEvexBcast ()
  ++ T_Tests_AnchorsEvexBcst ()
  ++ T_Tests_AnchorsEvexBlk ()
  ++ T_Tests_AnchorsEvexBound ()
  ++ T_Tests_AnchorsEvexC4 ()
  ++ T_Tests_AnchorsEvexCd ()
  ++ T_Tests_AnchorsEvexDown ()
  ++ T_Tests_AnchorsEvexEr ()
  ++ T_Tests_AnchorsEvexFk ()
  ++ T_Tests_AnchorsEvexFma ()
  ++ T_Tests_AnchorsEvexFp ()
  ++ T_Tests_AnchorsEvexGather ()
  ++ T_Tests_AnchorsEvexGf ()
  ++ T_Tests_AnchorsEvexKb ()
  ++ T_Tests_AnchorsEvexKc ()
  ++ T_Tests_AnchorsEvexKd ()
  ++ T_Tests_AnchorsEvexKf ()
  ++ T_Tests_AnchorsEvexKm ()
  ++ T_Tests_AnchorsEvexMd ()
  ++ T_Tests_AnchorsEvexMm ()
  ++ T_Tests_AnchorsEvexMov ()
  ++ T_Tests_AnchorsEvexMovA ()
  ++ T_Tests_AnchorsEvexMovB ()
  ++ T_Tests_AnchorsEvexPerm ()
  ++ T_Tests_AnchorsEvexPerm2 ()
  ++ T_Tests_AnchorsEvexPmovx ()
  ++ T_Tests_AnchorsEvexQmul ()
  ++ T_Tests_AnchorsEvexRnd ()
  ++ T_Tests_AnchorsEvexRs ()
  ++ T_Tests_AnchorsEvexSae ()
  ++ T_Tests_AnchorsEvexScatter ()
  ++ T_Tests_AnchorsEvexSd ()
  ++ T_Tests_AnchorsEvexShift ()
  ++ T_Tests_AnchorsEvexShrot ()
  ++ T_Tests_AnchorsEvexShuf ()
  ++ T_Tests_AnchorsEvexTernlog ()
  ++ T_Tests_AnchorsEvexVbmi2 ()
  ++ T_Tests_AnchorsEvexVnni ()
  ++ T_Tests_AnchorsFma ()
  ++ T_Tests_AnchorsGather ()
  ++ T_Tests_AnchorsKcmp ()
  ++ T_Tests_AnchorsKlogic ()
  ++ T_Tests_AnchorsKmask ()
  ++ T_Tests_AnchorsKmov ()
  ++ T_Tests_AnchorsKsel ()
  ++ T_Tests_AnchorsKstore ()
  ++ T_Tests_AnchorsMmxMov ()
  ++ T_Tests_AnchorsMmxSil ()
  ++ T_Tests_AnchorsMmxSilB ()
  ++ T_Tests_AnchorsMmxSilC ()
  ++ T_Tests_AnchorsMmxSilD ()
  ++ T_Tests_AnchorsMmxSilE ()
  ++ T_Tests_AnchorsMmxSilF ()
  ++ T_Tests_AnchorsMovmsk ()
  ++ T_Tests_AnchorsMxcsr ()
  ++ T_Tests_AnchorsPcmp ()
  ++ T_Tests_AnchorsResFp ()
  ++ T_Tests_AnchorsResid ()
  ++ T_Tests_AnchorsSha ()
  ++ T_Tests_AnchorsShuf ()
  ++ T_Tests_AnchorsShufM ()
  ++ T_Tests_AnchorsShufN ()
  ++ T_Tests_AnchorsSimd ()
  ++ T_Tests_AnchorsSimdB ()
  ++ T_Tests_AnchorsSimdD ()
  ++ T_Tests_AnchorsSimdE ()
  ++ T_Tests_AnchorsSimdF ()
  ++ T_Tests_AnchorsStops ()
  ++ T_Tests_AnchorsTail ()
  ++ T_Tests_AnchorsVex ()
  ++ T_Tests_AnchorsVexFp ()
  ++ T_Tests_AnchorsVexSil ()
  ++ T_Tests_AnchorsVexSilAA ()
  ++ T_Tests_AnchorsVexSilAB ()
  ++ T_Tests_AnchorsVexSilAC ()
  ++ T_Tests_AnchorsVexSilB ()
  ++ T_Tests_AnchorsVexSilBM ()
  ++ T_Tests_AnchorsVexSilC ()
  ++ T_Tests_AnchorsVexSilD ()
  ++ T_Tests_AnchorsVexSilE ()
  ++ T_Tests_AnchorsVexSilF ()
  ++ T_Tests_AnchorsVexSilG ()
  ++ T_Tests_AnchorsVexSilH ()
  ++ T_Tests_AnchorsVexSilI ()
  ++ T_Tests_AnchorsVexSilJ ()
  ++ T_Tests_AnchorsVexSilK ()
  ++ T_Tests_AnchorsVexSilL ()
  ++ T_Tests_AnchorsVexSilM ()
  ++ T_Tests_AnchorsVexSilN ()
  ++ T_Tests_AnchorsVexSilO ()
  ++ T_Tests_AnchorsVexSilP ()
  ++ T_Tests_AnchorsVexSilQ ()
  ++ T_Tests_AnchorsVexSilR ()
  ++ T_Tests_AnchorsVexSilS ()
  ++ T_Tests_AnchorsVexSilT ()
  ++ T_Tests_AnchorsVexSilU ()
  ++ T_Tests_AnchorsVexSilV ()
  ++ T_Tests_AnchorsVexSilW ()
  ++ T_Tests_AnchorsVexSilX ()
  ++ T_Tests_AnchorsVexSilY ()
  ++ T_Tests_AnchorsVexSilZ ()
  ++ T_Tests_Coverage ()
  ++ T_Tests_CoverageMmx ()
  ++ T_Tests_CoverageVex ()
  ++ T_Tests_CoverageVex256 ()
  ++ T_Tests_CoverageVexMem ()
  ++ T_Tests_CoverageVexMov ()
  ++ T_Tests_EvexFpFrame ()
  ++ T_Tests_FlagsKept ()
  ++ T_Tests_Logic ()
  ++ T_Tests_LogicKit ()
  ++ T_Tests_LogicLoop ()
  ++ T_Tests_LogicMemRel ()
  ++ T_Tests_LogicRead ()
  ++ T_Tests_Nonvacuity ()
  ++ T_Tests_Numbers ()
  ++ T_Tests_NumbersInst ()
  ++ T_Tests_Program ()
  ++ T_Tests_TheoremsUsed ()
  ++ T_Tests_VectorRuns ()
  ++ T_Tests_Vectors ()

structure Item where
  key : String
  instr : Instr
  states : Array Cpu
  origin : String
  deriving Inhabited

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--sites"] then
    for r in Mv.siteRows do IO.println s!"SITE\t{r}"
    return 0
  let [want, atf, k, n, sa, sb, seed, pop, first, skip] := args | IO.eprintln "WANT AT-FILE K N STATES-A STATES-B SEED A|B|C|AN|BN|CN FIRST SKIP(e:idx,..)"; return 2
  -- row 491: with an N nothing is moved; it counts for each wanted number the runs that read it, and those in which it would have answered otherwise
  let (notes, pop) := match pop with | "AN" => (true, "A") | "BN" => (true, "B") | "CN" => (true, "C") | p => (false, p)
  let t0 ← IO.monoMsNow
  let wants := (← IO.FS.lines want).filterMap (·.trimAscii.toString.toNat?)
  let skips := (skip.splitToList (· == ',')).filterMap fun t => match t.splitToList (· == ':') with | [a, b] => some (a.toNat!, b.toNat!) | _ => none
  let (k, n, sa, sb, first) := (k.toNat!, n.toNat!, sa.toNat!, sb.toNat!, first.toNat!)
  let seed := mix seed.toNat!.toUInt64
  cur.set 0
  -- A: the vectors, then what the pins give to `step`
  let mut at' : Std.HashMap String Nat := {}
  let mut items : Array Item := #[]
  for v in allVectors do
    let ss := (statesFor v 0x9E3779B97F4A7C15 8).toArray
    items := items.push ⟨toString (repr v.instr), v.instr, #[ss[0]!, ss[ss.size / 2]!, ss[ss.size - 1]!], v.id⟩
  hearing.set true
  let mut bad := 0
  let ps := pins
  for (m, f) in ps do
    let c := (← heardAll.get).size
    unless ← IO.lazyPure f do bad := bad + 1; IO.println s!"PIN-FALSE\t{m}"
    let h ← heardAll.get
    for j in [c:h.size] do
      let (a, b) := h[j]!
      let i : Instr := unsafeCast a
      items := items.push ⟨toString (repr i), i, #[(unsafeCast b : Cpu)], m⟩
    heardAll.set #[]
  hearing.set false
  let calls := items.size
  let mut A : Array Item := #[]
  for x in items do
    match at'[x.key]? with
    | some j => if A[j]!.states.size < 6 then A := A.modify j fun y => { y with states := y.states ++ x.states }
    | none => at' := at'.insert x.key A.size; A := A.push x
  items := #[]
  let mut P := A
  if pop == "B" then
    P := #[]
    for x in A do
      for y in Vary.vary (mix (seed + hash x.key)) x.instr do
        let key := toString (repr y)
        unless at'.contains key do
          at' := at'.insert key 0
          P := P.push ⟨key, y, #[x.states[0]!], s!"near {x.origin}"⟩
  -- row 487: the constructors that no instruction of A names; C is one instruction for each, and the neighbours of those, twice over
  let mut named : Std.HashMap String Nat := {}
  for x in A do for t in Fuzz.heads x.key do named := named.insert t (named.getD t 0 + 1)
  let every : Array Op := Fuzz.everyOp ++ Fuzz.everyVex.map Op.vex ++ Fuzz.everyEvex.map Op.evex
  let lost := every.filter fun o => (Fuzz.heads (toString (repr o))).any fun t => !named.contains t
  if pop == "K" then
    for (t, c) in named.toList do IO.println s!"HEAD\t{t}\t{c}"
    for o in lost do IO.println s!"LOST\t{((toString (repr o)).replace "\n" " ")}"
    IO.println s!"K\tconstructors {every.size}\tnamed {named.size}\tlost {lost.size}\tA {A.size}"
    return 0
  if pop == "C" then
    P := #[]
    let s0 := (statesFor allVectors[0]! 0x9E3779B97F4A7C15 8).toArray
    let mut front : Array Instr := lost.map fun o => ⟨o, 4⟩
    for _ in [0:3] do
      let mut next : Array Instr := #[]
      for y in front do
        let key := toString (repr y)
        unless at'.contains key do
          at' := at'.insert key 0
          P := P.push ⟨key, y, #[s0[0]!, s0[s0.size / 2]!, s0[s0.size - 1]!], "constructor"⟩
          next := next ++ Vary.vary (mix (seed + hash key)) y
      front := next
  let per := if pop == "B" then sb else sa
  IO.println s!"POP\t{pop}\tpins {ps.size}\tfalse {bad}\tcalls {calls}\tA {A.size}\there {P.size}\tms {(← IO.monoMsNow) - t0}"
  let size := 2 * Mv.siteRows.length + 2
  let h ← IO.FS.Handle.mk atf .write
  let mut found : Array Nat := Array.replicate size 0
  let mut reads : Array Nat := Array.replicate size 0
  let mut others : Array Nat := Array.replicate size 0
  let mut firstAt : Array Nat := Array.replicate size 0
  let mut cases := 0
  let mut differ := 0
  for hi : idx in [first:P.size] do
    unless idx % n == k do continue
    let x := P[idx]!
    let mut stood : Std.HashMap Nat (Nat × Nat × Nat) := {}
    let r0 := mix (seed ^^^ hash x.key)
    for j in [0:per] do
      let s0 := x.states[j % x.states.size]!
      let s := if j < x.states.size then s0 else Fuzz.state s0 (r0 + 100003 * j.toUInt64)
      h.rewind; h.putStrLn s!"0 {idx} {j}            "; h.flush
      let base := Fuzz.run x.instr s
      let (r, rd, w) ← noteWould size fun _ => Mv.F.run x.instr s
      cases := cases + 1
      unless Fuzz.same base r do differ := differ + 1; if differ < 9 then IO.println s!"CONTROL-DIFFERS\t{idx}\t{j}\t{x.key}"
      if notes then
        for e in wants do
          if w[e]?.getD false then others := others.modify e (· + 1)
          if rd[e - (e + 1) % 2]?.getD false then   -- a site has one mark, at its odd number, for both ways of moving it
            if reads[e]! == 0 then firstAt := firstAt.set! e idx
            reads := reads.modify e (· + 1)
        continue
      for e in wants do
        unless w[e]?.getD false do continue
        let (a, b, c) := stood.getD e (0, 0, 0)
        if found[e]! ≥ 2 || b ≥ 60 || skips.contains (e, idx) then stood := stood.insert e (a + 1, b, c); continue
        h.rewind; h.putStrLn s!"{e} {idx} {j}            "; h.flush
        cur.set e
        let t ← IO.lazyPure fun _ => Mv.F.run x.instr s
        let mut hid := 0
        unless Fuzz.same base t do
          let u1 ← IO.lazyPure fun _ => Mv.F.und x.instr s
          match Fuzz.diff (Fuzz.und x.instr s) u1 base t with
          | [] => hid := 1
          | ds =>
            found := found.modify e (· + 1)
            IO.println s!"FOUND\t{e}\t{idx}\t{j}\t{x.origin}\t{", ".intercalate (ds.take 6)}\t{x.key.replace "\n" " "}"
        cur.set 0
        stood := stood.insert e (a + 1, b + 1, c + hid)
    IO.println s!"I\t{idx}\t{per}\t{" ".intercalate (stood.toList.map fun (e, a, b, c) => s!"{e}:{a}:{b}:{c}")}"
    (← IO.getStdout).flush
  if notes then for e in wants do IO.println s!"READ\t{e}\t{reads[e]!}\t{others[e]!}\t{if reads[e]! == 0 then "-" else (P[firstAt[e]!]!.key.replace "\n" " ")}"
  IO.println s!"END\tcases {cases}\tdiffer {differ}\tms {(← IO.monoMsNow) - t0}"
  return if differ == 0 then 0 else 1
