/-
# AxiomGate — the CI axiom ALLOWLIST

Plan v1 §3.6 and TRUSTBASE.md: every declaration outside the `X86Native` tier
may depend on EXACTLY these three axioms and no others (the test tree too, since D625) —

    propext · Classical.choice · Quot.sound

⛔ WHY AN ALLOWLIST AND NOT A DENYLIST, which is the whole reason this program
exists.  The obvious gate is "reject anything that depends on
`Lean.ofReduceBool`".  It does not work: since Lean 4.29 a `native_decide` call
adds a FRESH, PER-COMPUTATION axiom whose NAME is derived from the computation,
so a denylist keyed on `Lean.ofReduceBool` sees nothing and passes.  An
allowlist cannot miss a name it has never heard of.  The red-first drive
(`scripts/axiom_gate_selftest.sh`) proves this on a real `native_decide`
declaration in `X86Native` rather than on a fixture.

USAGE
    x86lean-axioms <Module> [<Module> …]
Scans every constant DECLARED IN those modules (transitively imported modules
are loaded but not scanned) and reports any that depends on an axiom outside the
allowlist.  Exit 0 = clean, 1 = a violation, 2 = a usage or load error.

    x86lean-axioms --expect-violation <Module> [<Module> …]
Inverts the verdict: exit 0 only if a violation IS found.  This is what makes
the gate's own selftest a real test — a gate that has never been seen to FAIL is
not known to be a gate.
-/
import Lean
import X86

open Lean

namespace AxiomGate

/-- The allowlist.  Changing this list is a change to TRUSTBASE.md and must be
argued there, not here. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every constant that the files of the modules in `scan` hold, each with its file (D696). ⛔ Not `env.constants`: where two modules prove one statement under one
name, Lean's import keeps one of the two and says nothing, so an axiom under the other was never read. `moduleData` is what each file holds, before anything is merged. -/
def held (env : Environment) (scan : List Name) : Array (Name × ConstantInfo) := Id.run do
  let mut out : Array (Name × ConstantInfo) := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if scan.contains m then out := out ++ d.constants.map (m, ·)
  return out

/-- Each name that more than one of the loaded files holds, scanned or not, with every constant that stands under it (D706). -/
def twins (env : Environment) : Std.HashMap Name (Array ConstantInfo) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Std.HashMap Name (Array ConstantInfo) := {}
  for d in env.header.moduleData do
    for c in d.constants do
      if seen.contains c.name then out := out.insert c.name #[] else seen := seen.insert c.name
  for d in env.header.moduleData do
    for c in d.constants do
      if let some cs := out[c.name]? then out := out.insert c.name (cs.push c)
  return out

/-- The axioms that the constants `cs` depend on, all of them together, in one walk of everything they reach (D625). Each of `cs` is read as it is given and not
looked up by its name. ⚠️ A constant names what it uses, and a name does not say which of two files was meant: a name in `tw` is followed into each of them (D706), so
a declaration that rests on the clean one of two is reported with the other's axiom. That errs to the red side. -/
def walk (env : Environment) (tw : Std.HashMap Name (Array ConstantInfo)) (cs : Array ConstantInfo) : Array Name := Id.run do
  let uses (c : ConstantInfo) : Array Name := c.type.getUsedConstants
    ++ (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    ++ (match c with | .inductInfo i => i.ctors.toArray | _ => #[])
  let mut todo : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  for c in cs do
    if c matches .axiomInfo _ then axs := axs.push c.name
    todo := todo ++ uses c
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    for c in (tw[n]?).getD (env.constants.find? n).toArray do
      if c matches .axiomInfo _ then axs := axs.push n
      todo := todo ++ uses c
  return axs

/-- The constants declared in `scan`, in one walk of everything they reach: how many there are, and every axiom any of them depends on (D625).

The question a CLEAN line answers is about all of them together, and one walk answers it: no constant of `scan` depends on an axiom that is not in this list. Who depends
on what is asked only when the list holds an axiom that is not allowed (`offenders`: one walk for each constant, minutes over the test modules). The third is the names
under which more than one of the scanned files holds a constant (D696).

⚠️ THE COUNT IS PRINTED BESIDE THE VERDICT (2026-09-17, on the helm's homing of
salt's axiom-audit pair rule).  This gate enumerates the environment and never
looks a declaration up by name, so a name that was never parsed cannot print
"no axioms" here.  But a declaration that is simply ABSENT is not scanned, and
the CLEAN line named only the modules, so an absence read as clean.  The count
is what a reader compares. -/
def reached (env : Environment) (tw : Std.HashMap Name (Array ConstantInfo)) (scan : List Name) : Nat × Array Name × Array Name := Id.run do
  let cs := held env scan
  let mut names : Std.HashSet Name := {}
  let mut twice : Array Name := #[]
  for (_, c) in cs do
    if names.contains c.name then twice := twice.push c.name else names := names.insert c.name
  return (cs.size, walk env tw (cs.map (·.2)), twice)

/-- The offenders, as (constant, its file, disallowed axioms). ⛔ Each constant is walked as its own file holds it, never asked of Lean's `collectAxioms`, which answers by
name (D706): of two that share a name it blamed the clean one too, and named the axiom of one of them for both. -/
def offenders (env : Environment) (tw : Std.HashMap Name (Array ConstantInfo)) (scan : List Name) : Array (Name × Name × Array Name) := Id.run do
  let mut out : Array (Name × Name × Array Name) := #[]
  for (m, c) in held env scan do
    let mut bad := (walk env tw #[(env.constants.find? c.name).getD c]).filter (fun a => !allowed.contains a)
    if bad.isEmpty then bad := (walk env tw #[c]).filter (fun a => !allowed.contains a)
    unless bad.isEmpty do out := out.push (c.name, m, bad)
  return out

end AxiomGate

def main (args : List String) : IO UInt32 := do
  let expectViolation := args.contains "--expect-violation"
  let mods := (args.filter (fun a => !a.startsWith "--")).map String.toName
  if mods.isEmpty then
    IO.eprintln "usage: x86lean-axioms [--expect-violation] <Module> [<Module> …]"
    return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map (fun m => { module := m })).toArray {}
  let tw := AxiomGate.twins env
  let (seen, axs, twice) := AxiomGate.reached env tw mods
  unless twice.isEmpty do
    IO.println s!"axiom-gate: {twice.size} of the declarations stand under a name that another of these files holds too, and each is read: \
{(twice.toList.take 40).map toString}"
  let scanned := mods.map toString
  if seen == 0 then
    IO.eprintln s!"axiom-gate: REFUSED — no declaration was read from {scanned}; a scan of \
nothing is not a verdict."
    return 2
  if axs.all AxiomGate.allowed.contains then
    IO.println s!"axiom-gate: CLEAN — every one of the {seen} declarations in {scanned} depends \
only on {AxiomGate.allowed.map toString}"
    if expectViolation then
      IO.eprintln "axiom-gate: ⛔ SELFTEST FAILED — a violation was EXPECTED and none was found. \
The gate cannot be trusted to fail, so it cannot be trusted to pass."
      return 1
    return 0
  else
    let bad := AxiomGate.offenders env tw mods
    IO.println s!"axiom-gate: {bad.size} declaration(s) outside the allowlist:"
    for (n, m, ax) in bad do
      IO.println s!"  {n}  ({m})  ⟵  {ax.toList.map toString}"
    if expectViolation then
      IO.println "axiom-gate: SELFTEST PASSED — the gate fires on a real violation."
      return 0
    return 1
