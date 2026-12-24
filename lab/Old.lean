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

/-- Every constant that the files of the modules in `scan` hold (D696). ⛔ Not `env.constants`: where two modules prove one statement under one name, Lean's import
keeps one of the two and says nothing, so an axiom under the other was never read. `moduleData` is what each file holds, before anything is merged. -/
def held (env : Environment) (scan : List Name) : Array ConstantInfo := Id.run do
  let mut out : Array ConstantInfo := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if scan.contains m then out := out ++ d.constants
  return out

/-- The axioms that the constants `cs` depend on, all of them together, in one walk of everything they reach (D625). Each of `cs` is read as it is given and not
looked up by its name. -/
def walk (env : Environment) (cs : Array ConstantInfo) : Array Name := Id.run do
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
    let some c := env.constants.find? n | continue
    if c matches .axiomInfo _ then axs := axs.push n
    todo := todo ++ uses c
  return axs

/-- Collect the axioms of every constant declared in `scan`, and return the
offenders as (constant, disallowed axioms), with the number of constants read.
Lean's own `collectAxioms` answers by name; where it finds nothing, the constant itself is walked, for its name may be a twin's (`held`).

⚠️ THE COUNT IS PRINTED BESIDE THE VERDICT (2026-09-17, on the helm's homing of
salt's axiom-audit pair rule).  This gate enumerates the environment and never
looks a declaration up by name, so a name that was never parsed cannot print
"no axioms" here.  But a declaration that is simply ABSENT is not scanned, and
the CLEAN line named only the modules, so an absence read as clean.  The count
is what a reader compares. -/
def offenders (env : Environment) (scan : List Name) :
    CoreM (Array (Name × Array Name) × Nat) := do
  let cs := held env scan
  let mut out : Array (Name × Array Name) := #[]
  for c in cs do
    let mut bad := (← collectAxioms c.name).filter (fun a => !allowed.contains a)
    if bad.isEmpty then bad := (walk env #[c]).filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      out := out.push (c.name, bad)
  return (out, cs.size)

/-- The constants declared in `scan`, in one walk of everything they reach: how many there are, and every axiom any of them depends on (D625).

`offenders` answers for each constant apart and walks the model again for each, 402 s over the test modules. The question a CLEAN line answers is about
all of them together, and one walk answers it: no constant of `scan` depends on an axiom that is not in this list. Who depends on what is asked only when
the list holds an axiom that is not allowed. The third is the names under which more than one of the files holds a constant (D696). -/
def reached (env : Environment) (scan : List Name) : Nat × Array Name × Array Name := Id.run do
  let cs := held env scan
  let mut names : Std.HashSet Name := {}
  let mut twice : Array Name := #[]
  for c in cs do
    if names.contains c.name then twice := twice.push c.name else names := names.insert c.name
  return (cs.size, walk env cs, twice)

end AxiomGate

def main (args : List String) : IO UInt32 := do
  let expectViolation := args.contains "--expect-violation"
  let mods := (args.filter (fun a => !a.startsWith "--")).map String.toName
  if mods.isEmpty then
    IO.eprintln "usage: x86lean-axioms [--expect-violation] <Module> [<Module> …]"
    return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map (fun m => { module := m })).toArray {}
  let ctx : Core.Context := { fileName := "<axiom-gate>", fileMap := default }
  let st : Core.State := { env }
  let (seeds, axs, twice) := AxiomGate.reached env mods
  unless twice.isEmpty do
    IO.println s!"axiom-gate: {twice.size} of the declarations stand under a name that another of these files holds too, and each is read: \
{(twice.toList.take 40).map toString}"
  let ((bad, seen), _) ←
    if axs.all AxiomGate.allowed.contains then pure ((#[], seeds), st)
    else (AxiomGate.offenders env mods).toIO ctx st
  if bad.isEmpty && !axs.all AxiomGate.allowed.contains then
    IO.eprintln s!"axiom-gate: REFUSED — one walk reached {axs.toList.map toString} and no single declaration was found to depend on an axiom outside \
the allowlist. The two readings disagree, so neither is a verdict."
    return 2
  let scanned := mods.map toString
  if seen == 0 then
    IO.eprintln s!"axiom-gate: REFUSED — no declaration was read from {scanned}; a scan of \
nothing is not a verdict."
    return 2
  if bad.isEmpty then
    IO.println s!"axiom-gate: CLEAN — every one of the {seen} declarations in {scanned} depends \
only on {AxiomGate.allowed.map toString}"
    if expectViolation then
      IO.eprintln "axiom-gate: ⛔ SELFTEST FAILED — a violation was EXPECTED and none was found. \
The gate cannot be trusted to fail, so it cannot be trusted to pass."
      return 1
    return 0
  else
    IO.println s!"axiom-gate: {bad.size} declaration(s) outside the allowlist:"
    for (n, ax) in bad do
      IO.println s!"  {n}  ⟵  {ax.toList.map toString}"
    if expectViolation then
      IO.println "axiom-gate: SELFTEST PASSED — the gate fires on a real violation."
      return 0
    return 1
