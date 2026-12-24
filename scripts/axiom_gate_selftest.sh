#!/usr/bin/env bash
# ⭐ THE RED-FIRST DRIVE.  A gate that has never been observed to FAIL is not
# known to be a gate.  `X86Native.addByteZf_native` really uses `native_decide`,
# so it really carries an axiom outside the allowlist; the gate must fire on it.
#
# This is not ceremony.  On Lean >= 4.29 a `native_decide` mints a FRESH
# per-computation axiom name (measured on 4.32.0-rc1: the axiom introduced here
# is `X86Native.addByteZf_native._native.native_decide.ax_1_1`, NOT
# `Lean.ofReduceBool`), so the denylist most projects would have written passes
# this file in silence.  The allowlist cannot miss a name it has never heard of,
# and this script is the evidence that it does not.
set -euo pipefail
cd "$(dirname "$0")/.."
# ⛔ desk MB: the build is routed (scripts/lean_route.py); the binary run below is not an elaboration.
python3 scripts/lean_route.py build X86Native x86lean-axioms >/dev/null
lake env .lake/build/bin/x86lean-axioms --expect-violation X86Native

# ⭐ D625: AND AN AXIOM THE SCANNED MODULE DOES NOT DECLARE. X86Native declares the axiom it uses, so a scan that never left the module would fire on
# it too. Each module below declares no axiom and reaches one through another module: by a theorem's proof, by a statement, by a constructor's field,
# by a definition's value, by another module's inductive type. The gate walks all declarations at once, so each road is its own arm; the last reaches
# nothing and must be CLEAN. (A field written `(fun _ => p) ax` is reduced by `inductive` and keeps no axiom, as `#print axioms` says; `PLift` keeps it.)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/x86lean-axreach-XXXXXX")
trap 'find "$tmp" -delete' EXIT
fixture() {   # fixture NAME BODY [MODULE]: one compiled module, which imports MODULE too
  printf 'import X86Native\n%s\nopen X86Native\n%s\n' "${3:+import $3}" "$2" > "$tmp/$1.lean"
  LEAN_PATH="$tmp" python3 scripts/lean_route.py lean -R "$tmp" -o "$tmp/$1.olean" "$tmp/$1.lean" > "$tmp/$1.log" 2>&1 || {
    echo "axiom-gate: ⛔ SELFTEST FAILED — the fixture $1 did not compile:" >&2; cat "$tmp/$1.log" >&2; exit 1; }
}
scan() {   # scan EXPECT MODULE...
  want=$1; shift
  rc=0; lake env bash -c 'LEAN_PATH="$LEAN_PATH:$1" exec .lake/build/bin/x86lean-axioms "${@:2}"' _ "$tmp" "$@" > "$tmp/out" 2>&1 || rc=$?
  if [ "$rc" != "$want" ]; then
    echo "axiom-gate: ⛔ SELFTEST FAILED — $*: rc $rc, expected $want" >&2; cat "$tmp/out" >&2; exit 1
  fi
  echo "axiom-gate: SELFTEST ok — $*: rc $rc"
}
reach() { fixture "$1" "$3"; scan "$2" "$1"; }   # reach NAME EXPECT BODY
reach AxByProof   1 'theorem t : True := (fun _ => trivial) @addByteZf_native'
reach AxByValue   1 'def v : Nat := (fun _ => 0) @addByteZf_native'
reach AxByType    1 'theorem t : Nonempty (PLift ((fun _ => True) @addByteZf_native)) := ⟨⟨trivial⟩⟩'
reach AxByField   1 'inductive J | mk (h : PLift ((fun _ => True) @addByteZf_native)) : J'
reach AxByCtor    1 'def k : Type := CarriesNative'     # X86Native's: only the walk from an inductive type to its constructors finds the axiom
reach AxReachNone 0 'theorem t : 1 + 1 = 2 := rfl'

# ⭐ D696: ONE NAME AND ONE STATEMENT IN TWO MODULES. Lean's import keeps one of the two proofs and says nothing. The gate reads what each file holds, so the
# proof that rests on an axiom is found whichever of the two the import keeps; and it says which declaration, not only that two readings disagree (rc 2).
fixture TwinClean 'theorem twin : 1 + 1 = 2 := rfl'
fixture TwinAxiom 'theorem twin : 1 + 1 = 2 := (fun _ => rfl) @addByteZf_native'
fixture TwinSame 'theorem twin : 1 + 1 = 2 := by decide'
scan 0 TwinClean
scan 0 TwinClean TwinSame
grep -q '1 of the declarations stand under a name' "$tmp/out"
scan 1 TwinAxiom
says() { grep -qF -- "$1" "$tmp/out" || { echo "axiom-gate: ⛔ SELFTEST FAILED — it does not say: $1" >&2; cat "$tmp/out" >&2; exit 1; }; }
for order in 'TwinClean TwinAxiom' 'TwinAxiom TwinClean'; do
  scan 1 $order
  says 'axiom-gate: 1 declaration(s) outside'            # D706: the clean one of the two is not blamed
  says '  twin  (TwinAxiom)  ⟵  [X86Native.addByteZf_native._native'
done
# D706: two proofs of one name on two different axioms: each is named with its own, whichever the import keeps
fixture TwinOther 'axiom other : True
theorem twin : 1 + 1 = 2 := (fun _ => rfl) other'
for order in 'TwinOther TwinAxiom' 'TwinAxiom TwinOther'; do
  scan 1 $order
  says 'axiom-gate: 3 declaration(s) outside'
  says '  twin  (TwinAxiom)  ⟵  [X86Native.addByteZf_native._native'
  says '  twin  (TwinOther)  ⟵  [other]'
done
# D706: and the two under a name that a scanned module uses and does not hold: neither twin is scanned, and one import order hides the axiom from a walk by name
fixture UsesAxiom 'theorem ua : 1 + 1 = 2 := twin' TwinAxiom
fixture UsesClean 'theorem uc : 1 + 1 = 2 := twin' TwinClean
for order in 'UsesAxiom UsesClean' 'UsesClean UsesAxiom'; do
  scan 1 $order
  says '  ua  (UsesAxiom)  ⟵  [X86Native.addByteZf_native._native'
done
