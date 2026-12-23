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
reach() {   # reach NAME EXPECT BODY
  printf 'import X86Native\nopen X86Native\n%s\n' "$3" > "$tmp/$1.lean"
  python3 scripts/lean_route.py lean -R "$tmp" -o "$tmp/$1.olean" "$tmp/$1.lean" > "$tmp/$1.log" 2>&1 || {
    echo "axiom-gate: ⛔ SELFTEST FAILED — the fixture $1 did not compile:" >&2; cat "$tmp/$1.log" >&2; exit 1; }
  rc=0; lake env bash -c 'LEAN_PATH="$LEAN_PATH:$1" exec .lake/build/bin/x86lean-axioms "$2"' _ "$tmp" "$1" > "$tmp/$1.out" 2>&1 || rc=$?
  if [ "$rc" != "$2" ]; then
    echo "axiom-gate: ⛔ SELFTEST FAILED — $1: rc $rc, expected $2" >&2; cat "$tmp/$1.out" >&2; exit 1
  fi
  echo "axiom-gate: SELFTEST ok — $1: rc $rc"
}
reach AxByProof   1 'theorem t : True := (fun _ => trivial) @addByteZf_native'
reach AxByValue   1 'def v : Nat := (fun _ => 0) @addByteZf_native'
reach AxByType    1 'theorem t : Nonempty (PLift ((fun _ => True) @addByteZf_native)) := ⟨⟨trivial⟩⟩'
reach AxByField   1 'inductive J | mk (h : PLift ((fun _ => True) @addByteZf_native)) : J'
reach AxByCtor    1 'def k : Type := CarriesNative'     # X86Native's: only the walk from an inductive type to its constructors finds the axiom
reach AxReachNone 0 'theorem t : 1 + 1 = 2 := rfl'
