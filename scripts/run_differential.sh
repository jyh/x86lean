#!/usr/bin/env bash
# THE P0 EXIT CRITERION (plan v1 §5): one differential run of the twenty scalar
# forms against ACL2 x86isa, with every disagreement filed with its class.
#
# Lean side and oracle side both emit the same record format; `x86lean-diff
# compare` classifies. A disagreement is EXPLAINED only if it lies inside the
# flags this model marks undefined for that (instruction, state) — a set DERIVED
# from the semantics, never declared here (docs/DECISIONS.md D6).
set -euo pipefail
cd "$(dirname "$0")/.."
ACL2=${ACL2:-$PWD/vendor/acl2/saved_acl2}
mkdir -p run

[ -x "$ACL2" ] || { echo "⛔ no ACL2 image at $ACL2 — run scripts/setup_oracle.sh" >&2; exit 2; }

# ⭐ D218: THE REFERENCE MODEL'S REVISION, CHECKED FIRST AND PRINTED, so the run's output carries the
# commit every agreement below is agreement WITH. A record written from this run quotes the line.
echo "── checking the reference model's pinned revision ──"
bash scripts/check_oracle_revision.sh || exit 2

# ⭐ P1 BATCH 21 (D65).  THE UNAVAILABLE LIST IS CHECKED FIRST, because it is
# the only other gate in this repository that needs the oracle and because a
# differential run over a stale residue answers a question about the wrong
# roster.  Six seconds, gated both ways, red-first.
# ⛔⛔ THE BUILD COMES BEFORE THE GATES, BECAUSE THE FIRST GATE EXECUTES THE BINARY (G5, 2026-09-13).
# `oracle_availability.py` re-emits the cases through `.lake/build/bin/x86lean-diff` (P2 item 2: ALWAYS
# RE-EMIT), and this build used to sit AFTER it. On a fresh clone — the artifact reviewer's path, run
# for the first time that day — the run died in ONE SECOND and printed "the residue is stale": a
# diagnosis of a cause nobody checked, for a binary that did not exist. It never fired here because
# this box always has the binary. ⇒ 🔑 A GATE ORDERED BEFORE ITS OWN PREREQUISITE PASSES WHEREVER
# THE PREREQUISITE IS LEFT OVER, WHICH IS EVERYWHERE IT HAS EVER RUN.
echo "── building the Lean side ──"
# ⛔ desk MB: through the fleet wrapper on a shared seat, bare lake on a runner; the route prints on stderr.
python3 scripts/lean_route.py build x86lean-diff >/dev/null

echo "── checking the oracle-availability declarations ──"
python3 scripts/oracle_availability.py || {
  rc=$?
  # rc 1 is also every uncaught exception, so the refusal does not name a cause; the output above does.
  echo "⛔ oracle_availability.py refused (rc $rc). Read its output above: a stale unavailable list is" >&2
  echo "   ONE cause, and a failure to run it at all prints the same exit code." >&2
  exit 2; }

# ⭐⭐ P2 VECTOR WAVE, BATCH 1 (D86).  DOES THE PATH BELOW ACTUALLY ENABLE SSE?
# The gate above measures the ORACLE's capability through a call site it builds
# itself; this one measures the DRIVER's, through `x86l-run-case` — the only call
# site anything below this line uses. They are different questions, and the
# second went unasked from P0 until the batch that set `*x86l-ctrs*`. Nineteen
# seconds, both arms, before a twenty-five-minute run that would otherwise
# compare a model that computes against an oracle that declines.
echo "── checking that the DIFFERENTIAL PATH enables SSE (CR4.OSFXSR) ──"
python3 scripts/check_driver_cr4.py || {
  echo "⛔ the driver's CR4 configuration is not what the gate declares." >&2
  exit 2; }

lake env .lake/build/bin/x86lean-diff emit       run/lean.txt
lake env .lake/build/bin/x86lean-diff emit-acl2  run/cases.lsp

CASES=${1:-run/cases.lsp}
echo "── running the oracle (ACL2 x86isa) over $CASES ──"
cat > run/drive.lsp <<LSP
(include-book "projects/x86isa/tools/execution/init-state" :dir :system :ttags :all)
(include-book "projects/x86isa/machine/x86" :dir :system :ttags :all)
; ACL2's printer FILLS at the right margin, which would break every record
; across several lines and make the comparator see truncated states.
(set-fmt-hard-right-margin 100000 state)
(set-fmt-soft-right-margin 99000 state)
(ld "scripts/x86isa_driver.lisp")
(ld "$CASES")
; The stobj is \`x86isa::x86\`; at the ACL2 top level the bare symbol \`x86\`
; is \`acl2::x86\` and the call is rejected. Hence the package switch.
(in-package "X86ISA")
(x86l-run-all *x86lean-cases* x86 state)
LSP
"$ACL2" < run/drive.lsp > run/acl2.out 2>&1 || true

# Keep only the record lines; ACL2's banner and proof output are not records.
grep -E '^(CASE|POST) ' run/acl2.out > run/oracle.txt || true
n=$(grep -c '^CASE ' run/oracle.txt || true)
echo "oracle produced $n case records"
if [ "$n" -eq 0 ]; then
  echo "⛔ the oracle produced NO records. That is a HARNESS failure, not agreement."
  echo "   Last 30 lines of run/acl2.out:"; tail -30 run/acl2.out
  exit 2
fi

echo "── comparing ──"
cmp_rc=0
lake env .lake/build/bin/x86lean-diff compare run/lean.txt run/oracle.txt || cmp_rc=$?

# D673 (row 422): `compare` excuses a declared field at a listed state whatever the two values are. This computes both values from the
# pre-state, at every state of each declared vector, and asks the records for exactly those. It runs when `compare` was red too.
echo "── the declared differences, both values computed a second time ──"
lake env .lake/build/bin/x86lean-diff declared run/declared.txt
val_rc=0
python3 scripts/check_declared_values.py run/lean.txt run/oracle.txt run/declared.txt || val_rc=$?
# D674 (row 424): the SSE floating-point cases, values and flags, in exact integers: a third computation beside the model's and x86isa's.
lake env .lake/build/bin/x86lean-diff emit-asm run/all.s all
sse_rc=0
python3 scripts/check_sse_arith.py run/lean.txt run/oracle.txt run/all.s || sse_rc=$?
# D675 (row 426): the integer, packed-integer, move and branch cases, the whole post-state.
int_rc=0
python3 scripts/check_int_cases.py run/lean.txt run/oracle.txt run/all.s || int_rc=$?
[ "$cmp_rc" -eq 0 ] || exit "$cmp_rc"
[ "$val_rc" -eq 0 ] || exit "$val_rc"
[ "$sse_rc" -eq 0 ] || exit "$sse_rc"
[ "$int_rc" -eq 0 ] || exit "$int_rc"

# ⭐⭐⭐ AND THE KERNEL-COST GATE, HERE BECAUSE THIS IS WHERE IT IS CALIBRATED.
#
# `scripts/kernel_ceilings.txt` registers ABSOLUTE milliseconds at `measured x
# 1.6`, taken on a quiet DEVELOPMENT machine with the load conditions written
# beside each line.  A GitHub runner is a different machine and measures about
# twice as slow, by a factor that VARIES per declaration (1.7x-3.1x), so the gate
# cannot be enforced there and `ci.yml` says so in its header.
#
# ⛔ IT USED TO DEPEND ON A HEAD REMEMBERING TO RUN IT, AND THAT FAILED.  The
# session that added the P2 vector wave ran this differential six times and
# `kernel_cost.py` NOT ONCE — until CI complained about a regression that had
# been sitting in the tree for three batches (prose written into a field the
# kernel walks character by character, D94).  A gate whose schedule is "somebody
# will think of it" is D65's ungated claim wearing a habit.
#
# ⇒ It runs on the same trigger as the differential: the BATCH.  Ten minutes
# against the thirty this script already costs, and it runs LAST, when the oracle
# is done and the machine is quiet again — which is the condition the ceilings
# were registered under.
#
# ⛔⛔ D227 (2026-09-13): AND THOSE CEILINGS ARE RETIRED AS A GATE, SO THIS STEP NO LONGER ENDS
# THE SCRIPT ON THEIR VERDICT. D123 §7 retired `kernel_ceilings.txt` as a gate on 09/04 and kept it
# as readings; the kernel-time gate is `kernel_delta.py` (CI `kernel-delta` and its redfirst). This
# line kept running under `set -e` as the LAST command, so from 09/04 every batch's exit status was
# the retired gate's: rc 1 when quiet (the tree is over three lines), rc 3 when loaded — the pinned
# reference run's log ends `EXIT=3`. And rc 1 from this script became AMBIGUOUS: `compare` exits 1
# on an unexplained disagreement too. The readings still print; rc 0/1/3 are READINGS, anything
# else means the profiler itself broke and still fails the run.
echo "── kernel-cost ceilings: READINGS, RETIRED AS A GATE (D123 §7; the gate is kernel_delta.py) ──"
kc_rc=0
python3 scripts/kernel_cost.py || kc_rc=$?
case "$kc_rc" in
  0|1|3) echo "   kernel_cost.py rc=$kc_rc: a reading of retired ceilings, not this run's verdict" ;;
  *)     echo "⛔ kernel_cost.py FAILED TO PRODUCE A READING (rc=$kc_rc)" >&2; exit "$kc_rc" ;;
esac
