#!/usr/bin/env bash
# kernel_drift --selftest AS PREFLIGHT READS IT (D476). Prints its verdict lines; rc 0 ok, 1 FAIL.
#
# ⛔ WHY: the selftest's B3 arms read the REAL ledger along HEAD's first-parent chain. On a MERGE-SHAPED branch (one
#   that merged master in, like the d437 landing) master's tip is a SECOND parent, off that chain. So the branch's own
#   landing row, whose base is master's tip because it prices the step master takes at this branch's merge, reads
#   UNEXPLAINED (D442: no walk of master uses it yet). The merged-in plant also picks that same base, so its control
#   reds. Measured at c45490f, 2026-12-04: 2 arms red at the branch head, CLEAN on the synthetic merge with
#   origin/master (98 rows used exactly once, 0 unexplained). CI's pull_request run checks out that merge
#   (actions/checkout's default ref), so CI was green while preflight read FAIL.
# ⇒ D264's shape, for the selftest: HEAD first; on a red, and only on a BRANCH, the same command on the synthetic merge
#   with origin/master (an object only, checked out in a temporary worktree that is removed after the run).
#   A merge that is CLEAN makes the verdict ok, and the head's red arms are PRINTED beside it, never dropped.
#   A red on the merge too is a FAIL that names both sets.
# LIMITS, printed with the verdict: a `workflow_dispatch` run of such a branch checks out the branch head and reds
#   the same arms; a merge that conflicts is UNREAD (FAIL); this reads origin/master as fetched, never the forge.
# ⭐ kent's NOTE on #237 (STATUS row 183 (b)): a red that carries NO `✘` line, the selftest REFUSING mid-run (rc 2: a
#   WRONG ledger row, 2026-12-06), printed no reason at all: an empty `merge:` line. `why` prints the arms when there
#   are any, else the output's last three non-blank lines, marked as such. Driven red-first with a stub python3 that
#   refuses with no `✘` line: the reason DROPPED before, PRINTED after.
set -u
GIT_NAMES=$(git rev-parse --local-env-vars) || exit 2; unset $GIT_NAMES     # D779: the merge and its worktree are made in this checkout's repository, whatever GIT_DIR a caller has
cmd="python3 scripts/kernel_drift.py --selftest"
reds() { printf '%s\n' "$1" | grep -F '✘' | sed 's/^ *//' | sort -u; }
why() {
  local r; r=$(reds "$1")
  if [ -n "$r" ]; then printf '%s\n' "$r"
  else printf '%s\n' "$1" | grep -v '^[[:space:]]*$' | tail -n 3 | sed 's/^ *//; s/^/(no ✘ line; its last lines) /'; fi
}

hout=$($cmd 2>&1); hrc=$?
if [ "$hrc" -eq 0 ]; then
  printf "  ok   kernel_drift --selftest\n"
  exit 0
fi
hred=$(reds "$hout"); hwhy=$(why "$hout")
fail_head() {
  printf "  ⛔ FAIL kernel_drift --selftest (rc %s)%s\n" "$hrc" "$1"
  printf '%s\n' "$hwhy" | sed 's/^/         /'
  exit 1
}
git rev-parse -q --verify origin/master >/dev/null 2>&1 || fail_head ": origin/master does not resolve, so no merge could be judged"
git merge-base --is-ancestor HEAD origin/master && fail_head " on master's own history: no merge to judge instead"
smtree=$(git merge-tree --write-tree origin/master HEAD 2>/dev/null) \
  && smerge=$(git commit-tree "$smtree" -p origin/master -p HEAD -m "preflight: synthetic merge (D476)" 2>/dev/null) \
  || fail_head ": the merge with origin/master conflicts, so the selftest on it is UNREAD"
tdir=$(mktemp -d "${TMPDIR:-/tmp}/x86lean-kdst.XXXXXX") || fail_head ": no temporary directory for the merge's worktree"
if ! git worktree add -q --detach "$tdir/merge" "$smerge" >/dev/null 2>&1; then
  rmdir "$tdir" 2>/dev/null
  fail_head ": could not check out the synthetic merge ${smerge:0:9}"
fi
mout=$(cd "$tdir/merge" && $cmd 2>&1); mrc=$?
git worktree remove --force "$tdir/merge" >/dev/null 2>&1
rmdir "$tdir" 2>/dev/null
if [ "$mrc" -eq 0 ]; then
  printf "  ok   kernel_drift --selftest on the merge with origin/master (%s), the commit CI's pull_request run checks\n" "${smerge:0:9}"
  printf "  ⚠️   …and RED at the branch head (rc %s), %s arm(s); a workflow_dispatch run of this branch reds them (D476):\n" \
    "$hrc" "$(printf '%s\n' "$hred" | grep -c .)"
  printf '%s\n' "$hwhy" | sed 's/^/         /'
  exit 0
fi
printf "  ⛔ FAIL kernel_drift --selftest: red at the branch head (rc %s) AND on the merge with origin/master %s (rc %s)\n" \
  "$hrc" "${smerge:0:9}" "$mrc"
printf '%s\n' "$(why "$mout")" | sed 's/^/         merge: /'
printf '%s\n' "$hwhy" | sed 's/^/         head:  /'
exit 1
