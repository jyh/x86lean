#!/bin/bash
# drive.sh NAME WANT_RC WORDS [WORDS2] : the step's own text on the tree as it is built now, against origin/$BASE; each of the patterns must be met
name=$1; want=$2; words=$3; more=${4:-.}; export RUNNER_TEMP=$(mktemp -d) GITHUB_STEP_SUMMARY=$(mktemp)
rc=0; bash -eo pipefail "$LAB/step.sh" > "$RUNNER_TEMP/out" 2>&1 || rc=$?
ok=BAD; if [ $rc -eq "$want" ] && grep -qE "$words" "$RUNNER_TEMP/out" && grep -qE "$more" "$RUNNER_TEMP/out"; then ok=OK; else echo "$name" >> "$LAB/bad"; fi
echo "DRIVE $ok | $name | rc $rc (wanted $want)"
grep -E '^(RED|vacuity: coverage|vacuity gate: (UNMEASURED|RED|GREEN))|COULD NOT RUN|vacuity (selftest|plants): (PASS|FAIL)' "$RUNNER_TEMP/out" | cut -c1-230 | sed 's/^/    /' | head -14
cp "$RUNNER_TEMP/vacuity/"head-*.tsv "$LAB/" 2> /dev/null || true
