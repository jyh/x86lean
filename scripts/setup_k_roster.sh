#!/usr/bin/env bash
# The SECOND public source, fetched the cheap way.
#
# Plan v1 §2 names the K x86-64 semantics (NCSA, © 2019 UIUC) as the COVERAGE
# TARGET LIST, and `scripts/k_roster.py` derives P1's roster and batch partition
# from it.  A full clone is 2.8 GB — but 2.6 GB of that is `tests/`, and the
# roster reads only `semantics/`, which is 15 MB.  A blobless sparse checkout
# therefore turns "too big for CI" into a fifteen-second job, which is why the
# roster gate can run on every push instead of on one developer's machine.
# MEASURED 09/04 at K `592380ae`, the first time this branch had ever run to
# success anywhere: clone 1.3 s, working tree 21 MB = semantics 15 MB + .git
# 5.8 MB.  (The 15 MB above is the semantics tree, and it is right; the number
# a CI runner pays for is the 21 MB.)
#
# Idempotent.  The tree is gitignored: this recipe is what the repository
# carries, never the tree (docs/ORACLE-SETUP.md makes the same choice for ACL2).
set -euo pipefail
GIT_NAMES=$(git rev-parse --local-env-vars); unset $GIT_NAMES     # D779: a caller's GIT_DIR would send the `init`, the `add` and the sparse checkout below into the repository that it names
cd "$(dirname "$0")/.."
if [ "${1:-}" = --selftest ]; then       # D760: the two promises below, broken in planted trees. No network: the clone itself is not driven.
  t=$(mktemp -d "${TMPDIR:-/tmp}/x86lean-kroster.XXXXXX"); trap 'rm -rf "${t:?}"' EXIT; bad=0
  arm() {   # what, the exit code it must have, a word of its answer; the tree is $t/k
    git -C "$t/k" init -q; git -C "$t/k" add -A; git -C "$t/k" -c user.name=t -c user.email=t@t -c commit.gpgsign=false commit -q --allow-empty -m t
    out=$(bash scripts/setup_k_roster.sh "$t/k" 2>&1) && got=0 || got=$?
    if [ "$got" = "$2" ] && printf '%s' "$out" | grep -qF "$3"; then echo "  ✔ $1"; else echo "  ⛔ $1: rc $got: $out"; bad=1; fi
    find "$t/k" -mindepth 1 -delete
  }
  whole() { mkdir -p "$t/k/semantics/registerInstructions"; echo x > "$t/k/semantics/registerInstructions/a.k"; echo NCSA > "$t/k/LICENSE.md"; }
  whole; arm "control: a whole tree" 0 "K commit "
  whole; find "$t/k/semantics" -delete; arm "no semantics/" 2 "semantics is missing"
  whole; find "$t/k/LICENSE.md" -delete; arm "no licence" 2 "LICENSE.md is missing"
  whole; : > "$t/k/LICENSE.md"; arm "an empty licence" 2 "LICENSE.md is missing"
  [ "$bad" = 0 ] && echo "setup_k_roster selftest: PASS (4 arms)" || echo "setup_k_roster selftest: FAIL"
  exit "$bad"
fi
DEST=${1:-vendor/k-x86-64}
REPO=https://github.com/kframework/X86-64-semantics.git

if [ -d "$DEST/.git" ]; then
  echo "K tree already at $DEST ($(git -C "$DEST" rev-parse --short HEAD))"
else
  git clone --filter=blob:none --sparse --depth 1 "$REPO" "$DEST"
  # ⛔⛔ NO `LICENSE.md` IN THIS SET, AND THAT IS THE REPAIR (D104). Naming a
  # FILE in a CONE-mode pattern list is fatal — `fatal: 'LICENSE.md' is not a
  # directory` — because cone patterns are directory prefixes. The licence
  # still arrives: cone mode materialises the repository ROOT's files
  # unconditionally, so `clone --sparse` has already written LICENSE.md before
  # any pattern is set. The pattern was REDUNDANT, not merely wrong, which is
  # why neither `--skip-checks` nor no-cone mode is needed here.
  git -C "$DEST" sparse-checkout set semantics
fi
# The two properties this recipe actually promises, each asserted rather than
# assumed — the clone branch above runs only on a machine that has no tree yet,
# so a developer's box (which takes the branch above it) can never witness them.
test -d "$DEST/semantics/registerInstructions" || {
  echo "⛔ $DEST/semantics is missing — the sparse checkout did not take" >&2; exit 2; }
test -s "$DEST/LICENSE.md" || {
  echo "⛔ $DEST/LICENSE.md is missing — this repository READS an NCSA-licensed" >&2
  echo "   source and PROVENANCE.md cites that file; fetching the semantics" >&2
  echo "   without the licence beside them is the one outcome not allowed." >&2; exit 2; }
echo "K commit $(git -C "$DEST" rev-parse HEAD)"
du -sh "$DEST" 2>/dev/null || true
