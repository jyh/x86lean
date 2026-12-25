#!/usr/bin/env python3
"""THE DRIFT GATE — the SECOND kernel-time gate, over a WINDOW of landed batches.

⚖️ **THE ANSWER TO QUEUE ITEM 4f (D153, priced), BUILT AS D154.** The per-batch
delta gate (`kernel_delta.py`) stays the merge gate and is not touched. This runs
BESIDE it, over the last k batches instead of the last one.

## WHY A SECOND GATE AND NOT A REPLACEMENT

D152's finding, in one number: `R = band / allowance`. `R < 1` means the
instrument can see a change the size of the change the gate is willing to permit.
Measured over 23 gated units on two nights: **R = 0.21 (quiet) and 0.29 (loaded)**,
and on the loaded night **18% of units could not resolve their own allowance at
all**. The per-batch gate spends those cases on `UNMEASURABLE` — a refusal, not a
verdict.

Widening the window fixes the RATIO and nothing else. Over k=1→11 on two
independent walks the accumulated allowance grows **11.4x / 11.2x** while the band
moves only **1.01x / 1.43x**, so R falls to **0.11x / 0.23x**. It costs ZERO extra
profiling: this gate reads two trees exactly as the per-batch gate does, they are
just further apart.

⛔⛔ **AND IT CANNOT CONVICT WHERE THE PER-BATCH GATE PASSES.** With the allowance
summed per step, a window that spent under budget every batch is under the summed
budget by construction. Its whole power is over what the per-batch gate REFUSED
(17% of cases on the loaded night). That is why it is a SECOND gate: as a
replacement it would be strictly weaker, and as a tighter gate wearing a repair's
name it would convict by arithmetic. What it BUYS is latency and attribution —
a regression is caught k batches late and attributed to a window, not a commit.

## THE ALLOWANCE — THE SUM OF THE PER-STEP BUDGETS, NEVER k x ONE BUDGET

Every budget in `kernel_delta_budget.txt` is a PERCENTAGE (22 of 22; the only
absolute line is `@floor`), so a step's allowance depends on the tree that step
started from. A k-batch window is entitled to the sum of the k budgets each batch
was entitled to, each computed against ITS OWN base.

⛔ `k * effective(budget, base_at_anchor)` is NOT that sum. MEASURED over the
1,518 (window, unit) cases of the 09/04 walk, the ratio (true sum) / (k x anchor)
runs **p90 1.033, max 1.185**, and per-k it rises with the window to **p90
1.09-1.10 and max 1.18-1.20** by k=10. Shipping the flat spelling would under-allow
the top decile by a fifth and call the shortfall a regression — convictions
manufactured by the design's own arithmetic.
[[feedback-widening-a-gate-needs-a-second-source]]

⛔⛔ **AND THE DIFFERENCE IS NOT ONE-DIRECTIONAL — this file said it was, and the
cross-check refuted it in the same sitting.** The stated reason was *"the tree
grows across the window, so every later step is entitled to more than the anchor
was."* The trees do not only grow: of the 1,518 cases, **468 (30.8%) have sum >
flat, 187 (12.3%) have sum < flat**, and 863 are exactly equal. So the flat
spelling is not merely a conservative gate that can only over-convict — in an
eighth of cases it is too GENEROUS and lets accumulated drift through. That
strengthens the case for the sum and destroys the reason first given for it.
🔑 An "it can only err in the safe direction" premise is the one to measure.
[[feedback-conservative-is-a-direction-not-a-margin]]

⚠️ The median ratio is 1.0000, and that is not evidence the difference is small:
**~48% of gated cases are FLOOR-BOUND** (their percentage falls under `@floor 6`,
so `effective` returns the constant 6 and the sum IS exactly k x 6). Half the
corpus agrees by construction and cannot report on the other half. The selftest
therefore plants BOTH cases — a growing unit where the two spellings differ, and a
floor-bound unit where they must agree exactly.

## WHERE THE PER-STEP BUDGETS COME FROM — THE LEDGER

This gate profiles two trees. It does not profile the k-1 trees in between, so it
cannot measure their bases. It does not need to: **the per-batch gate already
computed each step's allowance when that step merged**, against exactly that
step's own base. The ledger is that number, written down.

`docs/delta-allowance-ledger.jsonl`, one row per landed step:

    {"base": <sha>, "head": <sha>, "t": ..., "box": ..., "source": ...,
     "budget_digest": <sha256/16 of the registry that produced these>,
     "allowance": {unit: ms},     <- the verdict input
     "base_ms":   {unit: ms}}     <- AUDIT ONLY, never read for a verdict

⛔⛔ **THE ANCHOR IS RE-PROFILED EVERY RUN AND NEVER CACHED.** The refuted cheap
spelling of this design reads the anchor's TIMING from a previous session instead
of profiling it: it halves the work and **manufactures 9 convictions that the
same-session comparison calls `ok`** (OVER 0 → 9, UNMEASURABLE 43 → 71) —
regressions made out of the difference between two nights, judged by a band that
does not know the nights differ. The ledger holds ALLOWANCES, which are policy
numbers, never the readings the delta is computed from. `base_ms` is carried so
the allowance can be audited and re-derived, and it is dead to every verdict path;
the selftest perturbs it 10x and requires nothing to move, with a positive control
that perturbing `allowance` DOES move the verdict, so that silence is informative.

⛔ **A GAP IN THE WINDOW IS A REFUSAL, NOT A ZERO.** A step with no ledger row
cannot be priced, and a window missing a step's allowance is not a cheaper window.
Likewise a row whose `budget_digest` differs: summing allowances derived from two
different registries prices one thing with another's rule.
[[feedback-a-join-on-a-lossy-key]]

## WHAT IT DOES NOT DO

* It does not measure DETECTION on this repository's history. Both recorded walks
  return **zero OVER at every k** — the twelve commits landed, so they are all in
  budget, and a statistic computed over history is computed over things that
  PASSED. The lever is demonstrated where it can be: on a plant sized to the band
  in closed form, whose flip point is stated BEFORE the run.
  [[feedback-a-landed-corpus-cannot-measure-detection]]
* It does not buy repeats for resolution. The spread SATURATES at n≈3-4
  (585.9 → 326.7 → 104.4 → 104.1 → 109.5 where 1/sqrt(n) predicts 338 at n=3), so
  the projection that names a finite N names it for a question no N answers (D153).
* Its allowances for the backfilled steps are RETROSPECTIVE — computed from a
  recorded walk, not by the gate that let those batches merge, because this gate
  did not exist then. Every row says which, and the report counts them.

usage:
  kernel_drift.py --anchor <rev> [--head HEAD] [--repeats N]   the gate
  kernel_drift.py --record --readings <kernel_delta --out json> [--ledger P]
  kernel_drift.py --record --readings <R.json> --window-landing     a k-decision landing (D475)
      (a landing row recorded on a branch, base = the master commit it merged: until the PR merges, B3 NAMES it on
       master's walk and as LANDING at the branch tip, and judges its digests on the PR's merge walk: D546)
  kernel_drift.py --backfill <walk.jsonl> [--ledger P]
  kernel_drift.py --gap [--ratchet P] [--write-ratchet]        the landing ritual's gate
  kernel_drift.py --selftest
exit: 0 CLEAN · 1 OVER · 2 REFUSED · 3 UNMEASURABLE
"""
import functools
import hashlib
import json
import math
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time

# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS. This script dispatched on
# `"--x" in sys.argv` and otherwise fell through to its main path, so a mistyped
# flag did not fail — it RAN. Measured 2026-09-09: `threads_ab.py` given a bogus
# flag started `lake env lean -D profiler=true`, saturated a core for 300+ s on a
# shared machine, and orphaned past its caller. See portable.strict_flags.
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kernel_delta as kd                              # noqa: E402  the gate itself
import portable                                        # noqa: E402  what a red run says first (D782)
import scratch                                         # noqa: E402  PORT-5: removed at exit, x86lean- prefixed

ROOT = os.path.dirname(HERE)
LEDGER = os.path.join(ROOT, "docs", "delta-allowance-ledger.jsonl")
RATCHET = os.path.join(ROOT, "docs", "drift-gap-ratchet.txt")
RATCHET_HEADER = """# DRIFT GAP RATCHET — GENERATED by `kernel_drift.py --gap --write-ratchet`.
# ⛔ DO NOT EDIT. The number below is the count of first-parent steps on master
# that change a `.lean` file and have NO row in the drift allowance ledger.
# It is gated in BOTH directions: landing a batch without recording its row
# raises it (red), and a backfill that lowers it must lower this line in the
# same commit (also red until it does).
# ⚠️ It is NOT a kernel-time judgement. It says only whether the ledger is
# still being kept — which is the precondition every drift verdict rests on.
"""


def refuse(msg, rc=2):
    print(msg)
    sys.exit(rc)


# ── the registry digest ──────────────────────────────────────────────────────
# ⛔ DERIVED FROM THE SHIPPED FILE, never a literal. A gate is not exempt from
# the defect it polices, and a pinned digest written by hand is a stale literal
# in an anti-staleness check. [[feedback-a-gate-is-not-exempt-from-its-own-defect]]
def budget_digest(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()[:16]


# ══════════════════════════════════════════════════════════════════════════════
# THE LEDGER
# ══════════════════════════════════════════════════════════════════════════════
def load_ledger(path):
    """{base: row}. Refuses on a step recorded twice with different allowances —
    the second recording is not a confirmation, it is a fork, and picking one
    silently prices the window with whichever night was read last.

    ⭐⭐ KEYED ON `base` ALONE, WHICH IS WHAT BREAKS THE FIXED POINT (D161). The
    ledger is TRACKED, so writing step N's row is itself a commit and therefore a
    first-parent step needing a row — while the key named the sha the step
    PRODUCES. It does not have to: every budget is a percentage and `allowance`
    is `f(base tree, budget registry)`, both of which exist BEFORE the child is
    made, so a row can ride in its own step's commit once the key stops naming
    the child. `--first-parent` makes `base → head` a function on the walked
    chain, so `base` identifies the step.

    ⛔ AND NO NEW REFUSAL IS NEEDED FOR A RE-CUT BRANCH, though one was proposed.
    Two children of one base are priced from the SAME tree, so their allowances
    are IDENTICAL and either row sums the window correctly. What genuinely
    differs between two rows for one base is the NIGHT `base_ms` was measured on
    — which is what the fork check below has always caught. A blanket refusal on
    a duplicate `base` would have been strictly worse: it would reject the benign
    same-night case this rule deliberately permits."""
    if not os.path.exists(path):
        return {}
    by = {}
    for ln, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.strip()
        if not line:
            continue
        r = json.loads(line)
        key = r["base"]
        prev = by.get(key)
        if prev is not None and prev["allowance"] != r["allowance"]:
            refuse(_fork_msg(key, prev, r, ln))
        by[key] = r
    return by


def _fork_msg(key, prev, new, ln=None):
    def who(r):
        return (f"{r.get('source', '?')}  t={r.get('t', '?')}  "
                f"{str(r.get('box', ''))[:60]}")
    return (f"⛔ the step out of {str(key)[:9]} is priced TWICE with different "
            f"allowances:\n"
            f"   {who(prev)}\n"
            f"   {who(new)}{f' (line {ln})' if ln else ''}\n"
            f"   A step has ONE allowance — the one it was entitled to when it "
            f"merged. Two readings of the same step are two nights, not two "
            f"witnesses; keep the row that gated it and delete the other.")


# ⛔ CHECKED BEFORE ANYTHING IS WRITTEN. The first spelling appended the rows and
# then re-read the file, so a conflicting `--record` left the bad row ON DISK and
# every later run refused until someone hand-edited the ledger — a gate that
# corrupts its own data store and then declines to work. Found by probing the
# record path rather than by reading it. [[feedback-probe-gates-both-ways]]
def append_rows(path, rows, existing):
    seen = dict(existing)
    for r in rows:
        key = r["base"]
        prev = seen.get(key)
        if prev is not None and prev["allowance"] != r["allowance"]:
            refuse(_fork_msg(key, prev, r))
        seen[key] = r
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "a", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True) + "\n")


# ⛔⛔ EXTRACTED FROM `main()` 2026-09-06, AND THE EXTRACTION IS THE REPAIR.
# This ran as an inline block inside `--verify-ledger`, which is precisely why it
# had NO SELFTEST ARM: a selftest calls functions, and there was no function to
# call. D161 re-keyed `load_ledger` from `(base, head)` to `base` and this block
# kept building its `want` on TUPLES, so every `have.get(key)` missed, all 11
# steps read ABSENT, and the surplus loop rendered a STRING key as `3→2` — the
# first two characters of a sha. Master shipped it RED for four hours.
# ⇒ 🔑 **A GATE WITH NO CALLABLE SURFACE CANNOT BE ARMED**, and the selftest
# beside it (18 arms, 10 plants) was green throughout — its greenness was about
# the arithmetic, and read as though it were about the file.
# ⚠️ `head` IS COMPARED HERE even though D161 demoted it to audit-only. That is
# deliberate and it is the widening: the derivation produces `head`, so a
# derivation gate that ignores it leaves the one field D161 stopped reading
# unpoliced, which is exactly where the next rot lands.
# [[feedback-a-gate-is-not-exempt-from-its-own-defect]]
# [[feedback-an-implied-assertion-is-not-a-second-gate]]
# ⛔ A CALLABLE SURFACE, because the single-walk check next door spent four hours
# RED on master for being an inline block in `main()` with nothing able to call
# it (D162). Writing its successor the same way would be that defect surviving the
# record that names it. [[feedback-a-gate-with-no-callable-surface]]
def verify_ledger_all(ledger, decl_map, default_ms, budgets, floor, digest,
                      docs_dir=None):
    """(bad, checked, live, tags, n_rows) — every backfilled row, by its OWN tag."""
    import delta_repair_price as drp
    docs = docs_dir or os.path.join(ROOT, "docs")
    tags = {}
    for k, r in ledger.items():
        tags.setdefault(str(r.get("source", "")), []).append(k)
    bad, checked, n_rows = [], [], 0
    for tag in sorted(t for t in tags if t.startswith("backfill:")):
        path = os.path.join(docs, tag.split(":", 1)[1])
        if not os.path.exists(path):
            bad.append(f"   {len(tags[tag])} row(s) cite `{tag}` and that walk is "
                       f"NOT in docs/ — the evidence for a committed row is gone, "
                       f"so those allowances can never be re-derived")
            continue
        w = drp.load_walk(path)
        ur = drp.unit_readings(w, decl_map)
        order = w["order"]
        want = {}
        for i in range(len(order) - 1):
            med = {u: statistics.median(v) for u, v in ur[order[i]].items()}
            want[order[i]] = (order[i + 1],
                              allowances_for(med, default_ms, budgets, floor))
        bad += verify_ledger(want, ledger, tag, digest)
        checked.append((tag, len(want)))
        n_rows += len(want)
    # ⛔ NAMED, NOT SKIPPED. A live `source=gate` row is not derivable from a walk
    # — it came from the merge gate's own readings — so it is returned for the
    # caller to PRINT, rather than quietly excluded from a green sentence.
    live = [t for t in tags if not t.startswith("backfill:")]
    return bad, checked, live, tags, n_rows


def verify_ledger(want, ledger, tag, digest):
    """[discrepancy, ...] — empty iff the tagged rows ARE their own derivation.

    `want` is {base: (head, {unit: allowance})}, keyed the way `load_ledger`
    keys, because the two dicts are joined. ⛔ A caller that builds `want` with
    its own key shape is a duplicate born in agreement — it matches on the day
    it is written and misses silently on the next re-key.
    [[feedback-a-duplicate-born-in-agreement]]"""
    have = {k: r for k, r in ledger.items() if r.get("source") == tag}
    bad = []
    for base, (head, alw) in sorted(want.items()):
        got = have.get(base)
        if got is None:
            bad.append(f"   {base[:9]}→{head[:9]}  ABSENT from the ledger")
            continue
        if got.get("budget_digest") != digest:
            bad.append(f"   {base[:9]}→{head[:9]}  priced against registry "
                       f"{got.get('budget_digest')}, this run reads {digest}")
        if got.get("head") != head:
            bad.append(f"   {base[:9]}→{head[:9]}  head: ledger "
                       f"{str(got.get('head'))[:9]} vs derived {head[:9]}")
        for u in sorted(set(alw) | set(got["allowance"])):
            a, b = alw.get(u), got["allowance"].get(u)
            if a is None or b is None or abs(a - b) > 1e-9:
                bad.append(f"   {base[:9]}→{head[:9]}  {u}: ledger {b} vs "
                           f"derived {a}")
    for base in sorted(set(have) - set(want)):
        bad.append(f"   {base[:9]}→{str(have[base].get('head'))[:9]}  in the "
                   f"ledger under {tag} but not a step of that walk")
    return bad


def allowances_for(base_units, default_ms, budgets, floor):
    """{unit: allowance ms} for ONE step, at that step's OWN base reading."""
    return {u: kd.effective(budgets.get(u, default_ms), ms, floor)
            for u, ms in base_units.items()}


# ══════════════════════════════════════════════════════════════════════════════
# THE WINDOW
# ══════════════════════════════════════════════════════════════════════════════
def window_steps(anchor, head, repo=ROOT):
    """[(base, head), ...] — the first-parent steps from anchor to head."""
    out = kd.git("rev-list", "--first-parent", "--reverse", f"{anchor}..{head}", cwd=repo)
    revs = [r for r in out.splitlines() if r.strip()]
    if not revs:
        refuse(f"⛔ no commits between {anchor[:9]} and {head[:9]}. A window of zero "
               f"batches has nothing to accumulate; this gate is not the per-batch "
               f"gate and must not stand in for it.")
    chain = [kd.git("rev-parse", anchor, cwd=repo)] + revs
    return [(chain[i], chain[i + 1]) for i in range(len(chain) - 1)]


# ══════════════════════════════════════════════════════════════════════════════
# THE GAP — WHAT THE LEDGER DOES NOT COVER, AND WHY IT IS NOT ONE NUMBER
# ══════════════════════════════════════════════════════════════════════════════
# ⛔⛔ BUILT 2026-09-06 (D164) BECAUSE THE `--no-ff` LANDING RITUAL IS A
# DISCIPLINE, AND A GATE WHOSE PRECONDITION IS A DISCIPLINE IS SWITCHED OFF BY
# THE FIRST HEAD WHO FORGETS. Fast-forwarding a batch costs nothing visible: the
# tests pass, the merge gate passes, the bank reads clean, and the ONLY thing
# that would report the new hole is the drift gate — which the hole disables.
# batch 36 was fast-forwarded by a head that had just written the fix down.
# [[feedback-a-gate-whose-precondition-is-a-discipline]]
#
# ⭐⭐ AND THE SPLIT IS THE POINT, NOT THE TOTAL. "The gap is 51 commits" was the
# inherited framing and it prices a backfill at 51 profiling runs — hours. It is
# THREE populations (measured 09/06 at `79bb658`, anchor `144e9a3`):
#
#     51 steps have no row.  Of those:
#        5  change a `.lean` file          ⇐ batches 23, 34, 35, 36a, 36b.
#                                            These need a REAL measurement.
#        5  change no `.lean` but DO change `kernel_cost.py` or the budget
#           registry                       ⇐ they move the READING or the
#                                            ALLOWANCE without moving the code,
#                                            so "nothing to price" is false here.
#       41  change none of the above       ⇐ the exemption candidate, and it is
#                                            a candidate, not a conclusion.
#
# ⇒ 🔑 **A TOTAL CANNOT SEE ITS PARTS**: the backfill is 5 profiling runs and a
# stated argument, not 51 profiling runs. [[feedback-a-total-cannot-see-its-parts]]
# ⛔ THE THIRD BUCKET IS NOT EXEMPTED HERE. This function REPORTS it; nothing in
# this file treats it as zero, because "a docs commit cannot change kernel time"
# is an argument someone still has to write and gate.
# [[feedback-the-burden-is-on-the-departure]]
# ⛔⛔ `lean-toolchain` AND `lake-manifest.json` WERE ADDED 09/06 (D171) AND THEY
# WERE THE HOLE. A toolchain bump changes EVERY unit's reading and touches no
# `.lean` file, so under the two-name list it fell to the exemption bucket — the
# one direction nobody polices. No step in the current window touches either, so
# this corrects a LATENT hole rather than a live miscount, and the bucket counts
# below are unchanged by it. That is the point: it was exempt by DEFAULT, and a
# default is not an argument. [[feedback-a-declared-list-inherits-its-default]]
# ⛔⛔ AND THE SAME HOLE AGAIN, ONE FILE OVER, FOUND 2026-09-10 WHILE LANDING D192.
# The bucket's own sentence is "moves the READING **or the ALLOWANCE** without
# moving the code" — and `scripts/kernel_delta.py` is where the ALLOWANCE is
# COMPUTED (`effective()`, `K_SIGMA`, `three_way`). It was matched instead by the
# `scripts/` exemption, whose stated reason is that such a script "can reach a
# reading only by REGENERATING a `.lean` file". That reason is TRUE of
# `check_private_paths.py` and FALSE of the gate itself: it reaches no reading
# and decides every verdict.
# ⇒ 🔑 AN ALLOWLIST RULE WHOSE ARGUMENT IS SOUND CAN STILL CATCH A FILE THE
#   ARGUMENT DOES NOT COVER, and the rule then reads as though someone had
#   considered that file. Checking the REASON against each member is a different
#   act from checking that a member matched.
# `scripts/kernel_ceilings.txt` joins for a reason that is NEW as of D192: the
# delta gate's new-unit arm now reads it as an allowance, which it never did
# before — so this entry is not a missed hole, it is a consequence of that commit
# and lands with it. [[feedback-naming-a-defect-is-not-finding-its-siblings]]
PROFILER_PATHS = ["scripts/kernel_cost.py", "scripts/kernel_delta_budget.txt",
                  "scripts/kernel_delta.py", "scripts/kernel_ceilings.txt",
                  "lean-toolchain", "lake-manifest.json"]

# ══════════════════════════════════════════════════════════════════════════════
# THE EXEMPTION ARGUMENT — AN ALLOWLIST, BECAUSE THE OTHER SHAPE IS A DEFAULT
# ══════════════════════════════════════════════════════════════════════════════
# ⛔⛔ THE BUCKET USED TO BE `else:` — "changes no `.lean` and none of the two
# profiler paths" — and an `else` is not an argument, it is whatever is left. Its
# gaps ALL fall to "exempt", which is the direction that reports no work. A path
# nobody had thought of (a toolchain pin, a vendored input, a new generated
# artifact) was exempt the moment it existed, silently, and the only instrument
# that would have said so was this one.
#
# ⇒ THE DEFAULT IS INVERTED. A step is exempt only when EVERY path it touches is
# matched by a rule below WITH A REASON. Anything unmatched lands in
# `unclassified`, which is NOT exempt and which REFUSES — once, until a human
# writes the rule. The ceiling for it is zero and there is no ratchet, because
# the correct number of un-argued exemptions is none.
#
# ⭐ AND THE CLASSIFIER'S ORDER DOES HALF THE WORK. `*.lean` is tested FIRST, so
# no rule here can ever see a `.lean` file — including a GENERATED one. That is
# what makes the `scripts/*.py` rule sound: a gate or an analyser can only reach
# a kernel-time reading by regenerating a `.lean`, and the regeneration is itself
# a `.lean` diff this classifier has already bucketed. The rule below states that
# rather than assuming it.
EXEMPT_RULES = [
    ("docs/", "a record or a document. `lake` reads nothing under docs/, and a "
              "`.lean` under it would have been bucketed as `.lean` first."),
    (".github/", "chooses WHICH gates run. A workflow file is not an input to "
                 "`lake` and cannot move an elaboration reading."),
    (".githooks/", "a commit-message scrub. Never read by `lake`."),
    # ⛔ ADDED 2026-12-19 (D632), BEFORE the `scripts/` rule on purpose. That rule's own warning is that its
    # argument does not cover a script that carries the ALLOWANCE, and this file decides a verdict, so it gets its
    # own argument rather than being caught by one written for gates and analysers.
    ("scripts/delta_accept.txt", "per-unit acceptances of ONE step's per-batch CI reds at its window (D632). It "
                                 "carries no number: the cap is k / 1.185 x the allowance `kernel_delta_budget.txt` "
                                 "already gives, and a line applies only at its own base. It moves no reading and "
                                 "no ledger allowance: rows are written by `--record` from the budget file, which "
                                 "never reads this one. A `.lean` would have been bucketed first."),
    ("scripts/delta_accept.py", "the reader of scripts/delta_accept.txt (D632): it decides two CI jobs' exit "
                                "codes at one base and is read by neither `lake` nor `kernel_cost`, so it cannot "
                                "move a reading or a ledger row."),
    ("scripts/", "a gate or an analyser. Such a script can reach a reading only "
                 "by REGENERATING a `.lean` file, and that regeneration is itself "
                 "a `.lean` diff, bucketed first. ⚠️ THAT ARGUMENT DOES NOT COVER "
                 "the scripts that carry the READING or the ALLOWANCE themselves, "
                 "which is why they are bucketed ABOVE this rule and are NOT "
                 "exempt — derived, never retyped: "
                 + ", ".join(x for x in PROFILER_PATHS if x.startswith("scripts/"))
                 + "."),
    # ⛔ ADDED 2026-09-09, BY THE GATE REFUSING. `CLAUDE.md` is this repo's project
    # instruction file — prose read by a Claude session at boot and by nothing in
    # the build. It was the FIRST unargued path this window ever carried, and the
    # gate did exactly what it was built to do: refuse once, name the path, and
    # wait for a human to argue it rather than widening an `else`. Recorded as the
    # rule's provenance because "the gate went red and I added a rule" and "the
    # gate went red and I loosened it" look identical in a diff.
    ("CLAUDE.md", "the seat's project instructions. Prose: read by a session at "
                  "boot, never by `lake`, and it declares no build input."),
    ("README.md", "prose."),
    ("PROVENANCE.md", "prose."),
    ("TRUSTBASE.md", "prose."),
    (".gitignore", "inert."),
    # ⛔ ADDED 2026-09-13, BY THE GATE REFUSING — the third unargued path to arrive this way.
    # Landed for the Zenodo deposit (council B②): Zenodo reads it when archiving a GitHub
    # release and GitHub renders it as "Cite this repository".
    ("CITATION.cff", "citation metadata for the archival deposit. Read by Zenodo at release "
                     "time and by GitHub's citation widget; never by `lake`, and it declares "
                     "no build input. ⚠️ The exemption is about ELABORATION READINGS only — "
                     "this file is emphatically NOT inert to the PUBLISHED RECORD, since its "
                     "contents become a DOI-cited record that cannot be withdrawn."),
    # ⛔ ADDED 2026-09-12, BY THE GATE REFUSING — the second unargued path this window
    # has carried. `d7dbd58` opened `paper/` (D215) and this job's selftest went red on
    # the real window; the local preflight did not run the selftest, so the refusal was
    # met in CI, after the push.
    ("paper/", "the paper's LaTeX source, bibliography and README. Read by a TeX "
               "engine, never by `lake`; a `.lean` under it would have been bucketed "
               "as `.lean` first."),
    # ⛔ ADDED 2026-09-17, BY THE GATE REFUSING — the fourth unargued path. `hwprobe/` (D266)
    # is the x86-64 referee: C, assembly, Python and Lisp, run by its own workflow on a hosted
    # runner and by ACL2 here. The local preflight met the refusal before the push, this time.
    # ⛔ ADDED 2026-10-20, BY THE GATE REFUSING — the fifth unargued path, three files at once. The prose-claim
    # gate (council 2026-10-20 ruling 1b, scripts/check_prose_lean.py, which the `scripts/` rule already covers)
    # keeps its data at the repository root: sentence-hash records, an accepted-debt baseline and a ledger list.
    # Each is read by that script and by nothing else; none is a `.lean`, none is read by `lake`.
    (".prose-lean-reads", "data read only by scripts/check_prose_lean.py: claim records (sentence hash, Lean "
                          "declaration, statement hash, author, reader). Never read by `lake`."),
    (".prose-lean-baseline", "data read only by scripts/check_prose_lean.py: the accepted-debt claim hashes. "
                             "Never read by `lake`."),
    (".prose-lean-ledgers", "data read only by scripts/check_prose_lean.py: path prefixes counted and not gated. "
                            "Never read by `lake`."),
    ("hwprobe/", "the x86-64 hardware referee (D266): C, assembly, Python and Lisp built by a C "
                 "compiler or run by ACL2, never by `lake`; a `.lean` under it would have been "
                 "bucketed as `.lean` first."),
    # ⛔ ADDED 2026-11-16, BY THE GATE REFUSING — the sixth unargued path (x86lean #196, found by
    # kent from CI's red selftest). `artifact/` is the CAV 2027 artifact (row 63): a Dockerfile, its
    # README, two shell drivers and the main-table splitter.
    ("artifact/", "the CAV artifact's packaging: a Dockerfile, a README and the drivers a reviewer "
                  "runs. The Dockerfile COPIES the repository into an image and runs `lake` THERE, "
                  "on that copy; nothing under artifact/ is read by `lake` in this tree, and no "
                  "`.lean`, lakefile or manifest names it. Running `lake` inside the image measures "
                  "the same sources under another host's conditions; it does not change what the "
                  "sources are. A `.lean` under it would have been bucketed as `.lean` first."),
]


def _touches_list_has(path):
    """PROFILER_PATHS membership, as a function so an arm can assert it without
    re-typing the list — a second copy of a roster is a duplicate born in
    agreement. [[feedback-a-duplicate-born-in-agreement]]"""
    return path in PROFILER_PATHS


def exempt_reason(path):
    """The stated reason this path cannot move a kernel-time reading, or None."""
    for prefix, why in EXEMPT_RULES:
        if path == prefix or (prefix.endswith("/") and path.startswith(prefix)):
            return why
    return None


# ⭐ D765: WHAT A FULL SHA NAMES NEVER CHANGES, so a question about it is asked of git once in a run. The self-test asked 41,000 (7 minutes); most were the
# same few again, one walk after another. Only a sha of 40 digits is remembered: HEAD, a branch, `x^` and a short sha are asked each time, for they move or
# may come to name another commit. An answer of None ("unreadable") is not remembered either.
_ANSWERS = {}


def once(fn):
    """`fn(rev…, repo=ROOT, …)`, remembered where every revision it is given is a full sha. `revs`: how many of its first arguments are revisions."""
    revs = fn.__code__.co_varnames[:fn.__code__.co_argcount].index("repo")

    @functools.wraps(fn)
    def ask(*a, **k):
        named = [x for x in a[:revs] if isinstance(x, str)]
        key = (fn.__name__, tuple(tuple(x) if isinstance(x, list) else frozenset(x) if isinstance(x, set) else x for x in a), tuple(sorted(k.items())))
        if len(a) < revs or not all(re.fullmatch(r"[0-9a-f]{40}", x) for x in named):
            return fn(*a, **k)
        if _ANSWERS.get(key) is None:
            _ANSWERS[key] = fn(*a, **k)
        return _ANSWERS[key]
    return ask


# ⛔ ROW 87: `--no-renames` on every changed-path diff here and in kernel_delta / kernel_delta_history. A rename-following
# diff lists only a renamed file's NEW name, so a `.lean` moved to a docs path vanished from every "touches a .lean?" test.
@once
def _changed_paths(base, head, repo=ROOT):
    return [p for p in kd.git("diff", "--name-only", "--no-renames", base, head, cwd=repo).split("\n")
            if p.strip()]


@once
def _is_ancestor(lo, hi, repo=ROOT):
    """True, False, or None where git could not say (row 549: rc 128, a commit that this clone does not have). A caller that asks for a Yes reads None as a No."""
    return {0: True, 1: False}.get(subprocess.run(["git", "merge-base", "--is-ancestor", lo, hi], cwd=repo, capture_output=True).returncode)


@once
def _touches(base, head, paths, repo=ROOT):
    return bool(kd.git("diff", "--name-only", "--no-renames", base, head, "--", *paths, cwd=repo).strip())


# ══════════════════════════════════════════════════════════════════════════════
# AN EXECUTABLE ROOT THE PROFILER NEVER READS (2026-11-06, paris, on systems' Q3 at #176)
# ══════════════════════════════════════════════════════════════════════════════
# `*.lean` is bucketed FIRST (D171), so no EXEMPT_RULES entry can reach a `.lean` file,
# and that is right for every `.lean` the profiler reads or that one of them imports.
# It is WRONG for exactly one shape. `Main.lean` (x86lean-diff) and `AxiomGate.lean`
# (x86lean-axioms) are `[[lean_exe]]` roots. `kernel_cost.modules()` does not list them,
# and no library module imports them. A step that changes only such a file cannot move
# a reading. It still had to buy a full K2 (dd5a67c / D367: 12 passes on katmai, ~2 h,
# verdict ms rc 0) to record a row whose readings were byte-identical inputs on both sides.
# Two more are queued: #176 (row 130's compareRecs index) and the acl2#2067 oracle re-pin.
#
# ⇒ THE RULE IS DERIVED AT BOTH REVISIONS, NEVER A LITERAL. A path qualifies only if ALL
# of these hold at the base AND at the head:
#   (1) it is the `root` of a `[[lean_exe]]` in that revision's `lakefile.toml`;
#   (2) `kernel_cost.modules()`, run over that revision's file list, does not list it;
#   (3) no tracked `.lean` file in that revision imports its module.
# Any condition unreadable (no lakefile, no tomllib, a parse error) ⇒ None ⇒ the
# `.lean` bucket, the conservative direction. [[feedback-widening-a-gate-needs-a-second-source]]
# SCOPE: `gap()`, the ledger's missing-row count, and since row 390 (D650 §2) the two delta
# jobs too: `kernel_delta.null_pair_reason` asks this predicate, so such a pair is not measured.
# (Until then the job measured it as "a free null-model control". On #292 that cost 13
# runner-hours and a red on noise.)
def _tree_paths(rev, repo=ROOT):
    return [p for p in kd.git("ls-tree", "-r", "--name-only", "--full-tree", rev,
                              cwd=repo).split("\n") if p.strip()]


def _profiled_at(paths):
    """`_profiled` over the `.lean` files of the list, each list of them once in a run (D765)."""
    key = ("_profiled", kd.kernel_cost.modules, tuple(p for p in paths if p.endswith(".lean")))
    if key not in _ANSWERS:
        _ANSWERS[key] = _profiled(key[2])
    return _ANSWERS[key]


def _profiled(paths):
    """`kernel_cost.modules()` over a revision's file list. The function globs the
    current directory, so it runs in a scratch dir holding EMPTY files at the same paths.
    That way the list comes from the profiler's own code, not from a copy of its globs."""
    d = tempfile.mkdtemp(prefix="x86lean-profiled-")
    here = os.getcwd()
    try:
        for p in paths:
            if p.endswith(".lean"):
                full = os.path.join(d, p)
                os.makedirs(os.path.dirname(full) or d, exist_ok=True)
                open(full, "w", encoding="utf-8").close()
        os.chdir(d)
        return set(kd.kernel_cost.modules())
    finally:
        os.chdir(here)
        import shutil
        shutil.rmtree(d, ignore_errors=True)


@once
def _exe_roots_at(rev, repo=ROOT):
    """{path} of every `[[lean_exe]]` root in `rev`'s lakefile.toml, or None if unreadable."""
    # ⛔ NOT `kd.git`: it EXITS on a git failure (rc 2), and a revision with no lakefile.toml
    # must read "unreadable ⇒ None ⇒ `lean`", never refuse the whole gap. Found by the D390
    # fixture repo, which has no lakefile: three of its arms read REFUSED with kd.git here.
    r = subprocess.run(["git", "show", f"{rev}:lakefile.toml"], cwd=repo,
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None
    try:
        import tomllib
        cfg = tomllib.loads(r.stdout)
    except Exception:
        return None
    roots = set()
    for exe in cfg.get("lean_exe", []):
        r = exe.get("root")
        if not isinstance(r, str) or not r:
            return None
        roots.add(r.replace(".", "/") + ".lean")
    return roots


@once
def _imported_at(rev, repo=ROOT):
    """{module} named by any `import` line of any tracked `.lean` in `rev`.
    ⛔ Parsed in Python. `git grep -E '\\b…'` matches nothing on this git (fleet map),
    so no word boundary is asked of git. None where git could not read `rev` (row 549): rc 1 says that no line has the word."""
    r = subprocess.run(["git", "grep", "-h", "-e", "import", rev, "--", "*.lean"], cwd=repo, capture_output=True, text=True)
    if r.returncode not in (0, 1):
        return None
    out = r.stdout
    mods = set()
    for ln in out.splitlines():
        toks = ln.split("--", 1)[0].split()
        # ⛔ The toolchain's module system writes `public import M`, `private import M`,
        # `meta import M` and `public meta import M` after a `module` header. A parser
        # that keeps only `toks[0] == "import"` reads those as NO import, so condition (3)
        # passes falsely and an IMPORTED exe root is exempted: the unsafe direction
        # (paper's read of #177). Strip the leading modifiers, then require `import`.
        i = 0
        while i < len(toks) and toks[i] in _IMPORT_MODIFIERS:
            i += 1
        if i < len(toks) and toks[i] == "import":
            mods.update(t for t in toks[i + 1:] if t not in _IMPORT_MODIFIERS | {"all"})
    return mods


_IMPORT_MODIFIERS = frozenset({"public", "private", "meta"})


def unprofiled_root_at(path, rev, repo=ROOT, _memo=None):
    """True when, at `rev`, this `.lean` path is a `[[lean_exe]]` root, absent from
    kernel_cost.modules() and imported by no `.lean`: no profiled unit reads it.
    ⭐ THE ONE PREDICATE: `unprofiled_root_reason` (the classifier, per step) asks it
    at both revisions and `reading_tree(..., version=2)` (the digest, per revision)
    asks it at one, so the two can never disagree about which files are argued away
    — the disagreement #176 exposed under v1 (paper @98,704,190)."""
    if not path.endswith(".lean"):
        return False
    memo = _memo if _memo is not None else {}
    if ("roots", rev) not in memo:          # the cheap condition first: most `.lean` paths stop here
        memo[("roots", rev)] = _exe_roots_at(rev, repo)
    roots = memo[("roots", rev)]
    if roots is None or path not in roots:
        return False
    if ("deep", rev) not in memo:
        memo[("deep", rev)] = (_profiled_at(_tree_paths(rev, repo)), _imported_at(rev, repo))
    profiled, imported = memo[("deep", rev)]
    return imported is not None and not (path in profiled or kernel_mod_name(path) in imported)


def unprofiled_root_reason(path, base, head, repo=ROOT, _memo=None):
    """Why this `.lean` path cannot move a reading at base→head, or None."""
    memo = _memo if _memo is not None else {}
    if not all(unprofiled_root_at(path, rev, repo, memo) for rev in (base, head)):
        return None
    return (f"a `[[lean_exe]]` root at both revisions, absent from kernel_cost.modules() "
            f"at both, and imported by no `.lean` at either: no profiled unit reads `{kernel_mod_name(path)}`")


def kernel_mod_name(path):
    return kd.kernel_cost.mod_name(path)


# ⛔⛔ THE JOIN WAS ON `base` ALONE, AND `head` WAS WRITTEN AND NEVER READ (D171).
# `gap()` said `if b in ledger: continue`, so ANY row whose base sat on the chain
# closed that base's step no matter what span it had actually priced. The path
# that produces a wrong one is the path this file's own usage line recommends:
# `--backfill` rows the CONSECUTIVE pairs of a walk's `order`, and the five-step
# backfill it reports is FOUR DISJOINT SPANS, so a single walk over all nine
# commits would write four correct rows and three bogus ones — whose bases are
# real chain commits, so the gap would have read CLOSED.
# [[feedback-a-join-on-a-lossy-key]]
#
# ⭐⭐ AND THE FIRST VERSION OF THIS CHECK WAS WRONG, WHICH IS HOW THE RULE BELOW
# GOT ITS SHAPE. Requiring `rec["head"] == h` refused TWO rows already in the
# committed ledger — and the object refuted the check, not the rows. The `--no-ff`
# landing ritual measures the BRANCH TIP and then writes the row INSIDE the merge
# commit, so the row's head is the merge's SECOND parent and the chain's child is
# the merge itself. Their trees are not equal either: they differ by exactly the
# ledger row the ritual just wrote.
# ⇒ 🔑 THE INVARIANT IS NOT THE COMMIT AND NOT THE TREE, IT IS THE READING. A
# reading is a function of the `.lean` sources and of the profiler; a row prices
# this step if what separates its head from the chain's child cannot move either.
# Measured on the real ledger: 11 rows name the child exactly, 2 are the ritual's
# shape, and the diff in both is `docs/delta-allowance-ledger.jsonl` alone.
# [[feedback-the-burden-is-on-the-departure]] [[feedback-inherited-diagnosis-is-a-hypothesis]]
def records_step(rec, base, head, repo=ROOT):
    """Does this ledger row price the step `base` → `head`?"""
    rh = rec.get("head")
    if not isinstance(rh, str) or not rh:
        return False
    if rh == head:
        return True
    # the ritual's shape, and NOT a general licence. The row's head must sit
    # INSIDE the step: at or after the base, and at or before the chain's child.
    # ⛔ THE LOWER BOUND WAS MISSING and a row whose head is a commit BEFORE its
    # own base was ACCEPTED — it would claim to price `base → child` off a
    # measurement taken from a point earlier than `base` entirely. Not reachable
    # from either shipped writer (`--backfill` uses order[i+1], `--record` uses
    # the run's own head_rev), which is exactly why it would have sat here: the
    # join is what DECIDES whether a row counts, so it must reject an incoherent
    # row rather than rely on today's writers never producing one.
    for lo, hi in ((base, rh), (rh, head)):
        if not _is_ancestor(lo, hi, repo):
            return False
    # ... and nothing between them may move a reading.
    return not _touches(rh, head, ["*.lean"] + PROFILER_PATHS, repo)


def gap_anchor(ledger, head="HEAD", repo=ROOT):
    """The EARLIEST ledger base that is on head's first-parent chain, or None.

    ⛔ Derived from the chain, never named by hand: an anchor written as a
    literal is a stale literal in the one check that measures staleness."""
    chain = kd.git("rev-list", "--first-parent", head, cwd=repo).split()
    idx = [i for i, r in enumerate(chain) if r in ledger]
    return chain[max(idx)] if idx else None


# ⭐ D372 — A ROW SLIDES ACROSS A SPAN THAT MOVES NO READING. The row is keyed on
# `base`, and a PR's base is the master tip it was measured on; when master moves
# under it by a commit that touches no reading input, the PR rebases, its step
# becomes `b → h` with a new `b`, and the row no longer matches — while the old
# base, still on the chain, now leads to an unrelated merge and is refused as a
# WRONG row (kent's red on #142, 2026-10-30). Measured: 4 of the last 5 master
# moves that forced a re-measure touched no reading input (#105 #107 #143 #144),
# each a 2–3 h K2 re-reading a number that could not have moved.
# ⇒ By this file's own invariant (records_step: "it is the READING"), the row
# prices `b → h` when b's reading inputs equal its base's and h's equal its
# head's. ⛔ The head is the PRE-REBASE commit, which a CI clone does not have, so
# the comparison is against DIGESTS the row carries, written by `--record` while
# both commits existed. A row without them never slides; it is refused as before.
# ⛔ THE SET IS THE CLASSIFIER'S INVERTED DEFAULT, NOT `*.lean` + PROFILER_PATHS, and
# the first draft of this function was the narrow one: it left `lakefile.toml` out,
# which `kernel_delta.py` itself names as moving "every reading in the tree" (its
# `[leanOptions]`), so a master move editing it would have slid a stale reading
# under a green stamp (the helm's WRONG-IF on D372). A path is a reading input
# unless EXEMPT_RULES states why it is not — the same rule `gap()` and
# `kernel_delta.null_pair_reason` apply — so a path added tomorrow is counted
# until someone argues it out. [[feedback-a-declared-list-inherits-its-default]]
READING_INPUTS = ("PROFILER_PATHS (" + ", ".join(PROFILER_PATHS) + ") and every tracked "
                  "path EXEMPT_RULES gives no reason for (every `.lean`, `lakefile.toml`, ...)")


def reading_input(path):
    # ⛔ `.lean` FIRST, as the step classifier does (paper's LOW on #196, @104,701,504): `exempt_reason` matches by
    # PREFIX, so without this a `.lean` under docs/, scripts/, paper/, artifact/ ... was left out of the digest while
    # READING_INPUTS says "every `.lean`". No revision in the history carried such a file (79 `.lean` paths ever, 0
    # under an exempt prefix, censused 2026-11-16), so no digest already recorded changes and READING_V stays 2.
    return path.endswith(".lean") or path in PROFILER_PATHS or exempt_reason(path) is None


# ⭐ READING DIGEST VERSIONS (systems, 2026-11-07; paper's REC (2) @98,704,190). v1 hashed every
# reading input, so a step the classifier files `neither` because its only `.lean` is an unprofiled
# `[[lean_exe]]` root (#176: Main.lean) still MOVED the digest and orphaned every row keyed before it.
# v2 leaves out exactly the files `unprofiled_root_at` argues away at that revision. A row records the
# version it was keyed with (`reading_v`; absent = 1) and is compared ONLY with a digest of that version,
# so no row already in the ledger changes meaning and none has to be re-read.
READING_V = 2


@once
def reading_tree(rev, repo=ROOT, *, version):
    """sha256/16 of every reading input at `rev` (READING_INPUTS), as `git ls-tree`
    names them (mode, blob, path). version=2 also leaves out every `.lean` that
    `unprofiled_root_at` argues away at `rev`; version=1 is the D372 digest.
    ⛔ `version` IS REQUIRED, KEYWORD-ONLY (paper's NIT on #182): a default let the older D372/D390 arms write v2
    digests into unstamped rows, which are read as v1 — the exact row `stamp_readings` exists to forbid. Every
    caller now says which digest it means."""
    if version not in (1, 2):
        refuse(f"⛔ reading_tree: unknown digest version {version!r} (known: 1, 2)")
    out = kd.git("ls-tree", "-r", "--full-tree", rev, cwd=repo)
    keep, memo = [], {}
    for ln in out.splitlines():
        path = ln.split("\t", 1)[-1]
        if not reading_input(path):
            continue
        if version == 2 and unprofiled_root_at(path, rev, repo, memo):
            continue
        keep.append(ln)
    return hashlib.sha256("\n".join(sorted(keep)).encode()).hexdigest()[:16]


def stamp_readings(row, base, head, repo=ROOT):
    """D372 + v2: the digests that let a row slide, AND the version they were taken at — one act, so a row can never
    carry v2 digests read as v1 (it would never slide, and nothing would say why). `--record` calls this."""
    row["base_reading"] = reading_tree(base, repo, version=READING_V)
    row["head_reading"] = reading_tree(head, repo, version=READING_V)
    row["reading_v"] = READING_V
    return row


def row_reading_v(row):
    """The digest version a row was keyed with: its `reading_v`, or 1 for every row written before v2."""
    return row.get("reading_v", 1)


def effective_ledger(ledger, steps, repo=ROOT, tip=None, out_of_tip=None):
    """({base: row}, [(row_base, b, h)]) — the ledger with each SLID row moved from
    its own base to the step it prices. A row slides only when it does not record
    its own step, carries both digests, and a step with no row of its own matches
    them. An on-chain row slides only to a LATER step; an off-chain row (D390: its
    base is no step of the walk — a stacked PR's, an abandoned PR's, a pre-rebase
    row's) may take ANY step, the window's first included. An unmatched row stays
    where it was, so `gap()` refuses it — and if a slide has already taken its
    base's step, it is REFUSED here, because restoring it would overwrite the slid
    row and silence its own WRONG-row refusal (paper's LIMIT 1 on D390).
    `out_of_tip` (D546, row 253), if a list: an unmatched row whose base digest is
    `tip`'s prices the step OUT of the tip, which this walk lacks; it is appended
    as (row_base, tip) and left out of the ledger, never restored and refused.
    Only `used_on()` passes it (below); every other walk keeps the refusal."""
    eff, slid, pending, memo = dict(ledger), [], [], {}

    def rt(rev, v=1):
        if (rev, v) not in memo:
            memo[(rev, v)] = reading_tree(rev, repo, version=v)
        return memo[(rev, v)]
    # ⭐ D390: a row whose base is on NO step of this walk (a stacked PR measured from the PR below it, whose head a
    # `--no-ff` merge leaves off the first-parent chain) starts in the slide set too, by the same two digests.
    chain = {b for b, _ in steps}
    for k in [k for k, r in eff.items() if k not in chain and r.get("base_reading") and r.get("head_reading")]:
        pending.append(eff.pop(k))
    for b, h in steps:
        rec = eff.get(b)
        if rec is not None:
            if records_step(rec, b, h, repo):
                continue
            if rec.get("base_reading") and rec.get("head_reading"):
                pending.append(rec)
                del eff[b]
        if b in eff:
            continue
        for r in pending:
            v = row_reading_v(r)
            if r["base_reading"] == rt(b, v) and r["head_reading"] == rt(h, v):
                pending.remove(r)
                eff[b] = r
                slid.append((r["base"], b, h))
                break
    taken = {b for _, b, _ in slid}
    for r in pending:
        # ⭐ D546 (row 253): THE ROW A PR CARRIES FOR ITS OWN LANDING. A window row recorded on a branch has a base on
        # master's chain and prices the PR's merge onto master's tip. While master stands at that base, the base is
        # the walk's TIP and starts no step, so the row is restored harmlessly; once master moves (#266: d47f1c5 →
        # fed473f, no reading input changed), the base starts a step of master's walk and `gap()` refused the row as
        # WRONG, though it prices the step master's walk does not contain yet. Named here, not restored: its digests
        # are still judged where that step exists (the PR's merge walk, `gap()` with no `out_of_tip`, which refuses
        # it there if it does not slide onto the merge). Checked before `taken`: a named row is not restored, so it
        # overwrites no slid row.
        if out_of_tip is not None and tip is not None and r["base_reading"] == rt(tip, row_reading_v(r)):
            out_of_tip.append((r["base"], tip))
            continue
        if r["base"] in taken:
            refuse(f"⛔ ledger row for base {str(r['base'])[:9]} names head {str(r.get('head'))[:9]}, which records "
                   f"no step and slides to none, while another row slid onto that base's step (D390). Restoring it "
                   f"would overwrite the slid row and hide this WRONG row; delete it or re-measure it.")
        eff[r["base"]] = r
    return eff, slid


def gap(ledger, head="HEAD", repo=ROOT, slid=None, out_of_tip=None):
    """(anchor, steps, {bucket: [(base, head)]}) — the unrecorded first-parent
    steps, split by what a missing row actually costs. `slid`, if a list, gets
    the D372 slides, so a caller can print them beside its verdict. `out_of_tip`
    (D546), if a list, gets the rows that price the step out of `head` (see
    `effective_ledger`); None keeps the refusal, and only `used_on()` passes one."""
    anchor = gap_anchor(ledger, head, repo)
    if anchor is None:
        refuse(f"⛔ no ledger row's `base` is on {head}'s first-parent chain, so "
               f"there is no anchor to measure a gap from. A ledger disjoint from "
               f"the branch it prices is not an empty gap — it is a wrong ledger.")
    steps = window_steps(anchor, head, repo)
    ledger, moved = effective_ledger(ledger, steps, repo, tip=steps[-1][1], out_of_tip=out_of_tip)
    if slid is not None:
        slid.extend(moved)
    targets = {b for _, b, _ in moved}
    out = {"lean": [], "profiler": [], "neither": [], "unclassified": []}
    for b, h in steps:
        # ⛔⛔ THE JOIN IS ON `base` AND `head`, NOT ON `base` ALONE (D171). This
        # read `if b in ledger: continue`, so a row whose `base` sits on the chain
        # marked its step recorded NO MATTER WHAT ITS `head` SAID — the `head`
        # field was written, stored, and never read. That is a join on a lossy
        # key: it prices one step with another's allowance and reads as an
        # ordinary row.
        # ⛔ AND THE PATH THAT PRODUCES IT IS THE ONE THIS FILE ASKS A HEAD TO
        # WALK. `--backfill` rows the CONSECUTIVE pairs of a walk's `order`, so a
        # walk covering four disjoint spans of the chain (which is exactly the
        # shape of the five-step backfill this gate reports) writes a correct row
        # for each span AND a bogus row across each gap between them. The bogus
        # rows' bases are real chain commits, so under the old join they closed
        # steps nobody measured — and the gap gate would have reported the
        # backfill complete. [[feedback-a-join-on-a-lossy-key]]
        rec = ledger.get(b)
        if rec is not None:
            if b in targets or records_step(rec, b, h, repo):
                continue
            refuse(f"⛔ ledger row for base {b[:9]} names head "
                   f"{str(rec.get('head'))[:9]}, which is neither this base's "
                   f"first-parent child {h[:9]} nor a commit reachable from it "
                   f"that differs only in the record. The row prices a span that "
                   f"is not this step — a WRONG row, not a recorded one. A "
                   f"`--backfill` walk whose `order` jumps between disjoint spans "
                   f"writes exactly this; backfill ONE CONTIGUOUS SPAN PER WALK. "
                   f"(D372: it slides to no later step either — "
                   + ("no step's reading inputs match its digests)"
                      if rec.get("head_reading") else
                      "it carries no reading digests, so it cannot)"))
        # ⭐ 2026-11-06: a `.lean` that is an unprofiled executable root is argued per
        # step by `unprofiled_root_reason`; every OTHER `.lean` still decides the bucket.
        memo = {}
        changed = _changed_paths(b, h, repo)
        lean = [p for p in changed if p.endswith(".lean")]
        if any(unprofiled_root_reason(p, b, h, repo, memo) is None for p in lean):
            out["lean"].append((b, h))
        elif _touches(b, h, PROFILER_PATHS, repo):
            out["profiler"].append((b, h))
        else:
            # ⛔ EVERY path must be argued, not merely the step. One unrecognised
            # file in an otherwise-documentary commit is exactly the shape the
            # `else` used to swallow.
            unknown = [p for p in changed
                       if exempt_reason(p) is None and not p.endswith(".lean")]
            (out["neither"] if not unknown else out["unclassified"]).append((b, h))
    return anchor, steps, out


# ⭐ STATUS-paris row 134 (D439 §1) — THE LEDGER'S ROWS, PARTITIONED, NOT COUNTED. The selftest's PARTITION arm read
# `n_recorded == len(ledger)`, which holds on master and on a PR-shaped merge and is RED BY CONSTRUCTION on a branch that
# merged master after a landing: master's `source=gate` rows price MASTER's first-parent steps, which the branch reaches
# only through the merge's second parent (measured 12-02: 94 recorded vs 96 rows at the stack tip; 97 = 97 at master).
# ⇒ each row is in exactly one class, and the arm keeps its strict equality for the first:
#   USED        it records a step of this walk (its own base's, or the step it slid onto: D372, D390);
#   MERGED-IN   its base is an ancestor of `head` that is NOT on head's first-parent chain — a row recorded on another line
#               of history, pricing no step of this one; NAMED by the arm, never counted against it;
#   UNEXPLAINED anything else (a base `head` cannot reach, a base on the chain that starts no recorded step): RED.
# ⛔ D442 (evidence's non-author read of D439, MED 1): MERGED-IN WAS TOO WIDE. A row MASTER records on a topic branch
# reaches master through a merge's second parent, so its base is off master's first-parent chain and it is USED there only
# because it SLIDES (D372). Unslid (a lost or wrong reading digest), it read MERGED IN with the arm GREEN — at master and on
# every branch — where the pre-D439 rule had been red. ⇒ a MERGED-IN row must also be USED ON MASTER'S OWN WALK
# (`master_used`, from `used_on(ledger, master_ref())`, for the SAME ledger); anything else is UNEXPLAINED. At master itself
# this is the old strictness (a merged-in row is by definition not used there), so evidence's cure (i) is a special case.
# ⭐ D546 (row 253) — A FOURTH CLASS, AT A BRANCH TIP ONLY:
#   LANDING     master's walk NAMED it (`used_on(…, named=…)`: it prices the step out of master's tip, this head's own
#               landing) and its base is an ancestor of `head` off head's first-parent chain (the master commit the branch
#               merged and measured from). NAMED, never counted; its head digest is judged on the PR's merge walk, where it
#               slides onto the merge or `gap()` refuses it. At a merge ref or at master its base is ON head's chain, so
#               `gap()` judges it before this partition runs and the class cannot hold it there.
def ledger_partition(ledger, steps, buckets, slid, head="HEAD", repo=ROOT, master_used=None, master_named=None,
                     landing=None):
    """(used, merged_in, unexplained) — the ledger's bases, each in exactly one class (above). `steps`, `buckets` and
    `slid` are `gap()`'s, for the same `ledger` and `head`. `master_used` (D442): when given, a merged-in row must be in
    it; `None` is D439's rule and is used only to COMPUTE that set on master's own walk. `master_named` and `landing`
    (D546): when both are given, a row in `master_named` that is not merged in is appended to `landing` if its base is an
    ancestor of `head` off head's first-parent chain; anything else stays UNEXPLAINED."""
    missing = {b for v in buckets.values() for b, _ in v}
    by_target = {b: rb for rb, b, _h in slid}
    used = set()
    for b, _h in steps:
        if b not in missing:
            used.add(by_target.get(b, b))
    chain = set(kd.git("rev-list", "--first-parent", head, cwd=repo).split())
    merged, other = [], []
    for k in ledger:
        if k in used:
            continue
        anc = _is_ancestor(k, head, repo)
        if k not in chain and anc and (master_used is None or k in master_used):
            merged.append(k)
        elif landing is not None and master_named is not None and k in master_named and k not in chain and anc:
            landing.append(k)
        else:
            other.append(k)
    return used, merged, other


def master_ref(repo=ROOT):
    """D442: the ref master's walk is read at — `origin/master` where it resolves (CI's `fetch-depth: 0` checkout, a seat's
    clone), else `master`; None when neither does (the caller says so: it cannot partition by master's walk)."""
    for r in ("origin/master", "master"):
        if subprocess.run(["git", "rev-parse", "--verify", "-q", r + "^{commit}"], cwd=repo,
                          capture_output=True).returncode == 0:
            return r
    return None


def used_on(ledger, ref, repo=ROOT, named=None):
    """D442: the ledger bases USED on `ref`'s own first-parent walk (`gap()` and D439's partition at `ref`).
    D546 (row 253): `ref` is MASTER's walk read for ANOTHER head's ledger, so a row that head carries for its own landing
    prices the step out of `ref`'s tip; it is NAMED (into `named`, if a list), never used and never refused here. Its
    digests are judged on that head's own walk, where the step exists."""
    slid, out = [], []
    _a, steps, buckets = gap(ledger, ref, repo=repo, slid=slid, out_of_tip=out)
    if named is not None:
        named.extend(out)
    return ledger_partition(ledger, steps, buckets, slid, head=ref, repo=repo)[0]


# ⭐ D442 (STATUS-paris row 139; D439 §5's REC (B) with evidence's two conditions): `--gap` on a BRANCH. The branch's own
# `.lean` steps are unrecorded until its landing ritual prices them, so the full window is RED BY CONSTRUCTION on any branch
# that touches Lean (46 at the stack tip, 12-02) — and a red by construction hides a 47th step. The window is CUT, and the
# steps after the cut are NAMED, not gated:
#   (1) the cut is the NEWEST commit of HEAD's first-parent chain that is on MASTER's first-parent chain — never the
#       merge-base, which can be off HEAD's chain (d8b55ed at the tip) and would leave master's own steps in the named half;
#   (2) NO cut when HEAD or HEAD^1 is on master's chain: master itself, and a PR's `refs/pull/N/merge` (HEAD^1 = master's
#       tip), whose own step must stay GATED, not named.
def branch_cut(head_chain, parent1, master_chain):
    """The cut commit, or None for the full window. `head_chain` is HEAD's first-parent chain, newest first; `parent1`
    HEAD^1 (None for a root); `master_chain` master's first-parent chain. Pure, so its arms need no history."""
    ms = set(master_chain)
    if not head_chain or head_chain[0] in ms or (parent1 is not None and parent1 in ms):
        return None
    return next((c for c in head_chain if c in ms), None)


def split_at_cut(lean_steps, head_chain, cut):
    """(gated, named) — `lean_steps` [(base, head)] split at `cut`: a step whose head is NEWER than the cut on HEAD's
    first-parent chain is the branch's own (named); every other step stays gated. `cut` None gates everything."""
    if cut is None:
        return list(lean_steps), []
    pos = {c: i for i, c in enumerate(head_chain)}
    k = pos[cut]
    gated = [(b, h) for b, h in lean_steps if pos.get(h, k) >= k]
    named = [(b, h) for b, h in lean_steps if pos.get(h, k) < k]
    return gated, named


# ⛔ A CALLABLE SURFACE, DELIBERATELY. D162 (this same session) found a gate that
# shipped RED for four hours because it was an inline block in `main()` and a
# selftest has nothing to call. Writing the next gate the same way would be the
# defect surviving the sitting that named it.
# [[feedback-a-gate-is-not-exempt-from-its-own-defect]]
def read_ratchet(path):
    """The recorded ceiling, or None if the file is absent/unparseable — and the
    caller must tell those two apart, because an unparseable gate file reports
    FAILURE, not absence. [[feedback-an-unparseable-gate-file-reports-failure-not-absence]]"""
    if not os.path.exists(path):
        return None
    for line in open(path, encoding="utf-8"):
        if line.startswith("lean_missing_max"):
            parts = line.split()
            if len(parts) >= 2 and parts[1].lstrip("-").isdigit():
                return int(parts[1])
    return None


def judge_ratchet(nl, want, ledger_rel="docs/delta-allowance-ledger.jsonl"):
    """None when the gap is exactly the ceiling; the refusal text otherwise."""
    if nl > want:
        return (f"⛔ {nl} unrecorded `.lean` step(s) against a ceiling of {want}. "
                f"A batch landed WITHOUT its ledger row — the fix is the landing "
                f"ritual, not the ceiling:\n"
                # ⛔ THE `--base` IS IN THIS MESSAGE BECAUSE THIS MESSAGE IS THE
                # RITUAL A HEAD ACTUALLY READS — it is printed at the exact moment
                # someone is about to perform it, which the doc copy is not. It
                # named no base until 2026-09-08, and `kernel_delta`'s default
                # takes the BRANCH'S FORK POINT, which is this ledger's key only
                # when the branch was just cut. A branch owing a measurement has
                # been waiting, so master has moved, so the default is wrong in
                # the case this refusal fires in.
                # ⛔⛔ AND IT PRESCRIBED `git merge --no-ff --no-commit` LOCALLY UNTIL
                # D251 — a ritual written before master was PROTECTED (2026-09-14),
                # which merges on the forge. The forge form below is derived from
                # `records_step`, not from habit: the row's `head` must be an
                # ancestor of the chain's child (so MERGE COMMIT, never squash or
                # rebase-merge) and its `base` must be the child's first parent (so
                # a master that moves before the merge means RE-RECORD).
                f"   master is PROTECTED, so the row rides IN THE PR (D251):\n"
                f"     git fetch origin && git rebase origin/master   # ONE `.lean` commit\n"
                f"     B=$(git rev-parse origin/master)\n"
                f"     python3 scripts/kernel_delta.py --base $B --head HEAD --out R.json\n"
                f"     # only if that says UNMEASURABLE (rc 3) — ARM A′ decides in its place:\n"
                f"     python3 scripts/ku_delta.py --base $B --head HEAD --arm a-prime --json KU.json\n"
                f"     python3 scripts/kernel_drift.py --record --readings R.json [--a-prime KU.json]\n"
                f"     git add {ledger_rel} && git commit\n"
                f"   then merge the PR with a MERGE COMMIT. `--record` refuses a step the "
                f"verdicts do not license; if master moves before the merge, the row's "
                f"base is no longer the step's parent — rebase and record again.")
    if nl < want:
        return (f"⛔ {nl} unrecorded `.lean` step(s) against a ceiling of {want} — "
                f"the gap SHRANK and the ratchet still claims the old slack, which "
                f"is where the next unrecorded landing would hide. Lower it: "
                f"`--gap --write-ratchet`, in the commit that earned it.")
    return None


# ══════════════════════════════════════════════════════════════════════════════
# THE LANDING RULE — arm (a) of the A′ fork (D251)
# ══════════════════════════════════════════════════════════════════════════════
# ⛔⛔ THE MERGE RULE LIVED IN NO TOOL. QUEUE item 3 says "the kernel-delta gate
# stays the merge gate", and until D251 nothing enforced it: `--record` read a
# readings file's BASE readings and never its verdict, so a run that came back
# OVER would have written a row as readily as a CLEAN one. None of the kernel
# jobs is a required check on master. The rule was a discipline, and a gate
# whose precondition is a discipline is switched off by the first head who
# forgets. [[feedback-a-gate-whose-precondition-is-a-discipline]]
# ⇒ `--record` is the one step every `.lean` landing performs (`--gap` reds a
# landing without its row), so the rule goes HERE.
#
# ⚖️ ARM (a): the ms delta gate decides where it can. Where it cannot (rc 3,
# UNMEASURABLE: the per-run band swallowed the budget, QUEUE item 4), ARM A′ —
# Δku for every module plus an absolute ms ceiling on three (D240) — decides in
# its place, on the SAME base and head. The ROW is unchanged: it is still priced
# from that ms run's base readings, so the drift window keeps its ms units.
# ⛔ A′ NEVER OVERRULES A CONVICTION. rc 1 means a unit was over budget beyond
# this run's own noise; "the other instrument did not see it" is no answer to
# that, and A′ is blind to two kinds of kernel work by construction (D228).
# ⛔ AND A SUPPLIED A′ CONVICTION IS NEVER IGNORED, even beside an ms CLEAN. A
# rule that consults a verdict only when it helps is a rule that reads the
# reassuring direction.
LANDED_MS, LANDED_A_PRIME = "ms", "a-prime"


def landing_rule(ms_rc, ms_data, ku=None, ku_rc=None):
    """(landed_on, None) when this step may land and its row be recorded, or
    (None, the refusal) when it may not.

    `ms_rc` is the ms delta verdict RECOMPUTED from `ms_data`; `ku_rc` is ARM A′'s
    verdict RECOMPUTED from `ku` against today's registry. Neither is read from a
    file's own say-so (see `recompute_verdicts`)."""
    if ms_data.get("planted"):
        return None, ("⛔ the readings are a PLANTED probe (`planted: true`). A probe "
                      "measures the gate; it is never a landing.")
    if ku is not None:
        why = _a_prime_refusal(ms_data, ku, ku_rc)
        if why:
            return None, why
    if ms_rc == 0:
        return LANDED_MS, None
    if ms_rc == 1:
        return None, ("⛔ the ms delta gate FAILED: a unit is over its budget beyond "
                      "this run's own noise. ARM A′ does not overrule a conviction — it "
                      "is blind to literal arithmetic and large no-unfolding terms "
                      "(D228), so its CLEAN is no answer to a measured excess. Do not "
                      "record this row.")
    if ms_rc == 3:
        if ku is None:
            return None, ("⛔ the ms delta gate is UNMEASURABLE (rc 3): this run's band "
                          "swallowed the budget, so ms cannot decide this step. Under "
                          "D251 ARM A′ decides in its place, on the SAME pair:\n"
                          f"     python3 scripts/ku_delta.py --base {ms_data['base_rev']} \\\n"
                          f"         --head {ms_data['head_rev']} --arm a-prime --json KU.json\n"
                          "     python3 scripts/kernel_drift.py --record --readings R.json "
                          "--a-prime KU.json")
        return LANDED_A_PRIME, None
    return None, (f"⛔ ms verdict rc {ms_rc} is not a verdict about the change "
                  f"(0 CLEAN · 1 FAILED · 3 UNMEASURABLE are). Nothing is recorded.")


def _a_prime_refusal(ms_data, ku, ku_rc):
    """Why a supplied A′ result cannot stand beside these ms readings, or None."""
    if ku.get("arm") != "a-prime":
        return (f"⛔ the A′ file was run with --arm {ku.get('arm')!r}. ARM A without its "
                f"ms ceilings passes the work A′ exists to catch at ANY size (D228); "
                f"only --arm a-prime decides a landing.")
    if ku.get("planted"):
        return "⛔ the A′ file is a PLANTED probe (`planted: true`); it is never a landing."
    pair_ms = (ms_data.get("base_rev"), ms_data.get("head_rev"))
    pair_ku = (ku.get("base_rev"), ku.get("head_rev"))
    if pair_ms != pair_ku:
        return (f"⛔ the two verdicts are about DIFFERENT steps: ms "
                f"{str(pair_ms[0])[:9]}→{str(pair_ms[1])[:9]}, A′ "
                f"{str(pair_ku[0])[:9]}→{str(pair_ku[1])[:9]}. Re-run A′ on the pair "
                f"the ms readings measured.")
    if ku.get("rc") != ku_rc:
        return (f"⛔ the A′ file says rc {ku.get('rc')} and its readings, judged against "
                f"TODAY's registry, give rc {ku_rc}. A budget or a ceiling moved since "
                f"the run (or the file was edited); re-run A′ rather than choose.")
    if ku_rc != 0:
        found = "\n".join(f"     {f}" for f in ku.get("findings") or [])
        return (f"⛔ ARM A′ FAILED on this step (rc {ku_rc}). A supplied A′ conviction "
                f"stands whatever the ms verdict (D251), so this step does not land:\n{found}")
    return None


# ══════════════════════════════════════════════════════════════════════════════
# THE WINDOW LANDING (D475) — one first-parent step that carries k decisions
# ══════════════════════════════════════════════════════════════════════════════
# ⛔⛔ D251's rule judges a step against ONE batch's allowance, and a landing that
# carries k decisions in one merge is k batches. Judged per batch it convicts by
# arithmetic (the d437 landing: 33 decisions, Tests.Coverage +40,050 ms against
# 3,125 for one batch), so `--record` refused it, and the row F1 (A) named could
# not be written. Without a row, `--gap` reds on master and every later drift
# window across the landing REFUSES ("a missing step is not a cheaper window"),
# forever. A plain row bypassing the rule would carry ONE batch's allowance and
# convict every later window across the landing instead.
# ⇒ The window rule is this file's own: a k-batch window is entitled to the SUM
# of its batches' allowances. The landing's inner bases were never measured, so
# the sum is spelled FLAT (k x the allowance at the landing's base) and the
# measured bias of that spelling (the true sum is up to FLAT_BIAS x it on the
# 09-04 walk) is charged AGAINST the landing: it licenses at k / FLAT_BIAS, and
# its row then records k x the allowance, the flat sum, so the windows that span
# it are priced by the rule that let it land.
# ⛔ k IS DERIVED, NEVER TYPED: the distinct decision ids that the subjects of the
# non-merge commits in base..head carry (`decision_of`), of those that change a
# `.lean` file. Commits are the wrong unit (the d437 landing: 58 commits, 33
# decisions); a `.lean` commit whose subject carries no id makes k underivable,
# and that REFUSES rather than guessing.
# ⛔ It never inflates a step the per-batch gate passes: a CLEAN per-batch verdict
# REFUSES here, so k allowances are claimed only by a step that needed them.
# LIMITS, printed with the verdict: the flat spelling under-states the sum for
# 30.8 % of the walk's cases and over-states it for 12.3 %; a decision is counted
# whatever its size; only `.lean` commits are counted; a subject naming two
# decisions at its head counts its first (an undercount: fewer allowances).
FLAT_BIAS = 1.185
LANDED_WINDOW = "window"
_DECISION_ID = re.compile(r"^(D\d{3,})(?![0-9])")
# D812, D813: the two subjects that carry their id in a bracket, named whole from the first
# letter: `Record 71 (D730): ...` and `Line 267 answered (D731 section 3): ...`. So `fixup! Record
# 71 (D730): ...` and a revert of it, however it is quoted, carry no id, as `fixup! D730: ...` carries none.
_BRACKET_ID = re.compile(r"^(?:Record \d+|Line \d+ answered) \((D\d{3,})(?=[,) ])[^():]*\):")


def decision_of(subject):
    """The one decision id that a commit's subject carries, or None: its first word
    (`D662 (row 398): ...`), else the head of the bracket of a record or of an answered
    line (`Record 71 (D730): ...`, D812, D813). An id anywhere else is a mention, not a
    label."""
    m = _DECISION_ID.match(subject) or _BRACKET_ID.match(subject)
    return m.group(1) if m else None


def scale_budgets(default_ms, budgets, floor, c):
    """(default_ms, budgets, floor) with every allowance multiplied by `c`.
    `effective` is max(rel% x base, floor) or abs, so scaling the value AND the
    floor by c scales every allowance by exactly c."""
    def sc(b):
        return None if b is None else (b[0], b[1] * c)
    return (sc(default_ms), {u: sc(b) for u, b in budgets.items()},
            None if floor is None else floor * c)


def window_batches(base, head, repo=ROOT):
    """(ids, n_commits, unlabelled) over the non-merge `.lean` commits base..head:
    the sorted distinct decision ids (`decision_of`), how many commits were read, and
    the shas whose subject carries none."""
    out = kd.git("log", "--no-merges", "--format=%H%x09%s", f"{base}..{head}",
                 "--", "*.lean", cwd=repo)
    ids, n, unlabelled = set(), 0, []
    for line in out.splitlines():
        sha, _, subj = line.partition("\t")
        n += 1
        d = decision_of(subj)
        if d:
            ids.add(d)
        else:
            unlabelled.append(sha)
    return sorted(ids), n, unlabelled


def window_allowance(base_med, default_ms, budgets, floor, k):
    """The row's allowance for a k-batch landing: k x each unit's per-batch
    allowance at the landing's base (the flat sum)."""
    return allowances_for(base_med, *scale_budgets(default_ms, budgets, floor, k))


def window_landing_rule(ms_data, default_ms, budgets, floor, ceilings, batches):
    """(the row's landed_on record, None) when a k-decision landing may record its
    row, or (None, the refusal). `batches` is `window_batches`' triple."""
    if ms_data.get("planted"):
        return None, ("⛔ the readings are a PLANTED probe (`planted: true`). A probe "
                      "measures the gate; it is never a landing.")
    ids, n, unlabelled = batches
    if unlabelled:
        return None, (f"⛔ k is UNDERIVABLE: {len(unlabelled)} of {n} `.lean` commit(s) in "
                      f"base..head carry no decision id in their subject, so the decisions this "
                      f"landing carries cannot be counted:\n"
                      + "".join(f"   {s[:9]}\n" for s in unlabelled[:10]))
    k = len(ids)
    if k < 2:
        return None, (f"⛔ a window of k = {k} decision(s) is one batch. The per-batch "
                      f"rule (plain --record) judges it.")
    batch_rc, _ = kd.verdict(ms_data, default_ms, budgets, floor, quiet=True,
                             ceilings=ceilings)
    if batch_rc == 0:
        return None, ("⛔ the per-batch verdict is CLEAN. Record it plainly: a window row "
                      f"would claim {k} allowances for a step that needed one.")
    c = k / FLAT_BIAS
    window_rc, _ = kd.verdict(ms_data, *scale_budgets(default_ms, budgets, floor, c),
                              quiet=True, ceilings=ceilings)
    if window_rc != 0:
        return None, (f"⛔ the WINDOW verdict is rc {window_rc}: judged at k / {FLAT_BIAS} = "
                      f"{c:.2f} x each unit's per-batch allowance ({k} decisions), a unit is "
                      f"still over or cannot be resolved. That is a finding to restructure "
                      f"the landing, not a window.")
    sides = {s: [kd.units_of(r, ms_data["decl_map"]) for r in ms_data["readings"][s]]
             for s in ("base", "head")}
    med = {s: {u: statistics.median([x[u] for x in sides[s] if u in x])
               for u in set().union(*sides[s])} for s in ("base", "head")}
    alw = allowances_for(med["base"], default_ms, budgets, floor)
    shares = {u: (med["head"][u] - med["base"][u]) / (c * alw[u])
              for u in med["base"] if u in med["head"] and alw.get(u)}
    worst = max(shares, key=shares.get) if shares else None
    return ({"verdict": LANDED_WINDOW, "ms_rc": batch_rc, "window_rc": window_rc,
             "k": k, "decisions": ids, "lean_commits": n, "flat_bias": FLAT_BIAS,
             "worst_unit": worst,
             "worst_share": None if worst is None else round(shares[worst], 3)}, None)


def recompute_verdicts(ms_data, ku, default_ms, budgets, floor, ceilings):
    """(ms_rc, ku_rc) — both verdicts RE-DERIVED from their readings, never read
    from the file. ⛔ A stored rc is a claim written by whichever run produced it;
    the landing rule judges the readings against the registries in THIS tree.
    [[feedback-a-derivation-gate-wraps-a-false-sentence]]"""
    ms_rc, _ = kd.verdict(ms_data, default_ms, budgets, floor, quiet=True,
                          ceilings=ceilings)
    ku_rc = None
    if ku is not None:
        import ku_delta
        ku_rc, _ = ku_delta.verdict(ku, "a-prime", quiet=True)
    return ms_rc, ku_rc


def landing_record(landed_on, ms_rc, ku):
    """The row's `landed_on` field — AUDIT ONLY, dead to every verdict path, like
    `base_ms`. It says which instrument decided the step, so a window of rows can
    be read for how many landed on A′'s word rather than the clock's."""
    rec = {"verdict": landed_on, "ms_rc": ms_rc}
    if ku is not None:
        rec["a_prime_machine"] = ku.get("machine")
    return rec


def accumulated_allowance(steps, ledger, digest):
    """({unit: ms}, unpriced, rows) — the SUM of the per-step budgets.

    ⛔ Never k x one budget: each term is the allowance that step was entitled to
    against its own base, read from the row written when it merged."""
    ledger, _ = effective_ledger(ledger, steps)
    missing = [s for s in steps if s[0] not in ledger]
    if missing:
        refuse(f"⛔ the ledger is missing {len(missing)} of {len(steps)} steps in this "
               f"window, so its allowance cannot be summed:\n" +
               "".join(f"   {b[:9]} → {h[:9]}\n" for b, h in missing) +
               f"   A missing step is not a cheaper window. Record it with --record "
               f"at merge, or --backfill it from a committed walk.")
    rows = [ledger[s[0]] for s in steps]
    for s, r in zip(steps, rows):
        if r.get("budget_digest") != digest:
            refuse(f"⛔ step {s[0][:9]}→{s[1][:9]} was priced against budget registry "
                   f"{r.get('budget_digest')} and this run reads {digest}. Summing "
                   f"allowances from two registries prices the window with a rule it "
                   f"was never judged by; re-record the window's steps.")
    # a unit must be priced at EVERY step or it is not priced for the window: the
    # gaps of a declared list all fall the way its default points, and here that
    # direction is a larger allowance nobody registered.
    per_step = [r["allowance"] for r in rows]
    everywhere = set(per_step[0]).intersection(*per_step[1:]) if per_step else set()
    anywhere = set().union(*per_step) if per_step else set()
    alloc = {u: sum(a[u] for a in per_step) for u in everywhere}
    unpriced = {u: sum(1 for a in per_step if u in a) for u in anywhere - everywhere}
    return alloc, unpriced, rows


# ══════════════════════════════════════════════════════════════════════════════
# THE VERDICT
# ══════════════════════════════════════════════════════════════════════════════
def unit_series(readings, decl_map):
    """{unit: [ms, ...]} over one side's readings, by the GATE's own flattening."""
    out = {}
    for r in readings:
        for u, v in kd.units_of(r, decl_map).items():
            out.setdefault(u, []).append(v)
    return out


def judge_window(series_base, series_head, alloc):
    rows = []
    for u in sorted(set(series_base) & set(series_head) & set(alloc)):
        j = kd.judge_delta(series_base[u], series_head[u], alloc[u])
        if j:
            j["unit"] = u
            rows.append(j)
    return rows


def report(rows, unpriced, steps, ledger_rows, alloc, series_base,
           default_ms, budgets, floor, quiet=False):
    """(rc, lines). Prints the flat allowance beside the summed one, because the
    difference between them is what this design turns on and a number no output
    carries is a claim no reader can check."""
    lines, k = [], len(steps)
    out = lines.append
    backfilled = sum(1 for r in ledger_rows
                     if str(r.get("source", "")).startswith("backfill"))
    out(f"── DRIFT over {k} batches  {steps[0][0][:9]} → {steps[-1][1][:9]}")
    out(f"   allowance = the SUM of {k} per-step budgets"
        f"{f' ({backfilled} backfilled, retrospective)' if backfilled else ''}")
    over = [r for r in rows if r["verdict"] == "OVER"]
    unmeas = [r for r in rows if r["verdict"] == "UNMEASURABLE"]
    # ⛔ THE `flat` COLUMN IS A CROSS-NIGHT COMPARISON AND MUST SAY SO. It is
    # k x the budget computed from THIS run's anchor profile, while `allow` sums
    # allowances priced on the nights those steps merged. The ratio therefore
    # carries the difference between those nights as well as the trees' growth,
    # and a reader who takes it for the growth alone is reading a join on a lossy
    # key. The clean measurement of the two spellings is D154 §2, computed inside
    # ONE walk. Only `allow` reaches the verdict; `flat` is a diagnostic.
    # [[feedback-two-readings-are-not-two-witnesses]] [[feedback-a-join-on-a-lossy-key]]
    out(f"   ⚠️  `flat` = k x the budget from THIS run's anchor; `allow` was priced "
        f"on the steps' own nights — their ratio is not growth alone.")
    out(f"   {'unit':<46} {'delta':>10} {'band':>9} {'allow':>10} {'flat':>10} "
        f"{'sum/flat':>8}  verdict")
    for r in sorted(rows, key=lambda r: -(r["margin"])):
        base_med = statistics.median(series_base[r["unit"]])
        flat = k * kd.effective(budgets.get(r["unit"], default_ms), base_med, floor)
        ratio = (r["budget"] / flat) if flat > 0 else float("nan")
        mark = {"OVER": "⛔ OVER", "UNMEASURABLE": "⚠️  UNMEASURABLE",
                "ok": "   ok"}[r["verdict"]]
        if quiet and r["verdict"] == "ok":
            continue
        out(f"   {r['unit']:<46} {r['d']:>10.1f} {r['band']:>9.1f} "
            f"{r['budget']:>10.1f} {flat:>10.1f} {ratio:>8.3f}  {mark}")
    if unpriced:
        out(f"   ⚠️  {len(unpriced)} unit(s) UNPRICED over this window and therefore "
            f"NOT judged here — each is priced by the per-batch gate:")
        for u, n in sorted(unpriced.items()):
            out(f"      {u:<46} present at {n}/{k} steps")
    out(f"   {len(rows)} judged · {len(over)} OVER · {len(unmeas)} UNMEASURABLE · "
        f"{len(unpriced)} unpriced")
    out(f"   {kd.box_stamp()}")
    if over:
        out("⛔ DRIFT FAILED — accumulated kernel time over the window exceeds the sum "
            "of the budgets those batches were entitled to. The per-batch gate passed "
            "each of them; this is what it could not see.")
        rc = 1
    elif unmeas:
        out("⚠️  DRIFT UNMEASURABLE on some units — the band straddles the accumulated "
            "allowance. That is a statement about this run, not about the window.")
        rc = 3
    else:
        out("✅ DRIFT CLEAN over the window.")
        rc = 0
    return rc, lines


# ══════════════════════════════════════════════════════════════════════════════
# SELFTEST — the control runs FIRST, and every plant is sized in closed form
# ══════════════════════════════════════════════════════════════════════════════
DIG = "0123456789abcdef"


# ⭐⭐ WHAT A WALK'S LOAD MEANS, PRICED FROM COMMITTED EVIDENCE RATHER THAN FELT.
# A backfilled allowance is a PERCENTAGE OF THE MEASURED base_ms, so a loud box
# inflates the allowance with the reading, and the inflation is in the direction
# that makes the drift window convict LESS. "load1 was 20" is a number a reader
# cannot act on; the factor is.
# ⛔ THE REFERENCE IS DERIVED FROM COMMITTED WALKS, NOT A LITERAL — two walks over
# the SAME twelve commits at different loads are already in `docs/`, which is the
# second source the factor needs. Measured 09/06: quiet (load1 median 4.51) → 12.27
# is x1.14 median (p90 1.35), → 13.72 is x1.18 (p90 1.55), and EVERY unit's ratio
# exceeds 1 — load makes nothing faster.
# ⛔ AND IT IS PRINTED, NEVER GATED. A threshold on load average is the heuristic
# D141 took out of this family of gates; this is a reading beside a reading.
# [[feedback-a-measurement-without-its-conditions]] [[feedback-conservative-is-a-direction-not-a-margin]]
LOAD_REFERENCE = [("docs/kernel-delta-history-2026-09-04.jsonl", "the quiet walk"),
                  ("docs/kernel-delta-history-USER-CONTENDED-2026-09-05.jsonl",
                   "the contended walk")]


def load_context(walk_rows):
    """Lines describing this walk's load beside the committed reference walks."""
    loads = [r.get("load1") for r in walk_rows if r.get("load1") is not None]
    if not loads:
        return ["⚠️  this walk's readings carry no `load1`, so its conditions "
                "cannot be stated — not 'it was quiet'."]
    out = [f"walk load1: median {statistics.median(loads):.2f}, "
           f"max {max(loads):.2f}, over {len(loads)} reading(s)"]
    for path, what in LOAD_REFERENCE:
        full = os.path.join(ROOT, path)
        if not os.path.exists(full):
            out.append(f"   ⚠️  {path} is absent, so {what} cannot be quoted — "
                       f"the comparison is MISSING, not favourable.")
            continue
        rl = [json.loads(l).get("load1") for l in open(full, encoding="utf-8") if l.strip()]
        rl = [x for x in rl if x is not None]
        if rl:
            out.append(f"   vs {what}: load1 median {statistics.median(rl):.2f} "
                       f"({os.path.basename(path)})")
    out.append("   ⇒ a backfilled allowance is a PERCENTAGE OF THE MEASURED "
               "base_ms, so a louder box buys a LARGER allowance. Measured "
               "across these committed walks the shift is x1.14-x1.18 median "
               "(p90 1.35-1.55) and no unit gets faster, so a window priced on "
               "a loud box convicts LESS than one priced quiet.")
    return out


def stamp_rows(rows, measured_box, writer_box, t):
    """Stamp each recorded row's `t` and `box`. ⛔ `box` names the box the readings were MEASURED on:
    a `source='gate'` row takes it from its readings file, and only a backfill row (whose walk ran on
    the writing box) takes the writer's stamp. Until 2026-10-26 every row took the writer's, so every
    K2 row measured on katmai and recorded on yukon read `BOX yukon…` (math's catch on #138)."""
    for r in rows:
        r["t"] = t
        r["box"] = measured_box if (r.get("source") == "gate" and measured_box) else writer_box
    return rows


def _row(base, head, alloc, base_ms=None, digest=DIG, source="synthetic",
         conditions=None):
    # ⭐ `conditions` (D171): the per-pass (load1, secs) of the run that produced
    # this row, plus its drift. A row keeps MEDIANS, and medians cannot show that
    # a run drifted — which is exactly the defect this session found in the arm
    # that reads them. Absent rather than empty when the readings predate the pass
    # stamp: an invented order would print a drift figure that looks measured.
    r = {"base": base, "head": head, "allowance": dict(alloc),
         "base_ms": dict(base_ms or alloc), "budget_digest": digest,
         "source": source, "t": 0, "box": "synthetic"}
    if conditions is not None:
        r["conditions"] = conditions
    return r


def _steps(n):
    # ⛔ DISTINGUISHABLE IN THE FIRST NINE CHARACTERS, because every refusal in
    # this file names a step by `sha[:9]`. Sequential integers rendered as 40 hex
    # digits are all `000000000` there, and an arm asserting that a refusal names
    # the missing step would pass while it named the wrong one.
    shas = [hashlib.sha1(str(i).encode()).hexdigest() for i in range(n + 1)]
    return [(shas[i], shas[i + 1]) for i in range(n)]


def _series(level, spread, n, drift=0.0):
    """n readings around `level`, spread fixed so the band is reproducible."""
    return [level + drift + (spread if i % 2 else -spread) for i in range(n)]


def selftest():
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    fails, caught, arms = [], [], []

    # `plant` is the arm's SHORT NAME, appended when it fires. The summary joins
    # them, so the list of what this selftest catches is derived from the arms
    # that ran and cannot go stale against a hand-written sentence.
    def ok(cond, what, plant=None):
        print(f"  {'✔' if cond else '✘'} {what}")
        arms.append(what)
        if not cond:
            fails.append(what)
        elif plant:
            caught.append(plant)

    # ── THE CONTROL, FIRST. A harness that reds everything reds every plant too,
    # and a plant probe whose control was never run has told you nothing.
    # [[feedback-a-plant-probes-control-comes-first]]
    print("CONTROL — an unplanted window must be CLEAN and must fire no arm:")
    st = _steps(4)
    led = {s[0]: _row(*s, {"M": 100.0}) for s in st}
    alloc, unpriced, rows_l = accumulated_allowance(st, led, DIG)
    sb = {"M": _series(1000.0, 5.0, 4)}
    sh = {"M": _series(1000.0, 5.0, 4, drift=10.0)}
    rows = judge_window(sb, sh, alloc)
    ok(alloc == {"M": 400.0}, "the accumulated allowance is the SUM of 4 steps (400)")
    ok(rows and rows[0]["verdict"] == "ok" and not unpriced,
       "a clean window is `ok`, with nothing unpriced")

    # ── A. THE ALLOWANCE ARITHMETIC ────────────────────────────────────────────
    print("\nA. THE ALLOWANCE — the sum of the per-step budgets, never k x one:")
    # A GROWING tree: each step is entitled to 10% of a base that rises 100→800.
    # sum = 10+20+40+80 = 150 ; k x anchor = 4 x 10 = 40.  The delta is placed
    # BETWEEN them, so the two spellings give OPPOSITE verdicts on one reading.
    bases = [100.0, 200.0, 400.0, 800.0]
    grow = {s[0]: _row(*s, {"G": 0.10 * b}, base_ms={"G": b})
            for s, b in zip(st, bases)}
    a_sum, _, _ = accumulated_allowance(st, grow, DIG)
    flat = 4 * 0.10 * bases[0]
    ok(abs(a_sum["G"] - 150.0) < 1e-9 and abs(flat - 40.0) < 1e-9,
       f"a growing window sums to {a_sum['G']:.0f} where k x anchor is {flat:.0f} "
       f"({a_sum['G'] / flat:.2f}x)")
    gb = {"G": _series(1000.0, 2.0, 4)}
    gh = {"G": _series(1000.0, 2.0, 4, drift=90.0)}     # 40 < 90 < 150
    v_sum = judge_window(gb, gh, a_sum)[0]["verdict"]
    v_flat = judge_window(gb, gh, {"G": flat})[0]["verdict"]
    ok(v_sum == "ok" and v_flat == "OVER",
       f"a delta of 90 is `{v_sum}` against the summed allowance and `{v_flat}` "
       f"against k x one budget — the flat spelling CONVICTS what the window was "
       f"entitled to spend", plant="flat-allowance conviction")

    # ⛔ THE OTHER DIRECTION, AND IT IS 12.3% OF THE REAL CORPUS. A window whose
    # trees SHRINK is entitled to LESS than k x the anchor's budget, so there the
    # flat spelling is too GENEROUS and lets accumulated drift through. Planting
    # only the growing case would have left the arm above reading as "the sum is
    # the larger number", which is false in an eighth of cases.
    # [[feedback-naming-a-defect-is-not-finding-its-siblings]]
    shrink = {s[0]: _row(*s, {"S": 0.10 * b}, base_ms={"S": b})
              for s, b in zip(st, reversed(bases))}
    a_shr, _, _ = accumulated_allowance(st, shrink, DIG)
    flat_s = 4 * 0.10 * bases[-1]
    sb_s = {"S": _series(1000.0, 2.0, 4)}
    sh_s = {"S": _series(1000.0, 2.0, 4, drift=200.0)}     # 150 < 200 < 320
    v_shr = judge_window(sb_s, sh_s, a_shr)[0]["verdict"]
    v_flt = judge_window(sb_s, sh_s, {"S": flat_s})[0]["verdict"]
    ok(a_shr["S"] < flat_s and v_shr == "OVER" and v_flt == "ok",
       f"a SHRINKING window sums to {a_shr['S']:.0f} where k x anchor is "
       f"{flat_s:.0f}: a delta of 200 is `{v_shr}` on the sum and `{v_flt}` on the "
       f"flat spelling — the flat gate is too GENEROUS here, not too tight",
       plant="flat-allowance acquittal")

    # THE POSITIVE CONTROL FOR THAT ARM: where the budget is FLOOR-BOUND the two
    # spellings must agree EXACTLY. Without this, the arm above is satisfied by a
    # gate that simply always takes the larger number.
    # [[feedback-a-control-can-share-the-blind-spot]]
    floorb = {s[0]: _row(*s, {"F": 6.0}, base_ms={"F": b}) for s, b in zip(st, bases)}
    a_fl, _, _ = accumulated_allowance(st, floorb, DIG)
    ok(a_fl["F"] == 4 * 6.0,
       "a FLOOR-BOUND unit sums to exactly k x the floor (24) — the two spellings "
       "agree where they must, so the arm above is not 'always take the larger'")

    # ── B. THE LEDGER REFUSES RATHER THAN INVENTING ────────────────────────────
    print("\nB. THE LEDGER — a gap is a refusal, not a zero:")
    for tag, what, mutate in (
        ("missing step", "a MISSING step refuses and names it",
         lambda d: d.pop(st[2][0])),
        ("foreign registry", "a step priced against a DIFFERENT budget registry refuses",
         lambda d: d.__setitem__(st[1][0], _row(*st[1], {"M": 100.0}, digest="beef"))),
    ):
        d = dict(led)
        mutate(d)
        try:
            accumulated_allowance(st, d, DIG)
            ok(False, what, plant=tag)
        except SystemExit as e:
            ok(e.code == 2, what, plant=tag)
    # ...and the positive control: the UNMUTATED ledger must NOT refuse, or every
    # refusal above is the harness refusing and not the rule.
    try:
        accumulated_allowance(st, led, DIG)
        ok(True, "...and the complete, consistent ledger does NOT refuse")
    except SystemExit:
        ok(False, "...and the complete, consistent ledger does NOT refuse")

    # a unit absent from SOME steps is UNPRICED and REPORTED — never silently
    # dropped, and never given the whole window's allowance from a partial sum.
    part = dict(led)
    part[st[1][0]] = _row(*st[1], {"M": 100.0, "P": 50.0})
    a_p, unp, _ = accumulated_allowance(st, part, DIG)
    ok("P" not in a_p and unp.get("P") == 1,
       "a unit present at 1 of 4 steps is UNPRICED and counted, not summed to a "
       "partial allowance", plant="partial pricing")

    # ⛔ THE REFUSAL MUST LAND BEFORE THE WRITE. The first spelling of --record
    # appended the rows and THEN re-read the file to check them, so a conflicting
    # record left the bad row on disk and every later run refused until a human
    # edited the ledger. A gate that corrupts its own store and then declines to
    # work is worse than one that simply declines.
    with tempfile.TemporaryDirectory(prefix="x86lean-driftledger-") as td:
        lp = os.path.join(td, "led.jsonl")
        append_rows(lp, [_row(*st[0], {"M": 100.0}, source="first")], {})
        before = open(lp, encoding="utf-8").read()
        try:
            append_rows(lp, [_row(*st[0], {"M": 999.0}, source="second")],
                        load_ledger(lp))
            ok(False, "a conflicting record REFUSES BEFORE writing",
               plant="write-before-check")
        except SystemExit as e:
            ok(e.code == 2 and open(lp, encoding="utf-8").read() == before,
               "a conflicting record REFUSES and leaves the ledger BYTE-UNCHANGED",
               plant="write-before-check")
        append_rows(lp, [_row(*st[1], {"M": 100.0})], load_ledger(lp))
        ok(len(load_ledger(lp)) == 2,
           "...and a NON-conflicting step still appends, so the arm above is the "
           "conflict and not a store that never writes")

    # ── B2. THE DERIVATION GATE — THE ONE THAT HAD NO ARM UNTIL TODAY ─────────
    # ⛔⛔ `--verify-ledger` shipped RED on master for four hours (found 09/06) and
    # NOTHING said so: it was an inline block in `main()`, so there was no
    # function for an arm to call, and the 18 green arms above were about the
    # ARITHMETIC while reading as though they were about the FILE.
    # ⭐ EVERY LEDGER BELOW IS WRITTEN WITH `append_rows` AND READ WITH
    # `load_ledger` — the shipped producer and consumer — so the key shape under
    # test comes from the artifact and never from this test's own hand. Had this
    # section built its dict directly, it would have adopted whatever key D161
    # chose and agreed with the bug.
    # [[feedback-a-gate-is-not-exempt-from-its-own-defect]]
    # [[feedback-a-duplicate-born-in-agreement]]
    print("\nB2. THE DERIVATION GATE — a written ledger, read back by the shipped "
          "reader:")
    TAG = "backfill:walk.jsonl"
    vst = _steps(3)
    vwant = {b: (h, {"M": 100.0, "N": 40.0}) for b, h in vst}

    def _written(rows):
        """rows → a ledger dict, THROUGH the file and the shipped reader."""
        d = scratch.mkdtemp("x86lean-driftledger-")
        lp = os.path.join(d, "led.jsonl")
        append_rows(lp, rows, {})
        return load_ledger(lp)

    good = [_row(b, h, {"M": 100.0, "N": 40.0}, source=TAG) for b, h in vst]
    ok(verify_ledger(vwant, _written(good), TAG, DIG) == [],
       "CONTROL FIRST — a ledger that IS its derivation reports NO discrepancy "
       "(this is the arm master was failing)")

    def red(rows, want, needle, what, plant):
        bad = verify_ledger(want, _written(rows), TAG, DIG)
        ok(bool(bad) and any(needle in b for b in bad),
           f"{what} — refused naming `{needle}`" if bad else what, plant=plant)

    red([_row(b, h, {"M": 100.0 + (11.0 if i == 1 else 0.0), "N": 40.0},
              source=TAG) for i, (b, h) in enumerate(vst)],
        vwant, "M: ledger 111.0 vs derived 100.0",
        "a hand-edited ALLOWANCE is caught, and the message names the unit and "
        "both numbers", "edited allowance")
    red(good[:2], vwant, "ABSENT from the ledger",
        "a step the walk derives but the ledger lacks is ABSENT, not a cheaper "
        "window", "missing step")
    red(good + [_row(_steps(9)[8][0], _steps(9)[8][1], {"M": 100.0, "N": 40.0},
                     source=TAG)],
        vwant, "not a step of that walk",
        "a surplus row UNDER THE SAME TAG is caught — a ledger may not carry a "
        "backfilled step the walk does not contain", "surplus row")
    red([_row(b, h, {"M": 100.0, "N": 40.0}, digest="deadbeefdeadbeef",
              source=TAG) for b, h in vst],
        vwant, "priced against registry",
        "a row priced against a FOREIGN budget registry is caught", "foreign registry")
    # ⭐ THE FIELD D161 DEMOTED. `head` is audit-only to the verdict, which is
    # exactly why nothing else would report it rotting.
    red([_row(b, "0" * 40, {"M": 100.0, "N": 40.0}, source=TAG) for b, h in vst],
        vwant, "head: ledger 000000000",
        "a row whose audit-only `head` disagrees with the walk is caught",
        "rotted head")
    # ⛔ AND THE ARM THAT DECIDES WHETHER A LIVE ROW CAN EVER BE RECORDED. The
    # first `--record` at a merge writes `source="gate"`; if this gate counted it
    # as a surplus row, the ledger could hold backfill OR live rows but never
    # both, and the 48-commit backfill would be unable to coexist with the
    # landing ritual that ends it. NEGATIVE CONTROL, and it is load-bearing.
    live = _row(_steps(9)[7][0], _steps(9)[7][1], {"M": 1.0}, source="gate")
    ok(verify_ledger(vwant, _written(good + [live]), TAG, DIG) == [],
       "a LIVE `source=gate` row beside the backfill is INVISIBLE to this gate, "
       "so the two kinds of row coexist")
    # ...and its positive control, or the arm above only proves the tag filter
    # rejects everything. [[feedback-a-probe-must-create-its-condition]]
    ok(bool(verify_ledger(vwant, _written(good + [dict(live, source=TAG)]),
                          TAG, DIG)),
       "...while THE SAME ROW re-tagged as backfill IS caught, so the arm above "
       "is the tag and not a filter that matches nothing", plant="tag filter")

    # ── B3. THE GAP AND ITS RATCHET (D164) ────────────────────────────────────
    # ⛔ The ratchet is what makes `--no-ff` survive a head who forgets, so it is
    # the one gate here whose FAILURE MODE IS SILENCE — it must be driven in both
    # directions or its green means only that nobody landed anything.
    print("\nB3. THE GAP — measured on the REAL first-parent chain, and its "
          "ratchet driven BOTH ways:")
    real = load_ledger(LEDGER)
    g_slid = []
    g_anchor, g_steps, g_buckets = gap(real, "HEAD", slid=g_slid)
    n_missing = sum(len(v) for v in g_buckets.values())
    n_recorded = len(g_steps) - n_missing
    ok(g_anchor in {b for b, _ in g_steps} | {g_steps[0][0]},
       "CONTROL — the anchor is a step boundary on the walked chain, not a name "
       "written down somewhere")
    # ⛔ AN INVARIANT, NOT A LITERAL. The chain grows with every commit, so an arm
    # asserting `51` would be red by tomorrow and would be *edited* rather than
    # read. [[feedback-a-gate-is-not-exempt-from-its-own-defect]]
    # ⭐ D439: the rows are PARTITIONED (`ledger_partition`), so a row merged in from another line of history is NAMED,
    # while every row of this walk is still used exactly once and an unexplained row is still red.
    # ⭐ D442: a merged-in row must be USED ON MASTER'S OWN WALK, read for the same ledger.
    mref = master_ref()
    ok(mref is not None, "CONTROL — master's walk is readable (origin/master or master resolves), so D442's rule has a "
                         "subject; a clone without it cannot partition by master's walk")
    m_named = []
    m_used = used_on(real, mref, named=m_named) if mref else set()
    # ⭐ D546 (row 253): a row this head carries for its own landing prices the step out of master's tip — NAMED here. At a
    # PR's merge ref it slides onto the merge (USED) or `gap()` above has refused it; at a branch tip it is LANDING below.
    for _nb, _nt in m_named:
        print(f"     named on master's walk ({mref} at {_nt[:9]}): the row for base {_nb[:9]} prices the step OUT of "
              f"master's tip — this head's own landing (D546); judged on this walk, not master's")
    p_landing = []
    p_used, p_merged, p_other = ledger_partition(real, g_steps, g_buckets, g_slid, master_used=m_used,
                                                 master_named={b for b, _t in m_named}, landing=p_landing)
    ok(n_recorded + n_missing == len(g_steps) and n_recorded == len(p_used)
       and len(p_used) + len(p_merged) + len(p_landing) == len(real) and not p_other,
       f"the {len(g_buckets)} buckets PARTITION the unrecorded steps — "
       f"{n_recorded} recorded + {n_missing} missing = {len(g_steps)} steps; and the "
       f"{len(real)} ledger rows PARTITION as {len(p_used)} used exactly once + {len(p_merged)} merged in (an "
       f"ancestor of HEAD off its first-parent chain: it prices no step of this walk) + {len(p_landing)} landing "
       f"(D546: named on master's walk, judged on the PR's merge walk) + {len(p_other)} unexplained"
       + (f" {[k[:9] for k in p_other][:5]}" if p_other else ""))
    if p_merged:
        print(f"     merged-in rows (named, not counted): {', '.join(k[:9] for k in p_merged[:8])}"
              + (" …" if len(p_merged) > 8 else ""))
    if p_landing:
        print(f"     landing rows (D546; named, not counted): {', '.join(k[:9] for k in p_landing)}")
    # ⭐ D439 — BOTH WAYS, ON THE REAL HISTORY. A second parent of a first-parent merge that is not itself on the chain
    # is the merged-in shape; HEAD (on the chain, starting no step) and a sha no clone holds are the unexplained shapes.
    # A planted row carries no reading digests, so it slides nowhere and moves no step: `gap()`'s answer stands for it.
    fp = kd.git("rev-list", "--first-parent", "HEAD").split()
    fps = set(fp)
    p2 = next((q for m in kd.git("rev-list", "--first-parent", "--merges", "HEAD").split()
               for q in kd.git("rev-list", "--parents", "-n", "1", m).split()[2:] if q not in fps), None)
    ok(p2 is not None, "CONTROL — HEAD's first-parent chain has a merge whose second parent is off the chain, so the "
                       "merged-in plant below exists (a linear history would leave it nothing to test)")
    if p2 is not None:
        # ⭐ D442 NOTE 1 (evidence): the plant must be NEW, or the arms below test a row the ledger already had.
        ok(p2 not in real, f"CONTROL — the plant's base {p2[:9]} is no row of the real ledger")
        lp = dict(real)
        lp[p2] = _row(p2, fp[0], {"M": 1.0}, source="gate")
        u2, m2, o2 = ledger_partition(lp, g_steps, g_buckets, g_slid)
        ok(p2 in m2 and not (set(o2) - set(p_other)) and len(u2) == len(p_used),
           f"D439's rule: a row whose base is a merge's second parent ({p2[:9]}) is MERGED IN — named, never counted, "
           f"and the used rows do not move", plant="merged-in row")
        # the plant carries no reading digests, so it slides nowhere on master's walk either: `m_used` is its ledger's.
        _u, m2b, o2b = ledger_partition(lp, g_steps, g_buckets, g_slid, master_used=m_used)
        ok(p2 in o2b and p2 not in m2b,
           "…and under D442 the SAME row is UNEXPLAINED: no walk of master uses it, so nothing prices it",
           plant="merged-in row unused on master")
        # ⭐ D442 LOW 1 (evidence): the backwards arm could not fail at a tip where the old rule is already red. Drive it
        # on the USED rows alone: green there first, then red with the plant.
        lu = {k: real[k] for k in p_used}
        ok(n_recorded == len(lu), f"CONTROL — on the {len(lu)} USED rows alone the PRE-D439 rule is GREEN, so its red "
                                  f"below is the plant's")
        lu[p2] = lp[p2]
        ok(n_recorded != len(lu),
           "…and THE PLANT reddens the PRE-D439 rule (`n_recorded == len(ledger)`): the plant creates the condition "
           "the old arm failed on, so the arm above is about it", plant="old rule (backwards)")
    # ⭐⭐ D442 MED 1 — THE HOLE, BOTH WAYS, ON A REAL ROW. A row USED only because it SLIDES, whose base is off HEAD's
    # chain (master's own row recorded on a topic branch), loses its head digest: it can no longer slide, so it prices
    # nothing. D439's rule names it MERGED IN (green); D442's reads it UNEXPLAINED (red).
    k_slide = next((rb for rb, _b, _h in g_slid if rb in p_used and rb not in fps), None)
    ok(k_slide is not None, "CONTROL — a real row is USED by SLIDING from a base off HEAD's first-parent chain (the "
                            "shape D442 is about), so the plant below has a subject")
    if k_slide is not None and mref:
        lz = dict(real)
        lz[k_slide] = dict(real[k_slide], head_reading=None)
        z_slid = []
        _za, z_steps, z_buckets = gap(lz, "HEAD", slid=z_slid)
        _u, mz_old, oz_old = ledger_partition(lz, z_steps, z_buckets, z_slid)
        ok(k_slide in mz_old, f"the row {k_slide[:9]} UNSLID reads MERGED IN under D439's rule — the hole evidence found",
           plant="unslid row, D439 (backwards)")
        _u, mz, oz = ledger_partition(lz, z_steps, z_buckets, z_slid, master_used=used_on(lz, mref))
        ok(k_slide in oz and k_slide not in mz,
           f"…and UNEXPLAINED under D442's: master's walk no longer uses it either, so the partition reddens",
           plant="unslid row")
    # ⭐ D442 (row 139) — `branch_cut` and `split_at_cut`, pure, on fixtures: master m1←m2←m3; a branch forked at m2.
    _m = ["m3", "m2", "m1"]
    ok(branch_cut(["m3", "m2", "m1"], "m2", _m) is None, "master itself: NO cut, the full window is gated")
    ok(branch_cut(["pr", "m3", "m2"], "m3", _m) is None,
       "a PR's merge ref (HEAD^1 = master's tip): NO cut, so the PR's own step stays GATED (evidence's condition 2)")
    ok(branch_cut(["h3", "h2", "h1", "m2", "m1"], "h2", _m) == "m2",
       "a branch: the cut is the newest commit of HEAD's first-parent chain on master's (evidence's condition 1)")
    ok(branch_cut(["h3", "mg", "h1", "m2", "m1"], "mg", _m) == "m2",
       "a branch that MERGED master later (mg, its second parent master's): still m2, never a commit off HEAD's chain")
    ok(branch_cut(["x2", "x1"], "x1", _m) is None, "a history sharing no commit with master's chain: the full window")
    _hc = ["h3", "h2", "h1", "m2", "m1"]
    _ls = [("h2", "h3"), ("h1", "h2"), ("m2", "h1"), ("m1", "m2")]
    _g, _n = split_at_cut(_ls, _hc, "m2")
    ok(_g == [("m1", "m2")] and _n == [("h2", "h3"), ("h1", "h2"), ("m2", "h1")],
       "split_at_cut: the step ENDING at the cut stays gated (master's), the three after it are named")
    ok(split_at_cut(_ls, _hc, None) == (_ls, []), "…and with no cut every step is gated")
    # ⭐ D442 at the REAL tip: whatever the cut, gated + named is the whole `.lean` bucket, and a cut lies on BOTH chains.
    if mref:
        _rc = kd.git("rev-list", "--first-parent", "HEAD").split()
        _mc = kd.git("rev-list", "--first-parent", mref).split()
        _cut = branch_cut(_rc, _rc[1] if len(_rc) > 1 else None, _mc)
        _rg, _rn = split_at_cut(g_buckets["lean"], _rc, _cut)
        ok(sorted(_rg + _rn) == sorted(g_buckets["lean"]) and (_cut is None or (_cut in _rc and _cut in set(_mc))),
           f"at the real HEAD: cut {(_cut or 'none')[:9]}; {len(_rg)} `.lean` step(s) gated + {len(_rn)} named = "
           f"{len(g_buckets['lean'])}, the whole bucket")
    for k, what in ((fp[0], "HEAD itself (on the chain, starting no step)"),
                    ("f" * 40, "a base no clone holds")):
        lp = dict(real)
        lp[k] = _row(k, fp[0], {"M": 1.0}, source="gate")
        _u, m3, o3 = ledger_partition(lp, g_steps, g_buckets, g_slid)
        ok(k in o3 and k not in m3, f"a row at {what} is UNEXPLAINED, so the partition reddens",
           plant="unexplained row")
    # a ledger disjoint from the branch is a WRONG ledger, not an empty gap.
    try:
        gap({("f" * 40): _row("f" * 40, "e" * 40, {"M": 1.0})}, "HEAD")
        ok(False, "a ledger with no base on the chain REFUSES", plant="no anchor")
    except SystemExit as e:
        ok(e.code == 2, "a ledger with no base on the chain REFUSES rather than "
                        "reporting a gap of zero", plant="no anchor")
    # ⭐ THE POSITIVE CONTROL FOR THE BUCKETS: a ledger recording EVERY step must
    # empty them, or "5 in the lean bucket" might be a classifier that always says
    # 5. [[feedback-a-probe-must-create-its-condition]]
    full = {b: _row(b, h, {"M": 1.0}) for b, h in g_steps}
    _, _, empt = gap(full, "HEAD")
    ok(all(not v for v in empt.values()),
       f"...and a ledger recording EVERY step empties all {len(empt)} buckets, so the "
       "counts are about the ledger and not a constant", plant="full ledger")
    # ...and removing ONE known `.lean` step must put exactly one back.
    # ⛔⛔ THIS ARM AND THE ONE BELOW USED TO READ `g_buckets["lean"]` — the
    # UNRECORDED `.lean` steps — and on 09/06 the five-step backfill emptied that
    # bucket and BOTH ARMS SILENTLY STOPPED RUNNING. The suite stayed green and
    # its arm count went UP; the only thing that said so was the DISTINCT-PLANT
    # list losing two entries. An arm whose precondition is "the repository is
    # currently in arrears" is an arm that switches off exactly when the work it
    # guards has been done.
    # ⇒ the subject is now every `.lean`-changing step ON THE CHAIN, recorded or
    # not, which is a property of the history and cannot be discharged.
    # [[feedback-a-gate-whose-precondition-is-a-discipline]]
    # [[feedback-probe-silence-has-two-causes]]
    # ⛔ 2026-11-07: AND "touches a `.lean`" IS NOT "lands in the lean bucket" since
    # 2e9cb0e — a step whose only `.lean` is an unprofiled `[[lean_exe]]` root is
    # `neither`. Merging #176 (Main.lean only) made such a step the NEWEST `.lean`
    # step, the pick below took it, and the arm went red on a correct classifier.
    # So the subject is a step with at least one `.lean` the exe-root rule does NOT
    # argue away — the same predicate the classifier applies.
    def _lean_decides(b, h, _m={}):
        return any(unprofiled_root_reason(p, b, h, ROOT, _m) is None
                   for p in _changed_paths(b, h, ROOT) if p.endswith(".lean"))
    lean_steps = [(b, h) for b, h in g_steps
                  if _touches(b, h, ["*.lean"]) and _lean_decides(b, h)]
    ok(bool(lean_steps),
       f"CONTROL — the chain carries {len(lean_steps)} `.lean`-changing step(s) "
       f"for the two arms below to use, independently of what the ledger records")
    # ⛔ AND IT MUST NOT BE THE ANCHOR'S OWN STEP. `gap_anchor` takes the EARLIEST
    # ledger base on the chain, so deleting that row does not open a gap — it moves
    # the window forward and EVERY bucket reads zero. The re-armed form of this arm
    # picked the first `.lean` step, which IS the anchor, and went red for that
    # reason rather than for a defect.
    lean_pick = next((p for p in reversed(lean_steps) if p[0] != g_anchor), None)
    ok(lean_pick is not None,
       "CONTROL — a `.lean` step exists that is NOT the anchor's own, so the arm "
       "below tests a GAP rather than a moved window")
    if lean_pick:
        one = dict(full)
        del one[lean_pick[0]]
        _, _, b1 = gap(one, "HEAD")
        ok(len(b1["lean"]) == 1 and not b1["profiler"] and not b1["neither"]
           and not b1["unclassified"],
           "...and deleting ONE row for a `.lean`-changing step puts exactly that "
           "step, in that bucket, back", plant="one lean step")

    # ⚠️ THE BEHAVIOUR THE ARM ABOVE TRIPPED OVER, RECORDED SO IT IS KNOWN RATHER
    # THAN REDISCOVERED: losing the EARLIEST row does not report a gap. The window
    # simply starts later and every bucket reads zero — a narrowed observation does
    # not say "unknown", it says "nothing unrecorded".
    # [[feedback-unobserved-regions-report-agreement]]
    _noanchor = dict(full)
    del _noanchor[g_anchor]
    _a2, _s2, _b2 = gap(_noanchor, "HEAD")
    ok(_a2 != g_anchor and not any(_b2.values()) and len(_s2) < len(g_steps),
       f"KNOWN BEHAVIOUR — deleting the ANCHOR's row moves the window "
       f"({g_anchor[:9]} → {_a2[:9]}, {len(g_steps)} → {len(_s2)} steps) and every "
       f"bucket reads zero: a coverage LOSS that looks like a clean gap. `--gap` "
       f"prints the anchor and the commits before it for that reason",
       plant="anchor row deleted")

    # ── THE JOIN: `base` AND `head`, DRIVEN BOTH WAYS (D171) ──────────────────
    # ⛔ Every commit below is DERIVED from the live chain, never typed: an arm
    # naming a sha is an arm that stops being about this branch.
    # ⛔ A SLID ROW IS NOT A RITUAL ROW (#154, D382's landing), and the raw ledger cannot tell them
    # apart. A D372 row's `head` is the PRE-SQUASH commit, which a CI clone does
    # not have, so `_touches` on it REFUSED (rc 2) on #154's run — the gate, read
    # through `effective_ledger`, was green. The ritual control reads the rows
    # that record their step WITHOUT sliding; the slid ones are priced by digest
    # and have their own arms (D372).
    _eff, _slid = effective_ledger(real, g_steps)
    _slid_at = {b for _, b, _ in _slid}
    ritual = [(b, h, _eff[b]) for b, h in g_steps
              if b in _eff and b not in _slid_at and _eff[b].get("head") != h]
    ok(all(_eff[b].get("base_reading") and _eff[b].get("head_reading")
           for b in _slid_at),
       f"...and the {len(_slid_at)} SLID row(s) left out of it each carry both "
       f"reading digests, so they are priced by digest and not merely skipped")
    ok(all(records_step(r, b, h) for b, h, r in ritual),
       f"CONTROL — the {len(ritual)} row(s) written by the `--no-ff` landing "
       f"ritual ARE accepted: their head is the merge's second parent, reachable "
       f"from the chain's child and separated from it by no `.lean` and no "
       f"profiler path")
    ok(all(_touches(r["head"], h, ["*.lean"] + PROFILER_PATHS) is False
           for b, h, r in ritual),
       "...and accepted FOR THAT REASON — the separating diff moves no reading — "
       "rather than by a sha comparison that happened to hold")
    if lean_pick:
        lb, lh = lean_pick
        ok(not records_step({"head": lb}, lb, lh),
           "RED-FIRST — a row whose head is separated from the chain's child by a "
           "`.lean` diff does NOT record the step, even though it is reachable",
           plant="head short of a .lean step")
    if len(g_steps) > 2:
        b0, h0 = g_steps[0]
        ok(not records_step({"head": g_steps[-1][1]}, b0, h0),
           "RED-FIRST — a row whose head is NOT reachable from the chain's child "
           "does not record the step, however small the diff",
           plant="head off the span")
    # ⛔ THE LOWER BOUND. A head BEFORE its own base was accepted until 09/06:
    # `rh` was only required to be reachable FROM the child, never to be at or
    # after the base, so a row could price a step off a measurement taken earlier
    # than the step begins.
    if g_buckets["neither"]:
        _eb, _eh = g_buckets["neither"][-1]
        _before = kd.git("rev-parse", _eb + "^")
        ok(not records_step({"head": _before}, _eb, _eh),
           "RED-FIRST — a row whose head is a commit BEFORE its own base records "
           "NOTHING: the head must sit INSIDE the step, not merely upstream of "
           "the child", plant="head before the base")
    ok(not records_step({}, "x", "y") and not records_step({"head": None}, "x", "y")
       and not records_step({"head": ""}, "x", "y"),
       "RED-FIRST — a row with a missing, null or empty head records NOTHING; an "
       "absent field must not read as a match", plant="headless row")

    # ── D372: A ROW SLIDES ACROSS A SPAN THAT MOVES NO READING ─────────────────
    # ⛔ Driven in a SCRATCH repo built in the #142 shape, because the live chain
    # has no rebased PR to drive it on: master M0 · the PR measured on M0 (head P,
    # changes A.lean) · master moves to M1 · the PR rebased onto M1 and merged
    # `--no-ff`. The row names M0 and P, and P is then on no ref.
    # ── AN UNPROFILED EXECUTABLE ROOT (2026-11-06) — in a scratch repo, both ways ──
    print("\nEXE-ROOT. A step changing only an unprofiled `[[lean_exe]]` root is "
          "`neither`; each condition has a plant that keeps it `lean`:")
    _xr = scratch.mkdtemp("x86lean-driftexe-")

    def _xg(*a):
        return kd.git("-c", "user.name=t", "-c", "user.email=t@t", *a, cwd=_xr)

    def _xput(files):
        for p, t in files.items():
            full = os.path.join(_xr, p)
            os.makedirs(os.path.dirname(full) or _xr, exist_ok=True)
            with open(full, "w", encoding="utf-8") as f:
                f.write(t)
    _xg("init", "-q")
    _xn = [0]
    _LAKE = 'name = "t"\n[[lean_lib]]\nname = "X86"\n[[lean_exe]]\nname = "d"\nroot = "Main"\n'
    _BASE = {"lakefile.toml": _LAKE, "X86.lean": "import X86.A\n",
             "X86/A.lean": "def a := 0\n", "Main.lean": "import X86\ndef main : IO Unit := pure ()\n"}

    def _xstep(change, base_extra=None):
        """bucket of the step C1 → C2, where C2 applies `change`; C0 → C1 is the
        anchor's recorded step. Returns the name of the bucket holding the step."""
        _xn[0] += 1
        _xg("checkout", "-q", "--orphan", f"x{_xn[0]}")
        _xg("rm", "-rqf", "--ignore-unmatch", ".")
        _xput(dict(_BASE, **(base_extra or {})))
        _xg("add", "-A"); _xg("commit", "-qm", "C0"); c0 = _xg("rev-parse", "HEAD")
        _xput({"README.md": "r\n"}); _xg("add", "-A"); _xg("commit", "-qm", "C1")
        c1 = _xg("rev-parse", "HEAD")
        _xput(change); _xg("add", "-A"); _xg("commit", "-qm", "C2")
        c2 = _xg("rev-parse", "HEAD")
        _, _, bk = gap({c0: _row(c0, c1, {"X86.A": 1.0})}, c2, repo=_xr)
        hit = [k for k, v in bk.items() if (c1, c2) in v]
        return hit[0] if len(hit) == 1 else f"?{hit}"

    _MAIN2 = {"Main.lean": "import X86\ndef main : IO Unit := pure ()\n-- changed\n"}
    _x = _xstep(_MAIN2)
    ok(_x == "neither",
       f"⭐ a step changing ONLY Main.lean (an unprofiled exe root) is `neither` (got {_x})")
    _x = _xstep(dict(_MAIN2, **{"X86/A.lean": "def a := 1\n"}))
    ok(_x == "lean", f"⛔ …plus one profiled `.lean` and it is `lean` again (got {_x})",
       plant="exe root + library .lean")
    _x = _xstep(_MAIN2, base_extra={"X86/B.lean": "import Main\n"})
    ok(_x == "lean", f"⛔ …and when a library file IMPORTS Main it is `lean` (got {_x})",
       plant="exe root imported")
    for _imp in ("module\npublic import Main\n", "meta import Main\n",
                 "module\npublic meta import Main\n", "private import all Main\n"):
        _x = _xstep(_MAIN2, base_extra={"X86/B.lean": _imp})
        ok(_x == "lean", f"⛔ …and a module-system import ({_imp.splitlines()[-1]!r}) of Main "
           f"is `lean` too (got {_x})", plant="exe root imported (modifier)")
    _x = _xstep(_MAIN2, base_extra={"lakefile.toml": 'name = "t"\n'})
    ok(_x == "lean", f"⛔ …and when Main is NO exe root in lakefile.toml it is `lean` (got {_x})",
       plant="not an exe root")
    _x = _xstep(_MAIN2, base_extra={"lakefile.toml": "this is [not toml\n"})
    ok(_x == "lean", f"⛔ …and an UNPARSEABLE lakefile.toml reads `lean`, never exempt (got {_x})",
       plant="unparseable lakefile")
    _x = _xstep({"X86.lean": "import X86.A\n-- changed\n"},
                base_extra={"lakefile.toml": _LAKE.replace('root = "Main"', 'root = "X86"'),
                            "Main.lean": "def main : IO Unit := pure ()\n"})   # so nothing imports X86
    ok(_x == "lean", f"⛔ …and an exe root that kernel_cost.modules() PROFILES is `lean` (got {_x})",
       plant="profiled exe root")
    _x = _xstep(dict(_MAIN2, **{"notes.txt": "n\n"}))
    ok(_x == "unclassified",
       f"⛔ …and an exe root beside an UNARGUED path is `unclassified`, not `neither` (got {_x})",
       plant="exe root + unargued path")

    # ⭐ D765: a full sha is asked of git once in a run, and everything that can come to name something else is asked each time.
    def _asks(f):
        """(what f gives, how many processes it started)"""
        n, real = [0], subprocess.run

        def counted(*a, **k):
            n[0] += 1
            return real(*a, **k)
        subprocess.run = counted
        try:
            return f(), n[0]
        finally:
            subprocess.run = real
    _x1 = _xg("rev-parse", "HEAD")
    _of = lambda rev: _asks(lambda: (reading_tree(rev, _xr, version=1), _imported_at(rev, _xr), _is_ancestor(_x1, rev, _xr), _changed_paths(_x1, rev, _xr)))
    _f1, _ = _of(_x1)
    ok(_of(_x1) == (_f1, 0), "a full sha asked again starts no process and answers the same")
    _h1, _n1 = _of("HEAD")
    _xput({"X86/A.lean": "import X86.New\ndef a := 9\n"}); _xg("add", "-A"); _xg("commit", "-qm", "moved")
    _h2, _n2 = _of("HEAD")
    ok(_h1 == _f1 and _n1 == _n2 == 4 and _h2[0] != _h1[0] and "X86.New" in _h2[1] and _h2[3] == ["X86/A.lean"],
       f"⛔ …and HEAD is asked each time: a commit between two questions changes the answers ({_n1} and {_n2} processes)", plant="HEAD remembered")
    ok(_of(_x1[:12])[1] == _of(_x1[:12])[1] == 4, "…and so is a short sha", plant="a short sha remembered")
    _x3 = _xg("rev-parse", "HEAD")
    ok([_asks(lambda: _is_ancestor(_x3, _x1, _xr)) for _ in "ab"] == [(False, 1), (False, 0)], "…a No is remembered like a Yes")
    _xg("rm", "-q", "lakefile.toml"); _xg("commit", "-qm", "no lakefile"); _x2 = _xg("rev-parse", "HEAD")
    ok([_asks(lambda: _exe_roots_at(_x2, _xr)) for _ in "ab"] == [(None, 1)] * 2, "⛔ …and what could not be read is asked again", plant="None remembered")
    # row 549: a name that is no full sha, though it holds 40 characters or more, is asked each time; git's own failure is no answer, and a set of paths is asked like a list
    _long = "a-branch-with-a-name-of-more-than-40-letters"
    _xg("branch", _long, _x3)
    ok([_of(r)[1] for r in (_x3 + "^", _x3 + "~1", _long) for _ in "ab"] == [4] * 6, "…and so is `sha^`, `sha~1` or a long branch name", plant="40 characters remembered")
    ok([_asks(lambda: _touches(_x1, _x3, {"X86/A.lean"}, _xr)) for _ in "ab"] == [(True, 1), (True, 0)], "…a set of paths is asked, and remembered")
    _far = scratch.mkdtemp("x86lean-driftfar-")
    subprocess.run(["git", "init", "-q", _far], check=True)
    _a0 = _is_ancestor(_x1, _x3, _far), _imported_at(_x3, _far)
    subprocess.run(["git", "fetch", "-q", _xr, _long], cwd=_far, check=True)
    _a1 = _is_ancestor(_x1, _x3, _far), _imported_at(_x3, _far)
    ok(_a0 == (None, None) and _a1[0] is True and "X86.New" in _a1[1], f"⛔ …and a commit that git does not have is no No: the question is asked again when it is there (got {_a0}, then {_a1})",
       plant="git's failure remembered")
    _u = lambda imported: unprofiled_root_at("Main.lean", _x3, _xr, {("roots", _x3): {"Main.lean"}, ("deep", _x3): (set(), imported)})
    ok(_u(set()) is True and _u(None) is False, "⛔ …and where the imports could not be read, no root is argued away", plant="unread imports taken for none")
    _mods = kd.kernel_cost.modules
    _p1 = _profiled_at(["X86/A.lean", "Main.lean"])
    try:
        kd.kernel_cost.modules = lambda: ["another"]
        ok("another" not in _p1 and _p1 and _profiled_at(["X86/A.lean", "Main.lean"]) == {"another"}, f"…and another `modules()` is another question (got {_p1})")
    finally:
        kd.kernel_cost.modules = _mods

    # ⭐ READING DIGEST v2 (systems, 2026-11-07; paper's REC (2)): the digest leaves out what the classifier argues away,
    #   so a row SLIDES across a master move whose only `.lean` is an unprofiled exe root — #176's shape — and every row
    #   keyed before v2 keeps its v1 meaning. Built in the exe-root fixture repo: M0 → (master) M1 changes Main.lean only;
    #   the PR measured M0 → P on X86/A.lean, is rebased onto M1 and merged --no-ff.
    def _v2slide(version, stamp=True, also_lib=False):
        _xn[0] += 1
        _xg("checkout", "-q", "--orphan", f"v{_xn[0]}")
        _xg("rm", "-rqf", "--ignore-unmatch", ".")
        _xput(_BASE); _xg("add", "-A"); _xg("commit", "-qm", "M0"); m0 = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", "-b", f"vp{_xn[0]}", m0)
        _xput({"X86/A.lean": "def a := 1\n"}); _xg("add", "-A"); _xg("commit", "-qm", "P"); p = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", f"v{_xn[0]}")
        _xput(dict(_MAIN2, **({"X86.lean": "import X86.A\n-- lib moved\n"} if also_lib else {})))
        _xg("add", "-A"); _xg("commit", "-qm", "M1"); m1 = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", "-b", f"vr{_xn[0]}", m1)
        _xput({"X86/A.lean": "def a := 1\n"}); _xg("add", "-A"); _xg("commit", "-qm", "P rebased"); pr = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", f"v{_xn[0]}"); _xg("merge", "-q", "--no-ff", "-m", "merge", pr); mm = _xg("rev-parse", "HEAD")
        row = _row(m0, p, {"X86.A": 1.0})
        row["base_reading"], row["head_reading"] = reading_tree(m0, _xr, version=version), reading_tree(p, _xr, version=version)
        if stamp:
            row["reading_v"] = version
        moved = []
        try:
            gap({m0: row}, mm, repo=_xr, slid=moved)
        except SystemExit as e:
            return ("REFUSED", e.code), (m0, m1, mm)
        return moved, (m0, m1, mm)
    _r, (_a, _b, _c) = _v2slide(2)
    ok(_r == [(_a, _b, _c)],
       "⭐ READING v2 — master moved by Main.lean only (an unprofiled exe root): a v2 row SLIDES to the merge step "
       f"(got {_r if isinstance(_r, tuple) else len(_r)})")
    _r, _ = _v2slide(1)
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — the same shape with a v1 row (stamped 1) is REFUSED, as #170's row was after #176 (paris @98,701,559)",
       plant="v1 digest counts the exe root")
    _r, _ = _v2slide(1, stamp=False)
    ok(_r == ("REFUSED", 2),
       "…and a row with NO `reading_v` (every row written before v2) is read as v1: refused the same way",
       plant="unstamped row read as v2")
    _r, _ = _v2slide(2, also_lib=True)
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — master's move ALSO touches a library `.lean`: v2 still counts it, so the row does not slide",
       plant="v2 over-exempts a library .lean")
    ok(reading_tree(_a, _xr, version=2) == reading_tree(_b, _xr, version=2) and reading_tree(_a, _xr, version=1) != reading_tree(_b, _xr, version=1),
       "…and the digests themselves: across the Main.lean-only move v2 is UNCHANGED and v1 MOVES",
       plant="digest blind")
    # ⭐ D546 (row 253): THE ROW A PR CARRIES FOR ITS OWN LANDING, read on MASTER's walk after master moved — #266's shape
    #   (its CI 48708519279, kernel-delta step 8, rc 2). M0 → (master) M1 changes Main.lean only (v2-invisible); the PR
    #   measured M0 → P on X86/A.lean and is NOT merged. D442 reads master's walk at M1 for the PR's ledger: M0 now starts
    #   a step there that the row does not record. It prices the step OUT of M1, which only the PR's merge walk holds.
    def _landing(also_lib=False, head_reading=None):
        _xn[0] += 1
        _xg("checkout", "-q", "--orphan", f"l{_xn[0]}")
        _xg("rm", "-rqf", "--ignore-unmatch", ".")
        _xput(_BASE); _xg("add", "-A"); _xg("commit", "-qm", "M0"); m0 = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", "-b", f"lp{_xn[0]}", m0)
        _xput({"X86/A.lean": "def a := 1\n"}); _xg("add", "-A"); _xg("commit", "-qm", "P"); p = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", f"l{_xn[0]}")
        _xput(dict(_MAIN2, **({"X86.lean": "import X86.A\n-- lib moved\n"} if also_lib else {})))
        _xg("add", "-A"); _xg("commit", "-qm", "M1"); m1 = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", "-b", f"lm{_xn[0]}", m1)
        _xg("merge", "-q", "--no-ff", "-m", "merge", p); mm = _xg("rev-parse", "HEAD")
        row = _row(m0, p, {"X86.A": 1.0}, source="gate")
        row["base_reading"] = reading_tree(m0, _xr, version=2)
        row["head_reading"] = head_reading or reading_tree(p, _xr, version=2)
        row["reading_v"] = 2
        return {m0: row}, m0, m1, mm

    def _try(f):
        try:
            return f()
        except SystemExit as e:
            return ("REFUSED", e.code)
    _led, _m0, _m1, _mm = _landing()
    ok(_try(lambda: gap(_led, _m1, repo=_xr)) == ("REFUSED", 2),
       "CONTROL (D546) — the PR's landing row on MASTER's walk after master moved (M0 → M1, Main.lean only): `gap()` "
       "with no `out_of_tip` REFUSES it as WRONG, as #266's CI did at fed473f, so the shape below is #266's")
    _n = []
    _r = _try(lambda: used_on(_led, _m1, repo=_xr, named=_n))
    ok(_r == set() and _n == [(_m0, _m1)],
       f"⭐ D546 — …and `used_on` (master's walk, read for the PR's ledger) NAMES it as pricing the step out of M1 and "
       f"uses nothing (got {_r!r}, named {len(_n)})", plant="landing row refused on master's walk")
    _s = []
    _try(lambda: gap(_led, _mm, repo=_xr, slid=_s))
    ok(_s == [(_m0, _m1, _mm)],
       "…and on the PR's MERGE walk the same row SLIDES onto the merge step M1 → merge, the step it was named for",
       plant="landing row lost at the merge")
    _led2, _m0b, _m1b, _mmb = _landing(head_reading="0" * 16)
    _n2 = []
    _try(lambda: used_on(_led2, _m1b, repo=_xr, named=_n2))
    ok(_n2 == [(_m0b, _m1b)] and _try(lambda: gap(_led2, _mmb, repo=_xr)) == ("REFUSED", 2),
       "…and a landing row with a WRONG head digest is named on master's walk but REFUSED on the merge walk: the "
       "naming defers its judgement to the walk that holds its step, and never waives it",
       plant="wrong head digest accepted at the merge")
    _led3, _m0c, _m1c, _mmc = _landing(also_lib=True)
    ok(_try(lambda: used_on(_led3, _m1c, repo=_xr, named=[])) == ("REFUSED", 2),
       "RED-FIRST (D546) — …and when master's move ALSO touched a library `.lean`, M1's digest is not the row's base "
       "digest, so the row prices no step out of M1 and `used_on` still REFUSES it (the naming is that narrow)",
       plant="out-of-tip over-names")
    # ⭐ D546 at a BRANCH TIP (a `workflow_dispatch` on a PR's branch: no merge ref). The branch MERGED master at M0 and
    #   measured its landing row from there, so M0 is an ancestor of the tip off its first-parent chain and no step of the
    #   branch's walk is the landing. R → C is the anchor's recorded step on every walk; master C → M0 (README) → M1
    #   (Main.lean only); the branch C → Q1 → Q2 (X86/A.lean twice) → BM (merges M0); the row is M0 → BM; MM merges BM.
    def _landing_tip():
        _xn[0] += 1
        _xg("checkout", "-q", "--orphan", f"t{_xn[0]}")
        _xg("rm", "-rqf", "--ignore-unmatch", ".")
        _xput(_BASE); _xg("add", "-A"); _xg("commit", "-qm", "R"); r0 = _xg("rev-parse", "HEAD")
        _xput({"README.md": "r\n"}); _xg("add", "-A"); _xg("commit", "-qm", "C"); c = _xg("rev-parse", "HEAD")
        _xput({"README.md": "r2\n"}); _xg("add", "-A"); _xg("commit", "-qm", "M0"); m0 = _xg("rev-parse", "HEAD")
        _xput(_MAIN2); _xg("add", "-A"); _xg("commit", "-qm", "M1"); m1 = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", "-b", f"tb{_xn[0]}", c)
        _xput({"X86/A.lean": "def a := 1\n"}); _xg("add", "-A"); _xg("commit", "-qm", "Q1")
        _xput({"X86/A.lean": "def a := 2\n"}); _xg("add", "-A"); _xg("commit", "-qm", "Q2")
        _xg("merge", "-q", "--no-ff", "-m", "merge master", m0); bm = _xg("rev-parse", "HEAD")
        _xg("checkout", "-q", "-b", f"tm{_xn[0]}", m1)
        _xg("merge", "-q", "--no-ff", "-m", "merge", bm); mm = _xg("rev-parse", "HEAD")
        row = _row(m0, bm, {"X86.A": 1.0}, source="gate")
        row["base_reading"], row["head_reading"] = reading_tree(m0, _xr, version=2), reading_tree(bm, _xr, version=2)
        row["reading_v"] = 2
        return {r0: _row(r0, c, {"X86.A": 1.0}, source="gate"), m0: row}, m0, m1, bm, mm

    def _part_at(led, tip, master, landing):
        sl, nm = [], []
        _a, st, bk = gap(led, tip, repo=_xr, slid=sl)
        mu = used_on(led, master, repo=_xr, named=nm)
        return ledger_partition(led, st, bk, sl, head=tip, repo=_xr, master_used=mu,
                                master_named={b for b, _t in nm}, landing=landing)
    _ledt, _tm0, _tm1, _tbm, _tmm = _landing_tip()

    def _p3(r):   # a partition, not a refusal ("REFUSED", rc): an arm reads its classes only then (a mutant refuses)
        return isinstance(r, tuple) and len(r) == 3
    _r = _try(lambda: _part_at(_ledt, _tbm, _tm1, None))
    ok(_p3(_r) and _tm0 in _r[2],
       "CONTROL (D546) — at the BRANCH TIP, without the landing class, the PR's landing row is UNEXPLAINED (#266's tip "
       "709fec4 with master at fed473f read exactly this once `used_on` stopped refusing), so the shape below is real")
    _lt = []
    _r = _try(lambda: _part_at(_ledt, _tbm, _tm1, _lt))
    ok(_p3(_r) and _lt == [_tm0] and not _r[2],
       f"⭐ D546 — …and with it the row is LANDING (named on master's walk, an ancestor of the tip off its first-parent "
       f"chain), nothing UNEXPLAINED (got landing {len(_lt)})", plant="landing row unexplained at the branch tip")
    _s = []
    _try(lambda: gap(_ledt, _tmm, repo=_xr, slid=_s))
    ok(_s == [(_tm0, _tm1, _tmm)],
       "…and on the PR's merge walk the same row SLIDES onto M1 → merge, where its head digest is judged",
       plant="landing row lost at the merge (tip shape)")
    _ledn = dict(_ledt)
    _ledn[_tm1] = dict(_ledt[_tm0], base=_tm1, base_reading=reading_tree(_tm1, _xr, version=2))
    _lt2 = []
    _r = _try(lambda: _part_at(_ledn, _tbm, _tm1, _lt2))
    ok(_p3(_r) and _tm1 in _r[2] and _tm1 not in _lt2,
       "RED-FIRST (D546) — …and a row master's walk names whose base the branch never MERGED (master's tip M1 itself) "
       "stays UNEXPLAINED at the tip: the landing class asks for ancestry, not the name alone",
       plant="landing class admits a base the branch never merged")
    try:
        reading_tree(_a, _xr, version=3); _bad_v = False
    except SystemExit:
        _bad_v = True
    ok(_bad_v, "…and an unknown digest version REFUSES (never read as v1 or v2)", plant="unknown version accepted")
    try:
        reading_tree(_a, _xr); _no_v = False
    except TypeError:
        _no_v = True
    ok(_no_v, "…and `version` is REQUIRED: a call that does not say which digest it means raises (paper's NIT on #182; "
       "a default is how the older arms wrote v2 digests into unstamped rows)", plant="a default version")
    # ⭐ ON THE REAL CHAIN, #176 itself (paper's named red-first case): its step 88832ef → 02c9aae changed Main.lean only.
    _r176 = [_c_ for _c_ in ("88832ef703d73e4d5a4e03addc13a43fc07f9ba4", "02c9aae474ef303b3ab49d4970eafeb8739bdefc")
             if subprocess.run(["git", "cat-file", "-e", _c_ + "^{commit}"], cwd=ROOT, capture_output=True).returncode == 0]
    if len(_r176) == 2:
        ok(reading_tree(_r176[0], version=2) == reading_tree(_r176[1], version=2)
           and reading_tree(_r176[0], version=1) != reading_tree(_r176[1], version=1),
           "⭐ …and on the REAL chain: across #176 (88832ef → 02c9aae, Main.lean only) v2 is UNCHANGED and v1 MOVES",
           plant="v2 counts #176's exe root")
    else:
        print("  ⚠️  #176's two commits are not in this clone: the real-chain v2 arm is UNRUN here (the fixture arms above still ran)")
    _st = stamp_readings({}, _a, _b, _xr)
    ok(_st.get("reading_v") == READING_V == 2 and _st["base_reading"] == reading_tree(_a, _xr, version=2)
       and _st["head_reading"] == reading_tree(_b, _xr, version=2),
       "…and `stamp_readings` (what --record calls) writes v2 digests AND `reading_v: 2` in one act", plant="record omits the stamp")
    _src = open(os.path.abspath(__file__), encoding="utf-8").read()
    ok("stamp_readings(rows[-1], data[\"base_rev\"], data[\"head_rev\"])" in _src
       and _src.count("rows[-1][\"base_reading\"]") == 0,
       "…and --record goes through it (LIMIT: read from the source; no arm drives a real --record)", plant="record bypasses the stamp")
    ok(row_reading_v({}) == 1 and row_reading_v({"reading_v": 2}) == 2,
       "…and `row_reading_v` reads an absent stamp as 1 (every row in the ledger today)", plant="absent stamp read as 2")

    print("\nD372. A ROW SLIDES — the #142 shape, in a scratch repo, with a mutant "
          "for each condition:")
    _sr = scratch.mkdtemp("x86lean-driftslide-")

    def _g(*a):
        return kd.git("-c", "user.name=t", "-c", "user.email=t@t", *a, cwd=_sr)

    def _put(path, text):
        with open(os.path.join(_sr, path), "w", encoding="utf-8") as f:
            f.write(text)

    _n = [0]

    def _slide_repo(move_path, extra_pr_lean=False, pr_makes_move=False):
        """(M0, P, M1, merge) — `move_path` is the file master's move touches."""
        _n[0] += 1
        _k = _n[0]
        _g("checkout", "-q", "--orphan", f"m{_k}")
        _g("rm", "-rqf", "--ignore-unmatch", ".")
        _put("A.lean", "def a := 0\n"); _put("B.lean", "def b := 0\n")
        _put("README.md", "r0\n")
        _g("add", "-A"); _g("commit", "-qm", "M0")
        m0 = _g("rev-parse", "HEAD")
        _g("checkout", "-q", "-b", f"pr{_k}")
        _put("A.lean", "def a := 1\n")
        if pr_makes_move:
            _put(move_path, "moved\n")
        _g("add", "-A"); _g("commit", "-qm", "P")
        p = _g("rev-parse", "HEAD")
        _g("checkout", "-q", m0)
        _put(move_path, "moved\n"); _g("add", "-A"); _g("commit", "-qm", "M1")
        m1 = _g("rev-parse", "HEAD")
        _g("checkout", "-q", "-b", f"rb{_k}", m1)
        _put("A.lean", "def a := 1\n")
        if extra_pr_lean:
            _put("B.lean", "def b := 2\n")
        _g("commit", "-qam", "P rebased")
        pr = _g("rev-parse", "HEAD")
        _g("checkout", "-q", m1)
        _g("merge", "-q", "--no-ff", "-m", "merge", pr)
        return m0, p, m1, _g("rev-parse", "HEAD")

    _g("init", "-q")

    def _slide_gap(move_path, digests=True, extra_pr_lean=False, head_absent=False,
                   pr_makes_move=False):
        m0, p, m1, mm = _slide_repo(move_path, extra_pr_lean, pr_makes_move)
        row = _row(m0, ("0" * 40) if head_absent else p, {"M": 1.0})
        if digests:
            row["base_reading"] = reading_tree(m0, _sr, version=1)   # an unstamped row is v1 (paper's LOW 1 on #182)
            row["head_reading"] = reading_tree(p, _sr, version=1)
        moved = []
        try:
            _, _, bk = gap({m0: row}, mm, repo=_sr, slid=moved)
        except SystemExit as e:
            return ("REFUSED", e.code), (m0, m1, mm)
        return (bk, moved), (m0, m1, mm)

    (_bk, _mv), (_m0, _m1, _mm) = _slide_gap("README.md")
    _only_docs = (lambda bk, m0, m1: bk["neither"] == [(m0, m1)] and not bk["lean"]
                  and not bk["profiler"] and not bk["unclassified"])
    ok(_mv == [(_m0, _m1, _mm)] and _only_docs(_bk, _m0, _m1),
       "CONTROL — master moved by README.md only: the row for M0 SLIDES to M1 → merge, "
       "no `.lean` step is unrecorded, and master's own README step is the one "
       "`neither` step, as a docs commit is on the real chain")
    _r, _ = _slide_gap("README.md", digests=False)
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — the same shape with a row carrying NO digests (every row before "
       "D372) is refused as a WRONG row: kent's #142 red, reproduced",
       plant="#142 shape, no digests")
    _r, _ = _slide_gap("B.lean")
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — master moved by a `.lean` file: the base's reading inputs moved, "
       "so the row does not slide and is refused", plant="lean master move")
    _r, _ = _slide_gap("lean-toolchain")
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — master moved by a PROFILER_PATHS file (lean-toolchain): refused "
       "the same way", plant="profiler master move")
    _r, _ = _slide_gap("lakefile.toml")
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — master moved by `lakefile.toml` (no `.lean`, not in PROFILER_PATHS, "
       "and no stated exemption): refused, because the digest covers every unexempted "
       "path", plant="lakefile master move")
    ok(reading_input("lakefile.toml") and reading_input("X86/Semantics.lean")
       and reading_input("lean-toolchain") and not reading_input("docs/DECISIONS.md")
       and not reading_input("scripts/check_citations.py"),
       "...and the reading-input set is the classifier's inverted default: lakefile, "
       "`.lean` and the toolchain in; docs and a non-profiler script out")
    ok(all(exempt_reason(x) is not None for x in ("docs/x.lean", "scripts/x.lean", "paper/x.lean"))
       and all(reading_input(x) for x in ("docs/x.lean", "scripts/x.lean", "paper/x.lean")),
       "RED-FIRST — a `.lean` under an EXEMPT prefix is still a reading input (the classifier buckets `.lean` "
       "first; the digest must too, or a change to it never moves the reading)", plant="exempt-prefix .lean")
    _r, _ = _slide_gap("README.md", extra_pr_lean=True)
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — the rebased PR differs from the measured head on a `.lean` file: "
       "the head digest does not match, refused", plant="head reading differs")
    # ⚠️ THE ARM THAT MAKES THE BASE DIGEST LOAD-BEARING. Whenever master's move
    # touches a reading input the merge carries it and the measured head does not,
    # so the HEAD digest alone refuses; a mutant dropping the base check stayed
    # green on every arm above. It matters only when the PR made the SAME edit
    # master made: the heads then agree while the bases differ, and the row's
    # base_ms was read on the wrong base.
    _r, _ = _slide_gap("B.lean", pr_makes_move=True)
    ok(_r == ("REFUSED", 2),
       "RED-FIRST — master and the PR make the SAME `.lean` edit: the head digests "
       "agree and only the BASE digest refuses the slide", plant="convergent edit")
    if lean_pick and g_buckets["neither"]:
        _nb, _nh = g_buckets["neither"][-1]
        ok(reading_tree(lean_pick[0], version=READING_V) != reading_tree(lean_pick[1], version=READING_V)
           and reading_tree(_nb, version=READING_V) == reading_tree(_nh, version=READING_V),
           "...and on the REAL chain the digest moves across a `.lean` step "
           f"({lean_pick[1][:9]}) and stays put across a `neither` step ({_nh[:9]})",
           plant="digest blind")
    (_bk, _mv), (_m0, _m1, _mm) = _slide_gap("README.md", head_absent=True)
    ok(_mv == [(_m0, _m1, _mm)] and _only_docs(_bk, _m0, _m1),
       "...and a row whose `head` object is ABSENT from the repo (a CI clone never "
       "fetches the pre-rebase head) still slides, because the digests decide",
       plant="head object absent")

    # ── D390: A ROW WHOSE BASE IS OFF THE CHAIN SLIDES TOO ─────────────────────
    # ⛔ The STACKED-PR shape: PR2's K1 was measured from PR1's HEAD (P1), and PR1 then merges `--no-ff`, so P1
    # is on no first-parent step and PR2's row could never enter the slide set: every stacked PR paid a ~3 h
    # re-key K2 although its base TREE was unchanged. Same rule as D372: both reading digests must match.
    print("\nD390. AN OFF-CHAIN ROW SLIDES — the stacked shape, in the same scratch repo:")

    def _stack_gap(digests=True, master_lean=False, pr2_differs=False, wrong_at_m1=False):
        _n[0] += 1
        _k = _n[0]
        _g("checkout", "-q", "--orphan", f"s{_k}")
        _g("rm", "-rqf", "--ignore-unmatch", ".")
        _put("A.lean", "def a := 0\n"); _put("B.lean", "def b := 0\n"); _put("README.md", "r0\n")
        _g("add", "-A"); _g("commit", "-qm", "M0")
        m0 = _g("rev-parse", "HEAD")
        _g("checkout", "-q", "-b", f"sp{_k}")
        _put("A.lean", "def a := 1\n"); _g("commit", "-qam", "P1")
        p1 = _g("rev-parse", "HEAD")
        _put("B.lean", "def b := 1\n"); _g("commit", "-qam", "P2")
        p2 = _g("rev-parse", "HEAD")
        if pr2_differs:      # PR2 re-cut after its measurement: the merged head is not the measured one
            _put("B.lean", "def b := 2\n"); _g("commit", "-qam", "P2 re-cut")
        p2m = _g("rev-parse", "HEAD")
        _g("checkout", "-q", m0)
        r1 = _row(m0, p1, {"M": 1.0})
        r1["base_reading"], r1["head_reading"] = reading_tree(m0, _sr, version=1), reading_tree(p1, _sr, version=1)
        if master_lean:      # master moves a reading input before PR1 lands; row1 then records THAT step
            _put("C.lean", "def c := 0\n"); _g("add", "-A"); _g("commit", "-qm", "M0 lean move")
            r1 = _row(m0, _g("rev-parse", "HEAD"), {"M": 1.0})
        _g("merge", "-q", "--no-ff", "-m", "merge PR1", p1)
        m1 = _g("rev-parse", "HEAD")
        _g("merge", "-q", "--no-ff", "-m", "merge PR2", p2m)
        m2 = _g("rev-parse", "HEAD")
        r2 = _row(p1, p2, {"M": 1.0})
        if digests:
            r2["base_reading"], r2["head_reading"] = reading_tree(p1, _sr, version=1), reading_tree(p2, _sr, version=1)
        moved = []
        try:
            led = {m0: r1, p1: r2}
            if wrong_at_m1:  # paper's LIMIT 1: a WRONG row at M1 (names M0, not M1's child; digests match no step)
                w = _row(m1, m0, {"M": 1.0})
                w["base_reading"], w["head_reading"] = "0" * 16, "0" * 16
                led[m1] = w
            _, _, bk = gap(led, m2, repo=_sr, slid=moved)
        except SystemExit as e:
            return ("REFUSED", e.code), (p1, m1, m2)
        return (bk, moved), (p1, m1, m2)

    (_bk, _mv), (_p1, _m1, _m2) = _stack_gap()
    ok((_p1, _m1, _m2) in _mv and (_m1, _m2) not in _bk["lean"],
       "CONTROL — PR2's row (base P1, PR1's head, on no first-parent step) SLIDES onto M1 → M2: "
       "P1 and M1 carry one reading tree, so no `.lean` step is unrecorded", plant="off-chain row ignored")
    (_bk, _mv), (_p1, _m1, _m2) = _stack_gap(digests=False)
    ok(_bk != "REFUSED" and (_m1, _m2) in _bk["lean"],
       "RED-FIRST — the same row with NO digests stays off the chain: M1 → M2 is an unrecorded `.lean` step",
       plant="off-chain row without digests")
    (_bk, _mv), (_p1, _m1, _m2) = _stack_gap(master_lean=True)
    ok(_bk != "REFUSED" and (_m1, _m2) in _bk["lean"],
       "RED-FIRST — master moved a `.lean` file before PR1 landed: M1's reading tree is not P1's, the BASE "
       "digest refuses the slide", plant="off-chain base digest")
    (_bk, _mv), (_p1, _m1, _m2) = _stack_gap(pr2_differs=True)
    ok(_bk != "REFUSED" and (_m1, _m2) in _bk["lean"],
       "RED-FIRST — PR2 was re-cut after its measurement: the merged head's reading tree is not P2's, the "
       "HEAD digest refuses the slide", plant="off-chain head digest")
    _r, _ = _stack_gap(wrong_at_m1=True)
    ok(_r == ("REFUSED", 2),
       "RED-FIRST (paper's LIMIT 1 on D390) — a WRONG row at M1 with digests is still refused when the off-chain "
       "row slides onto M1 → M2: the slide must not overwrite and silence it", plant="slide masks a wrong row")

    # ── THE CONDITIONS A ROW CARRIES (D171, queue item 3) ─────────────────────
    _fake = {"decl_map": {}, "readings": {
        "base": [{"modules": {"M": 100.0 + 10 * i}, "decls": {}, "load1": 1.0,
                  "secs": 9, "pass": p, "side": "base"}
                 for i, p in enumerate((1, 4, 5, 8))],
        "head": [{"modules": {"M": 105.0 + 10 * i}, "decls": {}, "load1": 2.0,
                  "secs": 9, "pass": p, "side": "head"}
                 for i, p in enumerate((2, 3, 6, 7))]}}
    c = kd.pass_conditions(_fake)
    ok(c.get("passes") and [p["pass"] for p in c["passes"]] == [1, 2, 3, 4, 5, 6, 7, 8],
       "CONTROL — the conditions summary orders passes by their STAMPED global "
       "index, across both sides, not by the order they sit in the readings dict")
    # ⛔ THE EXPECTED SLOPE IS THE EXACT ONE, NOT A TOLERANCE AROUND A GUESS. The
    # first form of this arm asserted `|slope - 10*4/7| < 2.0`; the true least
    # squares slope of the planted series is 200/42 = 4.762, and 10*4/7 = 5.714 —
    # so the arm PASSED on a wrong prediction that its own tolerance was wide
    # enough to hide. Computed from the plant instead, and asserted to 1e-9.
    # [[feedback-a-confirmed-prediction-is-not-a-checked-statistic]]
    _pts = sorted([(r["pass"], r["modules"]["M"])
                   for side in ("base", "head") for r in _fake["readings"][side]])
    _mx = statistics.mean([p for p, _ in _pts])
    _my = statistics.mean([v for _, v in _pts])
    _want = (sum((p - _mx) * (v - _my) for p, v in _pts)
             / sum((p - _mx) ** 2 for p, _ in _pts))
    ok(c.get("drift", {}).get("ms_per_pass") is not None
       and abs(c["drift"]["ms_per_pass"] - round(_want, 3)) < 1e-9,
       f"...and it recovers the planted drift EXACTLY: "
       f"{c.get('drift', {}).get('ms_per_pass')} ms/pass on "
       f"`{c.get('drift', {}).get('worst_unit')}`, against {_want:.6f} computed "
       f"from the plant and stored at 3 dp", plant="planted drift")
    _stripped = {"decl_map": {}, "readings": {
        "base": [{k: v for k, v in r.items() if k != "pass"}
                 for r in _fake["readings"]["base"]],
        "head": [{k: v for k, v in r.items() if k != "pass"}
                 for r in _fake["readings"]["head"]]}}
    c2 = kd.pass_conditions(_stripped)
    ok(c2.get("passes") is None and "pre-D171" in c2.get("why", ""),
       "RED-FIRST — readings with NO pass stamp report ABSENT with a reason, not "
       "an invented order and a drift figure that would look measured",
       plant="unstamped readings")
    ok("conditions" not in _row("a", "b", {"M": 1.0})
       and _row("a", "b", {"M": 1.0}, conditions=c)["conditions"] is c,
       "...and a row written without conditions OMITS the key rather than "
       "carrying an empty one that reads as 'measured, and quiet'")

    # ── EVERY BACKFILLED ROW IS DERIVED, NOT JUST THE NAMED WALK'S (D174) ─────
    # ⛔ READ FROM THE SHIPPED REGISTRY, not from a synthetic one: this arm's
    # subject is the COMMITTED ledger, so its digest and budgets must be the ones
    # the committed rows were priced against, or every row would read "priced
    # against another registry" and the arm would be about the fixture.
    _bf = kd.BUDGET_FILE
    _default_ms, _budgets, _floor = kd.read_budgets(_bf)
    _digest = budget_digest(_bf)
    _dm = kd.gated_declarations()
    _bad, _checked, _live, _tags, _nrows = verify_ledger_all(
        real, _dm, _default_ms, _budgets, _floor, _digest)
    _bfill = sum(len(v) for t, v in _tags.items() if t.startswith("backfill:"))
    ok(not _bad and _nrows == _bfill and _bfill > 0,
       f"CONTROL — every one of the {_bfill} backfilled ledger row(s), across "
       f"{len(_checked)} walk(s), re-derives from the walk IT names "
       f"({_nrows} checked)")
    ok(len(_checked) >= 2,
       f"...and it followed {len(_checked)} distinct walks, so the arm is not one "
       f"filename wearing a plural — a single-walk ledger could not tell them apart")
    ok(sum(len(_tags[t]) for t in _live) + _bfill == len(real),
       f"...and the {sum(len(_tags[t]) for t in _live)} non-backfill row(s) are "
       f"NAMED rather than dropped: named + derived = {len(real)}, the whole ledger")
    # ⛔ THE ROW WHOSE EVIDENCE IS GONE. A committed allowance whose walk has been
    # deleted can never be re-derived, and under a gate told ONE filename it would
    # simply never be looked at.
    _bad2, _, _, _, _ = verify_ledger_all(real, _dm, _default_ms, _budgets, _floor,
                                          _digest, docs_dir="/nonexistent-docs-dir")
    ok(_bad2 and all("evidence for a committed row is gone" in b for b in _bad2),
       "RED-FIRST — a backfilled row whose walk is MISSING refuses and says the "
       "evidence is gone, rather than passing unexamined", plant="walk deleted")

    # ── THE LOAD CONTEXT (D174) — including the branch a missing file takes ───
    lc = load_context([{"load1": 10.0}, {"load1": 20.0}])
    ok(lc and "median 15.00" in lc[0] and "max 20.00" in lc[0],
       "CONTROL — the load context reports this walk's own median and max")
    ok(sum(1 for l in lc if " vs " in l) == len(LOAD_REFERENCE),
       f"CONTROL — it quotes all {len(LOAD_REFERENCE)} committed reference walk(s), "
       f"so the factor has a second source and not a remembered number")
    lc2 = load_context([{"secs": 9}, {"secs": 9}])
    ok(len(lc2) == 1 and "cannot be stated" in lc2[0] and "not 'it was quiet'" in lc2[0],
       "RED-FIRST — readings with NO load1 say the conditions cannot be stated, "
       "rather than printing nothing (which reads as quiet)", plant="no load1")
    _real = LOAD_REFERENCE[:]
    try:
        globals()["LOAD_REFERENCE"] = [("docs/does-not-exist.jsonl", "a gone walk")]
        lc3 = load_context([{"load1": 1.0}])
    finally:
        globals()["LOAD_REFERENCE"] = _real
    ok(any("MISSING, not favourable" in l for l in lc3),
       "RED-FIRST — an ABSENT reference walk is reported as a missing comparison, "
       "not silently dropped so the walk looks unremarkable",
       plant="absent reference")

    # ── THE EXEMPTION ARGUMENT, DRIVEN BOTH WAYS (D171) ───────────────────────
    # ⛔ The bucket these arms guard used to be an `else`, so there was nothing to
    # drive: every path was exempt and the arm would have been "does the default
    # still default". The rules are an allowlist now, so each direction is real.
    ok(all(w.strip() for _, w in EXEMPT_RULES) and len(EXEMPT_RULES) >= 4,
       f"CONTROL — every one of the {len(EXEMPT_RULES)} exemption rules carries a "
       f"stated reason (a rule with no reason is an `else` wearing a name)")
    ok(exempt_reason("docs/DECISIONS.md") is not None
       and exempt_reason("scripts/ci_local.py") is not None
       and exempt_reason(".github/workflows/ci.yml") is not None,
       "CONTROL — the three path shapes the real window is made of ARE argued, so "
       "the arms below cannot pass by the rules matching nothing")
    # ⛔ THE FALSIFIERS. Each of these moves EVERY unit's reading and touches no
    # `.lean` file, which is exactly the combination the old `else` sent to
    # "exempt". They must not be exempt.
    falsifiers = ["lean-toolchain", "lake-manifest.json", "vendor/blas.c",
                  "Tests/generated.txt", "toolchain/leanc"]
    unargued = [p for p in falsifiers if exempt_reason(p) is None]
    ok(len(unargued) == len(falsifiers),
       "RED-FIRST — a toolchain pin, a manifest, a vendored source and an "
       "unrecognised artifact are ALL unargued: " + ", ".join(unargued),
       plant="falsifier paths")
    ok(exempt_reason("lean-toolchain") is None
       and _touches_list_has("lean-toolchain"),
       "...and `lean-toolchain` is ALSO named in PROFILER_PATHS, so it is priced "
       "as moving the reading rather than merely refused as unknown",
       plant="toolchain in PROFILER_PATHS")
    # ⛔ AND THE COMPOSITION, not only the predicate: a step whose diff carries one
    # unargued path must leave the exempt bucket even when every other path in it
    # is argued. One unrecognised file in a documentary commit is the shape.
    if g_buckets["neither"]:
        victim = g_buckets["neither"][0]
        real_paths = _changed_paths
        try:
            globals()["_changed_paths"] = (
                lambda b, h, repo=ROOT: (real_paths(b, h, repo) + ["vendor/sneaky.c"])
                if (b, h) == victim else real_paths(b, h))
            _, _, planted = gap(real, "HEAD")
        finally:
            globals()["_changed_paths"] = real_paths
        ok(victim in planted["unclassified"] and victim not in planted["neither"]
           and len(planted["unclassified"]) == 1,
           "RED-FIRST — ONE unargued path in an otherwise fully-argued step moves "
           "that step, and only that step, out of EXEMPT and into UNCLASSIFIED",
           plant="one unargued path")
    _, _, live = gap(real, "HEAD")
    ok(not live["unclassified"],
       f"...and with nothing planted the real window has 0 unclassified steps, so "
       f"the arm above measured the plant and not a standing red")
    # ── the ratchet, both directions, and its unparseable case ────────────────
    ok(judge_ratchet(5, 5) is None, "CONTROL — gap == ceiling is silent")
    ok("landed WITHOUT its ledger row" in (judge_ratchet(6, 5) or ""),
       "a gap ABOVE the ceiling refuses and names the landing ritual, not a wider "
       "ceiling", plant="ratchet up")
    ok("gap SHRANK" in (judge_ratchet(4, 5) or ""),
       "a gap BELOW the ceiling ALSO refuses — slack is where the next unrecorded "
       "landing hides, so the rot is policed in both directions",
       plant="ratchet down")
    # ── what `--gap` says first when it is red (D782) ─────────────────────────
    with tempfile.TemporaryDirectory(prefix="x86lean-driftfirst-") as td:
        import contextlib
        import io
        tip, up = kd.git("rev-list", "--first-parent", "-2", "HEAD").split()
        rp, real_, argv_ = os.path.join(td, "r.txt"), (gap, split_at_cut, _changed_paths), sys.argv

        def first_of(ratchet, **filled):
            """(exit code, first line, lines) of gap_gate() where gap() gives these buckets and the ratchet file holds this text."""
            if ratchet is not None:
                with open(rp, "w", encoding="utf-8") as fh:
                    fh.write(ratchet)
            out = io.StringIO()
            try:
                globals()["gap"] = lambda *a, **k: (up, [(up, tip)], {**dict.fromkeys(("lean", "profiler", "neither", "unclassified"), []), **filled})
                globals()["split_at_cut"] = lambda steps, hc, cut: (steps, [])
                globals()["_changed_paths"] = lambda *a, **k: ["vendor/sneaky.c"]
                sys.argv = ["kernel_drift.py", "--gap", "--ratchet", rp]
                with contextlib.redirect_stdout(out):
                    try:
                        rc = gap_gate(LEDGER)
                    except SystemExit as e:
                        rc = e.code
            finally:
                globals()["gap"], globals()["split_at_cut"], globals()["_changed_paths"] = real_
                sys.argv = argv_
            said = portable.printed(out.getvalue())
            return rc, said[0].replace(os.path.relpath(rp, ROOT), "RATCHET"), len(said)
        ok(first_of(None)[:2] == (2, "FAIL RATCHET: not here. Write it with --gap --write-ratchet, in the commit that earns the number."),
           "`--gap` without its ratchet file says so first", plant="gap first: no ratchet")
        ok(first_of("x\n")[1].startswith("FAIL RATCHET: no line `lean_missing_max <n>`"), "...and one that can not be read", plant="gap first: unread ratchet")
        rc_, line_, n_ = first_of("lean_missing_max 0\n", lean=[(up, tip)])
        ok(rc_ == 2 and n_ > 10 and line_ == "FAIL docs/delta-allowance-ledger.jsonl: 1 step(s) that change a .lean file have no ledger row, and the ceiling is 0. "
           "Record the new one with --record, by the steps below.", "...and a step without its row, before all that it read", plant="gap first: no row")
        line_ = first_of("lean_missing_max 3\n")[1]
        ok(line_.startswith("FAIL RATCHET: 0 step(s) that ") and line_.endswith(". Lower the ceiling with --gap --write-ratchet."),
           "...and a ceiling that is too high, with the ratchet file's name", plant="gap first: slack")
        ok(first_of("lean_missing_max 0\n", unclassified=[(up, tip)])[1].startswith(f"FAIL scripts/kernel_drift.py: step {up[:9]} → {tip[:9]} changes vendor/sneaky.c, "),
           "...and a path that no rule names, with the path", plant="gap first: unargued")
        ok(first_of("lean_missing_max 0\n")[:2] == (0, f"── DRIFT GAP from anchor {up[:9]} over 1 first-parent step(s); 1 recorded, 0 not"),
           "CONTROL — a green `--gap` begins as it did")
    with tempfile.TemporaryDirectory(prefix="x86lean-driftratchet-") as td:
        rp = os.path.join(td, "r.txt")
        ok(read_ratchet(rp) is None, "an ABSENT ratchet reads None")
        open(rp, "w", encoding="utf-8").write(RATCHET_HEADER + "lean_missing_max 7\n")
        ok(read_ratchet(rp) == 7, "...and a written one reads back its number, so "
                                  "the arm above is absence and not a reader that "
                                  "always returns None", plant="ratchet roundtrip")
        open(rp, "w", encoding="utf-8").write(RATCHET_HEADER + "lean_missing_max\n")
        ok(read_ratchet(rp) is None, "a ratchet whose line has NO number reads as "
                                     "unparseable — which the caller must refuse "
                                     "on, never treat as absent", plant="ratchet unparseable")

    # ── C. THE ANCHOR IS PROFILED, NEVER READ FROM THE LEDGER ──────────────────
    print("\nC. THE ANCHOR — re-profiled every run, and the ledger's readings are "
          "dead to the verdict:")
    # ONE pair of readings, judged against three ledgers that differ ONLY in the
    # fields under test. `gb`/`gh` are used because their delta (90) is resolvable
    # against their band (~4): a delta the band swallows can never be convicted by
    # ANY allowance, so it cannot witness that the allowance was read.
    big = {s[0]: _row(*s, {"G": 100.0}) for s in st}                      # sum 400
    pois = {s[0]: _row(*s, {"G": 100.0}, base_ms={"G": 10_000.0}) for s in st}
    small = {s[0]: _row(*s, {"G": 10.0}) for s in st}                     # sum  40
    a_big, _, _ = accumulated_allowance(st, big, DIG)
    a_pois, _, _ = accumulated_allowance(st, pois, DIG)
    a_small, _, _ = accumulated_allowance(st, small, DIG)
    v_big = judge_window(gb, gh, a_big)[0]["verdict"]
    v_pois = judge_window(gb, gh, a_pois)[0]["verdict"]
    v_small = judge_window(gb, gh, a_small)[0]["verdict"]
    ok(a_pois == a_big and v_pois == v_big,
       f"the ledger's `base_ms` perturbed 10x moves NOTHING (`{v_pois}`) — the "
       f"delta comes from this run's profile, never from a recorded reading",
       plant="dead base_ms")
    # ⛔ and its positive control, or the silence above proves only that nothing
    # reads the ledger at all. [[feedback-a-probe-must-create-its-condition]]
    ok(v_big == "ok" and v_small == "OVER",
       f"...while perturbing `allowance` alone moves the SAME readings from "
       f"`{v_big}` to `{v_small}`, so the arm above is a fact about the field and "
       f"not about a ledger nobody reads")

    # ── D. DETECTION, ON A PLANT, WITH THE FLIP POINT STATED FIRST ─────────────
    # ⛔ The corpus cannot supply this: every commit in it landed, so it is over
    # budget nowhere and the k-curve measures REFUSAL, never DETECTION.
    print("\nD. DETECTION — a plant over budget every batch, flip point predicted "
          "BEFORE the run:")
    # ⛔ SIZED SO THE FLIP IS NOT AT k=2. With a surplus that clears the band in
    # one step there is exactly ONE sub-flip observation, and 'not convicted
    # below k' rests on a single cell. The surplus here is a fraction of the
    # band, so three windows sit below the flip and each is checked.
    per_step_alloc, over_per_step, spread, n = 10.0, 15.0, 8.0, 4
    band = kd.K_SIGMA * kd.resolution(_series(1000.0, spread, n),
                                      _series(1000.0, spread, n))
    # OVER needs  d - band > alloc, with d = k*over and alloc = k*per_step:
    #   k*(over - per_step) > band  =>  k > band / (over - per_step)
    predicted = int(math.floor(band / (over_per_step - per_step_alloc))) + 1
    print(f"     band={band:.2f}  surplus/batch={over_per_step - per_step_alloc:.1f}"
          f"  ⇒ PREDICTED first conviction at k={predicted}")
    seen = {}
    for k in range(1, predicted + 2):
        stk = _steps(k)
        ledk = {s[0]: _row(*s, {"D": per_step_alloc}) for s in stk}
        ak, _, _ = accumulated_allowance(stk, ledk, DIG)
        db = {"D": _series(1000.0, spread, n)}
        dh = {"D": _series(1000.0, spread, n, drift=k * over_per_step)}
        seen[k] = judge_window(db, dh, ak)[0]["verdict"]
    ok(all(seen[k] != "OVER" for k in range(1, predicted)),
       f"below the predicted k the plant is NOT convicted "
       f"({', '.join(f'k={k}:{seen[k]}' for k in range(1, predicted))})", plant="sub-flip silence")
    ok(seen[predicted] == "OVER",
       f"...and it IS convicted at exactly the predicted k={predicted}", plant="at-flip conviction")
    # the null arm: the same window with NO drift must stay `ok` at that k, or
    # "convicted at k" is just "everything converts once the window is long".
    stk = _steps(predicted)
    ledk = {s[0]: _row(*s, {"D": per_step_alloc}) for s in stk}
    ak, _, _ = accumulated_allowance(stk, ledk, DIG)
    v_null = judge_window({"D": _series(1000.0, spread, n)},
                          {"D": _series(1000.0, spread, n)}, ak)[0]["verdict"]
    ok(v_null == "ok",
       f"...while a NULL window of the same length is `{v_null}` — the conviction "
       f"is the drift, not the window")

    # ── E. THE BAND ────────────────────────────────────────────────────────────
    print("\nE. THE BAND — one reading a side cannot estimate its own noise:")
    v1 = judge_window({"M": [1000.0]}, {"M": [1500.0]}, alloc)[0]
    ok(v1["verdict"] == "UNMEASURABLE" and v1["band"] == float("inf"),
       "a single reading a side is UNMEASURABLE (infinite band), never silently "
       "decided — a 500 ms delta against a 400 ms allowance included", plant="single-reading refusal")

    # ── F. THE LANDING RULE (D251) ─────────────────────────────────────────────
    # ⭐ THE VERDICTS ARE THE SHIPPED ONES. Each case below is judged by
    # `kernel_delta.verdict` and `ku_delta.verdict` on synthetic readings — the
    # same fixtures their own selftests use for rc 0 / 1 / 3 — so an arm here is
    # about the RULE over real verdicts, and a check that the fixture really
    # produces its rc comes first. [[feedback-a-plant-probes-control-comes-first]]
    print("\nF. THE LANDING RULE — which verdicts license `--record` (D251):")
    import ku_delta as kud
    ms_clean = kd._synthetic({"M": 100.0}, {"M": 110.0})
    ms_over = kd._synthetic({"M": 100.0}, {"M": 200.0})
    ms_unmeas = kd._synthetic({"M": 100.0}, {"M": 105.0}, jitter=80.0)
    ms_budget = {"M": ("abs", 50.0)}
    reg_dir = scratch.mkdtemp("x86lean-landingrule-")
    reg = os.path.join(reg_dir, "ku_budget.txt")
    with open(reg, "w", encoding="utf-8") as fh:
        fh.write("@floor 10\nX86.Basic @ms @on selftestbox 267\n")
    saved_reg, kud.BUDGET_FILE = kud.BUDGET_FILE, reg
    try:
        def ku_file(head_ms, **over):
            d = {"base_rev": ms_clean["base_rev"], "head_rev": ms_clean["head_rev"],
                 "planted": False, "box": "fixture", "machine": "selftestbox",
                 "base_ku": {"X86.Basic": 15856}, "head_ku": {"X86.Basic": 15856},
                 "base_ms": {"X86.Basic": 80.0}, "head_ms": {"X86.Basic": head_ms},
                 "arm": "a-prime"}
            rc, findings = kud.verdict(d, "a-prime", quiet=True)
            d.update(rc=rc, findings=findings)
            d.update(over)
            return d

        def rule(ms, ku=None):
            ms_rc, ku_rc = recompute_verdicts(ms, ku, None, ms_budget, None, {})
            return landing_rule(ms_rc, ms, ku, ku_rc)

        ku_ok, ku_bad = ku_file(80.0), ku_file(474.0)
        rcs = [recompute_verdicts(m, None, None, ms_budget, None, {})[0]
               for m in (ms_clean, ms_over, ms_unmeas)]
        ok(rcs == [0, 1, 3] and (ku_ok["rc"], ku_bad["rc"]) == (0, 1),
           f"CONTROL — the fixtures really are ms CLEAN / FAILED / UNMEASURABLE "
           f"(rc {rcs}) and A′ CLEAN / FAILED (rc {ku_ok['rc']}, {ku_bad['rc']}), by "
           f"the shipped verdicts")
        _st = stamp_rows([{"source": "gate"}, {"source": "backfill:w.jsonl"}],
                         "BOX measurer", "BOX writer", 7)
        ok([r["box"] for r in _st] == ["BOX measurer", "BOX writer"]
           and stamp_rows([{"source": "gate"}], None, "BOX writer", 7)[0]["box"] == "BOX writer",
           "a gate row's `box` is the box its readings were MEASURED on, a backfill row's the "
           "writer's, and a readings file with no box falls back to the writer's",
           plant="the writer's box stamped on a gate row")
        ok(rule(ms_clean) == (LANDED_MS, None),
           "an ms-CLEAN step records, on the ms verdict")
        on, why = rule(ms_over, ku_ok)
        ok(on is None and "does not overrule a conviction" in (why or ""),
           "an ms-FAILED step REFUSES, and an A′ CLEAN beside it does not rescue it",
           plant="A′ overrules a conviction")
        on, why = rule(ms_unmeas)
        ok(on is None and "--arm a-prime --json KU.json" in (why or ""),
           "an UNMEASURABLE step with no A′ REFUSES, and the refusal names the command "
           "that would decide it", plant="UNMEASURABLE records bare")
        ok(rule(ms_unmeas, ku_ok) == (LANDED_A_PRIME, None),
           "⭐ an UNMEASURABLE step with A′ CLEAN on the same pair RECORDS, on A′'s verdict "
           "— the wall item 4 names, moved")
        on, why = rule(ms_unmeas, ku_bad)
        ok(on is None and "ARM A′ FAILED" in (why or "") and "ms ceiling X86.Basic" in why,
           "an UNMEASURABLE step with A′ FAILED REFUSES and quotes A′'s finding",
           plant="A′ FAILED ignored")
        on, why = rule(ms_clean, ku_bad)
        ok(on is None and "ARM A′ FAILED" in (why or ""),
           "a SUPPLIED A′ conviction is never ignored, even beside an ms CLEAN",
           plant="supplied conviction ignored")
        for label, bad, needle, plant in (
                ("--arm a", ku_file(80.0, arm="a"), "--arm 'a'", "arm a accepted"),
                ("a planted A′ file", ku_file(80.0, planted=True), "PLANTED", "planted A′"),
                ("A′ on a different pair", ku_file(80.0, head_rev="2" * 40),
                 "DIFFERENT steps", "pair mismatch"),
                ("an A′ file claiming CLEAN over readings that FAIL",
                 ku_file(474.0, rc=0, findings=[]), "TODAY's registry", "stored rc trusted")):
            on, why = rule(ms_unmeas, bad)
            ok(on is None and needle in (why or ""), f"{label} REFUSES, naming `{needle}`",
               plant=plant)
        on, why = rule(dict(ms_clean, planted=True))
        ok(on is None and "PLANTED" in (why or ""),
           "a PLANTED ms probe never records, even when CLEAN", plant="planted ms")
        # ⛔ THE FIELD IS AUDIT-ONLY, and the arm is the same shape as `base_ms`'s:
        # a window judged over rows that differ ONLY in `landed_on` must not move.
        tagged = {s[0]: dict(_row(*s, {"G": 100.0}),
                             landed_on=landing_record(LANDED_A_PRIME, 3, ku_ok))
                  for s in st}
        a_tag, _, _ = accumulated_allowance(st, tagged, DIG)
        ok(a_tag == a_big and judge_window(gb, gh, a_tag)[0]["verdict"] == v_big,
           "`landed_on` is dead to the window: rows tagged A′ price and judge exactly "
           "as untagged ones", plant="landed_on read")
        ok(landing_record(LANDED_A_PRIME, 3, ku_ok) ==
           {"verdict": "a-prime", "ms_rc": 3, "a_prime_machine": "selftestbox"},
           "...and the record says which instrument decided, the ms rc, and A′'s machine")
    finally:
        kud.BUDGET_FILE = saved_reg

    # ── G. THE WINDOW LANDING (D475) — k decisions in one first-parent step ──────
    # ⭐ The fixtures are F's, judged by the SHIPPED verdict at a scaled registry, and
    # k comes from a real throwaway repo, because `window_batches` reads git.
    print("\nG. THE WINDOW LANDING — a k-decision step judged at its window (D475):")
    wb = {"M": ("abs", 50.0)}
    w_over = kd._synthetic({"M": 100.0}, {"M": 200.0})       # +100 vs 50 per batch
    w_mid = kd._synthetic({"M": 100.0}, {"M": 240.0})        # +140: under flat 150, over strict 126.6
    w_clean = kd._synthetic({"M": 100.0}, {"M": 110.0})
    ids5 = (["D9001", "D9002", "D9003", "D9004", "D9005"], 7, [])

    def wrule(data, batches):
        return window_landing_rule(data, None, wb, None, {}, batches)

    ok(kd.verdict(w_over, None, wb, None, quiet=True, ceilings={})[0] == 1
       and landing_rule(1, w_over)[0] is None,
       "CONTROL — the per-batch rule (D251) REFUSES the fixture: +100 ms against one batch's 50")
    rec, why = wrule(w_over, ids5)
    ok(why is None and rec["verdict"] == LANDED_WINDOW and rec["k"] == 5 and rec["ms_rc"] == 1
       and rec["window_rc"] == 0 and rec["worst_unit"] == "M"
       and abs(rec["worst_share"] - round(100 / (5 / FLAT_BIAS * 50), 3)) < 1e-9,
       "⭐ the same step as 5 decisions RECORDS on the window verdict, k and the worst share "
       "(100 / (5/1.185 x 50) = 0.474) written into landed_on", plant="window refused")
    on, why = wrule(w_mid, (["D9001", "D9002", "D9003"], 3, []))
    ok(on is None and "WINDOW verdict is rc 1" in (why or ""),
       "the strict factor BINDS: +140 is under the flat 3 x 50 = 150 and over 150 / 1.185 = "
       "126.6, so it REFUSES", plant="flat spelling licenses (bias not charged)")
    on, why = wrule(w_over, (["D9001"], 4, []))
    ok(on is None and "one batch" in (why or ""),
       "k = 1 REFUSES and names the plain rule", plant="k = 1 window")
    on, why = wrule(w_over, (["D9001", "D9002", "D9003", "D9004", "D9005"], 7, ["a" * 40]))
    ok(on is None and "UNDERIVABLE" in (why or ""),
       "a `.lean` commit with no decision id makes k UNDERIVABLE and REFUSES",
       plant="unlabelled commit ignored")
    on, why = wrule(w_clean, ids5)
    ok(on is None and "Record it plainly" in (why or ""),
       "a step the per-batch gate passes is never inflated to k allowances",
       plant="clean step windowed")
    on, why = wrule(dict(w_over, planted=True), ids5)
    ok(on is None and "PLANTED" in (why or ""),
       "a PLANTED probe never records as a window", plant="planted window")
    rb = {"M": ("rel", 5.0)}
    ok(window_allowance({"M": 100.0, "N": 1000.0}, ("rel", 5.0), rb, 6.0, 3) == {"M": 18.0, "N": 150.0}
       and allowances_for({"M": 100.0, "N": 1000.0}, ("rel", 5.0), rb, 6.0) == {"M": 6.0, "N": 50.0},
       "the row's allowance is k x the per-batch allowance, the floor scaled with it "
       "(3 x 6 = 18 at the floor, 3 x 50 = 150 above it)", plant="row priced at one batch")
    _dw = scratch.mkdtemp("x86lean-drift-window-")

    def _g(*a):
        return subprocess.run(a, cwd=_dw, capture_output=True, text=True)
    _g("git", "init", "-q", "."); _g("git", "config", "user.email", "t@t"); _g("git", "config", "user.name", "t")
    os.makedirs(os.path.join(_dw, "X86")); os.makedirs(os.path.join(_dw, "docs"))

    def _commit(path, text, subj):
        with open(os.path.join(_dw, path), "a", encoding="utf-8") as fh:
            fh.write(text)
        _g("git", "add", "-A"); _g("git", "commit", "-qm", subj)
        return _g("git", "rev-parse", "HEAD").stdout.strip()
    _wb0 = _commit("X86/A.lean", "def a := 0\n", "base")
    _commit("X86/A.lean", "def b := 1\n", "D9601: one decision, first commit")
    _commit("X86/A.lean", "def c := 2\n", "D9601 §2: the same decision again")
    _commit("docs/N.md", "n\n", "D9602: docs only, no `.lean`")
    _commit("X86/B.lean", "def d := 3\n", "D9603: a second decision")
    _wb1 = _commit("X86/B.lean", "def e := 4\n", "D96030: a longer id is its own decision")
    ids, n, unl = window_batches(_wb0, _wb1, repo=_dw)
    ok((ids, n, unl) == (["D9601", "D9603", "D96030"], 4, []),
       f"k is DERIVED from git: distinct ids of the `.lean` commits ({ids}, from {n} "
       f"commits; the docs-only D9602 not counted)", plant="commits counted, not decisions")
    _wb2 = _commit("X86/A.lean", "def f := 5\n", "a fix with no decision id")
    ok(window_batches(_wb0, _wb2, repo=_dw)[2] == [_wb2],
       "...and a `.lean` commit with no id is RETURNED as unlabelled, never dropped",
       plant="unlabelled dropped")
    # ⭐ D812: the second form, on the four subjects that made it needed and on what must stay without a number.
    for subj, want in (("Record 71 (D730): the last numbers of the model", "D730"),
                       ("Record 66 (D677, rows 427 and 429): 203,694 cases", "D677"),
                       ("Line 267 answered (D731 section 3): three comments", "D731"),
                       ("D810 (D557): the first word is the label", "D810"),
                       ("D662 (row 398): a bracket with no id", "D662")):
        ok(decision_of(subj) == want, f"the subject {subj[:34]!r} carries {want}",
           plant="the bracket not read" if subj[0] != "D" else "the bracket read before the first word")
    for subj, plant in (('Revert "Record 71 (D730): the last numbers"', "a revert counted as the decision it undoes"),
                        ("a cure of what (D730) said: two words", "a mention before the colon taken for a label"),
                        ("three comments: the bound (D730): again", "a bracket after the first colon taken for a label"),
                        ("Record 71 (row 9) (D730): the second bracket", "a later bracket taken for the first"),
                        ("Record 71 (D73): two digits", "an id of two digits"),
                        ("Record 71 (see D730): a bracket that begins with a word", "an id inside the bracket"),
                        ("fixup! Record 71 (D730): the last numbers", "a fixup counted as its decision"),
                        ("squash! Record 71 (D730): the last numbers", "a squash counted as its decision"),
                        ("Revert 'Record 71 (D730): the last numbers'", "a revert in single quotes counted"),
                        ("Revert Record 71 (D730): the last numbers", "a revert without quotes counted"),
                        ("Record 71 (D730) of (row 1): two brackets", "a bracket that the colon does not follow"),
                        ("Record 71 (D730a): a letter after the digits", "an id cut out of a longer word")):
        ok(decision_of(subj) is None, f"RED: the subject {subj[:44]!r} carries no id", plant=plant)
    _wb3 = _commit("X86/A.lean", "def g := 6\n", "Record 9 (D9604): a record's commit")
    ok(window_batches(_wb1, _wb3, repo=_dw) == (["D9604"], 2, [_wb2]),
       "...and `window_batches` counts it: the bracket's id is in, the fix without one is still returned",
       plant="window_batches reads the first word alone")

    # ── ROW 87: a renamed `.lean` must stay visible to `_changed_paths` (this arm cannot fail for `_touches`; paper, #213) ──
    import tempfile as _tf, shutil as _shu
    _d = _tf.mkdtemp(prefix="x86lean-drift-rename-")
    try:
        def _sh(*a):
            return subprocess.run(a, cwd=_d, capture_output=True, text=True)
        _sh("git", "init", "-q", "."); _sh("git", "config", "user.email", "t@t"); _sh("git", "config", "user.name", "t")
        os.makedirs(os.path.join(_d, "X86")); os.makedirs(os.path.join(_d, "docs"))
        open(os.path.join(_d, "X86", "Basic.lean"), "w", encoding="utf-8").write("theorem a : True := trivial\n" * 20)
        _sh("git", "add", "-A"); _sh("git", "commit", "-qm", "base"); _b = _sh("git", "rev-parse", "HEAD").stdout.strip()
        _sh("git", "mv", "X86/Basic.lean", "docs/Basic.md"); _sh("git", "commit", "-qm", "head")
        _h = _sh("git", "rev-parse", "HEAD").stdout.strip()
        _ch = _changed_paths(_b, _h, repo=_d)
        ok("X86/Basic.lean" in _ch and _touches(_b, _h, ["X86/Basic.lean"], repo=_d),
           "a `.lean` RENAMED to a docs path stays in `_changed_paths` (row 87, --no-renames)",
           plant="rename hides .lean")
    finally:
        _shu.rmtree(_d, ignore_errors=True)

    print()
    if fails:
        print(f"⛔ drift-gate selftest: {len(fails)} FAILED")
        for f in fails:
            print(f"   ✘ {f}")
        return 1
    print(f"  {len(arms)} arms, {len(arms) - len(fails)} green; {len(caught)} "
          f"DISTINCT arms caught a plant: {', '.join(caught)}")
    print(f"drift-gate selftest: CLEAN — the ARITHMETIC and the LEDGER only, with "
          f"NO measurement in any arm. A green here says nothing about whether the "
          f"profiler can see a code change; that is the per-batch gate's "
          f"--selftest-measure.")
    return 0


# ══════════════════════════════════════════════════════════════════════════════
# ⭐⭐ THE LANDING RITUAL'S GATE (D164). It does NOT judge kernel time; it
# judges whether the ledger is still being kept. Gated on ONE bucket — the
# steps that change `.lean` — because that is the quantity ORDINARY WORK
# DOES NOT MOVE: a docs commit grows the chain and this number stays put, so
# the gate is not a chore, and a batch landed without a row moves it by one
# and goes red. [[feedback-match-the-gate-units-to-the-growth-law]]
# ⛔ BOTH DIRECTIONS REFUSE. A ceiling that only complains upward rots
# upward: a backfill that removes four holes leaves a ratchet claiming four
# holes that are gone, and the next unrecorded landing hides inside the
# slack. Lowering it is one line, in the commit that earned it.
# [[feedback-under-claims-are-unpoliced]]
@portable.finding_first
def gap_gate(ledger_path):
    """`--gap`: is there a ledger row for each step that changed a `.lean` file?"""
    ledger = load_ledger(ledger_path)
    slid = []
    anchor, steps, buckets = gap(ledger, kd.arg("--head", "HEAD"), slid=slid)
    # ⚠️ D372's limit rides beside its verdict: a slid row's base_ms was read on
    # its ORIGINAL base, on the box and night that row names.
    for rb, b, h in slid:
        print(f"   ↪ SLID (D372): the row for {rb[:9]} prices {b[:9]} → {h[:9]}; the "
              f"span between moved no reading input, and its base_ms is still the "
              f"one measured on {rb[:9]}")
    if slid:
        print(f"   ⚠️  D372's reading inputs: {READING_INPUTS}")
    nl, npr, nn = (len(buckets["lean"]), len(buckets["profiler"]),
                   len(buckets["neither"]))
    nu = len(buckets["unclassified"])
    print(f"── DRIFT GAP from anchor {anchor[:9]} over {len(steps)} "
          # ⛔ `nu` WAS MISSING FROM THIS SUBTRACTION when the fourth bucket
          # was added, so `recorded` counted the unclassified steps as
          # recorded. Invisible while nu == 0, which is every day until the
          # one it matters. [[feedback-a-ratio-survives-a-doubling]]
          f"first-parent step(s); {len(steps) - nl - npr - nn - nu} recorded, "
          f"{nl + npr + nn + nu} not"
          # ⛔ AND THE COMMITS BEFORE THE ANCHOR ARE OUTSIDE THIS AUDIT.
          # Losing the earliest row does not open a gap, it SHRINKS the
          # window; a coverage loss nobody prints looks exactly like a pass.
          + (f"\n   ⚠️  {len(kd.git('rev-list', '--first-parent', anchor).splitlines()) - 1}"
             f" commit(s) precede the anchor and are OUTSIDE this audit"))
    # ⭐ D442: on a BRANCH the window is cut (`branch_cut`) and the branch's own `.lean` steps are NAMED, not gated.
    g_head = kd.arg("--head", "HEAD")
    mref = master_ref()
    hc = kd.git("rev-list", "--first-parent", g_head).split()
    cut = (branch_cut(hc, hc[1] if len(hc) > 1 else None, kd.git("rev-list", "--first-parent", mref).split())
           if mref else None)
    gated, named = split_at_cut(buckets["lean"], hc, cut)
    print(f"   ⓘ  D442 window: " + (f"CUT at {cut[:9]}, the newest commit of {g_head}'s first-parent chain on "
                                   f"{mref}'s; {len(named)} `.lean` step(s) after it are this branch's own, NAMED "
                                   f"below and priced at its landing, not gated here" if cut else
                                   (f"the FULL window ({g_head} or its first parent is on {mref}'s first-parent "
                                    f"chain, or the two share none)" if mref else
                                    "the FULL window (⚠️ neither origin/master nor master resolves, so no cut "
                                    "could be computed)")))
    nl = len(gated)
    print(f"   {nl:3d}  change a `.lean` file          ⇐ GATED: each needs a real "
          f"measurement")
    for b, h in gated:
        print(f"        {b[:9]} → {h[:9]}  {kd.git('log', '--format=%s', '-1', h)[:66]}")
    if named:
        print(f"   {len(named):3d}  change a `.lean` file AFTER THE CUT ⇐ NAMED (D442): the branch's own, priced at "
              f"its landing")
        for b, h in named:
            print(f"        {b[:9]} → {h[:9]}  {kd.git('log', '--format=%s', '-1', h)[:66]}")
    print(f"   {npr:3d}  change no `.lean` but DO change {' or '.join(PROFILER_PATHS)}")
    print(f"        ⚠️  these move the READING or the ALLOWANCE without moving "
          f"the code, so 'nothing to price' is FALSE for them")
    print(f"   {nn:3d}  EXEMPT — every path argued by a rule in EXEMPT_RULES")
    seen = {}
    for b, h in buckets["neither"]:
        for p in _changed_paths(b, h):
            why = exempt_reason(p)
            seen.setdefault(why, set()).add(p)
    for why, ps in sorted(seen.items(), key=lambda kv: -len(kv[1])):
        print(f"        · {len(ps):2d} path(s) — {why}")
        print(f"          {', '.join(sorted(ps)[:6])}"
              + (f", … (+{len(ps)-6})" if len(ps) > 6 else ""))
    print(f"   {nu:3d}  UNCLASSIFIED                   "
          + ("⛔ NOT exempt — see below" if nu else
             "✅ nothing unargued; the exemption is an allowlist, not an `else`"))
    for b, h in buckets["unclassified"]:
        unknown = [p for p in _changed_paths(b, h) if exempt_reason(p) is None]
        print(f"        ⛔ {b[:9]} → {h[:9]}  unargued: {', '.join(unknown[:5])}")
    # ⛔ NO RATCHET HERE, DELIBERATELY. A ratchet exists so a gate on a
    # quantity the WORK consumes is not a chore; the correct number of
    # un-argued exemptions is ZERO and stays zero, so a ceiling would only
    # be somewhere for one to hide. [[feedback-match-the-gate-units-to-the-growth-law]]
    if nu:
        b, h = buckets["unclassified"][0]
        portable.first_line("scripts/kernel_drift.py", f"step {b[:9]} → {h[:9]} changes {[p for p in _changed_paths(b, h) if exempt_reason(p) is None][0]}, "
                            f"which no rule of EXEMPT_RULES names", "Add a rule with its reason, or price the step", nu - 1)
        refuse(f"⛔ {nu} step(s) touch a path no rule in EXEMPT_RULES argues "
               f"about. They are NOT exempt: an unrecognised path is where a "
               f"toolchain pin, a vendored input or a new generated artifact "
               f"would arrive, and each of those moves every reading. Add a "
               f"rule WITH ITS REASON to EXEMPT_RULES, or price the step.")
    ratchet_p = kd.arg("--ratchet", RATCHET)
    ratchet_rel, ledger_rel = os.path.relpath(ratchet_p, ROOT), os.path.relpath(ledger_path, ROOT)
    if "--write-ratchet" in sys.argv:
        with open(ratchet_p, "w", encoding="utf-8") as f:
            f.write(RATCHET_HEADER + f"lean_missing_max {nl}\n")
        print(f"\n✅ ratchet ← {nl} → {ratchet_p}")
        return 0
    if not os.path.exists(ratchet_p):
        portable.first_line(ratchet_rel, "not here", "Write it with --gap --write-ratchet, in the commit that earns the number")
        refuse(f"⛔ no ratchet at {ratchet_p}. A gap with no recorded ceiling "
               f"is not a passing gate, it is an unarmed one; write it with "
               f"--write-ratchet in the commit that earns the number.")
    want = read_ratchet(ratchet_p)
    if want is None:
        portable.first_line(ratchet_rel, "no line `lean_missing_max <n>` that can be read", "Write it with --gap --write-ratchet")
        refuse(f"⛔ {ratchet_p} carries no parseable `lean_missing_max` line. "
               f"An unparseable gate file reports FAILURE, never absence.")
    msg = judge_ratchet(nl, want, ledger_rel)
    if msg:
        portable.first_line(ledger_rel if nl > want else ratchet_rel, f"{nl} step(s) that change a .lean file have no ledger row, and the ceiling is {want}",
                            "Record the new one with --record, by the steps below" if nl > want else "Lower the ceiling with --gap --write-ratchet")
        refuse(msg)
    print(f"\n✅ drift gap: {nl} unrecorded `.lean` step(s), exactly the "
          f"ceiling in {os.path.basename(ratchet_p)}.")
    return 0


def main():
    if "--selftest" in sys.argv:
        return selftest()
    budget_file = kd.arg("--budget", kd.BUDGET_FILE)
    default_ms, budgets, floor = kd.read_budgets(budget_file)
    decl_map = kd.gated_declarations()
    digest = budget_digest(budget_file)
    ledger_path = kd.arg("--ledger", LEDGER)

    # ⭐ THE LEDGER IS DERIVED, AND THIS IS WHAT SAYS SO. Same discipline as the
    # budget file: re-derive every backfilled allowance from the committed walk
    # and require equality, so a hand-edited allowance cannot ride in under a
    # generated header. It compares the NUMBERS, not the bytes, because `t` and
    # `box` are provenance and legitimately differ per append.
    # ⚠️ WHAT IT PROVES AND WHAT IT DOES NOT: that the file matches its
    # derivation, never that the derivation is right. The rule is one line —
    # `effective(budget, that step's own base, floor)` — and it is stated here so
    # it can be corrected rather than only recomputed.
    # [[feedback-a-derivation-gate-wraps-a-false-sentence]]
    # ⛔⛔ `--verify-ledger <ONE FILE>` VERIFIED A SUBSET AND PRINTED A COMPLETE
    # SENTENCE (D174). It filters the ledger by `source == backfill:<that file>`,
    # so rows written from any OTHER walk are not examined — and it says
    # "✅ ledger DERIVED: 11 steps ... equal to the committed ledger", which reads
    # as a statement about the ledger. It is a statement about 11 of its rows.
    # Adding five rows from four new walks left them derivable by nothing, and the
    # CI step names the ONE walk file by literal, so it would never have grown.
    # ⇒ 🔑 THE LEDGER'S OWN ROWS NAME THEIR EVIDENCE in `source`. The gate follows
    # that pointer instead of being told a filename, so a walk added tomorrow is
    # covered without editing the workflow, and a row whose walk is GONE refuses
    # rather than passing unexamined.
    # [[feedback-a-complete-count-of-a-subset]]
    # [[feedback-a-gate-named-by-a-literal-stops-seeing-renamed-work]]
    if "--verify-ledger-all" in sys.argv:
        ledger = load_ledger(ledger_path)
        bad, checked, live, tags, n_rows = verify_ledger_all(
            ledger, decl_map, default_ms, budgets, floor, digest)
        if bad:
            refuse(f"⛔ the ledger is not what its own derivation produces "
                   f"({len(bad)} discrepancies):\n" + "\n".join(bad[:40]) +
                   f"\n   Regenerate with --backfill; do not edit it.")
        print(f"✅ ledger DERIVED, EVERY BACKFILLED ROW: {n_rows} row(s) across "
              f"{len(checked)} walk(s) re-derived and equal to the committed "
              f"ledger, against registry {digest}.")
        for tag, n in checked:
            print(f"     {n:2d} row(s)  {tag}")
        for t in sorted(live):
            print(f"     {len(tags[t]):2d} row(s)  source={t!r} — NOT derivable "
                  f"from a walk (the merge gate's own readings); named here "
                  f"rather than excluded from the sentence above")
        return 0

    walk_v = kd.arg("--verify-ledger")
    if walk_v:
        import delta_repair_price as drp
        w = drp.load_walk(walk_v)
        ur = drp.unit_readings(w, decl_map)
        order = w["order"]
        ledger = load_ledger(ledger_path)
        tag = f"backfill:{os.path.basename(walk_v)}"
        want = {}
        for i in range(len(order) - 1):
            med = {u: statistics.median(v) for u, v in ur[order[i]].items()}
            want[order[i]] = (order[i + 1],
                              allowances_for(med, default_ms, budgets, floor))
        bad = verify_ledger(want, ledger, tag, digest)
        if bad:
            refuse(f"⛔ the ledger is not what its own derivation produces "
                   f"({len(bad)} discrepancies):\n" + "\n".join(bad[:40]) +
                   f"\n   Regenerate it with --backfill; do not edit it.")
        n_u = sum(len(a) for _, a in want.values())
        # ⛔ THE SCOPE IS IN THE SENTENCE NOW. This verifies the rows tagged with
        # THIS walk and no others; without the count of what it left alone, an
        # 11-of-18 check reads as a whole-ledger receipt (D174).
        others = sum(1 for r in load_ledger(ledger_path).values()
                     if r.get("source") != tag)
        print(f"✅ ledger DERIVED: {len(want)} steps x {n_u // max(len(want), 1)} units "
              f"= {n_u} allowances re-derived from {os.path.basename(walk_v)} and "
              f"equal to the committed ledger, against registry {digest}.")
        print(f"⚠️  SCOPE: {others} further ledger row(s) carry a DIFFERENT source "
              f"and were not examined here. Use --verify-ledger-all, which "
              f"follows each row's own `source` and covers all of them.")
        return 0

    if "--gap" in sys.argv:
        return gap_gate(ledger_path)

    if "--record" in sys.argv or "--backfill" in sys.argv:
        rows = []
        saved = kd.arg("--readings")
        if saved:
            data = json.load(open(saved, encoding="utf-8"))
            # ⚖️ THE LANDING RULE (D251), BEFORE ANYTHING IS PRICED OR WRITTEN.
            ku_path = kd.arg("--a-prime")
            ku = json.load(open(ku_path, encoding="utf-8")) if ku_path else None
            window = "--window-landing" in sys.argv
            if window:
                # ⚖️ D475: a k-decision landing, judged at the window (see THE WINDOW LANDING).
                if ku is not None:
                    refuse("⛔ --window-landing judges the ms readings at the window; ARM A′ "
                           "is a per-batch arm and is not combined with it. Drop --a-prime.")
                batches = window_batches(data["base_rev"], data["head_rev"])
                rec, why = window_landing_rule(data, default_ms, budgets, floor,
                                               kd.read_ceilings(), batches)
                if why:
                    refuse(why)
                k = rec["k"]
                print(f"landing rule (D475, window): per-batch ms verdict rc {rec['ms_rc']} · "
                      f"window verdict rc {rec['window_rc']} at k / {FLAT_BIAS} = "
                      f"{k / FLAT_BIAS:.2f} x the per-batch allowance; k = {k} decisions "
                      f"({', '.join(rec['decisions'])}) from {rec['lean_commits']} `.lean` "
                      f"commits; worst share {rec['worst_share']} ({rec['worst_unit']})")
                print(f"   ⚠️ LIMITS: the row records the FLAT sum, k x the allowance at the base "
                      f"(the walk's true sum is up to {FLAT_BIAS}x it in 30.8 % of cases and "
                      f"under it in 12.3 %); each decision counts once whatever its size; only "
                      f"`.lean` commits are counted; a subject naming two decisions at its head "
                      f"counts its first")
            else:
                ms_rc, ku_rc = recompute_verdicts(data, ku, default_ms, budgets, floor,
                                                  kd.read_ceilings())
                landed_on, why = landing_rule(ms_rc, data, ku, ku_rc)
                if why:
                    refuse(why if "does not overrule a conviction" not in why else
                           why + "\n   ⓘ  a landing that carries several decisions in one "
                           "step is judged at its window: add --window-landing (D475).")
                print(f"landing rule (D251): ms verdict rc {ms_rc}"
                      + ("" if ku is None else f" · ARM A′ rc {ku_rc} on {ku.get('machine')}")
                      + f" ⇒ this step lands on the {landed_on} verdict")
            base_units = {}
            for r in data["readings"]["base"]:
                for u, v in kd.units_of(r, data.get("decl_map", decl_map)).items():
                    base_units.setdefault(u, []).append(v)
            med = {u: statistics.median(v) for u, v in base_units.items()}
            rows.append(_row(data["base_rev"], data["head_rev"],
                             (window_allowance(med, default_ms, budgets, floor, k) if window
                              else allowances_for(med, default_ms, budgets, floor)),
                             base_ms=med, digest=digest, source="gate",
                             conditions=kd.pass_conditions(data)))
            rows[-1]["landed_on"] = rec if window else landing_record(landed_on, ms_rc, ku)
            # D372: the digests that let this row slide across a master move that
            # touches no reading input, written while both commits exist here.
            stamp_readings(rows[-1], data["base_rev"], data["head_rev"])
        walk = kd.arg("--backfill")
        if walk:
            import delta_repair_price as drp
            w = drp.load_walk(walk)
            ur = drp.unit_readings(w, decl_map)
            order = w["order"]
            for i in range(len(order) - 1):
                med = {u: statistics.median(v) for u, v in ur[order[i]].items()}
                # ⛔ THE BACKFILL'S CONDITIONS HAVE A DIFFERENT SHAPE AND SAY SO.
                # A walk visits each commit once per SWEEP, so its readings are
                # not the gate's alternating passes; and two sweeps give two
                # points per commit, from which a slope is not a drift
                # measurement. The `why` field states that instead of leaving the
                # key absent, because an absent key reads as "not applicable" and
                # a blank one reads as "measured, and quiet".
                # [[feedback-a-tool-has-no-concept-of-not-applicable]]
                rows.append(_row(order[i], order[i + 1],
                                 allowances_for(med, default_ms, budgets, floor),
                                 base_ms=med, digest=digest,
                                 source=f"backfill:{os.path.basename(walk)}",
                                 conditions={
                                     "passes": [{"sweep": r.get("sweep"),
                                                 "load1": round(r.get("load1", 0.0), 2),
                                                 "secs": r.get("secs")}
                                                for r in w["by"][order[i]]],
                                     "why": "walk sweeps, not gate passes; too "
                                            "few points per commit for a drift "
                                            "slope"}))
        if walk:
            for l in load_context(w["rows"]):
                print("   " + l)
        stamp_rows(rows, (data.get("box") if saved else None), kd.box_stamp(), int(time.time()))
        append_rows(ledger_path, rows, load_ledger(ledger_path))
        print(f"ledger ← {len(rows)} step(s) → {ledger_path}")
        return 0

    anchor = kd.arg("--anchor")
    if not anchor:
        print(__doc__)
        return 2
    head = kd.arg("--head", "HEAD")
    steps = window_steps(anchor, head)
    ledger = load_ledger(ledger_path)
    alloc, unpriced, ledger_rows = accumulated_allowance(steps, ledger, digest)
    print(f"── DRIFT: re-profiling the anchor {steps[0][0][:9]} and the head "
          f"{steps[-1][1][:9]} in ONE session ({len(steps)} batches)")
    data = kd.measure(steps[0][0], head, int(kd.arg("--repeats", "3")))
    sb = unit_series(data["readings"]["base"], data["decl_map"])
    sh = unit_series(data["readings"]["head"], data["decl_map"])
    rows = judge_window(sb, sh, alloc)
    rc, lines = report(rows, unpriced, steps, ledger_rows, alloc, sb,
                       default_ms, budgets, floor)
    print("\n".join(lines))
    return rc


if __name__ == "__main__":
    sys.exit(main())
