#!/usr/bin/env python3
"""ARM A′ — THE DETERMINISTIC KERNEL-WORK GATE, WITH A COMPLEMENT FOR WHAT IT CANNOT SEE.

⚖️ **RULED BY THE HELM, 2026-09-13**, on D229 §3's recommendation: *"ARM A′
ACCEPTED as you recommended: gate Δku for EVERY module, plus an ABSOLUTE,
generous ms ceiling for `X86.Theorems` · `X86.Syntax` · `X86.Basic` (the three
whose ms/ku sits outside the band). Reason: your measurement shows ARM A
under-prices those modules 1.5–3.5×, rising with inductive-change size, and an
absolute ceiling does not inherit the per-run band that made the ms delta gate
UNMEASURABLE. BUILD IT red-first (a plant that ARM A passes and A′ refuses)."*

## THE TWO HALVES, AND WHY NEITHER IS THE GATE ALONE

**Half 1 — Δku, every module.** `ku` is the kernel's `unfolded declarations`
counter. It is EXACT: D187 measured it 0 on all five no-op commits in the corpus
and identical across two machines; D228's control read the same file twice at
Δ 0. So this half needs no repeats, no standard-error band, and has NO
`UNMEASURABLE` verdict — which is the whole reason ARM A was preferred to the ms
delta gate, whose clock could not separate a real commit from a no-op (D187) and
was not reproducible to better than ~25% on one machine in one night (D188).

**Half 2 — an absolute ms ceiling on three modules.** ⛔ **`ku` IS BLIND TO TWO
KINDS OF KERNEL WORK AND ITS BLINDNESS READS AS A MEASURED ZERO** (D228 §3, the
🔑 this gate exists to answer): literal `Nat` arithmetic (K2) and large
no-unfolding terms (K3) cost unbounded kernel time at Δku 0. D229 §1 then
measured how much of this repository is in that shadow: in `X86.Theorems`,
`X86.Syntax` and `X86.Basic` — the three modules a P2 proof or an enum-growing
batch changes — **906 of 1,328 ms (68%) is time the unfolding constant does not
account for.**

⇒ 🔑 ***A GATE WITH NO NOISE HAS NO WAY TO SAY "I DID NOT SEE THAT", SO THE
COMPLEMENT IS NOT A BELT-AND-BRACES — IT IS THE ONLY THING STANDING BETWEEN A
CONFIDENT ZERO AND AN UNBOUNDED REGRESSION.***

## THE CEILING IS ABSOLUTE AND COARSE, AND BOTH WORDS ARE LOAD-BEARING

`kernel_ceilings.txt` is a chronicle of what a TIGHT absolute ceiling becomes: its
own header records `X86.Syntax` passing at **97.6%** and `vectorCoverage` at
**98%**, at which point *"a ceiling whose margin is smaller than the machine's own
spread reports the machine, not the code"*. Those lines are registered at
`measured × 1.6`, a margin chosen when the ceiling was the merge gate and had to
be sensitive.

These are registered at `measured × 3.0` — the SAME rule that file's header states
for its absolute lines, `max(measured × 3.0, 50ms)`, and not a margin invented
here to fit. At 3× the margin is far outside this box's measured 4–8% contention
band, so the ceiling cannot fire on load. **It catches SIZE, which is exactly and
only what it is for: D229 §2's constructor plant shows ku falling behind ms by a
factor that GROWS with the size of an inductive change (1.8× at 128 constructors,
3.6× at 512).**

⛔ **IT IS THEREFORE A TRIPWIRE, NOT A BUDGET.** A change that adds 40% to
`X86.Theorems`'s kernel time passes this half and is caught — if at all — by the
Δku half. That is the division of labour and it is stated so that nobody reads a
green ceiling as "the module did not get more expensive".

## WHY A′ CARRIES ITS OWN REGISTRY

`scripts/ku_delta_budget.txt` holds the ku floor and these three ceilings.
⛔ **They are deliberately NOT added to `kernel_ceilings.txt`, and the reason is
not tidiness.** That file's numbers are per-declaration READINGS at ×1.6 whose
whole history is of numbers re-registered every batch; these are coarse ×3 GATE
ceilings on three whole modules. **Two numbers for one unit in one file, one a
reading and one a verdict, is a file in which each reads as the other** — and
this repository has already paid for a duplicate born in agreement (D148).
✅ **What replaces "one file" is a CHECKED RELATIONSHIP:** `--check-registry`
refuses if an A′ ceiling is BELOW the reading registry's number for the same
unit, so the two cannot silently diverge in the direction that matters.

## THE ku BUDGETS ARE NOT IN THAT FILE, DELIBERATELY

A Δku budget here is `the module's registered RELATIVE ms budget × its base ku`,
read live from `scripts/kernel_delta_budget.txt`. ⭐ **Nothing is copied and no
base reading is stored**, so there is no number here to go stale.

⚠️ **THIS IS A POLICY TRANSFER, DECLARED, AND NOT A MEASUREMENT.** Those
percentages were derived as NOISE allowances for a clock. Applied to a counter
whose noise is exactly zero they are LOOSE — the direction is stated because it
is the unpoliced one. What would tighten them is a Δku walk over real commits per
module, which does not exist: ⛔ **every ku corpus in `docs/` is `Tests.Coverage`
and nothing else** (12 commits × 1 module), which is D229 §4's finding one level
down. That walk is the OPEN ITEM, it is cheap now that a ku reading is seconds
rather than minutes, and it can only tighten these budgets.

  ku_delta.py [--base REV] [--head REV] [--arm a|a-prime] [--json OUT] [--summary OUT.md]
  ku_delta.py --check-registry
  ku_delta.py --selftest

VERDICTS: rc 0 CLEAN · rc 1 FAILED · rc 2 REFUSED (a structural problem; never a
verdict about the change). ⛔ There is no rc 3: this gate does not have one,
because neither half is a per-run band.
"""
# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS — see portable.strict_flags.
# This gate's default path builds TWO WORKTREES, so a mistyped flag that fell
# through to the main path would start tens of minutes of work nobody asked for.
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import deterministic_cost as dc        # noqa: E402  the ku instrument
import kernel_delta as kd              # noqa: E402  base resolution, budgets, ceilings, box stamp
import portable                        # noqa: E402  what a red run says first (D782)
import kernel_cost as kc               # noqa: E402  the shard plan's reader and its total function (D548)

BUDGET_FILE = os.environ.get("X86LEAN_KU_BUDGET",
                             os.path.join(ROOT, "scripts", "ku_delta_budget.txt"))

# The two spellings A′'s registry uses; see `read_registry`. The POPULATION of
# ku-gated modules is not here and is not a list anywhere — see `ku_modules`.
MS_TAG = "@ms"
MACHINE_TAG = "@on"
KU_TAG = "@ku"


def refuse(msg):
    """⛔ EXIT 2, THE DOCUMENTED *REFUSED* CODE — never 1, which is this gate's
    VERDICT that the change failed. `sys.exit("...")` exits 1, so every refusal in
    the first draft of this file reported itself as a FAILING CHANGE. The two must
    be distinguishable: a reader who cannot tell "your commit is over budget" from
    "my registry is malformed" will go looking in the wrong place, and CI cannot
    route them differently either."""
    print(msg)
    sys.exit(2)


# ────────────────────────────────────────────────────────────────────────────
# THE REGISTRY
# ────────────────────────────────────────────────────────────────────────────
def ku_modules(*profiles):
    """The modules to gate for Δku: the UNION of what the profiler reports on the
    trees it was given. ⭐ DERIVED FROM THE ARTIFACT, NEVER FROM A DECLARED LIST.
    (D508: the GATE's population is now `gate_population`, the same rule read from git, because the gate no longer
    profiles every module; this union serves the red-first's subject measurement.)

    ⛔ THE FIRST DRAFT OF THIS FUNCTION READ THE ms BUDGET FILE'S MODULE ROWS AND
    IT WAS WRONG BY TWO MODULES ON ITS FIRST RUN: `X86.Program` and `Tests.Program`
    are registered in `kernel_ceilings.txt` and NOT in `kernel_delta_budget.txt`,
    so a population taken from the budget file silently omitted two of the
    twenty-one modules this repository builds — including one of the two the
    (unit, machine) ceiling work was done for. The helm's word is "EVERY module",
    and a declared list is wrong in the direction of whatever it defaults to.
    [[feedback-a-declared-list-inherits-its-default]]

    ⛔ AND IT IS THE PROFILER'S LIST AND NOT A FILESYSTEM WALK. The tree holds 23
    `.lean` files and builds 21 library modules; `Main.lean` and `AxiomGate.lean`
    are executable roots. A walk would have ku-gated two modules the library does
    not contain — the same error in the other direction. The profiler reports what
    the build actually type-checks, which is the population every other kernel
    number in this repository is about."""
    mods = set()
    for p in profiles:
        mods |= set(p["modules"])
    return sorted(mods)


def read_registry(path=None):
    """(floor_ku, {(module, machine): ms}) — see `read_registry_full`."""
    floor, ceilings, _ = read_registry_full(path)
    return floor, ceilings


def read_registry_full(path=None):
    """(floor_ku, {(module, machine): ms}, {module: ku}) from A′'s own registry.

    ⭐ THE THIRD MAP IS THE NEW-MODULE REGISTRATIONS (D252) — `<module> @ku <n>`:
    the absolute ku a module that is NEW IN A STEP was accepted at. See `verdict`.

    The ms ceilings ride as units whose NAME carries the machine — `X86.Basic @ms
    @on yukon.lan 267` — which `read_budgets` parses natively, because its own
    docstring already promises that "a unit name legitimately contains spaces".
    ⭐ ONE PARSER, NOT A SECOND ONE: the alternative was a bespoke reader for a
    format this repository already has code for, which is the duplicate-born-in-
    agreement shape (D148, and `read_ceilings`'s own note)."""
    path = path or BUDGET_FILE
    default, per, floor = kd.read_budgets(path)
    if default is not None:
        refuse("⛔ ku_delta_budget.txt must not carry @default: the ku budgets come "
                 "from kernel_delta_budget.txt, and a default here would be a second "
                 "answer to a question this file does not ask.")
    if floor is None:
        refuse(f"⛔ no @floor in {path}. Every ku budget is a percentage of a base "
                 f"reading, and a percentage of a module whose base ku is 0 is 0 — "
                 f"a gate that fires on any addition at all.")
    ceilings, new_ku = {}, {}
    for unit, (kind, val) in per.items():
        p = unit.split()
        mach = None
        if len(p) >= 2 and p[-2] == MACHINE_TAG:
            mach, p = p[-1], p[:-2]
        if len(p) == 2 and p[1] == KU_TAG:
            # ⛔ A ku REGISTRATION NAMES NO MACHINE AND IS NEVER A PERCENTAGE. ku is exact
            # and identical across machines (D185), so a machine on this line would claim
            # a dependence that does not exist; and a percentage of a module that is not
            # in the base tree is a percentage of zero — the defect this line repairs.
            if mach is not None:
                refuse(f"⛔ {unit!r}: a `{KU_TAG}` registration carries no "
                         f"`{MACHINE_TAG}` — ku is machine-independent (D185).")
            if kind != "abs" or val != int(val):
                refuse(f"⛔ {unit!r}: a `{KU_TAG}` registration is a whole number of "
                         f"unfoldings, never a percentage — a percentage of a module "
                         f"absent from the base is a percentage of zero.")
            new_ku[p[0]] = int(val)
            continue
        if len(p) != 2 or p[1] != MS_TAG:
            refuse(f"⛔ unrecognised line in {path}: {unit!r}. This file holds "
                     f"@floor, `<module> {MS_TAG} {MACHINE_TAG} <machine> <ms>` and "
                     f"`<module> {KU_TAG} <n>` and nothing else — the ku budgets "
                     f"live in kernel_delta_budget.txt and are read from there.")
        if kind != "abs":
            refuse(f"⛔ {unit!r}: an A′ ms ceiling is ABSOLUTE milliseconds. A "
                     f"percentage ceiling is a delta wearing a ceiling's name, and "
                     f"the per-run band is the thing this half exists to avoid.")
        # ⛔ A CEILING WITH NO MACHINE IS ABSENT, NEVER A LOOSE BOUND — the rule the
        # helm ruled for `kernel_ceilings.txt` on D198. The local↔runner factor is
        # per module (measured 1.6×–2.4×) and cannot be divided out of an absolute
        # number, so a number measured elsewhere is not a weak answer here, it is
        # no answer.
        if mach is None:
            refuse(f"⛔ {unit!r} carries no `{MACHINE_TAG} <machine>`. An absolute "
                     f"ms ceiling names the box it was measured on or it is absent.")
        key = (p[0], mach)
        if key in ceilings:
            refuse(f"⛔ DUPLICATE A′ CEILING for {key}: two lines, two numbers, and "
                     f"nothing to choose between them.")
        ceilings[key] = val
    return floor, ceilings, new_ku


@portable.finding_first
def check_registry(quiet=False):
    """A′'s ceiling for a unit must not sit BELOW the reading registry's.

    ⭐ THIS IS WHAT REPLACES PUTTING BOTH NUMBERS IN ONE FILE. A′'s ceiling is
    coarse (×3) and the reading registry's is tight (×1.6), so A′'s must be the
    larger; if it ever is not, one of the two was re-registered without the other
    and the pair has diverged in the direction where A′ fires before the reading
    it is supposed to be a coarse bound on."""
    floor, ceilings = read_registry()
    readings = kd.read_ceilings()
    bad, rows = [], []
    for (unit, mach), ms in sorted(ceilings.items()):
        # the reading registry keys by (unit, machine) and a machine-unknown line
        # keys as (unit, None); both are compared, because A′ must bound whichever
        # number a reader of that file would find.
        for rkey in ((unit, mach), (unit, None)):
            r = readings.get(rkey)
            if r is None:
                continue
            rows.append((unit, mach, ms, rkey[1], r))
            if ms < r:
                bad.append(f"{unit} on {mach}: A′ ceiling {ms:g} ms is BELOW the "
                           f"reading registry's {r:g} ms"
                           f"{'' if rkey[1] else ' (machine-unknown line)'}")
    if not quiet:
        print(f"A′ registry: floor {floor:g} ku · {len(ceilings)} ms ceiling(s)")
        for unit, mach, ms, rmach, r in rows:
            print(f"  {unit:16} @on {mach:16} A′ {ms:8.0f} ms   reading registry "
                  f"{r:8.0f} ms{'' if rmach else '  (no machine)'}   ratio {ms / r:.2f}x")
        if not rows:
            print("  (no unit is named in both registries — nothing to cross-check)")
    if bad:
        portable.first_line(os.path.relpath(BUDGET_FILE, ROOT), bad[0], "Register the coarse ceiling and the reading's together", len(bad) - 1)
    for b in bad:
        print(f"⛔ {b}")
    return 1 if bad else 0


# ────────────────────────────────────────────────────────────────────────────
# THE MEASUREMENT
# ────────────────────────────────────────────────────────────────────────────
def new_modules(base_worktree, modules):
    """The modules the BASE tree does not have — recorded by the MEASUREMENT, so the
    verdict never infers "new" from a zero. ⛔ A zero is also what a module the census
    reads as empty produces, and a verdict that treated every zero as new would let
    an emptied module escape its relative budget. [[feedback-a-classifiers-value-set-is-a-claim]]"""
    return sorted(m for m in modules
                  if not os.path.exists(os.path.join(base_worktree,
                                                     m.replace(".", os.sep) + ".lean")))


def ku_of(worktree, modules, build=None, secs=None):
    """{module: ku} for one tree. ⛔ Exact, so ONE reading a side is the reading —
    there are no repeats here because there is nothing for repeats to average.
    `build` (D506): the build targets for a scoped reading; None builds the whole tree, as before. Under a scoped build an
    import-only root (`X86`, `Tests`) is 0 from its source (D614): it declares nothing, and reading it needs the whole tree
    compiled. It read 10 on every tree, the wrapper's own constant, so its Δ is 0 either way; a root that gains a declaration is read.
    `secs` (D548): a dict that receives each read module's wall seconds, the weights the next shard plan derives from
    (the first read of a tree carries its whole-tree build)."""
    out = {}
    for m in modules:
        t0 = time.time()
        # ⛔ A MODULE THE OTHER TREE HAS AND THIS ONE DOES NOT IS ZERO, NOT A
        # REFUSAL. The population is the UNION of the two trees precisely so that a
        # change which ADDS a module is gated on the ku it adds; refusing here
        # would make "add a module" the one change this gate cannot judge. The
        # absence is printed, never silently defaulted.
        if not os.path.exists(os.path.join(worktree, m.replace(".", os.sep) + ".lean")):
            out[m] = 0
            print(f"  ku {m:20} {0:>9}   (no such module in this tree)")
            continue
        if build is not None and kc.import_only_file(os.path.join(worktree, m.replace(".", os.sep) + ".lean")):
            out[m] = 0
            print(f"  ku {m:20} {0:>9}   (import-only: from its source, not read, D614)")
            continue
        reading, why = dc.measure(worktree, m) if build is None else dc.measure(worktree, m, build=build)
        if reading is None:
            # ⛔ A GATE THAT REFUSES MUST SAY WHAT IT SAW (D94). A bare "no reading"
            # sends the reader to a local re-run, and a local re-run of a tree that
            # only exists inside this run answers a different question.
            print(f"⛔ no ku reading for {m} in {worktree}: {why}")
            sys.exit(2)
        out[m] = (sum(reading["ku"].values())
                  + reading["orphans"]["orphan_kernel_unfoldings"])
        if secs is not None:
            secs[m] = round(time.time() - t0, 1)
        print(f"  ku {m:20} {out[m]:>9,}   {time.time() - t0:4.1f}s", flush=True)
    return out


# ⚠️ D506: THE RED-FIRST ARM READS ITS SUBJECT, NOT THE TREE. `--selftest-measure` asks two questions: is Δku exactly
# 0 on identical trees, and does A′'s ms half refuse a ku-blind plant that ARM A passes. The ms half judges only the
# units A′'s registry gates by ms, and the plant goes into one module. Reading the whole tree for that made six
# whole-tree passes (ARM 1: profile and ku on two trees; ARM 2: profile and ku on the planted one): on Z1's tree the
# step timed out at 310 min with ≈ 410 needed (dispatch run 47944944026), and every wave adds to each pass.
# So both arms read the SUBJECT: A′'s ms units plus the planted module, derived from the registry, never typed. The
# SUBJECT is a function argument, so the real gate (`main`) never takes one (its ms half has read A′'s units through
# `--only-files` since D508, a scope of its own; its Δku reads the whole tree), and `verdict` refuses (rc 2) a
# subject-scoped reading unless it is given the per-run ceilings only this arm derives. (This said "the real gate
# cannot be narrowed" until D511 §4: false since D508.)
# LIMIT: the control's Δku = 0 is now read on the subject modules, not on every module. Every other module's
# exactness is read by `ku-delta` itself whenever a change leaves that module's inputs alone.
PLANT_MODULE = "X86.Basic"   # the module the ku-blind plant is appended to (`plant_ku_blind`)


def redfirst_subject(ceilings=None):
    """The modules `--selftest-measure` reads: every unit A′'s registry gates by ms (on any machine; the arm derives
    its per-run ceilings for each) and `PLANT_MODULE`."""
    reg = read_registry()[1] if ceilings is None else ceilings
    return sorted({u for (u, _) in reg} | {PLANT_MODULE})


# ⚠️ D508: THE GATE'S ms HALF READS THE UNITS IT JUDGES, AND ITS POPULATION COMES FROM THE TREES. `ku-delta` profiled
# both trees whole (≈ 37 min a tree on master's, 68 on Z1's head) and then read ms for A′'s registered units alone
# (`verdict`, `base_ceilings`, `readings`); the rest of the profile only named the population. The population is now
# `kernel_cost.modules()`'s rule applied to each revision by git (`kernel_delta.modules_at`, the conservation arm's
# source), which is the profiler's own input list, so the set is the same; the Δku half still reads every module.
def ms_units():
    """The units A′'s registry gates by ms, on any machine: what the gate's ms half judges."""
    return sorted({u for (u, _) in read_registry()[1]})


def ms_unit_files(worktree, units):
    """The files of `units` that `worktree` has. A unit absent from one tree (a change that adds and registers it) is
    not profiled there, exactly as `ku_of` reads an absent module as 0; `--only-files` would refuse the missing file."""
    files = (u.replace(".", "/") + ".lean" for u in units)
    return [f for f in files if os.path.exists(os.path.join(worktree, f))]


def gate_population(base_rev, head_rev):
    """The gate's Δku population: every module file of either revision, by `kernel_cost.modules()`'s rule read from git.
    Refuses (rc 2) an empty set: a gate over no module would pass everything."""
    mods = sorted(kd.modules_at(base_rev) | kd.modules_at(head_rev))
    if not mods:
        refuse(f"⛔ no module file in {base_rev} or {head_rev}: a Δku gate over nothing would pass everything.")
    return mods


def shard_build(worktree, modules):
    """What a shard compiles before it reads `modules` in `worktree` (D614): the modules they import, the ones this tree has.
    Until then every ku shard built both trees whole (a shard of run 50382077250 spent 205 minutes, against a step of 330, and the
    tree after it has 1.6 times the kernel time). D550 made the same change to kernel-delta's shards; here the shard's own modules
    are not built either, because the reading elaborates each one and refuses by name on an error."""
    files = [m.replace(".", "/") + ".lean" for m in modules]
    return kc.read_targets([f for f in files if os.path.exists(os.path.join(worktree, f))], root=worktree)


def subject_problem(modules, subject):
    """A sentence naming how a scoped measurement's modules differ from its subject, or None when they are equal.
    The profiler derives `modules`; a module missing from it was not read, and an extra one was read outside the
    scope, and either way the readings are not about the subject."""
    got, want = set(modules), set(subject)
    if got == want:
        return None
    return (f"the profiler read {sorted(got)} and the subject is {sorted(want)}: "
            f"missing {sorted(want - got)}, outside the scope {sorted(got - want)}")


# ════════════════════════════════════════════════════════════════════════════════════════════════════════════════════
# ⭐ D548 (row 255): THE NULL-PAIR SKIP AND THE SHARDS. This gate had neither, and it was the update-branch's draw.
# ════════════════════════════════════════════════════════════════════════════════════════════════════════════════════
# Measured at the forge 2026-12-11 on three open PRs, none of which changes a `.lean`: every kernel-delta-shard ran
# 21-30 s (kernel_delta's null-pair SKIP), while this job read all 118 modules of both trees each time: 230 min (#268),
# 304 (#265, six under the step's 310) and a TIMEOUT at 310 with 140 of 236 read (#267). Δku on such a range is zero
# BY CONSTRUCTION: one exact count over the same inputs on both sides (D187 read it exactly 0 on every no-op commit).
# ⇒ (1) THE SKIP is kernel_delta's own argued classifier (`kd.null_pair_reason`, an INVERTED default: a `.lean`, a
#   PROFILER_PATH, the toolchain, the manifest or an UNCLASSIFIED path measures), REUSED, never re-minted
#   [[feedback-duplicate-born-in-agreement]], plus this gate's OWN method: a range that changes a file carrying Δku's
#   reading, its allowance or its shard plan (KU_METHOD_PATHS) MEASURES, so a change to this gate is exercised on the
#   real tree. ⚠️ `scripts/` is exempt for kernel time, which is why the second clause exists: without it a change to
#   this very file would skip this very gate.
# ⇒ (2) THE SHARDS, D474's shape for kernel-delta: `--shard i/N --out F` reads its modules on both trees and JUDGES
#   NOTHING; `--sharded-verdict DIR` merges the N records BY REFUSAL and runs the one `verdict` over them, in the job
#   still named `ku-delta` (ci_verdict_receipt and the READINGS-JSON harvester read that name). Per module nothing
#   moves: Δku is exact and machine-independent (D185), so a module's two readings may come from any shard; the ms
#   half (A′'s units) is read WHOLE in shard MS_SHARD, so its base and head stay one machine, one session, as before.
#   Each shard keeps the whole-tree build (`build=None`), so no reading condition moves either; the price is a build
#   per shard (44 min a tree on #265's draw), paid in runner minutes, not wall clock.
KU_SHARD_FILE = os.path.join(HERE, "ku_delta_shards.txt")
KU_METHOD_PATHS = ("scripts/ku_delta.py", "scripts/deterministic_cost.py", "scripts/ku_delta_budget.txt",
                   "scripts/ku_delta_shards.txt", "scripts/lean_route.py")
MS_SHARD = 1


def ku_null_pair_reason(base, head, cwd=None):
    """Why this range cannot move a Δku reading or its allowance, or None if it might. None whenever a changed path
    is one of this gate's own (KU_METHOD_PATHS); otherwise kernel_delta's argued classifier decides (`cwd` exists so
    the arms can drive it against a fixture repository)."""
    changed = [p for p in kd.git("diff", "--name-only", "--no-renames", base, head, cwd=cwd or ROOT).split("\n")
               if p.strip()]
    if any(p in KU_METHOD_PATHS for p in changed):
        return None
    return kd.null_pair_reason(base, head, cwd=cwd)


def print_skip(base, head, why):
    print(f"⏭️  SKIP — NULL PAIR (D548): {base[:9]} → {head[:9]} changes nothing that reaches a Δku reading, its "
          f"allowance or its shard plan, so Δku is ZERO BY CONSTRUCTION and nothing is measured.")
    if isinstance(why, str):
        print(f"     {why}")
    else:
        for path, reason in why:
            print(f"     {path}: {reason.split('. ')[0]}")
        print(f"   ⇒ {len(why)} changed path(s), each with a STATED reason (kernel_delta.null_pair_reason, the "
              f"inverted default), none of this gate's own: {', '.join(KU_METHOD_PATHS)}.")
    print("   ⚠️ LIMIT: A′'s ms half is not read either. It judges the TREE, the base's own run judged that tree, and a "
          "range that changes nothing `lake` reads cannot move it.")


def skip_summary_md(base, head, why):
    n = 1 if isinstance(why, str) else len(why)
    return (f"## ku-delta — SKIP (a null pair, D548)\n\n`{base[:9]}` → `{head[:9]}`: {n} changed path(s), none "
            f"reaching a Δku reading, its allowance or its shard plan; Δku is zero by construction and nothing was "
            f"measured. The paths and their reasons are in this job's log.\n")


def shard_modules(modules, spec, path=None):
    """The modules of `modules` shard `spec` (`i/N`) reads, by the plan in `path` (KU_SHARD_FILE): its explicit line,
    else crc32(name) mod N + 1 (`kernel_cost.shard_of`, a TOTAL function, so a module no line names is still read).
    Refuses (rc 2) a malformed spec or plan, and an N the plan does not hold."""
    path = path or KU_SHARD_FILE
    try:
        i, n = kc.parse_shard(spec)
        plan_n, explicit = kc.read_shard_plan(path)
    except (ValueError, OSError) as e:
        refuse(f"⛔ the ku shard cannot be chosen: {e}")
    if n != plan_n:
        refuse(f"⛔ --shard {spec}: the plan in {os.path.basename(path)} has @shards {plan_n}, not {n}")
    return [m for m in modules if kc.shard_of(m, n, explicit) == i]


def merge_shard_records(datas, population, path=None):
    """(merged, problems) for the N shard records of one run; problems non-empty ⇒ merged is None.
    ⛔ A MERGE IS REFUSED, NEVER PADDED (D474's law): a missing or duplicate shard, records of another plan or of
    different revisions, a planted, scoped, reused or SKIP record, a module read by the wrong shard or by two, a shard
    whose two sides read different modules, the ms half anywhere but MS_SHARD (or absent from it), and a union that is
    not `population` each refuse and say which. A missing shard is not a zero."""
    path = path or KU_SHARD_FILE
    if not datas:
        return None, ["no shard records at all: an empty set is not a merged reading of nothing"]
    probs, specs = [], []
    for d in datas:
        try:
            specs.append(kc.parse_shard(str(d.get("shard") or "")))
        except ValueError as e:
            probs.append(f"a record that is not a shard's ({e})")
    if probs:
        return None, probs
    ns = sorted({n for _i, n in specs})
    if len(ns) != 1:
        return None, [f"shards of different plans (N = {ns})"]
    n = ns[0]
    try:
        plan_n, explicit = kc.read_shard_plan(path)
    except (ValueError, OSError) as e:
        return None, [f"the plan cannot be read ({e})"]
    if plan_n != n:
        probs.append(f"the records are shards of N = {n} and the plan holds @shards {plan_n}")
    idx = sorted(i for i, _n in specs)
    if idx != list(range(1, n + 1)):
        probs.append(f"shards present {idx}; the plan needs exactly 1..{n} once each (a missing or duplicate shard "
                     f"is not a zero)")
    for key in ("base_rev", "head_rev"):
        vals = sorted({str(d.get(key)) for d in datas})
        if len(vals) != 1:
            probs.append(f"shards disagree on {key}: {vals}")
    owner = {}
    for (i, _n), d in zip(specs, datas):
        # kent's LOW on #269: a null or mistyped reading merged and the verdict then died with a TypeError, rc 1, the
        # code this gate reserves for a FAILING change. A reading is a {module: int} map, or the merge refuses.
        for k in ("base_ku", "head_ku"):
            v = d.get(k)
            if not isinstance(v, dict) or any(type(x) is not int for x in v.values()):
                probs.append(f"shard {i}'s {k} is not a {{module: int}} map ({type(v).__name__})")
        for k in ("base_ms", "head_ms"):
            if not isinstance(d.get(k, {}), dict):
                probs.append(f"shard {i}'s {k} is not a map ({type(d.get(k)).__name__})")
        if d.get("planted") or d.get("subject") or d.get("base_reused") or d.get("skip"):
            probs.append(f"shard {i}'s record is not a gate reading (planted, subject-scoped, reused or a SKIP)")
        b = set(d["base_ku"]) if isinstance(d.get("base_ku"), dict) else set()
        h = set(d["head_ku"]) if isinstance(d.get("head_ku"), dict) else set()
        if b != h:
            probs.append(f"shard {i} read different modules on its two sides: {sorted(b ^ h)[:5]}")
        wrong = sorted(m for m in b | h if kc.shard_of(m, n, explicit) != i)
        if wrong:
            probs.append(f"shard {i} read {len(wrong)} module(s) the plan puts in another shard: {wrong[:5]}")
        has_ms = bool(d.get("ms_units") or d.get("base_ms") or d.get("head_ms"))
        if (i == MS_SHARD) != has_ms:
            probs.append(f"shard {i} {'carries' if has_ms else 'lacks'} the ms half, which shard {MS_SHARD} alone reads")
        for m in sorted(b | h):
            if owner.setdefault(m, i) != i:
                probs.append(f"{m} read by shard {owner[m]} AND shard {i}")
    got, want = set(owner), set(population)
    if want - got:
        probs.append(f"{len(want - got)} module(s) of the two trees read by NO shard: {sorted(want - got)[:8]}")
    if got - want:
        probs.append(f"{len(got - want)} module(s) read that neither tree has: {sorted(got - want)[:8]}")
    if probs:
        return None, sorted(set(probs))
    ordered = [d for _i, d in sorted(zip([i for i, _n in specs], datas), key=lambda t: t[0])]
    ms = ordered[MS_SHARD - 1]
    merged = {"base_rev": ms["base_rev"], "head_rev": ms["head_rev"], "subject": None,
              "ms_units": ms.get("ms_units"), "planted": False, "base_reused": False,
              "box": f"{ms.get('box')}  [shard {MS_SHARD} of {n}: the ms half; Δku from all {n}]",
              "machine": ms.get("machine"), "machines": [d.get("machine") for d in ordered],
              "shard": f"merged {n}/{n}", "base_ku": {}, "head_ku": {}, "base_secs": {}, "head_secs": {},
              "new_modules": sorted({m for d in ordered for m in d.get("new_modules") or []}),
              "base_ms": dict(ms.get("base_ms") or {}), "head_ms": dict(ms.get("head_ms") or {})}
    for d in ordered:
        for k in ("base_ku", "head_ku", "base_secs", "head_secs"):
            merged[k].update(d.get(k) or {})
    return merged, []


def merged_from(dirpath, base_rev, head_rev):
    """The merged record of the shard records in `dirpath`, or a refusal (rc 2) naming every problem. The records
    must be of THIS range: a shard that measured another base or head is not a reading of the change judged here."""
    files = sorted(f for f in (os.listdir(dirpath) if os.path.isdir(dirpath) else []) if f.endswith(".json"))
    datas = []
    for f in files:
        try:
            with open(os.path.join(dirpath, f), encoding="utf-8") as fh:
                datas.append(json.load(fh))
        except (OSError, ValueError) as e:
            refuse(f"⛔ the shard record {f} cannot be read: {e}")
    print(f"{len(files)} shard record(s) in {dirpath}: {', '.join(files) or 'none'}", flush=True)
    merged, probs = merge_shard_records(datas, gate_population(base_rev, head_rev))
    if merged is not None and (merged["base_rev"], merged["head_rev"]) != (base_rev, head_rev):
        probs = [f"the shards measured {merged['base_rev'][:9]} → {merged['head_rev'][:9]} and this job judges "
                 f"{base_rev[:9]} → {head_rev[:9]}"]
    if probs:
        refuse("⛔ the shard records do not merge into one reading of this change (D548), so there is no verdict:\n"
               + "\n".join(f"   - {p}" for p in probs))
    print(f"merged: {len(merged['head_ku'])} modules from {merged['shard']}, the ms half from shard {MS_SHARD} "
          f"({merged['machine']}); the shards ran on {', '.join(str(m) for m in merged['machines'])}", flush=True)
    return merged


# ⭐ D548: THE PLAN IS DERIVED, NOT CHOSEN. Its weights are the read seconds a `ku-delta` log prints per module
# (`ku_of`'s line), summed over both sides, with each side's FIRST read dropped and named: that read carries the
# whole-tree build (#265's `Tests`, 2,639 s), which every shard pays once anyway. The greedy rule is kernel_delta's
# `shard_plan` (longest first, each to the least-loaded shard), restated rather than factored out: that function reads
# a kernel-time readings file, and moving its loop would touch kernel_delta.py, a PROFILER_PATH, so the change would
# make every kernel-delta shard MEASURE on its own PR, the very draw this row removes.
KU_LOG_LINE = re.compile(r"\bku (\S+)\s+[0-9,]+\s+([0-9]+(?:\.[0-9]+)?)s\s*$")


def times_from_log(text):
    """({module: seconds over both sides}, [the first read of each side, dropped]) from a `ku-delta` log."""
    times, dropped, side, first = {}, [], None, False
    for line in text.splitlines():
        if line.rstrip().endswith(("base tree:", "head tree:")):
            side, first = line.rstrip()[-10:-6], True
            continue
        m = KU_LOG_LINE.search(line)
        if not m or side is None:
            continue
        if first:
            dropped.append(f"{side}:{m.group(1)}")
            first = False
            continue
        times[m.group(1)] = times.get(m.group(1), 0.0) + float(m.group(2))
    return times, dropped


def shard_plan_from_times(times, n):
    """({module: shard}, [load per shard]) balancing `times` over n shards, longest first, each to the least-loaded."""
    load, plan = [0.0] * n, {}
    for m in sorted(times, key=lambda x: (-times[x], x)):
        k = min(range(n), key=lambda s: (load[s], s))
        plan[m] = k + 1
        load[k] += times[m]
    return plan, load


def print_shard_plan(log, n):
    """Print a `ku_delta_shards.txt` body derived from a `ku-delta` job log (`--shard-plan-log LOG --shards N`)."""
    try:
        n = int(n)
        text = open(log, encoding="utf-8", errors="replace").read()
    except (TypeError, ValueError, OSError) as e:
        refuse(f"⛔ --shard-plan-log LOG --shards N: {e}")
    times, dropped = times_from_log(text)
    if not times or n < 1:
        refuse(f"⛔ no `ku <module> <n> <secs>s` line under a `base tree:`/`head tree:` header in {log}, or N < 1")
    plan, load = shard_plan_from_times(times, n)
    print(f"# DERIVED by `python3 scripts/ku_delta.py --shard-plan-log <log> --shards {n}` from {os.path.basename(log)}:"
          f" {len(times)} modules weighed by their read seconds over both sides;")
    print(f"# dropped (each side's first read, which carries the whole-tree build): {', '.join(dropped)}.")
    print("# Load per shard, seconds of reads over both sides (each shard also pays the two builds): "
          + ", ".join(f"{k + 1}: {v:,.0f}" for k, v in enumerate(load)))
    print(f"@shards {n}")
    for m in sorted(plan, key=lambda x: (plan[x], -times[x], x)):
        print(f"{m} {plan[m]}")
    return 0


def ms_of(worktree):
    """{module: kernel ms} for one tree, through the SAME profiler every other
    gated kernel number in this repository comes from (`kernel_cost.py`)."""
    return kd.profile(worktree, sorted(kd.gated_declarations()))["modules"]


def reused_base(base_from, rev, modules, machine):
    """(problem, side): ARM 2's BASE taken from ARM 1's reading, or the reason it cannot be.

    ⭐ WHY (2026-12-06, the job at 4 h 59 m of its step's 310): ARM 2's base is the UNPLANTED head, the very tree ARM 1
    has just measured twice. In ARM 2 the base is read for Δku only (A′'s ms half there is judged against the per-run
    ceilings ARM 1 derived), and ku is exact, so ARM 1's head reading IS ARM 2's base reading. Re-measuring it was one
    of the job's four tree measurements (~37 min of profile and ~35 min of ku read each), saved with no arm weakened.
    ⛔ It is reused only when it is a reading of the SAME revision, UNPLANTED, on THIS machine, over the SAME modules
    the planted measurement derives; anything else is a problem sentence and `measure` refuses on it (rc 2)."""
    if base_from.get("planted"):
        return ("the reading offered as ARM 2's base is PLANTED, so it is not the unplanted tree the base must be", None)
    if base_from.get("head_rev") != rev:
        return (f"the reading offered as ARM 2's base measured {str(base_from.get('head_rev'))[:9]}, and this base is "
                f"{rev[:9]}: a reading of another revision is not this one's", None)
    if base_from.get("machine") != machine:
        return (f"the reading offered as ARM 2's base was taken on {base_from.get('machine')!r} and this measurement "
                f"runs on {machine!r}: per-box readings say nothing about another box", None)
    have = set(base_from.get("head_ku") or {})
    if have != set(modules):
        diff = sorted(have ^ set(modules))
        return (f"the reading offered as ARM 2's base read {len(have)} module(s) and this measurement derives "
                f"{len(modules)}; they differ on {diff[:5]}{' …' if len(diff) > 5 else ''}", None)
    return (None, {"ku": dict(base_from["head_ku"]), "ms": dict(base_from["head_ms"]),
                   "new": list(base_from.get("new_modules") or [])})


def measure(base_rev, head_rev, keep=None, plant=None, base_from=None, subject=None, shard=None):
    """⭐ BOTH ARMS GET THE IDENTICAL MEASUREMENT — the arm switch lives in
    `verdict` alone. That is not an economy, it is what makes the red-first
    demonstration mean anything: a plant that A passes and A′ refuses has to be a
    difference between two DESIGNS, not between two programs that measured
    different things.

    `base_from`: a reading of the SAME unplanted revision taken earlier in this run (ARM 1's), whose head side becomes
    this measurement's base instead of measuring that tree again (`reused_base` says when it may).
    `subject` (D506): module names to build, profile and read, instead of the tree; the record says `subject`, and
    `verdict` judges such a record only with per-run ceilings. `main` never passes it.
    `shard` (D548): `i/N`, read only the modules the plan puts in shard i, on both trees, building what they import and not the
    tree (`shard_build`, D614), and A′'s ms half only in shard MS_SHARD; the record carries `shard` and no verdict is taken on it alone."""
    if os.environ.get("X86LEAN_KU_REFUSE_MEASURE"):
        # D548: the selftest's REFUSING STUB for the one side-effecting path (worktrees, builds, the fleet lock), set
        # for every arm that runs `main` in a child, so a mutant that loses the SKIP refuses here instead of measuring.
        refuse("⛔ MEASURE-STUB: measure() reached under X86LEAN_KU_REFUSE_MEASURE (a selftest arm's stub); nothing "
               "was built or read")
    if shard and subject:
        refuse("⛔ a shard reads its part of the TREE and a subject is a scope of its own: one measurement does one")
    only = [m.replace(".", "/") + ".lean" for m in subject] if subject else None
    units = None if subject else ms_units()
    if shard and kc.parse_shard(shard)[0] != MS_SHARD:
        units = []
    decls = sorted(kd.gated_declarations())

    def prof(wt):
        if subject:
            return kd.profile(wt, decls, only=only)
        # D508: the gate's ms half judges A′'s units alone, so the profile reads those (the ones this tree has).
        files = ms_unit_files(wt, units)
        return kd.profile(wt, decls, only=files) if files else {"modules": {}, "unread": []}
    tmp = keep or tempfile.mkdtemp(prefix="x86lean-kudelta-")
    base_wt, head_wt = os.path.join(tmp, "base"), os.path.join(tmp, "head")
    base_secs, head_secs = {}, {}
    made = []
    try:
        sides = ((head_wt, head_rev),) if base_from else ((base_wt, base_rev), (head_wt, head_rev))
        for wt, rev in sides:
            if not os.path.exists(wt):
                kd.git("worktree", "add", "--detach", wt, rev)
                made.append(wt)
        if plant:
            plant(head_wt)
        if subject:
            print(f"SUBJECT ONLY (D506): building, profiling and reading {len(subject)} module(s), not the tree: "
                  f"{', '.join(subject)}", flush=True)
        if units is not None and shard and not units:
            print(f"SHARD {shard} (D548): no ms reading here (A′'s ms half is shard {MS_SHARD}'s); ku for this shard's "
                  f"modules of both trees", flush=True)
        elif units is not None:
            scope = "this shard's modules" if shard else "every module file"
            print(f"ms READ FOR A′'s {len(units)} UNIT(S) ONLY (D508): {', '.join(units)}; ku for {scope} of both "
                  f"trees", flush=True)
        if base_from is None:
            print("profiling base …", flush=True)
            base_p = prof(base_wt)
        else:
            print(f"base: REUSED, ARM 1's reading of {str(base_from.get('head_rev'))[:9]} (unplanted, this box), "
                  f"not measured again — see `reused_base`", flush=True)
            base_p = {"modules": dict(base_from.get("head_ms") or {})}
        print("profiling head …", flush=True)
        head_p = prof(head_wt)
        if subject:
            modules = ku_modules(base_p, head_p)
            print(f"{len(modules)} modules, derived from the profiler on both trees", flush=True)
            problem = subject_problem(modules, subject)
            if problem:
                refuse(f"⛔ a subject-only measurement did not read its subject: {problem}.")
        else:
            modules = gate_population(base_rev, head_rev)
            print(f"{len(modules)} modules: every module file of both trees (D508; `kernel_cost.modules()`'s rule, "
                  f"read from git)", flush=True)
            if shard:
                modules = shard_modules(modules, shard)
                print(f"SHARD {shard} (D548): {len(modules)} of them, by {os.path.basename(KU_SHARD_FILE)}", flush=True)
        if base_from is None:
            new = new_modules(base_wt, modules)
            print("base tree:", flush=True)
            base_ku = ku_of(base_wt, modules, build=shard_build(base_wt, modules) if shard else subject, secs=base_secs)
        else:
            problem, side = reused_base(base_from, kd.git("rev-parse", base_rev), modules, kd.socket.gethostname())
            if problem:
                refuse(f"⛔ ARM 2's base cannot be reused: {problem}.")
            new, base_ku = side["new"], side["ku"]
        print("head tree:", flush=True)
        head_ku = ku_of(head_wt, modules, build=shard_build(head_wt, modules) if shard else subject, secs=head_secs)
        return {"base_rev": kd.git("rev-parse", base_rev),
                "head_rev": kd.git("rev-parse", head_rev),
                "subject": sorted(subject) if subject else None, "ms_units": units,
                "planted": bool(plant), "base_reused": base_from is not None, "box": kd.box_stamp(),
                "machine": kd.socket.gethostname(),
                "base_ku": base_ku, "head_ku": head_ku, "new_modules": new, "shard": shard,
                "base_secs": base_secs, "head_secs": head_secs,
                "base_ms": base_p["modules"], "head_ms": head_p["modules"]}
    finally:
        if keep is None:
            for wt in made:
                subprocess.run(["git", "worktree", "remove", "--force", wt],
                               cwd=ROOT, capture_output=True, text=True)
            shutil.rmtree(tmp, ignore_errors=True)


# ────────────────────────────────────────────────────────────────────────────
# THE VERDICT
# ────────────────────────────────────────────────────────────────────────────
def verdict(data, arm, quiet=False, ceilings=None, scale=None):
    """(rc, findings). `arm` is "a" (Δku only) or "a-prime" (Δku + the ceilings).

    `scale`, when given, multiplies the named modules' per-batch allowances. Its one caller is
    `delta_accept.apply_ku` (D632), which passes k / 1.185 for the units a line at this base accepts;
    scaling the allowance after `effective` scales the floor with it, exactly as `kernel_drift.scale_budgets`.
    The gate path never passes it.

    `ceilings`, when given, REPLACES the registry's ms ceilings for this call. It
    exists for exactly one caller, the measured red-first arm, whose ceilings are
    a per-run CONTROL derived on the box it runs on (see `selftest_measure`, CI-3).
    The real gate never passes it.

    ⭐ THE TWO ARMS ARE ONE CODE PATH WITH ONE SWITCH, AND THAT IS THE POINT. The
    red-first arm has to show a plant that A PASSES and A′ REFUSES; if the two
    were separate implementations, the demonstration would be about the difference
    between two programs rather than about the difference between two DESIGNS."""
    if data.get("subject") and ceilings is None:
        # D506: a reading of a few modules says nothing about the rest, so as a GATE verdict it could only be a
        # pass nobody measured. Only the red-first arm, which passes its per-run ceilings, may judge one.
        refuse(f"⛔ this reading was scoped to {len(data['subject'])} module(s) ({', '.join(data['subject'])}) for the "
               f"red-first arm; it is never a gate verdict about the tree (D506).")
    default, per, _ = kd.read_budgets(kd.BUDGET_FILE)
    floor, reg_ceilings, new_ku = read_registry_full()
    where = "registered here" if ceilings is None else "per-run ceiling"
    ceilings = reg_ceilings if ceilings is None else ceilings
    findings, rows = [], []
    new = set(data.get("new_modules") or [])

    for m in sorted(data["base_ku"]):
        base, head = data["base_ku"][m], data["head_ku"][m]
        d = head - base
        # ⛔⛔ D192 IN A′ (D252). A module the base tree does not have has base ku 0, and
        # `effective(budget, 0, floor)` prices it at THE FLOOR — 10 unfoldings — whatever it
        # is. The ms gate carried exactly this defect until D192 (2026-09-10) and was
        # repaired there; A′ was built three days later and never received the repair, so
        # it could not license ANY step that adds a module. Measured on P2 batch 32:
        # `X86.SoftFloat` +221 against an allowance of 10, with every other module inside.
        # ⇒ A NEW module is judged against an ABSOLUTE registration, `<module> @ku <n>`:
        # the decision to accept what it measured. Unregistered is a FINDING that prints
        # the line it would take — never a pass, and never the floor.
        if m in new:
            reg = new_ku.get(m)
            over = reg is None or head > reg
            rows.append((m, base, head, d, reg, over))
            if reg is None:
                findings.append(f"Δku {m}: a NEW module (absent from the base tree), "
                                f"{head:,} unfoldings, with no `{m} {KU_TAG} <n>` "
                                f"registration. A new module is judged against an "
                                f"absolute registration, never priced at the floor "
                                f"(D252); if its cost is accepted, register "
                                f"`{m} {KU_TAG} {head}`.")
            elif over:
                findings.append(f"Δku {m}: a NEW module at {head:,} unfoldings, over "
                                f"its registration of {reg:,}.")
            continue
        budget = per.get(m, default)
        if budget is None:
            # ⛔ NO THIRD CASE — the ms budget file's own rule, and for the same
            # reason: a declared list's gaps all fall the way its default points.
            print(f"⛔ {m} has neither a registered budget nor a @default in "
                  f"{kd.BUDGET_FILE}.")
            sys.exit(2)
        allow = kd.effective(budget, base, floor) * (scale or {}).get(m, 1.0)
        over = d > allow
        rows.append((m, base, head, d, allow, over))
        if over:
            findings.append(f"Δku {m}: {d:+,} unfoldings against an allowance of "
                            f"{allow:,.0f} ({budget[1]:g}{'%' if budget[0] == 'rel' else ''} "
                            f"of a base of {base:,}, floor {floor:g})")

    if not quiet:
        print(f"\n{'module':22} {'base ku':>10} {'head ku':>10} {'Δku':>10} "
              f"{'allowance':>10}")
        for m, base, head, d, allow, over in rows:
            if m in new:
                print(f"{m:22} {'NEW':>10} {head:>10,} {d:>+10,} "
                      f"{'—' if allow is None else f'{allow:,}':>10}"
                      f"{'   ⛔ UNREGISTERED' if allow is None else '   ⛔ OVER' if over else '   NEW, registered'}")
                continue
            print(f"{m:22} {base:>10,} {head:>10,} {d:>+10,} {allow:>10,.0f}"
                  f"{'   ⛔ OVER' if over else ''}")

    ms_rows = []
    mach = data["machine"]
    if arm == "a" and not quiet:
        # ⭐ A READING, NEVER A VERDICT — printed under ARM A precisely because ARM
        # A does not judge it. This is how a NEW MACHINE's ceilings get written:
        # the numbers below, times three, are the lines to register, and until they
        # are registered A′ REFUSES on this box rather than passing. It is the same
        # mechanism that produced `X86.Program 792 @on runnervmlun5p` in
        # `kernel_ceilings.txt`, and it is here so that the runner is one commit
        # away from A′ instead of waiting on somebody to think of measuring it.
        # ⛔ A gate whose precondition is that someone remembers is switched off by
        # the first person who forgets.
        # [[feedback-a-gate-whose-precondition-is-a-discipline]]
        want = sorted({u for (u, _) in ceilings})
        missing = [u for u in want if (u, mach) not in ceilings]
        print(f"\nREADINGS on {mach} for the modules A′ gates by ms "
              f"(ARM A does not judge these):")
        for u in want:
            got = data["head_ms"].get(u)
            have = ceilings.get((u, mach))
            print(f"  {u:16} head {got if got is None else f'{got:,.0f}'} ms"
                  f"   {where}: {'—' if have is None else f'{have:,.0f} ms'}"
                  f"{'' if have is not None or got is None else f'   ⇒ would register {max(got * 3.0, 50):,.0f}'}")
        if missing:
            print(f"  ⚠️ {len(missing)} of {len(want)} have NO ceiling on this box, so "
                  f"A′ would REFUSE here. Register them from a WORST-of-four reading, "
                  f"not from this single pass.")
    if arm == "a-prime":
        gated = sorted(u for (u, mm) in ceilings if mm == mach)
        if not gated and where == "registered here":
            # ⚖️ CI-3's REAL-GATE HALF (D299): an UNREGISTERED BOX takes its ceilings from
            # the BASE tree, measured on this box in this job. Not circular — the base is
            # the tree WITHOUT the change — and it needs no registry, so a runner hostname
            # drawn per job from a pool can no longer turn A′ into a refusal by lottery.
            derived = base_ceilings(data, ceilings)
            if derived:
                ceilings, where = derived, "per-run ceiling from the BASE tree"
                gated = sorted(u for (u, _) in ceilings)
        if not gated:
            # ⛔ REFUSE, DO NOT PASS. A′ without its complement is ARM A, and ARM A
            # reports a confident zero on exactly the work the complement exists to
            # catch. A green here would be the blindness reading as a measurement.
            print(f"⛔ this box is {mach!r} and A′'s registry names no ms ceiling for "
                  f"it, and the base tree gave no ms reading to derive one from. A′ "
                  f"WITHOUT ITS ms HALF IS ARM A, and ARM A passes literal "
                  f"arithmetic and large no-unfolding terms AT ANY SIZE with an exact "
                  f"zero (D228). Register a ceiling on this box or run --arm a and "
                  f"say so.")
            sys.exit(2)
        if where != "registered here" and not quiet:
            # ⛔ THE LIMIT RIDES WITH THE VERDICT. A base-derived ceiling sees a STEP that
            # multiplies a unit's kernel time by more than 3; it cannot see a cost the base
            # already carries, nor drift that arrives in steps each under 3×. The registry
            # sees those, and only on the boxes it names.
            print(f"⚠️ A′'s ms half on {mach!r} is judged against {where} (base × 3, "
                  f"floor 50): it refuses a single step that triples a unit, and it is "
                  f"BLIND to a cost the base already carries and to drift in steps each "
                  f"under 3×. The registry judges those on the boxes it names.")
        for u in gated:
            ceil = ceilings[(u, mach)]
            got = data["head_ms"].get(u)
            if got is None:
                print(f"⛔ A′ gates {u} on {mach} and the profiler returned no reading "
                      f"for it.")
                sys.exit(2)
            over = got > ceil
            ms_rows.append((u, got, ceil, over))
            if over:
                findings.append(f"ms ceiling {u}: {got:,.0f} ms against an absolute "
                                f"ceiling of {ceil:,.0f} ms on {mach}")
        if not quiet:
            print(f"\n{'module (ms ceiling)':22} {'head ms':>10} {'ceiling':>10} "
                  f"{'of ceiling':>11}")
            for u, got, ceil, over in ms_rows:
                print(f"{u:22} {got:>10,.0f} {ceil:>10,.0f} {100 * got / ceil:>10.0f}%"
                      f"{'   ⛔ OVER' if over else ''}")

    if not quiet:
        print_readings(readings(data, ceilings))
        print(f"\n{data['box']}")
        print(f"arm {arm} · {data['base_rev'][:9]} → {data['head_rev'][:9]}"
              f"{' · PLANTED' if data['planted'] else ''}")
    return (1 if findings else 0), findings


# ⭐⭐ THE ONE LINE A HARVESTER READS, AND WHY IT IS A LINE IN THE LOG (D245). Registering a
# machine's ceilings means reading these numbers off many runner jobs (D244 read sixteen). The
# job's step summary is a PAGE: measured 2026-09-14, the REST jobs object has no summary field
# (23 keys, 0 matching) and the job's check run carries `output.summary: null`. The job's LOG is
# served per job by `GET /repos/{owner}/{repo}/actions/jobs/{id}/logs` as soon as THE JOB ends,
# while the run is still going (HTTP 200, 37,888 bytes, run `in_progress`). ⛔ But `gh run view
# --job ID --log` REFUSES until the whole RUN completes, and `gh api` withholds a body carrying
# terminal escapes unless given `--allow-escape-sequences`. Every runner log carries them.
# ⇒ harvest: `gh api --allow-escape-sequences repos/jyh/x86lean/actions/jobs/<id>/logs`, take
#   the text after this tag (the log prefixes each line with a timestamp), `json.loads` it.
# The tag is printed at LINE START by this tool, so its shape is owned here and not by a `sed`.
READINGS_TAG = "READINGS-JSON "


def base_ceilings(data, reg):
    """{(unit, this box): max(base ms × 3, 50)} for every unit the registry gates by ms on
    ANY box — or {} when any of them has no BASE reading, because a partial set would gate
    some units and silently pass the rest. The rule is the registry's own (`max(got × 3,
    50)`, as `selftest_measure` and ARM A's readings print it), read off the BASE tree."""
    mach = data["machine"]
    units = sorted({u for (u, _) in reg})
    base = data.get("base_ms") or {}
    if not units or any(base.get(u) is None for u in units):
        return {}
    return {(u, mach): max(base[u] * 3.0, 50) for u in units}


def judged_ceilings(data, reg):
    """The ceilings A′ actually judges this box against: the registry's where it names the
    box, else the base-derived ones. The summary reads this so it prints the number the
    verdict used, never an empty registry column beside a verdict that had one."""
    mach = data["machine"]
    if any(m == mach for (_, m) in reg):
        return reg
    return base_ceilings(data, reg) or reg


def readings(data, ceilings):
    """The ms reading of every unit A′'s registry gates by ms, on ANY machine, with THIS
    machine's ceiling beside it — the same record under BOTH arms.

    ⛔ A ROW PER UNIT, EVEN WITH NOTHING IN IT. A unit the profiler did not read, or one
    with no ceiling on this machine, is a row of `None`s and never an omission, because an
    omitted row reads as "nothing to report" [[feedback-unobserved-regions-report-agreement]].
    The unit list comes from the registry, not from what was read."""
    mach = data["machine"]
    return {"machine": mach, "base_rev": data["base_rev"], "head_rev": data["head_rev"],
            "planted": bool(data["planted"]),
            "modules": {u: {"head_ms": data["head_ms"].get(u),
                            "ceiling_ms": ceilings.get((u, mach))}
                        for u in sorted({u for (u, _) in ceilings})}}


def print_readings(r):
    print(READINGS_TAG + json.dumps(r, sort_keys=True))


def summary_md(r, arm, rc, findings):
    """The job's step summary, rendered from `readings` — for a person at the run page."""
    word = "CLEAN" if rc == 0 else f"FAILED, {len(findings)} finding(s)"
    out = [f"## ku-delta · ARM {'A′' if arm == 'a-prime' else 'A'} · {r['machine']} — {word}",
           "",
           f"`{r['base_rev'][:9]}` → `{r['head_rev'][:9]}`"
           f"{' · PLANTED' if r['planted'] else ''}. ARM A judges Δku only; A′ also judges the "
           f"head's ms against the ceiling registered for this machine name, or, on a box the "
           f"registry does not name, base ms × 3 from this job (D299). D243: one machine "
           f"name is several VM classes, so a reading well under the others is a fast draw, "
           f"not a cheaper tree.",
           "",
           "| module | head ms | ceiling here | of ceiling |",
           "|---|---:|---:|---:|"]
    for u, v in r["modules"].items():
        got, ceil = v["head_ms"], v["ceiling_ms"]
        pct = f"{100 * got / ceil:.0f}%" if got is not None and ceil else "—"
        out.append(f"| {u} | {'—' if got is None else f'{got:,.0f}'} | "
                   f"{'—' if ceil is None else f'{ceil:,.0f}'} | {pct} |")
    out += [""] + [f"- ⛔ {f}" for f in findings]
    out.append(f"\nThe same record, machine-readable, is the `{READINGS_TAG.strip()}` line in "
               f"this job's log (see `READINGS_TAG` in `scripts/ku_delta.py` for how to read it "
               f"while the run is still going).")
    return "\n".join(out) + "\n"


def report(rc, findings, arm):
    if rc == 0:
        print(f"ku-delta gate ({arm}): CLEAN")
    else:
        print(f"ku-delta gate ({arm}): FAILED — {len(findings)} finding(s)")
        for f in findings:
            print(f"  ⛔ {f}")
    return rc


# ────────────────────────────────────────────────────────────────────────────
# THE SELFTEST
# ────────────────────────────────────────────────────────────────────────────
def _fixture(tmp, body):
    p = os.path.join(tmp, "budget.txt")
    with open(p, "w", encoding="utf-8") as fh:
        fh.write(body)
    return p


def selftest():
    """Pure arms over fixtures. ⛔ Every arm was driven RED against the code before
    the code was written to satisfy it; the mutations are named beside each."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    arms, red = 0, []

    def check(name, cond):
        nonlocal arms
        arms += 1
        if not cond:
            red.append(name)

    tmp = tempfile.mkdtemp(prefix="x86lean-kudelta-selftest-")
    try:
        # ── the registry parser ────────────────────────────────────────────
        # red-first: with the machine split removed, the unit reads
        # "X86.Basic @ms @on yukon.lan" and no ceiling is ever found.
        floor, ceil = read_registry(_fixture(tmp, "@floor 10\nX86.Basic @ms @on box1 267\n"))
        check("floor is read", floor == 10)
        check("ceiling keyed by (unit, machine)", ceil == {("X86.Basic", "box1"): 267.0})

        # ⛔⛔ AN ORDERLY REFUSAL, NOT MERELY A NON-ZERO EXIT — AND THIS WAS FOUND BY
        # THE MUTATION MATRIX, NOT BY REVIEW. This predicate was `returncode != 0`,
        # and THREE arms below (@floor absent, a wrong unit shape, a machine-less
        # ceiling) then PASSED with the very refusal they name DELETED: with the
        # check gone the parser ran on to a `TypeError` — formatting `None` as a
        # number — and CRASHED, which is also non-zero.
        # ⇒ 🔑 A TWO-VALUED CLASSIFIER OVER A THREE-VALUED WORLD (pass · refuse ·
        # crash) SCORES THE UNSEEN STATE AS WHICHEVER VALUE IS THE RESIDUAL, and
        # here the residual was "refused" — the flattering one.
        # [[feedback-a-classifiers-value-set-is-a-claim]]
        # So: rc must be exactly 2 (this gate's documented REFUSED code, never 1
        # which is a verdict and never 3 which this gate does not have), and the
        # refusal must NAME its cause — the repository's own law that a gate which
        # refuses must say what it saw (D94).
        def refuses(body, needle):
            r = subprocess.run([sys.executable, __file__, "--check-registry"],
                               cwd=ROOT, capture_output=True, text=True,
                               env={**os.environ, "X86LEAN_KU_BUDGET": _fixture(tmp, body)})
            return r.returncode == 2 and needle in (r.stdout + r.stderr)

        # ⛔ EACH OF THESE IS A HOLE A GATE FAILS THROUGH SILENTLY IF IT IS NOT
        # REFUSED, so each is a separate arm rather than one "bad input" arm.
        check("no @floor is refused",
              refuses("X86.Basic @ms @on box1 267\n", "no @floor"))
        check("a machine-less ceiling is refused",
              refuses("@floor 10\nX86.Basic @ms 267\n", "carries no"))
        # ⛔ THE VALUE IS 300%, NOT 30%, AND THE DIFFERENCE IS THE WHOLE ARM. With
        # `30%` this arm PASSED WITH THE REFUSAL IT NAMES DELETED — the mutation
        # applied, and the cross-registry check caught the fixture instead, because
        # 30 parses as 30 ms and 30 < the reading registry's 163. An arm satisfied
        # by a NEIGHBOURING check is not an arm. At 300 the cross-check is content
        # (300 > 163) and only the refusal under test can red it.
        # [[feedback-two-defects-that-cancel]]
        check("a relative ceiling is refused",
              refuses("@floor 10\nX86.Basic @ms @on box1 300%\n", "ABSOLUTE milliseconds"))
        check("a @default is refused",
              refuses("@floor 10\n@default 10%\nX86.Basic @ms @on box1 267\n",
                      "must not carry @default"))
        # ⛔ THE FIXTURE CARRIES A MACHINE, AND THAT IS THE ARM. With `X86.Basic 267`
        # this arm passed with the shape refusal deleted, because the MACHINE check
        # one line down caught it instead — a neighbouring check lending its red.
        # `@xx` has a machine, so only the shape refusal can red it.
        check("an unrecognised unit shape is refused",
              refuses("@floor 10\nX86.Basic @xx @on box1 267\n", "unrecognised line"))
        check("a `@ku` registration is read as a whole number of unfoldings",
              read_registry_full(_fixture(tmp, "@floor 10\nX86.New @ku 221\n"))[2]
              == {"X86.New": 221})
        check("a `@ku` registration with a machine is refused",
              refuses("@floor 10\nX86.New @ku @on box1 221\n", "carries no"))
        check("a relative `@ku` registration is refused",
              refuses("@floor 10\nX86.New @ku 22%\n", "never a percentage"))
        check("a duplicate (unit, machine) is refused",
              refuses("@floor 10\nX86.Basic @ms @on box1 267\nX86.Basic @ms @on box1 300\n",
                      "DUPLICATE"))

        # ── the module population ──────────────────────────────────────────
        # red-first: with the union replaced by the base tree's list alone, the
        # "a module only the head has" arm reds — which is the change that would
        # make "add a module" the one change this gate cannot judge.
        base_p = {"modules": {"X86.Basic": 83.3, "X86.Syntax": 271.0, "X86.Theorems": 970.0}}
        head_p = {"modules": {"X86.Basic": 83.3, "X86.Syntax": 271.0, "X86.Theorems": 970.0,
                              "X86.Brand.New": 4.0}}
        mods = ku_modules(base_p, head_p)
        check("every ku-gated unit is a bare module", all("@" not in m for m in mods))
        check("a module only the HEAD tree has is in the population",
              "X86.Brand.New" in mods)
        check("the population is the UNION and nothing else",
              set(mods) == set(base_p["modules"]) | set(head_p["modules"]))
        # ⛔ AND THE ARM THAT WOULD HAVE CAUGHT THE FIRST DRAFT'S DEFECT: the
        # population must NOT be the ms budget file's rows. `X86.Program` and
        # `Tests.Program` are registered in `kernel_ceilings.txt` and absent from
        # `kernel_delta_budget.txt`, so a budget-file population omits them.
        _, ms_rows, _ = kd.read_budgets(kd.BUDGET_FILE)
        omitted = {"X86.Program", "Tests.Program"}
        check("the ms budget file really does omit those two (the arm's premise)",
              not (omitted & set(ms_rows)))
        check("and a profiler population still gates them",
              omitted <= set(ku_modules({"modules": {m: 1.0 for m in omitted}})))

        # ── the verdict, on synthetic readings ─────────────────────────────
        # ⭐ THE DISCRIMINATOR ARM THE HELM ASKED FOR, IN ITS PURE FORM: one set of
        # readings, two arms, two verdicts. Δku is 0 (the plant is ku-blind) and the
        # head's ms is over the ceiling. Red-first: with the `arm` switch ignored,
        # both arms return the same rc and this arm and the next cannot both pass.
        reg = _fixture(tmp, "@floor 10\nX86.Basic @ms @on selftestbox 267\n")
        blind = {"base_rev": "a" * 40, "head_rev": "b" * 40, "planted": True,
                 "box": "fixture", "machine": "selftestbox",
                 "base_ku": {"X86.Basic": 15856}, "head_ku": {"X86.Basic": 15856},
                 "head_ms": {"X86.Basic": 474.0}}
        saved, globals()["BUDGET_FILE"] = BUDGET_FILE, reg
        try:
            rc_a, f_a = verdict(blind, "a", quiet=True)
            rc_ap, f_ap = verdict(blind, "a-prime", quiet=True)
            check("ARM A PASSES the ku-blind plant", rc_a == 0 and not f_a)
            check("ARM A′ REFUSES the ku-blind plant", rc_ap == 1 and len(f_ap) == 1)
            check("and it refuses it for the ms ceiling, not for ku",
                  rc_ap == 1 and f_ap[0].startswith("ms ceiling"))

            # ── CI-3's real-gate half (D299): an UNREGISTERED box derives from the BASE ──
            # red backwards: with the old `if not gated: sys.exit(2)` restored, the first two
            # arms read "SystemExit 2" — the lottery refusal on master since #50.
            def ap(d):
                try:
                    return verdict(d, "a-prime", quiet=True)
                except SystemExit as e:
                    return (f"SystemExit {e.code}", [])
            loose = dict(blind, machine="runnerpoolbox", base_ms={"X86.Basic": 80.0})
            rc_u, f_u = ap(loose)
            check("an unregistered box REFUSES a step that triples a unit, against base × 3",
                  rc_u == 1 and len(f_u) == 1 and f_u[0].startswith("ms ceiling X86.Basic")
                  and "240 ms" in f_u[0])
            rc_c, f_c = ap(dict(loose, head_ms={"X86.Basic": 200.0}))
            check("and PASSES a step under base × 3 there, instead of refusing by lottery",
                  rc_c == 0 and not f_c)
            check("no BASE reading on an unregistered box is still a REFUSAL, never a pass",
                  ap(dict(blind, machine="runnerpoolbox"))[0] == "SystemExit 2")
            rc_r, _ = ap(dict(blind, base_ms={"X86.Basic": 400.0}))
            check("a box the registry NAMES is judged by the registry, not by its base",
                  rc_r == 1)
            check("the summary prints the ceiling the verdict USED on an unregistered box",
                  judged_ceilings(loose, read_registry()[1])
                  == {("X86.Basic", "runnerpoolbox"): 240.0})

            # the mirror: a ku-VISIBLE regression must be caught by BOTH arms, or the
            # ku half is decorative. Δku +64,240 is D229 §2's N=512 constructor plant.
            seen = dict(blind, base_ku={"X86.Syntax": 23918},
                        head_ku={"X86.Syntax": 88158}, head_ms={"X86.Basic": 80.0})
            rc_a2, f_a2 = verdict(seen, "a", quiet=True)
            check("ARM A catches a ku-VISIBLE regression", rc_a2 == 1 and
                  f_a2[0].startswith("Δku"))

            # a clean pair passes both arms — the control, without which every arm
            # above is satisfied by a gate that refuses everything.
            ok = dict(blind, head_ms={"X86.Basic": 80.0})
            check("a clean pair passes ARM A", verdict(ok, "a", quiet=True)[0] == 0)
            check("a clean pair passes ARM A′", verdict(ok, "a-prime", quiet=True)[0] == 0)

            # ── D506: a reading scoped to the red-first's subject is never a gate verdict ──
            # red backwards: with the guard at the top of `verdict` removed, the first arm reads (0, []), CLEAN.
            import contextlib
            import io

            def judged(d, arm, **kw):
                with contextlib.redirect_stdout(io.StringIO()):
                    try:
                        return verdict(d, arm, quiet=True, **kw)
                    except SystemExit as e:
                        return f"SystemExit {e.code}"
            scoped = dict(ok, subject=["X86.Basic"])
            run_ceil = {("X86.Basic", "selftestbox"): 267.0}
            check("D506 CONTROL: the clean reading, unscoped, is CLEAN as a gate under both arms",
                  judged(ok, "a") == (0, []) and judged(ok, "a-prime") == (0, []))
            check("D506: the same reading scoped to a subject REFUSES as a gate (rc 2) under both arms, never CLEAN",
                  judged(scoped, "a") == "SystemExit 2" and judged(scoped, "a-prime") == "SystemExit 2")
            check("D506: the red-first's own call (per-run ceilings) judges a scoped reading: clean CLEAN, plant FAILED",
                  judged(scoped, "a-prime", ceilings=run_ceil) == (0, [])
                  and judged(dict(blind, subject=["X86.Basic"]), "a-prime", ceilings=run_ceil)[0] == 1)

            # ⛔ AND THE ONE THAT MATTERS MOST: A′ on a box with no registered ceiling
            # must REFUSE, not pass. A pass there is ARM A wearing A′'s name.
            r = subprocess.run([sys.executable, "-c",
                                "import sys; sys.path.insert(0, %r); import ku_delta as k; "
                                "k.BUDGET_FILE = %r; "
                                "k.verdict(%r, 'a-prime', quiet=True)"
                                % (HERE, reg, dict(ok, machine="some-other-box"))],
                               cwd=ROOT, capture_output=True, text=True)
            check("A′ on a box with no ceiling REFUSES rather than passing",
                  r.returncode == 2 and "ARM A" in r.stdout)

            # ── D192 IN A′ (D252): a module the base tree does not have ───────────
            # ⭐ THE CONTROL FIRST, AND IT IS THE DEFECT: without `new_modules` the
            # module is priced at the floor, as P2 batch 32 measured (+221 against 10).
            # It stays that way on purpose for a blob that does not record which modules
            # are new — a verdict must not infer "new" from a zero.
            newmod = dict(ok, base_ku={"X86.Basic": 15856, "X86.New": 0},
                          head_ku={"X86.Basic": 15856, "X86.New": 221})
            rc0, f0 = verdict(newmod, "a-prime", quiet=True)
            check("CONTROL — a zero-base module NOT recorded as new is floor-priced "
                  "(the pre-D252 behaviour, kept for blobs that do not say)",
                  rc0 == 1 and any("allowance of 10" in f for f in f0))
            marked = dict(newmod, new_modules=["X86.New"])
            rc1, f1 = verdict(marked, "a-prime", quiet=True)
            check("a NEW module with no `@ku` registration FAILS and prints the line "
                  "it would take", rc1 == 1 and any("register `X86.New @ku 221`" in f
                                                    for f in f1))
            check("...and it is NOT priced at the floor",
                  not any("allowance of 10" in f for f in f1))
            globals()["BUDGET_FILE"] = _fixture(
                tmp, "@floor 10\nX86.Basic @ms @on selftestbox 267\nX86.New @ku 221\n")
            check("a NEW module AT its registration is CLEAN",
                  verdict(marked, "a-prime", quiet=True) == (0, []))
            rc2, f2 = verdict(dict(marked, head_ku={"X86.Basic": 15856, "X86.New": 222}),
                              "a-prime", quiet=True)
            check("a NEW module ONE unfolding over its registration FAILS",
                  rc2 == 1 and any("over its registration of 221" in f for f in f2))
            rc3, _ = verdict(dict(newmod, head_ku={"X86.Basic": 15856, "X86.New": 221}),
                             "a-prime", quiet=True)
            check("a registration does NOT rescue a zero-base module the measurement did "
                  "not record as new — only `new_modules` opens the registration path",
                  rc3 == 1)
            globals()["BUDGET_FILE"] = reg
            with tempfile.TemporaryDirectory(prefix="x86lean-newmod-") as wt:
                os.makedirs(os.path.join(wt, "X86"))
                open(os.path.join(wt, "X86", "Basic.lean"), "w", encoding="utf-8").close()
                check("the measurement records a module as new iff the base tree has no "
                      "file for it", new_modules(wt, ["X86.Basic", "X86.New"]) == ["X86.New"])

            # ── the readings, which BOTH arms must publish ─────────────────
            # ⛔⛔ D245: UNDER D244's FLIP TO --arm a-prime THE CI SUMMARY CARRIED NO READINGS
            # AT ALL. The step `sed`-extracted a `READINGS on` block that only ARM A prints,
            # so the moment the job changed arm the extraction matched nothing, and it
            # matched nothing SILENTLY, under a header saying "the readings below". So the
            # block is built HERE, by the tool that owns its shape, and these arms read
            # it in BOTH arms. Red-first: against stubs returning {} and "", all red.
            reg2 = _fixture(tmp, "@floor 10\nX86.Basic @ms @on selftestbox 267\n"
                                 "X86.Syntax @ms @on selftestbox 900\n"
                                 "X86.Theorems @ms @on otherbox 5000\n")
            globals()["BUDGET_FILE"] = reg2
            _, ceil2 = read_registry(reg2)
            rd = readings(blind, ceil2)
            mods = rd.get("modules", {})
            check("readings name every unit the registry gates by ms, on ANY machine",
                  sorted(mods) == ["X86.Basic", "X86.Syntax", "X86.Theorems"])
            check("a reading carries this machine's ceiling beside it",
                  mods.get("X86.Basic") == {"head_ms": 474.0, "ceiling_ms": 267.0})
            # the two ABSENCES are the arms: an omitted row reads as "nothing to report".
            check("a gated unit the profiler did not read is a row with no reading, not a gap",
                  mods.get("X86.Syntax") == {"head_ms": None, "ceiling_ms": 900.0})
            check("a unit ceilinged only on ANOTHER machine is a row with no ceiling here",
                  mods.get("X86.Theorems") == {"head_ms": None, "ceiling_ms": None})
            check("readings carry the machine, the revisions and the plant flag",
                  (rd.get("machine"), rd.get("base_rev"), rd.get("head_rev"), rd.get("planted"))
                  == ("selftestbox", "a" * 40, "b" * 40, True))

            import contextlib
            import io
            for arm in ("a", "a-prime"):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    verdict(dict(blind, head_ms={"X86.Basic": 474.0, "X86.Syntax": 12.0}),
                            arm, quiet=False)
                tagged = [l for l in buf.getvalue().splitlines() if l.startswith(READINGS_TAG)]
                check(f"ARM {arm} prints exactly ONE {READINGS_TAG.strip()} line at line start",
                      len(tagged) == 1)
                try:
                    got = json.loads(tagged[0][len(READINGS_TAG):]) if len(tagged) == 1 else None
                except ValueError:
                    got = None
                check(f"ARM {arm}'s {READINGS_TAG.strip()} line round-trips to the readings",
                      got == readings(dict(blind, head_ms={"X86.Basic": 474.0,
                                                           "X86.Syntax": 12.0}), ceil2))

            md_fail = summary_md(rd, "a-prime", 1, ["ms ceiling X86.Basic: 474 ms"])
            md_ok = summary_md(readings(dict(blind, head_ms={"X86.Basic": 80.0}), ceil2),
                               "a-prime", 0, [])
            check("the summary has a row per gated unit",
                  all(f"| {u} |" in md_fail for u in ("X86.Basic", "X86.Syntax", "X86.Theorems")))
            check("the summary prints the reading and the ceiling it was judged against",
                  "| X86.Basic | 474 | 267 | 178% |" in md_fail)
            check("the summary says which rows had no reading or no ceiling here",
                  "| X86.Syntax | — | 900 | — |" in md_fail
                  and "| X86.Theorems | — | — | — |" in md_fail)
            check("the summary names the verdict and every finding",
                  "FAILED" in md_fail and "ms ceiling X86.Basic: 474 ms" in md_fail
                  and "CLEAN" in md_ok and "FAILED" not in md_ok)
        finally:
            globals()["BUDGET_FILE"] = saved

        # ── the cross-registry check ───────────────────────────────────────
        # red-first: with the comparison reversed, the shipped registry reds.
        check("the shipped registry cross-checks CLEAN", check_registry(quiet=True) == 0)
        # D782: a red run begins with its first finding, and the table stands below it
        import contextlib
        import io
        said, real = io.StringIO(), (read_registry, kd.read_ceilings)
        try:
            globals()["read_registry"], kd.read_ceilings = (lambda: (10, {("M.a", "box"): 1, ("M.b", "box"): 9})), (lambda: {("M.a", "box"): 5, ("M.b", "box"): 5})
            with contextlib.redirect_stdout(said):
                rc = check_registry()
        finally:
            globals()["read_registry"], kd.read_ceilings = real
        said = portable.printed(said.getvalue())
        check("D782: a red registry says first which file and which unit, and its table stands below",
              rc == 1 and said[0].startswith(f"FAIL {os.path.relpath(BUDGET_FILE, ROOT)}: M.a on box: ") and len(said) == 5 and said[1].startswith("A′ registry"))

        # ── ARM 2's base reused from ARM 1 (2026-12-06) ────────────────────
        # red-first: each guard in `reused_base` removed in turn reds exactly its arm below.
        rev = "c" * 40
        ctl = {"head_rev": rev, "planted": False, "machine": "boxA", "new_modules": [],
               "head_ku": {"X86.Basic": 15856, "X86.Syntax": 86993}, "head_ms": {"X86.Basic": 190.0, "X86.Syntax": 4080.0}}
        mods = ["X86.Basic", "X86.Syntax"]
        prob, side = reused_base(ctl, rev, mods, "boxA")
        check("CONTROL — ARM 1's unplanted reading of the same revision, box and modules IS ARM 2's base, exactly",
              prob is None and side["ku"] == ctl["head_ku"] and side["ms"] == ctl["head_ms"] and side["new"] == [])
        check("…and it is a COPY: a later write to the base side cannot reach back into ARM 1's reading",
              prob is None and side["ku"] is not ctl["head_ku"] and side["ms"] is not ctl["head_ms"])
        prob, _ = reused_base(dict(ctl, planted=True), rev, mods, "boxA")
        check("RED — a PLANTED reading is never a base", prob is not None and "PLANTED" in prob)
        prob, _ = reused_base(ctl, "d" * 40, mods, "boxA")
        check("RED — a reading of ANOTHER revision is never this base", prob is not None and "another revision" in prob)
        prob, _ = reused_base(ctl, rev, mods, "boxB")
        check("RED — a reading from ANOTHER box is never this base", prob is not None and "another box" in prob)
        prob, _ = reused_base(ctl, rev, mods + ["X86.New"], "boxA")
        check("RED — a module set that differs is never this base (it names the difference)",
              prob is not None and "X86.New" in prob)
        # LIMIT: read from the source, not driven (a real ARM 2 is a full measurement of two trees).
        import inspect
        src_sm = inspect.getsource(selftest_measure)
        check("ARM 2 of `--selftest-measure` passes ARM 1's reading as its base",
              "plant=plant_ku_blind(), base_from=ctl, subject=subject)" in src_sm)

        # ── D506: both arms of `--selftest-measure` read the SUBJECT, which is derived ──
        # red backwards: drop `| {PLANT_MODULE}` from `redfirst_subject` and the first arm reds; drop either
        # `subject=subject` from `selftest_measure` and the last one does. (LIMIT: that one reads the source.)
        check("D506: the subject is A′'s ms units on ANY machine plus the planted module",
              redfirst_subject({("X86.Syntax", "boxA"): 1.0, ("X86.Theorems", "boxB"): 2.0})
              == ["X86.Basic", "X86.Syntax", "X86.Theorems"])
        import kernel_cost as kc
        here = os.getcwd()
        os.chdir(ROOT)   # `kernel_cost.modules()` globs the current directory
        try:
            tree = kc.modules()
            check("D506: every module of the shipped subject is a module file of this tree (a rename reds HERE, "
                  "not after a build in CI)",
                  all(m.replace(".", "/") + ".lean" in tree for m in redfirst_subject()))

            def scope_refuses(argv, needle, shard=None):
                try:
                    kc.only_scope(argv, [], shard)
                    return False
                except ValueError as e:
                    return needle in str(e)
            check("D506 CONTROL: no --only-files is no scope (the whole tree, as before)",
                  kc.only_scope(["--emit-json"], ["Tests.Coverage"], None) is None)
            check("D506: --only-files gives the files, builds only their modules, keeps only their declarations",
                  kc.only_scope(["--emit-json", kc.ONLY_FLAG, "X86/Syntax.lean,X86/Basic.lean"],
                                ["Tests.Coverage", "X86.Syntax"], None)
                  == (["X86/Syntax.lean", "X86/Basic.lean"], ["X86.Basic", "X86.Syntax"], ["X86.Syntax"]))
            check("D506: --only-files with no value is refused (it would read the whole tree)",
                  scope_refuses(["--emit-json", kc.ONLY_FLAG], "takes module files"))
            check("D506: --only-files beside --shard is refused",
                  scope_refuses(["--emit-json", kc.ONLY_FLAG, "X86/Basic.lean"], "does not combine", shard="1/2"))
            check("D506: an empty --only-files is refused",
                  scope_refuses(["--emit-json", kc.ONLY_FLAG, " , "], "no file"))
            check("D506: a file the tree does not list is refused, by name",
                  scope_refuses(["--emit-json", kc.ONLY_FLAG, "X86/Basic.lean,X86/Nope.lean"], "X86/Nope.lean"))
        finally:
            os.chdir(here)
        check("D506: a profile that read exactly the subject has no problem",
              subject_problem(["X86.Syntax", "X86.Basic"], ["X86.Basic", "X86.Syntax"]) is None)
        p1 = subject_problem(["X86.Basic"], ["X86.Basic", "X86.Syntax"])
        check("D506: a subject module the profiler did not read is named",
              p1 is not None and "missing ['X86.Syntax']" in p1)
        p2 = subject_problem(["X86.Basic", "Tests.Coverage"], ["X86.Basic"])
        check("D506: a module read outside the scope is named",
              p2 is not None and "outside the scope ['Tests.Coverage']" in p2)
        check("D506: ARM 1 of `--selftest-measure` reads the subject too",
              "ctl = measure(head, head, keep=None, plant=None, subject=subject)" in src_sm
              and "subject = redfirst_subject()" in src_sm)

        # ── D508: the gate profiles A′'s units only; its population is every module file of both trees ──
        # red backwards: drop the existence filter in `ms_unit_files` and the second arm reds; take the gate's
        # population from the profiles again and the last arm reds; return the profiled units and the fourth does.
        with tempfile.TemporaryDirectory(prefix="x86lean-d508-") as wt:
            os.makedirs(os.path.join(wt, "X86"))
            open(os.path.join(wt, "X86", "Basic.lean"), "w", encoding="utf-8").close()
            open(os.path.join(wt, "X86", "Syntax.lean"), "w", encoding="utf-8").close()
            check("D508 CONTROL: every unit the tree has is profiled, as a file",
                  ms_unit_files(wt, ["X86.Basic", "X86.Syntax"]) == ["X86/Basic.lean", "X86/Syntax.lean"])
            check("D508: a unit the tree does NOT have (added and registered by the change) is not profiled there",
                  ms_unit_files(wt, ["X86.Basic", "X86.New", "X86.Syntax"]) == ["X86/Basic.lean", "X86/Syntax.lean"])
        check("D508: the gate's ms units are the registry's units on any machine",
              ms_units() == sorted({u for (u, _) in read_registry()[1]}) and len(ms_units()) >= 1)
        here = os.getcwd()
        os.chdir(ROOT)
        try:
            tree = sorted(kc.mod_name(f) for f in kc.modules())
            with contextlib.redirect_stdout(io.StringIO()):
                pop = gate_population("HEAD", "HEAD")
        except SystemExit:
            pop = None   # no git here (or no module): the arm below reds rather than the selftest dying
        finally:
            os.chdir(here)
        # LIMIT: HEAD's tree against the working tree's glob, so a checkout with an uncommitted new module differs.
        check(f"D508: the gate's population is every module file of the tree ({len(tree)}), not the {len(ms_units())} "
              f"profiled unit(s)", pop == tree and len(pop) > len(ms_units()))
        src_m = inspect.getsource(measure)
        check("D508: the gate's population comes from `gate_population`, never from the units' profiles",
              "modules = gate_population(base_rev, head_rev)" in src_m
              and "files = ms_unit_files(wt, units)" in src_m)

        # ── D614: a shard compiles what its modules import, and not the tree. Each arm's mutant is named in D614 §5.
        here = os.getcwd()
        os.chdir(ROOT)
        try:
            _n, _ex = kc.read_shard_plan(KU_SHARD_FILE)
            tree = [kc.mod_name(f) for f in kc.modules()]
            parts = [[m for m in tree if kc.shard_of(m, _n, _ex) == i] for i in range(1, _n + 1)]
            tg = [shard_build(ROOT, p) for p in parts]
        finally:
            os.chdir(here)
        check("D614: no ku shard builds the import-only root `Tests`, which is the whole tree",
              all("Tests" not in t for t in tg) and any("Tests" in p for p in parts))
        check("D614: every ku shard builds fewer modules than the tree holds, and each target is a module some file of the shard imports",
              all(0 < len(t) < len(tree) / 2 for t in tg))
        fxd = os.path.join(tmp, "d614")
        os.makedirs(os.path.join(fxd, "X86"))
        for nm, body in (("X86/A.lean", "def a := 1\n"), ("X86/B.lean", "import X86.A\nimport Lean\n/- not one:\nimport X86.D\n-/\ndef b := a\n"),
                         ("X86/C.lean", "import X86.B\ndef c := b\n"), ("X86/D.lean", "def d := 4\n"), ("X86.lean", "import X86.A\nimport X86.B\nimport X86.C\n")):
            with open(os.path.join(fxd, nm), "w", encoding="utf-8") as fh:
                fh.write(body)
        check("D614: the targets are the repository's modules that the shard's files import: not the files, a library, a comment, or a root's imports",
              shard_build(fxd, ["X86.B", "X86.C", "X86", "X86.New"]) == ["X86.A", "X86.B"])
        seen, real = [], dc.measure
        dc.measure = lambda wt, m, build=None: (seen.append((m, build)), ({"ku": {"x": 7}, "orphans": {"orphan_kernel_unfoldings": 0}}, None))[1]
        try:
            with contextlib.redirect_stdout(io.StringIO()) as said:
                got = ku_of(fxd, ["X86", "X86.A", "X86.C"], build=["X86.B"])
                whole = ku_of(fxd, ["X86"])
        finally:
            dc.measure = real
        check("D614: under a scoped build an import-only root is 0 from its source and says so; every other module is read with that build",
              got == {"X86": 0, "X86.A": 7, "X86.C": 7} and seen[:2] == [("X86.A", ["X86.B"]), ("X86.C", ["X86.B"])]
              and "import-only: from its source" in said.getvalue())
        check("D614 CONTROL: with no scoped build the root is read, as before", whole == {"X86": 7} and seen[2:] == [("X86", None)])
        ran, lr_real = [], dc.lean_route.run
        class _R:
            returncode, stdout, stderr = 1, "", "stub"
        dc.lean_route.run = lambda what, args, **kw: (ran.append((what, list(args))), _R())[1]
        try:
            for b in ((), ("X86.A",)):
                try:
                    dc.measure(fxd, "X86.A", build=b)
                except SystemExit:
                    pass
        finally:
            dc.lean_route.run = lr_real
        check("D614: an empty build runs no `lake build` (which with no target is the whole tree); a named one runs, and its failure refuses before the read",
              [w for w, _ in ran] == ["lean", "build"] and ran[1] == ("build", ["X86.A"]))
        check("D614: both sides of a shard's measurement take their own tree's build",
              "build=shard_build(base_wt, modules) if shard else subject" in src_m
              and "build=shard_build(head_wt, modules) if shard else subject" in src_m)

        # ── D548 (row 255): the null-pair SKIP, the shards and their merge. Driven red BACKWARDS (the code landed in
        # the same commit): each mutant named in D548 §5 was applied to this file and the arms it names went red.
        import lean_route as _lr
        from contextlib import redirect_stdout as _rs
        from io import StringIO as _SIO
        _rel = lambda f: os.path.relpath(os.path.abspath(f), ROOT).replace(os.sep, "/")
        own = {_rel(__file__), _rel(dc.__file__), _rel(os.path.join(ROOT, "scripts", "ku_delta_budget.txt")),
               _rel(KU_SHARD_FILE), _rel(_lr.__file__)}
        check(f"D548: KU_METHOD_PATHS is exactly the files carrying Δku's reading, allowance, plan and route "
              f"{sorted(own)}", own == set(KU_METHOD_PATHS))
        fx = os.path.join(tmp, "nullpair")
        os.makedirs(fx)

        def fgit(*a):
            return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "core.hooksPath=/dev/null",
                                   "-c", "commit.gpgsign=false", *a], cwd=fx, capture_output=True, text=True)

        def fwrite(edits):
            for pth, body in edits.items():
                os.makedirs(os.path.dirname(os.path.join(fx, pth)) or fx, exist_ok=True)
                with open(os.path.join(fx, pth), "w", encoding="utf-8") as fh:
                    fh.write(body)
        fgit("init", "-q")
        fwrite({"X86/A.lean": "def a := 1\n", "docs/n.md": "n\n", "scripts/other.py": "x = 1\n",
                "lean-toolchain": "v\n", **{pth: "p\n" for pth in KU_METHOD_PATHS}})
        fgit("add", "-A")
        fgit("commit", "-qm", "base")
        base0 = fgit("rev-parse", "HEAD").stdout.strip()

        def decide(edits):
            fgit("checkout", "-q", "--detach", base0)
            fwrite(edits)
            fgit("add", "-A")
            fgit("commit", "-qm", "x", "--allow-empty")
            with _rs(_SIO()):
                why = ku_null_pair_reason(base0, fgit("rev-parse", "HEAD").stdout.strip(), cwd=fx)
            return "SKIP" if why is not None else "MEASURE"
        cases = [("a docs-only range SKIPs", {"docs/n.md": "m\n"}, "SKIP"),
                 ("an exempt script SKIPs (kernel_drift's `scripts/` rule)", {"scripts/other.py": "x = 2\n"}, "SKIP"),
                 ("identical trees SKIP", {}, "SKIP"),
                 ("a `.lean` MEASURES", {"X86/A.lean": "def a := 2\n"}, "MEASURE"),
                 ("the toolchain MEASURES", {"lean-toolchain": "w\n"}, "MEASURE"),
                 ("an UNCLASSIFIED path MEASURES (the inverted default)", {"weird.cfg": "w\n"}, "MEASURE"),
                 ("⛔ a docs edit BESIDE this gate's file MEASURES", {"docs/n.md": "o\n", "scripts/ku_delta.py": "r\n"},
                  "MEASURE")]
        cases += [(f"⛔ this gate's own {pth} MEASURES (`scripts/` alone would skip it)", {pth: "q\n"}, "MEASURE")
                  for pth in KU_METHOD_PATHS]
        for name, edits, want in cases:
            check(f"D548 null pair: {name}", decide(edits) == want)

        def code_of(fn):
            try:
                with _rs(_SIO()):
                    fn()
            except SystemExit as e:
                return e.code
            return None
        here = os.getcwd()
        os.chdir(ROOT)
        try:
            with _rs(_SIO()):
                popu = gate_population("HEAD", "HEAD")
            n_plan = kc.read_shard_plan(KU_SHARD_FILE)[0]
            parts = [shard_modules(popu, f"{i}/{n_plan}") for i in range(1, n_plan + 1)]
            wrong_n = code_of(lambda: shard_modules(popu, f"1/{n_plan + 1}"))
        finally:
            os.chdir(here)
        flat = [m for part in parts for m in part]
        check(f"D548: the plan's {n_plan} shards partition the tree's {len(popu)} modules, each read exactly once",
              sorted(flat) == sorted(popu) and len(flat) == len(set(flat)))
        check("D548: every shard of the committed plan reads at least one module", all(parts))
        check("D548: a /N the plan does not hold refuses, rc 2", wrong_n == 2)
        plan_f = _fixture(tmp, "@shards 3\nM.a 1\nM.b 2\nM.c 3\n")

        def rec(i, mods, **kw):
            r = {"shard": f"{i}/3", "base_rev": "B" * 40, "head_rev": "H" * 40, "planted": False, "subject": None,
                 "base_reused": False, "machine": f"vm{i}", "box": f"box{i}", "new_modules": [],
                 "base_ku": {m: 10 for m in mods}, "head_ku": {m: 11 for m in mods},
                 "base_secs": {m: 1.0 for m in mods}, "head_secs": {m: 1.0 for m in mods},
                 "ms_units": ["M.a"] if i == MS_SHARD else [], "base_ms": {"M.a": 5.0} if i == MS_SHARD else {},
                 "head_ms": {"M.a": 6.0} if i == MS_SHARD else {}}
            r.update(kw)
            return r
        pop3 = ["M.a", "M.b", "M.c"]
        good = [rec(1, ["M.a"]), rec(2, ["M.b"]), rec(3, ["M.c"])]
        mg, pr = merge_shard_records(good, pop3, path=plan_f)
        check("D548 merge CONTROL: three whole shards merge into every module's two readings",
              pr == [] and mg is not None and mg["head_ku"] == {"M.a": 11, "M.b": 11, "M.c": 11}
              and mg["base_ku"] == {"M.a": 10, "M.b": 10, "M.c": 10})
        check("D548 merge: the ms half, the box and the machine are shard 1's, every shard's machine is named",
              mg is not None and mg["head_ms"] == {"M.a": 6.0} and mg["machine"] == "vm1"
              and mg["machines"] == ["vm1", "vm2", "vm3"])
        check("D548 merge: the shards' order in the input does not matter",
              merge_shard_records(good[::-1], pop3, path=plan_f)[0] == mg)

        def refused(datas, needle, pop=pop3):
            m, p = merge_shard_records(datas, pop, path=plan_f)
            return m is None and any(needle in x for x in p)
        check("⛔ D548 merge: a MISSING shard refuses (a missing shard is not a zero)",
              refused(good[:2], "shards present [1, 2]"))
        check("D548 merge: a duplicate shard refuses", refused(good + [rec(3, ["M.c"])], "once each"))
        check("D548 merge: a module read by the wrong shard refuses",
              refused([rec(1, ["M.a", "M.b"]), rec(2, []), rec(3, ["M.c"])], "puts in another shard"))
        check("D548 merge: a module read by two shards refuses",
              refused([rec(1, ["M.a"]), rec(2, ["M.b", "M.a"]), rec(3, ["M.c"])], "AND shard"))
        check("D548 merge: shards of different revisions refuse",
              refused([rec(1, ["M.a"]), rec(2, ["M.b"], head_rev="X" * 40), rec(3, ["M.c"])], "disagree on head_rev"))
        check("D548 merge: the ms half outside shard 1 refuses",
              refused([rec(1, ["M.a"]), rec(2, ["M.b"], base_ms={"M.a": 1.0}), rec(3, ["M.c"])], "carries the ms half"))
        check("D548 merge: shard 1 without the ms half refuses",
              refused([rec(1, ["M.a"], ms_units=[], base_ms={}, head_ms={}), rec(2, ["M.b"]), rec(3, ["M.c"])],
                      "lacks the ms half"))
        check("⛔ D548 merge: a module of the trees that NO shard read refuses",
              refused(good, "read by NO shard", pop=pop3 + ["M.d"]))
        check("D548 merge: a module neither tree has refuses", refused(good, "neither tree has", pop=pop3[:2]))
        check("D548 merge: a SKIP record is never merged as a reading",
              refused([rec(1, ["M.a"]), rec(2, ["M.b"], skip=True), rec(3, ["M.c"])], "SKIP"))
        # kent's LOWs on #269 (X1-X3 survived the 115 arms): each remaining refusal gets an arm.
        for key, val in (("planted", True), ("subject", ["M.b"]), ("base_reused", True)):
            check(f"D548 merge: a {key} record is never merged as a reading",
                  refused([rec(1, ["M.a"]), rec(2, ["M.b"], **{key: val}), rec(3, ["M.c"])], "not a gate reading"))
        check("D548 merge: shards of two plans' N refuse",
              refused([rec(1, ["M.a"]), dict(rec(2, ["M.b"]), shard="2/4"), rec(3, ["M.c"])], "different plans"))
        check("D548 merge: a NULL reading refuses (it reached `verdict` as a TypeError, rc 1, before)",
              refused([rec(1, ["M.a"]), rec(2, ["M.b"], base_ku=None, head_ku=None), rec(3, ["M.c"])],
                      "is not a {module: int} map"))
        check("D548 merge: a reading that is not an int refuses",
              refused([rec(1, ["M.a"]), rec(2, ["M.b"], head_ku={"M.b": "11"}), rec(3, ["M.c"])],
                      "is not a {module: int} map"))
        check("D548 merge: a shard whose two sides read different modules refuses",
              refused([rec(1, ["M.a"]), rec(2, ["M.b"], head_ku={}), rec(3, ["M.c"])], "different modules on its two"))
        check("D548 merge: records of another plan's N refuse",
              refused([dict(r, shard=r["shard"].replace("/3", "/4")) for r in good], "plan holds @shards 3"))
        check("D548 merge: an empty set refuses", refused([], "no shard records"))
        log = ("x base tree:\n  ku Tests  5  100.0s\n  ku M.a  1,234  2.5s\n  ku M.b  0   (no such module in this "
               "tree)\ny head tree:\n  ku Tests  5  90.0s\n  ku M.a  1,234  3.5s\n  ku M.b  7  4.0s\n")
        check("D548 plan: weights sum both sides and drop each side's first read (the build), absent lines unread",
              times_from_log(log) == ({"M.a": 6.0, "M.b": 4.0}, ["base:Tests", "head:Tests"]))
        check("D548 plan: longest first, each to the least-loaded shard",
              shard_plan_from_times({"a": 5, "b": 4, "c": 3, "d": 2}, 2) == ({"a": 1, "b": 2, "c": 2, "d": 1},
                                                                            [7.0, 7.0]))
        env = {**os.environ, "X86LEAN_KU_REFUSE_MEASURE": "1"}

        def run_main(*a):
            r = subprocess.run([sys.executable, __file__, *a], cwd=ROOT, capture_output=True, text=True, env=env)
            return r.returncode, r.stdout + r.stderr
        rc_, out_ = run_main("--base", "HEAD", "--head", "HEAD", "--arm", "a")
        check("⛔ D548: `main` SKIPs an identical pair, rc 0, and never reaches measure() (its stub is set)",
              rc_ == 0 and "SKIP — NULL PAIR" in out_ and "MEASURE-STUB" not in out_)
        sk = os.path.join(tmp, "skip-shard.json")
        rc_, out_ = run_main("--base", "HEAD", "--head", "HEAD", "--shard", f"1/{n_plan}", "--out", sk)
        check("D548: a SKIP shard SKIPs, rc 0, and writes NO record (kernel-delta's shape; kent's LOW on #269)",
              rc_ == 0 and "SKIP — NULL PAIR" in out_ and not os.path.exists(sk))
        rc_, out_ = run_main("--shard", f"1/{n_plan}")
        check("D548: --shard with no --out refuses, rc 2", rc_ == 2 and "--out" in out_)
        rc_, out_ = run_main("--shard", f"1/{n_plan}", "--out", sk, "--sharded-verdict", tmp)
        check("D548: --shard beside --sharded-verdict refuses, rc 2", rc_ == 2 and "one run does one" in out_)
        # kent's LOW X1: the verdict job refuses shards that measured ANOTHER range, on the real plan and population.
        head_sha = kd.git("rev-parse", "HEAD")
        sd = os.path.join(tmp, "shards")
        os.makedirs(sd)
        for i, part in enumerate(parts, 1):
            r = rec(i, part)
            r.update(shard=f"{i}/{n_plan}", base_rev="0" * 40, head_rev=head_sha,
                     ms_units=ms_units() if i == MS_SHARD else [])
            with open(os.path.join(sd, f"ku-shard-{i}.json"), "w", encoding="utf-8") as fh:
                json.dump(r, fh)
        here = os.getcwd()
        os.chdir(ROOT)
        try:
            other = code_of(lambda: merged_from(sd, head_sha, head_sha))
            for i in range(1, n_plan + 1):
                f = os.path.join(sd, f"ku-shard-{i}.json")
                r = json.load(open(f, encoding="utf-8"))
                r["base_rev"] = head_sha
                json.dump(r, open(f, "w", encoding="utf-8"))
            with _rs(_SIO()):
                same = merged_from(sd, head_sha, head_sha)
        finally:
            os.chdir(here)
        check("⛔ D548: the verdict job REFUSES shards that measured another range than it judges, rc 2", other == 2)
        check("D548: CONTROL for that arm: the same records on THIS range merge, every module of the tree once",
              sorted(same["head_ku"]) == sorted(popu))
        rc_, out_ = run_main("--base", "HEAD~1", "--head", "HEAD", "--sharded-verdict", os.path.join(tmp, "none"))
        check("⛔ D548: the verdict over NO shard records refuses, rc 2 (or SKIPs when HEAD~1..HEAD is a null pair)",
              (rc_ == 2 and "no shard records" in out_) or (rc_ == 0 and "SKIP — NULL PAIR" in out_))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    print(f"ku_delta selftest: {arms - len(red)}/{arms} arms")
    for r in red:
        print(f"  ⛔ RED: {r}")
    return 1 if red else 0


# ────────────────────────────────────────────────────────────────────────────
# THE RED-FIRST ARM ON REAL TREES — the one the helm asked for by name
# ────────────────────────────────────────────────────────────────────────────
# ⭐⭐ *"a plant that ARM A passes and A′ refuses"*.
#
# The plant is a K3 term from `ku_kind_plants.py` — an N-deep `And.intro`, one of
# the two kinds D228 MEASURED the unfolding counter to be blind to. It is a REAL
# declaration in a REAL module (`X86.Basic`), not a fixture, and it is the honest
# adversary for this design: it is not a change the counter under-prices, it is a
# change the counter CANNOT SEE AT ALL, so ARM A does not merely pass it — ARM A
# passes it with an exact, confident zero at any budget whatsoever.
#
# ⚠️ N IS 4000 AND IT WAS CHOSEN BY MEASUREMENT BEFORE THIS GATE EXISTED, not
# tuned until the arm went red. Driven on this box 2026-09-13, three profile
# passes a side, `X86.Basic` at HEAD:
#     base                 ku 15,856   ms 88.7 · 95.9 · 89.0   (median 89.0)
#     K3 n=2000            ku 15,856   Δku  +0                  Δms  +96.3
#     K3 n=4000            ku 15,856   Δku  +0                  Δms +385.0
#     K2 n=16,000,000      ku 15,866   Δku +10 (the instrument's own header)
#                                                               Δms  +52.3
# n=4000 is the smallest of these that clears a ×3 ceiling with room to spare; the
# smaller sizes are recorded because a plant that only just clears is a plant that
# will stop clearing on a quieter box.
# ⛔⛔ AND THE QUIETER BOX ARRIVED: THE RUNNER'S FAST VM CLASS (ARMA-1, D244). The runner's ceiling
#   is worst-of-16 x3 = 567 ms on X86.Basic, and D243 measured the VMs `ubuntu-latest` draws under
#   ONE machine name spanning 0.58x-1.1x of the median. Re-measured 2026-09-14 on this box, one file,
#   `import X86.Basic`, kernel `type checking` per declaration:
#       K3 n=4000     365 ms   (D240's +385 reproduced within 5% -- the control)
#       K3 n=8000   1,630 ms   (x4.5: super-linear, as D228 measured)
#   Predicted on the runner from the per-module local<->runner factor (fast class ~1.13x this box,
#   typical ~1.95x): n=4000 reads ~99 + 365x1.13 = ~511 ms on a FAST draw -- UNDER 567, a MISS, so the
#   measured red-first arm would have flaked on which VM the job drew. n=8000 reads ~1,940 (3.4x) fast
#   and ~3,350 (5.9x) typical. ⇒ SIZE THE PLANT TO THE GATE ON ITS FASTEST MACHINE, not to the box it
#   was calibrated on. [[feedback-size-the-plant-to-the-gate-not-the-phenomenon]]
#   ⚠️ The runner figures are PREDICTIONS from a factor measured on module readings; the CI job's
#   own first runs are the measurement, and its summary prints the margin.
K3_N = 8000


def plant_ku_blind(n=K3_N):
    """Append a ku-blind K3 declaration to `PLANT_MODULE` (`X86/Basic.lean`) in the head worktree."""
    import ku_kind_plants as kp

    def go(worktree):
        p = os.path.join(worktree, *PLANT_MODULE.split(".")) + ".lean"
        s = open(p, encoding="utf-8").read()
        decl = kp.k3(n).replace("theorem plant", f"theorem ku_blind_plant_{n}")
        # `maxRecDepth`: the ELABORATOR needs it for a term this deep. It changes
        # what the elaborator agrees to do, not the kind of work the kernel is
        # handed (D228 §5 makes the same point for K2's exponentiation threshold).
        s2 = s + f"\n\nset_option maxRecDepth 4000000 in\n{decl}\n"
        # ⛔ A PROBE THAT SILENTLY FAILS TO CREATE ITS CONDITION REPORTS THE GATE AS
        # SOUND, and its GREEN is more dangerous than no probe at all.
        # [[feedback-a-probe-must-create-its-condition]]
        if s2 == s or f"ku_blind_plant_{n}" not in s2:
            refuse(f"⛔ the ku-blind plant did not apply to {PLANT_MODULE}.")
        open(p, "w", encoding="utf-8").write(s2)
    return go


def selftest_measure():
    """Two arms on real trees, one measurement, two designs.

    ⭐ BOTH ARMS READ THE SAME `data`. The plant is measured ONCE and judged twice,
    so what the arm demonstrates is a difference between ARM A and ARM A′ and not a
    difference between two runs — which on a timing quantity would be no
    demonstration at all.

    ⛔ AND THE NEGATIVE CONTROL RUNS FIRST AND CAN INVALIDATE EVERYTHING: identical
    trees, no plant, both arms must be CLEAN. Δku is exact, so unlike the ms gate's
    control this one has no excuse available to it — a non-zero Δku on identical
    trees is a broken instrument, full stop, and there is no noise to blame."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    head = kd.arg("--head", "HEAD")
    rc_total, lines = 0, []
    # D506: both arms read this subject, not the tree (see `redfirst_subject`).
    subject = redfirst_subject()

    print("── ARM 1 · NEGATIVE CONTROL: identical trees, no plant ──────────────")
    ctl = measure(head, head, keep=None, plant=None, subject=subject)
    moved = {m: ctl["head_ku"][m] - ctl["base_ku"][m]
             for m in ctl["base_ku"] if ctl["head_ku"][m] != ctl["base_ku"][m]}
    if moved:
        print(f"⛔ Δku is NOT ZERO on identical trees: {moved}. This gate's whole "
              f"claim is that the counter is exact; it is not, here, and no verdict "
              f"below can be trusted.")
        return 2
    print(f"✅ Δku is exactly 0 on all {len(ctl['base_ku'])} modules of the subject "
          f"(D506; every other module's is read by ku-delta itself)")
    # The control's ms too, not only the plant's: the plant's runner cost is the difference.
    print_readings(readings(ctl, read_registry()[1]))

    # ⚖️ CI-3 (2026-09-22): THIS ARM'S ms CEILINGS ARE A PER-RUN CONTROL, NEVER THE REGISTRY.
    # The registry keys ceilings by MACHINE, and a GitHub runner's hostname is drawn per JOB
    # from a pool: measured on master 158c1ec (run 35742453223), `ku-delta` drew the
    # registered `runnervmlun5p` and read CLEAN while this job drew `runnervmtr4k5`, found no
    # ceiling, and REFUSED. Red 2 of the last 10 runs, by lottery. The registry's bootstrap
    # (refuse once, print the reading, register it) converges for a stable box and never
    # converges for an ephemeral one.
    # ⇒ Here a ceiling is not a gate value: it is the question "does A′'s ms half fire on a
    # plant?" To answer it, the UNPLANTED reading on THIS box, times the registry's own rule
    # `max(got × 3, 50)`, is the ceiling for THIS run. It uses the same rule as a registered
    # line and needs no registry, so nothing in it can go stale.
    # ⚠️ STATED, NOT HIDDEN: under these ceilings the CONTROL's ms half is CLEAN BY
    # CONSTRUCTION (got ≤ 3 × got). The control still gates Δku, which is exact. The
    # discriminator is the PLANT, which must go over ceilings taken from a tree without it.
    # ⛔ THE REAL GATE (`ku-delta`) STILL READS THE REGISTRY. The same trick would be circular
    # there, because the ceiling would come from the tree it gates. That half of CI-3 is open.
    mach = ctl["machine"]
    units = sorted({u for (u, _) in read_registry()[1]})
    absent = [u for u in units if ctl["head_ms"].get(u) is None]
    if absent:
        print(f"⛔ the control returned no ms reading for {absent}, so no per-run ceiling "
              f"can be derived for them and the arm cannot say whether A′ fires.")
        return 2
    run_ceil = {(u, mach): max(ctl["head_ms"][u] * 3.0, 50) for u in units}
    print(f"\nPER-RUN ms CEILINGS on {mach} (control × 3, floor 50; the registry "
          f"{'also names' if any(m == mach for (_, m) in read_registry()[1]) else 'names NO ceiling for'} "
          f"this box, and this arm does not read it):")
    for u in units:
        print(f"  {u:16} control {ctl['head_ms'][u]:,.0f} ms  ⇒  ceiling "
              f"{run_ceil[(u, mach)]:,.0f} ms")

    for arm in ("a", "a-prime"):
        rc, f = verdict(ctl, arm, quiet=True, ceilings=run_ceil)
        lines.append(f"control  arm {arm:8} rc {rc} {'CLEAN' if rc == 0 else f}")
        if rc != 0:
            rc_total = 1

    print(f"\n── ARM 2 · THE ku-BLIND PLANT (K3, n={K3_N}) ────────────────────────")
    # ⭐ ITS BASE IS ARM 1's HEAD READING (`reused_base`): the same unplanted tree, read twice already in this run.
    pl = measure(head, head, keep=None, plant=plant_ku_blind(), base_from=ctl, subject=subject)
    if pl["machine"] != mach:
        print(f"⛔ the plant was measured on {pl['machine']!r} and the control on "
              f"{mach!r}; per-run ceilings from one box say nothing about another.")
        return 2
    rc_a, f_a = verdict(pl, "a", quiet=False, ceilings=run_ceil)
    rc_ap, f_ap = verdict(pl, "a-prime", quiet=True, ceilings=run_ceil)
    lines.append(f"planted  arm a        rc {rc_a} "
                 f"{'PASSED (as designed)' if rc_a == 0 else f_a}")
    lines.append(f"planted  arm a-prime  rc {rc_ap} "
                 f"{'⛔ MISSED IT' if rc_ap == 0 else f_ap}")
    # THE DISCRIMINATOR. Either half failing means the arm proved nothing: if A
    # also refuses, the plant was not ku-blind and this says nothing about the
    # complement; if A′ passes, the complement does not work.
    if rc_a != 0:
        print(f"\n⛔ ARM A REFUSED the plant, so it is not ku-blind after all and "
              f"this arm demonstrates NOTHING about A′'s complement: {f_a}")
        rc_total = 1
    if rc_ap == 0:
        print(f"\n⛔ ARM A′ PASSED a plant that adds hundreds of milliseconds of "
              f"kernel time. The complement did not fire.")
        rc_total = 1
    if rc_a == 0 and rc_ap != 0 and not all(f.startswith("ms ceiling") for f in f_ap):
        print(f"\n⛔ A′ refused, but not (only) on the ms ceiling: {f_ap}. The arm "
              f"has to show the COMPLEMENT firing, not the ku half.")
        rc_total = 1

    print("\n── VERDICT ──────────────────────────────────────────────────────────")
    for l in lines:
        print(f"  {l}")
    print(f"\nku-delta measured selftest: "
          f"{'PASS — ARM A passes the ku-blind plant, ARM A′ refuses it' if rc_total == 0 else 'FAIL'}")
    return rc_total


# ────────────────────────────────────────────────────────────────────────────
def main():
    if "--selftest" in sys.argv:
        return selftest()
    if "--selftest-measure" in sys.argv:
        return selftest_measure()
    if "--check-registry" in sys.argv:
        return check_registry()

    arm = kd.arg("--arm", "a-prime")
    if arm not in ("a", "a-prime"):
        refuse(f"⛔ --arm is `a` or `a-prime`, not {arm!r}")
    if "--shard-plan-log" in sys.argv:
        return print_shard_plan(kd.arg("--shard-plan-log"), kd.arg("--shards"))
    shard, shard_out, merge_dir = kd.arg("--shard"), kd.arg("--out"), kd.arg("--sharded-verdict")
    if shard and merge_dir:
        refuse("⛔ --shard measures and --sharded-verdict judges (D548): one run does one of them")
    if shard and not shard_out:
        refuse("⛔ --shard needs --out FILE (D548): a shard's readings are the verdict job's input, and a record "
               "nobody wrote is read by nobody")
    head = kd.arg("--head", "HEAD")
    base = kd.arg("--base") or kd.resolve_base(head)
    brev, hrev = kd.git("rev-parse", base), kd.git("rev-parse", head)
    print(f"ARM {arm.upper()} · {brev[:9]} → {hrev[:9]}"
          + (f" · SHARD {shard}" if shard else "") + (f" · THE VERDICT OVER {merge_dir}" if merge_dir else ""))
    why = ku_null_pair_reason(brev, hrev)
    if why is not None:
        print_skip(brev, hrev, why)
        # A SKIP shard writes NO record, as kernel-delta's shards do (kent's LOW on #269): nothing reads one (the
        # verdict job SKIPs by the same classifier before it reads any), and an artifact a re-run would upload again
        # under the same name is a conflict nobody needs.
        md = kd.arg("--summary")
        if md:
            with open(md, "w", encoding="utf-8") as fh:
                fh.write(skip_summary_md(brev, hrev, why))
        print(f"ku-delta gate ({arm}): SKIP — a null pair, nothing measured")
        return 0
    if shard:
        data = measure(base, head, keep=kd.arg("--keep"), shard=shard)
        with open(shard_out, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1)
        print(f"ku-delta shard {shard}: {len(data['head_ku'])} module(s) read on both trees, written to {shard_out}; "
              f"NO VERDICT HERE (the `ku-delta` job merges the shards and judges)")
        return 0
    data = merged_from(merge_dir, brev, hrev) if merge_dir else measure(base, head, keep=kd.arg("--keep"))
    rc, findings = verdict(data, arm)
    # D632: the per-batch verdict above is printed and kept whole; a line in scripts/delta_accept.txt at this
    # base may then accept a red unit at the window (k / 1.185 x its allowance). `final` is the job's rc.
    import delta_accept
    final, accept_lines = delta_accept.apply_ku(data, arm, rc, findings, brev, hrev)
    out = kd.arg("--json")
    if out:
        with open(out, "w", encoding="utf-8") as fh:
            json.dump({**data, "arm": arm, "rc": rc, "findings": findings, "final_rc": final}, fh, indent=1)
    md = kd.arg("--summary")
    if md:
        # Written only once a verdict exists: a refusal (rc 2) exits inside `verdict`, and
        # the CI step reads a MISSING file as that case rather than as an empty summary.
        with open(md, "w", encoding="utf-8") as fh:
            fh.write(summary_md(readings(data, judged_ceilings(data, read_registry()[1])),
                                arm, rc, findings))
            fh.write("\n```\n" + "\n".join(accept_lines) + "\n```\n")
    report(rc, findings, arm)
    for s in accept_lines:
        print(s)
    return final


if __name__ == "__main__":
    sys.exit(main())
