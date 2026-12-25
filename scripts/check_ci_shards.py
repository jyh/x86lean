#!/usr/bin/env python3
"""⭐⭐ THE CI MATRIX AND THE SHARD DIVISOR MUST AGREE, AND NOTHING ELSE CHECKS IT.

`x86lean-diff selftest-shard k n` computes its own slice from
`selftestArms.length`, so **adding an arm can never leave that arm uncovered** —
the partition is arithmetic, and `selftest-shards n` proves shards 1..n name
every arm exactly once.

⛔ WHAT THAT ARGUMENT DOES NOT COVER IS THE MATRIX.  The divisor `n` is written in
`.github/workflows/ci.yml` twice — once as the length of `matrix.shard` and once
in the command — and if those two ever disagree the arithmetic is still perfect
while whole RESIDUE CLASSES OF ARMS NEVER RUN.  A matrix of `[1,2,3]` against a
command saying `6` runs half the arms and reports green, and every per-shard log
says PASS, because each shard really did pass.

⇒ 🔑 **SHARDING A COVERAGE GATE MOVES THE COVERAGE QUESTION FROM THE CODE INTO
THE ORCHESTRATOR**, where none of this repository's other gates can see it. This
file is the gate for that one seam.

It checks what is numbered here and below, and each one is a way the seam has to fail. (No count stands here: it was wrong until D477. 11 is D477's; 12 is D502's,
kernel-delta's matrix against its /N and the shard plan's @shards N, described in its function's docstring;
13 is D514's, below 11; 14 is D548's, check 12 for ku-delta; 15 is D550's, no shard of either plan empty on either
tree; 16 is D685's, below 13; 17 is D690's, below 16; 18 is D701's, below 17; 19 is D705's, below 18.)
  1. `matrix.shard` is exactly `1..n` — no gaps, no duplicates, starting at 1;
  2. every `selftest-shard` command passes that same `n` as its divisor;
  3. the `selftest-shards` partition gate in the other job asserts the same `n`;
  4. the shard command's `k` is the matrix variable, not a literal — a literal
     would run one shard six times and still be green six times.

⛔⛔ 5-8 WERE ADDED 2026-09-11 WITH THE `CI-3` SKIP GATE, WHICH MOVES THE COVERAGE
QUESTION FURTHER INTO THE ORCHESTRATOR — the shards may now be SKIPPED ENTIRELY
on a digest match, and the condition deciding that lives in YAML where no Lean
arm and no Python selftest can see it.
  5. the `selftest` job `needs: selftest-gate` — without it the expression cannot
     resolve and the gate is decorative; and each other job it waits for (D777) is
     there, waits for that gate alone, and has the shards' own `if:` or none: where
     such a job is skipped the shards are, all of them, and the run is green. Of
     such a job it reads the `if:` and the `needs:` and nothing else: that its steps
     build the binary of this commit is held by 18, which seals the job whole;
  6. ⛔ its `if:` is the NEGATION, `skip != 'true'`.  **An inverted condition
     (`== 'true'`) is the catastrophic direction: the shards would run ONLY when
     they were supposed to skip, i.e. NEVER on a changed artifact, and CI would
     report green having tested nothing.**  That is precisely the state the
     helm's condition (1) exists to prevent, reached through a one-character typo;
  7. the `selftest-gate` job checks out with `fetch-depth: 0` — the decision reads
     the tree at the PRIOR GREEN SHA, and a depth-1 checkout does not have it, so
     the gate would silently degrade to "always MEASURE" (safe, but dead, and
     dead-while-reading-as-coverage is this repo's recurring defect);
  8. the gate actually invokes `selftest_skip.py --decide`, and proves it with
     `--selftest` first.
⇒ 🔑 ***5-8 GUARD A GATE WITH A PERMITTING PATH. 1-4 GUARD ONE WITH ONLY A
MEASURING PATH.*** The failure modes are not the same size and the checks are not
written as if they were.
  9. the workflow-level concurrency group cancels a superseded PR run, never a master run (2026-10-29);
 10. ci-close.yml joins that group on a closed PR (D370, D465);
 11. every step of the jobs in CAPPED_JOBS carries a step-level `timeout-minutes`, summing to at most 350 per job,
     with no job-level one, so GitHub's 360-minute cap ends such a job as a FAILURE naming a step, never as a
     CANCEL that reads nothing (D477).
 13. every step that POSTs a check run publishes it on the commit its reader looks at: on a pull_request run the
     PR's HEAD, never GITHUB_SHA (the merge commit, which the PR page never shows), with `github.sha` the fallback
     for push and dispatch (D514).
 16. every step of the `build` job after the tree is built runs whatever its neighbours said, so one run names every
     red and not only the first (D685); what could hide them all at once is compared whole (D690).
 17. every gate script of the tree (`scripts/check_*`, `hwprobe/mk_*anchors*.py`) is run by some workflow (D690).
 19. a job that waits for a measuring shard asks nothing that could have been asked before it (D705).

LANE.  Personal lane; nothing here touches an employer-lane tree.
"""
import hashlib, json, os, re, sys

# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS — see portable.strict_flags.
# A script that declares no flags is the SHARPEST case: it ignores anything and
# runs its main path, so a mistyped flag produced a confident green about a
# subject nobody asked about (measured: check_encodings.py --self-test -> rc 0,
# "synonym collapse: CLEAN", having never run its self-test).
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

import every_command

SKIP_IF = "needs.selftest-gate.outputs.skip != 'true'"


def own_if(job):
    """The `if:` of a job as text, and "" where it has none. Not `get("if") or ""`: YAML reads `if: false` as the value False, and that is no absence."""
    v = job.get("if")
    return "" if v is None else str(v).strip()


def check_skip_seam(text):
    """5-8: the CI-3 skip seam. Returns a list of findings (empty = clean).

    ⛔ PyYAML IS THIS GATE'S ONLY NON-STDLIB DEPENDENCY AND CHECKS 5-8 INTRODUCED
    IT — checks 1-4 are pure `re`.  If it is unavailable this REFUSES rather than
    skipping: a structural gate that cannot parse its subject must say so and go
    red.  Silently passing 5-8 because the parser is missing would be a gate
    disabling itself and still reading as coverage, which is the exact defect
    `CLAIM-1`/`CLAIM-2` exist for.  The workflow installs it explicitly rather
    than betting on the runner image.
    """
    try:
        import yaml
    except ImportError:
        return ["PyYAML is unavailable, so checks 5-8 (the CI-3 skip seam) COULD NOT RUN. "
                "This is a REFUSAL, not a pass: the skip seam is unverified."]
    out = []
    try:
        d = yaml.safe_load(text)
    except Exception as e:
        return [f"ci.yml does not parse as YAML ({e})"]
    jobs = (d or {}).get("jobs") or {}

    gate = jobs.get("selftest-gate")
    st = jobs.get("selftest")
    if st is None:
        return ["there is no `selftest` job at all"]
    if gate is None:
        # No gate job: the shards must then be UNCONDITIONAL. That is the old,
        # safe world, and it is legal -- but `selftest` must not carry a
        # dangling `if:` referring to a job that does not exist.
        if own_if(st):
            out.append("`selftest` has an `if:` but there is no `selftest-gate` job to "
                       "supply it; the condition cannot resolve")
        return out

    needs = gate and st.get("needs")
    needs = [needs] if isinstance(needs, str) else (needs or [])
    if "selftest-gate" not in needs:
        out.append("`selftest` does not `needs: selftest-gate`, so "
                   "`needs.selftest-gate.outputs.skip` cannot resolve and the gate is decorative")

    for n in needs:
        j = jobs.get(n)
        if n == "selftest-gate":
            continue
        if not isinstance(j, dict):
            out.append(f"`selftest` waits for `{n}`, and there is no such job")
            continue
        own = own_if(j)
        waits = j.get("needs") or []
        waits = [waits] if isinstance(waits, str) else waits
        if own not in ("", SKIP_IF) or set(waits) - {"selftest-gate"} or (own and not waits):
            out.append(f"`selftest` waits for `{n}`, which can be skipped where the shards must run (its `if:` is {own!r} and it waits for {waits}): "
                       f"then every shard is skipped with it and CI is green having tested nothing. Expected: {SKIP_IF!r}, and `needs: selftest-gate` alone")

    cond = own_if(st)
    if not cond:
        out.append("`selftest` has no `if:`, so the gate can never skip anything")
    elif cond != SKIP_IF:
        # ⛔ THE INVERSION IS THE ONE THAT COSTS EVERYTHING, so it is named.
        if "==" in cond and "skip" in cond:
            out.append(f"⛔⛔ `selftest`'s `if:` is INVERTED: {cond!r}. The shards would run "
                       f"ONLY when the gate said SKIP -- i.e. never on a changed artifact -- "
                       f"and CI would report green having tested nothing. Expected: {SKIP_IF!r}")
        else:
            out.append(f"`selftest`'s `if:` is {cond!r}, not the expected {SKIP_IF!r}")

    steps = gate.get("steps") or []
    co = [x for x in steps if "checkout" in str(x.get("uses", ""))]
    if not co:
        out.append("`selftest-gate` does not check out the repository")
    elif (co[0].get("with") or {}).get("fetch-depth") != 0:
        out.append("`selftest-gate` does not check out with `fetch-depth: 0`; the decision "
                   "reads the tree at the PRIOR GREEN SHA, which a depth-1 clone lacks, so "
                   "the gate would silently degrade to always-MEASURE")

    runs = " ".join(str(x.get("run", "")) for x in steps)
    if "selftest_skip.py --decide" not in runs:
        out.append("`selftest-gate` never runs `selftest_skip.py --decide`; nothing computes "
                   "the decision its outputs claim to carry")
    if "selftest_skip.py --selftest" not in runs:
        out.append("`selftest-gate` does not run `selftest_skip.py --selftest` before trusting "
                   "the decision; a gate proven only on the developer box is proven where it "
                   "cannot fail")
    return out


RUN_KEY = "github.event_name == 'pull_request' && github.ref || github.run_id"
RUN_CANCEL = "${{ github.event_name == 'pull_request' }}"


def check_run_concurrency(text):
    """9. THE WORKFLOW-LEVEL GROUP (2026-10-29): a superseded PR run is cancelled whole, and NO master run ever is.

    ⛔ The dangerous direction is the one D224 was ruled for: a group that can cancel a MASTER run kills the only
    reading of that push's range on a public repository. So the key must fall back to `run_id` off pull_request,
    and `cancel-in-progress` must be the pull_request expression, never a literal `true`."""
    try:
        import yaml
    except ImportError:
        return ["check 9 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    d = yaml.safe_load(text)
    c = d.get("concurrency") if isinstance(d, dict) else None
    if not isinstance(c, dict):
        return ["no workflow-level `concurrency:` — a superseded pull-request run keeps every job it has not "
                "yet had cancelled by a newer QUEUED job, which for shards 6-20 is hours"]
    out = []
    g, x = str(c.get("group", "")), c.get("cancel-in-progress")
    if RUN_KEY not in g:
        out.append(f"the workflow group {g!r} is not keyed `{RUN_KEY}`: off pull_request it must fall back to "
                   f"run_id, or two MASTER runs can share a group")
    if x is True or str(x).strip().lower() == "true":
        out.append("⛔⛔ the workflow group has cancel-in-progress: true — it would cancel a MASTER run (D224)")
    elif str(x).strip() != RUN_CANCEL:
        out.append(f"the workflow group's cancel-in-progress is {x!r}, not {RUN_CANCEL!r}")
    return out


CLOSE_WORKFLOW = os.path.join(".github", "workflows", "ci-close.yml")


def check_close_group(ci_text, close_text):
    """10. THE CLOSE WORKFLOW (D370, 2026-10-30): a closed PR's CI run is cancelled by joining ci.yml's group.

    Its group must EVALUATE to ci.yml's run-level group as that evaluates on pull_request: the same prefix,
    then `refs/pull/<number>/merge` (the value of `github.ref` on an opened or pushed PR: #146's cancel named
    "ci-run-refs/pull/146/merge"). So it is keyed `${{ github.event.pull_request.number }}`, which is the same in
    every pull_request event. ⛔⛔ NOT `${{ github.ref }}` (D465): the two expressions are textually alike and
    evaluate apart, because on a MERGED PR's `closed` event `github.ref` is the BASE branch (the close runs
    46912090200 and 46670070456 echoed refs/heads/master). Until D465 this check compared the EXPRESSIONS, held
    the close group to `${{ github.ref }}`, and certified a group that cancelled nothing on 21 merges. A different
    string matches nothing and cancels nothing, silently. ⛔ The dangerous direction is the trigger: any type
    besides `closed` would cancel a PR's CI on every open or push."""
    try:
        import yaml
    except ImportError:
        return ["check 10 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    if close_text is None:
        return [f"no {CLOSE_WORKFLOW}: a merged or closed PR's CI run keeps its runners (row 33's 22,474 job-min)"]
    ci = yaml.safe_load(ci_text) or {}
    g = str((ci.get("concurrency") or {}).get("group", ""))
    key = "${{ " + RUN_KEY + " }}"
    if key not in g:
        return [f"check 10 COULD NOT RUN: ci.yml's group {g!r} does not carry `{key}` (check 9 names why)"]
    want = g.split("${{", 1)[0] + "refs/pull/${{ github.event.pull_request.number }}/merge"
    d = yaml.safe_load(close_text) or {}
    on = d.get("on", d.get(True))          # PyYAML reads a bare `on:` key as True
    out = []
    pr = on.get("pull_request") if isinstance(on, dict) else None
    types = pr.get("types") if isinstance(pr, dict) else None
    if not isinstance(on, dict) or set(on) != {"pull_request"}:
        out.append(f"⛔⛔ the close workflow triggers on {on!r}, not on pull_request alone")
    if types != ["closed"]:
        out.append(f"⛔⛔ the close workflow's pull_request types are {types!r}, not ['closed'] — any other type "
                   f"cancels a pull request's CI on every open or push")
    c = d.get("concurrency") if isinstance(d.get("concurrency"), dict) else {}
    cg = str(c.get("group", ""))
    if re.search(r"github\.ref(?![\w])", cg):   # D468 (d): word-bounded, so `github.ref_name` is not this finding
        out.append(f"⛔⛔ the close workflow's group {cg!r} is keyed on github.ref, which on a MERGED pull request's "
                   f"closed event is the base branch (refs/heads/master), so it cancels nothing when a PR merges "
                   f"(D465); key it {want!r}")
    elif cg != want:
        out.append(f"the close workflow's group {cg!r} is not ci.yml's pull_request group {want!r}: "
                   f"it would join no run and cancel nothing")
    if c.get("cancel-in-progress") is not True:
        out.append(f"the close workflow's cancel-in-progress is {c.get('cancel-in-progress')!r}, not true: "
                   f"it would wait for the CI run instead of ending it")
    runs = [str(st.get("run", "")) for j in (d.get("jobs") or {}).values() if isinstance(j, dict)
            for st in (j.get("steps") or []) if isinstance(st, dict)]
    if not any(want.split("${{", 1)[0] in r and r.count('"') % 2 == 0 for r in runs):
        out.append(f"the close workflow's step, AS YAML PARSES IT ({runs!r}), does not name the group with its quotes "
                   f"balanced: a space and a hash start a YAML comment and cut the command (D465's first drive)")
    if d.get("permissions") != {}:
        out.append(f"the close workflow's permissions are {d.get('permissions')!r}, not {{}}: the cancel is the "
                   f"group's and needs none")
    return out


GH_CAP_MIN = 360        # GitHub's job cap on a hosted runner, which is also the default job-level timeout-minutes
UNBOUNDED_MIN = 10      # "Set up job", the actions' post steps and "Complete job": no YAML key bounds them
STEP_BUDGET_MIN = GH_CAP_MIN - UNBOUNDED_MIN
# The jobs whose wall clock has come within reach of the cap (D477 lists each one's measured step times).
CAPPED_JOBS = ("kernel-delta-shard", "kernel-delta", "kernel-delta-redfirst",
               "ku-delta-shard", "ku-delta", "ku-delta-redfirst", "kernel-cost-selftest", "cost-gate-selftests")


def job_limits(text):
    """What the CLEAN line says of the jobs that check 11 does not name: the limit on the job, or none (D787).

    A limit is a whole number of minutes from 1 up. Anything else that stands there (`false`, 0, an expression) is not read as one."""
    import yaml
    jobs = (yaml.safe_load(text) or {}).get("jobs") or {}
    rest = {j: (b or {}).get("timeout-minutes") for j, b in jobs.items() if j not in CAPPED_JOBS}
    rest = {j: m if type(m) is int and m >= 1 else None for j, m in rest.items()}
    say = lambda js: ", ".join(js) or "none"
    return (f"A limit on the job alone, at which it ends CANCELLED and names no step: "
            f"{say(f'{j} {m}' for j, m in rest.items() if m is not None)}; NOT BOUNDED, declared: "
            f"{say(j for j, m in rest.items() if m is None)}")


def check_step_timeouts(text):
    """11. D477 (2026-12-04): a job that can reach GitHub's 360-minute cap ends at it as a FAILURE THAT NAMES A STEP.

    Driven at the object (D477's probe, run 47480383319): a JOB-level `timeout-minutes` ends the job CANCELLED ("The
    job has exceeded the maximum execution time"), as the default cap cancelled kernel-delta on #236's run. A
    STEP-level one ends the step and the job as FAILURE ("The action '<step>' has timed out after N minutes"), and
    an `if: always()` step after it still runs. So, for each job in CAPPED_JOBS: every step carries an integer
    `timeout-minutes`, the job's steps sum to at most STEP_BUDGET_MIN, and the job sets no job-level
    `timeout-minutes`. Then no run of the job can reach the cap before one of its own steps' timeouts fires.
    ⛔ A job named here and missing from ci.yml is a finding: a renamed job would otherwise read CLEAN over nothing."""
    try:
        import yaml
    except ImportError:
        return ["check 11 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    jobs = (yaml.safe_load(text) or {}).get("jobs") or {}
    out = []
    for jn in CAPPED_JOBS:
        j = jobs.get(jn)
        if not isinstance(j, dict):
            out.append(f"check 11: ci.yml has no job `{jn}`, which CAPPED_JOBS names, so its bound is unverified "
                       f"(renamed? name the new job in CAPPED_JOBS)")
            continue
        if "timeout-minutes" in j:
            out.append(f"⛔ `{jn}` sets a JOB-level timeout-minutes ({j['timeout-minutes']!r}): at it the job ends "
                       f"CANCELLED, the silent shape of the 360-minute cap (D477); bound its steps instead")
        total = 0
        for i, st in enumerate(j.get("steps") or [], 1):
            nm = str(st.get("name") or st.get("uses") or str(st.get("run", "")).split("\n")[0])
            t = st.get("timeout-minutes")
            if type(t) is not int or t < 1:     # `type` and not isinstance: YAML's `true` is a bool, and a bool is an int
                out.append(f"`{jn}` step {i} ({nm[:60]!r}) has no positive integer timeout-minutes ({t!r}): at the "
                           f"cap the job would end CANCELLED, naming nothing")
            else:
                total += t
        if total > STEP_BUDGET_MIN:
            out.append(f"`{jn}`'s step timeouts sum to {total} min, over {STEP_BUDGET_MIN} ({GH_CAP_MIN} cap minus "
                       f"{UNBOUNDED_MIN} for the steps no key bounds): the cap could still fire first")
    return out


KD_SHARD_JOB = "kernel-delta-shard"
# D548 (row 255): ku-delta is sharded the same way, by its own plan (scripts/ku_delta_shards.txt); check 14 is check
# 12's function with ku's job, script and label, so the two seams cannot drift into two different tests.
KU_SHARD_JOB = "ku-delta-shard"
KU_SHARD_PLAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ku_delta_shards.txt")


def check_kernel_delta_shards(text, plan_n, job=KD_SHARD_JOB, script="kernel_delta.py", label="check 12"):
    """12. D502 (2026-12-07): kernel-delta's `matrix.shard`, the `/N` its measuring step passes, and the shard plan's
    `@shards N` (scripts/kernel_delta_shards.txt) agree. Each disagreement is caught at run time, but late: a /N the
    plan does not hold refuses at each shard's start (`kernel_cost.shard_files`), while a matrix SHORTER than N leaves a
    shard that no job reads, and only the `kernel-delta` job's merge says so, after every other shard's 3-4 h. Z1
    widens the plan (D502 §2), so its PR crosses this seam. `plan_n` is the plan's N, or a string naming why it could
    not be read (a refusal, never a pass).
    `job`, `script` and `label` (D548) make the same test check 14, for ku-delta's matrix and its own plan."""
    try:
        import yaml
    except ImportError:
        return [f"{label} COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    if not isinstance(plan_n, int):
        return [f"{label}: the shard plan could not be read ({plan_n}), so its N is unverified"]
    j = ((yaml.safe_load(text) or {}).get("jobs") or {}).get(job)
    if not isinstance(j, dict):
        return [f"{label}: ci.yml has no job `{job}`, so its shard count is unverified (renamed? name the new "
                f"job in KD_SHARD_JOB or KU_SHARD_JOB)"]
    out = []
    mx = ((j.get("strategy") or {}).get("matrix") or {}).get("shard")
    if not isinstance(mx, list) or mx != list(range(1, plan_n + 1)):
        out.append(f"`{job}`'s matrix.shard is {mx!r}, not 1..{plan_n} (the plan's @shards {plan_n}): "
                   f"a shard outside the matrix is read by no job, and only the merge after the run says so")
    runs = " ".join(str(st.get("run", "")) for st in j.get("steps") or [] if script in str(st.get("run", "")))
    specs = re.findall(r'--shard\s+(\$\{\{[^}]*\}\}|\S+?)/(\d+)', runs)
    if not specs:
        out.append(f"`{job}` has no `{script} … --shard <k>/<N>` step, so nothing is sharded the way "
                   f"the plan says")
    for k, n in specs:
        if not k.startswith("${{"):
            out.append(f"`{job}` passes a LITERAL k={k!r}: every job would read the same shard")
        if int(n) != plan_n:
            out.append(f"`{job}` passes /{n} but the plan holds @shards {plan_n}: every shard refuses at its "
                       f"start")
    return out


TREE_ID = "tree"        # the id of `build`'s "Build everything" step
EVERY_STEP_IF = "${{ !cancelled() && steps.%s.outcome == 'success' }}" % TREE_ID
CENSUS, BLIND, TABLES = ("Vacuity census and gate (O114, report-only)", "Vacuity census BLIND (the report-only step failed)",
                         "Upload the vacuity census tables")
# D690 (row 445): THREE CLOSED LISTS. What can hide or excuse EVERY step at once is compared WHOLE with what stands here, each key and value, so a
# change of one of these is made in two files. It is the piece of ci.yml itself: the root but its other jobs, the job but its other steps, the
# steps to the build, and the one excused upload, which stands further down there.
WHOLE = """
name: CI
on:
  push:
    branches: [master]
  pull_request:
  workflow_dispatch:
concurrency:
  group: ci-run-${{ github.event_name == 'pull_request' && github.ref || github.run_id }}
  cancel-in-progress: ${{ github.event_name == 'pull_request' }}
jobs:
  build:
    runs-on: ubuntu-latest
    timeout-minutes: 240
    concurrency:
      group: ci-${{ github.workflow }}-build-${{ github.event_name == 'pull_request' && github.ref || github.run_id }}
      cancel-in-progress: ${{ github.event_name == 'pull_request' }}
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
      - uses: leanprover/lean-action@v1
        with:
          auto-config: false
          build: true
          test: false
      - name: Build everything (model, native tier, tests, executables)
        id: tree
        run: lake build X86 X86Native Tests x86lean-diff x86lean-axioms
      - name: Upload the vacuity census tables
        if: ${{ always() }}
        continue-on-error: true
        uses: actions/upload-artifact@v4
        with:
          name: vacuity-census-${{ github.sha }}
          path: |
            ${{ runner.temp }}/vacuity/head-theorems.tsv
            ${{ runner.temp }}/vacuity/head-bundles.tsv
          retention-days: 7
          if-no-files-found: warn
"""


def _whole():
    """WHOLE in its four parts: the root, the job, the steps to the build (the build is the last), the excused upload."""
    import yaml
    root = yaml.safe_load(WHOLE); job = root.pop("jobs")["build"]; steps = job.pop("steps")
    return root, job, steps[:-1], steps[-1]


# The steps after the build that carry another condition, each with the exact one and why it still reports.
OWN_IF = {
    BLIND: "${{ !cancelled() && steps.vacuity.outcome == 'failure' }}",
    TABLES: "${{ always() }}",
}
PINS = "B0's kernel pins are hwprobe's rows, byte for byte"
SIDE_BY_SIDE = {PINS: 4}            # the steps whose commands run N at a time: D688 measured that no two of them write one file
_BASH = "a shell script: its later lines need what the earlier ones made"
# The steps that stay `bash -e`, so that a red line hides the lines after it, each with the reason (D688) and the hash of the WHOLE step (D690).
# ⛔ The hash says that a person read the step as it stands. A red here is not cured by moving it: read what changed, then move it.
SCRIPTS = {
    CENSUS: ("ca4c7882b6971a08", _BASH), BLIND: ("2a37ef48644d65bd", "two `echo`s, one of them into the summary"),
    "The one non-stdlib dependency the gates need": ("b1529ab440a58c9f", "an install behind `||`"),
    "Demand-census mapping + scope partition + staleness (both halves) + red probe": ("155f25382b5c5698", _BASH),
    "Form coverage selftest and page (D599)": ("7eda1bf1688d0577", "it puts LLVM's objdump first in PATH"),
    "Evidence of each form, its readings and its page (D691)": ("2321d01356209788", "it puts LLVM's objdump first in PATH"),
    "Primitive census selftest + its silicon join over this tree": ("73577db750626d33", "it puts LLVM's objdump first in PATH and asks which one it got"),
    "Delta budgets are DERIVED from the committed corpus, not hand-written": ("85e1024604ef0a1c", "it writes a file and then compares it"),
    "Vector run-index certificate is GENERATED, not written": ("79e21fc5b40f6965", "it writes a file and then compares it"),
    "Coverage table is GENERATED, not written": ("85277afcec0b85ec", "it writes a file and then compares it"),
}
# One command and its words: a gate of this repository, and nothing before it that could take its red away (`true`, `echo`, `timeout`).
ONE_PLAIN = re.compile(r"(?:%s|\./scripts/[A-Za-z0-9_-]+\.sh(?: %s)*|lake env \.lake/build/bin/x86lean-diff(?: %s)+)"
                       % (every_command.COMMAND.pattern, every_command.WORD, every_command.WORD))
STEP_KEYS = {"name", "run", "if"}                       # every other key of a step is refused: `env:` (BASH_ENV, PATH) and `uses:` too
CENSUS_KEYS = {"id", "timeout-minutes", "continue-on-error", "env"}
# Every command of the plain steps after the build, one a line (D697). A count can not say WHICH command went, and a copy of another fills its place.
COMMANDS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci_commands.txt")
COMMANDS_HEAD = ("# scripts/ci_commands.txt -- every command that the plain steps of ci.yml's `build` run after the tree is built (check 16, D697).\n"
                 "# Written by `check_ci_shards.py --write-commands`. A line that goes is a gate that no longer runs: say why in the commit.\n")


def _canon(v):
    """`v` as one text: a key that PyYAML read as True or as a number is a key like another, and 1 is not true."""
    f = lambda x: {str(k): f(y) for k, y in x.items()} if isinstance(x, dict) else [f(y) for y in x] if isinstance(x, list) else x
    return json.dumps(f(v), sort_keys=True, ensure_ascii=False, default=str)


def step_sha(st):
    return hashlib.sha256(_canon(st).encode("utf-8")).hexdigest()[:16]


def _differs(got, want):
    """Each key in which `got` is not `want`, said."""
    got = got if isinstance(got, dict) else {"(not a mapping)": got}
    say = lambda d, k: _canon(d[k])[:110] if k in d else "absent"
    key = lambda k: "on" if k is True else k
    return [f"the key `{key(k)}`: {say(got, k)}, not {say(want, k)}" for k in sorted(set(got) | set(want), key=str)
            if k not in got or k not in want or _canon(got[k]) != _canon(want[k])]


def _run_reports(nm, run, shell):
    """What keeps this step's `run:` from naming each red command of its own (D688)."""
    ls = every_command.lines(run)
    if nm in SCRIPTS:
        out = [] if shell is None else [f"is a script (SCRIPTS) and has the shell {shell!r}: it stays `bash -e`, GitHub's own"]
        return out + ([] if [ln for ln in ls if not ONE_PLAIN.fullmatch(ln)] else ["is named in SCRIPTS and is plain commands: take its row out"])
    if len(ls) < 2:
        return ([f"has the shell {shell!r} and one command: GitHub's own names it"] if shell is not None else []) \
            + ([] if ls and ONE_PLAIN.fullmatch(ls[0]) else [f"is not one plain command: {(ls or [''])[0][:90]!r} can hide or excuse a red; name it in SCRIPTS with its hash and its reason"])
    want = every_command.SHELL_JOBS % SIDE_BY_SIDE[nm] if nm in SIDE_BY_SIDE else every_command.SHELL
    out = [] if shell == want else [f"has {len(ls)} commands and the shell {shell!r}, not {want!r}: a red command hides the ones after it"]
    return out + [f"has a line that every_command.py refuses, so none of its commands would run: {ln[:90]!r}" for ln in every_command.refused(run)]


def commands(path=COMMANDS):
    """The list of ci_commands.txt, or None if there is none."""
    return [ln for ln in open(path, encoding="utf-8").read().split("\n") if ln and ln[0] != "#"] if os.path.isfile(path) else None


def _against_the_list(ran, want):
    """What the job runs beside what the list says (D697), both ways."""
    if not want:
        return ["check 16: scripts/ci_commands.txt is not there or is empty: a REFUSAL, not a pass. Nothing says which commands the job should run"]
    few = lambda xs: "; ".join(repr(x[:90]) for x in xs[:4]) + (" ..." if len(xs) > 4 else "")
    gone, new, twice = sorted(set(want) - set(ran)), sorted(set(ran) - set(want)), sorted({c for c in ran if ran.count(c) > 1})
    out = []
    if gone:
        out.append(f"check 16: no plain step after the build runs {len(gone)} command(s) of scripts/ci_commands.txt: {few(gone)}. Put them back; if a gate should go, "
                   f"take its line out of the list and say why in the commit")
    if new:
        out.append(f"check 16: {len(new)} command(s) are not in scripts/ci_commands.txt: {few(new)}. Write it again: check_ci_shards.py --write-commands")
    if twice:
        out.append(f"check 16: {len(twice)} command(s) are run more than once: {few(twice)}. A copy says nothing more, and it can stand where another gate stood")
    if want != sorted(set(want)):
        out.append("check 16: scripts/ci_commands.txt is not in order, or has a line twice: check_ci_shards.py --write-commands writes it")
    return out


def check_every_step_reports(text, listed=None):
    """16. ONE RUN NAMES EVERY RED STEP OF `build` (D685, row 435, 2026-12-23).

    A step with no `if:` runs only while every step before it is green, so the job stopped at its first red and hid the
    rest. Measured on 14e4f349 (run 51325246757): one missing `encoding=` hid 43 steps, and two of those were red too,
    each worth another round of CI. So every step after the tree is built carries EVERY_STEP_IF, to the letter, or the
    condition that OWN_IF names for it.
    ⛔ A CONDITION WITH NO STATUS FUNCTION IS NOT ENOUGH: GitHub puts `success() &&` before it, so
    `steps.tree.outcome == 'success'` alone is skipped after a red like a step with no condition.
    ⛔ WHAT IS NOT NAMED HERE IS REFUSED, not passed over. The first form read the `if:` of the later steps and nothing else; the second listed
    what may stand by KEY and by NAME, and a reader changed the values (reader-gemini, lines 195 and 200; gemini): `defaults:` at the root, a gate
    inside the build's own `run:`, `test: true` before the build, a gate in the excused upload, `set +e` in a script. So what can hide every step
    at once is compared with WHOLE, a script carries the hash of its step, and a plain step has a name, a condition,
    commands of one grammar, and nothing else.
    ⛔ A BROKEN BUILD STILL HIDES THEM, on purpose: most of these steps read the oleans or the built executable, and
    their reds over a tree that was not built say nothing. The build's own red is the one to cure.
    ⛔ AND EVERY RED COMMAND OF A STEP (D688, row 438). `bash -e` ends a step at its first red line (the kernel pins have 315), so a
    step of more than one line has every_command.py as its shell, to the letter, and each line is one plain command in that tool's
    grammar; a step of one line is one plain command too. What is a script is named in SCRIPTS with its reason. So `|| true` behind
    a command, and two commands on one line, are refused here (they were gemini's two of 16 edits that passed D685).
    ⛔ NOT READ: what a step of SCRIPTS hides behind its first red line, or excuses, beyond that a person read it as it stands; that the commands
    of one step do not need each other; what a gate does with its words. ⛔ A COMMAND TAKEN OUT, OR A COPY IN ITS PLACE, IS RED (D697): the
    commands are compared with scripts/ci_commands.txt, both ways. Until then their number was, and a reader took out 228 of the pins, which the
    number left aside, and 35 gates with copies in their places (reader-gemini, line 208). A person who changes the list or this file and ci.yml in
    one commit is read by the reader of that commit and by nothing here. And the other jobs: in kernel-delta and ku-delta the steps before the verdict test the
    instrument that gives it, so a red there SHOULD stop the verdict."""
    try:
        import yaml
    except ImportError:
        return ["check 16 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    doc = yaml.safe_load(text) or {}
    ROOT, JOB, FIRST, UPLOAD = _whole()
    job = (doc.get("jobs") or {}).get("build")
    if not isinstance(job, dict):
        return ["check 16: ci.yml has no job `build`, so nothing says that its steps report (renamed? name the new job)"]
    out = [f"check 16: at the root of ci.yml {w} (WHOLE): it can turn off or excuse every step of every job at once"
           for w in _differs({k: v for k, v in doc.items() if k != "jobs"}, ROOT)]
    out += [f"check 16: on the job `build` {w} (WHOLE): it can end, excuse or never start every step at once"
            for w in _differs({k: v for k, v in job.items() if k != "steps"}, JOB)]
    if not re.search(r"(?m)^on:", text):
        out.append("check 16: ci.yml has no line `on:` at its left edge. PyYAML reads `yes:` and `true:` as the same key, and GitHub does not")
    for k, j in doc["jobs"].items():
        if k == "build" or not isinstance(j, dict):
            continue
        if j.get("name") == "build":
            out.append(f"check 16: the job `{k}` has the name `build`: its green stands beside the red of the real one")
        own, c = "ci-${{ github.workflow }}-%s-" % k, j.get("concurrency")
        if c and not str(c.get("group") if isinstance(c, dict) else c).startswith(own):
            out.append(f"check 16: the job `{k}` stands in the group {str(c)[:90]!r}, which does not begin with {own!r}: in the group of `build` it can cancel it")
    steps = [st if isinstance(st, dict) else {} for st in job.get("steps") or []]
    name = lambda st: str(st.get("name") or st.get("uses") or str(st.get("run", "")).split("\n")[0])
    n = len(FIRST)
    for i, want in enumerate(FIRST):
        out += [f"check 16: `build` step {i + 1} is not {name(want)[:60]!r} as WHOLE has it: {w}. A red there, or a build that is skipped or excused, "
                f"skips every step after it; a gate goes AFTER the build" for w in _differs(steps[i] if i < len(steps) else {}, want)]
    later = steps[n:]
    names = [name(st) for st in later]
    ran = []
    for i, st in enumerate(later, n + 1):
        nm = name(st); want = OWN_IF.get(nm, EVERY_STEP_IF); got = st.get("if"); at = f"`build` step {i} ({nm[:60]!r}) "
        if got != want:
            out.append(at + f"has `if:` {got!r}, not {want!r}: "
                       + ("after any red before it the step is SKIPPED, and its own red is not in the run"
                          if got is None or not re.search(r"cancelled\(\)|always\(\)|failure\(\)", str(got))
                          else "a condition that this check does not know; name it in OWN_IF with its reason"))
        if names.count(nm) > 1:
            out.append(f"`build` step {i}: {names.count(nm)} steps have the name {nm[:60]!r}, so one can hide behind the other's row here")
        if nm == TABLES:
            out += [at + f"is excused, so it is this upload and nothing else: {w} (WHOLE)" for w in _differs(st, UPLOAD)]
            continue
        may = STEP_KEYS | (CENSUS_KEYS if nm == CENSUS else set())
        if "run" in st:
            out += [at + w for w in _run_reports(nm, str(st["run"]), st.get("shell"))]
            if nm not in SCRIPTS and "${{" in str(st["run"]):
                out.append(at + "has a `${{` in its `run:`, if only in a comment: GitHub puts its value there before the shell reads the line, and a value can hold a line of its own")
            may |= {"shell"}                    # read by _run_reports, to the letter
            ran += every_command.lines(str(st["run"])) if nm not in SCRIPTS else []
        else:
            out.append(at + "has no `run:`: what an action does with a red is not to be read here")
        for k in sorted(set(map(str, st)) - may):
            out.append(at + f"has the key `{k}`, which is not allowed there: "
                       + ("its red would leave the job green" if k == "continue-on-error" else "name it in this check with its reason"))
        if nm in SCRIPTS and step_sha(st) != SCRIPTS[nm][0]:
            out.append(at + f"is a script and is not the one that was read: its hash is {step_sha(st)}, and SCRIPTS has {SCRIPTS[nm][0]}. Read what "
                       f"changed (can a line hide or excuse a red?), then move the hash")
    for table, rows in (("OWN_IF", OWN_IF), ("SCRIPTS", SCRIPTS), ("SIDE_BY_SIDE", SIDE_BY_SIDE)):
        out += [f"check 16: {table} names a step that `build` does not have after its build: {nm!r}" for nm in rows if nm not in names]
    if BLIND in names and [x for x, st in zip(names, later) if st.get("id") == "vacuity"] != [CENSUS] or CENSUS in names and BLIND in names and names.index(BLIND) != names.index(CENSUS) + 1:
        out.append("check 16: BLIND reads `steps.vacuity.outcome`, so the census step must have the id `vacuity` and stand just before it: else BLIND never runs")
    return out + _against_the_list(ran, commands() if listed is None else listed)


def _plain_commands(text):
    import yaml
    return [c for st in yaml.safe_load(text)["jobs"]["build"]["steps"][len(_whole()[2]):] if "run" in st and st.get("name") not in SCRIPTS
            for c in every_command.lines(str(st["run"]))]


GATE_SCRIPT = re.compile(r"scripts/check_[\w-]+\.(?:py|sh)|hwprobe/mk_\w*anchors\w*\.py")
# The gates that no workflow runs, each with the script that does; a row whose script does not name the gate is red.
RUN_ELSEWHERE = {
    "scripts/check_driver_cr4.py": "scripts/run_differential.sh",           # it asks the oracle, and a runner has none
    "scripts/check_oracle_revision.sh": "scripts/run_differential.sh",      # the same
}


def check_gates_are_run(flows, gates, read):
    """17. EVERY GATE SCRIPT OF THIS TREE IS RUN BY A WORKFLOW (D690, row 445). `scripts/check_*` and `hwprobe/mk_*anchors*.py` are taken from
    the disk, not from a list, so a gate that is written and never wired is red, and so is the step of one taken out of its workflow or turned
    into `true`. `flows` is {file: text} of .github/workflows, `gates` the scripts, `read(path)` a script's text or None.
    What stands between quotes or behind `echo` is no run of it, nor is a job or a step with `if: false` (D697).
    ⛔ NOT READ: with which words the gate is run, on which event, under which other condition, or whether its red reaches anything (check 16 reads
    that of `build` alone); a gate whose name is not of these two shapes (scripts/ci_commands.txt has those of `build`)."""
    try:
        import yaml
    except ImportError:
        return ["check 17 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    if len(gates) < 2 or not flows:
        return [f"check 17: it found {len(gates)} gate script(s) and {len(flows)} workflow(s), so it read nothing"]
    ran, never = set(), lambda x: re.fullmatch(r"(?i)false|\$\{\{\s*false\s*\}\}", str((x or {}).get("if", "")).strip())
    for text in flows.values():
        for job in ((yaml.safe_load(text) or {}).get("jobs") or {}).values():
            for st in [] if never(job) else (job or {}).get("steps") or []:
                for ln in [] if never(st) else every_command.lines(str((st or {}).get("run", ""))):
                    ln = re.sub(r"""'[^']*'|"[^"]*\"""", "''", ln)
                    ln = ";".join(x for x in re.split(r"&&|\|\||[;|&(]", ln) if not re.match(r"\s*(?:echo|printf|true|:)(?:\s|$)", x))
                    ran |= set(re.findall(r"(?:(?:^|[\s;&|(])(?:python3|bash)\s+|(?:^|[\s;&|(])\./)(%s)(?![\w.-])" % GATE_SCRIPT.pattern, ln))
    out = [f"check 17: `{g}` is a gate and no workflow runs it: a gate that nobody runs says nothing. Give it a step, or a row in RUN_ELSEWHERE"
           for g in sorted(gates) if g not in ran and g not in RUN_ELSEWHERE]
    for g, by in RUN_ELSEWHERE.items():
        if g not in gates or g in ran:
            out.append(f"check 17: RUN_ELSEWHERE names `{g}`, which " + ("a workflow runs" if g in ran else "is not there") + ": take its row out")
        elif not any(g in ln for ln in every_command.lines(read(by) or "")):
            out.append(f"check 17: RUN_ELSEWHERE says that `{by}` runs `{g}`, and it does not name it")
    return out


# The hash of each job, and of what stands beside the jobs, of every workflow (D701).
JOBS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci_jobs.txt")
JOBS_HEAD = ("# scripts/ci_jobs.txt -- the hash of each job of each workflow, and of the workflow beside its jobs, as a person last read it (check 18, D701).\n"
             "# Written by `check_ci_shards.py --write-commands`. A line that moves: read that job's diff first. Can a red be hidden, skipped or excused now?\n")


def job_shas(flows):
    """{"ci.yml build": hash} of the workflows. ⛔ BaseLoader: each word stays as it is written, so `yes:` is not `on:` and `1` is not `true`, as they are to GitHub."""
    import yaml
    out = {}
    for f, text in flows.items():           # the lines that are no comment, as text: a key that stands twice, an anchor and an empty value are lost in the parse (line 221)
        out[f"{f} (its text)"] = step_sha([ln.rstrip() for ln in text.split("\n") if ln.strip() and not ln.lstrip().startswith("#")])
        doc = yaml.load(text, Loader=yaml.BaseLoader)
        doc = doc if isinstance(doc, dict) else {"": doc}
        jobs = doc.get("jobs") if isinstance(doc.get("jobs"), dict) else {}
        out.update({f"{f} {k}": step_sha(j) for k, j in jobs.items()})
        out[f"{f} (beside the jobs)"] = step_sha({k: v for k, v in doc.items() if k != "jobs" or not jobs})
    return out


def sealed_jobs(path=JOBS):
    """{"ci.yml build": hash} of ci_jobs.txt, or None if there is none."""
    if not os.path.isfile(path):
        return None
    return dict(ln.rsplit(" ", 1) for ln in open(path, encoding="utf-8").read().split("\n") if ln and ln[0] != "#")


def check_jobs_are_sealed(flows, want):
    """18. NO JOB OF A WORKFLOW CHANGES IN ONE FILE ALONE (D701, row 445). Checks 1 to 17 each know a shape, and three rounds of readers each found the
    next one: a job named `${{ 'build' }}`, an upload moved before the step that makes its files, `skip: 'true'` in the gate of the shards, `if: false`
    on any other job (reader-gemini, line 216). So the whole of each job has a hash in scripts/ci_jobs.txt, the order of its steps in it, and an edit is
    made in two files or is red.
    ⛔ NOT READ: what the edit does. The hash says that somebody wrote it again, and the reader of that commit reads the job's diff. A comment
    of YAML on a line of its own is in no hash (one behind a key or inside a `run:` is), nor is a setting at GitHub."""
    try:
        import yaml                                                                                                 # noqa: F401
    except ImportError:
        return ["check 18 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    if not want:
        return ["check 18: scripts/ci_jobs.txt is not there or is empty: a REFUSAL, not a pass. Nothing says what the jobs were when they were read"]
    got = job_shas(flows)
    again = "Can it hide, skip or excuse a red? Then write the hash again: check_ci_shards.py --write-commands"
    out = [f"check 18: `{k}` is not the one that was read ({got[k]}, and scripts/ci_jobs.txt has {want[k]}). Read its diff. {again}" for k in sorted(set(got) & set(want)) if got[k] != want[k]]
    out += [f"check 18: `{k}` has no line in scripts/ci_jobs.txt. Read it. {again}" for k in sorted(set(got) - set(want))]
    out += [f"check 18: scripts/ci_jobs.txt has `{k}`, and it is gone: whatever it asked is asked no more. If that is meant, write the list again: check_ci_shards.py --write-commands" for k in sorted(set(want) - set(got))]
    return out


SELFTESTS = "cost-gate-selftests"
SELFTESTS_GREEN = {"name": "The self-tests of the cost gates are green in this run", "if": "${{ !cancelled() }}", "timeout-minutes": 5,
                   "run": 'test "${{ needs.%s.result }}" = success' % SELFTESTS}


def check_nothing_waits_behind_the_shards(text):
    """19. A JOB THAT WAITS FOR A MEASURING SHARD ASKS NOTHING THAT COULD HAVE BEEN ASKED BEFORE IT (D705, row 451). D474 put `kernel-delta` behind its
    shards with eleven steps in it that need no reading. A red there had come in six minutes; it came after 3.3 to 6.6 hours then, and the verdict was skipped behind it.
    So in a job whose `needs` names a `*-shard` job each line that runs a script reads the shards' readings (`--sharded-verdict`), and the job
    needs SELFTESTS and ends with the step that is red if SELFTESTS was not green: its own green still says that its tools were driven.
    ⛔ NOT READ: a job that waits for such a job in its turn; whether SELFTESTS asks each tool (scripts/ci_jobs.txt has its hash)."""
    try:
        import yaml
    except ImportError:
        return ["check 19 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    jobs, out, n = (yaml.safe_load(text) or {}).get("jobs") or {}, [], 0
    for jn, job in jobs.items():
        needs = (job or {}).get("needs") or []
        needs = [needs] if isinstance(needs, str) else needs
        if not any(x.endswith("-shard") for x in needs):
            continue
        n, steps = n + 1, job.get("steps") or []
        for st in steps:
            for ln in every_command.lines(str(st.get("run", ""))):
                if re.search(r"\bscripts/[\w-]+\.(?:py|sh)\b", ln) and "--sharded-verdict" not in ln:
                    out.append(f"check 19: `{jn}` waits for its shards and then runs `{ln.strip()[:90]}`, which reads none of their readings: hours late, and its red hides the verdict. Its place is `{SELFTESTS}`")
        if SELFTESTS not in needs or not steps or _differs(steps[-1], SELFTESTS_GREEN):
            out.append(f"check 19: `{jn}` does not need `{SELFTESTS}` or does not end with the step that reads its result: it can be green when its own tools failed their self-tests, or hide its verdict behind them")
    if not n:
        out.append("check 19: no job of ci.yml waits for a `*-shard` job, so it read nothing")
    if not isinstance(jobs.get(SELFTESTS), dict) or jobs[SELFTESTS].get("needs"):
        out.append(f"check 19: `{SELFTESTS}` is not there, or waits for another job")
    return out


def _flows_and_gates():
    top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    def read(p):
        p = os.path.join(top, *p.split("/"))
        return open(p, encoding="utf-8").read() if os.path.isfile(p) else None
    flows = sorted(f for f in os.listdir(os.path.join(top, ".github", "workflows")) if re.search(r"\.ya?ml$", f))
    gates = sorted(g for d in ("scripts", "hwprobe") for g in (f"{d}/{f}" for f in os.listdir(os.path.join(top, d))) if GATE_SCRIPT.fullmatch(g))
    return {f: read(".github/workflows/" + f) for f in flows}, gates, read


VERDICT_SHA_EXPR = "${{ github.event.pull_request.head.sha || github.sha }}"


def check_verdict_publication(text):
    """13. A CHECK RUN THIS WORKFLOW PUBLISHES LANDS ON THE COMMIT ITS READER LOOKS AT (D514, 2026-12-08).

    On a pull_request run GITHUB_SHA is the MERGE commit (refs/pull/N/merge), and no PR page shows a check on it.
    Measured: #244's run 47982677799 published `kernel-delta-redfirst verdict` (success) on fd5a50a, the merge of
    its head 4b8bf32 into 525cc07, and 4b8bf32 carried no check of that name. So a NEUTRAL (UNMEASURED, D224 part 3)
    on a PR was invisible on the PR, with its job green. Every step whose `run` POSTs to check-runs takes `head_sha`
    from its own env `VERDICT_SHA`, the PR's head with `github.sha` the fallback: on push and dispatch that IS the
    commit run, which is what `preflight.sh` reads on master. Zero publishing steps is a finding too: the verdict
    `preflight.sh` reads would be published nowhere.

    ⛔ WHAT IT DOES NOT READ, printed on the clean line too (kent's LOW 2 on #253): only ci.yml, and only its `run:`
    steps. A `uses:` step that publishes (actions/github-script and the like) or a publisher in another workflow is
    not read. At D514 the repository's one publisher is this ci.yml `run:` step (every workflow grepped for check-runs).
    ⛔ NOR CONDITIONS, AND NOR WHERE IT RUNS (kent's NOTE 1 on #253's delta, row 219): a step's or a job's `if:` is
    not read, so a publisher that never runs (`if: false` on its job, driven: still clean) passes; and this check
    runs in `build`, which no branch protection requires, so its red blocks no merge."""
    try:
        import yaml
    except ImportError:
        return ["check 13 COULD NOT RUN: PyYAML is not installed — a REFUSAL, not a pass"]
    d = yaml.safe_load(text)
    jobs = (d.get("jobs") if isinstance(d, dict) else None) or {}
    out, n = [], 0
    for jn, job in jobs.items():
        for i, stp in enumerate((job or {}).get("steps") or []):
            run = str((stp or {}).get("run", ""))
            if "/check-runs" not in run:
                continue
            n += 1
            where = f"`{jn}` step {i + 1} ({stp.get('name', 'unnamed')})"
            shas = re.findall(r'head_sha=("?)([^"\s\\]+)\1', run)
            if not shas:
                out.append(f"{where} POSTs a check run with no head_sha=: the check lands on nothing a reader names")
            for _q, v in shas:
                if v != "${VERDICT_SHA}":
                    out.append(f"{where} publishes on head_sha={v}, not ${{VERDICT_SHA}}: on a pull_request run "
                               f"GITHUB_SHA is the merge commit, which the PR never shows")
            got = str((stp.get("env") or {}).get("VERDICT_SHA", "")).strip()
            if got != VERDICT_SHA_EXPR:
                out.append(f"{where}'s env VERDICT_SHA is {got or 'absent'!r}, not {VERDICT_SHA_EXPR!r}: without the "
                           f"PR head it lands on the merge commit; without the fallback a push run has no sha")
    if n == 0:
        out.append("no step POSTs a check run: the redfirst verdict (D224 part 3) that preflight.sh reads is "
                   "published nowhere")
    return out


def _plan_n(path=None):
    """The shard plan's N (kernel-delta's, or the plan at `path`), or a string naming why it could not be read."""
    try:
        import kernel_cost
        return kernel_cost.read_shard_plan(path)[0] if path else kernel_cost.read_shard_plan()[0]
    except Exception as e:      # a plan that cannot be read is reported by check 12, never skipped
        return f"{type(e).__name__}: {e}"


def check_plans_populated(sides, plans):
    """15. D550 (2026-12-12): every shard of each plan holds a module of the BASE tree and of the HEAD tree. A shard that
    holds only modules the change ADDS refuses on its first base pass (run 48758446075: kernel-delta-shard (2) held
    Tests.AnchorsEvexDown alone and ended in 30 seconds with rc 2), and the verdict then refuses hours later. `sides` is
    {"base": modules, "head": modules}, or a string naming why the trees could not be read; `plans` is [(label, n,
    {module: shard}) or (label, a string naming why the plan could not be read)]. A REFUSAL when either is missing."""
    if isinstance(sides, str):
        return [f"check 15 COULD NOT RUN: {sides} — a REFUSAL, not a pass"]
    out = []
    for p in plans:
        if len(p) == 2:
            out.append(f"check 15 COULD NOT RUN for {p[0]}: {p[1]} — a REFUSAL, not a pass")
            continue
        import kernel_delta
        out += [f"check 15: {p[0]}'s plan: {x}" for x in kernel_delta.plan_population_problems(p[1], p[2], sides)]
    return out


def _trees_and_plans():
    """Check 15's two inputs from this clone: the trees `kernel_delta.resolve_base` compares, and the two plans."""
    import kernel_cost
    import kernel_delta
    try:
        base = kernel_delta.resolve_base("HEAD")
        sides = {"base": kernel_delta.modules_at(base), "head": kernel_delta.modules_at("HEAD")}
        print(f"check 15 reads the base tree at {base[:9]} ({len(sides['base'])} modules) and HEAD's "
              f"({len(sides['head'])})")
    except SystemExit:
        sides = "the base of this change cannot be resolved in this clone (kernel_delta.resolve_base refused)"
    plans = []
    for label, path in ((KD_SHARD_JOB, None), (KU_SHARD_JOB, KU_SHARD_PLAN)):
        try:
            plans.append((label, *(kernel_cost.read_shard_plan(path) if path else kernel_cost.read_shard_plan())))
        except (OSError, ValueError) as e:
            plans.append((label, f"{type(e).__name__}: {e}"))
    return sides, plans


def _skip_seam_selftest():
    """Drive checks 5-8 both ways.  A gate watched only passing has been probed
    for NOISE and not for SILENCE, and an arm that cannot fire is
    indistinguishable from one that found nothing."""
    import copy, yaml
    base_text = open(os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        ".github", "workflows", "ci.yml"), encoding="utf-8").read()
    base = yaml.safe_load(base_text)
    red = 0
    arms = []

    def arm(name, text, expect_finding, needle=None, check=check_skip_seam):
        nonlocal red
        out = check(text if isinstance(text, str) else yaml.safe_dump(text))
        got = len(out) > 0
        ok = (got == expect_finding) and (needle is None or any(needle in o for o in out))
        arms.append(name)
        print(("  v " if ok else "  x ") + name + ("" if ok else f"   -> {out}"))
        if not ok:
            red += 1

    print("check_ci_shards --selftest (checks 5-8, the CI-3 skip seam)")
    # CONTROL FIRST.  If the live file does not pass, every plant below is
    # uninterpretable.
    arm("control: the REAL ci.yml passes the skip-seam checks", base_text, False)

    # The sentence of the CLEAN line on the other jobs' limits (reader-gemini's line 334: no arm asked it, and with its two halves exchanged all was green).
    says = lambda b, n: "ends CANCELLED and names no step: " + b + "; NOT BOUNDED, declared: " + n
    lim = lambda what, jobs, b, n: arm("job_limits: " + what, jobs if isinstance(jobs, str) else {"jobs": jobs}, True, says(b, n) + "\x00",
                                       check=lambda t: [job_limits(t) + "\x00"])
    lim("a job with a limit and a job with none", {"a": {"timeout-minutes": 5}, "b": {}}, "a 5", "b")
    lim("a capped job is named by neither half", {CAPPED_JOBS[0]: {"timeout-minutes": 5}, "b": {"timeout-minutes": 1}}, "b 1", "none")
    lim("what is no number of minutes is no limit", {"a": {"timeout-minutes": False}, "b": {"timeout-minutes": 0}, "c": {"timeout-minutes": ""},
                                                    "d": {"timeout-minutes": True}, "e": {"timeout-minutes": "${{ 5 }}"}}, "none", "a, b, c, d, e")
    lim("a job with nothing in it", {"a": None}, "none", "a")
    lim("a file with no jobs", "name: x\n", "none", "none")
    lim("an empty file", "", "none", "none")

    d = copy.deepcopy(base); d["jobs"]["selftest"]["if"] = \
        "needs.selftest-gate.outputs.skip == 'true'"
    arm("⛔ PLANT: an INVERTED if: is caught and NAMED as inverted", d, True, "INVERTED")

    d = copy.deepcopy(base); d["jobs"]["selftest"].pop("if", None)
    arm("PLANT: a missing if: is caught (the gate could never skip)", d, True, "no `if:`")

    for v in (False, True):
        d = copy.deepcopy(base); d["jobs"]["selftest"]["if"] = v
        arm(f"PLANT: the shards' own `if: {str(v).lower()}` is named as it stands", d, True, f"`if:` is '{v}'")
    d = copy.deepcopy(base); d["jobs"].pop("selftest-gate"); d["jobs"]["selftest"].update({"if": False, "needs": []})
    arm("PLANT: the shards with `if: false` and no gate job", d, True, "no `selftest-gate` job")

    d = copy.deepcopy(base); d["jobs"]["selftest"].pop("needs", None)
    arm("PLANT: a missing needs: is caught (the expression cannot resolve)", d, True, "needs")

    # D777: the job that builds the shards' binary, and what would skip it
    for what, change in (("an `if:` of its own", lambda j: j["build-diff"].update({"if": "github.event_name == 'pull_request'"})),
                         ("the shards' `if:` turned round", lambda j: j["build-diff"].update({"if": "needs.selftest-gate.outputs.skip == 'true'"})),
                         ("`if: 'false'`", lambda j: j["build-diff"].update({"if": "false"})),
                         ("`if: false`, which YAML reads as no text", lambda j: j["build-diff"].update({"if": False})),
                         ("`if: 0`", lambda j: j["build-diff"].update({"if": 0})),
                         ("another job to wait for", lambda j: j["build-diff"].update({"needs": ["selftest-gate", "build"]})),
                         ("the shards' `if:` and no gate to ask", lambda j: j["build-diff"].pop("needs")),
                         ("no job of that name", lambda j: j.pop("build-diff"))):
        d = copy.deepcopy(base); change(d["jobs"])
        arm(f"PLANT: the job that the shards wait for has {what}", d, True, "`selftest` waits for `build-diff`")
    d = copy.deepcopy(base); d["jobs"]["build-diff"].pop("if"); d["jobs"]["build-diff"].pop("needs")
    arm("CONTROL: that job with no `if:` and no `needs:` runs always, and is legal", d, False)

    d = copy.deepcopy(base)
    for stp in d["jobs"]["selftest-gate"]["steps"]:
        if "checkout" in str(stp.get("uses", "")):
            stp["with"] = {"fetch-depth": 1}
    arm("PLANT: fetch-depth 1 on the gate is caught (always-MEASURE, silently)", d, True,
        "fetch-depth: 0")

    d = copy.deepcopy(base)
    d["jobs"]["selftest-gate"]["steps"] = [
        x for x in d["jobs"]["selftest-gate"]["steps"]
        if "--decide" not in str(x.get("run", ""))]
    arm("PLANT: a gate that never runs --decide is caught", d, True, "--decide")

    d = copy.deepcopy(base)
    d["jobs"]["selftest-gate"]["steps"] = [
        x for x in d["jobs"]["selftest-gate"]["steps"]
        if "--selftest" not in str(x.get("run", ""))]
    arm("PLANT: a gate that does not prove itself first is caught", d, True, "--selftest")

    # ⭐ AND THE OTHER DIRECTION: removing the gate ENTIRELY is legal (the old,
    # unconditional world) -- but only if the dangling `if:` goes with it.
    d = copy.deepcopy(base); d["jobs"].pop("selftest-gate")
    arm("⭐ PLANT: no gate job + a dangling if: is caught", d, True, "cannot resolve")
    d = copy.deepcopy(base); d["jobs"].pop("selftest-gate")
    d["jobs"]["selftest"].pop("if", None); d["jobs"]["selftest"].pop("needs", None)
    arm("⭐ CONTROL: no gate job AND no if: is LEGAL — the unconditional world passes",
        d, False)

    # ── 9. THE WORKFLOW-LEVEL GROUP, both ways (2026-10-29).
    arm("control 9: the REAL ci.yml carries the run-level group", base_text, False,
        check=check_run_concurrency)
    d = copy.deepcopy(base); d.pop("concurrency", None)
    arm("PLANT 9: no workflow-level group is caught (master's file before 2026-10-29)", d, True,
        "no workflow-level", check=check_run_concurrency)
    d = copy.deepcopy(base); d["concurrency"]["cancel-in-progress"] = True
    arm("⛔ PLANT 9: cancel-in-progress: true is caught and named as cancelling MASTER", d, True,
        "MASTER run", check=check_run_concurrency)
    d = copy.deepcopy(base); d["concurrency"]["group"] = "ci-run-${{ github.ref }}"
    arm("PLANT 9: a group not keyed by run_id off pull_request is caught", d, True,
        "run_id", check=check_run_concurrency)

    # ── 10. THE CLOSE WORKFLOW, both ways (D370, 2026-10-30).
    close_path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), CLOSE_WORKFLOW)
    close_text = open(close_path, encoding="utf-8").read() if os.path.exists(close_path) else None
    c10 = lambda ci, cl: (lambda _t: check_close_group(ci, cl))
    arm("control 10: the REAL ci-close.yml joins the REAL ci.yml's group", base_text, False,
        check=c10(base_text, close_text))
    if close_text is not None:
        cbase = yaml.safe_load(close_text)
        dump = lambda x: yaml.safe_dump(x, sort_keys=False)
        arm("PLANT 10: no close workflow is caught (master's tree before D370)", base_text, True,
            "no .github", check=c10(base_text, None))
        cd = copy.deepcopy(cbase); cd["concurrency"]["group"] = "ci-refs/pull/${{ github.event.pull_request.number }}/merge"
        arm("PLANT 10: a group prefix that differs from ci.yml's is caught", base_text, True,
            "cancel nothing", check=c10(base_text, dump(cd)))
        cd = copy.deepcopy(cbase); cd["concurrency"]["group"] = "ci-run-${{ github.ref }}"
        arm("⛔ PLANT 10: D370's group (github.ref: the base branch on a MERGED close) is caught and named",
            base_text, True, "base branch", check=c10(base_text, dump(cd)))
        cd = copy.deepcopy(cbase); cd["concurrency"]["group"] = "ci-run-${{ github.ref_name }}"
        arm("PLANT 10: github.ref_name is not the github.ref finding (D468 d), only a group that cancels nothing",
            base_text, True, "cancel nothing", check=c10(base_text, dump(cd)))
        arm("PLANT 10: …and its text does NOT name the base branch", base_text, False,
            check=lambda _t: [f for f in c10(base_text, dump(cd))(None) if "base branch" in f])
        cd = copy.deepcopy(cbase); cd["concurrency"]["group"] = "ci-run-${{ github.head_ref }}"
        arm("PLANT 10: a group keyed on head_ref (not ci.yml's ref) is caught", base_text, True,
            "cancel nothing", check=c10(base_text, dump(cd)))
        cd = copy.deepcopy(base); cd["concurrency"]["group"] = \
            "ci-${{ github.event_name == 'pull_request' && github.ref || github.run_id }}"
        arm("PLANT 10: ci.yml's prefix moving without the close workflow is caught", base_text, True,
            "cancel nothing", check=c10(dump(cd), close_text))
        cd = copy.deepcopy(cbase); cd[True if True in cd else "on"]["pull_request"]["types"] = ["opened", "closed"]
        arm("⛔ PLANT 10: a trigger type besides closed is caught and named", base_text, True,
            "every open or push", check=c10(base_text, dump(cd)))
        cd = copy.deepcopy(cbase); cd[True if True in cd else "on"]["push"] = {"branches": ["master"]}
        arm("⛔ PLANT 10: a second trigger event is caught", base_text, True,
            "pull_request alone", check=c10(base_text, dump(cd)))
        cd = copy.deepcopy(cbase); cd["concurrency"]["cancel-in-progress"] = False
        arm("PLANT 10: cancel-in-progress false is caught", base_text, True,
            "not true", check=c10(base_text, dump(cd)))
        cut = close_text.replace("closed PR ${{", "closed #${{", 1)
        arm("PLANT 10: a ' #' in the echo (YAML cuts the command there) is caught", base_text, True,
            "quotes", check=c10(base_text, cut))
        cd = copy.deepcopy(cbase); cd["permissions"] = {"actions": "write"}
        arm("PLANT 10: a permission grant is caught", base_text, True,
            "needs none", check=c10(base_text, dump(cd)))

    # ── 11. THE CAP IS A NAMED RED (D477), both ways. Every plant is derived from the real file, never typed.
    arm("control 11: the REAL ci.yml bounds every step of every capped job", base_text, False,
        check=check_step_timeouts)

    def longest(job):      # the step with the largest budget: the one that measures
        return max(job["steps"], key=lambda s: s.get("timeout-minutes") if type(s.get("timeout-minutes")) is int else 0)

    for jn in CAPPED_JOBS:
        if jn not in base.get("jobs", {}):
            continue        # control 11 has already named it
        d = copy.deepcopy(base); longest(d["jobs"][jn]).pop("timeout-minutes", None)
        arm(f"PLANT 11: `{jn}`'s measuring step with no timeout is caught", d, True,
            "no positive integer", check=check_step_timeouts)
    jn = CAPPED_JOBS[0]
    d = copy.deepcopy(base); d["jobs"][jn]["timeout-minutes"] = GH_CAP_MIN - 1
    arm("⛔ PLANT 11: a JOB-level timeout (it ends CANCELLED) is caught and named", d, True,
        "JOB-level", check=check_step_timeouts)
    d = copy.deepcopy(base); j = d["jobs"][jn]; s = longest(j)
    s["timeout-minutes"] = s.get("timeout-minutes", 0) + STEP_BUDGET_MIN + 1 - sum(x.get("timeout-minutes", 0) for x in j["steps"])
    arm(f"PLANT 11: steps summing to {STEP_BUDGET_MIN + 1} are caught", d, True, "sum to", check=check_step_timeouts)
    d = copy.deepcopy(base); j = d["jobs"][jn]; s = longest(j)
    s["timeout-minutes"] = s.get("timeout-minutes", 0) + STEP_BUDGET_MIN - sum(x.get("timeout-minutes", 0) for x in j["steps"])
    arm(f"CONTROL 11: steps summing to exactly {STEP_BUDGET_MIN} pass (the boundary)", d, False,
        check=check_step_timeouts)
    d = copy.deepcopy(base); longest(d["jobs"][jn])["timeout-minutes"] = "${{ 300 }}"
    arm("PLANT 11: an expression (its sum cannot be checked) is caught", d, True,
        "no positive integer", check=check_step_timeouts)
    d = copy.deepcopy(base); longest(d["jobs"][jn])["timeout-minutes"] = True
    arm("PLANT 11: YAML `true` (a bool, which Python counts as an int) is caught", d, True,
        "no positive integer", check=check_step_timeouts)
    d = copy.deepcopy(base); longest(d["jobs"][jn])["timeout-minutes"] = 0
    arm("PLANT 11: a zero timeout is caught", d, True, "no positive integer", check=check_step_timeouts)
    d = copy.deepcopy(base); d["jobs"][jn + "-renamed"] = d["jobs"].pop(jn)
    arm("⛔ PLANT 11: a capped job renamed away is caught, not read as clean", d, True,
        "has no job", check=check_step_timeouts)

    # ── 12 (D502): kernel-delta's matrix, its /N and the plan's @shards N.
    n0 = _plan_n()
    c12 = lambda t: check_kernel_delta_shards(t, n0)
    arm("CONTROL 12: the REAL ci.yml and the REAL plan agree", base_text, False, check=c12)
    if isinstance(n0, int):
        d = copy.deepcopy(base); d["jobs"][KD_SHARD_JOB]["strategy"]["matrix"]["shard"] = list(range(1, n0))
        arm("⛔ PLANT 12: a matrix one SHORTER than the plan is caught (a shard no job reads)", d, True,
            "read by no job", check=c12)
        d = copy.deepcopy(base)
        for stp in d["jobs"][KD_SHARD_JOB]["steps"]:
            if "kernel_delta.py" in str(stp.get("run", "")):
                stp["run"] = stp["run"].replace(f"/{n0} ", f"/{n0 + 1} ")
        arm("PLANT 12: a /N the plan does not hold is caught", d, True, "plan holds", check=c12)
        d = copy.deepcopy(base)
        for stp in d["jobs"][KD_SHARD_JOB]["steps"]:
            if "kernel_delta.py" in str(stp.get("run", "")):
                stp["run"] = stp["run"].replace("${{ matrix.shard }}/", "1/")
        arm("PLANT 12: a LITERAL k is caught", d, True, "LITERAL", check=c12)
        arm("⛔ PLANT 12: the plan widened and ci.yml not (Z1's seam) is caught", base_text, True, "not 1..",
            check=lambda t: check_kernel_delta_shards(t, n0 + 1))
        d = copy.deepcopy(base); d["jobs"][KD_SHARD_JOB + "-renamed"] = d["jobs"].pop(KD_SHARD_JOB)
        arm("PLANT 12: the job renamed away is caught, not read as clean", d, True, "has no job", check=c12)
    arm("PLANT 12: an unreadable plan is a refusal, not a pass", base_text, True, "could not be read",
        check=lambda t: check_kernel_delta_shards(t, "ValueError: no `@shards N` line"))

    # ── 14 (D548): ku-delta's matrix, its /N and ITS plan's @shards N — check 12's test on ku's job, script, plan.
    u0 = _plan_n(KU_SHARD_PLAN)
    c14 = lambda t, n=u0: check_kernel_delta_shards(t, n, job=KU_SHARD_JOB, script="ku_delta.py", label="check 14")
    arm("CONTROL 14: the REAL ci.yml and the REAL ku plan agree", base_text, False, check=c14)
    arm("CONTROL 14: the ku plan is read as a number, not a refusal", base_text, False,
        check=lambda t: [] if isinstance(u0, int) and u0 > 1 else [f"ku plan N = {u0!r}"])
    if isinstance(u0, int):
        d = copy.deepcopy(base); d["jobs"][KU_SHARD_JOB]["strategy"]["matrix"]["shard"] = list(range(1, u0))
        arm("⛔ PLANT 14: a ku matrix one SHORTER than its plan is caught (a shard no job reads)", d, True,
            "read by no job", check=c14)
        d = copy.deepcopy(base)
        for stp in d["jobs"][KU_SHARD_JOB]["steps"]:
            if "ku_delta.py" in str(stp.get("run", "")):
                stp["run"] = stp["run"].replace(f"/{u0} ", f"/{u0 + 1} ")
        arm("PLANT 14: a ku /N its plan does not hold is caught", d, True, "plan holds", check=c14)
        d = copy.deepcopy(base)
        for stp in d["jobs"][KU_SHARD_JOB]["steps"]:
            if "ku_delta.py" in str(stp.get("run", "")):
                stp["run"] = stp["run"].replace("${{ matrix.shard }}/", "1/")
        arm("PLANT 14: a LITERAL k in ku's step is caught", d, True, "LITERAL", check=c14)
        arm("⛔ PLANT 14: the ku plan widened and ci.yml not is caught", base_text, True, "not 1..",
            check=lambda t: c14(t, u0 + 1))
        d = copy.deepcopy(base); d["jobs"][KU_SHARD_JOB + "-renamed"] = d["jobs"].pop(KU_SHARD_JOB)
        arm("PLANT 14: the ku shard job renamed away is caught, not read as clean", d, True, "has no job", check=c14)
        arm("⛔ PLANT 14: kernel-delta's plan N is NOT ku's (check 14 reads ku's own plan)", base_text, u0 != n0,
            "not 1..", check=lambda t: c14(t, n0))

    # ── 15 (D550): no shard of either plan is empty on the base tree or on the head tree.
    sides15, plans15 = _trees_and_plans()
    arm("CONTROL 15: the REAL plans over the REAL trees leave no shard empty", base_text, False,
        check=lambda t: check_plans_populated(sides15, plans15))
    arm("CONTROL 15: both trees and both plans are READ, not refused", base_text, False,
        check=lambda t: [] if isinstance(sides15, dict) and len(sides15["base"]) > 50 and len(plans15) == 2
        and all(len(p) == 3 for p in plans15) else [f"sides {type(sides15)}, plans {[len(p) for p in plans15]}"])
    if isinstance(sides15, dict) and all(len(p) == 3 for p in plans15):
        new_only = {"base": sides15["base"], "head": sides15["head"] | {"Tests.OnlyTheChangeAddsMe"}}
        for k in (0, 1):
            lab, n15, ex15 = plans15[k]
            wider = [(lab, n15 + 1, dict({m: __import__("kernel_cost").shard_of(m, n15, ex15) for m in sides15["head"]
                                          | sides15["base"]}, **{"Tests.OnlyTheChangeAddsMe": n15 + 1}))]
            arm(f"⛔ PLANT 15: {lab}'s plan with one more shard, holding only a module the change adds, is caught "
                f"(run 48758446075's shard 2)", base_text, True, f"shard {n15 + 1}/{n15 + 1} holds no module of the base",
                check=lambda t, w=wider: check_plans_populated(new_only, w))
    arm("PLANT 15: a tree that cannot be read is a REFUSAL, not a pass", base_text, True, "REFUSAL",
        check=lambda t: check_plans_populated("no base", plans15))
    arm("PLANT 15: a plan that cannot be read is a REFUSAL, not a pass", base_text, True, "REFUSAL",
        check=lambda t: check_plans_populated(sides15, [(KD_SHARD_JOB, "ValueError: no `@shards N` line")]))

    # ── 13 (D514): every check run lands on the PR's head, with github.sha the fallback.
    c13 = check_verdict_publication
    arm("CONTROL 13: the REAL ci.yml publishes its check runs on VERDICT_SHA", base_text, False, check=c13)
    pub = [(jn, i) for jn, j in base["jobs"].items() for i, stp in enumerate(j.get("steps") or [])
           if "/check-runs" in str(stp.get("run", ""))]
    arm("CONTROL 13: the REAL ci.yml has at least one publishing step for the plants to edit", base_text, False,
        check=lambda t: [] if pub else ["no publishing step found"])
    if pub:
        jn, i = pub[0]
        d = copy.deepcopy(base)
        d["jobs"][jn]["steps"][i]["run"] = d["jobs"][jn]["steps"][i]["run"].replace('${VERDICT_SHA}', '${GITHUB_SHA}')
        arm("⛔ PLANT 13: head_sha back on GITHUB_SHA (the merge commit on a PR) is caught", d, True, "merge commit",
            check=c13)
        d = copy.deepcopy(base)
        d["jobs"][jn]["steps"][i]["env"]["VERDICT_SHA"] = "${{ github.event.pull_request.head.sha }}"
        arm("PLANT 13: VERDICT_SHA with no github.sha fallback (a push run has no PR head) is caught", d, True,
            "fallback", check=c13)
        d = copy.deepcopy(base)
        d["jobs"][jn]["steps"][i]["env"].pop("VERDICT_SHA", None)
        arm("PLANT 13: VERDICT_SHA absent from the step's env is caught", d, True, "absent", check=c13)
        d = copy.deepcopy(base)
        d["jobs"][jn]["steps"][i]["run"] = d["jobs"][jn]["steps"][i]["run"].replace(' -f head_sha="${VERDICT_SHA}"', "")
        arm("PLANT 13: a check-run POST with no head_sha= is caught (kent's LOW 1 on #253)", d, True, "no head_sha=",
            check=c13)
        d = copy.deepcopy(base)
        d["jobs"][jn]["steps"][i]["run"] = "echo the publication removed"
        arm("⛔ PLANT 13: the only publishing step removed is caught (the verdict published nowhere)", d, True,
            "published nowhere", check=c13)

    # ── 16 (D685): every step of `build` after the tree is built reports. The plants are made from the real file.
    c16 = check_every_step_reports
    arm("CONTROL 16: the REAL ci.yml's `build` steps all report", base_text, False, check=c16)
    bs = lambda d: d["jobs"]["build"]["steps"]
    late = [i for i, st in enumerate(bs(base)) if st.get("if") == EVERY_STEP_IF]
    arm("CONTROL 16: the REAL ci.yml has steps for the plants to edit", base_text, False,
        check=lambda t: [] if len(late) > 1 else ["no step carries the condition"])
    for what, i in (("first", late[0]), ("last", late[-1])) if len(late) > 1 else ():
        d = copy.deepcopy(base); bs(d)[i].pop("if")
        arm(f"⛔ PLANT 16: the {what} such step with no condition is caught", d, True, "SKIPPED", check=c16)
    if late:
        d = copy.deepcopy(base); bs(d)[late[-1]]["if"] = "${{ steps.tree.outcome == 'success' }}"
        arm("⛔ PLANT 16: a condition with no status function (GitHub adds success()) is caught", d, True, "SKIPPED", check=c16)
        d = copy.deepcopy(base); bs(d)[late[-1]]["if"] = "${{ !cancelled() && false }}"
        arm("PLANT 16: a condition that never holds is caught", d, True, "does not know", check=c16)
        d = copy.deepcopy(base); bs(d).append({"name": "a new gate", "run": "true"})
        arm("⛔ PLANT 16: a new step at the end with no condition is caught", d, True, "a new gate", check=c16)
        d = copy.deepcopy(base); bs(d).append({"uses": "actions/upload-artifact@v4"})
        arm("PLANT 16: a new `uses:` step with no condition is caught", d, True, "upload-artifact", check=c16)
    d = copy.deepcopy(base)
    for st in bs(d):
        if st.get("id") == TREE_ID: st.pop("id")
    arm("⛔ PLANT 16: the build's id gone (every step skipped, the job green) is caught", d, True, "the key `id`: absent", check=c16)
    d = copy.deepcopy(base); [st.pop("id") for st in bs(d) if st.get("id") == TREE_ID]; bs(d)[0]["id"] = TREE_ID
    arm("⛔ PLANT 16: the id on a step that builds nothing is caught", d, True, "a gate goes AFTER the build", check=c16)
    # The reader's edits (reader-gemini, line 195): each was green in the first form of this check.
    tr = next((i for i, st in enumerate(bs(base)) if st.get("id") == TREE_ID), None)
    nth = lambda d, nm: next(st for st in bs(d) if st.get("name") == nm)
    def edit(what, needle, f):
        d = copy.deepcopy(base); f(d); arm("⛔ PLANT 16: " + what, d, True, needle, check=c16)
    if tr is not None and len(late) > 1 and {CENSUS, BLIND, TABLES} <= {st.get("name") for st in bs(base)}:
        edit("the build with an `if:` is caught", "the key `if`: ", lambda d: bs(d)[tr].update({"if": "${{ false }}"}))
        edit("the build with continue-on-error is caught", "the key `continue-on-error`: ", lambda d: bs(d)[tr].update({"continue-on-error": True}))
        edit("an `if:` on the job is caught", "on the job `build` the key `if`", lambda d: d["jobs"]["build"].update({"if": "${{ false }}"}))
        edit("continue-on-error on the job is caught", "on the job `build` the key `continue-on-error`", lambda d: d["jobs"]["build"].update({"continue-on-error": True}))
        edit("another timeout on the job is caught", "on the job `build` the key `timeout-minutes`", lambda d: d["jobs"]["build"].update({"timeout-minutes": 5}))
        edit("a gate moved before the build is caught", "a gate goes AFTER the build", lambda d: bs(d).insert(tr, {k: v for k, v in bs(d).pop(late[-1]).items() if k != "if"}))
        edit("a step that sets an excuse before the build is caught", "a gate goes AFTER the build", lambda d: bs(d)[0].update({"continue-on-error": True}))
        edit("a `needs:` on the job (another job's red skips it whole) is caught", "on the job `build` the key `needs`", lambda d: d["jobs"]["build"].update({"needs": "selftest-gate"}))
        edit("a `shell:` on a gate (no `-e`: only its last command counts) is caught", "and the shell 'bash {0}', not", lambda d: bs(d)[late[-1]].update({"shell": "bash {0}"}))
        edit("a step in the MIDDLE with no condition is caught", "SKIPPED", lambda d: bs(d)[late[len(late) // 2]].pop("if"))
        edit("a second step of BLIND's name is caught", "steps have the name", lambda d: bs(d).append({"name": BLIND, "if": OWN_IF[BLIND], "run": "true"}))
        edit("the census without its id is caught", "BLIND never runs", lambda d: nth(d, CENSUS).pop("id"))
        edit("BLIND before the census is caught", "BLIND never runs", lambda d: bs(d).insert(tr + 1, bs(d).pop(bs(d).index(nth(d, BLIND)))))
        edit("continue-on-error on a gate is caught", "its red would leave the job green", lambda d: bs(d)[late[-1]].update({"continue-on-error": True}))
        edit("a build that is only a comment is caught", "the key `run`: ", lambda d: bs(d)[tr].update({"run": "true  # lake build X86"}))
        edit("BLIND with another condition is caught", "does not know", lambda d: nth(d, BLIND).update({"if": "${{ always() && false }}"}))
        edit("two steps with the build's id are caught", "has the key `id`", lambda d: bs(d)[late[-1]].update({"id": TREE_ID}))
        edit("a job whose steps after the build are gone is caught", "command(s) of scripts/ci_commands.txt: ", lambda d: d["jobs"]["build"].update({"steps": [st for st in bs(d)[:tr + 1]] + [nth(d, BLIND), nth(d, TABLES)]}))
    # D688: each red COMMAND of a step
    runs = [i for i in late if "run" in bs(base)[i]]
    many = [i for i in runs if bs(base)[i].get("shell") == every_command.SHELL]; single = [i for i in runs if len(every_command.lines(bs(base)[i]["run"])) == 1 and bs(base)[i].get("name") not in SCRIPTS]
    arm("CONTROL 16: the REAL ci.yml has steps of many commands and of one", base_text, False, check=lambda t: [] if len(many) > 9 and len(single) > 9 and PINS in {st.get("name") for st in bs(base)} else [f"{len(many)}, {len(single)}"])
    if many and single and PINS in {st.get("name") for st in bs(base)}:
        more = lambda i, s: lambda d: bs(d)[i].update({"run": str(bs(d)[i]["run"]).rstrip("\n") + s})
        for what, i in (("first", many[0]), ("last", many[-1])):
            edit(f"the {what} step of many commands without the shell is caught", "a red command hides the ones after it", lambda d, i=i: bs(d)[i].pop("shell"))
        edit("the pins one at a time (seven minutes for two) are caught", "--jobs 4 {0}'", lambda d: nth(d, PINS).update({"shell": every_command.SHELL}))
        edit("side by side where nobody measured it is caught", "a red command hides", lambda d: bs(d)[many[0]].update({"shell": every_command.SHELL_JOBS % 4}))
        edit("the shell with another word is caught", "a red command hides", lambda d: bs(d)[many[0]].update({"shell": "bash -c 'python3 scripts/every_command.py {0} || true'"}))
        edit("a second command under a step of one is caught", "has 2 commands and the shell None", more(single[-1], "\npython3 scripts/new_gate.py"))
        for s in (" || true", " && python3 scripts/new_gate.py", "; python3 scripts/new_gate.py", " | tail -1", " > /dev/null", " $X"):
            edit(f"`{s.strip()}` behind the command of a step of one is caught", "is not one plain command", more(single[-1], s))
            edit(f"`{s.strip()}` behind the last command of a step of many is caught", "that every_command.py refuses", more(many[-1], s))
        edit("a script put into a step of many is caught", "that every_command.py refuses", more(many[-1], "\nset +e"))
        edit("a step of one with a shell is caught", "and one command", lambda d: bs(d)[single[-1]].update({"shell": "bash {0}"}))
        edit("a script with a shell (GitHub's `bash` alone would add pipefail) is caught", "is a script", lambda d: nth(d, CENSUS).update({"shell": "bash"}))
        edit("a script that has become plain commands is caught", "take its row out", lambda d: nth(d, BLIND).update({"run": "python3 scripts/new_gate.py"}))
        edit("a run block that is only a comment is caught", "is not one plain command", lambda d: bs(d)[single[-1]].update({"run": "# python3 scripts/new_gate.py"}))
        edit("a `shell:` on a `uses:` step is caught", "is excused, so it is this upload and nothing else: the key `shell`", lambda d: nth(d, TABLES).update({"shell": every_command.SHELL}))
        # D690: the edits that the second form passed (reader-gemini and gemini, line 200; the last ones by paris). Each changes a VALUE that stood
        # under an allowed key or name, or a level above the job.
        gate = str(bs(base)[single[-1]]["run"]); put = lambda st, **kw: ([st.pop(k, None) for k in ("uses", "with", "run")], st.update(kw))
        root = lambda k: "at the root of ci.yml the key `%s`" % k; onjob = lambda k: "on the job `build` the key `%s`" % k
        edit("`defaults:` at the root (every step without `-e`) is caught", root("defaults"), lambda d: d.update({"defaults": {"run": {"shell": "bash {0}"}}}))
        edit("`env:` at the root (BASH_ENV) is caught", root("env"), lambda d: d.update({"env": {"BASH_ENV": ".ci/env.sh"}}))
        edit("a `paths:` on the push is caught", root("on"), lambda d: d[True]["push"].update({"paths": ["docs/**"]}))
        edit("pull requests taken out of `on:` are caught", root("on"), lambda d: d[True].pop("pull_request"))
        edit("one group for every run is caught", root("concurrency"), lambda d: d["concurrency"].update({"group": "one"}))
        edit("one group for every `build` is caught", onjob("concurrency"), lambda d: d["jobs"]["build"]["concurrency"].update({"group": "one", "cancel-in-progress": True}))
        edit("a runner that nobody has is caught", onjob("runs-on"), lambda d: d["jobs"]["build"].update({"runs-on": "nobody"}))
        edit("`env:` on the job is caught", onjob("env"), lambda d: d["jobs"]["build"].update({"env": {"BASH_ENV": ".ci/env.sh"}}))
        edit("the checkout of another tree is caught", "step 1 is not", lambda d: bs(d)[0]["with"].update({"ref": "master"}))
        edit("`test: true` before the build is caught", "step 2 is not", lambda d: bs(d)[1]["with"].update({"test": True}))
        edit("`build: 1`, which Python takes for true and the action does not, is caught", "the key `with`: ", lambda d: bs(d)[1]["with"].update({"build": 1}))
        edit("another version of the action before the build is caught", "step 2 is not", lambda d: bs(d)[1].update({"uses": "leanprover/lean-action@main"}))
        edit("a gate inside the build's own `run:` is caught", "step 3 is not", lambda d: bs(d)[tr].update({"run": bs(d)[tr]["run"] + "\n" + gate}))
        edit("a build that no line reaches is caught", "step 3 is not", lambda d: bs(d)[tr].update({"run": "if false; then\n  %s\nfi" % bs(d)[tr]["run"]}))
        edit("an excused build (`|| true`) is caught", "step 3 is not", lambda d: bs(d)[tr].update({"run": bs(d)[tr]["run"] + " || true"}))
        edit("a build of fewer targets is caught", "step 3 is not", lambda d: bs(d)[tr].update({"run": bs(d)[tr]["run"].rsplit(" ", 1)[0]}))
        edit("a gate in place of the excused upload is caught", "is excused, so it is this upload", lambda d: put(nth(d, TABLES), run=gate))
        edit("another action in the excused upload is caught", "is excused, so it is this upload", lambda d: nth(d, TABLES).update({"uses": "./.github/actions/two"}))
        edit("BLIND that says nothing is caught", "is a script and is not the one that was read", lambda d: nth(d, BLIND).update({"run": "true"}))
        edit("a census cut off after a minute is caught", "is a script and is not the one that was read", lambda d: nth(d, CENSUS).update({"timeout-minutes": 1}))
        for nm in SCRIPTS:
            edit(f"`set +e` at the head of a script is caught ({nm[:30]})", "is a script and is not the one that was read", lambda d, nm=nm: nth(d, nm).update({"run": "set +e\n" + nth(d, nm)["run"]}))
        edit("`env:` on a plain step is caught", "has the key `env`", lambda d: bs(d)[single[-1]].update({"env": {"PATH": ".ci"}}))
        edit("a gate that has become an action is caught", "has no `run:`", lambda d: put(bs(d)[single[-1]], uses="./.github/actions/two"))
        for s in ("true ", "echo ", "timeout 1 ", "nice "):
            edit(f"`{s.strip()}` before the command of a step of one is caught", "is not one plain command", lambda d, s=s: bs(d)[single[-1]].update({"run": s + gate}))
        edit("a step of one taken out is caught", "command(s) of scripts/ci_commands.txt: ", lambda d: bs(d).pop(single[-1]))
        edit("a command taken out of a step of many is caught", "command(s) of scripts/ci_commands.txt: ", lambda d: bs(d)[many[-1]].update({"run": "\n".join(every_command.lines(bs(d)[many[-1]]["run"])[:-1])}))
        edit("every gate taken out but the scripts is caught", "command(s) of scripts/ci_commands.txt: ", lambda d: d["jobs"]["build"].update({"steps": bs(d)[:tr + 1] + [st for st in bs(d)[tr + 1:] if st.get("name") in {*SCRIPTS, TABLES}]}))
        # D697, line 208: a count let these through
        def only(keep):
            return lambda d: nth(d, PINS).update({"run": "\n".join(c for c in every_command.lines(nth(d, PINS)["run"]) if keep(c))})
        edit("the pins without their row files are caught", "command(s) of scripts/ci_commands.txt: ", only(lambda c: "_rows.py" not in c))
        edit("one pin taken out is caught", "no plain step after the build runs 1 command(s)", only(lambda c, last=every_command.lines(nth(base, PINS)["run"])[-1]: c != last))
        def copies(k):
            def f(d):
                left = k; same = every_command.lines(bs(d)[single[0]]["run"])[0]
                for i in single[1:]:
                    if left:
                        bs(d)[i]["run"] = same; left -= 1
            return f
        edit("a gate with a copy of another in its place is caught", "run more than once", copies(1))
        edit("... and the gate that went is named", "no plain step after the build runs 1 command(s)", copies(1))
        edit("ten gates with copies in their places are caught", "no plain step after the build runs 10 command(s)", copies(10))
        edit("a new command that is not in the list is caught", "1 command(s) are not in scripts/ci_commands.txt", lambda d: bs(d)[single[-1]].update({"run": bs(d)[single[-1]]["run"].rstrip("\n") + "\npython3 scripts/label_fit.py --new", "shell": every_command.SHELL}))
        edit("a value of GitHub's in a comment of a plain step is caught", "GitHub puts its value there", lambda d: bs(d)[single[-1]].update({"run": "# ${{ github.event.head_commit.message }}\n" + bs(d)[single[-1]]["run"]}))
        edit("a generator one line above the gate that compares is caught", "1 command(s) are not in scripts/ci_commands.txt", lambda d: bs(d)[many[0]].update({"run": "python3 scripts/check_listings.py --write\n" + bs(d)[many[0]]["run"]}))
        edit("two pins that a lost newline has joined are caught", "no plain step after the build runs 2 command(s)", lambda d: nth(d, PINS).update({"run": (lambda ls: "\n".join([ls[0] + " " + ls[1]] + ls[2:]))(every_command.lines(nth(d, PINS)["run"]))}))
        edit("another job in the group of `build` is caught", "can cancel it", lambda d: d["jobs"]["selftest"].update({"concurrency": {**d["jobs"]["build"].get("concurrency", {"group": "g"}), "cancel-in-progress": True}}))
        edit("a group that is one word is caught", "can cancel it", lambda d: d["jobs"]["selftest"].update({"concurrency": "ci"}))
        edit("another job with the name `build` is caught", "has the name `build`", lambda d: d["jobs"]["selftest"].update({"name": "build"}))
        arm("PLANT 16: the root key `on:` written `yes:` is caught", re.sub(r"(?m)^on:", "yes:", base_text, count=1), True, "no line `on:`", check=check_every_step_reports)
        L = commands() or []
        for what, w, needle in (("CONTROL 16: the real list and the real job", L, None), ("⛔ PLANT 16: a list with a line taken out is caught", L[:-1], "1 command(s) are not in"), ("⛔ PLANT 16: a list that is empty is a refusal", [], "a REFUSAL"),
                                ("PLANT 16: a list out of order is caught", L[1:] + L[:1], "is not in order"), ("PLANT 16: a list with a line twice is caught", L[:1] + L, "is not in order")):
            arm(what, base_text, needle is not None, needle, check=lambda x, w=w: check_every_step_reports(x, w))
        arm("PLANT 16: a list that is not there is None, not empty by chance", base_text, True, "a REFUSAL", check=lambda x: _against_the_list(_plain_commands(x), commands(COMMANDS + ".none")))
        # a script moved with its hash is still asked for its condition and its shell: the hash is not the only thing that a person can move
        def moved(what, needle, f):
            d = copy.deepcopy(base); st = nth(d, "Coverage table is GENERATED, not written"); f(st); was = SCRIPTS[st["name"]]
            SCRIPTS[st["name"]] = (step_sha(st), was[1])
            try: arm("⛔ PLANT 16: " + what, d, True, needle, check=c16)
            finally: SCRIPTS[st["name"]] = was
        moved("a script with no condition is caught though its hash was moved", "SKIPPED", lambda st: st.pop("if"))
        moved("an excused script is caught though its hash was moved", "its red would leave the job green", lambda st: st.update({"continue-on-error": True}))
        moved("a script with a shell is caught though its hash was moved", "it stays `bash -e`", lambda st: st.update({"shell": "bash {0}"}))
    for nm in {**OWN_IF, **SCRIPTS, **SIDE_BY_SIDE}:
        d = copy.deepcopy(base); d["jobs"]["build"]["steps"] = [st for st in bs(d) if st.get("name") != nm]
        arm(f"PLANT 16: a table's row for a step that is gone is caught ({nm[:30]})", d, True, "does not have", check=c16)
    d = copy.deepcopy(base); d["jobs"]["build-renamed"] = d["jobs"].pop("build")
    arm("PLANT 16: the job renamed away is caught, not read as clean", d, True, "no job `build`", check=c16)

    # ── 17 (D690): every gate script of the tree is run by a workflow. The plants are made from the real tree.
    flows, gates, read = _flows_and_gates()
    def run17(what, needle, f=lambda F, G: (F, G), rd=read):
        F, G = f(dict(flows), list(gates)); arm(what, base_text, needle is not None, needle, check=lambda _t: check_gates_are_run(F, G, rd))
    def without(g):         # ci.yml with every command that names `g` made into `true`
        d = copy.deepcopy(base)
        for J in d["jobs"].values():
            for st in J["steps"]:
                if g in str(st.get("run", "")):
                    st["run"] = "\n".join("true" if g in ln else ln for ln in st["run"].split("\n"))
        return yaml.safe_dump(d)
    run17("CONTROL 17: the REAL workflows run every gate script of the real tree", None)
    run17("⛔ PLANT 17: a new gate that no workflow runs is caught", "`scripts/check_new_gate.py` is a gate and no workflow", lambda F, G: (F, G + ["scripts/check_new_gate.py"]))
    for g in ("scripts/check_encodings.py", "scripts/check_tier_isolation.sh", next(g for g in gates if g.startswith("hwprobe/"))):
        run17(f"⛔ PLANT 17: `true` in place of {g} is caught", f"`{g}` is a gate and no workflow", lambda F, G, g=g: ({**F, "ci.yml": without(g)}, G))
        run17(f"PLANT 17: {g} in a comment, or behind `echo`, is no run of it", f"`{g}` is a gate and no workflow",
              lambda F, G, g=g: ({**F, "ci.yml": without(g), "x.yml": yaml.safe_dump({"jobs": {"x": {"steps": [{"run": f"# python3 {g}\necho {g}\necho \" python3 {g}\"\necho ' bash {g}'\ntrue && echo python3 {g}\nprintf %s bash {g} | cat\ngrep -c ' python3 {g}' log"}]}}})}, G))
        for where in ("job", "step"):
            for no in (False, "${{ false }}"):
                st = {"run": f"{'./' if g.endswith('.sh') else 'python3 '}{g}", **({"if": no} if where == "step" else {})}
                run17(f"PLANT 17: {g} in a {where} with `if: {no}` is no run of it", f"`{g}` is a gate and no workflow",
                      lambda F, G, g=g, st=st, J={"steps": [st], **({"if": no} if where == "job" else {})}: ({**F, "ci.yml": without(g), "x.yml": yaml.safe_dump({"jobs": {"x": J}})}, G))
        run17(f"CONTROL 17: {g} run in another workflow is a run of it", None,
              lambda F, G, g=g: ({**F, "ci.yml": without(g), "x.yml": yaml.safe_dump({"jobs": {"x": {"steps": [{"run": f"cd . && {'./' if g.endswith('.sh') else 'python3 '}{g} --check"}]}}})}, G))
    run17("PLANT 17: a longer name is not the gate", "`scripts/check_encoding.py` is a gate and no workflow",
          lambda F, G: ({"x.yml": yaml.safe_dump({"jobs": {"x": {"steps": [{"run": "python3 scripts/check_encoding.py.old\npython3 scripts/check_encodings.py"}]}}})}, G))
    for g in RUN_ELSEWHERE:
        run17(f"PLANT 17: {g}, not named by the script that is said to run it, is caught", "does not name it", rd=lambda p: "# " + g)
        run17(f"PLANT 17: {g} with a row and a workflow too is caught", "which a workflow runs", lambda F, G, g=g: ({**F, "x.yml": yaml.safe_dump({"jobs": {"x": {"steps": [{"run": f"bash {g}"}]}}})}, G))
        run17(f"PLANT 17: a row for {g} when it is gone is caught", "is not there", lambda F, G, g=g: (F, [x for x in G if x != g]))
    run17("PLANT 17: no workflow at all is no pass", "it read nothing", lambda F, G: ({}, G))
    run17("PLANT 17: no gate at all is no pass", "it read nothing", lambda F, G: (F, []))

    # 18 (D701): the edits of line 216, each of a workflow alone, and each green in checks 1 to 17.
    F18 = _flows_and_gates()[0]; J18 = lambda t: yaml.load(t, Loader=yaml.BaseLoader)
    def run18(what, needle, f=None, want=None, flow="ci.yml"):
        d = J18(F18[flow]); d = (f(d) or d) if f else None
        arm(what, "", needle is not None, needle, check=lambda _: check_jobs_are_sealed({**F18, flow: yaml.safe_dump(d, sort_keys=False)} if f else F18, sealed_jobs() if want is None else want))
    run18("CONTROL 18: the real workflows and the real list", None)
    arm("CONTROL 18: a workflow written again with no edit moves its text and no job", "", False, check=lambda _: [
        k for k, v in job_shas({"ci.yml": yaml.safe_dump(J18(F18["ci.yml"]), sort_keys=False)}).items() if (v == sealed_jobs()[k]) == k.endswith("(its text)")])
    arm("CONTROL 18: a line of comment more moves nothing", "", False, check=lambda _: check_jobs_are_sealed({**F18, "ci.yml": "# more\n" + F18["ci.yml"]}, sealed_jobs()))
    J = lambda d, k: d["jobs"][k]; stp = lambda d, k, w: next(st for st in J(d, k)["steps"] if w in str(st.get("run", "")))
    at = lambda d, nm: next(i for i, st in enumerate(J(d, "build")["steps"]) if st.get("name") == nm)
    up = lambda d, nm, to: J(d, "build")["steps"].insert(at(d, to), J(d, "build")["steps"].pop(at(d, nm)))
    def every(d, **kw):
        for k in J18(F18["ci.yml"])["jobs"]:
            if k != "build":
                J(d, k).update(kw)
    said = lambda k: f"`ci.yml {k}` is not the one"
    for what, needle, f in (
            ("another job whose name GitHub makes `build`", "`ci.yml shadow` has no line", lambda d: d["jobs"].update({"shadow": {"name": "${{ 'build' }}", "runs-on": "ubuntu-latest", "steps": [{"run": "true"}]}})),
            ("the census tables sent before the census makes them", said("build"), lambda d: up(d, TABLES, CENSUS)),
            ("the coverage table written before the gates that read it", said("build"), lambda d: up(d, "Coverage table is GENERATED, not written", J(d, "build")["steps"][len(_whole()[2])]["name"])),
            ("`skip: 'true'` in the gate of the shards", said("selftest-gate"), lambda d: J(d, "selftest-gate")["outputs"].update({"skip": "true"})),
            ("a second `skip=true` after the decision", said("selftest-gate"), lambda d: (lambda st: st.update({"run": st["run"] + '\necho "skip=true" >> "$GITHUB_OUTPUT"'}))(stp(d, "selftest-gate", "--decide"))),
            ("the gate of the shards with `if: false`", said("selftest-gate"), lambda d: J(d, "selftest-gate").update({"if": "false"})),
            ("one shard of the matrix, the others gone", said("selftest"), lambda d: J(d, "selftest")["strategy"]["matrix"].update({"shard": ["1"]})),
            ("`|| true` behind a shard's command", said("selftest"), lambda d: (lambda st: st.update({"run": st["run"].rstrip("\n") + " || true"}))(stp(d, "selftest", "selftest-shard"))),
            ("a shard's command behind `#`", said("selftest"), lambda d: (lambda st: st.update({"run": "# " + st["run"]}))(stp(d, "selftest", "selftest-shard"))),
            ("`continue-on-error` on every other job", said("kernel-delta-shard"), lambda d: every(d, **{"continue-on-error": "true"})),
            ("`if: false` on every other job", said("ku-delta-redfirst"), lambda d: every(d, **{"if": "false"})),
            ("a verdict of failure written as success", said("kernel-delta-redfirst"), lambda d: (lambda st: st.update({"run": st["run"].replace("concl=failure", "concl=success", 1)}))(stp(d, "kernel-delta-redfirst", "concl=failure"))),
            ("the root key `on:` written `yes:`", "`ci.yml (beside the jobs)` is not the one", lambda d: {"yes" if k == "on" else k: v for k, v in d.items()}),
            ("a job taken out", "has `ci.yml selftest-gate`, and it is gone", lambda d: d["jobs"].pop("selftest-gate") and None)):
        run18(f"⛔ PLANT 18: {what} is caught", needle, f)
    run18("PLANT 18: a gate of scrub.yml excused with `|| true` is caught", "`scrub.yml ", lambda d: [st.update({"run": st["run"].rstrip("\n") + " || true"}) for j in d["jobs"].values() for st in j["steps"] if "run" in st] and None, flow="scrub.yml")
    # Line 221: what the parse loses, a file that is no mapping, and the rest of the one file whose steps are free.
    def text18(what, needle, flow, f):
        arm(f"PLANT 18: {what} is caught", "", True, needle, check=lambda _: check_jobs_are_sealed({**F18, flow: f(F18.get(flow, ""))}, sealed_jobs()))
    once = lambda a, b: lambda t: t.replace(a, b, 1) if a in t else ""
    text18("a second `if:` above the real one", "`ci.yml (its text)` is not the one", "ci.yml", once("  selftest:\n", "  selftest:\n    if: false\n"))
    text18("a second job `build` above the real one", "`ci.yml (its text)` is not the one", "ci.yml", once("jobs:\n", "jobs:\n  build:\n    runs-on: ubuntu-latest\n    steps: [{run: 'true'}]\n"))
    text18("an anchor", "`ci.yml (its text)` is not the one", "ci.yml", once("name: ", "name: &a "))
    text18("an empty text where nothing stood", "`scrub.yml (its text)` is not the one", "scrub.yml", once("workflow_dispatch:", 'workflow_dispatch: ""'))
    text18("a new workflow that is empty", "`new.yml (its text)` has no line", "new.yml", lambda t: "# nothing\n")
    # and hwprobe.yml, which was left out until gemini excused a probe in it: a job with a required check's name, and a step whose red is taken away
    run18("PLANT 18: a job named `trailers` in hwprobe.yml is caught", "`hwprobe.yml trailers` has no line", lambda d: d["jobs"].update({"trailers": {"runs-on": "ubuntu-latest", "steps": [{"run": "true"}]}}), flow="hwprobe.yml")
    run18("PLANT 18: `|| true` behind a probe is caught", "`hwprobe.yml referee` is not the one", lambda d: (lambda st: st.update({"run": st["run"].replace("./tiny_probe\n", "./tiny_probe || true\n") + " "}))(stp(d, "referee", "./tiny_probe" if any("./tiny_probe" in str(x.get("run")) for x in J(d, "referee")["steps"]) else "_probe")), flow="hwprobe.yml")
    arm("PLANT 18: a new workflow with no line is caught", "", True, "`new.yml x` has no line", check=lambda _: check_jobs_are_sealed({**F18, "new.yml": "on: push\njobs: {x: {steps: []}}"}, sealed_jobs()))
    run18("⛔ PLANT 18: an empty list is a refusal", "REFUSAL", want={})
    arm("⛔ PLANT 18: no list is a refusal", "", True, "REFUSAL", check=lambda _: check_jobs_are_sealed(F18, sealed_jobs(JOBS + ".none")))

    # ── 19 (D705): nothing waits behind the shards.
    def run19(what, needle, f=lambda d: None):
        d = yaml.safe_load(base_text); f(d)
        arm(what, yaml.safe_dump(d, sort_keys=False), needle is not None, needle, check=check_nothing_waits_behind_the_shards)
    run19("CONTROL 19: the real ci.yml", None)
    for j in ("kernel-delta", "ku-delta"):
        for what, needle, f in (
                ("a self-test before the verdict", "reads none of their readings", lambda d, j=j: J(d, j)["steps"].insert(1, {"name": "x", "run": "python3 scripts/kernel_drift.py --selftest"})),
                ("a gate with no flag, behind the verdict's own lines", "reads none of their readings", lambda d, j=j: (lambda st: st.update({"run": st["run"] + "\npython3 scripts/check_claims.py\n"}))(stp(d, j, "--sharded-verdict"))),
                ("the last step taken out", "can be green when its own tools failed", lambda d, j=j: J(d, j)["steps"].pop() and None),
                ("the last step without its `if:`", "can be green when its own tools failed", lambda d, j=j: J(d, j)["steps"][-1].pop("if") and None),
                ("the last step that also takes `skipped`", "can be green when its own tools failed", lambda d, j=j: J(d, j)["steps"][-1].update({"run": SELFTESTS_GREEN["run"] + " || true"})),
                ("a job that needs its shards alone", "can be green when its own tools failed", lambda d, j=j: J(d, j).update({"needs": [j + "-shard"]})),
                ("the same, its `needs:` one word", "can be green when its own tools failed", lambda d, j=j: J(d, j).update({"needs": j + "-shard"})),
                ("the last step put before the verdict, which its red would hide", "can be green when its own tools failed", lambda d, j=j: J(d, j)["steps"].insert(0, J(d, j)["steps"].pop()))):
            run19(f"⛔ PLANT 19: in `{j}`, {what} is caught", needle, f)
    run19("⛔ PLANT 19: the self-tests' job behind the shards itself is caught", "or waits for another job", lambda d: J(d, SELFTESTS).update({"needs": "kernel-delta-shard"}))
    run19("⛔ PLANT 19: no self-tests' job is caught", f"`{SELFTESTS}` is not there", lambda d: d["jobs"].pop(SELFTESTS) and None)
    run19("⛔ PLANT 19: no job that waits is a refusal", "it read nothing", lambda d: [d["jobs"].pop(k) for k in ("kernel-delta", "ku-delta")] and None)

    # A check that the gate below never calls is green for ever, and no arm above would say so: each of them calls its function itself (D701).
    import ast
    def uncalled(src):
        top = ast.parse(src).body
        made = {n.name for n in top if isinstance(n, ast.FunctionDef) and n.name.startswith("check_")}
        ends = next((i for i, n in enumerate(top) if isinstance(n, ast.If) and getattr(n.test, "id", "") == "bad"), 0)                     # `if bad:`, where the gate ends
        reset = [i for i, n in enumerate(top) if isinstance(n, ast.Assign) and any(getattr(x, "id", "") == "bad" for x in n.targets)]       # the one `bad = []`, before the first call
        if len(reset) != 1:
            return sorted(made)
        return sorted(made - {n.value.func.id for n in top[reset[0]:ends] if isinstance(n, ast.AugAssign) and isinstance(n.op, ast.Add) and getattr(n.target, "id", "") == "bad"      # the call and nothing round it
                              and isinstance(n.value, ast.Call) and isinstance(n.value.func, ast.Name)})
    own = open(os.path.abspath(__file__), encoding="utf-8").read()
    arm("CONTROL: the gate itself calls each check that this file has", own, False, check=uncalled)
    arm("PLANT: a call whose findings are cut off is no call", own.replace("bad += check_jobs_are_sealed(FLOWS, sealed_jobs())\n", "bad += check_jobs_are_sealed(FLOWS, sealed_jobs())[:0]\n"), True, "check_jobs_are_sealed", check=uncalled)
    seals = "bad += check_jobs_are_sealed(FLOWS, sealed_jobs())\n"
    for what, src in (("after the gate has ended", own.replace(seals, "") + seals), ("whose findings are taken off and not put on", own.replace(seals, seals.replace("+=", "-="))),
                      ("whose findings are thrown away behind it", own.replace(seals, seals + "bad = []\n"))):
        arm(f"PLANT: a call {what} is no call (line 225)", src, True, "check_jobs_are_sealed", check=uncalled)
    for c in sorted({n.name for n in ast.parse(own).body if isinstance(n, ast.FunctionDef) and n.name.startswith("check_")}):
        arm(f"⛔ PLANT: the gate without its call of {c} is caught", re.sub(r"(?m)^bad \+= %s\(" % c, "bad += list(", own), True, c, check=uncalled)

    # ⛔ AND THE REFUSAL PATH ITSELF, DRIVEN.  A refusal that has never fired is
    # a branch nobody has executed, and this one decides whether a missing parser
    # reads as "clean" or as "unverified".
    import sys as _sys
    _saved = _sys.modules.get("yaml", "__absent__")
    _sys.modules["yaml"] = None          # makes `import yaml` raise ImportError
    try:
        out = check_skip_seam(base_text)
        ok = len(out) == 1 and "COULD NOT RUN" in out[0] and "REFUSAL" in out[0]
        out11 = check_step_timeouts(base_text)
        ok = ok and len(out11) == 1 and "COULD NOT RUN" in out11[0] and "REFUSAL" in out11[0]
        out12 = check_kernel_delta_shards(base_text, 3)
        ok = ok and len(out12) == 1 and "COULD NOT RUN" in out12[0] and "REFUSAL" in out12[0]
        out14 = check_kernel_delta_shards(base_text, 3, job=KU_SHARD_JOB, script="ku_delta.py", label="check 14")
        ok = ok and len(out14) == 1 and "check 14 COULD NOT RUN" in out14[0] and "REFUSAL" in out14[0]
        out13 = check_verdict_publication(base_text)
        ok = ok and len(out13) == 1 and "COULD NOT RUN" in out13[0] and "REFUSAL" in out13[0]
        out16 = check_every_step_reports(base_text)
        ok = ok and len(out16) == 1 and "COULD NOT RUN" in out16[0] and "REFUSAL" in out16[0]
        out17 = check_gates_are_run({"ci.yml": base_text}, ["a", "b"], lambda p: None)
        ok = ok and len(out17) == 1 and "COULD NOT RUN" in out17[0] and "REFUSAL" in out17[0]
        out18 = check_jobs_are_sealed({"ci.yml": base_text}, {"ci.yml build": "0"})
        ok = ok and len(out18) == 1 and "COULD NOT RUN" in out18[0] and "REFUSAL" in out18[0]
        out19 = check_nothing_waits_behind_the_shards(base_text)
        ok = ok and len(out19) == 1 and "COULD NOT RUN" in out19[0] and "REFUSAL" in out19[0]
        out = out + out11 + out12 + out13 + out14 + out16 + out17 + out18 + out19
    finally:
        if _saved == "__absent__":
            _sys.modules.pop("yaml", None)
        else:
            _sys.modules["yaml"] = _saved
    arms.append("refusal path")
    print(("  v " if ok else "  x ") + "⛔ PLANT: PyYAML unavailable ⇒ checks 5-8, 11, 12, 13, 14, 16, 17, 18 and 19 REFUSE (not a silent pass)"
          + ("" if ok else f"   -> {out}"))
    if not ok:
        red += 1

    print(f"\n  arms={len(arms)} red={red}")
    return 1 if red else 0


if "--selftest" in sys.argv:
    sys.exit(_skip_seam_selftest())


root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
CI = ".github/workflows/ci.yml"

if "--write-commands" in sys.argv:
    _new, _old = sorted(set(_plain_commands(open(CI, encoding="utf-8").read()))), commands() or []
    for _c in sorted(set(_old) - set(_new)):
        print("TAKES OUT:", _c)
    print(f"wrote scripts/ci_commands.txt: {len(_new)} commands, {len(set(_new) - set(_old))} new, {len(set(_old) - set(_new))} taken out")
    open(COMMANDS, "w", encoding="utf-8").write(COMMANDS_HEAD + "\n".join(_new) + "\n")
    _new, _old = job_shas(_flows_and_gates()[0]), sealed_jobs() or {}
    for _k in sorted(set(_new) | set(_old)):
        if _new.get(_k) != _old.get(_k):
            print(("TAKES OUT THE JOB: " if _k not in _new else "A NEW JOB: " if _k not in _old else "THE HASH MOVES, READ ITS DIFF: ") + _k)
    print(f"wrote scripts/ci_jobs.txt: {len(_new)} lines")
    open(JOBS, "w", encoding="utf-8").write(JOBS_HEAD + "".join(f"{k} {v}\n" for k, v in sorted(_new.items())))
    sys.exit(0)
text = open(CI, encoding="utf-8").read()

bad = []

m = re.search(r'^\s*shard:\s*\[([0-9,\s]+)\]\s*$', text, re.M)
if not m:
    print(f"⛔ no `shard: [...]` matrix found in {CI}. A gate that cannot find its "
          f"subject must refuse, not pass.")
    sys.exit(2)
matrix = [int(x) for x in m.group(1).replace(" ", "").split(",") if x != ""]

# ⚠️ `k` may be a matrix expression — `${{ matrix.shard }}` — which contains
# spaces, so `\S+` cannot match it; that was this gate's own first defect.
runs = re.findall(r'selftest-shard\s+(\$\{\{[^}]*\}\}|\S+)\s+(\d+)', text)
if not runs:
    print(f"⛔ no `selftest-shard <k> <n>` command found in {CI}.")
    sys.exit(2)

gates = [int(x) for x in re.findall(r'selftest-shards\s+(\d+)', text)]
if not gates:
    print(f"⛔ no `selftest-shards <n>` partition gate found in {CI}. The shards "
          f"would run with nothing asserting they cover every arm.")
    sys.exit(2)

divisors = {int(n) for _k, n in runs}
if len(divisors) != 1:
    bad.append(f"the `selftest-shard` commands disagree about the divisor: {sorted(divisors)}")
n = sorted(divisors)[0]

if matrix != list(range(1, n + 1)):
    bad.append(f"matrix.shard is {matrix}, which is not 1..{n} — "
               f"{sorted(set(range(1, n + 1)) - set(matrix))} would never run")

for k, _n in runs:
    if not k.startswith("${{"):
        bad.append(f"the shard command passes a LITERAL k={k!r} instead of the matrix "
                   f"variable; every job would run the same shard and all would pass")

for g in gates:
    if g != n:
        bad.append(f"the partition gate asserts `selftest-shards {g}` but the shards "
                   f"run with divisor {n}; the gate is describing a different split")

# ── 5-8: THE SKIP SEAM (CI-3).  Parsed as YAML, not regexed: these are
# STRUCTURAL facts about jobs, and a regex over YAML would be a second parser
# disagreeing with the one GitHub actually uses.
bad += check_skip_seam(text)
# ── 9: the workflow-level group (2026-10-29).
bad += check_run_concurrency(text)
# ── 10: the close workflow (D370, 2026-10-30).
bad += check_close_group(text, open(CLOSE_WORKFLOW, encoding="utf-8").read()
                         if os.path.exists(CLOSE_WORKFLOW) else None)
# ── 11: the cap is a named red (D477, 2026-12-04).
bad += check_step_timeouts(text)
# ── 12: kernel-delta's matrix, its /N and the shard plan agree (D502, 2026-12-07).
KD_N = _plan_n()
bad += check_kernel_delta_shards(text, KD_N)
# ── 14: ku-delta's matrix, its /N and ITS plan agree (D548, 2026-12-11).
KU_N = _plan_n(KU_SHARD_PLAN)
bad += check_kernel_delta_shards(text, KU_N, job=KU_SHARD_JOB, script="ku_delta.py", label="check 14")
# ── 13: every check run lands on the PR's head (D514, 2026-12-08).
bad += check_verdict_publication(text)
# ── 15: no shard of either plan is empty on either tree (D550, 2026-12-12).
bad += check_plans_populated(*_trees_and_plans())
# ── 16: every step of `build` after its build reports (D685, 2026-12-23).
bad += check_every_step_reports(text)
# ── 17: every gate script is run by a workflow (D690, 2026-12-23).
FLOWS, GATES, _READ = _flows_and_gates()
bad += check_gates_are_run(FLOWS, GATES, _READ)
# ── 18: no job of a workflow changes in one file alone (D701, 2026-12-23).
bad += check_jobs_are_sealed(FLOWS, sealed_jobs())
# ── 19: nothing waits behind the shards that needs none of their readings (D705, 2026-12-23).
bad += check_nothing_waits_behind_the_shards(text)

if bad:
    print(f"⛔ CI shard gate: FAIL ({CI})")
    for b in bad:
        print("   " + b)
    sys.exit(1)

print(f"CI shard gate: CLEAN — matrix.shard is 1..{n}, every `selftest-shard` "
      f"passes divisor {n} with the matrix variable as k, the partition gate "
      f"asserts the same {n}, and the skip seam is wired in the permitting "
      f"direction with fetch-depth 0, the run-level group cancels a superseded "
      f"pull-request run only, and ci-close.yml joins that group, keyed by the PR number, on a closed PR "
      f"(merged or not); and every step of the {len(CAPPED_JOBS)} capped jobs ({', '.join(CAPPED_JOBS)}) carries "
      f"a timeout, summing to at most {STEP_BUDGET_MIN} min per job, so GitHub's {GH_CAP_MIN}-minute cap ends "
      f"one as a FAILURE naming a step; and {KD_SHARD_JOB}'s matrix is 1..{KD_N}, passing /{KD_N}, the plan's "
      f"@shards {KD_N}; and {KU_SHARD_JOB}'s matrix is 1..{KU_N}, passing /{KU_N}, ku's plan's @shards {KU_N}, and every shard of both plans holds a module of the base tree and of the head tree; and every check run a ci.yml `run:` step POSTs lands on VERDICT_SHA (a PR's head, else "
      f"github.sha); NOT READ by check 13: `uses:` steps, other workflows, and `if:` (a publisher that never "
      f"runs passes); and it runs in `build`, which is not a required context; and every step of `build` after its build "
      f"runs whatever its neighbours said, and nothing on the job, on the build or before it can skip or excuse them (check 16; not read by it: "
      f"the other jobs), and names each red command and not its first alone (every_command.py), but for the {len(SCRIPTS)} steps that are "
      f"scripts, whose later lines a red one hides (SCRIPTS, each with the hash of the step that was read; check 16 does not read whether the "
      f"commands of one step need each other); its plain steps run the {len(_plain_commands(text))} commands of scripts/ci_commands.txt, each once; and each of the "
      f"{len(GATES)} gate scripts is run by one of the {len(FLOWS)} workflows, but {len(RUN_ELSEWHERE)} that need the oracle (check 17; not read by it: with which "
      f"words, and whether a red reaches anything); and the {len(job_shas(FLOWS))} lines of scripts/ci_jobs.txt are the hashes of the jobs as they stand (check 18; "
      f"not read by it: what an edit does when its hash is written again); and a job that waits for a shard runs only what reads the shards, and ends red if `{SELFTESTS}` did (check 19). "
      f"{job_limits(text)} (check 11 names its jobs)")
