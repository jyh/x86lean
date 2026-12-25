#!/usr/bin/env python3
"""THE DELTA GATE — the only kernel-time verdict this box can honestly reach.

⚖️ **RULED BY THE HELM, 2026-09-04 21:42**, on the evidence of D111, D121 and
D122: *"the absolute ceilings are retired as a MERGE GATE and kept as READINGS
printed beside every merge (the two numbers, box-stamped); D111's delta method is
the gate — you set the per-batch delta budget from your own batch history, print
the last ten batches' deltas, budget = a stated multiple of their median with the
reason, register it in the repo's CI as the check that runs, red-first driven (a
planted constructor that doubles the delta must fail)."*

## WHY THE ABSOLUTE CEILINGS COULD NOT STAY THE GATE

`scripts/kernel_ceilings.txt` holds absolute millisecond ceilings, and on this
machine the UNCHANGED PARENT of the batch under test was already over two of them
(D122): `Tests.Coverage`'s residue on master, in band, and `X86.Syntax` at 198 of
200 — a **two-millisecond margin**, which the next AST constructor of any kind
crosses. A gate no commit can pass reports the same red for a good batch and a
bad one, and the across-session shift at ONE commit was measured at 11% while the
margin was 6% (D111).

⇒ 🔑 **A CEILING WHOSE MARGIN IS UNDER THE MACHINE'S OWN SPREAD REPORTS THE
MACHINE, NOT THE CODE.** The absolutes are still printed here, box-stamped, as
readings — a reading is not a verdict, and this file is careful never to let one
read as the other.

## WHAT THIS GATE MEASURES

The CHANGE in kernel (type-checking) time that a commit introduces, between two
trees profiled in ONE session on ONE box, with the passes ALTERNATED
(base, head, base, head, …) so that a load that drifts through the run biases
both sides equally instead of one of them.

The gated units are every module's kernel total, plus — for a module that gates
declarations in `kernel_ceilings.txt` — each of those declarations and the
RESIDUE (module total minus them). Every unit is gated: a unit named in
`scripts/kernel_delta_budget.txt` gets its own budget, and a unit that is not
named falls to the file's `@default`. ⛔ There is no third case — a unit with
neither is an ERROR, because a declared list's gaps all fall the way its default
points and that direction is the one nobody polices.

## THE THREE VERDICTS, AND WHY THE MIDDLE ONE EXISTS

* **CLEAN** — every unit's delta is within its budget.
* **FAILED** (rc 1) — some unit's delta exceeds its budget. The code got more
  expensive to check by more than the batch history says a batch costs.
* **UNMEASURABLE** (rc 3) — the run's own uncertainty BAND around the delta
  straddles the budget, so this run cannot tell which side of it the commit is
  on. That is not a verdict about the commit and must not be reported as one.

Two outcomes are not verdicts on readings. **SKIP** (rc 0, nothing measured): the
range changes nothing `lake` reads (`null_pair_reason`). **IDENTITY** (rc 0,
measured, row 85): the range changes only the method or the allowance
(`METHOD_PATHS`) plus exempt paths, so base and head elaborate the same tree and
every delta is zero by construction. The readings are printed and labelled as
the box's, and the LIMIT is printed with them.

⭐ The third verdict is what replaces `kernel_cost.py`'s load-average band, and it
is strictly better evidence: that band is a HEURISTIC about the machine calibrated
on four readings months of batches ago, while this is the machine's noise
MEASURED IN THE SAME RUN, on the same trees, by the same profiler. A gate that
can measure its own noise does not need to guess at it from `uptime`.

## ⛔⛔ D141 — THE REFUSAL TEST THIS FILE SHIPPED FOR ITS FIRST NINE BATCHES, AND
## WHY IT WAS A GATE THAT COULD ONLY DIE

Until 2026-09-05 the refusal was `budget < spread`, where `spread` was the worst
WITHIN-SIDE RANGE (`max - min`) of the repeats — and the refusal printed the
advice *"re-run with more `--repeats` or on a quieter box"*.

⛔ A RANGE GROWS WITH THE NUMBER OF READINGS. The gated quantity — a difference
of MEDIANS — gets BETTER with more readings, at 1/sqrt(n). So of the two remedies
the gate offered, the one under the seat's own control made the refusal STRICTLY
MORE LIKELY, and only the one outside its control could ever help. Measured
through this file's own `verdict()`, on synthetic readings with a true delta of
1,000 ms, per-reading sigma 1,400 ms, against the real 1,778 ms budget:

    n:                        2      3      4      6      8     10     16     24
    REFUSE rate:            60%    84%    96%   100%   100%   100%   100%   100%
    mean spread (max-min): 2257   3053   3528   4210   4579   4915   5501   6024
    sd of the gated estimate:1445  1313   1035    946    846    748    613    504

⇒ 🔑 **THE INSTRUMENT GOT MONOTONICALLY BETTER AND THE GATE GOT MONOTONICALLY
MORE CERTAIN THAT IT COULD NOT SEE.** Batch 32 sat on a branch for a day and a
half against a refusal whose only stated escape was a quiet box that never came.

⛔ AND THE SECOND HALF, WHICH IS WORSE, BECAUSE IT IS A FALSE VERDICT RATHER THAN
NO VERDICT. On a QUIET box (sigma 200 ms) the old rule refused nothing — and on a
commit sitting exactly ON its budget it returned `ok` 50% of the time and
`OVER BUDGET` 49%, a COIN FLIP delivered as a verdict, on precisely the commits
the gate exists to judge. A range that is small says the readings agreed; it
never said the delta was far enough from the budget to call.

## THE RULE NOW: A BAND, NOT A THRESHOLD

Every unit's delta carries the uncertainty of its own estimator, computed from
this run's readings alone:

    se(unit) = 1.2533 * sqrt( s_base^2 / n_base  +  s_head^2 / n_head )

(`1.2533` is the asymptotic ratio of the median's standard error to the mean's
for a normal sample; it is CONSERVATIVE for the small n this gate runs at — the
true ratio at n=3 is 1.16.) The verdict is then the three-way question the three
verdicts were always describing:

    delta - K*se > budget          ⇒ FAILED       (over, beyond this run's noise)
    delta + K*se < budget          ⇒ ok           (under, beyond this run's noise)
    otherwise                      ⇒ UNMEASURABLE (this run cannot tell)

with **K = 2**, a stated convention and the more conservative of the two levels
measured. ⛔ K WAS NOT CHOSEN BY WHAT IT SAYS ABOUT ANY BATCH — deriving it from
the commit under test is the one move this file already forbids for the budget.
It was chosen on the two error rates, swept over sigma in {200, 1000, 2000} ms
and n in {3, 6, 10, 16, 24}, 4,000 trials a cell, identical draws for every rule:

    a FALSE PASS  (`ok` on a commit truly at 2x its budget):  K=2 0.5%, K=1 2.7%
    a FALSE RED   (`FAILED` on a commit truly at zero):       K=2 0.5%, K=1 3.0%
    on a commit exactly ON the budget:  K=2 refuses 92-96%; the OLD rule refused
                                        0% on a quiet box and split 50/49.

⛔ THOSE FOUR FIGURES ARE THE WORST CELL OF THE SWEEP, NOT A ROUNDING OF IT. The
first draft of this paragraph read "K=2 ≤ 0%, K=1 ≤ 2%" — copied off a probe that
printed integer percentages, before `delta_band_calibration.py` computed them
exactly, and never reconciled with it. Both were over-claims by the width of the
truncation, in the file the calibration exists to describe. The gate asserts
≤ 1.0% on the two K=2 figures; run it rather than trusting this line.

⭐ AND THE REMEDY IS NOW REAL AND PRICED. `se` falls as 1/sqrt(n), so a refusal
names the number of repeats that would decide the question and this gate prints
it. The old rule's cost to a verdict was infinite; this one's is arithmetic.

⚠️ The drift the alternated passes exist to cancel INFLATES the within-side `s`,
so `se` over-states the uncertainty of a delta the alternation already protected.
That is the conservative direction and it is stated rather than corrected: a
correction would need the paired differences, and with the passes ordered
base,head,base,head each pair carries a one-pass bias that the medians do not.

## WHAT IT DOES NOT DO

⛔ It does not touch the working tree. Both sides are detached worktrees under
`TMPDIR`, removed at the end. A probe that writes the repository makes
`git add -A` a race, and that race pushed a planted defect to both remotes once
already (D75).

⛔ It does not derive any budget from the commit under test. The budget comes
from `scripts/kernel_delta_budget.txt`, whose numbers are the measured deltas of
the TEN PRECEDING BATCHES (`scripts/kernel_delta_history.py`), and the commit
under test contributes nothing to its own allowance.

usage:
  kernel_delta.py [--base REV] [--head REV] [--repeats N] [--budget FILE]
  kernel_delta.py --passes DIR …             keep each finished pass in DIR; a relaunch reuses them (D583)
  kernel_delta.py --readings FILE            re-run the VERDICT over saved readings
  kernel_delta.py --selftest                 the comparison arms (seconds)
  kernel_delta.py --selftest-measure         the two arms that need real trees
"""
import os, re, sys, math, json, functools, time, shutil, hashlib, socket, platform, statistics, subprocess, tempfile, random
import io, contextlib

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
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from portable import fmt_load  # noqa: E402
# ⛔ THE SUGGESTED CEILING IS DERIVED FROM THE REGISTRY'S OWN RULE, NOT RETYPED.
# `max(measured x HEADROOM, FLOOR_MS)` is what `kernel_cost.py --register` writes and
# what the ceiling file's header states. Two copies of that arithmetic would agree
# today and diverge on the next ordinary edit to one of them, which is the shape this
# repository has already paid for once ([[a-duplicate-born-in-agreement]], D148).
# The import runs nothing: `kernel_cost` guards its `main`.
import kernel_cost  # noqa: E402
import lean_route  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KCOST = os.path.join(ROOT, "scripts", "kernel_cost.py")
BUDGET_FILE = os.environ.get("X86LEAN_DELTA_BUDGET",
                             os.path.join(ROOT, "scripts", "kernel_delta_budget.txt"))
CEIL_FILE = os.path.join(ROOT, "scripts", "kernel_ceilings.txt")
# The registry's machine column. One spelling, three parsers read this file.
MACHINE_TAG = "@on"
RUNNER_POOL = kernel_cost.RUNNER_POOL  # one definition (row 69)
DEFAULT_TAG = "@default"
FLOOR_TAG   = "@floor"


def arg(name, default=None):
    for i, a in enumerate(sys.argv):
        if a == name and i + 1 < len(sys.argv):
            return sys.argv[i + 1]
    return default


def git(*a, cwd=ROOT, check=True):
    r = subprocess.run(["git"] + list(a), cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        print(f"⛔ git {' '.join(a)} failed in {cwd}:\n{r.stdout}\n{r.stderr}")
        sys.exit(2)
    return r.stdout.strip()


# ⭐ THE GATED DECLARATIONS COME FROM THE CEILING FILE, so the delta gate and the
# reading gate are talking about the SAME declarations. Two lists that agree
# today diverge on the next ordinary append to one of them, and the divergence is
# silent in whichever direction nobody is looking.
def gated_declarations():
    """{module: [decl, …]} exactly as `kernel_ceilings.txt` gates them, on whatever machine."""
    out = {}
    for kind, mod, decl, _, _, _, _ in kernel_cost.parse_ceilings(path=CEIL_FILE):
        if kind == "decl" and decl not in out.setdefault(mod, []):
            out[mod].append(decl)
    return out


# ⭐⭐⭐ A BUDGET MAY BE ABSOLUTE OR RELATIVE, AND THE RELATIVE ONE IS THE PORTABLE
# HALF.  This is the whole reason the delta method can be registered on a runner
# when the absolute ceilings could not.
#
# `.github/workflows/ci.yml` records why the ceilings cannot travel: the same
# tree profiled on a GitHub runner and locally differs by a factor that VARIES
# PER MODULE — 1.7x on `memDestSweep`, 3.1x on `vectorCoverage`, 2.1x overall —
# so no single calibration constant exists and raising the ceilings to fit would
# leave them ~2x slack where batches are developed.
#
# ⇒ 🔑 THE VERY FACT THAT REFUTES A PORTABLE CEILING IS WHAT MAKES A PORTABLE
# RATIO WORK.  That factor is a property of (machine, unit); a RATIO of two
# readings of the SAME unit on the SAME machine divides it out exactly, whatever
# its value, because it appears in the numerator and the denominator.
#
# ⚠️ AND THAT IS A PREDICTION, NOT A MEASUREMENT.  It follows from the factor
# being multiplicative and stable within one session, which the CI table supports
# for ABSOLUTE readings but which nothing has yet tested for a matched DELTA on
# two machines — this account has no runner (GitHub Actions refuses every job for
# billing, desk FH). The first delta this gate prints on a runner is that test,
# and it is the reading to compare with the local one, not to trust.
#
# ⛔ A RATIO IS MEANINGLESS ON A UNIT TOO SMALL TO MEASURE.  `X86.Flags` reads
# 2.4 ms; 8% of it is 0.2 ms, well under the run-to-run spread of anything. So a
# relative budget is floored by `@floor`, an absolute number, and a unit whose
# floor still cannot beat the measured spread REFUSES rather than passing.
_BUDGET_NUM = re.compile(r"[0-9]+(?:\.[0-9]+)?%?")
_BUDGET_UNIT = re.compile(r"@default|@floor|[^@\s]\S*(?: @residue| @decl \S+| @ku| @ms)?(?: @on \S+)?")      # the last three: ku_delta_budget.txt


def read_budgets(path):
    """(default, {unit: budget}, floor_ms) where a budget is ("abs"|"rel", value).

    ⛔ THE BUDGET IS THE LAST FIELD AND THE UNIT IS EVERYTHING BEFORE IT, because
    a unit name legitimately contains spaces (`Tests.Coverage @decl memDestSweep`)
    and a positional split would bet that it never grows another word."""
    if not os.path.exists(path):
        print(f"⛔ no budget file at {path}. A delta gate with no allowance is not "
              f"a gate; run scripts/kernel_delta_history.py and register one.")
        sys.exit(2)
    default, per, floor = None, {}, None
    # ⛔⛔ A DUPLICATE UNIT LINE IS AN ERROR, NOT A LAST-WINS. `read_ceilings` in this
    # same file spends ten lines refusing exactly this for the ceiling registry —
    # "two lines naming the SAME unit on the SAME machine disagree about one number
    # and nothing can choose between them" — and the BUDGET parser beside it took
    # the second one silently. The sibling was never swept when the first was fixed.
    # [[feedback-naming-a-defect-is-not-finding-its-siblings]]
    seen = {}
    # D778: a comment is a '#' at the start of a line or after a space, so `1#5.7%` is a bad number and not the number 1;
    # `nan` and `inf` are no numbers, because no reading is ever over them; and a number inside the unit is a second budget.
    for n, line in enumerate(open(path, encoding="utf-8"), 1):
        line = re.split(r"(?:^|\s)#", line, maxsplit=1)[0].strip()
        if not line:
            continue
        parts = line.rsplit(None, 1)
        if len(parts) != 2:
            print(f"⛔ {path}:{n}: unparseable budget line: {line!r}")
            sys.exit(2)
        unit, val = " ".join(parts[0].split()), parts[1]        # one space, whatever stood there: the unit is a key
        kind = "rel" if val.endswith("%") else "abs"
        if not _BUDGET_NUM.fullmatch(val):
            print(f"⛔ {path}:{n}: budget line does not end in a number or a percentage: {line!r}")
            sys.exit(2)
        if "#" in unit or any(_BUDGET_NUM.fullmatch(w) for w in unit.split()):
            print(f"⛔ {path}:{n}: a '#' or a second number inside the unit's name: {line!r}")
            sys.exit(2)
        if not _BUDGET_UNIT.fullmatch(unit):
            print(f"⛔ {path}:{n}: unrecognised line: {unit!r} names no unit (a module, one of its declarations, or a tag that the gates know)")
            sys.exit(2)
        v = float(val.rstrip("%"))
        if unit in seen:
            print(f"⛔ {path}:{n}: DUPLICATE BUDGET LINE for {unit!r}: line "
                  f"{seen[unit]} and line {n}. Two allowances for one unit, and "
                  f"choosing one silently is how a registry comes to disagree "
                  f"with itself.")
            sys.exit(2)
        seen[unit] = n
        if unit == FLOOR_TAG:
            if kind != "abs":
                print(f"⛔ {path}:{n}: {FLOOR_TAG} must be absolute: {line!r}")
                sys.exit(2)
            floor = v
        elif unit == DEFAULT_TAG:
            default = (kind, v)
        else:
            per[unit] = (kind, v)
    if floor is None and (default and default[0] == "rel"
                          or any(k == "rel" for k, _ in per.values())):
        print(f"⛔ a relative budget is registered but no {FLOOR_TAG}. A percentage "
              f"of a two-millisecond module is not an allowance, it is a rounding "
              f"error, and a gate whose budget is under its own noise reports the "
              f"machine.")
        sys.exit(2)
    return default, per, floor


def effective(budget, base, floor):
    """A budget's value in milliseconds for one unit's base reading."""
    kind, v = budget
    return v if kind == "abs" else max(v / 100.0 * base, floor or 0.0)


def units_of(reading, decl_map):
    """The gateable quantities of ONE reading, flattened to {unit: ms}."""
    out = dict(reading["modules"])
    for mod, names in decl_map.items():
        total = reading["modules"].get(mod)
        if total is None:
            continue
        got = reading.get("decls", {}).get(mod, {})
        named = 0.0
        for n in names:
            if n in got:
                out[f"{mod} @decl {n}"] = got[n]
                named += got[n]
        out[f"{mod} @residue"] = total - named
    return out


# ⭐⭐⭐ THE UNCERTAINTY OF THE QUANTITY THE GATE ACTUALLY TESTS (D141).
#
# ⛔ NOT the spread of the readings — the spread of the ESTIMATE. The gate does
# not compare a reading to a budget, it compares `median(head) - median(base)`,
# and that number's noise falls as 1/sqrt(n) while the readings' RANGE rises. A
# refusal test built on the range therefore gets more certain as the instrument
# gets better, which is how this gate spent its ninth batch refusing everything.
#
# ⛔ A SIDE WITH FEWER THAN TWO READINGS CANNOT ESTIMATE ITS OWN NOISE and this
# returns infinity, so the gate REFUSES. The old range statistic returned 0.0
# there — `max - min` of one reading — so `--repeats 1` could never refuse and
# the gate delivered a verdict off a single pass per side with nothing at all
# said about its noise. That hole is closed by the same change that opens the
# remedy, and it is the direction nobody was looking.
K_SIGMA = 2.0
MEDIAN_SE_FACTOR = 1.2533   # SE(median)/SE(mean), normal, asymptotic; conservative at small n


def resolution(bs, hs):
    """The standard error of `median(hs) - median(bs)`, from these readings alone.

    A unit present on ONE side only is a real change and not a paired
    measurement: the absent side contributes no variance, and the delta is the
    whole of the present reading. Refusing there would put a flag the gate is
    right to raise behind a noise test it cannot satisfy."""
    var = 0.0
    for xs in (bs, hs):
        if not xs:
            continue
        if len(xs) < 2:
            return float("inf")
        var += statistics.variance(xs) / len(xs)
    return MEDIAN_SE_FACTOR * math.sqrt(var)


# ⭐⭐⭐ THE CUT-OFF FOR THE *IDENTICAL-TREES* TEST, WHICH IS NOT `K_SIGMA` (D171).
#
# ⛔⛔ WHAT WAS WRONG, MEASURED RATHER THAN ARGUED. `selftest_measure`'s bias arm
# asked `|d| > K_SIGMA * se` of EVERY unit and red the whole job if ANY unit
# fired. Two things make that not a ±2σ test:
#
#   (a) `se` is ESTIMATED FROM THE SAME TWO READINGS. At `--repeats 2` there are
#       two samples a side, so the noise estimate has one degree of freedom and a
#       normal critical value is wildly anti-conservative — the textbook
#       t(0.975, 1) is 12.7, not 2. The per-unit false-positive rate on identical
#       trees is **12.91%**, not the 4.55% the "±2σ" language implies.
#   (b) IT IS ASKED OF 23 UNITS AND COMBINED WITH `OR`. A per-unit rate of 12.91%
#       over the 23 units this repository profiles is a family-wise **95.8%**.
#
#   ⇒ the job `ci_local --job kernel-delta-redfirst` reds on a PERFECTLY QUIET BOX,
#     with two identical trees, 95.8% of the time. It passed 4.2% of the time, and
#     nobody had ever run it. The four units that fired on 09/06 are exactly what
#     the null predicts (2.97 expected, P(>=4) = 34.5%), in mixed signs, at ratios
#     of 1.17x and 2.8x the band — the shape of a marginal false positive, not of
#     a bias. [[feedback-inherited-diagnosis-is-a-hypothesis]]
#
# 📊 AND IT IS MEASURED, NOT ONLY DERIVED. Arm 1 was run for real at `c61d7f5`,
# `--repeats 4`, 23 units (log: 8 passes, load 9.0-21.6). Re-judging THOSE SAME
# READINGS both ways:
#     --repeats 4   OLD rule fires on 1 of 23 (`X86.State` +5.6 ms at 2.59x se)
#                   ⇒ RED.   NEW rule fires on 0 ⇒ passes.
#     --repeats 2   all 36 sub-samples of the same readings: OLD reds 29/36 = 81%,
#                   NEW reds 2/36 = 6% against its 5% target.
# ⚠️ The 81% is a resampling of ONE run, so it says what THIS run would have told
# the CI job at its own `--repeats 2` — it is not 36 independent afternoons, and it
# is quoted as the smaller claim it is.
#
# 🔑 A PER-UNIT BAND IS NOT A RUN-WIDE CLAIM. The sentence the arm prints —
# "identical trees produced no difference THE RUN cannot explain" — quantifies
# over every unit, so its threshold has to as well. A gate that asks one question
# 21 times and reds on any answer has 21 chances to be wrong and one to be right.
#
# ⭐ AND THE NULL IS EXACT AT n = 2, WHICH IS THE REPEAT COUNT CI USES. With two
# readings a side the median IS the mean, so with b, h iid:
#       d = mean(h) - mean(b) ~ N(0, sigma^2)
#       se = F * sqrt(u^2 + v^2) / 2,   u = b1-b2, v = h1-h2 ~ N(0, 2 sigma^2)
#   and d is independent of (u, v) because cov(x1+x2, x1-x2) = 0. Writing
#   c = K*F/sqrt(2), the fire condition is |Z| > c*sqrt(X) with X ~ chi2_2, and
#       P(fire) = INT 2*Phi(-c*sqrt(x)) * (1/2) e^(-x/2) dx = 1 - c/sqrt(1+c^2)
#   by parts. That inverts in closed form, so the cut is DERIVED, not tuned.
# ⛔ THE SECOND SOURCE IS THE GATE. The closed form is checked against a Monte
# Carlo over the SHIPPED `resolution()` in `--selftest`, and their agreement is
# the arm — a threshold derived from the thing it thresholds would be the defect
# this file already records three times.
# [[feedback-widening-a-gate-needs-a-second-source]]
# [[feedback-two-readings-are-not-two-witnesses]]
BIAS_ALPHA = 0.05           # family-wise, over ALL units, per run
_BIAS_CUT_CACHE = {}


def bias_cut(n, units, alpha=BIAS_ALPHA):
    """The `|d| / se` cut-off whose FAMILY-WISE false-positive rate over `units`
    units is `alpha`, on identical trees, at `n` readings a side.

    Exact at n = 2 (the closed form above). For n > 2 the median is not the mean
    and there is no closed form, so the quantile is taken from a SEEDED Monte
    Carlo over `resolution()` itself — deterministic run to run, and checked
    against the closed form at n = 2 by `--selftest`."""
    if units < 1 or n < 2:
        return float("inf")
    key = (n, units, round(alpha, 6))
    if key in _BIAS_CUT_CACHE:
        return _BIAS_CUT_CACHE[key]
    q = 1.0 - (1.0 - alpha) ** (1.0 / units)      # Sidak, per unit
    if n == 2:
        c = (1.0 - q) / math.sqrt(q * (2.0 - q))
        cut = c * math.sqrt(2.0) / MEDIAN_SE_FACTOR
    else:
        cut = _bias_null_quantile(n, 1.0 - q)
    _BIAS_CUT_CACHE[key] = cut
    return cut


def _bias_null_draws(n, trials, seed, shift=0.0):
    """|d|/se on identical trees (plus an optional true bias), through the
    SHIPPED statistic. The ratio is location- and scale-free, so standard
    normals are not an assumption about milliseconds."""
    rng = random.Random(seed)
    out = []
    for _ in range(trials):
        bs = [rng.gauss(0.0, 1.0) for _ in range(n)]
        hs = [rng.gauss(0.0, 1.0) + shift for _ in range(n)]
        se = resolution(bs, hs)
        if se in (0.0, float("inf")):
            continue
        out.append(abs(statistics.median(hs) - statistics.median(bs)) / se)
    return out


def _bias_null_quantile(n, p, trials=120000, seed=20260906):
    xs = sorted(_bias_null_draws(n, trials, seed))
    return xs[min(len(xs) - 1, int(math.ceil(p * len(xs))) - 1)]


# ⛔ A SAFETY BOUND IS FREE TO A GATE THAT NEVER SPEAKS, so the arm carries its
# LIVENESS bound too and prints it. `bias_detectable` is the smallest true bias,
# in units of one pass's standard deviation, that the calibrated cut catches with
# probability `power` at `n` repeats. Measured over the same generator as the
# cut. MEASURED, not guessed, and it refuted the figure this comment first
# carried: at n = 2 the answer is **30.6x** one pass's own spread, where the
# draft said ~17. The CI job's `--repeats 2` buys an arm
# that cannot see anything, and a green from a blind arm is a VOID, not a pass.
# [[feedback-measure-a-gates-error-rates]]
@functools.lru_cache(maxsize=None)
def bias_detectable(n, cut, power=0.90, trials=20000, seed=71):
    # Cached (D650): the draws are seeded, so the answer is a function of the arguments; a stubbed self-test asked the
    # same question once a case, about 7 s each time.
    lo, hi = 0.0, 1.0
    def hit(d):
        xs = _bias_null_draws(n, trials, seed, shift=d)
        return sum(1 for x in xs if x > cut) / max(1, len(xs))
    for _ in range(40):
        if hit(hi) >= power:
            break
        lo, hi = hi, hi * 2.0
        if hi > 4096.0:
            return float("inf")
    for _ in range(18):
        mid = (lo + hi) / 2.0
        if hit(mid) >= power:
            hi = mid
        else:
            lo = mid
    return hi


def repeats_to_decide(n, se, margin):
    """How many repeats a side would need for K*se to clear `margin`.

    ⚠️ A PROJECTION AND LABELLED ONE. It reads this run's noise forward on the
    assumption that the next run's is the same, which is exactly the assumption a
    loaded box breaks. It is a price, not an allowance: the re-run measures its
    own noise afresh and may refuse again."""
    if se in (0.0, float("inf")) or margin <= 0 or n < 2:
        return None
    need = n * (K_SIGMA * se / margin) ** 2
    return max(n + 1, int(math.ceil(need)))


# ⭐⭐ THE PRICE CARRIES ITS OWN LIMIT, BECAUSE A PROJECTION PRINTED BARE READS AS
# AN ALLOWANCE. `repeats_to_decide` is explicit in its own docstring that this
# number is "a price, not an allowance: the re-run measures its own noise afresh
# and may refuse again" — and that sentence lives in a DOCSTRING, where no reader
# of a CI log has ever been. What the verdict's reader saw was `~N repeats a side
# would decide it` with nothing attached, and `.github/workflows/ci.yml` told them
# to raise the step's `--repeats` to whatever N said. A limit printed anywhere but
# beside the verdict is a limit the verdict's reader never sees.
# [[feedback-a-remedy-is-an-ungated-claim]]
#
# ⛔ AND THE BARE LINE HID A SPLIT THE COMMENT AT THE PRINT SITE ALREADY KNEW
# ABOUT: `~8` and `~47` were printed in the SAME SENTENCE SHAPE, and only one of
# them names an act anybody will ever take. Measured over this repository's own
# verdict ledger (`docs/ci-kernel-verdicts.jsonl`, 59 `Tests.Coverage` readings,
# every one taken at `--repeats 6`), the eight refusals fall into two populations
# with a wide gap and NOTHING in between:
#
#     need/n <= 1.83    a NOISY BOX under a cheap commit   (need 8, 8, 10, 10, 11)
#     need/n >= 3.83    the DELTA itself eats the budget    (need 23, 27, 47)
#
# ⇒ The threshold below sits in that gap. It is DERIVED from that corpus rather
# than chosen: no refusal this repository has ever recorded has a ratio between
# 1.83 and 3.83. [[feedback-a-category-is-a-hypothesis-about-its-members]]
#
# ⭐⭐ AND THIS REPOSITORY ALREADY KNEW, IN A FILE THAT DOES NOT PRINT THE NUMBER.
# `delta_repair_price.py` says it outright: `need` "divides by |delta - budget|,
# so a commit landing ON its budget needs an unbounded N — and that N is a fact
# about THE COMMIT, not about the instrument", with a measured worst case asking
# for 587,413 repeats a side. It therefore carries `need_R`, THE SAME PROJECTION
# WITH THE COMMIT TAKEN OUT OF IT, and prints its cost in minutes a merge.
# ⇒ 🔑 THE SPLIT BELOW IS THAT TOOL'S `need` vs `need_R`, REDISCOVERED FROM THE
# LEDGER BECAUSE THE PRICING TOOL'S INSIGHT NEVER REACHED THE GATE THAT PRINTS
# THE NUMBER. The analysis lived one directory over, in the one place a reader
# staring at a red CI run would never open.
REPEATS_BUYABLE = 2.0
# ⚖️ AND THE TEST IS ON `need`, NOT ON `need / n` (2026-09-22). `need = n·(K·se/margin)²` with
# `se = σ/√n`, so `need = K²σ²/margin²` and THE `n` CANCELS: the diagnosis is a fact about the
# box (σ) and the commit (margin), never about how many repeats the caller happened to buy. A
# ratio made it one. Measured: the same σ and margin read `need 7` at n=3 (ratio 2.33, "make the
# commit cheaper") and at n=4 (ratio 1.75, "buy repeats"), on a unit whose branch changed no file
# at all, so "make the commit cheaper" named an act that could not exist. The corpus above was
# taken at n=6, so its threshold IS `need > 2.0 × 6 = 12`, in the same empty gap (11 … 23).
# ⛔ `need` arrives FLOORED at n+1 (`repeats_to_decide`), so at CI's `--repeats 12` every refusal
# reads ≥ 13 whatever the box did. A floored value says nothing about σ, so it can never be the
# commit-cost reading. Hence `max(…, n + 1)` below.
# [[feedback-match-the-gate-units-to-the-growth-law]]
COMMIT_COST_NEED = int(REPEATS_BUYABLE * 6)


def price_of_an_answer(need, n):
    """The `~N repeats` sentence WITH the limit that rides beside it.

    Splits a refusal by whether repeats are the lever at all, because the two
    cases ask opposite acts of the reader: one is bought with wall clock, and
    the other cannot be bought at any n the gate will ever be given."""
    ratio = need / n if n else float("inf")
    if need > max(COMMIT_COST_NEED, n + 1):
        return (f"~{need} repeats a side would decide it — but that is "
                f"{ratio:.1f}x this run's {n}, so THIS IS A COMMIT-COST REFUSAL, "
                f"NOT A NOISY BOX: the delta sits too close to its budget for "
                f"repeats to be the lever. Make the commit cheaper")
    return (f"~{need} repeats a side would decide it — this run's own noise read "
            f"forward, so it is a PRICE AND NOT AN ALLOWANCE: the re-run measures "
            f"its noise afresh and may refuse again")



# ⭐ THE COMPARISON ITSELF, FACTORED OUT SO THERE IS EXACTLY ONE OF IT (D192).
# `judge_delta` below REFUSES a one-sided unit by design — a unit present on one
# side only is not a paired measurement — so the NEW-UNIT arm in `verdict()`
# cannot call it and needs the same three-way question against an absolute
# ceiling. That would have been a FOURTH copy of these six lines, in a file whose
# D154 note records the third being removed for precisely this reason: copies are
# born in agreement and diverge on the next ordinary edit, silently, and here the
# thing that would diverge is the rule that decides every verdict this gate gives.
# [[feedback-a-duplicate-born-in-agreement]]
def three_way(x, band, allowance):
    """OVER / ok / UNMEASURABLE for ONE quantity, its band, and ONE allowance.

    ⛔ The middle verdict is not a rounding case: it means the band straddles the
    allowance, so THIS RUN cannot say which side of it `x` is on."""
    if x - band > allowance:
        return "OVER"
    if x + band < allowance:
        return "ok"
    return "UNMEASURABLE"


# ⭐⭐⭐ THE THREE-WAY VERDICT FOR **ONE** UNIT, IN ONE PLACE (D154).
#
# `verdict()` below judges a whole readings blob and prints a report; this is the
# rule it applies, per unit, with nothing printed. It is factored out because the
# repository now has THREE callers of the same six lines — this gate, the pricing
# tool (`delta_repair_price.judge`), and the DRIFT gate (`kernel_drift.py`) — and
# a third copy would have been born in agreement with the other two and diverged
# on the next ordinary append.
# [[feedback-a-duplicate-born-in-agreement]]
#
# ⛔ THE MIDDLE VERDICT IS NOT A ROUNDING CASE. `UNMEASURABLE` means the band
# straddles the allowance, so THIS RUN cannot say which side the delta is on. It
# must never be collapsed into either neighbour: reported as `ok` it is a pass
# nobody measured, and reported as `OVER` it is a conviction built out of noise.
def judge_delta(bs, hs, budget_ms):
    """One unit's verdict: {d, se, band, budget, verdict, need, n, margin} or None.

    `budget_ms` is passed IN rather than computed here, because the accumulated
    allowance of a k-batch window is not one budget and the decision of what a
    window is entitled to belongs at the call site, where it can be read."""
    if not bs or not hs:
        return None
    d = statistics.median(hs) - statistics.median(bs)
    se = resolution(bs, hs)
    band = K_SIGMA * se
    v = three_way(d, band, budget_ms)
    n_side = min(len(bs), len(hs))
    return {"d": d, "se": se, "band": band, "budget": budget_ms, "verdict": v,
            "need": repeats_to_decide(n_side, se, abs(d - budget_ms)),
            "n": n_side, "margin": d - budget_ms}


class PassNeverStarted(SystemExit):
    """D583: the profiler died because the fleet wrapper never started Lean (a lock-wait abort, a door refusal). Still
    `SystemExit(2)`, so a caller that does not retry refuses exactly as before; `measure` takes the pass again."""


def profile(worktree, decl_mods, shard=None, only=None):
    """`only` (D506): module FILES to restrict the pass to, passed as `--only-files`; the build then covers only what
    those files import. This file's gate never passes it. Its three callers: `ku_delta.py --selftest-measure` (D506),
    the ku-delta GATE's ms half (D508: `ku_delta.measure` profiles A′'s ms units alone), and arm 2 of this file's
    `--selftest-measure` (row 213, D511, through `measure(only=…)`). The JSON then carries `"only"`, `measure` refuses a
    pass whose JSON does not report the scope it asked for, and `verdict` refuses a scoped reading unless its caller
    says it is scoped."""
    r = subprocess.run([sys.executable, KCOST, "--emit-json", "--root", worktree,
                        "--decl-modules", ",".join(decl_mods)]
                       + (["--shard", shard] if shard else [])
                       + ([kernel_cost.ONLY_FLAG, ",".join(only)] if only else []),
                       capture_output=True, text=True)
    if r.returncode != 0:
        # ⛔ A GATE THAT REFUSES MUST SAY WHAT IT SAW (D94): a refusal with no
        # reading attached turns a remote failure into a local re-run, and for a
        # TIMING gate the local re-run answers a different question.
        print(f"⛔ the profiler failed on {worktree}:\n{r.stdout}\n{r.stderr}")
        if lean_route.never_started_in(r.stderr):
            raise PassNeverStarted(2)
        sys.exit(2)
    for line in reversed(r.stdout.splitlines()):
        if line.startswith("{"):
            return json.loads(line)
    print(f"⛔ the profiler produced no JSON for {worktree}:\n{r.stdout}\n{r.stderr}")
    sys.exit(2)


# ⭐ THE BASE IS "THE TREE THIS CHANGE IS A CHANGE TO", and which commit that is
# depends on where the head sits: a branch's base is where it left the trunk, a
# trunk commit's base is its parent.
#
# ⛔ AND THE TRUNK MAY NOT BE A LOCAL BRANCH.  `actions/checkout` leaves a runner
# with a detached HEAD and no local `master`, so a gate that only knows the name
# `master` reports a git error on the machine it was registered for.  The
# candidates are tried in order and the one that RESOLVES is used; if none does,
# the gate refuses rather than inventing a base.
# ⚖️⭐ THE SUBJECT MUST EXIST BEFORE THE INSTRUMENT IS ASKED TO RESOLVE IT.
# Helm ruling, 2026-09-11: a commit that changes nothing `lake` reads has a
# kernel delta of ZERO BY CONSTRUCTION, and measuring it can only return noise —
# which this gate then classifies against a threshold. Measured that night on two
# runner runs of two NULL pairs: delta -600 (ok) and +1650 (UNMEASURABLE), band
# ~0.55 of budget both times. ⇒ THE VERDICT WAS A PROPERTY OF THE RUN, NOT OF THE
# COMMIT. Refusing is right when the subject EXISTS and the instrument cannot
# resolve it; it is wrong when the subject does not exist, and those were one
# code path. [[feedback-a-route-cannot-see-its-subject]]
#
# ⛔⛔ THE PREDICATE IS NOT "NO `.lean` CHANGED", AND THAT WAS MY FIRST DRAFT.
# `kernel_drift.py` already outlawed exactly that shape in its own exemption
# bucket: "an `else` is not an argument, it is whatever is left. Its gaps ALL
# fall to exempt, which is the direction that reports no work." A bare `.lean`
# test would SKIP a `lean-toolchain` bump, a `lake-manifest.json` repin, or a
# `lakefile.toml` edit — none of which is a `.lean` and every one of which moves
# every reading in the tree.
# ⇒ SO THE ARGUED CLASSIFIER IS REUSED RATHER THAN RE-MINTED. A second copy of
# that roster is a duplicate born in agreement, and the agreement would have been
# supplied by my own reasoning. `kernel_drift` is imported LAZILY because it
# imports THIS module at its top level; a module-level import here is circular.
def null_pair_reason(base, head, cwd=None):
    """Why this range cannot have moved kernel time, or None if it might have.

    Returns None whenever ANY changed path is a `.lean` that a profiled unit reads, a
    PROFILER_PATH, or UNCLASSIFIED — the inverted default, inherited from `kernel_drift`
    rather than re-argued. Only a range whose every path carries a STATED reason skips.

    ⭐ ROW 390 (D650 §2): ONE KIND OF `.lean` CARRIES A REASON, a `[[lean_exe]]` root that the
    profiler does not list and nothing imports (`Main.lean`), by kernel_drift's own predicate,
    asked at both revisions. The ledger has argued it since #176; this job went on measuring,
    as "a free null-model control". It was not free: #292 changed one string in `Main.lean`,
    ten shards read for 13 runner-hours, and the job ended UNMEASURABLE on two units whose
    Δku was +0, because one runner was loud.

    ⛔ `cwd` EXISTS SO THIS CAN BE ARMED AGAINST A FIXTURE REPO. `git()` binds its
    default `cwd=ROOT` at DEFINITION time, so reassigning the module global does
    nothing and every arm would have to run against the live repository — where
    the interesting cases (a toolchain bump alone, an unclassified path) cannot be
    constructed without committing them. A gate with no callable surface cannot be
    armed. [[feedback-a-gate-with-no-callable-surface]]
    """
    _cwd = cwd or ROOT
    changed = [p for p in git("diff", "--name-only", "--no-renames", base, head, cwd=_cwd).split("\n") if p.strip()]
    if not changed:
        return "the two trees are identical — nothing changed at all"
    import kernel_drift as _kdrift          # lazy: see the note above
    reasons, memo = [], {}
    for path in sorted(changed):
        if path.endswith(".lean"):
            why = _kdrift.unprofiled_root_reason(path, base, head, _cwd, memo)
            if why is None:
                return None                  # the subject itself
            reasons.append((path, why))
            continue
        if path in _kdrift.PROFILER_PATHS:
            return None                      # moves the reading or the allowance
        why = _kdrift.exempt_reason(path)
        if why is None:
            return None                      # UNCLASSIFIED ⇒ measure, never skip
        reasons.append((path, why))
    return reasons


# ══ ROW 85 (2026-11-24): A STEP THAT CHANGES ONLY THE METHOD OR THE ALLOWANCE ══════════════
# #207 and #208 changed only PROFILER_PATHS (a classifier, a comment in kernel_cost.py), so
# the gate MEASURED, as it must, and base and head elaborated the SAME `.lean` tree. Both
# attempt-1 runs read UNMEASURABLE on runnervm0hi8g and each cost a ~4 h re-roll. The ms
# delta of every unit on such a step is ZERO BY CONSTRUCTION: `profile()` runs THIS
# checkout's kernel_cost.py over BOTH worktrees, so a changed METHOD is applied to both
# sides, and the budget and ceiling files are ALLOWANCES, which reach no reading at all.
# ⇒ The gate still MEASURES (the method change is exercised and its readings are printed),
#   and passes on the IDENTITY instead of reading noise as a verdict.
# ⛔ NOT EVERY PROFILER_PATH QUALIFIES: `lean-toolchain` and `lake-manifest.json` move every
#   reading in the tree, so they keep the ordinary verdict. The classifier is the same
#   inverted default as null_pair_reason: every OTHER changed path must carry a stated
#   exemption, and any `.lean`, lakefile or unclassified path measures and is judged.
# ⚠️ THE LIMIT, printed beside the verdict: a changed method CAN move readings (both sides
#   equally), so the absolute readings printed under an IDENTITY are readings of the NEW
#   method; and a reading that differs between two copies of one tree is a fact about the
#   box (D141, D145), posted if it is large, never a verdict on the code.
METHOD_PATHS = ("scripts/kernel_cost.py", "scripts/kernel_delta.py",
                "scripts/kernel_delta_budget.txt", "scripts/kernel_ceilings.txt")


def identity_reason(base, head, cwd=None):
    """The method/allowance paths a range changes, if that is ALL it changes; else None.

    Returns None when the range changes no METHOD_PATH (null_pair_reason decides that
    case), or when ANY changed path is a `.lean` that a profiled unit reads, a `lakefile.*`,
    another PROFILER_PATH (the toolchain, the manifest) or a path with no stated exemption."""
    _cwd = cwd or ROOT
    changed = [p for p in git("diff", "--name-only", "--no-renames", base, head, cwd=_cwd).split("\n") if p.strip()]
    import kernel_drift as _kdrift          # lazy, as in null_pair_reason
    method, memo = [], {}
    for path in sorted(changed):
        if path.endswith(".lean") and _kdrift.unprofiled_root_reason(path, base, head, _cwd, memo):
            continue                         # row 390: no profiled unit reads it
        if path.endswith(".lean") or os.path.basename(path).startswith("lakefile"):
            return None
        if path in METHOD_PATHS:
            method.append(path)
            continue
        if path in _kdrift.PROFILER_PATHS or _kdrift.exempt_reason(path) is None:
            return None
    return method or None


def identity_finish(rc, method, base, head):
    """Print the IDENTITY verdict for a measured method-only step and return rc 0."""
    was = {0: "CLEAN", 1: "FAILED", 3: "UNMEASURABLE"}.get(rc, f"rc {rc}")
    print(f"⚖️  IDENTITY — {base[:9]} → {head[:9]} changes no `.lean`, lakefile, toolchain or "
          f"manifest; it changes only the method or the allowance:")
    for p in method:
        print(f"     {p}")
    print(f"   ⇒ base and head elaborate the SAME tree, so every unit's ms delta is ZERO BY "
          f"CONSTRUCTION. The readings above would have read {was}; that is printed as a "
          f"reading of this box, not as this gate's verdict. rc 0 (row 85).")
    print("   LIMIT: a changed method CAN move readings, on both sides alike, so the absolute "
          "readings above are the NEW method's. A large difference between the two copies "
          "of one tree is a finding about the box, to post, not a verdict on the code.")
    return 0


def resolve_base(head):
    trunk = None
    for cand in ("master", "origin/master", "refs/remotes/origin/master"):
        if subprocess.run(["git", "rev-parse", "--verify", "--quiet", cand],
                          cwd=ROOT, capture_output=True).returncode == 0:
            trunk = cand
            break
    if trunk is None:
        print("⛔ no `master` or `origin/master` in this clone, so the base of "
              "this change cannot be resolved. Pass --base explicitly; a gate "
              "that guessed one would be comparing against a tree nobody chose.")
        sys.exit(2)
    on_trunk = subprocess.run(["git", "merge-base", "--is-ancestor", head, trunk],
                              cwd=ROOT, capture_output=True).returncode == 0
    return git("rev-parse", f"{head}^") if on_trunk else git("merge-base", trunk, head)


def box_stamp():
    try:
        la1, la5, la15 = os.getloadavg()
        load = f"{la1:.2f}/{la5:.2f}/{la15:.2f}"
    except (AttributeError, OSError):
        # ⛔ AttributeError, NOT JUST OSError: off POSIX `os.getloadavg` does not
        # EXIST, so the POSIX-only failure mode is an AttributeError and this
        # `except` never fired. `kernel_cost.py` already carried both; this file
        # did not. [[feedback-naming-a-defect-is-not-finding-its-siblings]]
        load = "unavailable"
    return (f"BOX {socket.gethostname()} · {platform.platform()} · "
            f"{os.cpu_count()} cpus · load(1/5/15) {load} · "
            f"{time.strftime('%Y-%m-%d %H:%M:%S %Z')}")


# ⭐ D583 (row 293): A RUN OF HOURS LANDS EACH FINISHED PASS ON DISK, AND A START THAT NEVER RAN LEAN COSTS ONE PASS.
# KZ11 (katmai, 2026-12-18) lost 7 finished passes of 8, about 8 h, because the box's door gate refused ONE start of the last
# pass and the readings lived in this process until the end. Two rules, and each is narrow on purpose:
#   RETRY   only a pass whose profiler died on `lean_route`'s own "Lean NEVER STARTED" line, taken again WHOLE, at most
#           PASS_TRIES times, PASS_RETRY_WAIT s apart, each printed. ⚠️ That line means rc 75 or 76, and a box's door gate also
#           exits 75 when it YIELDS, killing a build that was running (D583 §5). Either way the try leaves NO reading, so nothing
#           is averaged away. A tree that does not compile, an unreadable profile or a scope mismatch is never retried: a second
#           try could hide a real failure.
#   REUSE   only with `--passes DIR`, and only a pass whose KEY equals this run's (`pass_key`): both revisions, the number of
#           repeats, the scope, the box, the route to Lean with the wrapper's own bytes, every variable Lean, lake or elan
#           reads, and the bytes of the tools that take a reading. Anything else in DIR REFUSES before any work.
# ⚠️ NOT COVERED: a resumed run's passes are not contiguous in time, so ABBA cancels a drift only within each launch. The
# passes say which were reused (`"reused"`), the record carries it (`pass_conditions`), and the reader judges it. A reused pass
# is the SAME reading: for an independent one, name a new DIR.
PASS_TRIES, PASS_RETRY_WAIT = 4, 120
PASS_FILE = re.compile(r"^pass-(\d+)-(base|head)\.json$")


def pass_sides(repeats):
    """The side of every pass in the order `measure` takes them (ABBA): pass n is element n - 1."""
    return [s for rep in range(repeats) for s in (("base", "head") if rep % 2 == 0 else ("head", "base"))]


# The files a reading passes through: the profiler, every file of scripts/ it imports (an arm derives them), and this one.
READERS = ("kernel_cost.py", "kernel_delta.py", "lean_route.py", "portable.py", "scratch.py", "threads_ab.py")


def pass_key(base_sha, head_sha, repeats, decl_mods, shard, only, tools_at=None):
    """What makes a saved pass THIS run's: compared whole, and a difference is named field by field. A field errs toward
    REFUSING: a comment edited in a tool or in the wrapper costs the passes, and no reading is ever mixed in. `tools_at` is
    the selftest's copy of scripts/."""
    digest = lambda data: hashlib.sha256(data).hexdigest()[:16]     # noqa: E731

    def of(p):
        with open(p, "rb") as f:
            return f.read()
    at = tools_at or os.path.dirname(KCOST)
    how, exe = lean_route.route()
    return {"base": base_sha, "head": head_sha, "repeats": repeats, "machine": socket.gethostname(), "shard": shard,
            "only": list(only) if only else None, "decl_mods": list(decl_mods),
            "route": f"{how} {digest(of(exe))}" if how == "wrapper" else how,
            "env": {k: v for k, v in sorted(os.environ.items()) if k.startswith(("LEAN_", "LAKE_", "ELAN_"))},
            "tools": digest(b"".join(hashlib.sha256(of(os.path.join(at, f))).digest() for f in
                                     READERS + ((os.path.basename(kernel_cost.SHARD_FILE),) if shard else ())))}


def load_passes(d, key, repeats):
    """{n: reading} of the passes already saved in `d`, or a refusal (exit 2) that says what does not fit. Read whole before
    a worktree is made, and `d` is proved writable here: a directory that cannot keep a pass is found now, not in an hour."""
    def no(why):
        print(f"⛔ --passes {d}: {why}. Refused before any pass was taken.")
        sys.exit(2)
    try:
        os.makedirs(d, exist_ok=True)
        with tempfile.TemporaryFile(dir=d):
            pass
        names = sorted(os.listdir(d))
    except OSError as e:
        no(f"cannot keep a pass there ({e})")
    sides, out = pass_sides(repeats), {}
    for name in names:
        m = PASS_FILE.match(name)
        if not m:
            continue
        n, side = int(m.group(1)), m.group(2)
        try:
            with open(os.path.join(d, name), encoding="utf-8") as f:
                rec = json.load(f)
            got, r = rec["key"], rec["reading"]
        except (OSError, ValueError, KeyError, TypeError) as e:
            no(f"{name} is not a saved pass ({type(e).__name__}: {e})")
        if not isinstance(got, dict) or not isinstance(r, dict):
            no(f"{name} is not a saved pass (its key or its reading is no object)")
        if got != key:
            no(f"{name} was taken by another run: "
               + "; ".join(f"{k} {str(got.get(k))[:60]!r}, this run {str(key.get(k))[:60]!r}"
                           for k in sorted(set(got) | set(key)) if got.get(k) != key.get(k)))
        if n in out or not 1 <= n <= len(sides) or sides[n - 1] != side or (r.get("pass"), r.get("side")) != (n, side):
            no(f"{name} is not pass {n} of a {repeats}-repeat run ({len(sides)} passes, ABBA)")
        if not isinstance(r.get("modules"), dict):
            no(f"{name} is not a saved pass (its reading holds no modules)")
        out[n] = r
    if sorted(out) != list(range(1, len(out) + 1)):
        no(f"the saved passes {sorted(out)} are not the first {len(out)} of the run, so one is missing")
    return out


def save_pass(d, key, r):
    """One finished pass, whole or not at all (written beside, then renamed). A disk that refuses it does not end the run:
    the reading is still in memory, so it warns."""
    f = os.path.join(d, f"pass-{r['pass']:02d}-{r['side']}.json")
    try:
        with open(f + ".part", "w", encoding="utf-8") as out:
            json.dump({"key": key, "reading": r}, out)
        os.replace(f + ".part", f)
    except OSError as e:
        print(f"  ⚠️ pass {r['pass']} ({r['side']}) was NOT saved to {f} ({e}); the run goes on holding it", flush=True)


def take_pass(take, n, side):
    """(reading, seconds, tries) — `take()`, again whole when Lean never started, at most PASS_TRIES times. The seconds are the
    last try's alone: a wait is in no reading."""
    for t in range(1, PASS_TRIES + 1):
        t0 = time.time()
        try:
            return take(), round(time.time() - t0, 1), t
        except PassNeverStarted:
            print(f"  pass {n} ({side}): Lean NEVER STARTED, try {t} of {PASS_TRIES} at {time.strftime('%F %T %Z')}; "
                  + (f"the pass is taken again whole in {PASS_RETRY_WAIT} s" if t < PASS_TRIES else "giving up (exit 2)"),
                  flush=True)
            if t == PASS_TRIES:
                raise
            time.sleep(PASS_RETRY_WAIT)


def measure(base_rev, head_rev, repeats, keep=None, plant=None, shard=None, only=None, passes=None):
    """Alternating passes over two detached worktrees. Returns a readings dict.

    `passes` (D583): a directory that keeps each finished pass and gives a relaunch of the SAME run its finished ones
    back (`load_passes` refuses any other). Never beside `plant`: a planted tree is not the revision its key would name.

    `only` (row 213, D511): module FILES each pass builds and profiles, passed to `profile` and recorded in the
    result as `"only"`, so `verdict` refuses the reading unless its caller declares it scoped. Its one caller is
    arm 2 of `--selftest-measure`; no gate path passes it. It does not combine with `shard` (kernel_cost refuses
    the pair, and this refuses it first, before any worktree is made).

    ⚠️ THE ALTERNATION IS THE METHOD AND NOT A FLOURISH. Profiling one tree three
    times and then the other three times measures the difference between the
    first half of the run and the second half as surely as it measures the
    difference between the trees.

    ⛔⛔ AND `ABAB` DOES NOT CANCEL A MONOTONE DRIFT — this docstring said it did,
    for as long as the function has existed, and it is arithmetically false. Under
    ABAB the base sits at passes 1, 3, ..., 2n-1 and the head at 2, 4, ..., 2n, so
    the head's median is exactly ONE PASS later than the base's at EVERY repeat
    count: a drift of s ms per pass lands as a bias of exactly s ms, which no
    number of repeats reduces. Driven with the noise switched off, the old order
    returned -30.00 ms against a -30.00 ms/pass drift. The order is now ABBA —
    the pair reverses every repeat — which cancels a LINEAR drift exactly (0.00 ms
    on the same probe) and a curved one only partly. That limit is stated rather
    than implied: this is a reduction, not an immunity.
    ⭐ The repo already knew: `kernel_delta_history.py` sweeps forward then REVERSE
    for this exact reason, and has since it was written. Two tools, one repo, and
    the one with the wrong design carried the sentence asserting the right one.
    [[feedback-a-citation-is-an-ungated-claim]]"""
    if only and shard:
        print(f"⛔ measure: only={only!r} with shard={shard!r}: a pass is scoped by one or the other, never both "
              f"(`--only-files` refuses `--shard`). Refused before any worktree was made.")
        sys.exit(2)
    decl_map = gated_declarations()
    decl_mods = sorted(decl_map)
    if shard:
        # D474: a gated declaration is read in the shard that reads its module, and only there.
        _i, _n = kernel_cost.parse_shard(shard)
        _pn, _explicit = kernel_cost.read_shard_plan()
        decl_mods = [m for m in decl_mods if kernel_cost.shard_of(m, _pn, _explicit) == _i]
    if passes and plant:
        print("⛔ measure: passes= with plant=: a planted tree is not the revision a saved pass would be keyed on. Refused.")
        sys.exit(2)
    key = pass_key(git("rev-parse", base_rev), git("rev-parse", head_rev), repeats, decl_mods, shard, only) if passes else None
    saved = load_passes(passes, key, repeats) if passes else {}
    if saved:
        print(f"── {len(saved)} of {2 * repeats} passes REUSED from {passes}: the same readings, not new ones", flush=True)
    tmp = keep or tempfile.mkdtemp(prefix="x86lean-delta-")
    base_wt, head_wt = os.path.join(tmp, "base"), os.path.join(tmp, "head")
    made = []
    try:
        for wt, rev in ((base_wt, base_rev), (head_wt, head_rev)):
            if not os.path.exists(wt):
                git("worktree", "add", "--detach", wt, rev)
                made.append(wt)
        if plant:
            plant(head_wt)
        readings = {"base": [], "head": []}
        pair = (("base", base_wt), ("head", head_wt))
        for rep in range(repeats):
            for side, wt in (pair if rep % 2 == 0 else pair[::-1]):
                n = len(readings["base"]) + len(readings["head"]) + 1
                if n in saved:
                    readings[side].append(dict(saved[n], reused=True))
                    print(f"  pass {side:<4} load1={fmt_load(saved[n]['load1'])}  {saved[n]['secs']:>4.0f}s  REUSED: pass {n}",
                          flush=True)
                    continue
                r, secs, tries = take_pass(lambda: profile(wt, decl_mods, shard, only), n, side)
                # D511 §3 (kent's LOW 4 on #250): the scope is CHECKED per pass, not assumed from the argument. The
                # profiler's JSON reports the files it was restricted to (`"only"`, None when whole); a pass reporting
                # anything else read something other than what this record would claim (a dropped `--only-files`
                # builds and reads the whole tree while the result still says `"only"`).
                if r.get("only") != (list(only) if only else None):
                    print(f"⛔ measure: the pass on {side} asked only={list(only) if only else None!r} and the profiler "
                          f"reports only={r.get('only')!r}. Refused: the reading is not of the scope its record claims.")
                    sys.exit(2)
                r["secs"] = secs
                if tries > 1:
                    r["tries"] = tries
                # ⛔ THE GLOBAL PASS INDEX, STAMPED RATHER THAN RECONSTRUCTED
                # (D171). `readings` is grouped BY SIDE, so the wall-clock order
                # across the two sides is not recoverable from it without knowing
                # this loop's ordering rule — and that rule just changed from ABAB
                # to ABBA. A consumer that re-derived it would have been silently
                # wrong for every run written before the change.
                # [[feedback-an-unrecorded-rule-cannot-be-audited]]
                r["pass"] = n
                r["side"] = side
                readings[side].append(r)
                if passes:
                    now = pass_key(key["base"], key["head"], repeats, decl_mods, shard, only)
                    if now == key:
                        save_pass(passes, key, r)
                    else:
                        print(f"  ⚠️ pass {n} ({side}) was NOT saved: {', '.join(k for k in key if now[k] != key[k])} changed while the run was on; "
                              f"the run goes on holding it", flush=True)
                _read = set(r["modules"]) | set(r.get("unread") or [])
                # D474: a module another shard reads prints `other shard`, never 0; D511: one outside `only` prints
                # `outside only`, never 0
                _away = "other shard" if shard else "outside only" if only else None
                print(f"  pass {side:<4} load1={fmt_load(r['load1'])}  {r['secs']:>4.0f}s  "
                      + (f"Tests.Coverage={_away}  " if _away and "Tests.Coverage" not in _read
                         else f"Tests.Coverage={r['modules'].get('Tests.Coverage', 0):.0f}  ")
                      # an unread pass prints `-`, never 0.0: the number is what gets copied (paper, 11-13)
                      + (f"X86.Syntax={_away}" if _away and "X86.Syntax" not in _read
                         else "X86.Syntax=-" if "X86.Syntax" in (r.get("unread") or [])
                         else f"X86.Syntax={r['modules'].get('X86.Syntax', 0):.1f}")
                      + (f"  ⛔ UNREAD (omitted, not 0): {','.join(r['unread'])}" if r.get("unread") else ""),
                      flush=True)
        return {"base_rev": git("rev-parse", base_rev),
                "head_rev": git("rev-parse", head_rev),
                "planted": bool(plant), "box": box_stamp(),
                "machine": socket.gethostname(),
                "decl_map": decl_map, "readings": readings,
                **({"shard": shard} if shard else {}),
                **({"only": list(only)} if only else {})}
    finally:
        if keep is None:
            for wt in made:
                subprocess.run(["git", "worktree", "remove", "--force", wt],
                               cwd=ROOT, capture_output=True, text=True)
            shutil.rmtree(tmp, ignore_errors=True)


# ⭐⭐ THE CONDITIONS A ROW HAS TO CARRY, AND WHY MEDIANS ARE NOT ENOUGH (D171).
#
# A ledger row keeps `base_ms` (the medians) and ONE `box` stamp taken when the row
# was written. Neither can tell a later reader whether the run was quiet or loud,
# and NEITHER CAN SHOW A DRIFT — which is the failure this same session found: over
# one 8-pass run, 20 of 23 units sloped the same way, the largest at +295 ms/pass,
# and under the old ABAB order that landed as a standing bias inside every delta.
# The only reason it was visible at all is that the raw readings happened to be
# saved to a scratch file. A row that outlives the readings must carry the shape.
# [[feedback-a-measurement-without-its-conditions]]
# [[feedback-a-counterbalance-must-be-symmetric]]
def pass_conditions(data):
    """Per-pass (pass, side, load1, secs) plus the run's drift, compactly.

    ⚠️ Per-pass PER-UNIT milliseconds are deliberately NOT stored: 23 units x 8
    passes x every row is a ledger nobody opens. The drift statistic is the part a
    reader acts on, and it is stored with the unit it belongs to — a slope with no
    unit name is a number a reader cannot act on."""
    rs = sorted([r for side in ("base", "head") for r in data["readings"][side]],
                key=lambda r: r.get("pass", 0))
    if not rs or any("pass" not in r for r in rs):
        # ⛔ ABSENT, NOT ZERO. Readings taken before the pass stamp existed cannot
        # have their order recovered, and a fabricated order would produce a drift
        # figure that looks measured.
        return {"passes": None, "why": "readings carry no pass index (pre-D171)"}
    out = {"passes": [{"pass": r["pass"], "side": r["side"],
                       # ⛔ ABSENT STAYS ABSENT — the same rule the comment
                       # four lines up states for `passes`. This read
                       # `round(r.get("load1", 0.0), 2)`, which BOTH crashed on a
                       # ported producer's None (`round(None, 2)` is a TypeError)
                       # AND, where it did not crash, wrote 0.00 — a perfectly
                       # idle box — into the covariate this campaign's usability
                       # rules are argued over.
                       "load1": (None if r.get("load1") is None
                                 else round(r["load1"], 2)),
                       "secs": r.get("secs"),
                       # D583: named only where it happened, so a row of an ordinary run is byte-identical to before
                       **{k: r[k] for k in ("tries", "reused") if r.get(k)}} for r in rs]}
    units, slopes = {}, []
    for r in rs:
        for u, v in units_of(r, data["decl_map"]).items():
            units.setdefault(u, []).append((r["pass"], v))
    for u, pts in units.items():
        if len(pts) < 3:
            continue
        mx = statistics.mean([p for p, _ in pts])
        my = statistics.mean([v for _, v in pts])
        den = sum((p - mx) ** 2 for p, _ in pts)
        if den:
            slopes.append((u, sum((p - mx) * (v - my) for p, v in pts) / den, my))
    if slopes:
        worst = max(slopes, key=lambda t: abs(t[1]))
        up = sum(1 for _, sl, _ in slopes if sl > 0)
        # 3 dp, not 2: the arm that checks this compares against the STORED value,
        # and at 2 dp a slope of 4.762 stores as 4.76 — a rounding the first form
        # of that arm hid inside a tolerance wide enough to also hide a wrong
        # prediction. The precision is now part of the contract.
        out["drift"] = {"worst_unit": worst[0], "ms_per_pass": round(worst[1], 3),
                        "pct_of_median": round(100 * worst[1] / worst[2], 3) if worst[2] else None,
                        "units_sloping_up": up, "units": len(slopes)}
    return out


def verdict(data, default_ms, budgets, floor=None, quiet=False, ceilings=None, scoped=False):
    """(rc, lines) — the whole comparison, over readings that are already taken.

    Split out from `measure` so that every failure mode of the COMPARISON can be
    driven red in seconds against saved readings, instead of only after a
    seven-minute measurement that would make the probe too expensive to run.

    ⛔ `scoped` (row 213, D511): a reading that carries `"only"` read a few files, not the tree, so a CLEAN over it
    says nothing about the modules it never read. It is REFUSED (rc 2) unless the caller passes `scoped=True`, and
    the one caller that does is arm 2 of `--selftest-measure`, whose question is its plant's own module. A gate
    path (`--readings`, the merge gate) never passes it, so a saved arm-2 reading replayed as a gate is refused."""
    L = []
    def p(s=""):
        L.append(s)
        if not quiet:
            print(s)
    if data.get("only") and not scoped:
        p(f"⛔ this reading is SCOPED to {', '.join(data['only'])} (`\"only\"` in its JSON): it read those files and "
          f"what they import, not the tree, so no gate verdict can be taken from it. Refused (rc 2). Only arm 2 of "
          f"`--selftest-measure` judges a scoped reading, and it asks about its plant's module alone (D511).")
        return 2, L
    decl_map = data["decl_map"]
    sides = {s: [units_of(r, decl_map) for r in data["readings"][s]] for s in ("base", "head")}
    p(data["box"])
    p(f"base {data['base_rev'][:9]}   head {data['head_rev'][:9]}"
      + ("   ⚠️ PLANTED HEAD — this run is a PROBE" if data.get("planted") else ""))
    p(f"repeats per side: {len(sides['base'])} (passes alternated base/head)")
    p(f"loads: " + " ".join(fmt_load(r['load1']) for s in ("base", "head")
                            for r in data["readings"][s]))
    all_units = sorted(set().union(*[set(u) for u in sides["base"] + sides["head"]]))
    p()
    p(f"{'UNIT':<56}{'base':>10}{'head':>10}{'delta':>10}{'+-K*se':>9}"
      f"{'range':>9}{'budget':>9}  VERDICT")
    fail, refuse, defaulted, flags, unresolved = False, False, [], [], []
    # ⛔ ROW 61: a pass that produced NO reading for a unit is omitted from that unit's medians and its band, and
    # NAMED here, so a dropped reading can neither widen a band (the #172 X86.Syntax case) nor pass unseen.
    for _side in ("base", "head"):
        for _r in data["readings"][_side]:
            for _u in _r.get("unread") or []:
                flags.append(f"UNREAD on pass {_r.get('pass', '?')} ({_side}): {_u} — the profiler printed no "
                             f"`type checking` line; that reading is OMITTED, never scored 0.0")
    unregistered_new, unresolved_new, unread_short = [], [], []
    # ⛔ THE MACHINE THIS RUN WAS TAKEN ON. A reading without its box is not a
    # reading, and no registered ceiling may be compared against one.
    mach = run_machine(data)
    for u in all_units:
        bs = [x[u] for x in sides["base"] if u in x]
        hs = [x[u] for x in sides["head"] if u in x]
        # ⛔ ROW 61, paper's pre-read (11-13): omitting an unread pass is sound only while the side keeps two readings.
        # With EVERY head pass unread, `hs` was empty, the GONE path set h = 0.0 and the band came from base alone, so
        # the run read CLEAN at delta -base: no reading scored as zero again, one level up (at the median, not the
        # pass). An all-unread BASE side entered the NEW-unit arm the same way. Either side short ⇒ REFUSE, rc 3.
        # ⛔ ROW 61b (paper's LOW 1 on #185, driven): `units_of` emits a module's `@decl` / `@residue` units only when
        # the module total was READ, and `unread` names the MODULE. So a sub-unit of an unread module was never counted
        # here, fell to the GONE path at 0.0, and printed `0.0 … ok` under "GONE from head". A unit is unread when its
        # MODULE (the prefix before " @") is.
        _mod = u.split(" @", 1)[0]
        _ur = {s: sum(1 for r in data["readings"][s] if _mod in (r.get("unread") or [])) for s in ("base", "head")}
        _short = [(s, len(xs), _ur[s]) for s, xs in (("base", bs), ("head", hs)) if _ur[s] and len(xs) < 2]
        if _short:
            refuse = True
            unread_short.append((u, _short))
            p(f"{u:<56}{(f'{statistics.median(bs):.1f}' if bs else '-'):>10}"
              f"{(f'{statistics.median(hs):.1f}' if hs else '-'):>10}{'-':>10}{'-':>9}{'-':>9}{'-':>9}"
              f"  UNREAD — REFUSED ⛔")
            continue
        if not hs:
            flags.append(f"unit GONE from head: {u} "
                         f"(renamed, deleted, or below the profiler threshold)")
        b = statistics.median(bs) if bs else 0.0
        h = statistics.median(hs) if hs else 0.0
        d = h - b
        # ⚠️ TWO NUMBERS, AND ONLY ONE OF THEM IS THE TEST. `band` is K standard
        # errors of the DELTA and it is what decides; `rng` is the readings'
        # within-side range, kept because it is the plainest description of what
        # the box did during the run — a READING beside a verdict, which is this
        # file's standing habit and the reason D141 was findable at all.
        se = resolution(bs, hs)
        band = K_SIGMA * se
        rng = max((max(bs) - min(bs)) if len(bs) > 1 else 0.0,
                  (max(hs) - min(hs)) if len(hs) > 1 else 0.0)
        bandtxt = "inf" if band == float("inf") else f"{band:.1f}"

        # ⚖️⚖️⚖️ THE NEW-UNIT ARM — helm ruling 2026-09-10, D192. paris implements;
        # the design is the helm's, because paris is the party the gate convicted.
        #
        # ⛔ WHAT WAS WRONG. `b` above is `median(bs) if bs else 0.0`, so for a unit
        # with no reading on the base side the "delta" `d = h - b` is the module's
        # TOTAL COST, and `effective()` returns `max(pct/100 * 0, floor)` — THE
        # FLOOR, by arithmetic, for every relative budget. Every one of the 22
        # entries in this repository's budget file is relative, so this reached all
        # of them and not merely the units falling to @default.
        # ⇒ 🔑 FOR A UNIT WITH A HISTORY THE GATE ASKS *did this get more expensive,
        #   relative to itself?* FOR A NEW UNIT IT ASKED *does this module cost more
        #   than this box can RESOLVE?* — and `@floor` is derived in the budget file
        #   as "the resolution this box has". A NOISE FLOOR USED AS A CEILING. The
        #   floor exists to LOOSEN a percentage that is too small on a tiny module:
        #   it is a MINIMUM ALLOWANCE, and applying it as a MAXIMUM inverts its
        #   meaning. The inversion was invisible because ONE expression computes both.
        #
        # ⛔ AND IT WAS WORSE THAN A BLIND SPOT: the gate DETECTS this case and prints
        # `NEW unit in head` by name, then applies the wrong rule to it. A DETECTOR
        # THAT NAMES A CASE AND THEN MISHANDLES IT IS WORSE THAN ONE THAT IS BLIND,
        # BECAUSE ITS OUTPUT READS AS CONSIDERED.
        #
        # ⇒ A NEW MODULE IS A DECISION, NOT A REGRESSION. It is judged against the
        # ABSOLUTE ceiling registered for it — the sibling gate's existing registry,
        # no third one — and when no ceiling is registered the gate REFUSES and
        # prints the line to add. It never passes silently: that is how a
        # twenty-second module gets in, and it is the failure the old behaviour was
        # over-correcting for.
        if not bs:
            # ⚖️⚖️ THE ARM REPORTS AND REFUSES. IT NEVER CONVICTS, AND IT NEVER
            # COMPARES A CEILING ACROSS MACHINES. `fail` is deliberately never set
            # below: a new module is a DECISION, and this gate cannot judge one.
            # ⭐ EXACT (unit, machine) LOOKUP (D198). `why` still distinguishes
            # the three ways a ceiling can fail to apply, because a refusal that
            # cannot say WHICH one is a refusal a head has to reproduce by hand.
            cl = ceilings or {}
            entry, cm = ceiling_entry(cl, u, mach)
            others = machines_registered_for(cl, u)
            why = (None if entry is not None else
                   "machine-unknown" if has_machineless(cl, u) and not others else
                   f"registered for {', '.join(others)}" if others else None)
            if entry is None or mach is None:
                v, ceiltxt = "NEW — REFUSED ⛔", "-"
                refuse = True
                unregistered_new.append(
                    (u, h, "the run's own machine is unknown" if mach is None
                     else "no ceiling registered" if why is None
                     else f"its ceiling is {why}, and a ceiling from another box "
                          f"is not a loose bound — it is an unrelated number"))
                flags.append(f"NEW unit in head: {u} — head {h:.1f} ms measured on "
                             f"{mach or 'an UNKNOWN box'}; judged as NEW and REFUSED")
            else:
                ceil = entry
                ceiltxt = f"{ceil:.1f}"
                # ⭐ The SAME three-way question the rest of the file asks, and the
                # ONLY outcome that releases the refusal is a clean `ok`. Anything
                # else refuses — an over-ceiling reading is NOT a conviction here.
                if three_way(h, band, ceil) == "ok":
                    v = f"NEW ok (ceiling {ceil:.1f} @on {cm})"
                else:
                    v = "NEW — REFUSED ⛔"
                    refuse = True
                    unresolved_new.append(
                        (u, h, ceil, band,
                         repeats_to_decide(len(hs), se, abs(h - ceil)), len(hs)))
                flags.append(f"NEW unit in head: {u} — head {h:.1f} ms measured on "
                             f"{mach}; judged as NEW against a ceiling registered "
                             f"for THE SAME box ({ceil:.1f} ms @on {cm})")
            # ⚠️ THE COLUMNS SAY WHICH QUANTITY WAS JUDGED. `base` reads NEW and
            # `delta` reads `-` because for this unit the gate is NOT testing a
            # delta — printing `+9.8` under `delta` is exactly what made a total
            # cost read as an increment.
            p(f"{u:<56}{'NEW':>10}{h:>10.1f}{'-':>10}{bandtxt:>9}"
              f"{rng:>9.1f}{ceiltxt:>9}  {v}")
            continue

        if u in budgets:
            bud = effective(budgets[u], b, floor)
        elif default_ms is not None:
            bud = effective(default_ms, b, floor)
            defaulted.append(u)
        else:
            p(f"{u:<56}{b:>10.1f}{h:>10.1f}{d:>+10.1f}{bandtxt:>9}"
              f"{rng:>9.1f}{'-':>9}  NO BUDGET ⛔")
            fail = True
            continue
        # ⛔ THE THREE-WAY QUESTION, IN THIS ORDER. A delta is over budget only
        # when it is over by more than this run can have invented, and under it
        # only when it is under by more than that; everything between is the
        # instrument saying it cannot tell, which is a thing to print and not a
        # thing to break in one direction because a verdict was wanted.
        if d - band > bud:
            v = "OVER BUDGET ⛔"
            fail = True
        elif d + band < bud:
            v = "ok"
        else:
            v = "UNMEASURABLE ⛔"
            refuse = True
            n_side = min(len(bs) or 10**9, len(hs) or 10**9)
            need = repeats_to_decide(n_side, se, abs(d - bud))
            unresolved.append((u, d, bud, band, need, n_side))
        p(f"{u:<56}{b:>10.1f}{h:>10.1f}{d:>+10.1f}{bandtxt:>9}"
          f"{rng:>9.1f}{bud:>9.1f}  {v}")
    p()
    if defaulted:
        # ⛔ A DEFAULT THAT IS NOT LISTED IS A LIST WITH INVISIBLE GAPS. Every
        # unit that fell to it is named, so that a unit quietly inheriting an
        # allowance nobody chose for it is visible in the gate's own output.
        p(f"⚠️  {len(defaulted)} unit(s) fell to {DEFAULT_TAG} "
          f"{default_ms[1]:g}{'%' if default_ms[0] == 'rel' else ' ms'}"
          + (f" (floor {floor:g} ms)" if default_ms[0] == "rel" else "") + ": "
          + ", ".join(defaulted))
    for f in flags:
        p(f"⚠️  {f}")
    # ⛔ THREE REFUSALS, PRINTED SEPARATELY, BECAUSE THEY ASK DIFFERENT ACTS OF
    # THE READER. "this run cannot tell" wants repeats or a quieter box; "this
    # NEW module has no registered ceiling" wants a DECISION and one line in a
    # file. Folding them into one sentence is the shape where a missing case
    # reads as empty — and it is the shape this whole ruling is about.
    if unresolved:
        p(f"⛔ delta gate UNMEASURABLE — for the unit(s) below, this run's own "
          f"uncertainty band straddles the budget, so the readings above do NOT "
          f"say which side of it this commit is on. They are printed, and they "
          f"are not a verdict.")
        # ⭐ THE PRICE OF AN ANSWER, PER UNIT, BECAUSE A REFUSAL THAT NAMES NO
        # REMEDY IS A WALL. The projection is `n * (K*se / |delta - budget|)^2`:
        # the band falls as 1/sqrt(n), so the repeats needed rise as the SQUARE
        # of how close the delta sits to its budget. A commit near the line is
        # expensive to judge and that is a fact about the commit, not the gate.
        for u, d, bud, band, need, n_side in unresolved:
            margin = d - bud
            # ⛔ THREE CAUSES, NAMED SEPARATELY. A single "no remedy" sentence
            # covering all of them is the shape where a missing case reads as
            # empty: "cannot estimate its noise" and "sits exactly on the line"
            # are different facts and want different acts from the reader.
            if band == float("inf"):
                price = ("this run has a side with fewer than two readings, so it "
                         "cannot estimate its own noise at all — re-run with "
                         "--repeats 2 or more")
            elif margin == 0:
                price = "no number of repeats decides a delta sitting exactly ON its budget"
            elif need:
                price = price_of_an_answer(need, n_side)
            else:
                price = "the readings carry no spread at all, so nothing here is noise"
            p(f"   · {u}: delta {d:+.1f} vs budget {bud:.1f} "
              f"(margin {margin:+.1f}), band ±{band:.1f} ⇒ {price}")
        p(f"⛔ DO NOT WIDEN THE BUDGET. That would derive the allowance from the "
          f"noise it exists to see through. Buy repeats, quiet the box, or make "
          f"the commit cheaper — the third is the one a refusal most often means.")
    if unread_short:
        p(f"⛔ delta gate REFUSES ON AN UNREAD UNIT — the profiler printed no `type checking` line on enough passes "
          f"that a side below keeps fewer than two readings. An omitted pass is not a zero, and a side with no "
          f"spread cannot be compared: this is NOT a verdict on the commit in either direction.")
        for u, short in unread_short:
            for s, n_left, n_un in short:
                p(f"   · {u} ({s}): {n_un} pass(es) unread, {n_left} reading(s) left ⇒ re-run; if it recurs, the "
                  f"profiler is dropping this unit's line, which is a defect to find, not a budget to widen")
    if unresolved_new:
        p(f"⛔ delta gate REFUSES ON A NEW UNIT — the unit(s) below carry a ceiling "
          f"registered for THIS machine, and this run does not sit cleanly under "
          f"it. ⚠️ THIS IS NOT A CONVICTION: a new module gets no verdict from this "
          f"gate in either direction. The readings are printed and they are not a "
          f"verdict.")
        for u, h, ceil, band, need, n_side in unresolved_new:
            margin = h - ceil
            if band == float("inf"):
                price = ("this run has fewer than two readings for it, so it "
                         "cannot estimate its own noise — re-run with --repeats 2 or more")
            elif margin == 0:
                price = "no number of repeats decides a cost sitting exactly ON its ceiling"
            elif need:
                price = price_of_an_answer(need, n_side)
            else:
                price = "the readings carry no spread at all, so nothing here is noise"
            p(f"   · {u}: head {h:.1f} vs ceiling {ceil:.1f} "
              f"(margin {margin:+.1f}), band ±{band:.1f} ⇒ {price}")
    if unregistered_new:
        rel = os.path.relpath(CEIL_FILE, ROOT)
        p(f"⛔ delta gate REFUSES — {len(unregistered_new)} NEW unit(s) cannot be "
          f"judged by this gate. ⚠️ THIS IS NOT AN OVER-BUDGET FINDING and it is "
          f"deliberately not reported through that channel: a new module is a "
          f"DECISION, and a decision and a regression must not arrive wearing the "
          f"same word. Nothing here says the module is too expensive.")
        p(f"⛔⛔ AND THE REASON IS STRUCTURAL, NOT A MISSING LINE IN A FILE. A new "
          f"unit has exactly ONE reading. This gate's only sound comparison is a "
          f"RATIO of two readings of the same unit ON THE SAME MACHINE, which "
          f"divides out a per-module machine factor measured at 1.7x-3.1x. With "
          f"one reading there is no ratio to take, so the gate reports and "
          f"refuses rather than substituting the comparison it CAN make for the "
          f"one it cannot.")
        for u, h, why in unregistered_new:
            sug = max(h * kernel_cost.HEADROOM, float(kernel_cost.FLOOR_MS))
            p(f"   · {u}: head {h:.1f} ms measured on {mach or 'an UNKNOWN box'} "
              f"— {why}.")
            p(f"     To register it, take the reading ON THE MACHINE THAT RUNS THIS "
              f"GATE and add one line to {rel}:")
            # ⭐ On a runner VM the line to add is the POOL's: the next job
            # draws another VM, and a per-VM line would not release it there.
            p(f"         {u} {sug:.0f} @on "
              f"{machine_class(mach) or mach or '<machine>'}")
            # ⭐ ROW 82 (paper's read of #207): a POOL line hides which host it was read on, and the two halves of the
            # pool differ (kernel_cost's LIMIT), so the source host is printed for the registrant to copy into the
            # line's comment.
            if machine_class(mach) and mach != machine_class(mach):
                p(f"     (read on {mach}: copy that host into the line's comment; the pool's two halves differ, see "
                  f"kernel_cost.machine_class's LIMIT.)")
            p(f"     (headroom from the registry's own rule, derived not retyped: "
              f"max(measured x {kernel_cost.HEADROOM:g}, {kernel_cost.FLOOR_MS}ms). "
              f"⛔ THE `@on` IS LOAD-BEARING: an entry with no machine, or one for "
              f"another box, is treated as ABSENT — never as a loose bound.)")
        n_reg, n_new = len(ceilings or {}), len(unregistered_new)
        p(f"📌 Registering a new unit costs ONE MEASUREMENT ON THE GATE'S OWN "
          f"MACHINE: land the module behind this refusal, read its cost from this "
          f"gate's output on that box, and register that. A decision with a "
          f"measurement behind it is what a new module should cost.")
        p(f"⛔ DO NOT RUN `kernel_cost.py --register` TO CLEAR THIS. It REWRITES "
          f"THE WHOLE FILE and would re-derive all {n_reg} existing ceiling(s) "
          f"from today's box, loosening every one of them to clear "
          f"{n_new} line(s) — which is what the ceiling file's own header records "
          f"being deliberately avoided once already for Tests.Coverage. "
          f"Add the line{'s' if n_new != 1 else ''}.")
    # ⛔⛔ THE PRECEDENCE, AND IT INVERTED WITH THE RULE (D141). While the refusal
    # read `budget < spread` it was a property of the RUN — the box's noise
    # swamped the allowance — so a refusal anywhere meant no verdict anywhere,
    # and "a REFUSAL outranks an over-budget red" was right.
    #
    # Under the band it is a property of ONE UNIT and its distance from ITS
    # budget: a unit marked OVER BUDGET was convicted BEYOND this run's noise,
    # which is exactly what the refused unit says it could not establish. A
    # refusal on a second unit adds no doubt to the first, and reporting
    # UNMEASURABLE there would file a commit that certainly breaks its budget
    # under "we could not tell" — the reassuring direction, and the wrong one.
    #
    # ⇒ FAILED outranks UNMEASURABLE outranks CLEAN. Both messages still print,
    # so a refusal is never swallowed by a conviction; only the exit code ranks.
    if fail:
        p("⛔ delta gate FAILED (a unit's delta is over its budget by more than "
          "this run's own noise, or has no budget at all)."
          + (" A unit above is also UNMEASURABLE; that is printed and does not "
             "soften this — the convicted unit was decided beyond the same noise."
             if refuse else ""))
        return 1, L
    if refuse:
        return 3, L
    p("delta gate: CLEAN")
    return 0, L


# ⭐⭐ THE READINGS THE HELM ORDERED TO RIDE BESIDE EVERY MERGE.  The absolute
# ceilings are retired as a gate and kept as READINGS, box-stamped — printed
# here so that a merge's record carries both numbers without either of them
# being able to read as a verdict.
def read_ceilings():
    """{unit: ms} from `kernel_ceilings.txt`, keyed the way `units_of` names units.

    ⭐ ONE PARSER, TWO READERS (D192). The absolute readings printed beside every
    merge and the NEW-UNIT ARM below are now reading the same file through the
    same code. They were about to be two parses of one format, which is the
    duplicate-born-in-agreement shape: identical today, divergent on the next
    line-kind either one learns to read.
    ⚠️ `@perRow` entries are deliberately NOT returned. Their ceiling is per row
    and only means something multiplied by the live row count, which this file
    does not know; a unit gated per row is not a unit this arm can judge, and
    returning a per-row number as if it were milliseconds would be worse than
    returning nothing. Such a unit therefore reads as UNREGISTERED here and is
    refused by name rather than judged against a number that means something
    else."""
    # ⚖️ THE MACHINE IS PART OF THE KEY (helm ruling on D198, 2026-09-11): one unit may carry a ceiling on each box this gate
    # runs on. Keyed by unit alone, a second machine's line overwrote the first and said nothing. An entry without a machine is
    # still ABSENT to the new-unit arm, never a loose bound. The lines are read, and a second number for one key is refused, by
    # `kernel_cost.parse_ceilings`, the one reader of the file (D778).
    names = {"decl": "{} @decl {}", "tail": "{} @residue", "abs": "{}"}
    return {(names[kind].format(mod, decl), mach): val
            for kind, mod, decl, val, mach, _, _ in kernel_cost.parse_ceilings(path=CEIL_FILE) if kind in names}


# ⭐ LOOKUP IS EXACT, AND DELIBERATELY HAS NO FALLBACK. Under D198 a ceiling that
# does not name THIS box is ABSENT — never a loose bound — because the
# local↔runner factor is PER MODULE (1.7×–3.1×) and so cannot be divided out of
# an absolute number. The helpers below exist so a REFUSAL can still say what it
# DID find, which is the difference between "no ceiling" and "not yours".
#
# ⭐ ONE CLASS, AND ONLY ONE (row 62, D396): the GitHub-hosted runner VMs. A job
# draws its VM from a pool (D299), so a line keyed to one `runnervm*` name
# released a NEW unit only on the jobs that drew that VM. The spread a class
# turns on was MEASURED before the class was written: base medians on 7 distinct
# runner instances, X86.Syntax 1.45×, Tests.Coverage 1.17× (an upper bound, each
# base a different master commit), well inside the registry's 3× headroom. The
# PER-MODULE factor that forbids a fallback is the local↔runner one; it is not
# crossed here, because katmai and yukon are never in the class. The exact
# (unit, machine) line is tried FIRST and wins.
def machine_class(machine):
    """`runner-pool` for a GitHub-hosted runner VM, else None. Delegated to kernel_cost's ONE definition (row 69),
    so the registry's two parsers cannot learn different classes."""
    return kernel_cost.machine_class(machine)


def ceiling_entry(ceilings, unit, machine):
    """(ms, the machine key that matched) for THIS unit on THIS machine — the
    exact line first, then the machine's class — or (None, None)."""
    if machine is None:
        return None, None
    for m in (machine, machine_class(machine)):
        if m is not None and (unit, m) in ceilings:
            return ceilings[(unit, m)], m
    return None, None


def ceiling_for(ceilings, unit, machine):
    """The ms registered for THIS unit on THIS machine (or its class), or None."""
    return ceiling_entry(ceilings, unit, machine)[0]


def machines_registered_for(ceilings, unit):
    """Other boxes carrying a ceiling for this unit — for the refusal text."""
    return sorted(m for (u, m) in ceilings if u == unit and m is not None)


def has_machineless(ceilings, unit):
    return (unit, None) in ceilings


def run_machine(data):
    """The box a readings blob was taken on, or None if it cannot be established.

    ⛔ None is not a soft failure: a reading whose machine is unknown can be
    compared against no registered ceiling at all, because the whole point of the
    column is that an absolute number is a fact about ONE box."""
    m = data.get("machine")
    if m:
        return m
    # Fallback for blobs written before the field existed: `box_stamp()` puts the
    # hostname first, as `BOX <host> · <platform> · …`.
    b = data.get("box") or ""
    if b.startswith("BOX ") and " · " in b:
        return b[4:].split(" · ")[0].strip() or None
    return None


def absolute_readings(data):
    # ⚠️ The machine column is dropped HERE deliberately: this section prints
    # READINGS, retired as a gate, so a cross-machine number is a curiosity
    # rather than a verdict. The new-unit ARM is where the column binds.
    # ⚠️ Now that the registry is keyed by (unit, machine), this section must
    # CHOOSE. It prefers THIS run's machine and falls back to a machine-less
    # entry — never to another box's number, which would print a figure from a
    # different machine under a column headed "ceiling".
    _raw, _mach = read_ceilings(), run_machine(data)
    # The precedence is the NEW-unit arm's, widened by the same class (D396):
    # machine-less < this run's class < this run's exact machine.
    _cls = machine_class(_mach)
    ceil = {u: v for (u, m), v in _raw.items() if m is None}
    ceil.update({u: v for (u, m), v in _raw.items() if _cls is not None and m == _cls})
    ceil.update({u: v for (u, m), v in _raw.items() if m is not None and m == _mach})
    print("\n--- ABSOLUTE READINGS (RETIRED AS A GATE, 09/04 21:42; box-stamped)")
    print(f"{'UNIT':<56}{'base':>10}{'head':>10}{'ceiling':>10}   base/head")
    # ⛔ THE CLOSING SENTENCE USED TO SAY "the unchanged parent was already over
    # TWO of them" — a literal, in a tool that is reading the very numbers that
    # would say so. Prose in a gate's own output is prose, and a count in it goes
    # stale exactly like a count in a comment (D41, D65, D94). It is DERIVED now,
    # and it names the units rather than counting them.
    over_base, over_head = [], []
    ub = [units_of(r, data["decl_map"]) for r in data["readings"]["base"]]
    uh = [units_of(r, data["decl_map"]) for r in data["readings"]["head"]]
    for u in sorted(set().union(*[set(x) for x in ub + uh])):
        if u not in ceil:
            continue
        b = statistics.median([x[u] for x in ub if u in x]) if any(u in x for x in ub) else float("nan")
        h = statistics.median([x[u] for x in uh if u in x]) if any(u in x for x in uh) else float("nan")
        if b > ceil[u]:
            over_base.append(u)
        if h > ceil[u]:
            over_head.append(u)
        print(f"{u:<56}{b:>10.1f}{h:>10.1f}{ceil[u]:>10.1f}   "
              f"{'over' if b > ceil[u] else 'under'}/"
              f"{'over' if h > ceil[u] else 'under'}")
    print(f"⚠️ These are READINGS, not a verdict. The BASE — the tree this change "
          f"is a change to, with none of it applied — is over "
          f"{len(over_base)} of these ceilings"
          + (": " + ", ".join(over_base) if over_base else "") + "; the head is over "
          f"{len(over_head)}" + (": " + ", ".join(over_head) if over_head else "")
          + ". A ceiling the parent already exceeds is an instrument scoped to the "
          "box, not to the commit (D111, D122).")


# ───────────────────────────── the probes ──────────────────────────────────

def _synthetic(base_vals, head_vals, repeats=2, jitter=0.0):
    """Readings with no measurement in them, for driving the COMPARISON red."""
    def side(vals, k):
        return [{"modules": {m: v + (jitter if i else 0.0) for m, v in vals.items()},
                 "decls": {}, "load1": 1.0, "load5": 1.0}
                for i in range(k)]
    return {"base_rev": "0" * 40, "head_rev": "1" * 40, "planted": False,
            "box": "BOX synthetic — no measurement in this run",
            "decl_map": {}, "readings": {"base": side(base_vals, repeats),
                                         "head": side(head_vals, repeats)}}


def _explicit(base_vals, head_vals, unit="M"):
    """Readings from EXPLICIT per-pass values — for the arms that need a
    dispersion held fixed while the number of repeats changes, which
    `_synthetic`'s single step-jitter cannot express."""
    def side(vals):
        return [{"modules": {unit: v}, "decls": {}, "load1": 1.0} for v in vals]
    return {"base_rev": "0" * 40, "head_rev": "1" * 40, "planted": False,
            "box": "BOX synthetic — no measurement in this run", "decl_map": {},
            "readings": {"base": side(base_vals), "head": side(head_vals)}}


# ⭐⭐ THE MEASURED SELFTEST'S JUDGEMENT, DRIVEN WITHOUT ITS FOUR BUILDS.
#
# ⛔ `selftest_measure` runs in its own CI job because it needs real trees, and
# that job has NEVER COMPLETED on any machine (Actions refuses every job on this
# account for billing, desk FH). So its own decision logic — what arm 1 accepts,
# what it rejects, what it merely reports — is the least-exercised code in this
# file, and D141 changed it. A gate whose judgement is only reachable through an
# expensive path is a judgement nobody drives.
#
# ⇒ `measure` is stubbed, so nothing is profiled. These arms say nothing about
# whether the profiler can see a code change; they say what arm 1 DOES with the
# three verdicts it can be handed. [[feedback-make-the-probe-cheap]]
def _with_unread_pass(data, side, unit):
    """`data` plus one more `side` pass that read every unit of that side's first pass EXCEPT `unit`, which it names
    in `unread` (kernel_cost's omit-not-zero shape, row 61)."""
    first = data["readings"][side][0]
    r = dict(first, modules={k: v for k, v in first["modules"].items() if k != unit}, unread=[unit])
    data["readings"][side].append(r)
    return data


def _stub_readings(base_vals, head_vals, syn=250.0):
    def side(vals):
        return [{"modules": {"Tests.Coverage": v, "X86.Syntax": syn}, "decls": {},
                 "load1": 9.0, "load5": 9.0, "secs": 70.0} for v in vals]
    return {"base_rev": "0" * 40, "head_rev": "0" * 40, "planted": False,
            "box": "BOX stub — no measurement in this run", "decl_map": {},
            "readings": {"base": side(base_vals), "head": side(head_vals)}}


def selftest_measure_judgement():
    """(names, bad) — arm 1's verdict on each of the three things it can be told."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    import io, contextlib
    global measure
    real, names, bad = measure, [], []
    # ⛔⛔ EACH CASE DECLARES THE VERDICT IT MUST PRODUCE, NOT ONLY THE ANSWER IT
    # MUST GET. Driven red first: quietly replacing the loud-box readings with
    # quiet ones left this suite GREEN while the rc-3 branch stopped being
    # covered at all — an arm whose NAME says "REFUSED" testing the CLEAN path.
    # The declared verdict is the arm creating its own condition.
    # [[feedback-a-probe-must-create-its-condition]]
    cases = [
        # ⛔ THE ONE THAT MUST RED: identical trees have a true delta of exactly
        # zero, so a conviction there would make every red this gate ever printed
        # suspect. It is the only outcome arm 1 may reject.
        ("identical trees CONVICTED must fail arm 1", "FAILED", "worst unit delta",
         _stub_readings([24700, 24710, 24690], [40000, 40010, 39990]), True, 3),
        ("identical trees CLEAN passes arm 1", "CLEAN", "clears every unit's budget",
         _stub_readings([24700, 24710, 24690], [24700, 24705, 24695]), False, 1),
        # ⚠️ AND THE ONE D141 CHANGED. A refusal on identical trees is a fact
        # about the BOX at that many repeats, not a defect in the gate; requiring
        # rc 0 here made the arm red whenever another seat was building, and an
        # arm that reds for a reason outside the code is an arm nobody reads.
        ("identical trees REFUSED reports the box and passes arm 1", "UNMEASURABLE",
         "statement about THIS BOX",
         _stub_readings([24700, 21000, 28000], [24700, 20500, 28500]), False, 1),
        # ⛔⛔ THE BIAS ARM (D145). A +200 ms difference between two copies of one
        # commit, with a band of ±20: far under the 1,778 ms budget, so the gate
        # says CLEAN and arm 1's verdict check is happy — and the run has still
        # produced a systematic difference its own noise cannot explain, which
        # rides inside every delta this gate reports. That is the case the old
        # arm could not see, because it only ever compared the rc.
        ("a BIAS on identical trees reds arm 1 even when the gate says CLEAN",
         "CLEAN", "a systematic difference between two copies of ONE commit",
         _stub_readings([24700, 24710, 24690], [24900, 24910, 24890]), True, 3),
        # ⚠️ AND THE OTHER DIRECTION, WHICH MUST NOT RED: an invented delta of
        # −2,000 ms — over the 1,778 ms budget — but inside a ±5,500 band. The box
        # is loud, not biased. It prints a SCOPE line and passes, because redding
        # here is the defect D141 removed from this same arm.
        # ⚠️ DECLARED `CLEAN` IN THE FIRST DRAFT AND THE CONDITION CHECK REFUSED
        # IT: a ±5,524 band around −2,000 straddles a 1,778 budget, so the gate
        # returns UNMEASURABLE, not CLEAN. The arm was testing a branch its name
        # did not describe — the same defect this case list was given the verdict
        # column to prevent, caught on the case that introduced it.
        ("a LOUD box scopes arm 1 rather than redding it",
         "UNMEASURABLE", "SCOPE, not a failure",
         _stub_readings([22000, 24700, 27400], [20000, 22700, 25400]), False, 1),
        # ⚖️ D224 (3): THE RC IS PART OF EACH CASE NOW. An arm-1 red is UNMEASURED (rc 3)
        # whatever arm 2 did; rc 1 is kept for a miss behind a CLEAN arm 1. The stub
        # hands arm 2 the same readings unless the case plants, so the CLEAN, REFUSED and
        # LOUD cases above are arm-2 misses (rc 1): their X86.Syntax is flat (250 on every
        # pass), so the plant's own unit reads `ok`, and D511 §4's NEUTRAL needs that unit
        # to straddle; REFUSED and LOUD are UNMEASURABLE on Tests.Coverage only, which is
        # not the plant's unit (it said rc 3 for one commit, 487010f). CONVICTED/BIAS are rc 3 —
        # CONVICTED's arm 2 even "passes" on 40,000 ms, and must still not be read.
        # This last case is the only one where arm 2's plant lands: the PASS path.
        ("CLEAN arm 1 and a landed plant PASS (rc 0)", "CLEAN", "planted constructors ⇒ rc 1",
         _stub_readings([24700, 24710, 24690], [24700, 24705, 24695]), False, 0),
        # ⛔ ROW 61, kent's finding on #185 (CI run 43594826839): a LATER pass UNREAD for a unit has no key for it, and
        # arm 1 took its keys from the FIRST reading and indexed every one: KeyError, a crash and not a verdict. The
        # CLEAN case's readings plus a fourth base pass unread for X86.Syntax must read CLEAN as before.
        ("a LATER pass UNREAD for a unit does not crash arm 1 (CLEAN, as without it)", "CLEAN",
         "clears every unit's budget", _with_unread_pass(
             _stub_readings([24700, 24710, 24690], [24700, 24705, 24695]), "base", "X86.Syntax"), False, 1),
    ]
    for name, want_verdict, want_line, data, want_bad, want_rc in cases:
        planted = _stub_readings([24700, 24710, 24690], [24700, 24705, 24695])
        for r in planted["readings"]["head"]:
            r["modules"]["X86.Syntax"] = 250.0 + 5000.0
        measure = (lambda *a, **k: planted if (k.get("plant") and want_rc == 0) else data)
        argv = sys.argv[:]
        sys.argv = ["kernel_delta.py", "--selftest-measure", "--repeats", "3", "--plant", "1"]
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                rc = selftest_measure()
        finally:
            sys.argv, measure = argv, real
        out = buf.getvalue()
        # ⛔ THE WHOLE ARM-1 BLOCK, not only its verdict line: the bias check and
        # the scope line are arm 1's output too, and a case that drove one of them
        # would have gone unread by a filter that keeps only the ⇒ line.
        arm1 = [l for l in out.splitlines()
                if "identical trees" in l or "invented" in l]
        got_bad = any(l.startswith("  ⛔") for l in arm1)
        made_it = any(want_verdict in l for l in arm1)
        # ⛔ AND THE LINE THE CASE EXISTS TO PRODUCE. The scope list and the bias
        # message are arm 1's real output; a case that stopped producing one would
        # otherwise stay green on its rc alone, which is exactly how the verdict
        # column came to be needed one edit earlier.
        said_it = want_line in out
        ok = got_bad == want_bad and made_it and said_it and rc == want_rc
        names.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name +
              ("" if ok else
               (f"   (these readings produced no {want_verdict}, so the arm tested "
                f"another branch under this name)" if not made_it else
               f"   (arm 1 never printed {want_line!r}, so the behaviour this case "
               f"is named for did not happen)" if not said_it else
                f"   (the measured selftest returned rc {rc}, wanted rc {want_rc})"
                if got_bad == want_bad else
                f"   (arm 1 said {'⛔' if got_bad else '✔'}, wanted "
                f"{'⛔' if want_bad else '✔'})")))
        if not ok:
            bad.append(name)
            for l in arm1:
                print("      " + l.strip())
    return names, bad


# ⭐ ROW 213 (D511): THE SCOPE ARMS. NO MEASUREMENT IN ANY OF THEM: `measure`, `profile` and `git` are replaced by
# recording stubs, so each arm reads what the shipped code ASKED FOR (which trees, which scope, which verdict mode),
# never a timing. Each group's CONTROL comes first: a stub that recorded nothing would red every arm after it for
# its own reason, and those reds would read as findings. [[feedback-a-plant-probes-control-comes-first]]
def selftest_measure_scope():
    """(names, bad) — arm 1 keeps the shard and two trees, arm 2 is scoped to its plant's file, the scope reaches every
    pass and the result, and no gate path judges a scoped reading."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    import io, contextlib
    global measure, profile, git
    names, bad = [], []

    def arm(name, ok, why=""):
        names.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   ({why})"))
        if not ok:
            bad.append(name)

    real_measure, real_profile, real_git = measure, profile, git
    default_ms, budgets, floor = read_budgets(BUDGET_FILE)

    def clean():
        return _stub_readings([24700, 24710, 24690], [24700, 24705, 24695])

    # (1) WIRING, on CI's own argv: what `selftest_measure` asks `measure` for, arm by arm.
    calls = []

    def rec_measure(*a, **k):
        calls.append(dict(k))
        d = clean()
        if k.get("plant"):
            for r in d["readings"]["head"]:
                r["modules"]["X86.Syntax"] = 250.0 + 5000.0
        if k.get("only"):
            d["only"] = list(k["only"])
        return d
    argv = sys.argv[:]
    sys.argv = ["kernel_delta.py", "--selftest-measure", "--repeats", "3", "--plant", "1",
                "--shard", "of:" + PLANT_MODULE]
    measure = rec_measure
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rc = selftest_measure()
    finally:
        sys.argv, measure = argv, real_measure
    _pn, _ex = kernel_cost.read_shard_plan()
    want_shard = f"{kernel_cost.shard_of(PLANT_MODULE, _pn, _ex)}/{_pn}"
    a1 = calls[0] if calls else {}
    a2 = calls[1] if len(calls) > 1 else {}
    arm("CONTROL — the stubbed `--selftest-measure` called `measure` twice (arm 1, then arm 2)",
        len(calls) == 2, f"{len(calls)} call(s)")
    arm(f"D511: ARM 1 measures shard {want_shard} over two built trees (no `only`, no plant)",
        a1.get("shard") == want_shard and not a1.get("only") and not a1.get("plant"),
        f"arm 1 asked for shard={a1.get('shard')!r} only={a1.get('only')!r} plant={bool(a1.get('plant'))}")
    arm(f"D511: ARM 2 is scoped to the plant's file (only=[{plant_file()}], no shard)",
        bool(a2.get("plant")) and a2.get("only") == [plant_file()] and not a2.get("shard"),
        f"arm 2 asked for shard={a2.get('shard')!r} only={a2.get('only')!r} plant={bool(a2.get('plant'))}")
    arm("D511: ARM 2 judges its reading AS SCOPED, so its PASS path is reachable (rc 0 on a landed plant)",
        rc == 0 and "planted constructors ⇒ rc 1" in buf.getvalue(), f"the measured selftest returned rc {rc}")

    # (1b) D511 §3 (kent's LOW 3, older than D511): ARM 2 UNDECIDED IS UNMEASURED. Arm 1 clean; arm 2 handed a planted
    # reading whose X86.Syntax band straddles its budget (head 250/5,250/250/5,250 against base 250: +2,500 ± 3,618), the
    # shape kent drove. It returned 1 and printed "a REAL miss" before D511.
    def noisy_measure(*a, **k):
        if not k.get("plant"):
            return clean()
        d = _stub_readings([24700, 24710, 24690], [24700, 24705, 24695, 24700])
        for r, h in zip(d["readings"]["head"], (250.0, 5250.0, 250.0, 5250.0)):
            r["modules"]["X86.Syntax"] = h
        if k.get("only"):
            d["only"] = list(k["only"])
        return d
    sys.argv = ["kernel_delta.py", "--selftest-measure", "--repeats", "3", "--plant", "1"]
    measure = noisy_measure
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rc_noisy = selftest_measure()
    finally:
        sys.argv, measure = argv, real_measure
    out = buf.getvalue()
    arm("D511 §3: arm 2 UNDECIDED on a clean arm 1 is UNMEASURED (rc 3), never \"a REAL miss\"",
        rc_noisy == 3 and "could not decide its plant" in out and "REAL miss" not in out,
        f"rc {rc_noisy}; verdict line: {next((l for l in out.splitlines() if l.startswith('delta-gate measured')), '-')[:90]}")

    # (1c) D511 §4 (kent's MED on 487010f): a run that never READ the plant's module is a FAIL, never NEUTRAL. Arm 2's
    # head left X86.Syntax UNREAD on 3 of 4 passes (the one reading is +5,000), then base on all 3; verdict refuses
    # (rc 3) either way, and §3's first form printed that refusal as a straddling band and passed the job.
    def unread_measure(side):
        def m(*a, **k):
            if not k.get("plant"):
                return clean()
            d = _stub_readings([24700, 24710, 24690], [24700, 24705, 24695, 24700])
            rs = d["readings"][side]
            for j, r in enumerate(rs):
                if side == "head" and j == 0:
                    r["modules"]["X86.Syntax"] = 5250.0
                    continue
                del r["modules"]["X86.Syntax"]
                r["unread"] = ["X86.Syntax"]
            if k.get("only"):
                d["only"] = list(k["only"])
            return d
        return m
    for side, what in (("head", "3 of 4 head passes"), ("base", "every base pass")):
        sys.argv = ["kernel_delta.py", "--selftest-measure", "--repeats", "3", "--plant", "1"]
        measure = unread_measure(side)
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                rc_u = selftest_measure()
        finally:
            sys.argv, measure = argv, real_measure
        out = buf.getvalue()
        arm(f"D511 §4: arm 2 with its plant module UNREAD on {what} FAILs (rc 1), never NEUTRAL, worded as a refusal",
            rc_u == 1 and "could not decide its plant" not in out and "straddles it" not in out
            and "REFUSED its own reading" in out and "REAL miss" not in out,
            f"rc {rc_u}; verdict line: {next((l for l in out.splitlines() if l.startswith('delta-gate measured')), '-')[:90]}")

    # (1d, 1e) ROW 215 (LOW 2 of kent's non-author delta read of f4b5b73, D513): two single-edit mutants
    # of §4's code passed 164 of 164. Deleting `not _unread1` survived because (1c)'s unread shapes are ALSO short of two
    # readings, so `len < 2` stopped them first; sizing `_bud1` off HEAD's median survived because every straddle above
    # is far from its budget, so a relative budget moved by the head's median changed no verdict. Each arm below creates
    # its condition, and its CONTROL proves it did, through the real `effective` and `judge_delta` on the registered
    # budget: no typed expectation. [[feedback-a-probe-must-create-its-condition]]
    def syntax_measure(base_syn, head_syn):
        """A stub `measure` whose arm-2 reading carries these X86.Syntax values (None = that pass left it UNREAD)."""
        def m(*a, **k):
            if not k.get("plant"):
                return clean()
            d = _stub_readings([24700, 24710, 24690], [24700, 24705, 24695, 24700])
            for side, vals in (("base", base_syn), ("head", head_syn)):
                for r, v in zip(d["readings"][side], vals):
                    if v is None:
                        del r["modules"][PLANT_MODULE]
                        r["unread"] = [PLANT_MODULE]
                    else:
                        r["modules"][PLANT_MODULE] = v
            if k.get("only"):
                d["only"] = list(k["only"])
            return d
        return m

    def drive(m):
        global measure
        sys.argv = ["kernel_delta.py", "--selftest-measure", "--repeats", "3", "--plant", "1"]
        measure = m
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                rc_ = selftest_measure()
        finally:
            sys.argv, measure = argv, real_measure
        return rc_, buf.getvalue()

    def vline(out):
        return next((l for l in out.splitlines() if l.startswith("delta-gate measured")), "-")[:90]

    # The fixture, derived from the plant's REGISTERED budget: base's median b0; the delta sits exactly ON base's
    # allowance (a straddle at any band > 0); the spread s is a quarter of the gap between the allowance taken off
    # head's median and the one taken off base's, so the band (≈ 1.77 s with 3 + 4 readings, ≈ 2.05 s with 3 + 3)
    # clears head's allowance by about half the gap. An absolute budget has no gap: the mutant cannot exist there, and
    # the control says so rather than passing over nothing.
    _bud = budgets.get(PLANT_MODULE, default_ms)
    b0 = 1000.0
    bb = effective(_bud, b0, floor) if _bud else None
    h0 = b0 + bb if bb is not None else None
    gap = (effective(_bud, h0, floor) - bb) if bb is not None else 0.0
    s = gap / 4.0
    base_v, head_v = [b0 - s, b0, b0 + s], [h0 - s, h0, h0 + s, h0] if h0 is not None else []
    head_u = [None, h0 - s, h0, h0 + s] if h0 is not None else []
    j_b = judge_delta(base_v, head_v, bb) if gap > 0 else None
    j_h = judge_delta(base_v, head_v, effective(_bud, statistics.median(head_v), floor)) if gap > 0 else None
    j_u = judge_delta(base_v, [v for v in head_u if v is not None], bb) if gap > 0 else None
    arm(f"CONTROL (row 215) — {PLANT_MODULE}'s registered budget is relative, and the fixture straddles base's "
        f"allowance while clearing head's",
        gap > 0 and j_b["verdict"] == "UNMEASURABLE" and j_h["verdict"] == "ok" and j_u["verdict"] == "UNMEASURABLE",
        (f"budget {_bud!r}: base's and head's medians give one allowance, so the head-median mutant cannot exist and "
         f"(1e) has no condition to create; re-fixture it with a stub `--budget`" if gap <= 0 else
         f"base allowance {bb:.1f}: {j_b['verdict']}, head allowance: {j_h['verdict']}, unread fixture: {j_u['verdict']}"))

    # (1d) ONE head pass of four leaves the plant's module UNREAD; the other three straddle base's allowance. Each side
    # still holds 3 readings, so only `not _unread1` keeps this out of NEUTRAL: a FAIL, worded as a refusal.
    rc_d, out_d = drive(syntax_measure(base_v, head_u)) if gap > 0 else (None, "")
    arm("row 215: ONE head pass of four leaving the plant's module UNREAD (3 straddling readings left) FAILs (rc 1) "
        "as a refusal, never NEUTRAL",
        rc_d == 1 and "REFUSED its own reading" in out_d and "could not decide its plant" not in out_d
        and "REAL miss" not in out_d,
        f"rc {rc_d}; verdict line: {vline(out_d)}")

    # (1e) The straddle is judged against the allowance `verdict` applies, taken off BASE's median. Off head's, this
    # reading clears its budget (`ok`, a miss) and would FAIL; the run is undecided, so rc 3.
    rc_e, out_e = drive(syntax_measure(base_v, head_v)) if gap > 0 else (None, "")
    arm("row 215: arm 2's straddle is judged against the allowance off BASE's median (a reading that clears head's "
        "allowance is still UNMEASURED, rc 3)",
        rc_e == 3 and "could not decide its plant" in out_e and "REAL miss" not in out_e,
        f"rc {rc_e}; verdict line: {vline(out_e)}")

    # (1g) ROW 380 (D650): THE PLANT'S MARGIN IS IN THE VERDICT LINE. The plant is a fixed number of constructors and its
    # budget is a share of a base that grows, so the margin fell from 18x to 1.67x with every run printing PASS. Two landed
    # plants, one each side of PLANT_MARGIN_FLOOR, both rc 0: the lower one is named AGEING, the higher one is not. Then the
    # budget that the reading is printed against: arm 2's own base (1000 here), never arm 1's (250 in `clean()`).
    _fl = globals().get("PLANT_MARGIN_FLOOR", 3.0)
    for _k, _aged in ((_fl * 0.8, True), (_fl * 1.5, False)):
        _d = _k * bb if bb is not None else 0.0
        rc_g, out_g = drive(syntax_measure([b0 - 1, b0, b0 + 1], [b0 + _d - 1, b0 + _d, b0 + _d + 1, b0 + _d]))
        _v = next((l for l in out_g.splitlines() if l.startswith("delta-gate measured")), "-")
        arm(f"row 380: a plant that lands at {_k:.1f}x its budget passes, its verdict line says so, and it is "
            f"{'named AGEING' if _aged else 'not called ageing'}",
            rc_g == 0 and f"{_k:.1f}x its budget" in _v and ("AGEING" in _v) == _aged,
            f"rc {rc_g}; verdict line: {_v[:200]}")
    arm("row 380: arm 2's reading is printed against the budget of its OWN base, the one the verdict used",
        bb is not None and f"against a {bb:.1f} ms budget" in out_g,
        next((l.strip()[:200] for l in out_g.splitlines() if "planted constructors" in l), "no plant line"))

    # (1f) ROW 217 (D514): arm 1 reads X86.Syntax on NO pass, so arm 2 is never measured. rc 3 (arm 1's NEUTRAL, D513
    # §3) with a verdict line that names it; before D514 the path printed none, and ci.yml published "no verdict line".
    def arm1_unread(*a, **k):
        d = clean()
        for s_ in ("base", "head"):
            for r in d["readings"][s_]:
                del r["modules"][PLANT_MODULE]
                r["unread"] = [PLANT_MODULE]
        if k.get("only"):
            d["only"] = list(k["only"])
        return d
    calls_f = []

    def arm1_unread_rec(*a, **k):
        calls_f.append(bool(k.get("plant")))
        return arm1_unread(*a, **k)
    rc_f, out_f = drive(arm1_unread_rec)
    arm("row 217: arm 1 reading the plant's module on NO pass ends rc 3 with a verdict line naming it, and arm 2 is "
        "never measured",
        rc_f == 3 and calls_f == [False]
        and "arm 2 was not run" in next((l for l in out_f.splitlines() if l.startswith("delta-gate measured")), ""),
        f"rc {rc_f}; measure calls (plant?) {calls_f}; verdict line: {vline(out_f)}")

    # (2) THE PLANT AND THE SCOPE NAME ONE FILE: the plant, run on a tree holding ONLY the scoped file, must edit it.
    tmp = tempfile.mkdtemp(prefix="x86lean-kd-plant-scope-")
    try:
        dst = os.path.join(tmp, plant_file())
        os.makedirs(os.path.dirname(dst))
        shutil.copyfile(os.path.join(ROOT, plant_file()), dst)
        before = open(dst, encoding="utf-8").read()
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                plant_both(2, 7)(tmp)
            after = open(dst, encoding="utf-8").read()
            ok, why = after != before and "| plant1\n" in after, "the plant left the scoped file unchanged"
            ok_w = "theorem cost : work 7 = true := by decide +kernel\n" in after and after.startswith(before[:200])
        except (OSError, SystemExit) as e:
            ok, why, ok_w = False, f"the plant did not apply to the scoped file: {e!r}", False
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    arm(f"D511: the plant edits the file arm 2 is scoped to ({plant_file()}), and needs no other", ok, why)
    arm("row 380: and it writes the asked number of steps of kernel work into the same file", ok_w,
        "no `work 7` theorem in the planted file")
    # …and arm 2 hands `measure` that plant at its registered size when no flag names one.
    tmp = tempfile.mkdtemp(prefix="x86lean-kd-plant-work-")
    got_steps = None
    try:
        dst = os.path.join(tmp, plant_file())
        os.makedirs(os.path.dirname(dst))
        shutil.copyfile(os.path.join(ROOT, plant_file()), dst)

        def keep_plant(*a, **k):
            nonlocal got_steps
            if k.get("plant") and got_steps is None:
                k["plant"](tmp)
                m = re.search(r"theorem cost : work (\d+) = true", open(dst, encoding="utf-8").read())
                got_steps = int(m.group(1)) if m else 0
            return clean()
        drive(keep_plant)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    arm("row 380: arm 2's plant carries PLANT_WORK steps when no flag says otherwise",
        got_steps == PLANT_WORK and PLANT_WORK > 0, f"the plant handed to `measure` carries {got_steps} steps")

    # (3) `measure` HANDS `only` TO EVERY PASS AND RECORDS IT; and refuses it beside a shard before any worktree.
    seen, gits = [], []

    def rec_profile(wt, decl_mods, shard=None, only=None):
        seen.append(only)
        # the real profiler's JSON reports its scope (`"only"`, None when whole); `measure` checks it per pass (D511 §3)
        return {"modules": {"X86.Syntax": 100.0}, "decls": {}, "load1": 1.0, "load5": 1.0,
                "only": list(only) if only else None}

    def lying_profile(at, value):
        """A profiler that reports `value` as its scope on pass `at` (1-based) and the truth on every other pass."""
        calls = []

        def prof(wt, decl_mods, shard=None, only=None):
            calls.append(only)
            seen.append(only)
            told = value if len(calls) == at else (list(only) if only else None)
            return {"modules": {"X86.Syntax": 100.0}, "decls": {}, "load1": 1.0, "load5": 1.0, "only": told}
        return prof

    def rec_git(*a, **k):
        gits.append(a)
        return "0" * 40
    keep = tempfile.mkdtemp(prefix="x86lean-kd-measure-scope-")
    profile, git = rec_profile, rec_git
    out_ctl, out_sc = io.StringIO(), io.StringIO()
    refused = None
    try:
        # a refusal inside either call is REPORTED through the arms below, never a crash of the suite
        try:
            with contextlib.redirect_stdout(out_ctl):
                d_ctl = measure("A", "A", 2, keep=keep)
        except SystemExit as e:
            d_ctl = {"refused": e.code}
        n_ctl = len(seen)
        try:
            with contextlib.redirect_stdout(out_sc):
                d_sc = measure("A", "A", 2, keep=keep, only=[plant_file()])
        except SystemExit as e:
            d_sc = {"refused": e.code}
        n_git, n_seen = len(gits), len(seen)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                measure("A", "A", 2, keep=keep, only=[plant_file()], shard="1/6")
        except SystemExit as e:
            refused = e.code
        after_refusal = (len(gits), len(seen))
        # D511 §3 (kent's LOW 4): a pass whose JSON does not report the scope asked for (a dropped `--only-files` reads
        # the whole tree) is refused at that pass, so the result's `"only"` can never describe a whole-tree reading.
        # D511 §4 (kent's LOW 3 on 487010f): EVERY pass is checked, in BOTH directions. A lie on pass 3 (the second repeat)
        # and a scope reported for a whole-tree request each refuse at that pass.
        lies = {}
        for tag, ask, at, value in (("scoped asked, pass 1 reports whole", [plant_file()], 1, None),
                                    ("scoped asked, pass 3 reports whole", [plant_file()], 3, None),
                                    ("whole asked, pass 1 reports a scope", None, 1, [plant_file()])):
            profile = lying_profile(at, value)
            n0, code = len(seen), None
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    measure("A", "A", 2, keep=keep, only=ask)
            except SystemExit as e:
                code = e.code
            lies[tag] = (code, len(seen) - n0, at)
    finally:
        profile, git = real_profile, real_git
        shutil.rmtree(keep, ignore_errors=True)
    arm("CONTROL — measure() with no `only` hands every pass None (4 of 4) and records no scope",
        n_ctl == 4 and all(o is None for o in seen[:4]) and "only" not in d_ctl,
        f"{n_ctl} pass(es), scopes {seen[:4]!r}, result keys {sorted(d_ctl)}")
    arm("D511: measure(only=…) hands `only` to EVERY pass (4 of 4) and records it in the result",
        n_seen - n_ctl == 4 and all(o == [plant_file()] for o in seen[n_ctl:n_seen]) and d_sc.get("only") == [plant_file()],
        f"{n_seen - n_ctl} pass(es), scopes {seen[n_ctl:n_seen]!r}, result only={d_sc.get('only')!r}")
    arm("D511: a module outside `only` prints `outside only` on its pass line, never 0",
        "Tests.Coverage=outside only" in out_sc.getvalue() and "Tests.Coverage=0" not in out_sc.getvalue(),
        "the scoped pass lines read: " + " | ".join(l.strip() for l in out_sc.getvalue().splitlines()[:2]))
    arm("RED-FIRST — measure() REFUSES `only` beside `shard` (exit 2) before it makes a worktree or a pass",
        refused == 2 and after_refusal == (n_git, n_seen),
        f"exit {refused!r}; git calls {n_git} → {after_refusal[0]}; passes {n_seen} → {after_refusal[1]}")
    for tag, (code, npass, at) in lies.items():
        arm(f"RED-FIRST — measure() REFUSES a pass whose profiler JSON misreports its scope ({tag}): exit 2 at pass {at}",
            code == 2 and npass == at, f"exit {code!r} after {npass} pass(es)")

    # (3b) `profile` PUTS THE SCOPE ON THE PROFILER'S COMMAND LINE (kent's LOW 4: a mutant dropping that argv term passed
    # 156 of 156). `subprocess.run` is replaced for two calls by a recorder that answers with the JSON line the
    # profiler prints; the argv each call built is what is read.
    argvs = []
    real_run = subprocess.run

    def rec_run(cmd, *a, **k):
        argvs.append(list(cmd))
        return subprocess.CompletedProcess(cmd, 0, stdout='{"modules": {}}\n', stderr="")
    subprocess.run = rec_run
    try:
        profile("WT", ["X86.Syntax"])
        profile("WT", ["X86.Syntax"], only=[plant_file()])
    finally:
        subprocess.run = real_run
    f = kernel_cost.ONLY_FLAG
    whole, scoped = (argvs + [[], []])[:2]
    arm("CONTROL — profile() without `only` puts no `--only-files` on the profiler's command line",
        len(argvs) == 2 and f not in whole, f"{len(argvs)} call(s); argv {whole!r}")
    arm(f"D511 §3: profile(only=[{plant_file()}]) puts `{f} {plant_file()}` on the profiler's command line",
        f in scoped and scoped[scoped.index(f) + 1:scoped.index(f) + 2] == [plant_file()],
        f"argv {scoped!r}")

    # (4) NO GATE PATH JUDGES A SCOPED READING: `verdict` refuses it unless told `scoped=True`.
    sc = clean()
    sc["only"] = [plant_file()]
    sc["planted"] = True    # the real `arm2-planted.json` is planted (kent's NOTE 1: an exemption for it went unseen)
    rc_ok, _ = verdict(sc, default_ms, budgets, floor, quiet=True, ceilings=read_ceilings(), scoped=True)
    rc_no, lines_no = verdict(sc, default_ms, budgets, floor, quiet=True, ceilings=read_ceilings())
    arm("CONTROL — a scoped reading judged with scoped=True is judged (CLEAN, rc 0)", rc_ok == 0, f"rc {rc_ok}")
    arm("RED-FIRST — the same reading judged as a gate is REFUSED (rc 2), naming its scope",
        rc_no == 2 and any("SCOPED" in l and plant_file() in l for l in lines_no), f"rc {rc_no}")
    # ...and through the real `--readings` replay, the path a saved `arm2-planted.json` would take.
    tmp = tempfile.mkdtemp(prefix="x86lean-kd-readings-scope-")
    try:
        rcs = {}
        for tag, data in (("unscoped", clean()), ("scoped", sc)):
            p = os.path.join(tmp, tag + ".json")
            json.dump(data, open(p, "w", encoding="utf-8"))
            r = subprocess.run([sys.executable, os.path.abspath(__file__), "--readings", p],
                               cwd=ROOT, capture_output=True, text=True)
            rcs[tag] = (r.returncode, "SCOPED" in r.stdout)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    arm("CONTROL — `--readings` replays an unscoped reading to a verdict (rc 0)",
        rcs["unscoped"] == (0, False), f"(rc, said SCOPED) = {rcs['unscoped']}")
    arm("RED-FIRST — `--readings` REFUSES a scoped reading (rc 2), the saved arm-2 file replayed as a gate",
        rcs["scoped"] == (2, True), f"(rc, said SCOPED) = {rcs['scoped']}")
    return names, bad


# ⭐⭐⭐ THE ARMS FOR THE IDENTICAL-TREES CUT (D171). NO MEASUREMENT IN ANY OF THEM:
# they drive the SHIPPED `resolution()` and the SHIPPED median difference over
# generated draws, so a green here is about the RULE and says nothing about the
# profiler. The order matters — the control comes first, because a broken
# generator reds every arm after it and the reds would read as findings.
# [[feedback-a-plant-probes-control-comes-first]]
def bias_cut_arms(units=23, trials=40000):
    names, bad = [], []

    def arm(name, ok, detail):
        names.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + " — " + detail)
        if not ok:
            bad.append(name)

    def famrate(xs, cut):
        per = sum(1 for x in xs if x > cut) / max(1, len(xs))
        return 1.0 - (1.0 - per) ** units

    # ── CONTROL. One generator, drawn once, feeding BOTH rules and every arm
    #    below: the comparison must not be two experiments.
    null2 = _bias_null_draws(2, trials, seed=31337)
    null6 = _bias_null_draws(6, trials, seed=31338)
    cut2, cut6 = bias_cut(2, units), bias_cut(6, units)
    cal2 = famrate(null2, cut2)
    arm("CONTROL: the calibrated cut hits its stated family-wise rate",
        0.030 <= cal2 <= 0.075,
        f"{cal2:.1%} of runs red on identical trees at --repeats 2, "
        f"target {BIAS_ALPHA:.0%} (cut {cut2:.2f})")

    # ── RED-FIRST: the rule this replaced, over the SAME draws. If this ever
    #    goes quiet the defect has been reintroduced and the arm above cannot
    #    tell — a calibrated rule and a broken one both pass a 5% check.
    ship2 = famrate(null2, K_SIGMA)
    arm("RED-FIRST: the OLD rule (K_SIGMA) reds on a quiet box, on the same draws",
        ship2 >= 0.80,
        f"{ship2:.1%} of runs red with two identical trees and no box noise at "
        f"all — that is the `kernel-delta-redfirst` job as it shipped, and it is "
        f"why it had never been seen to pass")

    # ── LIVENESS. A safety bound is free to a gate that never speaks.
    hit6 = sum(1 for x in _bias_null_draws(6, trials, seed=31339, shift=4.0)
               if x > cut6) / max(1, trials)
    arm("LIVENESS: the calibrated rule still catches a real 4x-spread bias",
        hit6 >= 0.90,
        f"caught {hit6:.1%} of the time at --repeats 6 (cut {cut6:.2f})")

    # ── TWO ROUTES, and their agreement IS the arm. The shipped cut at n = 2 is
    #    a closed form; the check is a Monte Carlo through `resolution()` itself.
    q = 1.0 - (1.0 - BIAS_ALPHA) ** (1.0 / units)
    mc2 = _bias_null_quantile(2, 1.0 - q, trials=trials, seed=31340)
    agree = abs(mc2 - cut2) / cut2
    arm("TWO ROUTES: the closed form and a Monte Carlo agree at n = 2",
        agree < 0.08,
        f"closed form {cut2:.2f} vs Monte Carlo {mc2:.2f} ({agree:.1%} apart)")

    # ── THE VOID RULE FIRES, AND IS NOT ALWAYS ON. A probe must create its
    #    condition in both directions, or it is reporting its default.
    d2, d6 = bias_detectable(2, cut2, trials=8000), bias_detectable(6, cut6, trials=8000)
    arm("the VOID rule fires at --repeats 2 and stays silent at --repeats 6",
        d2 > 8.0 and d6 <= 8.0,
        f"smallest catchable bias {d2:.1f}x spread at n=2 (VOID) vs {d6:.1f}x at "
        f"n=6 (live)")

    # ⚠️ `units` here is the count this repository profiled on 09/06 and the arms
    # are about the RULE, not about that number: the shipped gate calls
    # `bias_cut(repeats, len(keys))` with the count the run actually saw. So the
    # arm that matters is the DIRECTION — a bigger family must buy a bigger cut,
    # or the correction is decorative.
    arm("the cut RISES with the family size, so the correction is not decorative",
        bias_cut(2, 1) < bias_cut(2, 8) < bias_cut(2, 23) < bias_cut(2, 100),
        f"cut at --repeats 2: {bias_cut(2,1):.1f} (1 unit) → {bias_cut(2,8):.1f} (8) "
        f"→ {bias_cut(2,23):.1f} (23) → {bias_cut(2,100):.1f} (100)")

    # ── THE ORDERING, driven on the shipped statistic. ABAB leaves exactly one
    #    pass of a linear drift; ABBA leaves none. The no-drift control comes
    #    with it so a zero here cannot be the probe failing to drift at all.
    def lay(order, reps):
        seq = []
        for r in range(reps):
            seq += ["base", "head"] if (order == "ABAB" or r % 2 == 0) else ["head", "base"]
        return seq

    def delta(order, reps, drift):
        v = {"base": [], "head": []}
        for p, side in enumerate(lay(order, reps), 1):
            v[side].append(1000.0 + drift * p)
        return statistics.median(v["head"]) - statistics.median(v["base"])

    ctl = max(abs(delta(o, r, 0.0)) for o in ("ABAB", "ABBA") for r in (2, 4, 6))
    abab = [delta("ABAB", r, -30.0) for r in (2, 3, 4, 6)]
    abba = [abs(delta("ABBA", r, -30.0)) for r in (2, 4, 6)]
    arm("ORDERING control: with NO drift both orders return exactly zero",
        ctl < 1e-9, f"worst |delta| {ctl:.2e} ms")
    arm("ORDERING: ABAB leaves exactly ONE pass of a monotone drift, at every n",
        all(abs(d + 30.0) < 1e-9 for d in abab),
        "deltas " + ", ".join(f"{d:+.2f}" for d in abab) +
        " ms against a -30.00 ms/pass drift")
    arm("ORDERING: ABBA — what `measure()` now does — cancels it exactly",
        all(d < 1e-9 for d in abba),
        "worst |delta| " + f"{max(abba):.2e} ms on the same drift")
    return names, bad


# ⭐⭐ D474 (F2): SHARDED MEASUREMENT, ONE VERDICT. Each `kernel-delta-shard (i)` job runs this gate with
# `--shard i/N --out <file>`: it measures only its modules (both trees, ABBA, the same repeats) and JUDGES NOTHING.
# The `kernel-delta` job then runs `--sharded-verdict <dir>`: it merges the N files and runs the one verdict below
# over them, so every reader of that job's name and log (refusal_record, ci_verdict_receipt, selftest_skip) is
# unchanged. Per unit nothing moves: a unit's base and head readings come from one shard, one VM, one session.
# ⛔ A MERGE IS REFUSED, NEVER PADDED: a missing shard, a duplicate, a module read by two shards, different revs,
# pass counts or machine classes each refuse (rc 2) and say which. A missing shard is not a zero.
def merge_shards(datas):
    """(merged, problems) for the readings of the N shards of one run. problems non-empty ⇒ merged is None."""
    probs = []
    if not datas:
        return None, ["no shard readings at all: an empty set is not a merged reading of nothing"]
    specs = []
    for d in datas:
        try:
            specs.append(kernel_cost.parse_shard(d.get("shard") or ""))
        except ValueError as e:
            probs.append(f"a readings file that is not a shard's ({e})")
    if probs:
        return None, probs
    ns = sorted({n for _i, n in specs})
    if len(ns) != 1:
        return None, [f"shards of different plans (N = {ns})"]
    n = ns[0]
    idx = sorted(i for i, _n in specs)
    if idx != list(range(1, n + 1)):
        probs.append(f"shards present {idx}; the plan needs exactly 1..{n} once each (a missing or "
                     f"duplicate shard is not a zero)")
    for key in ("base_rev", "head_rev", "planted"):
        vals = sorted({str(d.get(key)) for d in datas})
        if len(vals) != 1:
            probs.append(f"shards disagree on {key}: {vals}")
    if len({json.dumps(d.get("decl_map", {}), sort_keys=True) for d in datas}) != 1:
        probs.append("shards disagree on decl_map")
    classes = sorted({str(machine_class(d.get("machine")) or d.get("machine")) for d in datas})
    if len(classes) != 1:
        probs.append(f"shards ran on different machine classes {classes}: a NEW unit's ceiling is per class")
    for side in ("base", "head"):
        lens = sorted({len(d["readings"][side]) for d in datas})
        if len(lens) != 1:
            probs.append(f"shards took different numbers of {side} passes: {lens}")
    owner = {}
    for (i, _n), d in zip(specs, datas):
        for side in ("base", "head"):
            for r in d["readings"][side]:
                for m in set(r.get("modules", {})) | set(r.get("unread") or []):
                    if owner.setdefault(m, i) != i:
                        probs.append(f"{m} read by shard {owner[m]} AND shard {i}")
    if probs:
        return None, sorted(set(probs))
    ordered = [d for _s, d in sorted(zip([i for i, _n in specs], datas), key=lambda t: t[0])]
    readings = {}
    for side in ("base", "head"):
        out = []
        for j in range(len(ordered[0]["readings"][side])):
            parts = [d["readings"][side][j] for d in ordered]
            if len({p.get("pass") for p in parts}) != 1:
                return None, [f"{side} pass {j + 1}: the shards' pass numbers differ "
                              f"{[p.get('pass') for p in parts]} (the ABBA order is not shared)"]
            nums = [p.get("load1") for p in parts if isinstance(p.get("load1"), (int, float))]
            r = {"modules": {}, "decls": {}, "unread": [], "cpu": {},
                 "load1": max(nums) if nums else -1.0,
                 "secs": round(sum(p.get("secs") or 0 for p in parts), 1),
                 "pass": parts[0].get("pass"), "side": side}
            for p in parts:
                r["modules"].update(p.get("modules", {}))
                r["decls"].update(p.get("decls", {}))
                r["unread"].extend(p.get("unread") or [])
                r["cpu"].update(p.get("cpu", {}))
            out.append(r)
        readings[side] = out
    hosts = [str(d.get("machine")) for d in ordered]
    merged = {k: ordered[0][k] for k in ("base_rev", "head_rev", "planted", "decl_map")}
    merged.update({"box": f"{ordered[0]['box']}  [shard 1 of {n}; the others on {', '.join(hosts[1:]) or '-'}]",
                   "machine": ordered[0].get("machine"), "machines": hosts,
                   "shard": f"merged {n}/{n}", "readings": readings})
    return merged, []


def modules_at(rev, cwd=None):
    """kernel_cost.modules()'s file set at `rev`, as module names, read from git (no checkout needed)."""
    out = git("ls-tree", "--name-only", rev, "--", "X86/", "Tests/", "X86.lean", "X86Native.lean", "Tests.lean",
              cwd=cwd or ROOT)
    names = set()
    for f in out.split("\n"):
        f = f.strip()
        if f.endswith(".lean") and f.count("/") <= 1:
            names.add(kernel_cost.mod_name(f))
    return names


def coverage_problems(expected_by_side, merged):
    """D474's CONSERVATION ARM against the TREE: every module of each side's tree was read (a reading, or named
    unread) by some shard, and no shard read a module the tree does not have. [] when whole."""
    probs = []
    for side in ("base", "head"):
        got = set()
        for r in merged["readings"][side]:
            got |= set(r.get("modules", {})) | set(r.get("unread") or [])
        want = expected_by_side[side]
        if want - got:
            probs.append(f"{side}: {len(want - got)} module(s) of the tree read by NO shard: {sorted(want - got)[:8]}")
        if got - want:
            probs.append(f"{side}: {len(got - want)} module(s) read that the tree does not have: {sorted(got - want)[:8]}")
    return probs


# ⭐ D550 (2026-12-12): A SHARD THAT IS EMPTY ON ONE SIDE IS A PLAN THAT CANNOT RUN. A shard job profiles its modules on the
# base tree AND on the head tree, and `kernel_cost --shard` refuses a pass with no module in it. D545's n = 12 plan gave
# shard 2 one module, Tests.AnchorsEvexDown, which the change itself adds: run 48758446075's shard 2 refused on the base
# tree 30 seconds in, and the verdict job could only refuse after it, hours later. The refusal is right (an empty pass is not
# a reading of nothing), so the PLAN is held to it here, from the trees alone, before any measurement
# (`check_ci_shards.py` check 15 runs this in `build`, for both plans).
def plan_population_problems(n, explicit, mods_by_side):
    """[] when every shard 1..n holds at least one module of EACH side's tree; else one line per empty (shard, side)."""
    probs = []
    for side, mods in mods_by_side.items():
        held = {kernel_cost.shard_of(m, n, explicit) for m in mods}
        for i in range(1, n + 1):
            if i not in held:
                probs.append(f"shard {i}/{n} holds no module of the {side} tree ({len(mods)} modules), so its first "
                             f"{side} pass refuses and the verdict job has no reading for that shard")
    return probs


def read_estimates(path):
    """{module: seconds} from an `--estimate` file: `<module> <seconds>` lines, `#` comments. Refuses (ValueError)
    any other shape, a module listed twice, or a weight that is not positive."""
    est = {}
    with open(path, encoding="utf-8") as fh:
        for k, line in enumerate(fh, 1):
            s = line.split("#", 1)[0].strip()
            if not s:
                continue
            m = re.fullmatch(r"([A-Za-z0-9_.]+)\s+([0-9]+(?:\.[0-9]+)?)", s)
            if not m or float(m.group(2)) <= 0:
                raise ValueError(f"{path}:{k}: not `<module> <seconds>` with seconds > 0: {s!r}")
            if m.group(1) in est:
                raise ValueError(f"{path}:{k}: {m.group(1)} listed twice")
            est[m.group(1)] = float(m.group(2))
    return est


# ⭐ D502 §3: A MODULE NO RUN HAS READ IS PLACED FROM A STATED ESTIMATE, NEVER BY HAND. A wave's new modules have no
# runner reading before its PR's first CI run, and that run is the one the plan must already fit (Z1: eleven anchor
# modules estimated at 1,300-1,900 s a head pass, D502 §2). `--estimate FILE` weighs each module the readings do not
# hold at its stated seconds (twice if gated, as a read one is), and the plan's output NAMES every estimated module.
# ⛔ An estimate for a module the readings DO hold refuses: a reading beats an estimate, and a silent override would
# let a guess re-balance modules that were measured.
def shard_plan(path, n, estimates=None):
    """`<module> <i>` lines balancing a readings file's BASE AND HEAD passes over N shards (longest first, each to the
    least-loaded shard). The weight is the module's median head wall seconds (`cpu.real_s`, else its kernel ms) plus
    its median base wall seconds, 0 on a side that does not have it: a shard job runs both sides' passes, and a module
    the change adds costs one side only (D550; head alone until then). A gated module weighs once, as it is read once
    (D550; twice under D502). `estimates` ({module: s}, D502 §3) adds modules the readings do not hold; one they do
    hold raises ValueError. ⚠️ An estimate is one side's: a module only the head has."""
    data = json.load(open(path, encoding="utf-8"))
    passes = data["readings"]["head"]
    mods = sorted(set().union(*[set(r.get("modules", {})) for r in passes]))
    estimates = dict(estimates or {})
    clash = sorted(set(estimates) & set(mods))
    if clash:
        raise ValueError(f"an estimate for {len(clash)} module(s) the readings hold ({', '.join(clash[:5])}): "
                         f"a reading beats an estimate, so drop those lines")
    def wall(m, side_passes):
        xs = [r["cpu"][m]["real_s"] for r in side_passes if m in r.get("cpu", {}) and "real_s" in r["cpu"][m]]
        ks = [r["modules"][m] / 1000.0 for r in side_passes if m in r.get("modules", {})]
        return statistics.median(xs) if xs else statistics.median(ks) if ks else 0.0
    w = {m: wall(m, passes) + wall(m, data["readings"].get("base") or []) for m in mods}
    for m, sec in estimates.items():
        w[m] = sec
    mods = sorted(w)
    load = [0.0] * n
    plan = {}
    for m in sorted(mods, key=lambda x: (-w[x], x)):
        k = min(range(n), key=lambda s: (load[s], s))
        plan[m] = k + 1
        load[k] += w[m]
    return plan, load, w


def _print_null_pair(base, hrev, _skip):
    print(f"── NOT measuring the delta {base[:9]} → {hrev[:9]}")
    print("⏭️  SKIP — NULL PAIR: this range changes nothing `lake` reads, so the "
          "kernel delta is ZERO BY CONSTRUCTION and there is nothing here for "
          "this gate to resolve.")
    if isinstance(_skip, str):
        print(f"     {_skip}")
    else:
        for _path, _why in _skip:
            print(f"     {_path}")
            print(f"       └─ {_why[:96]}")
        print(f"   ⇒ {len(_skip)} changed path(s), every one carrying a STATED reason "
              f"from `kernel_drift.EXEMPT_RULES`. A `.lean`, a PROFILER_PATH, or ANY "
              f"unclassified path would have measured instead — the default is "
              f"inverted, so a path nobody has argued about is never skipped.")
    print("⚠️  THIS IS A STATED NON-MEASUREMENT, NOT A PASS. Nothing was profiled and "
          "no reading was taken; rc 0 means 'there was no question here', not "
          "'the answer was good'.")


def sharded_verdict(dirpath, default_ms, budgets, floor):
    """The `kernel-delta` job's verdict over its shards' readings (D474). rc as the unsharded gate's."""
    import glob as _glob
    head = arg("--head", "HEAD")
    base = arg("--base") or resolve_base(head)
    hrev = git("rev-parse", head)
    _skip = null_pair_reason(base, hrev)
    if _skip is not None:
        _print_null_pair(base, hrev, _skip)
        return 0
    files = sorted(_glob.glob(os.path.join(dirpath, "*.json")))
    datas = []
    for f in files:
        try:
            datas.append(json.load(open(f, encoding="utf-8")))
        except (OSError, ValueError) as e:
            print(f"⛔ kernel-delta REFUSES: {f} is not readable JSON ({e}); a shard that cannot be read is missing.")
            return 2
    merged, probs = merge_shards(datas)
    if probs:
        print(f"⛔ kernel-delta REFUSES: the {len(files)} shard file(s) in {dirpath} do not make one reading:")
        for p_ in probs:
            print(f"   · {p_}")
        print("   This is NOT a verdict on the commit in either direction.")
        return 2
    brev = git("rev-parse", base)
    cov = coverage_problems({"base": modules_at(brev), "head": modules_at(hrev)}, merged)
    if cov:
        print("⛔ kernel-delta REFUSES: the shards do not cover the trees (a left-out module is not a zero):")
        for p_ in cov:
            print(f"   · {p_}")
        return 2
    if merged["base_rev"] != brev or merged["head_rev"] != hrev:
        print(f"⛔ kernel-delta REFUSES: the shards measured {merged['base_rev'][:9]} → {merged['head_rev'][:9]}, "
              f"and this job's subject is {brev[:9]} → {hrev[:9]}. A reading of another pair is not this one's.")
        return 2
    print(f"── measuring the delta {base[:9]} → {hrev[:9]}   (read by {len(files)} shard jobs, judged here)")
    rc, lines = verdict(merged, default_ms, budgets, floor, ceilings=read_ceilings())
    absolute_readings(merged)
    _ident = identity_reason(base, hrev)
    if _ident is not None:
        return identity_finish(rc, _ident, base, hrev)
    if "--refusal-by-record" in sys.argv:
        import refusal_record
        rc = refusal_record.apply(rc, lines, base, hrev)
    return rc


def shard_arms():
    """D474's arms: the merge refuses every way it could pad, and a merged reading judges exactly as one."""
    names, bad = [], []

    def arm(name, ok, detail=""):
        names.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   ({detail})"))
        if not ok:
            bad.append(name)

    def part(i, n, vals_b, vals_h, machine="runnervmaaaa1"):
        d = _synthetic(vals_b, vals_h)
        for side in ("base", "head"):
            for j, r in enumerate(d["readings"][side]):
                r["pass"] = (1, 4, 2, 3)[j] if side == "base" else (2, 3, 1, 4)[j]
                r["secs"] = 10.0
        d.update({"shard": f"{i}/{n}", "machine": machine})
        return d

    a = part(1, 2, {"A": 100.0}, {"A": 110.0})
    b = part(2, 2, {"B": 100.0}, {"B": 200.0}, machine="ip-10-0-1-2")
    whole = _synthetic({"A": 100.0, "B": 100.0}, {"A": 110.0, "B": 200.0})
    budgets = {"A": ("abs", 50.0), "B": ("abs", 50.0)}
    m, probs = merge_shards([b, a])
    arm("control: two complete, disjoint shards merge (in any file order)", m is not None and not probs, probs)
    if m is not None:
        rc_m, l_m = verdict(m, None, budgets, quiet=True)
        rc_w, l_w = verdict(whole, None, budgets, quiet=True)
        rows = lambda ls: [x for x in ls if x.startswith(("A ", "B "))]
        arm("a merged reading judges EXACTLY as the unsharded one (rc and every unit row)",
            rc_m == rc_w == 1 and rows(l_m) == rows(l_w), f"rc {rc_m} vs {rc_w}")
    _m, p = merge_shards([a])
    arm("RED: a MISSING shard refuses (it is not a zero)", _m is None and any("1..2" in x for x in p), p)
    _m, p = merge_shards([a, part(1, 2, {"B": 1.0}, {"B": 1.0})])
    arm("RED: a DUPLICATE shard refuses", _m is None and any("1..2" in x for x in p), p)
    _m, p = merge_shards([a, part(2, 2, {"A": 100.0}, {"A": 110.0})])
    arm("RED: a module read by TWO shards refuses", _m is None and any("read by shard" in x for x in p), p)
    c = part(2, 2, {"B": 100.0}, {"B": 200.0})
    c["head_rev"] = "2" * 40
    _m, p = merge_shards([a, c])
    arm("RED: shards of different head revs refuse", _m is None and any("head_rev" in x for x in p), p)
    c = part(2, 2, {"B": 100.0}, {"B": 200.0}, machine="katmai")
    _m, p = merge_shards([a, c])
    arm("RED: shards on different machine classes refuse", _m is None and any("machine classes" in x for x in p), p)
    _m, p = merge_shards([])
    arm("RED: no shard files at all refuses", _m is None and bool(p), p)
    if m is not None:
        want = {"base": {"A", "B"}, "head": {"A", "B"}}
        arm("control: the merged reading covers its trees", coverage_problems(want, m) == [],
            coverage_problems(want, m))
        cp = coverage_problems({"base": {"A", "B", "C"}, "head": {"A", "B", "C"}}, m)
        arm("RED: a module of the tree that NO shard read refuses (a left-out module is not a zero)",
            any("read by NO shard" in x and "'C'" in x for x in cp), cp)
        cp = coverage_problems({"base": {"A"}, "head": {"A"}}, m)
        arm("RED: a module read that the tree does not have refuses", any("does not have" in x for x in cp), cp)
    _here = modules_at("HEAD")
    arm("modules_at reads this tree's modules as kernel_cost.modules() does (X86.Syntax, Tests.Coverage, no path)",
        {"X86.Syntax", "Tests.Coverage", "X86"} <= _here and not any("/" in x for x in _here), sorted(_here)[:5])
    _m, p = merge_shards([_synthetic({"A": 1.0}, {"A": 1.0})])
    arm("RED: an unsharded readings file refuses", _m is None and any("not a shard" in x for x in p), p)
    # the plan: a total function, so a module no line names is still in exactly one shard
    import tempfile as _tf
    with _tf.TemporaryDirectory(prefix="x86lean-shardplan-") as td:
        pf = os.path.join(td, "plan.txt")
        open(pf, "w", encoding="utf-8").write("@shards 3\nX86.Syntax 2\n")
        n, ex = kernel_cost.read_shard_plan(pf)
        mods = [f"M{k}" for k in range(200)] + ["X86.Syntax"]
        got = {mm: kernel_cost.shard_of(mm, n, ex) for mm in mods}
        arm("the plan is TOTAL: 201 modules each land in exactly one of 1..3, the listed one where listed",
            all(1 <= v <= 3 for v in got.values()) and got["X86.Syntax"] == 2
            and {v for v in got.values()} == {1, 2, 3}, got.get("X86.Syntax"))
        files = [f"X86/M{k}.lean" for k in range(40)]
        union = []
        for i in (1, 2, 3):
            union += kernel_cost.shard_files(files, f"{i}/3", pf)
        arm("conservation: the three shards' file lists partition the tree (union = all, no repeats)",
            sorted(union) == sorted(files), len(union))
        # D550: a shard builds its own modules. On the REAL tree and the REAL plan: the target lists partition the modules
        # that declare anything, and the roots `X86` and `Tests` (import-only) are in no list, so no shard builds the tree.
        _n, _ex = kernel_cost.read_shard_plan()
        _real = kernel_cost.modules()
        tg = [kernel_cost.shard_targets(kernel_cost.shard_files(_real, f"{i}/{_n}")) for i in range(1, _n + 1)]
        _roots = {kernel_cost.mod_name(f) for f in _real if kernel_cost.import_only_file(f)}
        arm("D550: the shards' build targets partition the modules that declare anything (each compiled in one shard)",
            sorted(sum(tg, [])) == sorted({kernel_cost.mod_name(f) for f in _real} - _roots), [len(x) for x in tg])
        arm("D550: the import-only modules are exactly the roots X86 and Tests, and no shard builds either",
            _roots == {"X86", "Tests"} and not _roots & set(sum(tg, [])), sorted(_roots))
        # D550: ONE `lean` run a gated module. The run is stubbed (no Lean here): it answers as the profiler does, the
        # cumulative block on stderr and, under `--json`, one message per declaration on stdout, and it counts its calls.
        calls, _true_run = [], kernel_cost.lean_route.run

        class _R:
            returncode = 0
        def _stub(verb, a):
            calls.append(list(a))
            r = _R()
            r.stderr = "cumulative profiling times:\n\ttype checking 3.5s\n"
            r.stdout = "\n".join(json.dumps({"pos": {"line": ln}, "data": f"type checking took {v}"})
                                 for ln, v in ((2, "1.5s"), (4, "250ms"))) if "--json" in a else ""
            return r
        gf = os.path.join(td, "Gated.lean")
        open(gf, "w", encoding="utf-8").write("import X86\ntheorem big : True := trivial\n\ntheorem small : True := trivial\n")
        try:
            kernel_cost.lean_route.run = _stub
            g1 = kernel_cost.profile_module(gf, decls=True)
            n1, calls[:] = list(calls), []
            g2 = kernel_cost.profile_module(gf)
            n2 = list(calls)
        finally:
            kernel_cost.lean_route.run = _true_run
        arm("D550: a gated module's total AND its declarations come from ONE lean run, under the per-declaration flags",
            len(n1) == 1 and n1[0][:-1] == kernel_cost.PER_DECL_FLAGS and g1["ms"] == 3500.0
            and g1["decls"] == {"big": 1500.0, "small": 250.0}, f"{len(n1)} run(s), {g1.get('ms')}, {g1.get('decls')}")
        arm("control: an ungated module is read with the plain flags, once, and reports no declarations",
            len(n2) == 1 and "--json" not in n2[0] and g2["ms"] == 3500.0 and "decls" not in g2, f"{n2}")
        for body, want in (("X86.Syntax 2\n", "no `@shards"), ("@shards 3\nX86.Syntax 4\n", "outside 1..3"),
                           ("@shards 3\nX86.Syntax 1\nX86.Syntax 2\n", "listed twice"),
                           ("@shards 3\nX86.Syntax\n", "not `<module>")):
            open(pf, "w", encoding="utf-8").write(body)
            try:
                kernel_cost.read_shard_plan(pf)
                arm(f"RED: a bad plan refuses ({want})", False, "it was accepted")
            except ValueError as e:
                arm(f"RED: a bad plan refuses ({want})", want in str(e), str(e))
        open(pf, "w", encoding="utf-8").write("@shards 3\n")
        try:
            kernel_cost.shard_files(files, "1/2", pf)
            arm("RED: a --shard N that is not the plan's refuses", False, "accepted")
        except ValueError as e:
            arm("RED: a --shard N that is not the plan's refuses", "@shards 3" in str(e), str(e))
        for spec in ("0/3", "4/3", "x", ""):
            try:
                kernel_cost.parse_shard(spec)
                arm(f"RED: --shard {spec!r} refuses", False, "accepted")
            except ValueError:
                arm(f"RED: --shard {spec!r} refuses", True)
        # D550: the weight is a module's head wall PLUS its base wall, and a gated module weighs once. Head walls 10, 12,
        # 7; GB is new (no base), GA and GC read 9 and 6 on the base: weights 19, 12, 13.
        def walls(decl_map, base=True):
            d = _synthetic({"GA": 1.0, "GC": 1.0}, {"GA": 1.0, "GB": 1.0, "GC": 1.0})
            for r in d["readings"]["head"]:
                r["cpu"] = {"GA": {"real_s": 10.0}, "GB": {"real_s": 12.0}, "GC": {"real_s": 7.0}}
            for r in d["readings"]["base"]:
                r["cpu"] = {"GA": {"real_s": 9.0}, "GC": {"real_s": 6.0}}
            if not base:
                d["readings"]["base"] = []
            d["decl_map"] = decl_map
            p = os.path.join(td, "walls.json")
            json.dump(d, open(p, "w", encoding="utf-8"))
            return shard_plan(p, 2)
        plan, load, w = walls({})
        arm("D550: the plan weighs head + base walls, and a module the base lacks weighs its head alone (19, 12, 13)",
            w == {"GA": 19.0, "GB": 12.0, "GC": 13.0} and plan["GB"] == plan["GC"] != plan["GA"]
            and sorted(load) == [19.0, 25.0], f"w {w} plan {plan} load {load}")
        _p, _l, w2 = walls({"GA": ["t1"]})
        arm("D550: a gated module (decl_map) weighs ONCE: it is read once a pass", w2 == w, f"w {w2} vs {w}")
        plan, load, w = walls({}, base=False)
        arm("control: a readings file with no base pass plans by its head walls (12 | 10 + 7)",
            w["GA"] == 10.0 and plan["GA"] == plan["GC"] != plan["GB"] and sorted(load) == [12.0, 17.0],
            f"w {w} plan {plan} load {load}")
        # D550: run 48758446075's shard 2, built small: M2 is the only module of shard 2 and only the head has it.
        _ex = {"M1": 1, "M2": 2, "M3": 1}
        _pp = plan_population_problems(2, _ex, {"base": {"M1", "M3"}, "head": {"M1", "M2", "M3"}})
        arm("RED: a shard whose every module the change ADDS is refused from the trees (run 48758446075's shard 2)",
            len(_pp) == 1 and "shard 2/2 holds no module of the base tree" in _pp[0], _pp)
        arm("control: the same plan over two trees that both hold M2 is populated",
            plan_population_problems(2, _ex, {"base": {"M1", "M2"}, "head": {"M1", "M2", "M3"}}) == [])
        _pp = plan_population_problems(2, _ex, {"base": {"M1", "M2"}, "head": {"M1", "M3"}})
        arm("RED: …and a shard the change EMPTIES (its only module deleted) is refused on the head side",
            len(_pp) == 1 and "shard 2/2 holds no module of the head tree" in _pp[0], _pp)
        # D502 §3: a module no run has read is placed from a stated estimate; an estimate for a read one refuses.
        p_est = os.path.join(td, "walls.json")
        plan, load, w = shard_plan(p_est, 2, {"GN": 15.0})
        arm("D502 §3: an estimated module (GN 15 s, unread) is weighed at its estimate and placed (load 44 s = 15 + 29)",
            w.get("GN") == 15.0 and "GN" in plan and abs(sum(load) - 44.0) < 1e-9,
            f"w {w} plan {plan} load {load}")
        try:
            shard_plan(p_est, 2, {"GB": 1.0})
            arm("RED: an estimate for a module the readings hold refuses (a reading beats an estimate)", False,
                "accepted")
        except ValueError as e:
            arm("RED: an estimate for a module the readings hold refuses (a reading beats an estimate)",
                "GB" in str(e) and "reading beats" in str(e), str(e))
        ef = os.path.join(td, "est.txt")
        for body, want in (("GN x\n", "not `<module> <seconds>`"), ("GN 0\n", "not `<module> <seconds>`"),
                           ("GN 1\nGN 2\n", "listed twice")):
            open(ef, "w", encoding="utf-8").write(body)
            try:
                read_estimates(ef)
                arm(f"RED: a bad estimate file refuses ({want})", False, "accepted")
            except ValueError as e:
                arm(f"RED: a bad estimate file refuses ({want})", want in str(e), str(e))
        open(ef, "w", encoding="utf-8").write("# a comment\nGN 15.5  # its source\n")
        arm("control: a well-formed estimate file reads (comments skipped)", read_estimates(ef) == {"GN": 15.5},
            read_estimates(ef))
        # Row 369 (d): `--shard-plan` and `--estimate` print ONLY the file's basename into the committed `#` lines,
        # never the caller's full local directory path.
        _saved_argv = sys.argv
        _buf = io.StringIO()
        try:
            sys.argv = ["kernel_delta.py", "--shard-plan", p_est, "--shard", "2", "--estimate", ef]
            with contextlib.redirect_stdout(_buf):
                _rc_sp = main()
        finally:
            sys.argv = _saved_argv
        _sp_out = _buf.getvalue()
        arm("row 369 (d): --shard-plan prints basenames only, never the input directory path",
            _rc_sp == 0 and "from walls.json:" in _sp_out and "from est.txt)" in _sp_out and td not in _sp_out,
            f"rc={_rc_sp} out={_sp_out!r}")
    return names, bad


def passes_arms():
    """(names, bad) — D583: a start that never ran Lean costs one pass, a finished pass is on disk, and neither rule reaches
    further than it says. `profile`, `git`, `subprocess.run` and the wait are stubs; no tree is built."""
    global profile, git, PASS_RETRY_WAIT, measure, null_pair_reason
    names, bad = [], []

    def arm(name, ok, why=""):
        names.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   ({why})"))
        if not ok:
            bad.append(name)

    real = (profile, git, PASS_RETRY_WAIT, subprocess.run)
    real_main = (measure, null_pair_reason)
    top = tempfile.mkdtemp(prefix="x86lean-kd-passes-")
    calls = []

    def stub(fail=(), exc=PassNeverStarted):
        """A profiler whose k-th CALL exits for k in `fail`; a reading names the call that took it."""
        calls.clear()

        def prof(wt, decl_mods, shard=None, only=None):
            calls.append(os.path.basename(wt))
            if len(calls) in fail:
                raise exc(2)
            return {"modules": {"X86.Syntax": float(len(calls))}, "decls": {}, "load1": 1.0, "load5": 1.0,
                    "only": list(only) if only else None}
        return prof

    def run(d, repeats=2, base="A", head="B", **k):
        """(result or exit code, what it printed)"""
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                return measure(base, head, repeats, keep=os.path.join(top, "wt"), passes=d and os.path.join(top, d), **k), buf.getvalue()
        except SystemExit as e:
            return e.code, buf.getvalue()

    def taken(d):
        return [(r["pass"], r["side"], r["modules"]["X86.Syntax"]) for r in
                sorted(d["readings"]["base"] + d["readings"]["head"], key=lambda r: r["pass"])] if isinstance(d, dict) else d

    def on_disk(d):
        return sorted(os.listdir(os.path.join(top, d))) if os.path.isdir(os.path.join(top, d)) else []
    git = lambda *a, **k: ("%040x" % (int.from_bytes(a[1].encode(), "big"))) if a[0] == "rev-parse" else ""  # noqa: E731
    PASS_RETRY_WAIT = 0
    try:
        want = [(1, "base", 1.0), (2, "head", 2.0), (3, "head", 3.0), (4, "base", 4.0)]
        profile = stub()
        plain, _ = run(None)
        arm("CONTROL — with no --passes and no refusal, four ABBA passes and nothing marked reused or retried",
            taken(plain) == want and pass_sides(2) == [w[1] for w in want]
            and not any(k in r for r in plain["readings"]["base"] + plain["readings"]["head"] for k in ("tries", "reused")),
            f"{taken(plain)}")

        # RETRY: the refused START is call 4 (pass 4's first try): KZ11's shape, the last pass.
        profile = stub({4})
        d, out = run("retry")
        last = max(d["readings"]["base"], key=lambda r: r["pass"]) if isinstance(d, dict) else {}
        arm("RED-FIRST (KZ11) — a start Lean never made costs ONE pass: it is taken again whole, the other three stand",
            taken(d) == want[:3] + [(4, "base", 5.0)] and len(calls) == 5 and last.get("tries") == 2
            and "pass 4 (base): Lean NEVER STARTED, try 1 of" in out, f"{taken(d)}; {len(calls)} calls")
        cond = pass_conditions(d)["passes"] if isinstance(d, dict) else []
        arm("the retried pass is named in the record's conditions, and only that one",
            [c.get("tries") for c in cond] == [None, None, None, 2], f"{cond}")
        profile = stub({4}, SystemExit)
        d, out = run("noretry")
        arm("any OTHER profiler exit is NOT retried: exit 2 at that pass, and the three finished passes are on disk",
            d == 2 and len(calls) == 4 and "NEVER STARTED" not in out
            and on_disk("noretry") == ["pass-01-base.json", "pass-02-head.json", "pass-03-head.json"],
            f"{taken(d)}; {len(calls)} calls")
        profile = stub(set(range(2, 40)))
        d, out = run("bounded")
        arm(f"the retry is BOUNDED: a wrapper that never starts ends the run (exit 2) after {PASS_TRIES} tries of one pass",
            d == 2 and len(calls) == 1 + PASS_TRIES and f"try {PASS_TRIES} of {PASS_TRIES}" in out and "giving up" in out,
            f"{taken(d)}; {len(calls)} calls")

        # REUSE: `noretry` holds passes 1-3 of this very run.
        profile = stub()
        d, out = run("noretry")
        arm("a relaunch REUSES the finished passes and takes only the missing one, and both the line and the record say so",
            taken(d) == want[:3] + [(4, "base", 1.0)] and calls == ["base"] and "3 of 4 passes REUSED" in out
            and [bool(c.get("reused")) for c in pass_conditions(d)["passes"]] == [True, True, True, False],
            f"{taken(d)}; calls {calls}")
        profile = stub()
        d2, out = run("noretry")
        arm("a relaunch over a COMPLETE directory takes nothing and returns the same readings",
            calls == [] and taken(d2) == taken(d), f"{taken(d2)}; calls {calls}")
        for what, kw in (("another head", {"head": "C"}), ("another base", {"base": "C"}),
                         ("another scope", {"only": [plant_file()]})):
            d, out = run("noretry", **kw)
            arm(f"a saved pass of {what} REFUSES the run before any pass, and names the field",
                d == 2 and calls == [] and "was taken by another run" in out, f"{taken(d)}; {out.strip()[:160]}")
        for n in (1, 3):
            d, out = run("noretry", repeats=n)
            arm(f"a saved pass of a run of another number of repeats REFUSES, {n} here and 2 there",
                d == 2 and calls == [] and f"repeats '2', this run '{n}'" in out, f"{taken(d)}; {out.strip()[:160]}")
        nd = os.path.join(top, "noretry")
        os.makedirs(nd, exist_ok=True)              # a mutant that saved nothing reds by name here, never by a crash
        key = {}
        if "pass-01-base.json" in on_disk("noretry"):
            with open(os.path.join(nd, "pass-01-base.json"), encoding="utf-8") as f:
                key = json.load(f)["key"]
        arm("the key on disk is `pass_key`'s own, whole",
            key == json.loads(json.dumps(pass_key("%040x" % 65, "%040x" % 66, 2, sorted(gated_declarations()), None, None))), f"{key}")
        # ONE MORE PASS THAN THE RUN TAKES, under the run's own key: it would be dropped in silence.
        extra = os.path.join(nd, "pass-05-head.json")
        with open(extra, "w", encoding="utf-8") as f:
            json.dump({"key": key, "reading": {"pass": 5, "side": "head"}}, f)
        d, out = run("noretry")
        arm("more saved passes than this run takes REFUSES", d == 2 and calls == [] and "is not pass 5 of a 2-repeat run" in out,
            f"{taken(d)}; {out.strip()[:160]}")
        os.remove(extra)

        # A TOOL EDITED WHILE THE RUN IS ON: what is read after it is not this key's, and is not saved under it.
        def edits(wt, decl_mods, shard=None, only=None):
            if len(calls) == 1:
                os.environ["LAKE_PLANTED"] = "1"
            return stub_prof(wt, decl_mods, shard, only)
        stub_prof = stub()
        profile = edits
        os.environ.pop("LAKE_PLANTED", None)
        try:
            d, out = run("edited")
        finally:
            os.environ.pop("LAKE_PLANTED", None)
        arm("what is read after a field of the key has changed is NOT saved under it; the run still returns every pass",
            taken(d) == want and on_disk("edited") == ["pass-01-base.json"] and out.count("was NOT saved: env changed") == 3, f"{taken(d)}; {on_disk('edited')}")
        profile = stub()

        # THE KEY, FIELD BY FIELD (D583 §6): each thing that changes a reading, changed ALONE, moves its own field and no other.
        tools, wrap = os.path.join(top, "tools"), os.path.join(top, "saltbuild.sh")
        shards = os.path.basename(kernel_cost.SHARD_FILE)
        os.makedirs(tools)
        for f in READERS + (shards,):
            shutil.copyfile(os.path.join(os.path.dirname(KCOST), f), os.path.join(tools, f))
        with open(wrap, "w", encoding="utf-8") as f:
            f.write("one")
        real_route, real_host, env_was = lean_route.route, socket.gethostname, dict(os.environ)
        seen = set()

        def moved(undo=None, change=None, shard=None, **k):
            """The fields that differ between the key before `change()` and after it, or under other arguments."""
            args = dict(base_sha="A", head_sha="B", repeats=2, decl_mods=["m"], shard=shard, only=None, tools_at=tools)
            was = pass_key(**args)
            if change:
                change()
            now = pass_key(**{**args, **k})
            if undo:
                undo()
            got = {f for f in set(was) | set(now) if was.get(f) != now.get(f)}
            seen.update(got)
            return got

        def append(f):
            with open(f, "a", encoding="utf-8") as fh:
                fh.write("#")
        try:
            lean_route.route = lambda *a: ("wrapper", wrap)
            for k in [k for k in os.environ if k.startswith(("LEAN_", "LAKE_", "ELAN_"))]:
                del os.environ[k]
            arm("CONTROL — nothing changed, no field of the key moves", moved() == set() and moved(shard="1/6") == set())
            for what, want_f, kw in (("the base", "base", {"base_sha": "C"}), ("the head", "head", {"head_sha": "C"}), ("the repeats", "repeats", {"repeats": 3}),
                                     ("the gated modules", "decl_mods", {"decl_mods": ["n"]}), ("the files read", "only", {"only": ["X86/Syntax.lean"]})):
                got = moved(**kw)
                arm(f"the key: {what} alone", got == {want_f}, f"{got}")
            got = (lambda a, b: {f for f in a if a[f] != b[f]})(*[pass_key("A", "B", 2, ["m"], n, None, tools) for n in ("1/6", "2/6")])
            seen.update(got)
            arm("the key: the shard alone", got == {"shard"}, f"{got}")
            got = moved(change=lambda: setattr(socket, "gethostname", lambda: "elsewhere"), undo=lambda: setattr(socket, "gethostname", real_host))
            arm("the key: the box alone", got == {"machine"}, f"{got}")
            got = moved(change=lambda: append(wrap))
            arm("the key: the build wrapper's own bytes", got == {"route"}, f"{got}")
            got = moved(change=lambda: setattr(lean_route, "route", lambda *a: ("bare", "lake")))
            arm("the key: bare lake where the saved pass went through the wrapper", got == {"route"}, f"{got}")
            for var in ("LEAN_NUM_THREADS", "ELAN_TOOLCHAIN", "LAKE_HOME"):
                got = moved(change=lambda: os.environ.update({var: "1"}), undo=lambda: os.environ.pop(var, None))
                arm(f"the key: {var}", got == {"env"}, f"{got}")
            for f in READERS:
                got = moved(change=lambda: append(os.path.join(tools, f)))
                arm(f"the key: one byte of {f}", got == {"tools"}, f"{got}")
            got = moved(change=lambda: append(os.path.join(tools, shards))), moved(change=lambda: append(os.path.join(tools, shards)), shard="1/6")
            arm("the key: the shard plan's bytes, for a shard and for no other run", got == (set(), {"tools"}), f"{got}")
            got = set(pass_key("A", "B", 2, ["m"], None, None, tools)) - seen
            arm("and no field of the key is without an arm", not got, f"{got}")
        finally:
            lean_route.route, socket.gethostname = real_route, real_host
            os.environ.clear()
            os.environ.update(env_was)
        # READERS is derived here from the profiler's imports, so a file it starts to read through is not left out of the digest.
        import ast
        here, todo, want_r = os.path.dirname(KCOST), ["kernel_cost"], {"kernel_delta.py"}
        while todo:
            m = todo.pop()
            if m + ".py" in want_r or not os.path.exists(os.path.join(here, m + ".py")):
                continue
            want_r.add(m + ".py")
            with open(os.path.join(here, m + ".py"), encoding="utf-8") as f:
                for x in ast.walk(ast.parse(f.read())):
                    todo += [a.name for a in x.names] if isinstance(x, ast.Import) else [x.module or ""] if isinstance(x, ast.ImportFrom) else []
        arm("READERS is the profiler, every file of scripts/ it imports, and this file", set(READERS) == want_r and len(set(READERS)) == len(READERS),
            f"{sorted(want_r ^ set(READERS))}")
        if "pass-02-head.json" in on_disk("noretry"):
            os.remove(os.path.join(nd, "pass-02-head.json"))
        d, out = run("noretry")
        arm("a HOLE in the saved passes REFUSES", d == 2 and calls == [] and "one is missing" in out, f"{taken(d)}; {out.strip()[:160]}")
        with open(os.path.join(nd, "pass-02-head.json"), "w", encoding="utf-8") as f:
            f.write('{"key"')
        d, out = run("noretry")
        arm("a saved pass that does not parse REFUSES", d == 2 and calls == [] and "is not a saved pass" in out,
            f"{taken(d)}; {out.strip()[:160]}")
        # D618 (gemini's note on #283): JSON that parses and is no pass. The first two ended in a traceback; the third was LOADED.
        os.remove(os.path.join(nd, "pass-02-head.json"))
        with open(os.path.join(nd, "pass-01-base.json"), encoding="utf-8") as f:
            whole = f.read()
        for what, edit in (("a key that is no object", lambda r: r.update(key=5)), ("a reading that is no object", lambda r: r.update(reading=7)),
                           ("a reading that holds no modules", lambda r: r["reading"].pop("modules"))):
            rec = json.loads(whole)
            edit(rec)
            with open(os.path.join(nd, "pass-01-base.json"), "w", encoding="utf-8") as f:
                json.dump(rec, f)
            d, out = run("noretry")
            arm(f"a saved pass with {what} REFUSES", d == 2 and calls == [] and "is not a saved pass (its" in out, f"{taken(d)}; {out.strip()[:160]}")
        with open(os.path.join(nd, "pass-01-base.json"), "w", encoding="utf-8") as f:
            f.write(whole)
        open(os.path.join(top, "afile"), "w", encoding="utf-8").close()
        d, out = run("afile")
        arm("a --passes that cannot hold a file REFUSES before any pass, not after one",
            d == 2 and calls == [] and "cannot keep a pass there" in out, f"{taken(d)}; {out.strip()[:160]}")
        d, out = run("planted", plant=lambda wt: None)
        arm("passes beside a PLANT REFUSES", d == 2 and calls == [] and "planted tree" in out, f"{taken(d)}; {out.strip()[:160]}")

        # `profile` ITSELF: which of the profiler's exits is the one to retry. `subprocess.run` answers as KZ11's did: the
        # refusal line is the one `lean_route` prints, made here by raising it, never typed.
        def said(rc):
            buf, loud = io.StringIO(), lean_route.RouteRefused.loud
            lean_route.RouteRefused.loud = True
            record = os.environ.pop(lean_route.REFUSALS_ENV, None)          # a planted refusal is no build that did not run (D602)
            try:
                with contextlib.redirect_stderr(buf):
                    lean_route.unwrap(f"saltbuild EXIT={rc} (x)\n" if rc else "no trailer\n", rc)
            except lean_route.RouteRefused:
                pass
            finally:
                lean_route.RouteRefused.loud = loud
                if record is not None:
                    os.environ[lean_route.REFUSALS_ENV] = record
            return buf.getvalue()
        profile = real[0]
        got = {}
        for tag, err in (("75", said(75)), ("76", said(76)), ("grammar", said(0)), ("compile", "⛔ X.lean did not compile\n")):
            subprocess.run = lambda cmd, *a, _e=err, **k: subprocess.CompletedProcess(cmd, 2, stdout="", stderr=_e)
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    profile("WT", ["X86.Syntax"])
            except SystemExit as e:
                got[tag] = (type(e).__name__, e.code)
            finally:
                subprocess.run = real[3]
        arm("profile() tells a start Lean never made (the wrapper's 75 and 76) from every other exit, all of them exit 2",
            got == {"75": ("PassNeverStarted", 2), "76": ("PassNeverStarted", 2), "grammar": ("SystemExit", 2),
                    "compile": ("SystemExit", 2)} and "lean_route REFUSED" in said(0), f"{got}")

        # THE FLAG BINDS: `main` on the gate's argv and on a shard's hands `--passes` to `measure`, and refuses it where no
        # pass is taken. `measure` is a recorder that ends the command (exit 7); nothing past it runs.
        def rec(*a, **k):
            asked.append(k.get("passes"))
            raise SystemExit(7)
        asked, codes, argv = [], [], sys.argv
        measure, null_pair_reason = rec, lambda *a, **k: None
        for extra in ([], ["--shard", "1/6", "--out", os.path.join(top, "o.json")], ["--readings", "none.json"]):
            sys.argv = ["kernel_delta.py", "--base", "A", "--head", "B", "--passes", "P"] + extra
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    codes.append(main())
            except (SystemExit, OSError) as e:
                codes.append(getattr(e, "code", type(e).__name__))
            finally:
                sys.argv = argv
        arm("`--passes P` reaches measure() from the gate's command and from a shard's, and is refused beside --readings",
            asked == ["P", "P"] and codes == [7, 7, 2], f"asked {asked}, exits {codes}")
    finally:
        profile, git, PASS_RETRY_WAIT, subprocess.run = real
        measure, null_pair_reason = real_main
        shutil.rmtree(top, ignore_errors=True)
    return names, bad


def selftest():
    """⛔ EVERY WAY THE COMPARISON COULD STOP LOOKING, DRIVEN SEPARATELY.

    These arms carry NO measurement: they feed the verdict function readings it
    cannot tell from real ones. That is deliberate and it is also the limit of
    what they prove — a green here says the comparison is sound and says NOTHING
    about whether the profiler can see a code change. `--selftest-measure` is the
    arm that creates that condition, and it is the one the helm asked for."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    arms, bad = [], []

    def run(name, data, default_ms, budgets, want_rc, want_text=None, floor=None,
            ceilings=None):
        rc, lines = verdict(data, default_ms, budgets, floor, quiet=True,
                            ceilings=ceilings)
        out = "\n".join(lines)
        ok = rc == want_rc and (want_text is None or want_text in out)
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name +
              ("" if ok else f"   (rc={rc}, wanted {want_rc} / {want_text!r})"))
        if not ok:
            bad.append(name)
            for l in lines:
                print("      " + l)

    # ⭐ THE CONTROL COMES FIRST: four reds prove the comparison can fail; only
    # this proves it can pass, and an arm suite with no green arm is a suite that
    # would also pass if the gate refused everything.
    run("control: a delta inside its budget is CLEAN",
        _synthetic({"M": 100.0}, {"M": 110.0}), None, {"M": ("abs", 50.0)}, 0, "ok")
    run("a delta OVER its budget FAILS",
        _synthetic({"M": 100.0}, {"M": 200.0}), None, {"M": ("abs", 50.0)}, 1, "OVER BUDGET")
    run("a unit with NO budget and no @default FAILS",
        _synthetic({"M": 100.0}, {"M": 101.0}), None, {}, 1, "NO BUDGET")
    run("a unit with no budget but a @default is gated AND LISTED",
        _synthetic({"M": 100.0}, {"M": 101.0}), ("abs", 50.0), {}, 0, "fell to @default")
    run("a @default that does not cover the delta still FAILS",
        _synthetic({"M": 100.0}, {"M": 400.0}), ("abs", 50.0), {}, 1, "OVER BUDGET")
    # ⛔ ROW 61 (paper's finding on #172): a pass with NO reading for a unit is OMITTED and NAMED. The pair is the
    # arm: the same five readings with that pass scored 0.0 — what kernel_cost used to emit — refuse UNMEASURABLE,
    # so the omission is what decides, not the fixture.
    _om = _explicit([1000.0, 1010.0, 990.0], [1050.0, 1040.0, 1060.0])
    _om["readings"]["head"].append({"modules": {}, "decls": {}, "load1": 1.0, "unread": ["M"], "pass": 6})
    run("row 61: an UNREAD pass is omitted from the band and NAMED, never scored 0",
        _om, None, {"M": ("abs", 200.0)}, 0, "UNREAD on pass 6 (head): M")
    _z = _explicit([1000.0, 1010.0, 990.0], [1050.0, 1040.0, 1060.0, 0.0])
    run("row 61's control: the SAME readings with that pass as 0.0 do NOT read clean (the old shape)",
        _z, None, {"M": ("abs", 200.0)}, 3, "UNMEASURABLE")
    # ⛔ ROW 61, paper's pre-read (11-13): the omission one level up. EVERY head pass unread left `hs` empty and read
    # CLEAN at delta -1000 (driven at 3c71bb8: rc 0). Both sides, and the GONE shape beside them unchanged.
    def _unread(base_vals, head_vals, unread_side, n_unread):
        d = _explicit(base_vals, head_vals)
        for i in range(n_unread):
            d["readings"][unread_side].append({"modules": {}, "decls": {}, "load1": 1.0, "unread": ["M"],
                                               "pass": 10 + i})
        return d
    run("row 61: EVERY head pass unread REFUSES (rc 3), never CLEAN at the base's negation",
        _unread([1000.0, 1010.0, 990.0], [], "head", 3), None, {"M": ("abs", 200.0)}, 3,
        "M (head): 3 pass(es) unread, 0 reading(s) left")
    run("row 61: one head reading left after the omissions REFUSES as UNREAD, not as a NEW-band straddle",
        _unread([1000.0, 1010.0, 990.0], [1050.0], "head", 2), None, {"M": ("abs", 200.0)}, 3,
        "REFUSES ON AN UNREAD UNIT")
    run("row 61: EVERY base pass unread REFUSES (rc 3), never enters the NEW-unit arm",
        _unread([], [1050.0, 1040.0, 1060.0], "base", 3), None, {"M": ("abs", 200.0)}, 3,
        "M (base): 3 pass(es) unread, 0 reading(s) left")
    _gone = _explicit([1000.0, 1010.0, 990.0], [])
    _gone["readings"]["head"] = [{"modules": {}, "decls": {}, "load1": 1.0} for _ in range(3)]
    run("row 61's control: a unit GONE with NO unread tag keeps the GONE behaviour (flagged, not UNREAD)",
        _gone, None, {"M": ("abs", 2000.0)}, 0, "GONE from head")

    # ⛔ ROW 61b (paper's LOW 1 on #185, driven by paper with this exact shape): a module with a named declaration,
    # three base passes read and three head passes UNREAD for the module. Every row of M (the module, its @decl, its
    # @residue) must refuse as UNREAD, none may take the GONE path, and none may print 0.0 for the head. The control
    # is the same readings with the head READ: rc 0, three rows ok.
    def _subunits(head_read):
        def rd(tot, foo):
            return {"modules": {"M": tot}, "decls": {"M": {"foo": foo}}, "load1": 1.0}
        base = [rd(1000.0, 600.0), rd(1010.0, 605.0), rd(990.0, 595.0)]
        head = ([rd(1005.0, 603.0), rd(1015.0, 607.0), rd(995.0, 598.0)] if head_read else
                [{"modules": {}, "decls": {}, "load1": 1.0, "unread": ["M"], "pass": 4 + i} for i in range(3)])
        return {"base_rev": "0" * 40, "head_rev": "1" * 40, "planted": False,
                "box": "BOX synthetic — no measurement in this run", "decl_map": {"M": ["foo"]},
                "readings": {"base": base, "head": head}}
    _bud = {"M": ("abs", 200.0), "M @decl foo": ("abs", 200.0), "M @residue": ("abs", 200.0)}
    for _name, _head_read, _want_rc in (
            ("row 61b: an UNREAD module's @decl and @residue units REFUSE with it, never 0.0 under GONE", False, 3),
            ("row 61b's control: the same module READ on the head reads CLEAN, three rows ok", True, 0)):
        _rc, _lines = verdict(_subunits(_head_read), None, _bud, quiet=True)
        _rows = [l for l in _lines if l.startswith("M ") or l.startswith("M\t") or l.split()[:1] == ["M"]]
        if _head_read:
            _ok = _rc == 0 and sum(1 for l in _rows if l.rstrip().endswith("ok")) == 3
        else:
            _ok = (_rc == 3 and sum(1 for l in _rows if "UNREAD — REFUSED" in l) == 3
                   and not any("GONE" in l for l in _lines)
                   and not any(" 0.0 " in l for l in _rows))
        arms.append(_name)
        print(("  ✔ " if _ok else "  ⛔ ") + _name + ("" if _ok else f"   (rc={_rc}, wanted {_want_rc})"))
        if not _ok:
            bad.append(_name)
            for l in _lines:
                print("      " + l)
    # ⛔ THE ARM THAT MATTERS MOST FOR HONESTY: a budget under the run's own
    # measured spread is not a verdict about the commit, and must not be reported
    # as one — in EITHER direction.
    run("a budget under this run's own uncertainty REFUSES, not passes",
        _synthetic({"M": 100.0}, {"M": 105.0}, jitter=80.0), None, {"M": ("abs", 50.0)},
        3, "UNMEASURABLE")
    # ⛔⛔ THIS ARM USED TO SAY `_synthetic({"M":100},{"M":900}, jitter=80)` MUST
    # REFUSE, against a 50 ms budget — a delta of +800 on a box whose noise is
    # ±142, sixteen times its allowance and five bands clear of it. The old rule
    # refused it because the readings' RANGE (80) exceeded the BUDGET (50), and
    # the arm's name made that sound like a principle. It is a principle only
    # when the run genuinely cannot tell. ⇒ THE PAIR NOW SPLITS THE TWO CASES,
    # and the second one is D141's red-first: a gate that cannot convict a
    # commit sixteen times over its budget is not being careful, it is blind.
    run("a REFUSAL outranks an over-budget red WHEN THE BAND STRADDLES",
        _synthetic({"M": 100.0}, {"M": 160.0}, jitter=80.0), None, {"M": ("abs", 50.0)},
        3, "UNMEASURABLE")
    run("a delta far over budget is CONVICTED even though the box's noise "
        "exceeds that budget",
        _synthetic({"M": 100.0}, {"M": 900.0}, jitter=80.0), None, {"M": ("abs", 50.0)},
        1, "OVER BUDGET")
    # ⭐⭐⭐ D141's OWN RED-FIRST, AND IT IS THE ARM THE OLD STATISTIC COULD NOT
    # HAVE PASSED. The SAME per-reading dispersion, four times the repeats: the
    # readings' RANGE is identical (600.0 in both runs, printed in the `range`
    # column), so the old rule's verdict could not move — its stated remedy,
    # "re-run with more --repeats", was arithmetically a no-op at best and, with
    # real draws instead of a repeating pattern, strictly counter-productive
    # (measured: 84% refusal at n=3 rising to 100% at n=6 and every n above).
    # The band falls as 1/sqrt(n), so buying repeats buys a verdict.
    PATTERN = [-300.0, 0.0, +300.0]
    b3 = [1000.0 + x for x in PATTERN]
    h3 = [1120.0 + x for x in PATTERN]
    run("the remedy is a NO-OP at three repeats: the band still straddles",
        _explicit(b3, h3), None, {"M": ("abs", 500.0)}, 3, "UNMEASURABLE")
    run("…and the SAME dispersion at twelve repeats DECIDES it — the range is "
        "unchanged, the band is not",
        _explicit(b3 * 4, h3 * 4), None, {"M": ("abs", 500.0)}, 0, "ok")
    # ⛔ THE ARM THAT PROVES THE TWO RUNS REALLY DID SHARE A DISPERSION. Without
    # it the pair above is two unrelated runs and proves nothing about the
    # remedy; the whole claim is that ONE number moved and the other did not.
    r3 = max(max(b3) - min(b3), max(h3) - min(h3))
    r12 = max(max(b3 * 4) - min(b3 * 4), max(h3 * 4) - min(h3 * 4))
    se3, se12 = resolution(b3, h3), resolution(b3 * 4, h3 * 4)
    same_range, band_fell = (r3 == r12), (se12 < se3)
    arms.append("the range is blind to the repeats the band spends")
    print(("  ✔ " if (same_range and band_fell) else "  ⛔ ") +
          f"the range is blind to the repeats the band spends "
          f"(range {r3:.0f} → {r12:.0f}; band ±{K_SIGMA*se3:.0f} → ±{K_SIGMA*se12:.0f})")
    if not (same_range and band_fell):
        bad.append("the range is blind to the repeats the band spends")

    # ⭐⭐⭐ THE REFUSAL'S OWN REMEDY, SPLIT — because `~8` and `~47` were printed
    # in the same sentence shape and only one of them names an act anybody takes.
    # Derived from this repository's verdict ledger, not imagined: of the seven
    # `Tests.Coverage` refusals it has recorded, four need n ≤ 10 and three need
    # n ≥ 23. ⛔ A HEAD OBEYING ci.yml's OLD STANDING INSTRUCTION ("raise --repeats
    # to what that line says") WOULD READ `~47` AND EITHER SPEND FOUR HOURS OR,
    # far more likely, quietly widen the budget — the one move this gate forbids.
    # [[feedback-a-remedy-is-an-ungated-claim]]
    JIT = [-150.0, 0.0, 150.0, -75.0, 75.0, 0.0]
    run("a NOISY BOX under a cheap commit is priced as a PRICE, not an allowance",
        _explicit([1000.0 + x for x in [-500.0, 0.0, 500.0, -250.0, 250.0, 0.0]],
                  [1050.0 + x for x in [-500.0, 0.0, 500.0, -250.0, 250.0, 0.0]]),
        None, {"M": ("abs", 500.0)}, 3, "PRICE AND NOT AN ALLOWANCE")
    run("a delta that sits near its budget says REPEATS ARE NOT THE LEVER",
        _explicit([1000.0 + x for x in JIT], [1450.0 + x for x in JIT]),
        None, {"M": ("abs", 500.0)}, 3, "COMMIT-COST REFUSAL")
    # ⛔ THE ARM THAT PROVES THE TWO ABOVE ARE NOT ONE ARM WEARING TWO NAMES: the
    # SAME dispersion, the same budget, and only the delta moves — so the split is
    # driven by the margin to the budget and NOT by how noisy the box was, which
    # is the whole claim. [[feedback-two-arms-that-agree-to-the-case]]
    run("…and at the SAME dispersion a delta further from its budget is buyable",
        _explicit([1000.0 + x for x in JIT], [1380.0 + x for x in JIT]),
        None, {"M": ("abs", 500.0)}, 3, "PRICE AND NOT AN ALLOWANCE")

    # ⛔ THE DIAGNOSIS MUST NOT DEPEND ON THE CALLER'S n (COMMIT_COST_NEED). `need` is σ and the
    # margin only, so one `need` read at two repeat counts is ONE diagnosis — and a floored `need`
    # (n+1) is never the commit-cost reading. The old `need / n` rule fails the first pair.
    for (nd, nn, want) in [(7, 3, "PRICE AND NOT"), (7, 4, "PRICE AND NOT"),
                           (13, 12, "PRICE AND NOT"), (47, 6, "COMMIT-COST"),
                           (47, 12, "COMMIT-COST")]:
        got = price_of_an_answer(nd, nn)
        name = f"need {nd} at n={nn} reads {want}"
        arms.append(name)
        ok_ = want in got
        print(("  ✔ " if ok_ else "  ⛔ ") + f"the diagnosis is a fact about σ and the margin: {name}")
        if not ok_:
            bad.append(name)

    # ⛔ THE COIN FLIP THE OLD RULE DELIVERED AS A VERDICT. A commit sitting
    # exactly on its budget cannot be called by any run with noise in it, and on
    # a quiet box the old rule called it anyway — measured 50% `ok` / 49% `OVER
    # BUDGET` over 4,000 trials, which is not a gate, it is a toss.
    run("a delta sitting exactly ON its budget REFUSES rather than tossing a coin",
        _explicit([1000.0, 1010.0, 990.0], [1100.0, 1110.0, 1090.0]),
        None, {"M": ("abs", 100.0)}, 3, "exactly ON its budget")

    # ⛔ THE PRECEDENCE ARM. One unit convicted beyond the run's noise, one unit
    # straddling: the commit certainly breaks a budget, and filing that under
    # "could not tell" because a DIFFERENT unit was unresolved is the direction
    # that reads as caution and lands the batch.
    run("a unit convicted beyond the noise outranks a refusal on ANOTHER unit",
        {"base_rev": "0"*40, "head_rev": "1"*40, "planted": False,
         "box": "BOX synthetic — no measurement in this run", "decl_map": {},
         "readings": {"base": [{"modules": {"A": 1000.0, "B": 1000.0}, "decls": {}, "load1": 1.0},
                               {"modules": {"A": 1010.0, "B": 1010.0}, "decls": {}, "load1": 1.0},
                               {"modules": {"A":  990.0, "B":  990.0}, "decls": {}, "load1": 1.0}],
                      "head": [{"modules": {"A": 2000.0, "B": 1100.0}, "decls": {}, "load1": 1.0},
                               {"modules": {"A": 2010.0, "B": 1110.0}, "decls": {}, "load1": 1.0},
                               {"modules": {"A": 1990.0, "B": 1090.0}, "decls": {}, "load1": 1.0}]}},
        None, {"A": ("abs", 100.0), "B": ("abs", 100.0)}, 1, "does not soften this")

    # ⛔ THE HOLE THE RANGE LEFT OPEN AT THE OTHER END: `max - min` of ONE reading
    # is 0.0, so `--repeats 1` could never refuse and the gate returned a verdict
    # off a single pass a side with nothing said about its noise. A run that
    # cannot estimate its own noise has no verdict to give.
    run("one reading a side REFUSES — a run that cannot estimate its noise has "
        "no verdict",
        _explicit([1000.0], [1010.0]), None, {"M": ("abs", 100.0)},
        3, "fewer than two readings")

    # ⛔ a unit present on one side only: silence here would report "no change"
    # about the one direction that is certainly a change.
    # ⛔⛔⛔ THE PAIR THAT WAS NEVER DRIVEN, AND IT IS WHY THE NEW-UNIT PATH
    # SHIPPED BROKEN (D192, helm ruling 2026-09-10). This suite's ONLY exercise
    # of a new unit used to pin `("abs", 1000.0)` — an ABSOLUTE default — and
    # assert rc 0. Under that budget a 10 ms new unit passes and the flag prints,
    # so the arm was green. Under THIS REPOSITORY'S OWN budget file (`@default
    # 23.3%` with `@floor 6`) the identical code path CONVICTS: base is 0, so the
    # relative budget is `23.3% x 0 = 0`, `max(0, floor)` is the FLOOR, and the
    # gate compares the module's TOTAL COST against the resolution of the box.
    # ⇒ 🔑 THE ARM WAS PINNED TO THE ONE BUDGET KIND UNDER WHICH THE BUG IS
    # INVISIBLE. Two green halves meeting at a seam nothing drove.
    #
    # ⛔ AND THE OLD ARM'S rc 0 IS NOW THE FORBIDDEN OUTCOME. It asserted that an
    # unregistered new module PASSES SILENTLY, which is how a twenty-second
    # module gets in. It is rewritten rather than kept: an arm asserting the
    # behaviour a ruling forbids is not a regression test, it is the defect with
    # a tick beside it.
    def _new_unit(unit, ms, base_modules=None, machine="BOXA"):
        """base has no reading for `unit`; head has one. Two readings a side, so
        the head's own spread is estimable and the band is not `inf`."""
        return {"base_rev": "0"*40, "head_rev": "1"*40, "planted": False,
                "box": "BOX synthetic — no measurement in this run",
                "machine": machine, "decl_map": {},
                "readings": {"base": [{"modules": dict(base_modules or {}), "decls": {},
                                       "load1": 1.0}] * 2,
                             "head": [{"modules": dict(base_modules or {}, **{unit: ms}),
                                       "decls": {}, "load1": 1.0}] * 2}}

    # THE REPOSITORY'S OWN CONFIGURATION, named once so the arms below cannot
    # drift from it: `@default 23.3%`, `@floor 6`.
    REPO_DEFAULT, REPO_FLOOR = ("rel", 23.3), 6.0

    run("⭐ a NEW unit under the REPOSITORY'S RELATIVE default is NOT judged "
        "against @floor",
        _new_unit("X86.Program", 10.0), REPO_DEFAULT, {}, 0, "judged as NEW",
        floor=REPO_FLOOR, ceilings={("X86.Program", "BOXA"): 50.0})
    # ⛔ THE MUTATION CONTROL: the SAME arm with the ceiling REMOVED must REFUSE.
    run("⛔ the same NEW unit with its ceiling REMOVED REFUSES — and does not FAIL",
        _new_unit("X86.Program", 10.0), REPO_DEFAULT, {}, 3,
        "THIS IS NOT AN OVER-BUDGET FINDING", floor=REPO_FLOOR, ceilings={})
    # ⛔⛔ THE MACHINE COLUMN, WHICH IS THE HALF THE RULING WAS REPLACED FOR. A
    # ceiling registered for ANOTHER box is not a loose bound — it is an unrelated
    # number, because the local↔runner factor is PER MODULE (1.7×–3.1×) and so
    # cannot be divided out. It must read as ABSENT.
    run("⛔⛔ a ceiling registered for ANOTHER MACHINE is treated as ABSENT",
        _new_unit("X86.Program", 10.0, machine="BOXA"), REPO_DEFAULT, {}, 3,
        "is not a loose bound", floor=REPO_FLOOR,
        ceilings={("X86.Program", "BOXB"): 50.0})
    # ⛔ …and so is one with NO machine at all, which is every entry the registry
    # carried before this column existed.
    run("⛔ a ceiling with NO registered machine is treated as ABSENT",
        _new_unit("X86.Program", 10.0), REPO_DEFAULT, {}, 3,
        "THIS IS NOT AN OVER-BUDGET FINDING", floor=REPO_FLOOR,
        ceilings={("X86.Program", None): 50.0})
    # ⭐⭐⭐ D198's WHOLE POINT: TWO MACHINES, ONE UNIT, BOTH RETAINED. Under the
    # old unit-keyed registry the second line silently replaced the first, so a
    # repository that registered both boxes still refused on one of them — and
    # was never told which. These two arms are the same registry read from two
    # machines, and each must find ITS OWN number.
    _BOTH = {("X86.Program", "BOXA"): 50.0, ("X86.Program", "BOXB"): 900.0}
    run("⭐⭐ a unit registered on BOTH machines is judged on BOXA's number",
        _new_unit("X86.Program", 10.0, machine="BOXA"), REPO_DEFAULT, {}, 0,
        "judged as NEW", floor=REPO_FLOOR, ceilings=dict(_BOTH))
    run("⭐⭐ …and the SAME registry judges BOXB against BOXB's number",
        _new_unit("X86.Program", 800.0, machine="BOXB"), REPO_DEFAULT, {}, 0,
        "judged as NEW", floor=REPO_FLOOR, ceilings=dict(_BOTH))
    # ⛔ THE MUTATION CONTROL FOR THE PAIR: 800 ms is fine against BOXB's 900 and
    # must REFUSE against BOXA's 50 — proving the two entries are really distinct
    # and not one number answering both boxes.
    # ⛔ …and it must refuse down the SAME-MACHINE path ("not a conviction"), not
    # the unregistered one. Asserting only rc 3 would pass on either and prove
    # nothing: both refusals exit 3 and they mean opposite things.
    run("⛔ the pair is not one number: BOXA's reading over BOXA's ceiling REFUSES",
        _new_unit("X86.Program", 800.0, machine="BOXA"), REPO_DEFAULT, {}, 3,
        "THIS IS NOT A CONVICTION", floor=REPO_FLOOR,
        ceilings=dict(_BOTH))
    # ⛔ AND A THIRD BOX STILL FINDS NOTHING, with a message naming what DOES
    # exist — "not yours" and "none at all" are different facts.
    run("⛔ a THIRD machine finds the unit registered, but not for it",
        _new_unit("X86.Program", 10.0, machine="BOXC"), REPO_DEFAULT, {}, 3,
        "registered for BOXA, BOXB", floor=REPO_FLOOR, ceilings=dict(_BOTH))

    # ── THE RUNNER POOL CLASS (row 62, D396) ──
    # GitHub draws a runner VM per JOB, so a line keyed to ONE `runnervm*` name
    # released a NEW unit only on jobs that drew that VM. `@on runner-pool` is a
    # line for the whole hosted pool; it is tried AFTER the exact (unit, machine).
    _POOL = (lambda ms: {("X86.Program", RUNNER_POOL): ms})
    run("⭐ a `@on runner-pool` line releases a NEW unit on a runner VM it has "
        "never seen",
        _new_unit("X86.Program", 10.0, machine="runnervmzzzzz"), REPO_DEFAULT, {},
        0, f"@on {RUNNER_POOL}", floor=REPO_FLOOR, ceilings=_POOL(50.0))
    # ⛔ EXACT BEATS CLASS: 800 ms passes the pool's 900 and must REFUSE against
    # this VM's own 50. If the class were tried first this arm would read rc 0.
    run("⛔ an exact (unit, VM) line beats the pool line",
        _new_unit("X86.Program", 800.0, machine="runnervmaaaaa"), REPO_DEFAULT, {},
        3, "THIS IS NOT A CONVICTION", floor=REPO_FLOOR,
        ceilings={("X86.Program", "runnervmaaaaa"): 50.0, **_POOL(900.0)})
    # ⛔ THE POOL IS THE HOSTED RUNNERS ONLY: katmai and yukon are single boxes
    # whose factor against a runner is PER MODULE, so a pool line is ABSENT there.
    run("⛔ katmai is never in the runner pool",
        _new_unit("X86.Program", 10.0, machine="katmai"), REPO_DEFAULT, {}, 3,
        f"registered for {RUNNER_POOL}", floor=REPO_FLOOR, ceilings=_POOL(50.0))
    run("⛔ …nor is yukon.lan",
        _new_unit("X86.Program", 10.0, machine="yukon.lan"), REPO_DEFAULT, {}, 3,
        f"registered for {RUNNER_POOL}", floor=REPO_FLOOR, ceilings=_POOL(50.0))
    # ⭐ A refusal on a runner VM names the POOL line to add, because the next
    # job draws another VM and a per-VM line would not release it there.
    run("⭐ an unregistered NEW unit on a runner VM is told to add the POOL line",
        _new_unit("X86.Program", 10.0, machine="runnervmqqqqq"), REPO_DEFAULT, {},
        3, f"X86.Program "
           f"{max(10.0 * kernel_cost.HEADROOM, float(kernel_cost.FLOOR_MS)):.0f} "
           f"@on {RUNNER_POOL}", floor=REPO_FLOOR, ceilings={})

    # ⭐ ROW 82 (2026-11-22): GitHub's `ubuntu-latest` is drawn from TWO clouds. The AWS half carries the EC2-default
    # hostname `ip-<n>-<n>-<n>-<n>` (#206's job 137336385208 ran on ip-10-0-131-128: runner group "GitHub Actions",
    # label ubuntu-latest, 0 self-hosted runners; systems @108,967,892). It is in the pool by a FULL match only.
    run("⭐ a `@on runner-pool` line releases a NEW unit on an AWS-hosted runner (ip-10-0-131-128)",
        _new_unit("X86.Program", 10.0, machine="ip-10-0-131-128"), REPO_DEFAULT, {},
        0, f"@on {RUNNER_POOL}", floor=REPO_FLOOR, ceilings=_POOL(50.0))
    run("⛔ …but a three-group `ip-10-0-131` is not in the pool",
        _new_unit("X86.Program", 10.0, machine="ip-10-0-131"), REPO_DEFAULT, {}, 3,
        f"registered for {RUNNER_POOL}", floor=REPO_FLOOR, ceilings=_POOL(50.0))
    run("⛔ …nor is `kip-10-0-1-2` (a full match, not a substring)",
        _new_unit("X86.Program", 10.0, machine="kip-10-0-1-2"), REPO_DEFAULT, {}, 3,
        f"registered for {RUNNER_POOL}", floor=REPO_FLOOR, ceilings=_POOL(50.0))
    run("⭐ …and that refusal names the host the reading came from",
        _new_unit("X86.Program", 10.0, machine="ip-10-0-131-128"), REPO_DEFAULT, {},
        3, "read on ip-10-0-131-128: copy that host", floor=REPO_FLOOR, ceilings={})
    run("⭐ an unregistered NEW unit on an AWS-hosted runner is told to add the POOL line",
        _new_unit("X86.Program", 10.0, machine="ip-10-0-131-128"), REPO_DEFAULT, {},
        3, f"X86.Program "
           f"{max(10.0 * kernel_cost.HEADROOM, float(kernel_cost.FLOOR_MS)):.0f} "
           f"@on {RUNNER_POOL}", floor=REPO_FLOOR, ceilings={})

    # ⛔ AND THE RUN'S OWN MACHINE MUST BE KNOWN. A reading without its box cannot
    # be compared against any ceiling, however well registered.
    run("⛔ a run whose OWN machine is unknown refuses even with a matching ceiling",
        {**_new_unit("X86.Program", 10.0), "machine": None, "box": "no box line"},
        REPO_DEFAULT, {}, 3, "the run's own machine is unknown", floor=REPO_FLOOR,
        ceilings={("X86.Program", "BOXA"): 50.0})
    # ⛔⛔⛔ THE ARM THE REPLACED RULING TURNS ON: THIS GATE NEVER CONVICTS A NEW
    # UNIT. A reading far over a same-machine ceiling REFUSES (rc 3); it must never
    # come back rc 1, because a new module is a decision and not a regression.
    run("⛔⛔ a NEW unit far OVER its same-machine ceiling REFUSES — it NEVER "
        "convicts",
        _new_unit("X86.Program", 500.0), REPO_DEFAULT, {}, 3, "NOT A CONVICTION",
        floor=REPO_FLOOR, ceilings={("X86.Program", "BOXA"): 50.0})
    # ⛔ POINT 4 OF THE RULING: rc 0 on an unregistered new unit is the ONE
    # forbidden outcome, under the budget kind that used to deliver it.
    run("⛔ an unregistered NEW unit never returns rc 0 — not even under the "
        "ABSOLUTE default that used to pass it",
        _new_unit("N", 10.0), ("abs", 1000.0), {}, 3,
        "THIS IS NOT AN OVER-BUDGET FINDING", ceilings={})
    # ⭐ THE FLAG IS STILL RAISED, AND NOW CARRIES THE MACHINE.
    run("a unit NEW in head is flagged BY NAME AND WITH ITS MACHINE",
        _new_unit("N", 10.0), ("abs", 1000.0), {}, 3, "measured on BOXA",
        ceilings={})
    # ⭐ AND THE DOMAIN CONTROL: a unit WITH a history is untouched by all of the
    # above — the arm that proves the change is confined to the case it names.
    run("a unit WITH a history is still judged on its DELTA, not its total",
        _synthetic({"M": 1000.0}, {"M": 1010.0}), REPO_DEFAULT, {}, 0, "ok",
        floor=REPO_FLOOR, ceilings={("M", "BOXA"): 1.0})
    run("a unit GONE from head is flagged",
        {"base_rev": "0"*40, "head_rev": "1"*40, "planted": False, "box": "BOX synthetic",
         "decl_map": {}, "readings": {"base": [{"modules": {"N": 10.0}, "decls": {}, "load1": 1.0}] * 2,
                                      "head": [{"modules": {}, "decls": {}, "load1": 1.0}] * 2}},
        ("abs", 1000.0), {}, 0, "GONE from head")

    # ⭐⭐ THE RELATIVE FORM, DRIVEN IN BOTH DIRECTIONS.  A percentage budget is
    # the half of this file that is supposed to survive a change of machine, and
    # an untested portable claim is the kind this repository keeps paying for.
    run("a RELATIVE budget scales with the base reading (small base ⇒ tight)",
        _synthetic({"M": 100.0}, {"M": 120.0}), None, {"M": ("rel", 10.0)}, 1,
        "OVER BUDGET", floor=1.0)
    run("the same 10% on a ten-times-larger base PASSES the same delta",
        _synthetic({"M": 1000.0}, {"M": 1020.0}), None, {"M": ("rel", 10.0)}, 0,
        "ok", floor=1.0)
    # ⛔ AND THE FLOOR, WHICH IS WHAT STOPS A PERCENTAGE OF A TINY MODULE FROM
    # BEING A ROUNDING ERROR WEARING A GATE'S NAME.
    run("@floor lifts a percentage that is smaller than it",
        _synthetic({"M": 2.4}, {"M": 20.0}), None, {"M": ("rel", 10.0)}, 0,
        "ok", floor=50.0)
    run("@floor does NOT lift a delta above the floor",
        _synthetic({"M": 2.4}, {"M": 80.0}), None, {"M": ("rel", 10.0)}, 1,
        "OVER BUDGET", floor=50.0)
    # ⛔⛔ AND THE BUDGET FILE'S OWN FAILURE MODES, WHICH THE ARMS ABOVE CANNOT
    # REACH.  Everything above hands `verdict` budgets that were already parsed;
    # the parser's refusals are `sys.exit` and can only be observed in a CHILD.
    # A gate whose configuration file is unparseable must REFUSE — an
    # unparseable gate file that read as "no budgets" would report a clean run
    # about a file it could not read.
    probe = tempfile.mkdtemp(prefix="x86lean-budgetprobe-")
    saved = os.path.join(probe, "readings.json")
    json.dump(_synthetic({"M": 100.0}, {"M": 110.0}), open(saved, "w", encoding="utf-8"))
    file_arms = [
        ("control: a well-formed budget file gives a verdict",
         "@floor 5\nM 50\n", 0, "delta gate: CLEAN"),
        ("a RELATIVE budget with no @floor REFUSES",
         "M 10%\n", 2, "no @floor"),
        ("a line whose last field is not a number REFUSES",
         "@floor 5\nM plenty\n", 2, "does not end in a number"),
        ("a one-word line REFUSES rather than being skipped",
         "@floor 5\nM\n", 2, "unparseable budget line"),
        # D778: what `split("#")` and `float` let through, each with its file and line
        ("control: a comment after a budget is a comment", "@floor 5\nM 50  # why\n", 0, "delta gate: CLEAN"),
        ("a '#' inside a number REFUSES, and does not cut it to a smaller one", "@floor 5\nM 5#0\n", 2, "budget.txt:2: "),
        ("a '#' inside a unit REFUSES", "@floor 5\nM 50\nTests.#Coverage 50\n", 2, "budget.txt:3: "),
        ("two numbers on one line REFUSE", "@floor 5\nM 50 99\n", 2, "budget.txt:2: "),
        ("`nan` is no budget: nothing is ever over it", "@floor 5\nM nan\n", 2, "does not end in a number"),
        ("nor is `inf%`", "@floor 5\nM inf%\n", 2, "does not end in a number"),
        ("two spaces or a tab inside a unit make no second unit", "@floor 5\nM @decl f 50\nM\t@decl  f 99\n", 2, "DUPLICATE BUDGET LINE"),
        ("a word that belongs to no unit REFUSES, and is not a unit of its own", "@floor 5\nM 50\nM extra 99\n", 2, "budget.txt:3: "),
    ]
    for name, text, want_rc, want in file_arms:
        bf = os.path.join(probe, "budget.txt")
        open(bf, "w", encoding="utf-8").write(text)
        r = subprocess.run([sys.executable, os.path.abspath(__file__),
                            "--readings", saved],
                           capture_output=True, text=True,
                           env=dict(os.environ, X86LEAN_DELTA_BUDGET=bf))
        out = r.stdout + r.stderr
        ok = r.returncode == want_rc and want in out
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name +
              ("" if ok else f"   (rc={r.returncode}, wanted {want_rc} / {want!r})"))
        if not ok:
            bad.append(name)
            for l in out.splitlines():
                print("      " + l)
    # ⛔ AND A MISSING FILE, WHICH IS THE ONE THAT LOOKS LIKE ABSENCE RATHER THAN
    # FAILURE: 0 budgets read as "nothing to gate" unless the gate refuses.
    r = subprocess.run([sys.executable, os.path.abspath(__file__), "--readings", saved],
                       capture_output=True, text=True,
                       env=dict(os.environ,
                                X86LEAN_DELTA_BUDGET=os.path.join(probe, "absent.txt")))
    ok = r.returncode == 2 and "no budget file" in (r.stdout + r.stderr)
    arms.append("a MISSING budget file REFUSES, it does not read as 'nothing to gate'")
    print(("  ✔ " if ok else "  ⛔ ") + arms[-1] +
          ("" if ok else f"   (rc={r.returncode})"))
    if not ok:
        bad.append(arms[-1])
    shutil.rmtree(probe, ignore_errors=True)

    # ── THE NULL-PAIR SKIP: the subject must EXIST before the instrument runs ──
    # ⛔ These build a real fixture repository. The interesting cases — a
    # `lean-toolchain` bump ALONE, an UNCLASSIFIED path — cannot be constructed
    # in the live tree without committing them, which is why the predicate takes
    # a `cwd`.
    def null_arm(name, files, want, base_files=None):
        d = tempfile.mkdtemp(prefix="x86lean-nullarm-")
        def sh(*a):
            return subprocess.run(a, cwd=d, capture_output=True, text=True)
        def commit(fs, msg):
            for f, c in fs.items():
                fp = os.path.join(d, f)
                if os.path.dirname(fp):
                    os.makedirs(os.path.dirname(fp), exist_ok=True)
                with open(fp, "w", encoding="utf-8") as fh:
                    fh.write(c)
            sh("git", "add", "-A"); sh("git", "commit", "-qm", msg)
            return sh("git", "rev-parse", "HEAD").stdout.strip()
        try:
            sh("git", "init", "-q", ".")
            sh("git", "config", "user.email", "t@t"); sh("git", "config", "user.name", "t")
            b = commit(base_files or {"README.md": "x", "docs/Q.md": "q",
                                      "X86/Basic.lean": "theorem a : True := trivial"}, "base")
            h = commit(files, "head")
            got = "SKIP" if null_pair_reason(b, h, cwd=d) is not None else "MEASURE"
        finally:
            shutil.rmtree(d, ignore_errors=True)
        ok = got == want
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   (got {got}, wanted {want})"))
        if not ok:
            bad.append(name)

    null_arm("⭐ a docs-only range SKIPs — the delta is zero by construction",
             {"docs/Q.md": "changed"}, "SKIP")
    null_arm("⭐ …and so does README + a workflow + a non-profiler gate script",
             {"README.md": "y", ".github/w.yml": "a",
              "scripts/check_citations.py": "p"}, "SKIP")
    # ⛔ THE CONTROL THAT KEEPS SKIP FROM SWALLOWING REAL WORK.
    null_arm("⛔ ONE `.lean` and the range MEASURES",
             {"X86/Basic.lean": "theorem a : True := by trivial"}, "MEASURE")
    null_arm("⛔ …and a `.lean` alongside docs still MEASURES (no partial credit)",
             {"docs/Q.md": "z", "X86/Basic.lean": "theorem a : True := by exact trivial"},
             "MEASURE")
    # ⛔⛔ THE THREE ARMS MY FIRST DESIGN WOULD HAVE FAILED. A bare "no `.lean`"
    # predicate skips every one of these, and each moves EVERY reading in the tree.
    null_arm("⛔⛔ a `lean-toolchain` bump with NO `.lean` MEASURES (PROFILER_PATH)",
             {"lean-toolchain": "leanprover/lean4:v4.33.0"}, "MEASURE")
    null_arm("⛔⛔ a `lake-manifest.json` repin with NO `.lean` MEASURES",
             {"lake-manifest.json": "{}"}, "MEASURE")
    null_arm("⛔⛔ an UNCLASSIFIED path MEASURES — the default is inverted",
             {"lakefile.toml": "name = 'x'"}, "MEASURE")
    null_arm("⛔ …and so does a path nobody has ever argued about",
             {"vendor/thing.c": "int main(){}"}, "MEASURE")
    # ── ROW 390: an executable's root that no profiled unit reads (#292's shape) ──
    _exe = {"README.md": "x", "docs/Q.md": "q", "X86/Basic.lean": "theorem a : True := trivial",
            "Main.lean": "import X86.Basic\ndef main : IO Unit := pure ()\n",
            "lakefile.toml": 'name = "t"\n[[lean_lib]]\nname = "X86"\n[[lean_exe]]\nname = "d"\nroot = "Main"\n'}
    _main2 = {"Main.lean": "import X86.Basic\ndef main : IO Unit := pure ()\n-- a string moved\n"}
    null_arm("⭐ row 390: `Main.lean` alone, an executable's root that nothing imports, SKIPs", _main2, "SKIP", _exe)
    null_arm("⭐ …and so does it beside a document (#292's shape)", {**_main2, "docs/Q.md": "z"}, "SKIP", _exe)
    null_arm("⛔ …beside a library `.lean` the range MEASURES",
             {**_main2, "X86/Basic.lean": "theorem a : True := by trivial"}, "MEASURE", _exe)
    null_arm("⛔ …when a library file IMPORTS it the range MEASURES", _main2, "MEASURE",
             {**_exe, "X86/B.lean": "import Main\n"})
    null_arm("⛔ …when it is no executable's root it MEASURES", _main2, "MEASURE",
             {**_exe, "lakefile.toml": 'name = "t"\n[[lean_lib]]\nname = "X86"\n'})
    null_arm("⛔ …when the lakefile cannot be read it MEASURES (the conservative direction)", _main2, "MEASURE",
             {k: v for k, v in _exe.items() if k != "lakefile.toml"})
    # ⭐ The gate's own scripts are PROFILER_PATHS and are never exempt.
    null_arm("⛔ `scripts/kernel_delta.py` itself MEASURES (it carries the rule)",
             {"scripts/kernel_delta.py": "# touched"}, "MEASURE")

    # ── ROW 85: THE IDENTITY CLASS — measured, and passed on the identity ──
    # ⛔ RED FIRST: before row 85 there was no IDENTITY class, so every arm below that
    # wants IDENTITY read MEASURE (the gate then judged noise on identical trees).
    def ident_arm(name, files, want, base_files=None):
        d = tempfile.mkdtemp(prefix="x86lean-identarm-")
        def sh(*a):
            return subprocess.run(a, cwd=d, capture_output=True, text=True)
        def commit(fs, msg):
            for f, c in fs.items():
                fp = os.path.join(d, f)
                if os.path.dirname(fp):
                    os.makedirs(os.path.dirname(fp), exist_ok=True)
                with open(fp, "w", encoding="utf-8") as fh:
                    fh.write(c)
            sh("git", "add", "-A"); sh("git", "commit", "-qm", msg)
            return sh("git", "rev-parse", "HEAD").stdout.strip()
        try:
            sh("git", "init", "-q", ".")
            sh("git", "config", "user.email", "t@t"); sh("git", "config", "user.name", "t")
            b = commit(base_files or {"README.md": "x", "X86/Basic.lean": "theorem a : True := trivial",
                                      "scripts/kernel_cost.py": "# base"}, "base")
            h = commit(files, "head")
            if null_pair_reason(b, h, cwd=d) is not None:
                got = "SKIP"
            else:
                got = "IDENTITY" if identity_reason(b, h, cwd=d) is not None else "MEASURE"
        finally:
            shutil.rmtree(d, ignore_errors=True)
        ok = got == want
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   (got {got}, wanted {want})"))
        if not ok:
            bad.append(name)

    ident_arm("⭐ a kernel_cost.py-only step (#208's shape) is IDENTITY",
              {"scripts/kernel_cost.py": "# a comment"}, "IDENTITY")
    ident_arm("⭐ …and so is the gate + its budget + a docs path (#207's shape)",
              {"scripts/kernel_delta.py": "# touched", "scripts/kernel_delta_budget.txt": "x",
               "docs/Q.md": "q"}, "IDENTITY")
    ident_arm("⛔ a method path beside ONE `.lean` is judged as usual (MEASURE)",
              {"scripts/kernel_cost.py": "# c", "X86/Basic.lean": "theorem a : True := by trivial"},
              "MEASURE")
    ident_arm("⭐ row 390: a method path beside an executable's root that nothing imports is IDENTITY",
              {**_main2, "scripts/kernel_cost.py": "# c"}, "IDENTITY", {**_exe, "scripts/kernel_cost.py": "# base"})
    ident_arm("⛔ …and when a library imports that root it is judged (MEASURE)",
              {**_main2, "scripts/kernel_cost.py": "# c"}, "MEASURE",
              {**_exe, "scripts/kernel_cost.py": "# base", "X86/B.lean": "import Main\n"})
    ident_arm("⛔ a method path beside a `lean-toolchain` bump is judged (MEASURE)",
              {"scripts/kernel_cost.py": "# c", "lean-toolchain": "leanprover/lean4:v4.33.0"},
              "MEASURE")
    ident_arm("⛔ a method path beside `lakefile.toml` is judged (MEASURE)",
              {"scripts/kernel_cost.py": "# c", "lakefile.toml": "name = 'x'"}, "MEASURE")
    ident_arm("⛔ a method path beside an UNCLASSIFIED path is judged (MEASURE)",
              {"scripts/kernel_cost.py": "# c", "vendor/thing.c": "int main(){}"}, "MEASURE")
    ident_arm("⛔ a docs-only step stays a SKIP (nothing measured), not an IDENTITY",
              {"README.md": "y"}, "SKIP")
    # ── ROW 87 (paper's LOW on #211): A RENAME MUST NOT HIDE A `.lean` ──
    # `git diff --name-only` follows renames, so `X86/Basic.lean -> docs/Basic.md` listed ONLY the new name: with a
    # method edit beside it the range read IDENTITY, and alone it read SKIP (a docs path). Both classifiers now diff
    # with `--no-renames`, so the deleted `.lean` is listed. RED FIRST: both arms read wrong before the fix.
    def rename_arm(name, extra, want):
        d = tempfile.mkdtemp(prefix="x86lean-renamearm-")
        def sh(*a):
            return subprocess.run(a, cwd=d, capture_output=True, text=True)
        try:
            sh("git", "init", "-q", ".")
            sh("git", "config", "user.email", "t@t"); sh("git", "config", "user.name", "t")
            os.makedirs(os.path.join(d, "X86")); os.makedirs(os.path.join(d, "docs")); os.makedirs(os.path.join(d, "scripts"))
            body = "theorem a : True := trivial\n" * 20
            for f, c in {"README.md": "x", "X86/Basic.lean": body, "scripts/kernel_cost.py": "# base"}.items():
                open(os.path.join(d, f), "w", encoding="utf-8").write(c)
            sh("git", "add", "-A"); sh("git", "commit", "-qm", "base")
            b = sh("git", "rev-parse", "HEAD").stdout.strip()
            sh("git", "mv", "X86/Basic.lean", "docs/Basic.md")
            for f, c in extra.items():
                open(os.path.join(d, f), "w", encoding="utf-8").write(c)
            sh("git", "add", "-A"); sh("git", "commit", "-qm", "head")
            h = sh("git", "rev-parse", "HEAD").stdout.strip()
            if null_pair_reason(b, h, cwd=d) is not None:
                got = "SKIP"
            else:
                got = "IDENTITY" if identity_reason(b, h, cwd=d) is not None else "MEASURE"
        finally:
            shutil.rmtree(d, ignore_errors=True)
        ok = got == want
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   (got {got}, wanted {want})"))
        if not ok:
            bad.append(name)

    rename_arm("⛔ a `.lean` RENAMED to a docs path MEASURES (not a SKIP)", {}, "MEASURE")
    rename_arm("⛔ …and beside a kernel_cost.py edit it MEASURES (not an IDENTITY)",
               {"scripts/kernel_cost.py": "# changed"}, "MEASURE")
    # The finish: an UNMEASURABLE (rc 3) or FAILED (rc 1) reading on an identity returns 0,
    # and says what the readings would have read.
    for _rc, _word in ((3, "UNMEASURABLE"), (1, "FAILED")):
        _buf = io.StringIO()
        with contextlib.redirect_stdout(_buf):
            _got = identity_finish(_rc, ["scripts/kernel_cost.py"], "a" * 40, "b" * 40)
        _out = _buf.getvalue()
        name = f"⭐ an identity whose readings read {_word} passes rc 0 and names the reading"
        ok = _got == 0 and f"would have read {_word}" in _out and "LIMIT:" in _out
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name + ("" if ok else f"   (rc {_got})"))
        if not ok:
            bad.append(name)

    # ── THE REGISTRY KEY (D198): (unit, machine), and a duplicate is an ERROR ──
    # ⛔ These drive the PARSER, not the verdict. The defect being repaired lived
    # entirely in the parse: two lines went in and one entry came out, so no
    # verdict arm could ever have seen it.
    def ceil_arm(name, body, want_exit, want_text=None, want=None):
        global CEIL_FILE
        d = tempfile.mkdtemp(prefix="x86lean-ceilkey-")
        f = os.path.join(d, "kernel_ceilings.txt")
        with open(f, "w", encoding="utf-8") as fh:
            fh.write(body)
        saved_cf, CEIL_FILE = CEIL_FILE, f
        buf, got_exit, got = io.StringIO(), None, None
        try:
            with contextlib.redirect_stderr(buf):
                got = read_ceilings()
        except SystemExit as e:
            got_exit = e.code
        finally:
            CEIL_FILE = saved_cf
            shutil.rmtree(d, ignore_errors=True)
        ok = (got_exit == want_exit
              and (want_text is None or want_text in buf.getvalue())
              and (want is None or got == want))
        arms.append(name)
        print(("  ✔ " if ok else "  ⛔ ") + name +
              ("" if ok else f"   (exit={got_exit}, wanted {want_exit}; got={got})"))
        if not ok:
            bad.append(name)

    # ⭐⭐ THE REPAIR ITSELF: two machines, one unit, BOTH SURVIVE THE PARSE.
    ceil_arm("⭐⭐ two machines for ONE unit are BOTH retained by the parser",
             "X86.Program 396 @on yukon.lan\nX86.Program 975 @on runnervmlun5p\n",
             None, want={("X86.Program", "yukon.lan"): 396.0,
                         ("X86.Program", "runnervmlun5p"): 975.0})
    # ⛔⛔ THE DEFECT, AS A REGRESSION ARM. Under the old unit-keyed parse this
    # same input returned ONE entry — the second — with no warning. If this ever
    # returns a single key again, the silent overwrite is back.
    ceil_arm("⛔⛔ …and that is TWO entries, not the one the old parse returned",
             "X86.Program 396 @on yukon.lan\nX86.Program 975 @on runnervmlun5p\n",
             None, want={("X86.Program", "yukon.lan"): 396.0,
                         ("X86.Program", "runnervmlun5p"): 975.0})
    # ⛔ A DUPLICATE KEY IS LOUD. Same unit, same machine, two numbers: nothing
    # can choose between them, so the parser must refuse rather than pick.
    ceil_arm("⛔ a DUPLICATE (unit, machine) REFUSES with exit 2, naming both lines",
             "X86.Program 396 @on yukon.lan\nX86.Program 500 @on yukon.lan\n",
             2, want_text="DUPLICATE CEILING")
    # ⛔ …and machine-less lines have a key too, so they cannot be duplicated either.
    ceil_arm("⛔ two MACHINE-LESS lines for one unit are also a duplicate",
             "X86.Basic 163\nX86.Basic 200\n", 2, want_text="DUPLICATE CEILING")
    # ⭐ THE CONTROL, AND IT IS THE ONE THAT KEEPS THE ERROR HONEST: a machine-less
    # entry and a machine-named one are DIFFERENT keys and must both stand, or
    # every registry written before the column existed becomes an error.
    ceil_arm("⭐ a machine-less entry and a machine-named one COEXIST (not a duplicate)",
             "X86.Program 396\nX86.Program 975 @on yukon.lan\n",
             None, want={("X86.Program", None): 396.0,
                         ("X86.Program", "yukon.lan"): 975.0})
    # D778: a line that no reader understands was dropped here in silence, so its unit read as UNREGISTERED or, for
    # a `@decl`, left the list of gated declarations. Each refuses now, with the file and the line.
    for _what, _line in (("a third word after the number", "X86.Basic 163 extra"), ("a module with no number", "X86.Basic"),
                         ("a '#' inside the module", "X86.#Basic 163"), ("a '#' inside the number", "X86.Basic 1#63"),
                         ("`nan`, which no reading is ever over", "X86.Basic nan"), ("`inf`", "X86.Basic inf"),
                         ("a `@decl` line with no number", "X86.Basic @decl foo"), ("a word for a number", "X86.Basic @decl foo many")):
        ceil_arm(f"⛔ {_what} REFUSES with the file and the line", "# head\nX86.Flags 5\n" + _line + "\n", 2, want_text="kernel_ceilings.txt:3: ")
    ceil_arm("⛔ a module's own ceiling and a `@perRow` one are two numbers for one module", "X86.Basic 163\nX86.Basic @perRow 2\n",
             2, want_text="DUPLICATE CEILING")
    ceil_arm("⭐ CONTROL: a comment after a ceiling is a comment", "X86.Basic 163   # why # and more\n  # a line of its own\n", None,
             want={("X86.Basic", None): 163.0})
    ceil_arm("⭐ CONTROL: a `@perRow` line is read, and is no ceiling in ms here", "X86.Basic @perRow 2.5\n", None, want={})
    # ⭐ CONTROL: the SHIPPED registry parses without an error. An arm that only
    # ever sees fixtures cannot tell a strict parser from a broken one.
    ceil_arm("⭐ CONTROL — the repository's own registry parses clean",
             open(os.path.join(ROOT, "scripts", "kernel_ceilings.txt"),
                  encoding="utf-8").read(), None)

    # ── THE ARGUMENT READER (D173): an ignored flag started a profiling run ────
    def argv_arm(av, want_rc, name, plant=None):
        rc, _ = check_argv(av)
        arms.append(name)
        print(("  ✔ " if rc == want_rc else "  ⛔ ") + name +
              ("" if rc == want_rc else f"   (rc={rc}, wanted {want_rc})"))
        if rc != want_rc:
            bad.append(name)

    argv_arm(["--selftest"], 0, "CONTROL — a known flag is accepted")
    argv_arm(["--repeats", "6"], 0,
             "CONTROL — a value-taking flag's VALUE is not read as a flag "
             "(`--repeats 6`), which is how this guard breaks a correct call")
    argv_arm(["--head", "--selftest"], 0,
             "...and a value that LOOKS like a flag is still consumed as a value")
    argv_arm(["--list-jobs"], 2,
             "RED-FIRST — an unknown flag REFUSES instead of falling through to "
             "the two-worktree profiling run")
    argv_arm(["--repeats"], 2,
             "RED-FIRST — a value-taking flag with NO value refuses rather than "
             "silently using the default")
    argv_arm(["build"], 2,
             "RED-FIRST — a bare positional refuses; this tool takes none, so a "
             "bare word is a mistyped flag or an expanded glob")

    bn, bb = bias_cut_arms()
    arms.extend(bn)
    bad.extend(bb)

    jn, jb = selftest_measure_judgement()
    arms.extend(jn)
    bad.extend(jb)

    on, ob = selftest_measure_scope()
    arms.extend(on)
    bad.extend(ob)

    sn, sb = shard_arms()
    arms.extend(sn)
    bad.extend(sb)

    pn, pb = passes_arms()
    arms.extend(pn)
    bad.extend(pb)

    if bad:
        print(f"delta-gate selftest: FAIL ({len(bad)} of {len(arms)} arms)")
        return 1
    print(f"delta-gate selftest: PASS ({len(arms)} arms — the COMPARISON and the "
          f"BUDGET FILE only, with NO measurement in any of them. That is stated "
          f"rather than implied: a green here says nothing about whether the "
          f"profiler can see a code change. --selftest-measure is that arm.)")
    return 0


# ⭐⭐⭐ THE PLANT.  The helm asked for *"a planted constructor that doubles the
# delta"*, and this is literally that, with one constraint stated rather than
# quietly worked around.
#
# ⛔ A CONSTRUCTOR CANNOT BE PLANTED IN `Op`.  Adding one there leaves
# `opOperands`, `Op.anyLocked` and `Op.mnemonic` non-exhaustive in
# `X86/Syntax.lean` and breaks a further ~30 match sites in five other files —
# the tree would not compile, and a probe whose subject does not build measures
# nothing.
#
# ⭐ `PrefetchHint` IS THE ONE INDUCTIVE THAT CAN CARRY IT.  It is matched in
# exactly one place in the whole repository (`PrefetchHint.mnemonic`, and grep
# says so), so N constructors plus their N arms compile, change no other module,
# and put their entire cost in `X86.Syntax` — the unit whose real margin was two
# milliseconds. The plant is a REAL constructor addition to a REAL inductive,
# which is why it is preferred to a synthetic block of `decide` theorems.
#
# ⭐ ROW 213 (D511): THE PLANT'S MODULE IS NAMED ONCE, HERE. `plant_constructors` edits its file and arm 2 of
# `--selftest-measure` scopes its build and its profile to that same file (`plant_file()`), so the scope is derived
# from the plant and can never name a file the plant did not touch. The file is built from the MODULE with
# `os.path.join`, the separator `kernel_cost.modules()` globs with, so `--only-files` finds it on any platform.
PLANT_MODULE = "X86.Syntax"
# ⭐ ROW 380 (D650): THE PLANT AGES. It is a fixed number of constructors, and the budget it must clear is a share of a base
# that grows, so its margin falls with every module that lands. Over 42 CI runs (2026-12-17 to 12-22) a 512 plant stood at
# 1.02x to 2.02x its budget (median 1.67x), beside bands of up to 0.75x, and five runs could not decide it. Under this
# floor the verdict line says AGEING. It does not red: the plant still convicted, and the cure is a larger `PLANT_WORK`.
PLANT_MARGIN_FLOOR = 3.0


def plant_file():
    """`X86.Syntax` -> `X86/Syntax.lean` (the platform's separator): the one file the plant edits."""
    return os.path.join(*PLANT_MODULE.split(".")) + ".lean"


def plant_constructors(n):
    def go(worktree):
        p = os.path.join(worktree, plant_file())
        s = open(p, encoding="utf-8").read()
        ctors = "".join(f"  | plant{i}\n" for i in range(n))
        arms = "".join(f'  | .plant{i} => "prefetchplant{i}"\n' for i in range(n))
        s2 = s.replace("  | t0\n", "  | t0\n" + ctors, 1)
        s2 = s2.replace('  | .nta => "prefetchnta" | .t0 => "prefetcht0"\n',
                        '  | .nta => "prefetchnta" | .t0 => "prefetcht0"\n' + arms, 1)
        if s2 == s or ctors not in s2 or arms not in s2:
            print("⛔ the plant did not apply — X86/Syntax.lean's `PrefetchHint` no "
                  "longer has the shape this probe edits. A probe that silently "
                  "fails to create its condition reports the gate as sound.")
            sys.exit(2)
        open(p, "w", encoding="utf-8").write(s2)
    return go


# ⭐ ROW 380 (D650): THE SECOND PART OF THE PLANT, whose size is chosen and not guessed. What n constructors cost cannot be read
# on a shared box (1,024 of them read 6,640 ms at load 16 and 30,800 at load 118), and 1,536 do not elaborate at all. This is one
# theorem whose proof is `steps` steps of kernel evaluation, each forced before the next, so its cost is linear: 0.09 ms a step at
# 16,000 and at 32,000. It lands in the plant's file, so it moves the same unit as the constructors do.
PLANT_WORK = 48000


def plant_work(steps):
    def go(worktree):
        p = os.path.join(worktree, plant_file())
        with open(p, "a", encoding="utf-8") as f:
            f.write("\nnamespace X86.PlantWork\n"
                    "def work : Nat → Bool\n  | 0 => true\n  | n + 1 => (n * n + n) % 2 == 0 && work n\n"
                    "set_option maxRecDepth 100000 in\n"
                    f"theorem cost : work {steps} = true := by decide +kernel\n"
                    "end X86.PlantWork\n")
    return go


def plant_both(n, steps):
    def go(worktree):
        plant_constructors(n)(worktree)
        if steps:
            plant_work(steps)(worktree)
    return go


def selftest_measure():
    """⛔ THE TWO ARMS THAT NEED REAL TREES, AND THEY ARE THE POINT.

    Arm 1 is the NEGATIVE control and it is the one that could quietly invalidate
    everything: base and head at the SAME commit. Whatever this gate reports
    there is pure instrument — if it is not CLEAN with a delta near zero, every
    green it has ever printed was a green about the machine.

    Arm 2 is the helm's: planted constructors (`--plant`) and, since D650, a theorem of a fixed amount of kernel work
    (`--plant-work`) in the same file. Their margin over the budget they must clear is printed in the verdict line,
    because that budget grows with the tree and the plant does not (row 380)."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    repeats = int(arg("--repeats", "2"))
    # D474: `--shard of:<module>` measures only the plan's shard holding <module> (the plant lands in X86.Syntax,
    # so CI passes of:X86.Syntax). ⚠️ The identical-trees control then covers THAT shard's modules only: declared.
    # ⭐ ROW 213 (D511): `--shard` scopes ARM 1 only. Arm 2 builds and profiles the plant's file alone (`plant_file()`),
    # because its question is that module's delta and the plant changes no other module; measured over the shard it
    # rebuilt the whole tree twice and took ~150 of the step's 310 minutes (run 48046976290) to read one module.
    shard = arg("--shard")
    if shard and shard.startswith("of:"):
        _pn, _ex = kernel_cost.read_shard_plan()
        shard = f"{kernel_cost.shard_of(shard[3:], _pn, _ex)}/{_pn}"
    if shard:
        kernel_cost.parse_shard(shard)
        print(f"   D474: measuring shard {shard} of the plan only (the identical-trees control covers its modules)")
    default_ms, budgets, floor = read_budgets(arg("--budget", BUDGET_FILE))
    head = arg("--head", "HEAD")
    bad = []

    # ⭐ THE ARMS' RAW READINGS ARE SAVED WHEN ASKED, because a measurement that
    # took eleven minutes should be re-judgeable against a changed budget in
    # seconds. `--readings` replays the VERDICT over them without re-measuring —
    # which is also the only honest way to re-judge, since a second measurement
    # would be a different afternoon.
    save = arg("--save-readings")
    print("── arm 1 (NEGATIVE CONTROL): base and head are the SAME commit")
    d0 = measure(head, head, repeats, shard=shard)
    if save:
        json.dump(d0, open(os.path.join(save, "arm1-identical.json"), "w", encoding="utf-8"))
    rc0, lines0 = verdict(d0, default_ms, budgets, floor, quiet=True,
                          ceilings=read_ceilings())
    us = {s: [units_of(r, d0["decl_map"]) for r in d0["readings"][s]] for s in ("base", "head")}
    # ⛔ ROW 61 (kent's finding on #185, CI run 43594826839): an UNREAD pass is OMITTED from that pass's dict, so a
    # unit's readings are the passes that READ it. This line once took the keys from the FIRST reading of each side
    # and then indexed EVERY reading, which raised KeyError on CI when Tests.AnchorsVexSilF went unread on base pass 4.
    # The same rule as `verdict`: a unit is measured here only with at least two readings on each side; the rest are
    # NAMED, never dropped in silence and never scored 0.0.
    def _side(s, k):
        return [x[k] for x in us[s] if k in x]
    _all = set().union(*[set(x) for x in us["base"] + us["head"]])
    keys = {k for k in _all if len(_side("base", k)) >= 2 and len(_side("head", k)) >= 2}
    _short = sorted(_all - keys)
    if _short:
        print(f"   ⚠️ arm 1 measures {len(keys)} unit(s); {len(_short)} lack two readings on a side "
              f"(unread on enough passes) and are NOT in it: {', '.join(_short)}")
    # ⛔ NAME THE UNIT, DO NOT ONLY SIZE IT. "worst unit delta 350 ms" is a number
    # a reader cannot act on; the unit is what says whether the instrument's noise
    # lands where the gate is tight or where it is loose.
    per_unit = {k: statistics.median(_side("head", k)) -
                   statistics.median(_side("base", k)) for k in keys}
    worst_unit = max(per_unit, key=lambda k: abs(per_unit[k]))
    worst = abs(per_unit[worst_unit])
    # ⛔⛔ WHAT THIS ARM MAY AND MAY NOT REQUIRE, AFTER D141. Identical trees have
    # a true delta of exactly zero, so a FAILED here (rc 1) is the arm's real
    # red: the gate convicted a commit that changed nothing, and every red it
    # has ever printed would be suspect. But rc 3 is NOT a defect in the gate —
    # it is the gate saying this box was too loud at this many repeats to certify
    # even a zero, which is a fact about the AFTERNOON and the arm reports it as
    # one with its price attached. Requiring rc 0 here would make the arm fail
    # whenever the box is busy, and an arm that reds for a reason outside the
    # code is an arm whose reds stop being read.
    ok0 = rc0 != 1
    verdicts = {0: "CLEAN", 1: "FAILED ⛔", 3: "UNMEASURABLE"}
    print(("  ✔ " if ok0 else "  ⛔ ") +
          f"identical trees ⇒ {verdicts.get(rc0, rc0)}; worst unit delta {worst:.1f} ms "
          f"on `{worst_unit}` — that is what this box invents between two copies "
          f"of one commit, and every budget has to clear it")
    if rc0 == 3:
        print("      ⚠️  a refusal on identical trees is a statement about THIS BOX "
              "at --repeats " f"{repeats}, not about the gate. The unit lines below "
              "carry the repeats that would decide it.")
        for l in lines0:
            if "·" in l or "UNMEASURABLE" in l:
                print("      " + l)

    # ⭐⭐⭐ THE NUMBER THIS ARM PRINTED FOR NINE BATCHES AND NOBODY CHECKED (D142).
    # Arm 1 has always said "worst unit delta N ms — that is what this box invents
    # between two copies of one commit, and every budget has to clear it", and
    # then nothing compared N with any budget. On 2026-09-05 N was 2,150 ms on
    # `Tests.Coverage` against a 1,980 ms budget, and the arm passed.
    #
    # ⛔ TWO DIFFERENT THINGS ARE DONE WITH IT, and conflating them is what made
    # the old line inert:
    #
    #  (a) AN ASSERTION, and it is about the CODE rather than the box. Identical
    #      trees have a true delta of exactly zero, so the invented delta must sit
    #      inside the run's OWN band. |delta| > K*se means this run produced a
    #      difference its own noise model cannot explain — a BIAS between the two
    #      sides, which no amount of load can excuse and which would sit inside
    #      every verdict the gate prints. That is box-independent, so it can red.
    #
    #  (b) A SCOPE STATEMENT, printed and not asserted: the budgets this box's
    #      invented delta does NOT clear today. Those are the units whose verdicts
    #      this afternoon are worth exactly as much as the box is quiet, and a
    #      reader of any CLEAN the gate prints should see that list beside it.
    #      Asserting it would red on a busy box, which is the defect D141 took out
    #      of this same arm. [[feedback-a-machine-calibrated-gate-belongs-where-it-is-calibrated]]
    biased, unclear = [], []
    cut = bias_cut(repeats, len(keys))
    detectable = bias_detectable(repeats, cut)
    for k in sorted(keys):
        bs = _side("base", k)
        hs = _side("head", k)
        d, se = per_unit[k], resolution(bs, hs)
        if se not in (float("inf"),) and abs(d) > cut * se:
            biased.append((k, d, cut * se))
        bud = effective(budgets.get(k, default_ms), statistics.median(bs), floor) \
            if (k in budgets or default_ms is not None) else None
        if bud is not None and abs(d) > bud:
            unclear.append((k, d, bud))
    ok_bias = not biased
    # ⛔ NOT A TASTE THRESHOLD. "Is this arm informative?" is answered against the
    # BUDGET FILE — a second source — and not against a number I liked: the arm
    # polices unit u only if the smallest bias it would report there, `cut * se_u`,
    # is SMALLER than the allowance the gate hands that unit. Where it is larger,
    # a bias big enough to flip a verdict would have passed this arm in silence.
    # [[feedback-widening-a-gate-needs-a-second-source]]
    unpoliced = []
    for k in sorted(keys):
        bs = _side("base", k)
        se_k = resolution(bs, _side("head", k))
        bud_k = effective(budgets.get(k, default_ms), statistics.median(bs), floor) \
            if (k in budgets or default_ms is not None) else None
        if bud_k is not None and (se_k == float("inf") or cut * se_k > bud_k):
            unpoliced.append((k, cut * se_k, bud_k))
    blind = len(unpoliced) == len([k for k in keys
                                   if k in budgets or default_ms is not None])
    print(("  ✔ " if ok_bias else "  ⛔ ") +
          f"the invented delta sits inside this run's own band on all "
          f"{len(keys)} units — identical trees produced no difference the run "
          f"cannot explain as its own noise")
    # ⛔ THE ARM MUST SAY WHAT IT COULD HAVE SEEN. Its cut is family-wise over
    # every unit, so it is NOT K_SIGMA, and at small `--repeats` it is enormous.
    # Printing the cut without the power beside it would be the same ungated
    # reassurance the old ±2σ wording was.
    print(f"      ℹ️  cut |d| > {cut:.2f}·se per unit (NOT K_SIGMA={K_SIGMA}): "
          f"family-wise {BIAS_ALPHA:.0%} over {len(keys)} units at --repeats "
          f"{repeats}; this arm catches a real bias of "
          + (f"{detectable:.1f}× one pass's own spread at 90% power"
             if detectable != float("inf") else "NO size at 90% power")
          + ".")
    if unpoliced:
        print(f"      {'⚠️  VOID, NOT A PASS' if blind else '⚠️  PARTIAL'}: on "
              f"{len(unpoliced)} unit(s) the smallest bias this arm would report "
              f"is LARGER than that unit's own allowance, so a bias big enough to "
              f"flip a verdict passes it in silence"
              + (". EVERY budgeted unit is in that state, so the ✔ above is the "
                 "arm saying nothing." if blind else ":"))
        for k, thr, bud in unpoliced[:6]:
            print(f"         · {k}: would report only a bias above "
                  f"±{thr:.1f} ms, against a {bud:.1f} ms allowance")
        if len(unpoliced) > 6:
            print(f"         · … and {len(unpoliced)-6} more")
        print(f"      ⇒ raise --repeats (the cut falls {bias_cut(repeats, len(keys)):.1f} "
              f"→ {bias_cut(max(repeats*2, 4), len(keys)):.1f} at "
              f"--repeats {max(repeats*2, 4)}), or read this arm as unrun.")
    if not ok_bias:
        bad.append("identical-trees BIAS")
        for k, d, band in biased:
            print(f"      ⛔ {k}: invented {d:+.1f} ms against a family-wise cut of "
                  f"±{band:.1f} "
                  f"— a systematic difference between two copies of ONE commit, "
                  f"which rides inside every delta this gate reports")
    if unclear:
        print(f"      ⚠️  SCOPE, not a failure: this box's invented delta exceeds "
              f"{len(unclear)} unit(s) own budget today, so a verdict on those "
              f"units is worth what the box is quiet:")
        for k, d, bud in unclear:
            print(f"         · {k}: invented {d:+.1f} ms against a {bud:.1f} ms budget")
    else:
        # ⛔ THIS ✔ SITS DIRECTLY UNDER THE UNPOLICED LIST AND MUST NOT READ AS
        # CANCELLING IT. They are different quantities: this one says the delta
        # the run OBSERVED is small, the list above says the smallest delta the
        # arm COULD HAVE REPORTED is large. A reassuring line beside a warning is
        # how the warning stops being read.
        # [[feedback-ungated-prose-overclaims]]
        print(f"      ✔ and the invented delta this run OBSERVED clears every "
              f"unit's budget — which is NOT the claim above it: that the arm "
              f"could SEE a bias worth that budget. This line is about what "
              f"happened; that one is about what would have been reported.")
    if not ok0:
        bad.append("identical-trees control")
        for l in lines0:
            print("      " + l)

    print("── arm 2 (THE HELM'S RED-FIRST): a planted constructor must FAIL")
    # ⚠️ SIZED FROM ARM 1, NOT FROM TASTE. The plant has to exceed the budget of
    # the unit it lands in by a margin larger than the instrument's own noise,
    # and arm 1 is where that noise was just measured on these very trees.
    # ⛔ ROW 61: the passes that READ X86.Syntax (an UNREAD pass has no key for it; indexing every pass raised
    # KeyError, the second site of kent's #185 finding, found by the arm built for the first). None read ⇒ arm 2
    # cannot size its plant, and says so: unmeasured (rc 3), never a crash and never a plant sized off 0.0.
    _syn = [u["X86.Syntax"] for u in (units_of(r, d0["decl_map"]) for r in d0["readings"]["base"])
            if "X86.Syntax" in u]
    if not _syn:
        print("   ⛔ arm 2 NOT RUN: no base pass of arm 1 read X86.Syntax (every one UNREAD), so the plant cannot be "
              "sized from this run. Unmeasured, not a verdict.")
        # ⚖️ ROW 217 (D514): THIS rc 3 GETS ITS OWN VERDICT LINE. ci.yml's summary and the published check read the
        # first `delta-gate measured selftest:` line, and this path printed none, so arm 1's NEUTRAL (kent's LOW 1 on
        # f4b5b73, D513 §3) reached the PR as "no verdict line; rc 3". The rc is unchanged.
        print(f"delta-gate measured selftest: UNMEASURED — arm 1 read {PLANT_MODULE} on no base pass (every one "
              f"UNREAD), so arm 2 was not run: its plant cannot be sized from this run. Neither a pass nor a miss "
              f"(D513 §3, D514).")
        return 3
    syn_base = statistics.median(_syn)
    syn_budget = effective(budgets.get("X86.Syntax", default_ms), syn_base, floor)
    # ⛔⛔ THE PLANT SIZE IS CALIBRATED, AND THE FIRST SIZE WAS TOO SMALL TO CREATE
    # THE CONDITION — MEASURED, and the arm FAILED rather than passing quietly.
    # 48 planted constructors moved `X86.Syntax` **+16.0 ms** (0.33 ms each)
    # against a 27.4 ms budget: rc 0 where 1 was wanted. The arm would otherwise
    # have reported the gate sound while planting something the gate is right to
    # ignore ([[feedback-a-probe-must-create-its-condition]]).
    # ⚠️ AND THE FIRST FIGURE I READ FOR IT WAS +6 ms, off two single passes of a
    # four-pass run before the medians existed. The arm's own summary line is the
    # reading; a pass line is not ([[feedback-read-what-the-instrument-measured]]).
    #
    # ⇒ 🔑 A CONSTRUCTOR ON A FRESH INDUCTIVE COSTS A THIRD OF A MILLISECOND; A
    # REAL `Op` CONSTRUCTOR COSTS EIGHT. The difference is not the constructor —
    # it is three total match functions over a ~200-constructor inductive each
    # growing an arm, and a roster row. Measuring that gap is what the first
    # plant bought, and it is why a plant sized to a real constructor would not
    # have cleared the budget either.
    #
    # The plant must clear the BUDGET, not a real constructor: the budget is ~40 ms
    # because that is what this box can resolve.
    #
    # ⭐⭐ AND THE LINEAR ESTIMATE BEHIND 512 WAS WRONG BY 4.3x, WHICH IS EXACTLY
    # WHY THE ARM PRINTS ITS MEASURED DELTA. At 0.33 ms a constructor the
    # prediction was ~170 ms; measured, 512 constructors cost **+723.0 ms** —
    # 1.41 ms each. 10.7x the constructors bought 45x the cost, so the match
    # compiler is SUPER-LINEAR in the arm count and a plant sized by extrapolation
    # is a plant sized by a model nobody checked. The over-shoot (18x the budget)
    # is the right direction for a probe and it is stated rather than trimmed.
    # ⛔ ROW 380 (D650): 18x WAS TRUE OF THAT TREE. By 2026-12-22 the same 512 stood at a median of 1.67x (see
    # PLANT_MARGIN_FLOOR). The constructors stay 512, and `plant_work` stands beside them: about 4.5 s where the budget is 0.9.
    n, steps = int(arg("--plant", "512")), int(arg("--plant-work", str(PLANT_WORK)))
    # ⭐ ROW 213 (D511): SCOPED TO THE PLANT'S FILE, NOT THE SHARD. `only` narrows the BUILD as well as the profile
    # (`kernel_cost.only_scope` hands `lake build` the listed modules, which builds what they import), so each tree
    # builds X86.Syntax's import closure, not the whole tree. What is traded, declared: arm 2 no longer reads the
    # shard's other modules beside its plant. It never needed them: the plant changes no other module (the comment
    # above `plant_constructors`), FAILED outranks UNMEASURABLE in `verdict` whatever else is in scope, and the
    # per-unit band (K·se) does not depend on how many units are read. Arm 1 is unchanged: two separately built trees
    # over the shard, so the control still mirrors the gate's own two-tree measurement.
    scope = [plant_file()]
    print(f"   D511: arm 2 builds and profiles {', '.join(scope)} and its imports only (the plant's module)")
    d1 = measure(head, head, repeats, plant=plant_both(n, steps), only=scope)
    if save:
        json.dump(d1, open(os.path.join(save, "arm2-planted.json"), "w", encoding="utf-8"))
    rc1, lines1 = verdict(d1, default_ms, budgets, floor, quiet=True,
                          ceilings=read_ceilings(), scoped=True)
    us1 = {s: [units_of(r, d1["decl_map"]) for r in d1["readings"][s]] for s in ("base", "head")}
    # ⛔ ROW 61, the third site: the passes that READ X86.Syntax on each side; a side with none ⇒ the delta is not a
    # number (NaN, printed as such), never a crash and never a median of zeros.
    _h1 = [x["X86.Syntax"] for x in us1["head"] if "X86.Syntax" in x]
    _b1 = [x["X86.Syntax"] for x in us1["base"] if "X86.Syntax" in x]
    dsyn = (statistics.median(_h1) - statistics.median(_b1)) if (_h1 and _b1) else float("nan")
    ok1 = rc1 == 1 and "OVER BUDGET" in "\n".join(lines1)
    # ⚖️ ROW 380 (D650): THE BUDGET PRINTED IS THE ONE THE VERDICT USED, off arm 2's own base. The line quoted arm 1's
    # (885.4 where `verdict` applied 980.8, CI run 50931476829): two trees, two bases, one line.
    _bud1 = (effective(budgets[PLANT_MODULE] if PLANT_MODULE in budgets else default_ms, statistics.median(_b1), floor)
             if _b1 and (PLANT_MODULE in budgets or default_ms is not None) else None)
    _margin = dsyn / _bud1 if _bud1 else float("nan")
    print(("  ✔ " if ok1 else "  ⛔ ") +
          f"{n} planted constructors ⇒ rc {rc1} (wanted 1), with {steps} steps of kernel work beside them; X86.Syntax delta "
          f"{dsyn:+.1f} ms against a {_bud1 if _bud1 is not None else syn_budget:.1f} ms budget and a {worst:.1f} ms "
          f"control spread")
    # ⚖️ D511 §3 (kent's LOW 3 on #250, older than D511): ARM 2 UNDECIDED IS UNMEASURED, NOT A MISS. rc 3 here means no
    # unit was convicted and the plant's band straddles its budget: this run could not tell whether the gate sees the
    # plant, which is D224's arm-1 case one arm later. It printed "FAIL ... a REAL miss" until D511, and D511 §2's own
    # box run read rc 3. A real miss is rc 0 (the plant judged under budget beyond the noise) or any other rc.
    # ⚖️ D511 §4 (kent's MED on 487010f): NEUTRAL NEEDS THE STRADDLE ITSELF, read off the plant's own unit, never off the
    # rc. verdict's rc 3 also comes from a REFUSAL (a pass that left a unit UNREAD, a side short of two readings: "a
    # defect to find"), and §3's first form turned a run that never read the planted module into a green NEUTRAL that
    # 94ee90c had FAILed. Undecided means: no pass of either side left the plant's module unread, each side read it at
    # least twice, and the one-unit rule (`judge_delta`, D154) calls it UNMEASURABLE against the budget `verdict` applies.
    # ⚖️ ROW 215 (kent's NOTE on f4b5b73): an arm 2 that left its plant's module UNREAD on ANY pass is a REFUSAL, and
    # it is WORDED as one. It FAILs (rc 1, as D511 §4 rules), but the run never read the plant it planted, so it is not
    # "a REAL miss": it printed that for one unread head pass of four while `verdict` called the unit UNMEASURABLE.
    _ur1 = {s_: sum(1 for r in d1["readings"][s_] if PLANT_MODULE in (r.get("unread") or [])) for s_ in ("base", "head")}
    _unread1 = any(_ur1.values())
    _urt = " and ".join(f"{_ur1[s_]} of {len(d1['readings'][s_])} {s_}" for s_ in ("base", "head") if _ur1[s_])
    _j1 = (judge_delta(_b1, _h1, _bud1)
           if (_bud1 is not None and len(_b1) >= 2 and len(_h1) >= 2 and not _unread1) else None)
    arm2_undecided = rc1 == 3 and _j1 is not None and _j1["verdict"] == "UNMEASURABLE"
    if not ok1 and not arm2_undecided:
        bad.append("planted-constructor arm")
    if not ok1:
        if arm2_undecided:
            _jt = (f"{PLANT_MODULE} read {_j1['d']:+.1f} ms, band ±{_j1['band']:.1f}, against a {_j1['budget']:.1f} ms "
                   f"budget: the band straddles it" if _j1 else f"{PLANT_MODULE} was not judged")
            print(f"      ⚠️  UNMEASURABLE on arm 2 at --repeats {repeats}: {_jt}, so this run neither saw nor missed "
                  f"the plant. A statement about the box, not the gate (D511 §3-§4).")
        elif _unread1:
            print(f"      ⛔ REFUSED on arm 2: {PLANT_MODULE} was UNREAD on {_urt} passes, so this run did not read the "
                  f"plant it planted. A defect to find (D511 §4, row 215), not a measured miss.")
        for l in lines1:
            print("      " + l)

    # ⚖️ D224, RULED (desk KN, part 3): AN ARM-1 RED MEANS THIS RUN'S MEASUREMENT IS
    # UNTRUSTED, AND IT IS REPORTED AS UNMEASURED — never as the same red as a real
    # miss. Identical trees have a true delta of exactly zero, so when arm 1 rejects
    # them the box has invented something, and arm 2 was measured on that same box:
    # its ✔ or ⛔ is printed, and neither is believed. At the family-wise 5% cut an
    # arm-1 red is EXPECTED about once in twenty conclusive runs (5f036f0 was one), so
    # painting it with FAIL's colour would teach every reader to ignore FAIL.
    # rc 3 is this file's existing word for "the run could not measure" (UNMEASURABLE).
    arm1_bad = [b for b in bad if b.startswith("identical-trees")]
    if arm1_bad:
        print(f"delta-gate measured selftest: UNMEASURED — arm 1 rejected identical trees "
              f"({', '.join(arm1_bad)}), so nothing this run measured is trusted; arm 2 "
              f"{'also failed' if 'planted-constructor arm' in bad else 'could not decide its plant' if arm2_undecided else 'caught its plant'}"
              f" on the same box and is not read either. Not a miss: at a family-wise 5% "
              f"cut this is expected about once in twenty conclusive runs (D224).")
        return 3
    if bad and _unread1 and "planted-constructor arm" in bad:
        print(f"delta-gate measured selftest: FAIL ({len(bad)} of 2 arms) — arm 1 was clean, and arm 2 REFUSED its own "
              f"reading: {PLANT_MODULE} was UNREAD on {_urt} passes, so the run never read its plant. A defect to find "
              f"(D511 §4, row 215), neither a measured miss nor UNMEASURED.")
        return 1
    if bad:
        print(f"delta-gate measured selftest: FAIL ({len(bad)} of 2 arms) — arm 1 was "
              f"clean, so this is a REAL miss")
        return 1
    if arm2_undecided:
        print(f"delta-gate measured selftest: UNMEASURED — arm 1 was clean, and arm 2 could not decide its plant "
              f"(UNMEASURABLE at --repeats {repeats}: the band straddles the budget; the plant of {n} and {steps} stood at "
              f"{_margin:.1f}x its budget). Neither a pass nor a miss (D511 §3).")
        return 3
    _age = (f"; ⚠️ THE PLANT IS AGEING, under {PLANT_MARGIN_FLOOR:.1f}x: raise PLANT_WORK (row 380)"
            if _margin < PLANT_MARGIN_FLOOR else "")
    print(f"delta-gate measured selftest: PASS (2 arms — the identical-trees control and the planted constructor; "
          f"the plant of {n} and {steps} stood at {_margin:.1f}x its budget{_age})")
    return 0


# ⛔⛔ THE SAME UNKNOWN-FLAG DEFECT AS `ci_local.py`, AND HERE THE DEFAULT PATH IS
# A TWO-TREE PROFILING RUN (D173). `arg()` ignores what it does not know, so
# `kernel_delta.py --help` fell straight through to the merge gate and began
# profiling two worktrees — minutes to an hour — in answer to a request for the
# usage text. `--help` is the first thing a relit head types.
# ⛔ THE VALUE-TAKING FLAGS MUST BE LISTED, or their VALUE is read as an unknown
# flag and a correct invocation refuses. Both halves are driven in --selftest.
# [[feedback-a-gate-that-refuses-must-say-what-it-saw]]
KNOWN_FLAGS = {"--selftest", "--selftest-measure", "--budget", "--readings",
               "--head", "--base", "--repeats", "--out", "--save-readings", "--passes",
               "--plant", "--plant-work", "--help", "-h", "--refusal-by-record",
               "--shard", "--sharded-verdict", "--shard-plan", "--estimate"}
VALUED_FLAGS = {"--budget", "--readings", "--head", "--base", "--repeats",
                "--out", "--save-readings", "--passes", "--plant",
                "--shard", "--sharded-verdict", "--shard-plan", "--estimate"}


def check_argv(argv=None):
    """(rc, message) — 0 and None when every argument is recognised."""
    av = sys.argv[1:] if argv is None else argv
    bad, dangling, skip = [], None, False
    for a in av:
        if skip:
            skip = False
            continue
        if a in VALUED_FLAGS:
            skip = True
            dangling = a          # cleared by the next argument, if there is one
            continue
        dangling = None
        if a in KNOWN_FLAGS:
            continue
        bad.append(a)
    if skip:
        # ⛔ FOUND BY THIS GUARD'S OWN RED-FIRST ARM, which is why it is here:
        # `--repeats` with nothing after it passed the first form of this check,
        # and `arg()` then returned the DEFAULT. A flag whose value went missing
        # is the same silent-default defect one level in.
        return 2, (f"⛔ {dangling!r} takes a value and none follows it. "
                   f"`arg()` would have returned this flag's DEFAULT, so the run "
                   f"would have used a setting you did not ask for and said "
                   f"nothing.")
    if bad:
        return 2, (f"⛔ unrecognised argument(s): "
                   f"{', '.join(repr(b) for b in bad)}.\n"
                   f"   This gate's DEFAULT path profiles two worktrees, so an "
                   f"ignored flag would have started a run of minutes, not "
                   f"answered you. Known: {', '.join(sorted(KNOWN_FLAGS))}.")
    return 0, None


def main():
    rc, msg = check_argv()
    if rc:
        print(msg)
        return rc
    if "--help" in sys.argv or "-h" in sys.argv:
        print(__doc__)
        return 0
    if "--selftest" in sys.argv:
        return selftest()
    if "--selftest-measure" in sys.argv:
        return selftest_measure()
    default_ms, budgets, floor = read_budgets(arg("--budget", BUDGET_FILE))
    if arg("--passes") and any(arg(f) for f in ("--shard-plan", "--sharded-verdict", "--readings")):
        print("⛔ --passes keeps the passes this command takes, and this command takes none. Refused.")
        return 2
    if arg("--shard-plan"):
        # D474: `--shard-plan <readings.json> --shard <N>` prints the balanced plan's lines; nothing is written.
        _n = int(arg("--shard", "3").split("/")[-1])
        _est = read_estimates(arg("--estimate")) if arg("--estimate") else {}
        plan, load, w = shard_plan(arg("--shard-plan"), _n, _est)
        print(f"@shards {_n}")
        for m in sorted(plan, key=lambda x: (plan[x], -w[x], x)):
            print(f"{m} {plan[m]}")
        print(f"# estimated wall of one base pass plus one head pass, from {os.path.basename(arg('--shard-plan'))}: "
              + " · ".join(f"shard {k + 1} {x:.0f} s" for k, x in enumerate(load))
              + f" (unsharded {sum(load):.0f} s)")
        print("# ESTIMATED, not read (D502 §3" + (f", from {os.path.basename(arg('--estimate'))}" if arg("--estimate") else "") + "): "
              + (', '.join(f'{m} {w[m]:.0f} s' for m in sorted(_est, key=lambda x: -w[x])) if _est else 'none'))
        return 0
    if arg("--sharded-verdict"):
        return sharded_verdict(arg("--sharded-verdict"), default_ms, budgets, floor)
    saved = arg("--readings")
    if saved:
        data = json.load(open(saved, encoding="utf-8"))
        rc, _ = verdict(data, default_ms, budgets, floor, ceilings=read_ceilings())
        absolute_readings(data)
        return rc
    head = arg("--head", "HEAD")
    base = arg("--base") or resolve_base(head)
    # ⚖️ THE SUBJECT CHECK COMES BEFORE THE MEASUREMENT, not after it. Placed
    # here rather than inside `verdict` on purpose: the point is to NOT SPEND the
    # profile, and a skip decided after `measure()` would have already paid for
    # the thing it is declining to trust.
    _skip = null_pair_reason(base, git("rev-parse", head))
    if _skip is not None:
        # ⛔ THE RECEIPT NAMES WHAT IT SKIPPED AND WHY, PATH BY PATH (one printer since D474, which the
        # sharded verdict calls too). [[feedback-a-tool-has-no-concept-of-not-applicable]]
        _print_null_pair(base, git("rev-parse", head), _skip)
        return 0
    shard = arg("--shard")
    if shard:
        # D474: a shard MEASURES and SAVES; the `kernel-delta` job judges the merged readings.
        try:
            kernel_cost.parse_shard(shard)
        except ValueError as e:
            print(f"⛔ {e}")
            return 2
        if not arg("--out"):
            print("⛔ --shard measures and judges nothing, so its readings are useful only saved: pass --out.")
            return 2
        print(f"── measuring SHARD {shard} of the delta {base[:9]} → {git('rev-parse', head)[:9]} "
              f"(no verdict here: the kernel-delta job judges all shards together)")
        data = measure(base, head, int(arg("--repeats", "3")), shard=shard, passes=arg("--passes"))
        json.dump(data, open(arg("--out"), "w", encoding="utf-8"))
        units = sorted(set().union(*[set(r["modules"]) for r in data["readings"]["head"]]))
        print(f"readings → {arg('--out')}: shard {shard}, {len(units)} module(s), "
              f"{len(data['readings']['base'])}+{len(data['readings']['head'])} passes. NOT a verdict.")
        return 0
    print(f"── measuring the delta {base[:9]} → {git('rev-parse', head)[:9]}")
    data = measure(base, head, int(arg("--repeats", "3")), passes=arg("--passes"))
    out = arg("--out")
    if out:
        json.dump(data, open(out, "w", encoding="utf-8"))
        print(f"readings → {out}")
    rc, lines = verdict(data, default_ms, budgets, floor, ceilings=read_ceilings())
    absolute_readings(data)
    _ident = identity_reason(base, git("rev-parse", head))
    if _ident is not None:
        # ⛔ BEFORE the D381 record: an identity is not a refusal, so it is not counted as one.
        return identity_finish(rc, _ident, base, git("rev-parse", head))
    # ⚖️ D381 (the helm's (C) ruling, 2026-11-01): ON A MASTER PUSH RUN ONLY (ci.yml passes the flag there and
    # nowhere else), an exit 3 is decided by the RECORD — a ledger row or a PR run at the merged head — and an
    # exit 1 is never touched. `refusal_record.apply` prints the KERNEL-DELTA-REFUSED row every time, so the
    # refusal is counted even when it reads green, and keeps two consecutive refusals of one unit RED.
    if "--refusal-by-record" in sys.argv:
        import refusal_record
        rc = refusal_record.apply(rc, lines, base, git("rev-parse", head))
    return rc


# ⛔ GUARDED 2026-09-05 (D148) SO THIS GATE CAN BE IMPORTED RATHER THAN COPIED.
# `deterministic_cost.py` needs the SAME resolution rule this gate applies, and
# the repository already carries one copy of the band arithmetic beside the
# original (`delta_band_calibration.v_band`). A third copy would have been born
# in agreement and diverged on the next ordinary edit
# ([[feedback-a-duplicate-born-in-agreement]]). Run as a script this is
# unchanged: `python3 scripts/kernel_delta.py ...` still enters `main()`.
if __name__ == "__main__":
    sys.exit(main())
