#!/usr/bin/env python3
"""delta_accept.py — a k-decision step's per-batch reds, accepted UNIT BY UNIT at the window (D632).

THE PROBLEM
`kernel-delta` (ms) and `ku-delta` (Δku, arm A′) judge ONE step against ONE batch's allowance per unit.
A landing that carries k decisions is red there by construction (D473 F1), and the repository's own
rule for it is the WINDOW: a k-batch window is entitled to the sum of its batches' allowances, spelled
flat and charged its measured bias, k / 1.185 x the per-batch allowance (D475, `kernel_drift.py`).
The drift ledger's row for such a landing is written by that rule (`--record --window-landing`).
Until D632 the two CI jobs stayed red on every such landing and it merged anyway, because neither job
is a required check. The helm ended that on 2026-12-19: no merge over a red job by word; the accepted
cost goes INTO the files the gates read, one line per unit, saying what added the work and why.

THE FILE — `scripts/delta_accept.txt`, one line per (unit, arm, base):

    <arm> <base> <decisions> <unit> -- <why>

  arm        `ms` (the kernel-delta job) or `ku` (the ku-delta job)
  base       9 to 40 hex digits: the line applies ONLY to a run whose base starts with them
  decisions  comma-separated decision ids (`D` and three or more digits)
  unit       the gate's unit name, spaces allowed (`Tests.Coverage @decl memDestSweep`)
  why        what added the work and why it is accepted, in words; never empty

WHAT A LINE DOES, AND EVERY WAY IT DOES NOTHING
  - It licenses ITS unit, in ITS arm, at ITS base, up to the WINDOW: k / 1.185 x the unit's
    per-batch allowance in this run (the same scaling `kernel_drift.scale_budgets` uses). The cap
    is never a number in the file.
  - k is DERIVED exactly as the ledger derives it (`kernel_drift.window_batches`): the distinct
    decision ids (`kernel_drift.decision_of`) of the non-merge commits in base..head that change a `.lean` file.
    An unlabelled `.lean` commit, or k < 2, and no line applies.
  - Its decisions must all be in that window, and must include EVERY decision whose commits changed
    the unit's own source file (more may be named: a unit also pays for what it imports).
  - A unit over its window stays red. A red unit with no line stays red. A line at another base is
    inert (it is listed, never applied), so a line does nothing after its step has landed.
  - ku: a line for a unit that is NOT red per-batch is itself a finding (Δku is exact, D187, so an
    unneeded line can only be a mistake or a line written ahead of the growth).
    ms: the same case is PRINTED and not red, because an ms over near its budget can read either side
    of it between two runs of the same trees (the master-push run reads the PR's trees again).
  - A NEW unit cannot be accepted here: it is judged against its registered ceiling (D192, D252).
  - A refusal (rc 2) is never accepted. A PLANTED reading is never accepted.

⛔ WHAT THIS IS NOT. It moves no reading and no ledger allowance: rows are written by `kernel_drift
--record` from `kernel_delta_budget.txt`, which this file never reads. `kernel_delta.py` and its
budget file are untouched, so no reading digest moves (D372). It decides one CI job's exit code at
one base. The per-batch verdict is printed first and unchanged.

USAGE
  delta_accept.py --arm ms --sharded-verdict DIR --job-rc N   the kernel-delta job, after kernel_delta.py
  delta_accept.py --check                                       the file parses
  delta_accept.py --check-window [--base REV] [--head REV]      a branch's `.lean` commits can be counted (D662)
  delta_accept.py --selftest
  (ku: `ku_delta.py` calls `apply_ku` in-process after its own verdict.)
rc: the job's own rc unless every red unit is accepted, then 0; 2 when the file itself is malformed.
"""
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

import glob
import json
import os
import re
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import kernel_delta as kd     # noqa: E402  budgets, verdict, shard merge
import kernel_drift as kdr    # noqa: E402  the window rule: window_batches, FLAT_BIAS, allowances_for
import scratch                # noqa: E402  temp dirs removed at exit

ACCEPT_FILE = os.environ.get("X86LEAN_DELTA_ACCEPT", os.path.join(HERE, "delta_accept.txt"))
ARMS = ("ms", "ku")
# The why may parse EMPTY here on purpose: `parse` refuses it in words, so that check is the one gate and is
# reachable (an empty why the pattern itself could not match would make that check dead, and a mutant said so).
_LINE = re.compile(r"^(ms|ku)\s+([0-9a-f]{9,40})\s+(D\d{3,}(?:,D\d{3,})*)\s+(.+?)\s+--(?:\s+(.*))?$")


class Malformed(Exception):
    pass


def parse(text, where="delta_accept.txt"):
    """[(lineno, arm, base, [decisions], unit, why)] — refuses (Malformed) on any line it cannot read whole."""
    out, seen = [], {}
    for n, raw in enumerate(text.splitlines(), 1):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        m = _LINE.match(s)
        if not m:
            raise Malformed(f"{where}:{n}: not `<ms|ku> <base hex 9-40> <D-ids,comma> <unit> -- <why>`: {s!r}")
        arm, base, ds, unit, why = m.groups()
        why = why or ""
        if not why.strip():
            raise Malformed(f"{where}:{n}: the why is empty. A line says what added the work and why it is accepted.")
        ids = ds.split(",")
        if len(set(ids)) != len(ids):
            raise Malformed(f"{where}:{n}: a decision is named twice: {ds}")
        key = (arm, base, unit)
        if key in seen:
            raise Malformed(f"{where}:{n}: ({arm}, {base}, {unit}) is already accepted at line {seen[key]}")
        seen[key] = n
        out.append((n, arm, base, ids, unit, why.strip()))
    return out


def read(path=None):
    path = path or ACCEPT_FILE
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as fh:
        return parse(fh.read(), os.path.relpath(path, ROOT))


def at_base(lines, arm, brev):
    return [ln for ln in lines if ln[1] == arm and brev.startswith(ln[2])]


def unit_file(unit):
    """The `.lean` source of a unit: `X86.Semantics` and `Tests.Coverage @decl x` -> their module's file."""
    return unit.split(" ")[0].replace(".", "/") + ".lean"


def file_decisions(base, head, path, repo=ROOT):
    """The decision ids of the non-merge commits in base..head that change `path`, as `window_batches` reads them."""
    out = kd.git("log", "--no-merges", "--format=%s", f"{base}..{head}", "--", path, cwd=repo)
    ids = set()
    for subj in out.splitlines():
        d = kdr.decision_of(subj)
        if d:
            ids.add(d)
    return ids


def window(brev, hrev, lines, repo=ROOT):
    """(k, c, problems): the window every line at this base is judged by, and why any line cannot be."""
    ids, n, unlabelled = kdr.window_batches(brev, hrev, repo=repo)
    probs = []
    if unlabelled:
        probs.append(f"k is UNDERIVABLE: {len(unlabelled)} of {n} `.lean` commit(s) in base..head carry no "
                     f"decision id ({', '.join(s[:9] for s in unlabelled[:5])})")
    k = len(ids)
    if k < 2:
        probs.append(f"a window of k = {k} decision(s) is one batch; the per-batch verdict is the rule")
    wset = set(ids)
    for (n_, arm, base, ds, unit, why) in lines:
        extra = sorted(set(ds) - wset)
        if extra:
            probs.append(f"line {n_} ({unit}, {arm}) names {', '.join(extra)}, not a decision of this window")
        own = file_decisions(brev, hrev, unit_file(unit), repo=repo)
        missing = sorted(own - set(ds))
        if missing:
            probs.append(f"line {n_} ({unit}, {arm}) omits {', '.join(missing)}, which changed {unit_file(unit)} "
                         f"in this window")
    return k, k / kdr.FLAT_BIAS, probs


def check_window(base, head, repo=ROOT):
    """(rc, printed lines): can this branch's decisions be counted, if a unit of it ever needs a line here (D662)?

    Red when an unnumbered `.lean` commit stands beside any other: then k is underivable, no line applies, and
    `kernel_drift.py --record` refuses a window row AFTER the hours of its K. ONE unnumbered commit alone is one batch, and the
    per-batch rule judges it. Two of them are red although neither has a number: nothing says that they are one batch
    (reader-gemini on 0f69e9b2, MED-2). A `Revert "..."` counts as unnumbered, as the ledger counts it. NOT SEEN, as the ledger
    does not see it: a `.lean` edit made in a merge commit. A branch stacked on another asks with --base at that one. Run by preflight.sh and NOT by CI: the cure rewrites the branch's history, which is
    free before a pull request and costs its reader a second read afterwards."""
    ids, n, bare = kdr.window_batches(base, head, repo=repo)
    L = [f"{n} `.lean` commit(s) in {base[:9]}..{head[:9]}: {len(ids)} decision(s), {len(bare)} commit(s) without a number"]
    if not bare or n == 1:
        return 0, L
    for s in bare:
        L.append(f"   ⛔ {s[:9]} {kd.git('log', '-1', '--format=%s', s, cwd=repo)[:110]}")
    L.append("   Begin each of these subjects with its decision's number (`D662 (row 398): ...`), before anybody reads the branch.")
    return 1, L


# ─────────────────────────────────────────────────────────────────────────────
# ku — in-process, after ku_delta's own verdict
# ─────────────────────────────────────────────────────────────────────────────
def ku_allowances(data):
    """{module: (base ku, Δku, per-batch allowance)} for the modules the base has, by ku_delta's own rule."""
    import ku_delta
    default, per, _ = kd.read_budgets(kd.BUDGET_FILE)
    floor = ku_delta.read_registry_full()[0]
    new = set(data.get("new_modules") or [])
    out = {}
    for m, base in data["base_ku"].items():
        if m in new:
            continue
        budget = per.get(m, default)
        if budget is None:
            continue
        out[m] = (base, data["head_ku"][m] - base, kd.effective(budget, base, floor))
    return out


def apply_ku(data, arm, rc, findings, brev, hrev, path=None, repo=ROOT):
    """(final rc, printed lines). `rc`/`findings` are ku_delta.verdict's per-batch result, printed by the caller."""
    import ku_delta
    L = []
    try:
        lines = read(path)
    except Malformed as e:
        return 2, [f"⛔ delta-accept (ku) REFUSES: {e}"]
    here = at_base(lines, "ku", brev)
    L.append(f"── delta-accept (ku) · base {brev[:9]} · {len(here)} line(s) at this base, "
             f"{len([x for x in lines if x[1] == 'ku']) - len(here)} inert at other bases")
    if not here:
        L.append("   no line at this base: the per-batch verdict stands")
        return rc, L
    if rc == 2:
        L.append("   the per-batch verdict REFUSED (rc 2); a refusal is never accepted")
        return rc, L
    alw = ku_allowances(data)
    red = {m for m, (_, d, a) in alw.items() if d > a}
    bad = []
    for (n_, _, _, _, unit, _) in here:
        if unit not in alw:
            bad.append(f"line {n_}: {unit} is not a module of the base tree with a budget (a NEW module is judged "
                       f"against its @ku registration, never accepted here)")
        elif unit not in red:
            b, d, a = alw[unit]
            bad.append(f"line {n_}: {unit} is NOT red per-batch (Δku {d:+,} against {a:,.0f}); a line for a unit "
                       f"that needs none is a finding (Δku is exact, so it cannot flip between runs)")
    k, c, probs = window(brev, hrev, here, repo=repo)
    if probs or bad:
        for p in probs + bad:
            L.append(f"   ⛔ {p}")
        L.append(f"   ⛔ nothing accepted: {len(probs) + len(bad)} problem(s) above")
        return (1 if bad and rc == 0 else rc), L
    scale = {unit: c for (_, _, _, _, unit, _) in here}
    rc_w, f_w = ku_delta.verdict(data, arm, quiet=True, scale=scale)
    L.append(f"   k = {k} decisions, the window is k / {kdr.FLAT_BIAS} = {c:.2f} x each accepted unit's per-batch "
             f"allowance (D475)")
    for (n_, _, _, ds, unit, why) in here:
        b, d, a = alw[unit]
        L.append(f"   {unit}: Δku {d:+,} · per-batch {a:,.1f} ({d / a:.2f}x) · window {a * c:,.1f} · share "
                 f"{d / (a * c):.3f} · line {n_}: {why}")
    if rc_w == 0:
        L.append(f"ku-delta ACCEPTED at the window: every red unit carries a line at this base and is inside its "
                 f"window (rc {rc} → 0)")
        return 0, L
    for f in f_w:
        L.append(f"   ⛔ still red at the window: {f}")
    return rc, L


# ─────────────────────────────────────────────────────────────────────────────
# ms — a step of its own, after kernel_delta.py --sharded-verdict
# ─────────────────────────────────────────────────────────────────────────────
def medians(data):
    sides = {s: [kd.units_of(r, data.get("decl_map", {})) for r in data["readings"][s]] for s in ("base", "head")}
    return {s: {u: statistics.median([x[u] for x in sides[s] if u in x]) for u in set().union(*sides[s])}
            for s in ("base", "head")}


def apply_ms(data, job_rc, brev, hrev, path=None, repo=ROOT, budget_file=None, ceilings=None):
    """(final rc, printed lines) over merged ms readings. The per-batch rc is RE-DERIVED here and must equal
    the job's: a stored rc is a claim (`kernel_drift.recompute_verdicts`)."""
    L = []
    try:
        lines = read(path)
    except Malformed as e:
        return 2, [f"⛔ delta-accept (ms) REFUSES: {e}"]
    here = at_base(lines, "ms", brev)
    L.append(f"── delta-accept (ms) · base {brev[:9]} · {len(here)} line(s) at this base, "
             f"{len([x for x in lines if x[1] == 'ms']) - len(here)} inert at other bases")
    if not here:
        L.append("   no line at this base: the per-batch verdict stands")
        return job_rc, L
    if job_rc not in (1, 3):
        L.append(f"   the job's per-batch rc is {job_rc}; only an over (1) or an undecided unit (3) is accepted here"
                 + ("" if job_rc != 0 else "; the lines at this base were not needed in this run (printed, not red)"))
        return job_rc, L
    if data is None:
        L.append("   ⛔ no merged reading to judge; nothing accepted")
        return job_rc, L
    if data.get("planted"):
        L.append("   ⛔ a PLANTED reading is never accepted")
        return job_rc, L
    default_ms, budgets, floor = kd.read_budgets(budget_file or kd.BUDGET_FILE)
    ceil = kd.read_ceilings() if ceilings is None else ceilings
    rc_b, _ = kd.verdict(data, default_ms, budgets, floor, quiet=True, ceilings=ceil)
    if rc_b != job_rc:
        L.append(f"   ⛔ the per-batch verdict re-derived here is rc {rc_b} and the job's is rc {job_rc}; nothing "
                 f"accepted")
        return job_rc, L
    med = medians(data)
    alw = kdr.allowances_for(med["base"], default_ms, budgets, floor)
    bad = [f"line {n_}: {unit} is not a unit of the base reading (a NEW unit is judged against its registered "
           f"ceiling, never accepted here)" for (n_, _, _, _, unit, _) in here if unit not in alw]
    k, c, probs = window(brev, hrev, here, repo=repo)
    if probs or bad:
        for p in probs + bad:
            L.append(f"   ⛔ {p}")
        L.append(f"   ⛔ nothing accepted: {len(probs) + len(bad)} problem(s) above")
        return job_rc, L
    wb = dict(budgets)
    for (_, _, _, _, unit, _) in here:
        wb[unit] = ("abs", c * alw[unit])
    rc_w, lines_w = kd.verdict(data, default_ms, wb, floor, quiet=True, ceilings=ceil)
    L.append(f"   k = {k} decisions, the window is k / {kdr.FLAT_BIAS} = {c:.2f} x each accepted unit's per-batch "
             f"allowance (D475)")
    for (n_, _, _, ds, unit, why) in here:
        d = med["head"].get(unit, 0.0) - med["base"][unit]
        a = alw[unit]
        note = "" if d > a else " · under its per-batch allowance by its median in this run (printed, not red)"
        L.append(f"   {unit}: median Δ {d:+.1f} ms · per-batch {a:.1f} ({d / a:.2f}x) · window {a * c:.1f} · share "
                 f"{d / (a * c):.3f}{note} · line {n_}: {why}")
    if rc_w == 0:
        L.append(f"kernel-delta ACCEPTED at the window: every red unit carries a line at this base and is inside "
                 f"its window (rc {job_rc} → 0)")
        return 0, L
    for s in lines_w:
        if "⛔" in s or "OVER" in s or "UNMEASURABLE" in s:
            L.append(f"   still red at the window: {s.strip()}")
    return job_rc, L


def ms_from_shards(dirpath, brev, hrev):
    """The merged ms reading the kernel-delta job judged, or (None, why)."""
    files = sorted(glob.glob(os.path.join(dirpath, "*.json")))
    datas = []
    for f in files:
        try:
            datas.append(json.load(open(f, encoding="utf-8")))
        except (OSError, ValueError) as e:
            return None, f"{f} is not readable JSON ({e})"
    merged, probs = kd.merge_shards(datas)
    if probs:
        return None, "; ".join(probs)
    if merged["base_rev"] != brev or merged["head_rev"] != hrev:
        return None, f"the shards measured {merged['base_rev'][:9]} → {merged['head_rev'][:9]}, not this job's pair"
    return merged, None


# ─────────────────────────────────────────────────────────────────────────────
# THE SELFTEST
# ─────────────────────────────────────────────────────────────────────────────
def selftest():
    """Pure arms over fixtures and a throwaway repository. Each arm names the plant it catches; the mutants
    that revert each guard are listed in D632."""
    from portable import drop_callers_git
    drop_callers_git()      # D779: before the first `git init`
    import ku_delta
    arms, red = [0], []

    def ok(cond, name, plant=None):
        arms[0] += 1
        print(("  ✔ " if cond else "  ⛔ ") + name + (f"   [catches: {plant}]" if plant and cond else ""))
        if not cond:
            red.append(name)

    tmp = scratch.mkdtemp("x86lean-delta-accept-")

    def g(*a):
        return subprocess.run(a, cwd=tmp, capture_output=True, text=True)
    g("git", "init", "-q", "."); g("git", "config", "user.email", "t@t"); g("git", "config", "user.name", "t")
    os.makedirs(os.path.join(tmp, "X86"))

    def commit(path, text, subj):
        with open(os.path.join(tmp, path), "a", encoding="utf-8") as fh:
            fh.write(text)
        g("git", "add", "-A"); g("git", "commit", "-qm", subj)
        return g("git", "rev-parse", "HEAD").stdout.strip()
    b0 = commit("X86/A.lean", "def a := 0\n", "base")
    commit("X86/A.lean", "def b := 1\n", "D9701: the first decision")
    one = commit("X86/A.lean", "def b2 := 1\n", "D9701 §2: the same decision, a second commit")
    commit("X86/B.lean", "def c := 2\n", "D9702: the second")
    h3 = commit("X86/A.lean", "def d := 3\n", "D9703: the third, on A again")
    h4 = commit("X86/B.lean", "def e := 4\n", "an unlabelled fix")
    b1 = b0[:9]

    made = [0]

    def accept_file(body):
        made[0] += 1
        p = os.path.join(tmp, f"fixture-{made[0]}.txt")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(body)
        return p

    # ── the parser
    try:
        got = parse(f"# c\n\nms {b1} D9701,D9703 X86.A -- the two decisions on A\n"
                    f"ku {b1} D9702 Tests.Coverage @decl x -- a unit with spaces\n")
        ok(len(got) == 2 and got[1][4] == "Tests.Coverage @decl x" and got[0][3] == ["D9701", "D9703"],
           "CONTROL — a well-formed file parses, a unit name may carry spaces")
    except Malformed as e:
        ok(False, f"CONTROL — a well-formed file parses ({e})")
    for body, plant in ((f"xx {b1} D9701 X86.A -- why", "an arm that is not ms or ku"),
                        (f"ms {b1} X86.A -- why", "a line with no decisions"),
                        (f"ms {b1[:8]} D9701 X86.A -- why", "a base shorter than 9 hex"),
                        (f"ms {b1} 9701 X86.A -- why", "a decision without its D"),
                        (f"ms {b1} D9701 X86.A why", "no -- before the why"),
                        (f"ms {b1} D9701 X86.A --   ", "an empty why"),
                        (f"ms {b1} D9701,D9701 X86.A -- why", "a decision named twice"),
                        (f"ms {b1} D9701 X86.A -- a\nms {b1} D9703 X86.A -- b", "a unit accepted twice")):
        try:
            parse(body)
            ok(False, f"RED: {plant} is refused")
        except Malformed:
            ok(True, f"RED: {plant} is refused", plant=plant)

    # ── the window
    ln = parse(f"ms {b1} D9701,D9703 X86.A -- why")
    k, c, probs = window(b0, h3, ln, repo=tmp)
    ok((k, probs) == (3, []) and abs(c - 3 / kdr.FLAT_BIAS) < 1e-12,
       "k = 3 DECISIONS from four labelled `.lean` commits (the ledger's count, never the commits'); the cap is "
       "k / 1.185", plant="k counted another way")
    _, _, probs = window(b0, h4, ln, repo=tmp)
    ok(any("UNDERIVABLE" in p for p in probs), "RED: an unlabelled `.lean` commit makes k underivable",
       plant="unlabelled commit accepted")
    # ── the same question asked of a branch before its K (D662)
    rc, out = check_window(b0, h4, repo=tmp)
    ok(rc == 1 and any(h4[:9] in s and "an unlabelled fix" in s for s in out),
       "RED: --check-window names the commit without a number, by sha and subject", plant="a mixed branch passes until its K")
    ok(check_window(b0, h3, repo=tmp)[0] == 0, "CONTROL — --check-window is green on three decisions in four numbered commits")
    ok(check_window(h3, h4, repo=tmp)[0] == 0,
       "one unnumbered commit alone is one batch: --check-window does not ask it", plant="every unnumbered branch refused")
    ok(check_window(h4, h4, repo=tmp)[0] == 0, "a branch with no `.lean` commit is green")
    h5 = commit("X86/B.lean", "def f := 5\n", "a second unlabelled fix")
    rc, out = check_window(h3, h5, repo=tmp)
    ok(rc == 1 and sum("⛔" in s for s in out) == 2, "RED: two commits and no number at all; both are named",
       plant="two batches without a number pass as one")
    # ── D812: a record's subject, `Record 9 (D9704): ...`, labels its commit here as in the ledger
    h6 = commit("X86/A.lean", "def g := 6\n", "Record 9 (D9704): the numbers of the third")
    ok(file_decisions(h5, h6, "X86/A.lean", repo=tmp) == {"D9704"} and check_window(h3, h6, repo=tmp)[1][0].count("1 decision(s), 2 commit(s)") == 1,
       "a record's bracket is its commit's number, for the unit's own file and for the window", plant="the bracket read by the ledger alone")
    _, _, probs = window(b0, h3, parse(f"ms {b1} D9701 X86.A -- why"), repo=tmp)
    ok(any("omits D9703" in p for p in probs), "RED: a line that omits a decision which changed its unit's file",
       plant="own-file decision omitted")
    _, _, probs = window(b0, h3, parse(f"ms {b1} D9701,D9703,D9799 X86.A -- why"), repo=tmp)
    ok(any("D9799" in p for p in probs), "RED: a line naming a decision outside the window",
       plant="foreign decision")
    _, _, probs = window(b0, one, parse(f"ms {b1} D9701 X86.A -- why"), repo=tmp)
    ok(any("one batch" in p for p in probs), "RED: k = 1 is the per-batch rule's, never a window",
       plant="k = 1 windowed")

    # ── ms
    budget = accept_file("@floor 6\n@default 10%\nX86.A 50\nX86.B 50\n")
    over = kd._synthetic({"X86.A": 100.0, "X86.B": 100.0}, {"X86.A": 160.0, "X86.B": 120.0})
    big = kd._synthetic({"X86.A": 100.0, "X86.B": 100.0}, {"X86.A": 300.0, "X86.B": 120.0})
    both = kd._synthetic({"X86.A": 100.0, "X86.B": 100.0}, {"X86.A": 160.0, "X86.B": 170.0})
    clean = kd._synthetic({"X86.A": 100.0, "X86.B": 100.0}, {"X86.A": 120.0, "X86.B": 120.0})
    dms, bms, fms = kd.read_budgets(budget)
    rc_over, _ = kd.verdict(over, dms, bms, fms, quiet=True, ceilings={})
    ok(rc_over == 1 and kd.verdict(clean, dms, bms, fms, quiet=True, ceilings={})[0] == 0,
       "CONTROL — the fixtures are really over (rc 1) and clean (rc 0) per batch")
    acc_a = accept_file(f"ms {b1} D9701,D9703 X86.A -- A's growth is the window's\n")

    def ms(data, rc, path, head=h3, base=b0):
        return apply_ms(data, rc, base, head, path=path, repo=tmp, budget_file=budget, ceilings={})
    rc, L = ms(over, 1, acc_a)
    ok(rc == 0 and any("ACCEPTED" in s for s in L) and any("share 0.474" in s for s in L),
       "an over unit with a line at its base is accepted inside its window (60 against 3/1.185 x 50: share 0.474)")
    mid = kd._synthetic({"X86.A": 100.0, "X86.B": 100.0}, {"X86.A": 250.0, "X86.B": 120.0})
    rc, L = ms(mid, 1, acc_a)
    ok(rc == 1, "RED: +150 is over the window at k = 3 (126.6) and would be inside it at k = 4 (168.8), the "
       "commit count", plant="k counted another way")
    rc, L = ms(big, 1, acc_a)
    ok(rc == 1 and not any("ACCEPTED" in s for s in L), "RED: a unit over its WINDOW stays red (200 against 126.6)",
       plant="no cap")
    rc, L = ms(both, 1, acc_a)
    ok(rc == 1, "RED: a second red unit with no line keeps the job red, though the first is accepted",
       plant="every unit scaled")
    rc, L = ms(over, 1, accept_file(f"ms {'f' * 9} D9701,D9703 X86.A -- another base\n"))
    ok(rc == 1 and any("1 inert" in s for s in L), "RED: a line at another base is inert",
       plant="base ignored")
    rc, L = ms(over, 2, acc_a)
    ok(rc == 2, "RED: a refusal (rc 2) is never accepted", plant="refusal accepted")
    rc, L = ms(over, 3, acc_a)
    ok(rc == 3 and any("re-derived" in s for s in L),
       "RED: a job rc the readings do not re-derive (3 against 1) accepts nothing", plant="stored rc trusted")
    rc, L = ms(dict(over, planted=True), 1, acc_a)
    ok(rc == 1 and any("PLANTED" in s for s in L), "RED: a PLANTED reading is never accepted",
       plant="planted accepted")
    rc, L = ms(over, 1, acc_a, head=h4)
    ok(rc == 1 and any("UNDERIVABLE" in s for s in L), "RED: an underivable k accepts nothing")
    rc, L = ms(over, 1, accept_file(f"ms {b1} D9701,D9703 X86.New -- a new unit\n"))
    ok(rc == 1 and any("NEW unit" in s for s in L), "RED: a NEW unit is never accepted (its ceiling judges it)",
       plant="new unit accepted")
    rc, L = ms(clean, 0, acc_a)
    ok(rc == 0 and any("not needed" in s for s in L),
       "a line not needed in an ms run is printed and not red (an ms over near its budget can flip)")
    rc, L = ms(over, 1, accept_file(""))
    ok(rc == 1, "CONTROL — no line at all: the per-batch verdict stands")
    rc, L = ms(over, 1, accept_file(f"ms {b1} D9701 X86.A -- why\nms {b1} D9701 X86.A -- again\n"))
    ok(rc == 2, "RED: a malformed file refuses (rc 2), never accepts", plant="malformed file read")

    # ── ku
    ku_budget = accept_file("@floor 10\n")
    ku_ms_budget = accept_file("@floor 6\n@default 10%\n")
    saved = (kd.BUDGET_FILE, ku_delta.BUDGET_FILE)
    kd.BUDGET_FILE, ku_delta.BUDGET_FILE = ku_ms_budget, ku_budget
    try:
        kdata = {"base_ku": {"X86.A": 1000, "X86.B": 1000}, "head_ku": {"X86.A": 1160, "X86.B": 1050},
                 "new_modules": [], "machine": "selftestbox", "head_ms": {}}
        rc_b, f_b = ku_delta.verdict(kdata, "a", quiet=True)
        alw = ku_allowances(kdata)
        named = {f.split(":")[0].replace("Δku ", "") for f in f_b}
        ok(rc_b == 1 and named == {m for m, (_, d, a) in alw.items() if d > a} == {"X86.A"},
           "CONTROL — this file's red set equals the units ku_delta's own findings name (one rule, two readers)")
        acc_k = accept_file(f"ku {b1} D9701,D9703 X86.A -- A's growth is the window's\n")
        rc, L = apply_ku(kdata, "a", rc_b, f_b, b0, h3, path=acc_k, repo=tmp)
        ok(rc == 0 and any("ACCEPTED" in s for s in L) and any("share 0.632" in s for s in L),
           "ku: an over unit with a line is accepted inside its window (+160 against 3/1.185 x 100: share 0.632)")
        k2 = dict(kdata, head_ku={"X86.A": 1300, "X86.B": 1050})
        rc2, f2 = ku_delta.verdict(k2, "a", quiet=True)
        rc, L = apply_ku(k2, "a", rc2, f2, b0, h3, path=acc_k, repo=tmp)
        ok(rc == 1, "RED: ku over its window stays red (+300 against 253.2)", plant="no cap (ku)")
        rc, L = apply_ku(kdata, "a", rc_b, f_b, b0, h3,
                         path=accept_file(f"ku {b1} D9701,D9703 X86.A -- a\nku {b1} D9702 X86.B -- b\n"), repo=tmp)
        ok(rc == 1 and any("NOT red per-batch" in s for s in L),
           "RED: a ku line for a unit that is not red is a finding", plant="unneeded ku line")
        k3 = dict(kdata, head_ku={"X86.A": 1160, "X86.B": 1200})
        rc3, f3 = ku_delta.verdict(k3, "a", quiet=True)
        rc, L = apply_ku(k3, "a", rc3, f3, b0, h3, path=acc_k, repo=tmp)
        ok(rc == 1, "RED: a second red ku unit with no line keeps the job red", plant="every unit scaled (ku)")
        rc, L = apply_ku(kdata, "a", rc_b, f_b, b0, h3,
                         path=accept_file(f"ms {b1} D9701,D9703 X86.A -- the other arm\n"), repo=tmp)
        ok(rc == 1, "RED: an ms line accepts nothing in the ku job", plant="arm ignored")
    finally:
        kd.BUDGET_FILE, ku_delta.BUDGET_FILE = saved

    # ── the shipped file
    try:
        n = len(read())
        ok(True, f"CONTROL — the shipped scripts/delta_accept.txt parses ({n} line(s))")
    except Malformed as e:
        ok(False, f"the shipped scripts/delta_accept.txt parses: {e}")

    print(f"delta-accept selftest: {arms[0] - len(red)}/{arms[0]} arms" + ("" if not red else f" — RED: {red}"))
    return 1 if red else 0


def main():
    if "--selftest" in sys.argv:
        return selftest()
    if "--check" in sys.argv:
        try:
            lines = read()
        except Malformed as e:
            print(f"⛔ {e}")
            return 2
        print(f"delta_accept.txt: {len(lines)} line(s) parse")
        for (n_, arm, base, ds, unit, why) in lines:
            print(f"   {n_:3d}  {arm}  {base}  {unit}  ({len(ds)} decision(s))")
        return 0
    if "--check-window" in sys.argv:
        head = kd.arg("--head", "HEAD")
        # The forge's master first: `resolve_base` takes a LOCAL `master` when there is one, and a stale one (2 merges behind, the
        # day this was written) puts commits that landed long ago into the branch's window.
        has = subprocess.run(["git", "rev-parse", "--verify", "--quiet", "origin/master"], cwd=ROOT, capture_output=True).returncode == 0
        base = kd.arg("--base") or (kd.git("merge-base", "origin/master", head) if has else kd.resolve_base(head))
        rc, L = check_window(kd.git("rev-parse", base), kd.git("rev-parse", head))
        print("\n".join(L))
        return rc
    arm = kd.arg("--arm")
    if arm != "ms":
        print("⛔ --arm ms is this script's only command-line arm; ku is applied inside ku_delta.py")
        return 2
    d, rc_s = kd.arg("--sharded-verdict"), kd.arg("--job-rc")
    if d is None or rc_s is None or not rc_s.isdigit():
        print("⛔ --arm ms needs --sharded-verdict DIR and --job-rc N")
        return 2
    job_rc = int(rc_s)
    head = kd.arg("--head", "HEAD")
    base = kd.arg("--base") or kd.resolve_base(head)
    brev, hrev = kd.git("rev-parse", base), kd.git("rev-parse", head)
    data = None
    if job_rc in (1, 3) and at_base(read_or_empty(), "ms", brev):
        data, why = ms_from_shards(d, brev, hrev)
        if data is None:
            print(f"⛔ delta-accept (ms): {why}; nothing accepted")
            return job_rc
    rc, L = apply_ms(data, job_rc, brev, hrev)
    for s in L:
        print(s)
    return rc


def read_or_empty():
    try:
        return read()
    except Malformed:
        return []


if __name__ == "__main__":
    sys.exit(main())
