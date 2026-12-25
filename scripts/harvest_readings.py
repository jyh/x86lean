#!/usr/bin/env python3
"""scripts/harvest_readings.py — D691 (row 444): which processors have read which set of `hwprobe`, taken from the forge.

A reading of a processor stood in a run's log, which the forge keeps for 90 days, and in the sentence of a decision note. This writes
hwprobe/READINGS.tsv: one line for each (set, its rows, processor) with the run, the commit and the date of the newest reading.

    harvest_readings.py --write --runs N      ask the forge for the N newest ended runs of hwprobe.yml, and add what they read
    harvest_readings.py --write --run ID ...  the same of these runs
    harvest_readings.py --write --again       ask again for every run that the file names, and write only what they say now
    harvest_readings.py --check               no network: the file is well formed, and what it says of today's rows
    harvest_readings.py --selftest

WHAT A SET IS, from hwprobe.yml's own text and no list: a line `python3 mk_X_rows.py [--set-y] > H.h` writes its rows, the probe is H with `rows`
turned into `probe`, and the `gcc` line that makes the probe names its `.S` file. A set whose rows are written by hand in C is in BY_HAND.
A SET WAS READ on a leg if at least one step runs its probe bare (no word after it), every such step SUCCEEDED, and the run is taken. A leg without
AVX-512 skips the step, so it has not read the set. The processor is the one that the job's log prints, never the runner's label.
A RUN IS TAKEN if every leg ended green and nothing else is red but the `<set>-ran` jobs that a run before D775 has (D700): those ask whether SOME leg had
the extension, so they are red by the draw, and say nothing of what a leg read. The one job after them, `legs-ran`, is red where a leg did not say what it
did, so a run in which it failed is not taken. ⛔ A RED LEG is where a processor may have disagreed: its run is not taken, and the leg and its step
are printed, never passed over.
⛔ A GREEN STEP CAN PASS OVER ROWS (D699): a probe prints `SKIP` or `UNREAD` for an instruction that the processor does not have, and ends well. A set with one
such line on a leg was not read there, for a reading says every row.
⛔ ITS ROWS are the generator's output and the `.S` file, hashed together. A reading counts for the rows that it read: when they change, the old line
stays and no longer speaks for the set.
⛔ NOT READ: a run by hand with another draw (its values are not the shipped rows); a throwaway workflow or an old one (it lacks a set of BY_HAND, or its
branch is named legs); the harness in C, which is no part of the hash;
that a probe compares what its rows say (its planted faults, in the same job, are for that).
LANE. Personal lane, public sources only."""
import collections
import concurrent.futures
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

import portable as P

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILE = os.path.join(ROOT, "hwprobe", "READINGS.tsv")
REPO = "jyh/x86lean"
WORKFLOW = ".github/workflows/hwprobe.yml"
HEAD = "set\trows\tprocessor\trun\tcommit\tdate"
# Sets whose rows are written by hand, with the files that hold them (beside the .S file of the gcc line): no generator writes a header for these.
BY_HAND = {**{t + "_probe": (t + "_probe.c",) for t in ("mmx87", "align", "cet", "hlt", "t0", "t1", "t2", "zall")},
           **{t + "_mm_probe": (t + "_mm_probe.c", t + "_mm_rows.h") for t in ("packss", "pmaddwd")}}
# What a control's name adds to its set's: a run that must fail, or that asks the set's rows in another way. Any other program that no set has is refused (line 225).
CONTROLS = re.compile(r"(?:[b-f]_)?plant|plantnew|p?badop|pplant|hi|p?mem|stray|wk|zxb?|op|e0|et|nt(?:415|436)?")
_LOOP = re.compile(r"\$\{\w+:\+[^}]*\}")                 # `${v:+_$v}`: the plants of a loop, whose empty value is the set itself
_HEADER = re.compile(r"python3 (mk_\w*rows\.py)((?: --(?:set-[\w-]+|cu))*) > (\w*rows\w*)\.h")
_RUN = re.compile(r"(?:^|[\s;&|(!])\./(\w+)((?:[ \t]+[^\s>;|&)]+)*)[ \t]*(?=$|[>;|&)\n])", re.M)


def sets_of(text, old=False):
    """{probe: {"gen": "mk_X_rows.py [--set-y]" or None, "asm": [the .S files], "steps": [names of the steps that run it bare]}} from hwprobe.yml's text.
    `old` says that it is not today's text: there a set of BY_HAND that no step runs was not written yet (D699). In today's it is a fault."""
    import yaml
    steps = ((yaml.safe_load(text) or {}).get("jobs") or {}).get("referee", {}).get("steps") or []
    out, left = {}, set()
    for st in steps:
        for ln in _LOOP.sub("", str(st.get("run", ""))).split("\n"):
            m = _HEADER.fullmatch(" ".join(ln.split()))
            if m:
                b, gen = m.group(3).replace("rows", "probe"), m.group(1) + m.group(2)
                if out.get(b, {"gen": gen})["gen"] != gen:       # a second set under the same header's name (D703): it is the program that this step makes
                    own = re.findall(r"\b(?:gcc|cc|clang)\b[^\n]* -o (\w+)\b", str(st.get("run", "")))
                    if len(own) != 1 or own[0] in out:
                        raise SystemExit("⛔ harvest_readings REFUSES: `%s` writes over the rows of %s, and its step makes %s" % (gen, b, own or "no program"))
                    b = own[0]
                out[b] = {"gen": gen, "asm": [], "steps": []}
    for b in BY_HAND:
        out[b] = {"gen": None, "asm": [], "steps": []}
    for st in steps:
        run = _LOOP.sub("", str(st.get("run", ""))).replace("\\\n", " ")
        for ln in run.split("\n"):
            m = re.search(r"\b(?:gcc|cc|clang)\b.* -o (\w+)\b", ln)
            if m and m.group(1) in out:
                out[m.group(1)]["asm"] = sorted(set(out[m.group(1)]["asm"]) | set(re.findall(r"\b(\w+\.S)\b", ln)))
        for b, words in _RUN.findall(run):
            if words.strip():
                continue
            if b in out:
                nm = str(st.get("name"))
                if nm not in out[b]["steps"]:
                    out[b]["steps"].append(nm)
            elif not any(b.startswith(s + "_") and CONTROLS.fullmatch(b[len(s) + 1:]) for s in out):
                left.add(b)
    out = {b: d for b, d in out.items() if d["steps"] or not (old and b in BY_HAND)}
    lost = sorted(left) + sorted("%s (no step runs it)" % b for b, d in out.items() if not d["steps"])
    if lost or len(out) < 2:
        raise SystemExit("⛔ harvest_readings REFUSES: hwprobe.yml has %d sets, and these are not to be placed: %s" % (len(out), ", ".join(lost)))
    return out


def leans_on(gen, asm, top):
    """A digest of all that a set's rows can depend on in the tree `top`: the generator, the modules that it imports from this repository (and theirs),
    the .S files, and the model's text and COVERAGE.md where one of them names X86, for some generators ask the model's own lists before they print."""
    seen, todo = {}, [os.path.join("hwprobe", gen.split()[0])] if gen else []
    while todo:
        f = todo.pop()
        if f in seen or not os.path.isfile(os.path.join(top, f)):
            continue
        seen[f] = open(os.path.join(top, f), "rb").read()
        for m in re.findall(rb"(?m)^\s*(?:from|import) ([\w, ]+?)(?: import | as |$|\s*#|;)", seen[f]):
            todo += [os.path.join(d, x.strip() + ".py") for x in m.decode().split(",") for d in ("hwprobe", "scripts")]
    if any(b"X86" in t for t in seen.values()):
        for f in sorted(glob.glob(os.path.join(top, "X86", "*.lean"))) + glob.glob(os.path.join(top, "docs", "COVERAGE.md")):
            seen[os.path.relpath(f, top)] = open(f, "rb").read()
    for f in asm:
        seen[f] = open(os.path.join(top, "hwprobe", f), "rb").read()
    return hashlib.sha256(repr((gen, sorted((f, hashlib.sha256(t).hexdigest()) for f, t in seen.items()))).encode()).hexdigest()


def rows_of(sets, top, memo=None, printed=None):
    """{probe: hash of its rows} in the tree `top`: the generator's output and the .S files; a generator that fails refuses. `memo` keeps the hash of what
    the rows lean on, so a second tree runs only the generators that changed; `printed` is {generator: what it printed} where a caller has run them already."""
    memo, printed = {} if memo is None else memo, printed or {}

    def one(b):
        d, h = sets[b], hashlib.sha256()
        files = list(d["asm"]) + list(BY_HAND.get(b, ()))
        k = leans_on(d["gen"], files, top)
        if k in memo:
            return b, memo[k]
        if d["gen"] in printed:
            h.update(printed[d["gen"]])
        elif d["gen"]:
            r = subprocess.run([sys.executable] + d["gen"].split(), cwd=os.path.join(top, "hwprobe"), stdin=subprocess.DEVNULL, capture_output=True)
            if r.returncode or len(r.stdout) < 100:
                raise SystemExit("⛔ harvest_readings REFUSES: %s gives rc %d and %d bytes: %s" % (d["gen"], r.returncode, len(r.stdout), r.stderr.decode("utf-8", "replace").strip()[-160:]))
            h.update(r.stdout)
        for f in files:
            h.update(open(os.path.join(top, "hwprobe", f), "rb").read())
        memo[k] = h.hexdigest()[:16]
        return b, memo[k]
    with concurrent.futures.ThreadPoolExecutor(min(6, os.cpu_count() or 1)) as ex:
        return dict(ex.map(one, sorted(sets)))


def passed_over(log):
    """The probes of which a step of this log passed over a row. ⛔ A step that runs two probes does not say whose row it was: neither was read there."""
    out = set()
    for part in re.split(r"(?m)^(?=##\[group\]Run )", re.sub(r"(?m)^\S+Z ", "", log)):
        head, _, body = part.partition("##[endgroup]")
        ln = re.search(r"(?m)^(?:SKIP|UNREAD) .*|^.*\bskipped [1-9].*|^.*\b[1-9]\d* UNREAD\b.*", body)
        who = set(re.findall(r"\./(\w*probe\w*)", head))
        if ln and not who:
            raise SystemExit("⛔ harvest_readings REFUSES: a step passes over a row and names no probe: %r" % ln.group(0)[:90])
        out |= who if ln else set()
    return out


def read_on(sets, steps, less=()):
    """The probes that a leg read. `steps` is [(name, conclusion)] of a job that is green, `less` the probes that passed over a row on it."""
    said = collections.defaultdict(list)
    for nm, c in steps:
        said[nm].append(c)
    return sorted(b for b, d in sets.items() if d["steps"] and b not in less and all(said.get(nm) == ["success"] for nm in d["steps"]))


def head_of(log):
    """(processor, draw) from the head of a job's log, None where it does not say."""
    log = re.sub(r"(?m)^\S+Z ", "", log)
    m = re.search(r"(?m)^model name\s*:\s*(.+?)\s*$", log) or re.search(r"(?m)^(Intel\(R\).+?|AMD .+?)\s*$", log)
    d = re.search(r"(?m)^draw (\d+)\s*$", log)
    return (" ".join(m.group(1).split()) if m else None), (int(d.group(1)) if d else None)


def vendor(processor):
    p = processor.upper()                       # some processors give their brand in capitals
    return "AMD" if p.startswith("AMD ") else "Intel" if p.startswith("INTEL(R)") else None


def load(path=None):
    path = path or FILE
    if not os.path.isfile(path):
        return {}
    ls = open(path, encoding="utf-8").read().split("\n")
    rows = [ln.split("\t") for ln in ls if ln and not ln.startswith("#")]
    if not rows or "\t".join(rows[0]) != HEAD:
        raise SystemExit("⛔ harvest_readings REFUSES: %s has no head line" % path)
    out = {}
    for r in rows[1:]:
        ok = len(r) == 6 and re.fullmatch(r"\w*probe\w*", r[0]) and re.fullmatch(r"[0-9a-f]{16}", r[1]) and vendor(r[2]) and r[3].isdigit() and re.fullmatch(r"[0-9a-f]{12}", r[4]) and re.fullmatch(r"\d{4}-\d\d-\d\d", r[5])
        if not ok or tuple(r[:3]) in out:
            raise SystemExit("⛔ harvest_readings REFUSES the line %r: %s" % ("\t".join(r)[:120], "it stands twice" if ok else "it is not (set, rows, processor, run, commit, date)"))
        out[tuple(r[:3])] = tuple(r[3:])
    return out


def text_of(got):
    return ("# Written by scripts/harvest_readings.py from the runs of hwprobe.yml (D691). Do not edit. A line speaks for the rows whose hash it has.\n"
            + HEAD + "\n" + "".join("\t".join(k + v) + "\n" for k, v in sorted(got.items())))


def standing(got, today):
    """{probe: {processor: (run, commit, date)}} of the readings that speak for today's rows; each of today's sets has an entry."""
    out = {b: {} for b in today}
    for (b, h, proc), v in got.items():
        if today.get(b) == h:
            out[b][proc] = v
    return out


def report(st):
    both = [b for b, p in st.items() if {vendor(x) for x in p} >= {"AMD", "Intel"}]
    one = sorted((b, "/".join(sorted({vendor(x) for x in p}))) for b, p in st.items() if p and b not in both)
    none = sorted(b for b, p in st.items() if not p)
    print("harvest_readings: %d sets, as their rows stand today: %d read by both vendors, %d by one%s, %d by none%s; %d processors" % (
        len(st), len(both), len(one), " (%s)" % ", ".join("%s %s" % x for x in one) if one else "", len(none), " (%s)" % ", ".join(none) if none else "", len({x for p in st.values() for x in p})))


# ── the forge
def gh(*a):
    r = subprocess.run(["gh", *a], capture_output=True)
    if r.returncode:
        raise SystemExit("⛔ harvest_readings: gh %s: %s" % (" ".join(a)[:90], r.stderr.decode("utf-8", "replace")[:200]))
    return r.stdout.decode("utf-8", "replace")


def git(*a, binary=False):
    r = subprocess.run(["git", *a], cwd=ROOT, capture_output=True)
    if r.returncode:
        raise SystemExit("⛔ harvest_readings: git %s: %s" % (" ".join(a)[:90], r.stderr.decode("utf-8", "replace")[:200]))
    return r.stdout if binary else r.stdout.decode("utf-8", "replace")


def not_taken(jobs):
    """Why no reading is taken from a run with these jobs, or None. `jobs` as the forge gives them: name, conclusion, steps.
    A run whose `legs-ran` was cancelled, skipped or timed out is taken: that job reads the legs' files and makes no reading, `read_on` credits a set only
    where each of its steps ended `success`, and `passed_over` takes out a probe that left a row. Only its red says that a leg's file is not as it should be."""
    legs = [j for j in jobs if j["name"].startswith("referee")]
    if not legs:
        return "it has no leg"
    red = ["%s, %s%s" % (j["name"], j["conclusion"], "".join(" at `%s`" % s["name"] for s in j["steps"] if s["conclusion"] not in ("success", "skipped"))) for j in legs if j["conclusion"] != "success"]
    if red:
        return "A LEG IS NOT GREEN: " + "; ".join(red)
    other = ["%s, %s" % (j["name"], j["conclusion"]) for j in jobs if j not in legs and j["conclusion"] != "success" and (not j["name"].endswith("-ran") or (j["name"], j["conclusion"]) == ("legs-ran", "failure"))]
    return "a job beside the legs is not green: " + "; ".join(other) if other else None


def jobs_of(run):
    return json.loads(gh("api", "repos/%s/actions/runs/%d/jobs?per_page=100&filter=latest" % (REPO, run)))["jobs"]


def harvest(runs, got):
    """`got` with what the runs read, the newest reading of each (set, rows, processor). A run that is not taken is printed with its reason."""
    memo, placed, trees, skipped = {}, {}, {}, collections.Counter()
    today = open(os.path.join(ROOT, WORKFLOW), encoding="utf-8").read()

    def legs(r):
        js, out = jobs_of(r["databaseId"]), []
        why = not_taken(js)
        for j in js:
            if not why and j["name"].startswith("referee"):
                log = gh("api", "--allow-escape-sequences", "repos/%s/actions/jobs/%d/logs" % (REPO, j["id"]))
                out.append(([(s["name"], s["conclusion"]) for s in j["steps"]], *head_of(log[:90000]), passed_over(log)))
        return r, why, out
    with concurrent.futures.ThreadPoolExecutor(6) as ex:
        read = list(ex.map(legs, runs))
    for r, why, out in read:
        sha = r["headSha"]
        if why:
            print("  run %d (%s, %s) is not taken: %s" % (r["databaseId"], sha[:12], r["createdAt"][:10], why))
            continue
        if subprocess.run(["git", "cat-file", "-e", sha + "^{commit}"], cwd=ROOT, capture_output=True).returncode:
            skipped["a commit that this clone does not have"] += 1
            continue
        if sha not in trees:
            with tempfile.TemporaryDirectory(prefix="x86lean-readings-") as td:
                subprocess.run(["tar", "x", "-C", td], input=git("archive", sha, binary=True), check=True)
                text = open(os.path.join(td, WORKFLOW), encoding="utf-8").read()
                try:
                    placed[text] = placed.get(text) or sets_of(text, text != today)
                    trees[sha] = placed[text], rows_of(placed[text], td, memo)
                except SystemExit as e:
                    trees[sha] = str(e), None
        sets, rows = trees[sha]
        if rows is None:
            skipped["a tree whose sets are not to be placed: " + sets[:260]] += 1
            continue
        for steps, proc, draw, less in out:
            if draw != 0 or not proc or not vendor(proc):
                skipped["a leg with draw %s on %s%s" % (draw, proc, "" if draw else ": the shipped rows, and a processor of no vendor that this knows")] += 1
                continue
            for b in sorted(less & set(sets)):
                skipped["%s on %s, which passed over a row" % (b, proc)] += 1
            for b in read_on(sets, steps, less):
                key, val = (b, rows[b], proc), (str(r["databaseId"]), sha[:12], r["createdAt"][:10])
                if key not in got or (val[2], int(val[0])) > (got[key][2], int(got[key][0])):
                    got[key] = val
    print("harvest_readings: %d runs asked, %d commits, %d different row sets" % (len(runs), len(trees), len(memo)))
    for w, n in skipped.most_common():
        print("  not taken, %d: %s" % (n, w))
    return got


def today_rows(printed=None):
    sets = sets_of(open(os.path.join(ROOT, WORKFLOW), encoding="utf-8").read())
    return sets, rows_of(sets, ROOT, printed=printed)


def main(argv):
    P.utf8_stdio()
    P.strict_flags(__file__, argv)
    if argv == ["--selftest"]:
        return selftest()
    if argv == ["--check"]:
        report(standing(load(), today_rows()[1]))
        return 0
    if argv == ["--write", "--again"]:
        had = load()
        runs = [json.loads(gh("run", "view", i, "-R", REPO, "--json", "databaseId,headSha,headBranch,createdAt")) for i in sorted({v[0] for v in had.values()})]
        got = harvest(runs, {})
        for k in sorted(set(had) - set(got)):
            print("  taken out: %s" % "\t".join(k + had[k]))
        with open(FILE, "w", encoding="utf-8") as fh:
            fh.write(text_of(got))
        report(standing(got, today_rows()[1]))
        return 0
    if len(argv) == 3 and argv[0] == "--write" and argv[1] == "--runs" and argv[2].isdigit():
        runs = json.loads(gh("run", "list", "-R", REPO, "--workflow", "hwprobe.yml", "--status", "completed", "--limit", argv[2], "--json", "databaseId,headSha,headBranch,createdAt"))
        runs = [r for r in runs if "legs" not in r["headBranch"]]
        got = harvest(runs, load())
        with open(FILE, "w", encoding="utf-8") as fh:
            fh.write(text_of(got))
        report(standing(got, today_rows()[1]))
        return 0
    if len(argv) > 2 and argv[:2] == ["--write", "--run"] and all(x.isdigit() for x in argv[2:]):
        runs = [json.loads(gh("run", "view", i, "-R", REPO, "--json", "databaseId,headSha,headBranch,createdAt,workflowName,status")) for i in argv[2:]]
        bad = [r["databaseId"] for r in runs if r["workflowName"] != "hwprobe" or r["status"] != "completed" or "legs" in r["headBranch"]]
        if bad:
            raise SystemExit("⛔ harvest_readings REFUSES: no ended run of hwprobe.yml on a branch that stays: %s" % bad)
        for r in runs:
            why = not_taken(jobs_of(r["databaseId"]))
            if why:
                raise SystemExit("⛔ harvest_readings REFUSES run %d: %s" % (r["databaseId"], why))
        got = harvest(runs, load())
        with open(FILE, "w", encoding="utf-8") as fh:
            fh.write(text_of(got))
        report(standing(got, today_rows()[1]))
        return 0
    print(__doc__)
    return 2


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and bool(c)

    def refuses(f, needle):
        try:
            f()
        except SystemExit as e:
            return needle in str(e)
        return False
    import yaml
    real = open(os.path.join(ROOT, WORKFLOW), encoding="utf-8").read()
    sets = sets_of(real)
    say(len(sets) > 100 and all(d["steps"] and (d["gen"] or b in BY_HAND) for b, d in sets.items()), "the real workflow: %d sets, each with its rows and a step that runs it" % len(sets))
    say(sets["mmxsil_probe_b"]["gen"] == "mk_mmxsil_rows.py --set-b" and sets["probe"]["gen"] == "mk_rows.py" and sets["evexvnni_probe"]["asm"] == ["evexvnni_ops.S"], "a set's name is its header's, its .S file is the gcc line's")
    gens = {os.path.basename(f) for f in glob.glob(os.path.join(ROOT, "hwprobe", "mk_*rows.py"))}
    say(gens - {d["gen"].split()[0] for d in sets.values() if d["gen"]} == {"mk_packss_mm_rows.py"}, "every generator on the disk is a set's, but the one whose header is committed")
    doc = yaml.safe_load(real)
    doc["jobs"]["referee"]["steps"].append({"name": "x", "run": "./new_probe > x.out"})
    say(refuses(lambda: sets_of(yaml.safe_dump(doc)), "new_probe"), "a probe with no rows header is refused by name, not passed over")
    doc["jobs"]["referee"]["steps"][-1] = {"name": "x", "run": "python3 mk_new_rows.py > new_rows.h"}
    say(refuses(lambda: sets_of(yaml.safe_dump(doc)), "new_probe (no step runs it)"), "rows that no step runs are refused by name")
    say(refuses(lambda: sets_of("jobs: {referee: {steps: []}}"), "not to be placed"), "a workflow with no set is refused")
    odd = yaml.safe_load(real)
    odd["jobs"]["referee"]["steps"].append({"name": "x", "run": "python3 mk_aes_rows.py --cv > aes_rows.h\ngcc -O1 -o aes_probe_cv aes_probe.c aes_ops.S\n./aes_probe_cv\n"})
    say(refuses(lambda: sets_of(yaml.safe_dump(odd)), "aes_probe_cv"), "a program that is no set and no control of one is refused, whatever its name ends in (line 225)")
    two = {"jobs": {"referee": {"steps": [
        {"name": "rows", "run": "for v in '' plant; do\n  python3 mk_a_rows.py ${v:+--$v} > a_rows${v:+_$v}.h\n  gcc -O1 -o a_probe${v:+_$v} a_probe.c a_ops.S\ndone\npython3 mk_a_rows.py --set-b > a_rows_b.h\npython3 mk_a_rows.py --set-b --plant > a_rows_b_plant.h"},
        {"name": "guard", "run": "./a_probe --cpuid > c.out; rc=$?"}, {"name": "controls", "run": "./a_probe_plant > p.out; rc=$?"},
        {"name": "first", "run": "./a_probe > a.out; rc=$?\n./a_probe_b > b.out"}, {"name": "again", "run": "if ./a_probe; then echo; fi"},
        *({"name": b, "run": "./" + b} for b in BY_HAND)]}}}
    s2 = sets_of(yaml.safe_dump(two))
    say({b: s2[b] for b in ("a_probe", "a_probe_b")} == {"a_probe": {"gen": "mk_a_rows.py", "asm": ["a_ops.S"], "steps": ["first", "again"]}, "a_probe_b": {"gen": "mk_a_rows.py --set-b", "asm": [], "steps": ["first"]}} and len(s2) == 2 + len(BY_HAND),
        "a loop's plants and a guard's --cpuid are no reading; two steps that run a probe both count")
    good = [("rows", "success"), ("guard", "success"), ("first", "success"), ("again", "success")]
    say(read_on(s2, good) == ["a_probe", "a_probe_b"], "a leg whose steps succeeded has read both sets")
    say(read_on(s2, good[:3] + [("again", "skipped")]) == ["a_probe_b"], "one skipped step of a set, and the leg has not read it")
    say(read_on(s2, good[:3]) == ["a_probe_b"] and read_on(s2, good + [("again", "success")]) == ["a_probe_b"], "a step that is not in the job, or stands there twice, is no reading")
    say(read_on(s2, good, {"a_probe"}) == ["a_probe_b"], "a set that passed over a row on a green leg was not read there")
    job = lambda name, c, *steps: {"name": name, "conclusion": c, "steps": [{"name": n, "conclusion": k} for n, k in steps]}
    legs2 = [job("referee (a)", "success", ("x", "success")), job("referee (b)", "success", ("x", "skipped"))]
    say(not_taken(legs2) is None and not_taken(legs2 + [job("evexmov-ran", "failure", ("At least one leg", "failure")), job("evexcd-ran", "cancelled")]) is None, "a run whose legs are green is taken, whatever its `-ran` jobs say of the draw")
    say(not_taken(legs2 + [job("legs-ran", "success")]) is None and not_taken(legs2 + [job("legs-ran", "cancelled")]) is None and "legs-ran, failure" in not_taken(legs2 + [job("legs-ran", "failure", ("Each leg", "failure"))]), "the one job after them, `legs-ran`: a run in which it failed is not taken (D775)")
    red = not_taken(legs2[:1] + [job("referee (b)", "failure", ("w", "success"), ("the rows", "failure"))])
    say(red == "A LEG IS NOT GREEN: referee (b), failure at `the rows`" and "cancelled" in not_taken(legs2[:1] + [job("referee (b)", "cancelled", ("long", "timed_out"))]) and "at `long`" in not_taken([job("referee (b)", "cancelled", ("long", "timed_out"))]), "a red leg beside a green one: the run is not taken, and the leg and its step are named; a cancelled leg too")
    say("lint, failure" in not_taken(legs2 + [job("lint", "failure")]) and "no leg" in not_taken([job("evexmov-ran", "success")]) and "no leg" in not_taken([]), "another red job, and a run with no leg, are not taken")
    group = lambda cmd, *ls: "2026-12-23T20:40:02.99Z ##[group]Run %s\n2026-12-23T20:40:02.99Z \x1b[36;1m%s\x1b[0m\n2026-12-23T20:40:02.99Z ##[endgroup]\n" % (cmd, cmd) + "".join("2026-12-23T20:40:03.05Z %s\n" % x for x in ls)
    say(passed_over(group("./a_probe > a.out", "ok 5") + group("./b_probe", "SKIP sha256msg1 SHA-NI absent by CPUID: not read on this processor") + group("./c_probe", "UNREAD rdtscp         the processor does not have it")
                    + group("./d_probe", "rows 32 (fault 26, run 6, measured 0, skipped 3) disagreements 0") + group("./e_probe", "rows 35 (skipped 0) disagreements 0", "nothing to SKIP here")) == {"b_probe", "c_probe", "d_probe"},
        "a step that passes over a row names its probe, in each of the three ways that a probe says it; a count of 0 is none")
    say(passed_over(group("tail -1 t2.out; ./t2_probe", "t2-probe: 11 rows, 11 agree, 0 DIFF, 1 UNREAD; 9 more rdseedq")) == {"t2_probe"} == passed_over(group("./t2_probe", "UNREAD rdtscp x")) and not passed_over(group("./t2_probe", "t2-probe: 12 rows, 12 agree, 0 DIFF, 0 UNREAD")), "a count of rows unread says it alone, and a count of 0 is none")
    cu = yaml.safe_load(yaml.safe_dump(two)); cu["jobs"]["referee"]["steps"] += [{"name": "cu", "run": "python3 mk_a_rows.py --cu > a_rows.h\ngcc -O1 -o a_probe_cu a_probe.c\n./a_probe_cu"}]
    s3 = sets_of(yaml.safe_dump(cu))
    say(s3["a_probe_cu"] == {"gen": "mk_a_rows.py --cu", "asm": [], "steps": ["cu"]} and s3["a_probe"] == s2["a_probe"] and sets["tiny_probe_cu"]["gen"] == "mk_tiny_rows.py --cu", "a second set under the same header's name is the program that its step makes")
    cu["jobs"]["referee"]["steps"][-1]["run"] = "python3 mk_a_rows.py --cu > a_rows.h\n./a_probe"
    say(refuses(lambda: sets_of(yaml.safe_dump(cu)), "writes over the rows of a_probe"), "rows written over another set's, with no program of their own, are refused")
    say(passed_over(group("echo 'UNREAD x' && ./a_probe", "ok")) == set() and refuses(lambda: passed_over(group("cat out", "SKIP x")), "names no probe"), "the words of a command are no row, and a row passed over by nobody is refused")
    late = yaml.safe_load(yaml.safe_dump(two)); gone = late["jobs"]["referee"]["steps"].pop()["name"]
    say(refuses(lambda: sets_of(yaml.safe_dump(late)), gone + " (no step runs it)") and gone not in sets_of(yaml.safe_dump(late), True) and len(sets_of(yaml.safe_dump(late), True)) == len(s2) - 1, "a set written by hand that no step runs is a fault today, and in an older workflow it was not written yet")
    late["jobs"]["referee"]["steps"].append({"name": "x", "run": "python3 mk_new_rows.py > new_rows.h\n./other_probe"})
    say(refuses(lambda: sets_of(yaml.safe_dump(late), True), "other_probe, new_probe (no step runs it)"), "an older workflow is refused for every other set that has no place")
    lin = "2026-12-23T20:40:02.99Z draw 0\n2026-12-23T20:40:03.05Z \x1b[36;1m  grep -m1 'model name' /proc/cpuinfo\x1b[0m\n2026-12-23T20:40:03.12Z model name\t: AMD EPYC 9V74 80-Core Processor  \n"
    mac = "2026-12-23T20:38:16.07Z draw 7\n2026-12-23T20:38:16.09Z Intel(R) Core(TM) i7-8700B CPU @ 3.20GHz\n"
    say([vendor(x) for x in ("INTEL(R) XEON(R) PLATINUM 8573C", "Intel(R) Xeon(R) 6975P-C", "AMD EPYC 9V45 96-Core Processor", "Hygon C86 7285")] == ["Intel", "Intel", "AMD", None],
        "a brand in capitals has its vendor (the Xeon 8573C's leg was refused on 12-23, and the message blamed its draw)")
    say(head_of(lin) == ("AMD EPYC 9V74 80-Core Processor", 0) and head_of(mac) == ("Intel(R) Core(TM) i7-8700B CPU @ 3.20GHz", 7) and head_of("nothing") == (None, None), "the processor and the draw are read from the log's head, on both systems")
    say([vendor(x) for x in ("AMD EPYC", "Intel(R) Xeon(R)", "VirtualApple", "")] == ["AMD", "Intel", None, None], "a processor of neither vendor has no vendor")
    a, b = ("a_probe", "0" * 16, "AMD EPYC 1"), ("a_probe", "1" * 16, "Intel(R) 2")
    v = ("51", "ab" * 6, "2026-12-23")
    with tempfile.TemporaryDirectory(prefix="x86lean-") as td:
        f = os.path.join(td, "r.tsv")

        def put(t):
            open(f, "w", encoding="utf-8").write(t)
            return lambda: load(f)
        say(put(text_of({a: v, b: v}))() == {a: v, b: v}, "the file reads back as it was written")
        line = "\t".join(a + v) + "\n"
        say(refuses(put(text_of({a: v}) + line), "it stands twice") and refuses(put(text_of({a: v}).replace("0" * 16, "0" * 15)), "it is not") and refuses(put(text_of({a: v}).replace("AMD EPYC 1", "a machine")), "it is not") and refuses(put("x\n"), "no head line"),
            "a line that stands twice, a short hash, a processor of no vendor and a file with no head are refused")
        say(load(os.path.join(td, "none.tsv")) == {}, "no file is no reading")
        say(refuses(lambda: rows_of({"x_probe": {"gen": "mk_none_rows.py", "asm": [], "steps": ["x"]}}, ROOT), "REFUSES"), "a generator that fails refuses, and gives no hash of nothing")
    st = standing({a: v, b: v}, {"a_probe": "0" * 16, "c_probe": "2" * 16})
    say(st == {"a_probe": {"AMD EPYC 1": v}, "c_probe": {}}, "a reading of other rows does not speak for the set, and a set with no reading is said")
    one = {"probe": sets["probe"]}
    h = rows_of(one, ROOT)["probe"]
    with tempfile.TemporaryDirectory(prefix="x86lean-") as td:
        for d in ("hwprobe", "scripts"):
            shutil.copytree(os.path.join(ROOT, d), os.path.join(td, d), ignore=shutil.ignore_patterns("__pycache__"))    # contents, never a link: the arms write
        same = rows_of(one, td)["probe"]
        asm = os.path.join(td, "hwprobe", sets["probe"]["asm"][0])
        open(asm, "a", encoding="utf-8").write("\n")
        say(same == h and rows_of(one, td)["probe"] != h, "the hash is the rows' and moves with the .S file")
        lean = lambda: leans_on("mk_rows.py", sets["probe"]["asm"], td)
        before, mod = lean(), os.path.join(td, "scripts", "portable.py")
        open(mod, "a", encoding="utf-8").write("\n# x\n")
        moved = lean()
        open(os.path.join(td, "hwprobe", "mk_aes_rows.py"), "a", encoding="utf-8").write("\n# x\n")
        say(before != moved == lean(), "what a set leans on moves with a module that its generator imports, and not with another generator")
        memo = {}
        rows_of(one, td, memo)
        say(len(memo) == 1 and rows_of(one, td, {k: "kept" for k in memo}) == {"probe": "kept"}, "a tree that leans on the same is not asked twice")
    print("✅ harvest_readings selftest" if ok else "⛔ harvest_readings selftest FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
