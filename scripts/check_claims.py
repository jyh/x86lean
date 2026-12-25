#!/usr/bin/env python3
"""Re-derive every published number in `docs/CLAIMS.tsv` and refuse on disagreement.

⛔⛔ WHY.  Measured 2026-09-11 (D202): all seven headline quantities in
`docs/TACAS-PRICING.md` §1 were CORRECT, and **not one stated its denominator**.
Re-deriving them with the obvious command gives 23,352 / 618 / 59 against the
published 18,824 / 616 / 55 — `lean_lines` excludes `Main.lean`'s 4,390 lines and
`design_documents` excludes `docs/seals/`.  I got three of seven wrong and began
writing up "the file is stale by 24%" before holding the method constant across
two shas, which returned identical counts and refuted staleness outright.
⇒ 🔑 ***A CORRECT NUMBER WITH AN UNSTATED DENOMINATOR FAILS REPRODUCTION EXACTLY
LIKE A WRONG ONE, AND FAILS WORSE*** — the author defends it, the reproducer
cannot see the disagreement, and both are right.

⭐ THE FORMAT IS THE FIX, AND THE GATE IS SECONDARY.  `CLAIM-2` named the
precondition: *"the first task is a format, not a gate"*, because the
denominators were PROSE and a gate over prose would have been a third copy of the
same mistake wearing a fix's clothes.  In `CLAIMS.tsv` the denominator **is** the
command, so a claim and its population cannot drift apart — there is no second
register to keep in step.  This script only runs what that file already says.

⛔ THERE IS NO `--update`, DELIBERATELY.  A gate that rewrites its expected values
from the thing it measures is not a gate, it is a recorder that always agrees.
When a number legitimately moves, a human edits the file and the diff carries the
reason.  [[feedback-widening-a-gate-needs-a-second-source]]

⚠️ IT RUNS COMMANDS FROM A DATA FILE, and that is a real property rather than an
oversight: the commands ARE the published derivations, and a reviewer must be able
to read them.  They run from the repo root, are written by this repository, and
travel in its history where any change to one is visible in a diff.

⚖️ WHAT ITS ARMS ESTABLISH (row `LB`, declared not repaired):  **REACHABILITY ONLY, and one
   structural guarantee.** The plants show a wrong value, a failing derivation, an empty
   result, a malformed row and an empty manifest are all caught. **RATE is not established**
   for the population it cannot see: a published number that is in NO row of `CLAIMS.tsv` is
   invisible to this gate at any frequency. ⇒ The guarantee is *every number IN the manifest
   re-derives*; it is NOT *every number the repository publishes is in the manifest*.
   ⇒ 🔑 ***AN INSTRUMENT'S SILENCE IS NOT A MEASUREMENT OF THE THING IT WAS SILENT
     ABOUT*** (row `LB`, 2026-09-11, three seats independently). The remedy the row
     prescribes is DECLARATION, not more arms — most such arms cannot be strengthened,
     and the cost is that a reachability arm's silence gets read as coverage.

⭐ THE SECOND HALF (added 2026-09-12, D216): THE PAPER IS GATED AGAINST THE ROWS.
   A row re-deriving says the MANIFEST is right; it says nothing about the sentence that
   quotes it.  `paper/x86lean-semantics.tex` cites rows inside its `\\src{...}` markers as
   `docs/CLAIMS.tsv[id, id]`, and `check_prose` requires, for each cited id, that its value
   appear in the prose between the previous marker and this one (thousands separators
   allowed), that every cited id exist, and that every row whose `appears_in` names the paper
   be cited somewhere.  ⚠️ SCOPE, declared: a number in the paper with NO manifest citation
   is not checked by this arm, at any rate.  A row asserting a RELATION rather than a value
   (`RELATIONS`) is matched on the sentence that states the relation, and is printed as such.

LANE.  Personal lane.  Reads this repository and runs git over it.
"""
import argparse, os, re, subprocess, sys

import portable

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV = os.path.join(ROOT, "docs", "CLAIMS.tsv")


def rows(path=TSV, strict=False):
    """[(id, value, sha, command, appears_in)]: THE ONE READER of docs/CLAIMS.tsv (D778). A row that has not five fields is
    a `__MALFORMED__` one, which `check` makes a finding; with `strict`, for a caller that has no findings, it stops the run."""
    out, seen = [], {}
    for ln, raw in enumerate(open(path, encoding="utf-8"), 1):
        line = raw.rstrip("\n")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        parts = line.split("\t")
        if parts == ["id", "value", "sha", "command", "appears_in"]:
            continue
        first = seen.setdefault(parts[0].strip(), ln)
        if len(parts) != 5 or first != ln:
            # the line TEXT goes in the `cmd` slot, because that is the slot the
            # finding message reads. (Caught by the selftest when the column count
            # changed from 4 to 5 and this tuple was not re-ordered with it.)
            why = (f"malformed row (needs 5 tab-separated fields, got {len(parts)})" if len(parts) != 5
                   else f"malformed row (the id {parts[0]!r} stands on line {first} too, and one of the two values is not the claim)")
            if strict:
                raise SystemExit(f"⛔ {path}:{ln}: {why}: {line[:60]!r}")
            out.append(("__MALFORMED__", ln, why, line, None))
            continue
        out.append((parts[0], parts[1], parts[2], parts[3], parts[4]))
    return out


def derive(cmd, sha, cwd=ROOT):
    """Run one derivation with $SHA bound to the row's pinned sha."""
    env = dict(os.environ, SHA=sha)
    r = subprocess.run(["bash", "-c", cmd], cwd=cwd, capture_output=True, text=True, env=env)
    return r.returncode, r.stdout.strip(), r.stderr.strip()


def have_commit(sha, cwd=ROOT):
    return subprocess.run(["git", "cat-file", "-e", f"{sha}^{{commit}}"],
                          cwd=cwd, capture_output=True).returncode == 0


PAPER_REL = "paper/x86lean-semantics.tex"
PAPER = os.path.join(ROOT, PAPER_REL)
# A row whose value is an INVARIANT over other rows (a residue of 0) is not quoted as a number;
# the paper states the relation in words, and that sentence is what must sit beside the citation.
RELATIONS = {"p2_ceiling_partition_residue": "The four parts sum to the total"}  # FIVE until the CAV pin 6f85116 (the LOCK part landed)
NUMBER_WORDS = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
                "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen",
                "nineteen", "twenty"]
# ⛔ D233: A FRACTION IS ONE CLAIM, NOT TWO VALUES. Checked as two presences, "three of six failed" satisfied a
# citation of 3 of 9 because the same span said "nine days earlier", and "three of the nine" satisfied 3 of 7 because
# the sentence opened "Seven headline counts". A total row named here must be cited in the SAME marker as its part,
# and the span must carry the phrase "<part> of [the] <total>", digits or words.
PAIRS = {"recheck_d201_total": "recheck_d201_failed",
         "recheck_d214_total": "recheck_d214_failed",
         "recheck_d202_total": "recheck_d202_failed",
         "coverage_rows_total": "coverage_rows_covered",
         "coverage_forms_distinct": "coverage_forms_covered",
         "armstrong_avs_tests": "armstrong_avs_asl_only",
         "cursor_plant_cases": "cursor_plant_fired"}

# ⛔ D234: the same defect for a lone small value — "by 5 lines" was satisfied after a plant changed it to 3, because the
# label count 5 sits in the same span. A row named here must appear inside its phrase; `{v}` is the value (digits or word).
PHRASES = {"fit_max_residual": "by {v} lines",
           # D301: four counts that sit beside other small numbers (16, 64, 88) in their own spans.
           "cursor_walk_prestates": "walk of {v} pre-states",
           "d52_prestates": "over the {v} pre-states",
           "d52_count_over16": "exceeded 16 in {v}",
           "pin_vectors": "of {v} vectors",
           # D302: five counts the prose writes as WORDS, each beside other small numbers in its span.
           "p2_bucket_stalls_pairs": "in {v} mnemonics",
           "p2_shift_divergences": "are another {v}",
           "liblisa_machines": "{v} machines",
           "liblisa_shift_forms": "each of the {v} shifts",
           "x86isa_program_families": "{v} verified program families"}


# ⚠️ D235: a figure QUOTED from another paper keeps that paper's spacing ("over 118 000 different instruction groups"),
# and a comma-only matcher made the quotation uncitable, so it stayed uncited beside a cited copy of the same number.
# A space-grouped form is accepted for values of 1,000 and up, and only where no digit group sits on either side
# ("2 118 000" does not satisfy 118000). Normalised whitespace only; a TeX `~` or `\,` separator is not read, stated.
def _spaced(v):
    if not v.isdigit() or int(v) < 1000:
        return None
    return r"(?<![\d.,])(?<!\d )" + re.escape(f"{int(v):,}".replace(",", " ")) + r"(?![\d]|[.,]\d| \d)"


def _num_alts(v):
    alts = [re.escape(v)]
    if v.isdigit():
        alts.append(re.escape(f"{int(v):,}"))
        if int(v) < len(NUMBER_WORDS):
            alts.append(NUMBER_WORDS[int(v)])
        if _spaced(v):
            alts.append(_spaced(v))
    return "(?:" + "|".join(alts) + ")"


def _src_markers(tex):
    """(start, end, body) for every `\\src{...}`, braces balanced."""
    out, i = [], 0
    while True:
        k = tex.find("\\src{", i)
        if k < 0:
            return out
        j, depth = k + 5, 1
        while j < len(tex) and depth:
            depth += {"{": 1, "}": -1}.get(tex[j], 0)
            j += 1
        out.append((k, j, tex[k + 5:j - 1]))
        i = j


def check_prose(tex, rs, verbose=True):
    """The paper's quoted numbers against the manifest rows its markers cite."""
    import re
    findings, cited = [], set()
    vals = {r[0]: r[1] for r in rs if r[0] != "__MALFORMED__"}
    tex = re.sub(r"(?<!\\)%.*", "", tex)            # a comment is not prose
    prev_end = 0
    for start, end, body in _src_markers(tex):
        span = re.sub(r"\s+", " ", tex[prev_end:start].replace("{,}", ","))
        prev_end = end
        for m in re.finditer(r"docs/CLAIMS\.tsv\[([^\]]*)\]", body):
            for tok in re.split(r"[,\s]+", m.group(1)):
                cid = tok.replace("\\_", "_").strip()
                if not cid:
                    continue
                cited.add(cid)
                if cid not in vals:
                    findings.append(f"prose: `{cid}` is cited in the paper and is NOT a row of the manifest")
                    continue
                if cid in PAIRS:
                    part = PAIRS[cid]
                    marker_ids = {t.replace("\\_", "_").strip() for mm in re.finditer(r"docs/CLAIMS\.tsv\[([^\]]*)\]", body)
                                  for t in re.split(r"[,\s]+", mm.group(1))}
                    if part not in marker_ids or part not in vals:
                        ok, what = False, f"its part `{part}` in the SAME marker (a fraction is one claim)"
                    else:
                        pat = (r"(?<![\w.,])" + _num_alts(vals[part]) + r"\s+of\s+(?:the\s+)?"
                               + _num_alts(vals[cid]) + r"(?![\w]|[.,]\d)")
                        ok = re.search(pat, span, re.I) is not None
                        what = f"the phrase '{vals[part]} of {vals[cid]}'"
                elif cid in PHRASES:
                    pre, post = PHRASES[cid].split("{v}")
                    pat = re.escape(pre) + _num_alts(vals[cid]) + re.escape(post)
                    ok = re.search(pat.replace(r"\ ", r"\s+"), span, re.I) is not None
                    what = f"the phrase {PHRASES[cid].format(v=vals[cid])!r}"
                elif cid in RELATIONS:
                    ok = RELATIONS[cid] in span
                    what = f"the relation {RELATIONS[cid]!r}"
                else:
                    v = vals[cid]
                    cands = {v}
                    if v.isdigit():
                        cands.add(f"{int(v):,}")
                    ok = any(re.search(r"(?<![A-Za-z\d.,])" + re.escape(c) + r"(?![\d]|[.,]\d)", span)
                             for c in cands)
                    if not ok and _spaced(v):
                        ok = re.search(_spaced(v), span) is not None
                    # ⚠️ D232: a small count is written as a WORD in prose ("six routines"), and a digit-only
                    # matcher made every such figure uncitable, so it stayed uncited. Word forms 0-20 are
                    # accepted, whole words only ("seventeen" is not "seven"). The arm stays a PRESENCE check,
                    # and a small word recurs more than a large number does: weaker, and stated.
                    if not ok and v.isdigit() and int(v) < len(NUMBER_WORDS):
                        ok = re.search(r"\b" + NUMBER_WORDS[int(v)] + r"\b", span, re.I) is not None
                    what = f"the value {v}"
                if not ok:
                    findings.append(f"prose: `{cid}` is cited but {what} is NOT in the prose it annotates: "
                                    f"...{span[-120:]!r}")
                elif verbose:
                    kind = "RELATION" if cid in RELATIONS else "value"
                    print(f"  ok  prose {cid:30s} {kind} found beside its citation")
    for cid, _v, _sha, _cmd, where in rs:
        if cid != "__MALFORMED__" and where and where.startswith(PAPER_REL) and cid not in cited:
            findings.append(f"prose: row `{cid}` says it appears in the paper and no marker cites it")
    return findings


def check(path=TSV, cwd=ROOT, verbose=True):
    findings, n = [], 0
    rs = rows(path)
    if not rs:
        # ⛔ A GATE THAT FINDS NO SUBJECT MUST REFUSE. An empty manifest passing
        # silently is the "0 jobs means the file was refused" defect.
        return ["the manifest carries NO claims — a gate with no subject must refuse, not pass"], 0
    for cid, val, sha, cmd, where in rs:
        if cid == "__MALFORMED__":
            findings.append(f"{path}:{val}: {sha}: {cmd[:60]!r}")
            continue
        n += 1
        # ⛔ A PINNED SHA ABSENT FROM THE CLONE IS A FINDING, NEVER A PASS. A
        # depth-1 checkout would otherwise turn every row into a silent skip --
        # the gate reporting clean because it could not look. (CI-1's trap.)
        if not have_commit(sha, cwd=cwd):
            findings.append(f"{cid}: pinned sha {sha} is NOT in this clone -- the derivation could "
                            f"not run. `fetch-depth: 0` is required; this is a REFUSAL, not a pass.")
            continue
        rc, got, err = derive(cmd, sha, cwd=cwd)
        if rc != 0:
            findings.append(f"{cid}: derivation FAILED rc={rc} ({err[:80]})")
        elif got == "":
            findings.append(f"{cid}: derivation printed NOTHING — an empty result is not a value")
        elif got != val:
            findings.append(f"{cid}: published {val!r} but derives {got!r} at {sha}   [{where}]")
        elif verbose:
            print(f"  ok  {cid:22s} {val:>8s}  @{sha}   {where}")
    return findings, n


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--tsv", default=TSV)
    a = ap.parse_args(argv)
    return selftest() if a.selftest else verdict(a.tsv)


@portable.finding_first
def verdict(tsv):
    findings, n = check(tsv)
    if tsv == TSV:
        # the paper is checked against the REAL manifest only; a --tsv plant file is a test of rows
        if not os.path.exists(PAPER):
            findings.append(f"prose: {PAPER_REL} does not exist, and rows name it — refusing, not skipping")
        else:
            findings += check_prose(open(PAPER, encoding="utf-8").read(), rows(tsv))
    if findings:
        prose = findings[0].startswith("prose: ")
        portable.first_line(PAPER_REL if prose else os.path.relpath(tsv, ROOT), findings[0],
                            "Correct the sentence or its row in docs/CLAIMS.tsv" if prose else "Correct the row, and each sentence that quotes it",
                            len(findings) - 1)
        print(f"⛔ check_claims: FAIL — {len(findings)} finding(s) over {n} claim(s)")
        for f in findings:
            print("   " + f)
        return 1
    print(f"check_claims: CLEAN — {n} published claim(s) re-derived and matching")
    return 0


def selftest():
    """Plants in both directions, control first."""
    import tempfile
    red, arms = 0, []

    def arm(name, ok, detail=""):
        nonlocal red
        arms.append(name)
        print(("  v " if ok else "  x ") + name + ("" if ok else f"   {detail}"))
        if not ok:
            red += 1

    print("check_claims --selftest")
    base = open(TSV, encoding="utf-8").read()

    f, n = check(verbose=False)
    # ⛔⛔ THIS ARM READ `n == 7` AND BROKE THE MOMENT I ADDED THE G3 CLAIMS.
    # A count literal here is a gate on a quantity THE WORK CONSUMES — the exact
    # defect D206 was written about, committed again inside the gate D206 is about,
    # by its author, the same day. Every new claim would have demanded a second
    # edit here and the only thing the red could mean is "you published a number".
    # The control's job is "the real manifest re-derives CLEAN"; the empty-manifest
    # case has its own arm below, so `n > 0` is the non-redundant guard.
    arm("control: the real manifest re-derives clean", not f and n > 0, f"{f} n={n}")

    def with_tsv(text):
        fh = tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False, encoding="utf-8")
        fh.write(text); fh.close()
        r = check(fh.name, verbose=False)
        os.unlink(fh.name)
        return r

    # a WRONG published value is caught
    bad = base.replace("lean_lines\t18824", "lean_lines\t99999", 1)
    f, _ = with_tsv(bad)
    arm("PLANT: a wrong published value is caught and BOTH numbers named",
        any("lean_lines" in x and "99999" in x and "18824" in x for x in f), str(f))

    # a derivation that FAILS is caught, not silently skipped
    bad = base.replace("""git show "$SHA":docs/DECISIONS.md | grep -c '^## D[0-9]'""",
                       'git show "$SHA":docs/NO-SUCH-FILE.md', 1)
    f, _ = with_tsv(bad)
    arm("PLANT: a failing derivation is a FINDING, never a skip",
        any("decisions" in x and "FAILED" in x for x in f), str(f))

    # a derivation that prints NOTHING is caught -- an empty result is the shape
    # a silently-broken pipeline produces, and it must not read as a value.
    bad = base.replace("""git ls-tree -r "$SHA" --name-only | grep -cE '^X86/.*\\.lean$'""",
                       "true", 1)
    f, _ = with_tsv(bad)
    arm("PLANT: an EMPTY derivation result is a finding, not a pass",
        any("lean_lib_modules" in x and "NOTHING" in x for x in f), str(f))

    # a malformed row is caught rather than skipped
    f, _ = with_tsv(base + "broken_row_without_tabs\n")
    arm("PLANT: a malformed row is a finding, not silently dropped",
        any("malformed" in x for x in f), str(f))

    # D778: a sixth column was cut off in silence, and the finding named a line of no file.
    f, _ = with_tsv(base + "six\t1\t7bb57ee\techo 1\tREADME.md\tone more\n")
    arm("PLANT: a row of SIX fields is a finding too, with the file and the line",
        any("malformed" in x and f".tsv:{len(base.splitlines()) + 1}: " in x and "got 6" in x for x in f), str(f))

    # D783: only the header's own five words are the header; a claim whose id is `id` was one too, and no finding told it
    f, _ = with_tsv(base + "id\t2\t7bb57ee\techo 3\tREADME.md\n")
    arm("PLANT: a claim with the id `id` is asked like any other", any(x.startswith("id: published '2' but derives '3'") for x in f), str(f))

    # the prose is held against one value for each id, and that was the last one in the file
    for what, row in (("", base.splitlines()[-1]), (", with a blank behind it too", base.splitlines()[-1].replace("\t", " \t", 1))):
        f, _ = with_tsv(base + row + "\n")
        arm("PLANT: an id that stands twice is a finding, with both lines" + what,
            any("malformed" in x and "stands on line" in x for x in f), str(f))

    # ⛔ AN EMPTY MANIFEST MUST REFUSE. A gate with no subject that returns 0 is
    # the "n/n over a subset" defect: complete over nothing.
    f, n0 = with_tsv("# only a comment\nid\tvalue\tsha\tcommand\tappears_in\n")
    arm("⭐ PLANT: an EMPTY manifest REFUSES (a gate with no subject must not pass)",
        bool(f) and n0 == 0, f"{f} n={n0}")

    # ⛔ THE PINNED-SHA REFUSAL, DRIVEN. A depth-1 clone would otherwise make
    # every row a silent skip, and the gate would report clean because it could
    # not look. This arm is why that reads as a REFUSAL instead.
    bad = base.replace("\t7bb57ee\t", "\t" + "0" * 40 + "\t")
    f, _ = with_tsv(bad)
    arm("⭐ PLANT: a pinned sha ABSENT from the clone REFUSES (never a silent pass)",
        bool(f) and all("NOT in this clone" in x for x in f), str(f)[:160])

    # ⛔ AND THE REGRESSION THAT CAUSED THIS REDESIGN: deriving at HEAD instead
    # of the pinned sha. `decisions` grows with ordinary work, so a HEAD-derived
    # row reds on every decision commit -- a chore, not a gate.
    bad = base.replace('git show "$SHA":docs/DECISIONS.md', "git show HEAD:docs/DECISIONS.md", 1)
    f, _ = with_tsv(bad)
    arm("⭐ PLANT: a row that derives at HEAD instead of its pinned sha is caught "
        "(this is the defect that redded the build)",
        any("decisions" in x for x in f), str(f)[:160])

    # D782: a red run says first which file is wrong, how, and what to do; the rows that hold stand below it.
    import contextlib
    import io
    with tempfile.TemporaryDirectory(prefix="x86lean-claimsfirst-") as td:
        said, tsv = io.StringIO(), os.path.join(td, "c.tsv")
        with open(tsv, "w", encoding="utf-8") as fh:
            fh.write("good\t1\t7bb57ee\techo 1\tREADME.md\nwrong\t2\t7bb57ee\techo 1\tREADME.md\n")
        with contextlib.redirect_stdout(said):
            rc = verdict(tsv)
    said = portable.printed(said.getvalue())
    arm("PLANT: the first line of a red run names the file, the cause and the next step, and no line is lost",
        rc == 1 and said[0].startswith(f"FAIL {os.path.relpath(tsv, ROOT)}: wrong: publ")
        and said[0].endswith(". Correct the row, and each sentence that quotes it.") and said[1].startswith("  ok  good") and len(said) == 4, str(said)[:300])

    # ── THE PROSE HALF (D216), control first ─────────────────────────────────
    rs0 = rows(TSV)
    paper = open(PAPER, encoding="utf-8").read()
    f = check_prose(paper, rs0, verbose=False)
    arm("control: the real paper quotes every cited row beside its citation", not f, str(f)[:200])
    cited_n = paper.count("docs/CLAIMS.tsv[")
    arm("control: the paper carries manifest citations at all (a check with no subject must not pass)",
        cited_n > 0, f"citations={cited_n}")
    # ⛔ D250: A PLANT THAT DOES NOT APPLY TESTS NOTHING, AND READS AS A RED ARM FOR THE WRONG REASON -- OR A GREEN ONE.
    # The coverage arm anchored on "covering 500 of the 525"; D250 reworded that sentence, the replace became a no-op,
    # and the arm went red in CI with an empty finding list. Every prose plant below goes through here and refuses first.
    def _plant(old, new):
        assert paper.count(old) >= 1, f"plant anchor {old!r} is absent from the paper -- the arm would test nothing"
        return paper.replace(old, new, 1)

    f = check_prose(_plant("169{,}439", "169{,}440"), rs0, verbose=False)
    arm("PLANT: a number changed in the PROSE is caught, naming the row",
        any("p2_bucket_refuses" in x and "NOT in the prose" in x for x in f), str(f)[:200])
    f = check_prose(_plant("p2\\_bucket\\_refuses", "p2\\_bucket\\_refusez"), rs0, verbose=False)
    arm("PLANT: a citation of an id the manifest lacks is caught",
        any("refusez" in x and "NOT a row" in x for x in f), str(f)[:200])
    f = check_prose(_plant("The four parts sum to the total", "The parts are as stated"),
                    rs0, verbose=False)
    arm("PLANT: deleting the sentence a RELATION row stands for is caught",
        any("p2_ceiling_partition_residue" in x and "the relation" in x for x in f), str(f)[:200])
    extra = rs0 + [("paper_orphan", "7", "d7dbd58", "echo 7", PAPER_REL + " §9")]
    f = check_prose(paper, extra, verbose=False)
    arm("PLANT: a row that names the paper and is cited nowhere is caught (the under-claim direction)",
        any("paper_orphan" in x and "no marker cites it" in x for x in f), str(f)[:200])
    planted = _plant("169{,}439; on 241", "% 169{,}439\nsome; on 241")
    assert planted != paper, "the comment plant did not apply -- the arm would test nothing"
    f = check_prose(planted, rs0, verbose=False)
    arm("PLANT: a value present only in a COMMENT does not satisfy its citation",
        any("p2_bucket_refuses" in x and "NOT in the prose" in x for x in f), str(f)[:200])

    # ── D232: a small value written as a WORD ─────────────────────────────────
    word_rows = [("w_six", "6", "d7dbd58", "echo 6", PAPER_REL + " §0"),
                 ("w_seven", "7", "d7dbd58", "echo 7", PAPER_REL + " §0")]
    f = check_prose("It has six routines.\n\\src{docs/CLAIMS.tsv[w\\_six]}\n", word_rows[:1], verbose=False)
    arm("PLANT (control): a value written as a WORD satisfies its citation", not f, str(f)[:200])
    f = check_prose("It has Six routines.\n\\src{docs/CLAIMS.tsv[w\\_six]}\n", word_rows[:1], verbose=False)
    arm("PLANT: the word is matched regardless of case (a sentence may open with it)", not f, str(f)[:200])
    f = check_prose("It stands at the tag o38-arxiv-v6.\n\\src{docs/CLAIMS.tsv[w\\_six]}\n", word_rows[:1], verbose=False)
    arm("PLANT: a digit inside a name (`v6`) is not the value", any("w_six" in x and "NOT in the prose" in x for x in f), str(f)[:200])
    f = check_prose("It has five routines.\n\\src{docs/CLAIMS.tsv[w\\_six]}\n", word_rows[:1], verbose=False)
    arm("PLANT: a WRONG number word is caught", any("w_six" in x and "NOT in the prose" in x for x in f), str(f)[:200])
    f = check_prose("It has seventeen routines.\n\\src{docs/CLAIMS.tsv[w\\_seven]}\n", word_rows[1:], verbose=False)
    arm("PLANT: a word CONTAINING the value's word (seventeen / seven) does not satisfy it",
        any("w_seven" in x and "NOT in the prose" in x for x in f), str(f)[:200])

    # ── D233: a fraction is checked as ONE phrase ──────────────────────────────
    f = check_prose(_plant("three of nine failed", "three of six failed"), rs0, verbose=False)
    arm("PLANT: a fraction's denominator changed while the same number sits elsewhere in the span ('nine days "
        "earlier') is caught", any("recheck_d201_total" in x for x in f), str(f)[:200])
    f = check_prose(_plant("three of the seven came out", "three of the nine came out"), rs0, verbose=False)
    arm("PLANT: 'three of the nine' does not satisfy 3 of 7 because 'Seven' opens the sentence",
        any("recheck_d202_total" in x for x in f), str(f)[:200])
    f = check_prose(_plant("3 of 9, 3 of 8", "9 of 3, 3 of 8"), rs0, verbose=False)
    arm("PLANT: a SWAPPED fraction (9 of 3) is caught — the presence arm lets a swap through, the pair rule does not",
        any("recheck_d201_total" in x for x in f), str(f)[:200])
    lone = _plant("docs/CLAIMS.tsv[recheck\\_d201\\_failed, recheck\\_d201\\_total]}",
                         "docs/CLAIMS.tsv[recheck\\_d201\\_total]}")
    assert lone != paper, "the lone-total plant did not apply -- the arm would test nothing"
    f = check_prose(lone, rs0, verbose=False)
    arm("PLANT: a total cited WITHOUT its part in the same marker is caught",
        any("recheck_d201_total" in x and "SAME marker" in x for x in f), str(f)[:200])

    # The anchor read "500 of the 525" until 2026-10-14: the eb4d609 re-pin made the prose "504 of the 525", and the
    # plant refused (rightly) as absent, so this arm was RED at that head until re-anchored here.
    f = check_prose(_plant("504 of the 525", "525 of the 504"), rs0, verbose=False)
    arm("PLANT: D231's declared limit, closed — a swapped COVERAGE fraction (525 of the 500) is caught",
        any("coverage_rows_total" in x for x in f), str(f)[:200])

    f = check_prose(_plant("by 5 lines", "by 3 lines"), rs0, verbose=False)
    arm("PLANT: a small value bound to its PHRASE ('by 5 lines' -> 'by 3') is caught though 5 recurs in the span",
        any("fit_max_residual" in x for x in f), str(f)[:200])

    # ── D235: a quotation's own spacing, and an external fraction ──────────────
    f = check_prose(_plant("with over 118 000 different", "with over 181 000 different"), rs0, verbose=False)
    arm("PLANT: the QUOTED space-grouped figure ('118 000' -> '181 000') is caught, naming the row",
        any("liblisa_groups" in x and "NOT in the prose" in x for x in f), str(f)[:200])
    sp_row = [("sp_big", "118000", "d7dbd58", "echo 118000", PAPER_REL + " §0")]
    f = check_prose("over 118 000 groups\n\\src{docs/CLAIMS.tsv[sp\\_big]}\n", sp_row, verbose=False)
    arm("PLANT (control): a space-grouped value satisfies its citation", not f, str(f)[:200])
    f = check_prose("over 2 118 000 groups\n\\src{docs/CLAIMS.tsv[sp\\_big]}\n", sp_row, verbose=False)
    arm("PLANT: a space-grouped value INSIDE a longer group ('2 118 000') does not satisfy it",
        any("sp_big" in x for x in f), str(f)[:200])
    f = check_prose("over 118 000 000 groups\n\\src{docs/CLAIMS.tsv[sp\\_big]}\n", sp_row, verbose=False)
    arm("PLANT: a space-grouped PREFIX of a longer group ('118 000 000') does not satisfy it",
        any("sp_big" in x for x in f), str(f)[:200])
    # Re-anchored 2026-11-15: the Armstrong sentence this arm planted into was cut for the CAV page limit (11-14), so its
    # anchor was absent and the arm refused to run; the same PAIR shape is planted into a fraction the paper still prints.
    f = check_prose(_plant("504 of the 525", "525 of the 504"), rs0, verbose=False)
    arm("PLANT: the roster's fraction SWAPPED ('525 of the 504') is caught — both values stay present, only the PAIR sees it",
        any("coverage_rows_total" in x for x in f), str(f)[:200])

    print(f"\n  arms={len(arms)} red={red}")
    return 1 if red else 0


if __name__ == "__main__":
    sys.exit(main())
