#!/usr/bin/env python3
"""O114: the vacuity census and gate for x86lean, PORTED from salt (docs/DECISIONS.md D518).

PORT. The source is salt main 81be81c1's `scripts/vacuity_census.py` with its two templates (Apache-2.0,
the same owner: PROVENANCE.md item 4). The verdict logic and the plants are salt's, unedited, and so are the
self-test's arms, to which the port adds one (the corpus arm, below). What changed, every hunk named in D518:
the CORPUS is the three libraries `X86`, `X86Native` and `Tests` (salt's is `Salt`), so the template imports
three modules and its module-prefix test reads three prefixes, and a template that does not carry each import
exactly once is refused; `--no-salt` / `--with-salt` are `--no-corpus` / `--with-corpus`; every Lean
elaboration goes through `scripts/lean_route.py` (this repository's one door; `check_lean_route.py` refuses a
bare `lake`); the temporary directories carry this repository's `x86lean-` prefix (`kernel_cost.py`'s
convention arm); the witness hint closes a side goal with `decide` (x86lean has no mathlib, so no
`norm_num`); the hash-collision limit prints its odds from the list's own row count (salt's text typed its
count); and the prose that named `Salt` names the corpus. The Lean tool's namespace keeps salt's name
(`SaltVacuity`).

A theorem is VACUOUS when its hypotheses can never all hold; the kernel accepts it like any other.
This tool measures the corpus and gates new work in two tiers (design: METHODS §III.3 item 3, and
the O114 design note):

  TIER B, at the theorem: a NEW theorem that carries a hypothesis (a `Prop` binder, a `Subtype`
    binder, or a binder of an uninhabited proof-carrying structure) must be USED by some other
    declaration. A witness is such a use:
        theorem T_witness : <T's conclusion at x₀> := T x₀ (by decide)
    An `example` is not a witness: it leaves nothing in the environment. A theorem without a use is green only with a
    row of its own: in the adoption list, which is that debt and nothing else and only shrinks, or in
    `scripts/vacuity/DECLARED-UNUSED.tsv`, with a reason and a reader (D668).
  TIER A, at the definition: every BUNDLE used as a hypothesis head (a corpus definition, structure
    or class whose type ends in `Prop`, or a corpus structure or class with a proof field) must have
    an unconditional inhabitant (`theorem B_sat : B p₀`, `def s₀ : S := …`, `∃ s : S, …`), or a row
    in `scripts/vacuity/DECLARED-OPEN.tsv`, or a row in the baseline list with its body unchanged;
    and no unconditional refutation (`¬ B p₁`) may match a hypothesis use at its parameters.

Subcommands:
  census --out PREFIX [--plants] [--no-corpus]
      Elaborate `scripts/vacuity/Census.lean.in` against the built environment; write
      PREFIX-theorems.tsv and PREFIX-bundles.tsv. Through `scripts/lean_route.py`: the fleet's
      wrapper where one sits beside the checkout, bare lake on a CI runner. The route is printed.
  gate --head PREFIX [--base PREFIX] [--report-only] [--base-ref REF]
      Read a census at the head and print every verdict. NEW = a theorem without a use that no row of
      scripts/vacuity/baseline-theorems.tsv stands for (and whose statement the base census, --base, has not).
      A row of a list that exempts nothing is a finding too. Exit 1 on a RED (0 under --report-only), 2 when an
      input cannot be read or the head census does not look like this corpus (no rows, or under half
      of the theorems that this tree names: UNMEASURED, never GREEN).
  baseline --from PREFIX --commit SHA
      Write the baseline files from a census at master. The adoption exempts the existing
      corpus (salt's 2026-12-01 rule, carried with the port); after that the files only SHRINK
      (the gate's --base-ref arm checks it).
  prune --from PREFIX
      Delete the theorem list's rows that exempt nothing in a census of the whole tree, and no other row.
  nested-baseline / gated-baseline --from PREFIX --commit SHA
      Write a report-only arm's baseline from a census, born green: the nested arm (bundles used only
      inside a conclusion) and the gated arm (bundles asserted only behind a Prop binder or under ∃/∧).
  plants [--with-corpus]
      Red first: census the planted controls (scripts/vacuity/Plants.lean.in) and gate them against
      a constructed base; every designed verdict must come back, each RED at its own plant.
  selftest
      The gate's logic on synthetic tables, no Lean: each red arm fires on its plant, and a mutant
      of each arm is caught.
"""

from __future__ import annotations

import argparse
import collections
import csv
import glob
import os
import re
import resource
import signal
import subprocess
import time
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VDIR = os.path.join(ROOT, "scripts", "vacuity")
TEMPLATE = os.path.join(VDIR, "Census.lean.in")
PLANTS = os.path.join(VDIR, "Plants.lean.in")
REGISTRY = os.path.join(VDIR, "DECLARED-OPEN.tsv")
BL_THMS = os.path.join(VDIR, "baseline-theorems.tsv")
UNUSED = os.path.join(VDIR, "DECLARED-UNUSED.tsv")
BL_BUNS = os.path.join(VDIR, "baseline-bundles.tsv")
BL_NESTED = os.path.join(VDIR, "baseline-nested.tsv")
BL_GATED = os.path.join(VDIR, "baseline-gated.tsv")
# The corpus: the libraries whose declarations are censused, each imported by one `import` line of the template
# (`--no-corpus` removes those lines; a template missing one is refused). The template's module-prefix test
# (`isOurs`) names the same three; `cmd_selftest` checks that the two lists agree, and that lakefile.toml's
# `[[lean_lib]]` names are these three (a fourth library would otherwise sit outside the census, nothing red).
CORPUS = ("X86", "X86Native", "Tests")

LIMITS = """LIMITS (printed with every verdict):
  - Satisfiability at one point, not non-degeneracy: a witness at a degenerate point passes. The
    SINGLE lines below name the bundles whose only producer is one inhabitant at one point, each
    with how many of its uses are at closed arguments: a closed use names its point, which a reader
    can compare with the inhabitant's; the gate does not compare them. The ONE-POINT lines name the
    bundles green by one unconditional inhabitant that ALSO have conditional producers: the census
    does not discharge those producers' hypotheses, so Tier A read one point there too.
  - Data binders are assumed inhabited, except a corpus structure or class with a proof field, whose
    inhabitation is MEASURED (a closed declaration of it, `∃ x : S, …`, `Nonempty S`, or through
    another inhabited one). An empty data type of any other origin (an inductive with no constructor,
    a structure whose only proof hides inside a function field) is unseen.
  - "Used" is not "satisfiable": a vacuous theorem used by another vacuous theorem passes Tier B;
    Tier A cuts that chain at the bundles.
  - Tier A reads a hypothesis's HEAD (after leading data binders): two satisfiable bundles that are
    jointly empty (`B₁ x ∧ B₂ x`) pass; that case stays with review.
  - A refutation matches only by its own data binders (wildcards) and equal closed arguments; an
    open compound argument (`¬ B (n + 1)`) is not matched. A binder repeated in a refutation
    (`¬ R n n`) does not match a use whose arguments there are numerals of one characteristic-zero type
    with different values (`R 3 4`); any other pair, open (`R x y`), closed but not decided (`R 3 (2 + 1)`)
    or in a type like `ZMod n`, still matches: a false RED A2, never a missed one.
  - The telescope unfolds corpus definitions (an `abbrev` included) and a leading `let`, never a core
    definition: `s ⊆ t` reads as a conclusion. It stops after 8 unfolding steps: a
    hypothesis behind a chain of 9 definitions is not read, and the theorem is judged by the binders
    found before it (planted at 8 and at 9).
  - Bundles are corpus definitions, structures and classes whose type ends in `Prop`, and corpus
    structures and classes with a proof field; a `Prop` inductive that is not a structure is not
    counted, and a proof-carrying structure has no refutation form (`IsEmpty S` is not read).
  - Generated theorems are not censused: `congr_simp`, `hcongr_<n>`, a constructor's `inj`, `injEq`
    and `sizeOf_spec`, a definition's equation lemmas, and structure projections.
  - The statement hash is `Expr.hash`, 32 bits: a renamed constant inside a statement changes it, and so may a
    toolchain change, for every row at once. A listed theorem whose hash moved is RED as RESTATED, and its row
    as one that exempts nothing.
  - A row of the theorem list stands for ONE theorem without a use that has the row's statement: the one it
    names, or, where that one is gone or has a use, another (a rename). The same statement a second time is
    asked for a use.
  - A listed bundle is exempt while its body hash is the listed one, and the ratchet refuses a
    re-pinned or blanked hash (`--allow-repin REASON` for a toolchain regeneration, printed per
    row) and a list without the `bodyHash` column when the base's list has it (not lifted by
    --allow-repin); more uses of it are printed (GROWN), not gated. That a pull request did not
    re-pin a hash or drop the column is the ratchet's, so only a run with --base-ref checks it.
  - With --base, a theorem whose statement the base census holds is asked for nothing, also on the day it loses
    its last use. ci.yml gives none, so there a lost use reads as a new theorem without one.
  - That the census is one of this corpus is a floor: it holds half of the theorems that this tree names (the
    list, and the `X` of each `theorem X_used` or `X_witness` in Tests/TheoremsUsed*.lean), by their last names.
  - "Not vacuous, but practically so" has no gate (salt's ruling, 2026-12-01, carried with the port):
    an instance goes to the owner."""


# ---------------------------------------------------------------- reading tables

def read_tsv(path: str) -> list[dict[str, str]]:
    with open(path, encoding="utf-8") as f:
        lines = [ln for ln in f if ln.strip() and not ln.startswith("#")]
    # no quoting: Lean writes none, and a quoted cell could hold a line break, so a line of its own in what the gate prints
    return list(csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE))


def read_census(prefix: str) -> tuple[list[dict], list[dict]]:
    thms = read_tsv(prefix + "-theorems.tsv")
    buns = read_tsv(prefix + "-bundles.tsv")
    for r in thms:
        for k in ("nProp", "nSub", "nStr", "hidden", "uses"):
            r[k] = int(r.get(k) or 0)
    for r in buns:
        for k in ("arity", "uses", "usesClosed", "inhU", "inhC", "refU", "alarms"):
            r[k] = int(r[k])
        # the nested arm's columns: a census older than the arm has none, and the key stays ABSENT so the arm
        # reads UNMEASURED there (a reader takes 0 by .get); a present column reads as an int
        for k in ("usesNested", "alarmsNested"):
            if k in r:
                r[k] = int(r[k] or 0)
        # the gated arm's column, by the same rule: absent stays absent (the arm reads UNMEASURED there)
        if "usesGated" in r:
            r["usesGated"] = int(r["usesGated"] or 0)
    return thms, buns


def read_bl_nested(path: str) -> dict[str, dict] | None:
    """The nested arm's baseline (bundle -> row), or None when the file does not exist."""
    if not os.path.exists(path):
        return None
    return {r["bundle"]: r for r in read_tsv(path)}


def nested_report(head_buns, registry, bl_nested):
    """THE NESTED ARM (O114, helm XF 2026-12-03), REPORT-ONLY: a bundle used as a hypothesis ONLY inside a
    theorem's conclusion (an antecedent under a leading `∃` or a top-level `∧`) is asked for nothing by Tier A,
    which reads binders. Listed: NEW = such a bundle with no unconditional inhabitant, no DECLARED-OPEN row and no
    baseline row; ALARM = a nested use that a refutation matches at its parameters (the vacuous shape, e.g. an
    empty supply); STALE = a baseline row whose bundle is inhabited, used as a binder, or no longer nested.
    Never gates: the caller prints it beside the verdict and the exit code ignores it."""
    bl = bl_nested or {}
    only = [b for b in head_buns if b.get("usesNested", 0) > 0 and b["uses"] == 0]
    new = sorted((b["bundle"], b["usesNested"], b.get("sampleNested", "")) for b in only
                 if b["inhU"] == 0 and b["bundle"] not in registry and b["bundle"] not in bl)
    listed = sorted(b["bundle"] for b in only if b["bundle"] in bl)
    alarms = sorted((b["bundle"], b["alarmsNested"], b.get("sampleNested", "")) for b in head_buns
                    if b.get("alarmsNested", 0) > 0 and b["bundle"] not in bl)
    by = {b["bundle"]: b for b in head_buns}
    stale = []
    for name in sorted(bl):
        b = by.get(name)
        if b is None or b.get("usesNested", 0) == 0:
            stale.append((name, "no nested use at the head"))
        elif b["uses"] > 0:
            stale.append((name, "now also used as a binder: Tier A reads it"))
        elif b["inhU"] > 0 and b.get("alarmsNested", 0) == 0:
            stale.append((name, f"now inhabited ({b['sampleInh']})"))
    return {"only": len(only), "new": new, "listed": listed, "alarms": alarms, "stale": stale}


def gated_report(head_buns, registry, bl_gated):
    """THE GATED ARM (O114 row 464, helm ledger 123), REPORT-ONLY: `hypHead` reads a hypothesis's head through its
    leading DATA binders only, so a bundle asserted behind a Prop binder (`∀ x, P x → B x`) or under `∃`/`∧`
    (`∃ y, B y`), binder or nested, is asked for nothing. Listed: NEW = a bundle whose EVERY hypothesis use is gated
    (no direct use, no nested use), with no unconditional inhabitant, no DECLARED-OPEN row and no baseline row;
    STALE = a baseline row whose bundle is inhabited, now read directly or nested, or no longer gated. No alarm: a
    refutation of `B` refutes `∀ x, P x → B x` only where `P` holds. Never gates."""
    bl = bl_gated or {}
    only = [b for b in head_buns if b.get("usesGated", 0) > 0 and b["uses"] == 0 and b.get("usesNested", 0) == 0]
    new = sorted((b["bundle"], b["usesGated"], b.get("sampleGated", "")) for b in only
                 if b["inhU"] == 0 and b["bundle"] not in registry and b["bundle"] not in bl)
    listed = sorted(b["bundle"] for b in only if b["bundle"] in bl)
    by = {b["bundle"]: b for b in head_buns}
    stale = []
    for name in sorted(bl):
        b = by.get(name)
        if b is None or b.get("usesGated", 0) == 0:
            stale.append((name, "no gated use at the head"))
        elif b["uses"] > 0 or b.get("usesNested", 0) > 0:
            stale.append((name, "now also read directly or nested: Tier A or the nested arm reads it"))
        elif b["inhU"] > 0:
            stale.append((name, f"now inhabited ({b['sampleInh']})"))
    return {"only": len(only), "new": new, "listed": listed, "stale": stale}


def read_registry(path: str) -> dict[str, dict]:
    if not os.path.exists(path):
        return {}
    rows = read_tsv(path)
    out = {}
    for r in rows:
        b = (r.get("bundle") or "").strip()
        if not b:
            continue
        if not (r.get("source") or "").strip() or not (r.get("nondegeneracy") or "").strip():
            raise ValueError(f"DECLARED-OPEN row for {b} lacks a source or a non-degeneracy note")
        out[b] = r
    return out


def read_unused(path: str) -> dict[str, dict]:
    """D668: the theorems declared to have no use, by the census's `name` column (a private one with its `_private.<module>.0.` prefix, so that a row stands
    for one theorem). A row with no theorem, reason or reader is refused, and so are a second row for one theorem, a row that has not four cells,
    another header and a file that is not there."""
    out = {}
    if not os.path.exists(path):
        raise ValueError(f"the list of theorems declared to have no use is not there: {path}")
    with open(path, encoding="utf-8") as f:
        head = next((ln.rstrip("\n") for ln in f if ln.strip() and not ln.startswith("#")), "")
    if head.split("\t") != ["theorem", "reason", "reader", "date"]:
        raise ValueError(f"the list of theorems declared to have no use has another header: {head[:80]!r}")
    for r in read_tsv(path):
        name = (r.get("theorem") or "").strip()
        if not (name and (r.get("reason") or "").strip() and (r.get("reader") or "").strip()):
            raise ValueError(f"DECLARED-UNUSED row for {name or 'NO THEOREM'} lacks a reason or a reader")
        if name in out or None in r or None in r.values():
            raise ValueError(f"DECLARED-UNUSED row for {name}: the theorem has a row already, or the row has not the header's four cells")
        out[name] = r
    return out


def read_listed(path: str) -> list[tuple[str, str]]:
    """The adoption list's rows, (statement hash, name)."""
    rows = [(r["tyHash"], r["name"]) for r in read_tsv(path)] if os.path.exists(path) else []
    if not all(h and n for h, n in rows):
        raise ValueError(f"a row of the theorem list has no hash or no name: {path}")
    return rows


def last(name: str) -> str:
    return name.split(".")[-1]


def tree_names(root: str, listed: list[tuple[str, str]]) -> set[str]:
    """The last names of theorems that this tree says it has: the listed ones, and X for each `theorem X_used` or `X_witness` of Tests/TheoremsUsed*.lean. The
    list shrinks as those files grow. They only tell whether a census is one of this corpus (half of them are in it) and judge no theorem, so the
    text is not read as Lean reads it: a name in a comment does no harm."""
    out = {last(n) for _h, n in listed}
    for f in glob.glob(os.path.join(root, "Tests", "TheoremsUsed*.lean")):
        with open(f, encoding="utf-8") as fh:
            out |= {last(n) for n in re.findall(r"\b(?:theorem|lemma)\s+(\S+)_(?:used|witness)\b", fh.read())}
    return out


def foreign(head_thms, head_buns, names: set[str]) -> str:
    """Why this is no census of this corpus, or "" when it is one: it has rows, and holds half of the theorems that the tree names."""
    held = len(names & {last(r["user"]) for r in head_thms})
    print(f"vacuity: coverage: the census holds {held} of the {len(names)} theorems that this tree names (the list, and Tests/TheoremsUsed*.lean)")
    if head_thms and head_buns and names and held * 2 >= len(names):
        return ""
    return ("the census has no rows, or holds under half of the theorems that this tree names, or the tree names none: it is not a census of this "
            "corpus (a wrong tree, --no-corpus, or a run that read nothing)")


def settle(listed: list[tuple[str, str]], head_thms) -> tuple[set[str], list[tuple[str, str]]]:
    """Each row of the theorem list and the ONE theorem without a use that it stands for: one with the row's statement, the one it names first, then (a
    rename) another. Returns the theorems that have a row, by the census's `name`, and the rows left over. Such a row exempts nothing today and hides
    the day its theorem loses its use, so the gate refuses it."""
    idle: dict[str, list] = {}
    for r in head_thms:
        if r["class"] in HYP_CLASSES and r["uses"] == 0:
            idle.setdefault(r["tyHash"], []).append(r)
    has, spare = set(), listed
    for by_name in (True, False):
        rows, spare = spare, []
        for h, n in rows:
            r = next((r for r in idle.get(h, []) if r["name"] not in has and (r["user"] == n or not by_name)), None)
            if r is None:
                spare.append((h, n))
            else:
                has.add(r["name"])
    return has, spare


def read_bl_bundles(path: str) -> dict[str, dict]:
    """The listed bundles, by name; each row carries its listed `uses` and `bodyHash` (empty: not pinned)."""
    if not os.path.exists(path):
        return {}
    return {r["bundle"]: r for r in read_tsv(path)}


HYP_CLASSES = ("H", "SUB", "STR")


# ---------------------------------------------------------------- the gate

def evaluate(head_thms, head_buns, ref_hashes, registry, bl_bundles, unused=None, listed=()):
    """Pure verdict logic. Returns a dict of lists; every list is printed by the caller. `ref_hashes` are the statements of a base census."""
    red_b, unread, unused = [], [], unused or {}
    has_row, dead_rows = settle(list(listed), head_thms)
    for r in head_thms:
        if r["class"] == "FAIL":
            unread.append(r)
        elif r["class"] in HYP_CLASSES and r["uses"] == 0 and r["tyHash"] not in ref_hashes and r["name"] not in has_row and r["name"] not in unused:
            red_b.append(r)
    idle = {r["name"] for r in head_thms if r["class"] in HYP_CLASSES and r["uses"] == 0}
    here = {r["tyHash"] for r in head_thms}
    # a row of a list that exempts nothing, by its list: a finding each, for what it would hide later
    stale_thms = [(n, f"{'it has a use, or another row' if h in here else 'no theorem here has its statement'}") for h, n in dead_rows]
    stale_unused = [(n, "it has a use, or it is no theorem with a hypothesis at this head") for n in sorted(set(unused) - idle)]
    red_a1, red_a2, stale_reg, stale_bl, grown = [], [], [], [], []
    used = {}
    for b in head_buns:
        used[b["bundle"]] = b
        if b["alarms"] > 0:
            red_a2.append(b)
        if b["uses"] > 0 and b["inhU"] == 0 and b["bundle"] not in registry:
            listed = bl_bundles.get(b["bundle"])
            if listed is None:
                red_a1.append(b)
            elif (listed.get("bodyHash") or "") not in ("", str(b.get("bodyHash", ""))):
                red_a1.append({**b, "why": f"its body changed since the baseline (listed {listed['bodyHash']}, "
                                           f"now {b.get('bodyHash', '')})"})
            elif (listed.get("uses") or "").isdigit() and b["uses"] > int(listed["uses"]):
                grown.append((b["bundle"], int(listed["uses"]), b["uses"]))
    for name in sorted(registry):
        b = used.get(name)
        if b is None or b["uses"] == 0:
            stale_reg.append((name, "not used as a hypothesis at the head"))
        elif b["inhU"] > 0:
            stale_reg.append((name, f"now inhabited ({b['sampleInh']})"))
    for name in sorted(bl_bundles):
        b = used.get(name)
        if b is None or b["uses"] == 0:
            stale_bl.append((name, "not used as a hypothesis at the head"))
        elif b["inhU"] > 0:
            stale_bl.append((name, f"now inhabited ({b['sampleInh']})"))
    # a parametrised bundle used as a hypothesis whose ONLY producer is one unconditional inhabitant: Tier A
    # read that one point for it and nothing else (disclosed with the verdict, never gated; no degeneracy judged)
    single = sorted((b["bundle"], b["module"], b["sampleInh"], b["usesClosed"], b["uses"]) for b in head_buns
                    if b["arity"] > 0 and b["uses"] > 0 and b["inhU"] == 1 and b["inhC"] == 0)
    # the same, where conditional producers exist too: their hypotheses are not discharged by the census,
    # so the one inhabitant is still the only point Tier A read (disclosed, never gated)
    one_point = sorted((b["bundle"], b["module"], b["sampleInh"], b["inhC"], b["usesClosed"], b["uses"])
                       for b in head_buns
                       if b["arity"] > 0 and b["uses"] > 0 and b["inhU"] == 1 and b["inhC"] > 0)
    return {"red_b": red_b, "unread": unread, "red_a1": red_a1, "red_a2": red_a2,
            "stale_reg": stale_reg, "stale_bl": stale_bl, "grown": grown, "single": single,
            "one_point": one_point, "stale_unused": stale_unused, "stale_thms": stale_thms}


def ratchet(base_ref: str, paths: tuple[str, str] = (BL_THMS, BL_BUNS), allow_repin: str | None = None, root: str = ROOT) -> list[str]:
    """The baseline files only shrink: keys in the files the gate READ that are absent from the
    committed lists at base_ref are RED. Each read file is compared with the committed list at the
    default path, whatever path the gate was given."""
    added = []
    for path, home in zip(paths, (BL_THMS, BL_BUNS)):
        rel = os.path.relpath(home, ROOT)
        default = os.path.join(root, rel)
        ok = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "--quiet", f"{base_ref}^{{commit}}"],
                            capture_output=True, text=True)
        if ok.returncode != 0:
            added.append(f"{rel}: the base ref {base_ref} does not resolve")
            continue
        p = subprocess.run(["git", "-C", root, "show", f"{base_ref}:{rel}"], capture_output=True, text=True)
        if p.returncode != 0:
            # the base is a real commit and the file is not in it: this range INTRODUCES the list
            print(f"INTRODUCED {rel}: absent at {base_ref}, so this range writes the first list (not a ratchet red)")
            continue
        # the KEY is the first column (a statement hash, a bundle name); the other columns are
        # information (uses, conditional inhabitants) and may change without the list growing. Rows are COUNTED: a
        # row stands for one theorem, so a second row with a listed statement is growth
        old = collections.Counter(ln.split("\t")[0] for ln in p.stdout.splitlines() if ln and not ln.startswith("#"))
        try:
            with open(path, encoding="utf-8") as f:
                new = [ln.rstrip("\n") for ln in f if ln.strip() and not ln.startswith("#")]
        except OSError as e:
            added.append(f"{os.path.relpath(path, root)}: cannot be read ({e})")
            continue
        shown = rel if os.path.abspath(path) == default else f"{os.path.relpath(path, root)} (read in place of {rel})"
        for ln in new:
            old[ln.split("\t")[0]] -= 1
            if old[ln.split("\t")[0]] < 0:
                added.append(f"{shown}: a key added since {base_ref} (or one that {base_ref} has pruned since this branch left it: read the diff of the list alone first): {ln[:160]}")
        # a kept bundle's body hash is a PIN: a pull request that changes the body may not re-pin it
        if home == BL_BUNS:
            olines = [ln for ln in p.stdout.splitlines() if ln.strip() and not ln.startswith("#")]
            ohdr = olines[0].split("\t") if olines else []
            nhdr = new[0].split("\t") if new else []
            # the PIN'S COLUMN is part of the pin: a list that drops or renames it reads every row as
            # unpinned, so when the base list has the column, a read list with any row must have it too
            # (exact name); --allow-repin does not lift this, since a regeneration writes the column
            if "bodyHash" in ohdr and "bodyHash" not in nhdr and len(new) > 1:
                added.append(f"{shown}: the bodyHash column is gone (the list at {base_ref} has it; the header "
                             f"read is {'|'.join(nhdr)[:120]}), so every pin would read as unpinned")
            elif "bodyHash" in ohdr and "bodyHash" in nhdr:
                oi, ni = ohdr.index("bodyHash"), nhdr.index("bodyHash")
                pins = {c[0]: c[oi] for c in (ln.split("\t") for ln in olines[1:]) if len(c) > oi}
                for c in (ln.split("\t") for ln in new[1:]):
                    was, now = pins.get(c[0], ""), (c[ni] if len(c) > ni else "")
                    if was and now != was:
                        msg = f"{shown}: {c[0]} re-pinned since {base_ref} (bodyHash {was} -> {now or 'blank'})"
                        if allow_repin:
                            print(f"REPIN  {msg} (allowed: {allow_repin})")
                        else:
                            added.append(msg)
    return added


def witness_template(r: dict) -> str:
    u = r["user"].split(".")[-1]
    return f"theorem {u}_witness : <its conclusion at a concrete point> := {r['user']} <args> (by decide)"


def cmd_gate(a) -> int:
    """rc 1 is a finding and nothing else: Python ends with 1 on a traceback too, so whatever fails in here is UNMEASURED, rc 2."""
    try:
        return judge(a)
    except Exception as e:  # noqa: BLE001
        import traceback
        traceback.print_exc()
        print(f"vacuity gate: UNMEASURED: the gate itself failed: {type(e).__name__}: {e}")
        return 2


def judge(a) -> int:
    """The gate. Its verdict is its LAST line, so a reader of that line never takes a verdict from a gate that failed after it (ci.yml reads that one)."""
    try:
        head_thms, head_buns = read_census(a.head)
        ref, reference = set(), ""
        if a.base:
            base_thms, _ = read_census(a.base)
            ref = {r["tyHash"] for r in base_thms}
            reference = f" + base census {a.base} ({len(base_thms)} rows)"
        listed = read_listed(a.baseline_theorems)
        registry = read_registry(a.registry)
        bl_buns = read_bl_bundles(a.baseline_bundles)
        unused = read_unused(a.unused)
        nested_path, gated_path = getattr(a, "baseline_nested", BL_NESTED), getattr(a, "baseline_gated", BL_GATED)
        bl_nested, bl_gated = read_bl_nested(nested_path), read_bl_gated(gated_path)
        names = tree_names(a.root, listed)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity gate: UNMEASURED: cannot read an input: {f'a table has no column {e}' if isinstance(e, KeyError) else e}")
        return 2
    print(f"vacuity gate: head {a.head}; reference: the list ({len(listed)} rows, {os.path.relpath(a.baseline_theorems, ROOT)}){reference}")
    print(f"vacuity gate: {len(head_thms)} theorem rows, {len(head_buns)} bundle rows, "
          f"{len(registry)} DECLARED-OPEN rows, {len(bl_buns)} baselined bundles")
    # a census that read nothing, or another tree, is never GREEN
    why = foreign(head_thms, head_buns, names)
    if why:
        print(f"vacuity gate: UNMEASURED: {why}")
        return 2
    if a.base_ref and subprocess.run(["git", "-C", a.root, "rev-parse", "--verify", "--quiet", f"{a.base_ref}^{{commit}}"], capture_output=True).returncode != 0:
        print(f"vacuity gate: UNMEASURED: the base ref {a.base_ref} does not resolve, so whether the lists grew cannot be read")
        return 2
    v = evaluate(head_thms, head_buns, ref, registry, bl_buns, unused, listed)
    bl_names = {n for _h, n in listed}
    for r in v["red_b"]:
        # D668: a listed theorem whose statement has another hash now (a new field of the state gives one to every record update) is not a new one
        kind = (f"a RESTATED {r['class']} theorem (its name is on the adoption list, with another statement hash)" if r["user"] in bl_names
                else f"a new {r['class']} theorem")
        print(f"RED B  {r['user']} ({r['module']}): {kind} with no use. USE it at a point where it says something: the gate reads that\n"
              f"         there is a use, and a reader has to look at the value. E.g.\n         {witness_template(r)}\n"
              f"         or, for one that has none on purpose, a row for {r['name']} in {os.path.relpath(a.unused, ROOT)} with a reason and a reader")
    if unused:
        print(f"vacuity gate: {len(unused)} theorem(s) DECLARED to have no use, each with a reason and a reader: {', '.join(sorted(unused))}")
    for b in v["red_a1"]:
        why = b.get("why") or "no DECLARED-OPEN row, no baseline row"
        print(f"RED A1 {b['bundle']} ({b.get('kind', 'DEF')}, {b['module']}): used as a hypothesis {b['uses']}x "
              f"(e.g. {b['sampleUse']}), no unconditional inhabitant; {why}. Add `theorem …_sat : {b['bundle']} <p₀>` "
              f"(for a structure: a closed `def` of it, or `∃ s : {b['bundle']}, …`) or a row in "
              f"{os.path.relpath(a.registry, ROOT)}")
    for b in v["red_a2"]:
        print(f"RED A2 {b['bundle']} ({b['module']}): {b['alarms']} hypothesis use(s) refuted AT THEIR PARAMETERS "
              f"(e.g. {b['sampleAlarm']} against {b['sampleRef']}): every theorem on such a use is vacuous")
    for r in v["unread"]:
        print(f"RED U  {r['user']} ({r['module']}): the census could not read its telescope, so it cannot be judged")
    # a row that exempts nothing hides the day its theorem loses its use, or its bundle its inhabitant: the list is what is open and nothing else
    idle_rows = [(what, *x) for what, key in (("baseline theorem", "stale_thms"), ("DECLARED-UNUSED", "stale_unused"), ("DECLARED-OPEN", "stale_reg"),
                                              ("baseline bundle", "stale_bl")) for x in v[key]]
    for what, name, why in idle_rows:
        print(f"RED L  {what} {name}: {why}. Its row exempts nothing: delete it")
    if v["stale_thms"]:
        print(f"         (`vacuity_census.py prune --from {a.head}` deletes the theorem list's {len(v['stale_thms'])})")
    for name, was, now in v["grown"]:
        print(f"GROWN  baseline bundle {name}: {was} hypothesis uses listed, {now} at the head (reported, not gated)")
    nred = len(v["red_b"]) + len(v["red_a1"]) + len(v["red_a2"]) + len(v["unread"]) + len(idle_rows)
    added = []
    if a.base_ref:
        added = ratchet(a.base_ref, (a.baseline_theorems, a.baseline_bundles), a.allow_repin, a.root)
        for ln in added:
            print(f"RED R  {ln}")
        nred += len(added)
    print(LIMITS)
    print(f"  - MEASURED at this head: {len(v['single'])} parametrised bundle(s) used as hypotheses are green by"
          f" ONE unconditional inhabitant and no conditional producer, so Tier A read one point for each:")
    for name, mod, inh, closed, uses in v["single"]:
        print(f"SINGLE {name} ({mod}): its one producer is {inh}; {closed} of its {uses} uses are at closed arguments")
    print(f"  - MEASURED at this head: {len(v['one_point'])} more are green by ONE unconditional inhabitant beside"
          f" conditional producers whose hypotheses the census does not discharge:")
    for name, mod, inh, ncond, closed, uses in v["one_point"]:
        print(f"ONE-POINT {name} ({mod}): its one unconditional inhabitant is {inh}, beside {ncond} conditional"
              f" producer(s); {closed} of its {uses} uses are at closed arguments")
    print_nested(head_buns, registry, bl_nested, nested_path)
    print_gated(head_buns, registry, bl_gated, gated_path)
    verdict = "RED" if nred else "GREEN"
    print(f"vacuity gate: {verdict}: B={len(v['red_b'])} A1={len(v['red_a1'])} A2={len(v['red_a2'])}"
          f" U={len(v['unread'])} L={len(idle_rows)}{' R=' + str(len(added)) if a.base_ref else ''} grown={len(v['grown'])}"
          f"{' (REPORT-ONLY: exit 0)' if a.report_only and nred else ''}")
    return 0 if (nred == 0 or a.report_only) else 1


def print_nested(head_buns, registry, bl, path) -> None:
    """The nested arm's lines, printed before the verdict and never part of it (report-only)."""
    if not any("usesNested" in b for b in head_buns):
        print("vacuity gate: NESTED (report-only): UNMEASURED: the head census has no usesNested column "
              "(a census older than the arm)")
        return
    n = nested_report(head_buns, registry, bl)
    for name, k, sample in n["new"]:
        print(f"NESTED-NEW {name}: used as a hypothesis {k}x ONLY inside a conclusion (e.g. {sample}), no "
              f"unconditional inhabitant, no DECLARED-OPEN row, no nested baseline row (report-only)")
    for name, k, sample in n["alarms"]:
        print(f"NESTED-ALARM {name}: {k} nested use(s) refuted AT THEIR PARAMETERS (e.g. {sample}) (report-only)")
    for name, why in n["stale"]:
        print(f"NESTED-STALE {name}: {why} (report-only)")
    src = "baseline ABSENT" if bl is None else f"baseline {len(bl)} rows ({os.path.relpath(path, ROOT)})"
    print(f"vacuity gate: NESTED (report-only, never in the exit code): {n['only']} bundle(s) used only nested; "
          f"new={len(n['new'])} alarm={len(n['alarms'])} stale={len(n['stale'])} listed={len(n['listed'])}; {src}")


# ---------------------------------------------------------------- running the census

_IMPORT = re.compile(r"import[ \t\r\n]+([A-Za-z_][A-Za-z0-9_'.]*)")


def header_import_spans(src: str) -> list[tuple[str, int, int]]:
    """The `import M` commands of the file's HEADER as Lean reads it, each (M, start, end): from the first byte, past
    whitespace, `--` comments and nested `/- -/` comments, up to the first other token. A commented-out `import`
    or one after the header is not an import (D518 §5: kent's LOW-1, a substring count read `-- import Tests`
    as the import). A header form this does not know (`prelude`, `module`, `public import`) ends the header early,
    so its imports read as ABSENT and the template is refused: a false refusal, never a missed one."""
    out, i, n = [], 0, len(src)
    while i < n:
        if src[i].isspace():
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j + 1
        elif src.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            m = _IMPORT.match(src, i)
            if not m:
                break
            out.append((m.group(1), i, m.end()))
            i = m.end()
    return out


def corpus_imports(src: str) -> list[str]:
    """The CORPUS modules the template's header does NOT import exactly once (empty: all present)."""
    names = [m for m, _, _ in header_import_spans(src)]
    return [m for m in CORPUS if names.count(m) != 1]


def strip_corpus(src: str) -> str:
    """`--no-corpus`: the template with its header's corpus imports removed (by their spans, so a comment that
    happens to read `import X86` is never what is cut)."""
    for m, a, b in reversed(header_import_spans(src)):
        if m in CORPUS:
            src = src[:a] + src[b:]
    return src


def lakefile_libs(text: str) -> list[str]:
    """The `[[lean_lib]]` names of a lakefile.toml, read with the standard TOML reader (Python 3.11+)."""
    import tomllib
    return [lib["name"] for lib in tomllib.loads(text).get("lean_lib", [])]


def _raise_on_sigterm(signum, _frame):
    raise SystemExit(128 + signum)


def run_census(out: str, plants: bool, corpus: bool, root: str = ROOT) -> int:
    with open(TEMPLATE, encoding="utf-8") as f:
        src = f.read()
    plant_src = ""
    if plants:
        with open(PLANTS, encoding="utf-8") as f:
            plant_src = f.read()
    if src.count("--@PLANTS@") != 1 or '"@OUT@"' not in src:
        print("vacuity census: the template lost a marker (--@PLANTS@ or @OUT@)")
        return 2
    lost = corpus_imports(src)
    if lost:
        print(f"vacuity census: the template does not import the corpus exactly once ({', '.join(lost)}): "
              f"a census of part of the corpus is not a census of it")
        return 2
    if not corpus:
        src = strip_corpus(src)
    src = src.replace("--@PLANTS@", plant_src).replace('"@OUT@"', '"' + os.path.abspath(out) + '"')
    for stale in (out + "-theorems.tsv", out + "-bundles.tsv"):
        if os.path.exists(stale):
            os.unlink(stale)  # a clean run is THIS run's tables, never an earlier run's
    # x86lean's one door for an elaboration (scripts/lean_route.py): the fleet's wrapper where one sits beside this
    # checkout or its main checkout, bare `lake env lean` on a CI runner. The route is printed here (stdout) and by
    # lean_route itself (stderr). The wrapper's own stdout lines are removed by lean_route, which REFUSES output it
    # cannot read rather than guess, and reports a wrapper that never started Lean as a refusal (rc 2 here).
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import lean_route
    how, exe = lean_route.route(root)
    print(f"vacuity census: {lean_route.describe(how, exe)} in {root}")
    # A SIGTERM (a CI step timeout, a cancelled run, a `kill`) is turned into SystemExit for this call, so the
    # `finally` runs and the scratch `.lean` does not stay in the tree (kent's NOTE-4 on D518; the selftest's
    # scratch arm drives it in a child, with a mutant that keeps the default action). `.gitignore` names the
    # scratch too, for a SIGKILL, which nothing can catch.
    prev_term = signal.signal(signal.SIGTERM, _raise_on_sigterm)
    scratch = None
    try:
        fd, scratch = tempfile.mkstemp(prefix="ScratchVacuity", suffix=".lean", dir=root)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(src)
        t0 = time.monotonic()
        try:
            p = lean_route.run("lean", [os.path.basename(scratch)], cwd=root, root=root)
        except lean_route.RouteRefused as e:
            print(f"vacuity census: REFUSED by the Lean route, no verdict: {e}")
            return 2
    finally:
        if scratch and os.path.exists(scratch):
            os.unlink(scratch)
        signal.signal(signal.SIGTERM, prev_term)
    secs = time.monotonic() - t0
    # ru_maxrss of the largest waited-for descendant: bytes on macOS, KiB on Linux
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    gib = rss / 2**30 if sys.platform == "darwin" else rss / 2**20
    text = p.stdout + p.stderr
    for ln in text.splitlines():
        if ln.startswith("VAC ") or re.search(r":[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:", ln):
            print(ln)
    tagged = len(re.findall(r":[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:", text, re.M))
    rc = p.returncode   # lean_route checked the wrapper's `saltbuild EXIT=<rc>` against this status and removed it
    print(f"vacuity census: rc={rc} tagged-errors={tagged} (plain 'error' lines: {text.count('error')}); "
          f"wall {secs:.0f} s, peak child RSS {gib:.2f} GiB (the largest process the run waited for)")
    ok = (rc == 0 and tagged == 0 and "VAC END" in text and os.path.exists(out + "-theorems.tsv")
          and os.path.exists(out + "-bundles.tsv"))
    if not ok:
        print("vacuity census: FAILED (the tables were not written by a clean run)")
        print(text[-4000:])
    return 0 if ok else 1


def cmd_census(a) -> int:
    return run_census(a.out, a.plants, not a.no_corpus, os.path.abspath(a.root))


ROW_IS = "# A row stands for one theorem without a use (D668). `vacuity_census.py prune` deletes those that exempt nothing any more; the gate refuses them.\n"


def cmd_prune(a) -> int:
    """Delete the theorem list's rows that exempt nothing in a census of the whole tree; the comments, the header and the order stay."""
    try:
        thms, buns = read_census(a.src)
        listed = read_listed(a.baseline_theorems)
        why = foreign(thms, buns, tree_names(a.root, listed))
        if why:
            raise ValueError(why)
        with open(a.baseline_theorems, encoding="utf-8") as f:
            lines = f.readlines()
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity prune: refused, nothing written: {e}")
        return 2
    dead = collections.Counter(settle(listed, thms)[1])
    left = []
    for ln in lines:
        key = tuple(ln.rstrip("\n").split("\t")[:2])
        if dead[key]:
            dead[key] -= 1
        else:
            left.append(ln)
    with open(a.baseline_theorems, "w", encoding="utf-8") as f:
        f.writelines(left)
    print(f"vacuity prune: {len(lines) - len(left)} of the list's {len(listed)} rows deleted")
    return 0


def cmd_baseline(a) -> int:
    thms, buns = read_census(a.src)
    planted = sum(1 for r in thms if r["module"] == "PLANTS") + sum(1 for b in buns if b["module"] == "PLANTS")
    thms = [r for r in thms if r["module"] != "PLANTS"]
    buns = [b for b in buns if b["module"] != "PLANTS"]
    if planted:
        print(f"vacuity baseline: {planted} PLANTS rows left out")
    hdr = (f"# O114 baseline list, from the vacuity census at x86lean {a.commit}. It ONLY SHRINKS:\n"
           f"# the gate's --base-ref arm refuses an added line. Regenerate it only on a toolchain change.\n"
           + "".join(f"# {n}\n" for n in (a.note or [])))
    rows = sorted(((r["tyHash"], r["user"]) for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0), key=lambda t: (t[1], t[0]))
    with open(BL_THMS, "w", encoding="utf-8") as f:
        f.write(hdr + ROW_IS + "tyHash\tname\n")
        for h, n in rows:
            f.write(f"{h}\t{n}\n")
    brows = sorted((b for b in buns if b["uses"] > 0 and b["inhU"] == 0), key=lambda b: b["bundle"])
    with open(BL_BUNS, "w", encoding="utf-8") as f:
        f.write(hdr + "bundle\tkind\tuses\tinhC\tbodyHash\n")
        for b in brows:
            f.write(f"{b['bundle']}\t{b.get('kind', 'DEF')}\t{b['uses']}\t{b['inhC']}\t{b.get('bodyHash', '')}\n")
    print(f"vacuity baseline: {len(rows)} theorem rows, {len(brows)} bundle rows, at {a.commit}")
    return 0


# ---------------------------------------------------------------- red first

# The DESIGNED verdicts of the plants, written before any run (scripts/vacuity/Plants.lean.in).
PLANT_NEW = {"vacPlant_orphan", "vacPlant_witnessed", "vacPlant_exampleOnly", "vacPlant_renamed",
             "vacPlant_changed", "vacPlant_privOrphan", "vacPlant_subOrphan", "vacPlant_hidden",
             "vacPlant_strOrphan", "vacPlant_abbrev", "vacPlant_let", "vacPlant_chain"}
PLANT_EXPECT = {
    "red_b": {"vacPlant_orphan", "vacPlant_exampleOnly", "vacPlant_changed", "vacPlant_privOrphan",
              "vacPlant_subOrphan", "vacPlant_hidden", "vacPlant_strOrphan", "vacPlant_abbrev", "vacPlant_let",
              "vacPlant_chain"},
    "red_a1": {"VacBunOpen", "VacBunOr", "VacStrEmpty", "VacBunStrOnly", "VacPStr", "VacBunMoved", "VacStrSub"},
    "red_a2": {"VacBunRef": 2, "VacBunEmpty": 1, "VacBunImp": 1, "VacBunNe": 3, "VacBunTri": 1, "VacBunU": 1},
    "class": {"vacPlant_orphan": "H", "vacPlant_subOrphan": "SUB", "vacPlant_hidden": "H",
              "vacPlant_privOrphan": "H", "vacPlant_witnessed": "H", "vacPlant_strOrphan": "STR",
              "vacBun_strInh": "STR", "vacPlant_abbrev": "H", "vacPlant_let": "H", "vacPlant_chain": "H",
              "vacPlant_strSub": "STR", "vacBun_refStr": "STR", "vacPlant_deep8": "H"},
    "hidden": {"vacPlant_hidden": 2, "vacPlant_abbrev": 2, "vacPlant_let": 1, "vacPlant_orphan": 0,
               "vacPlant_chain": 2, "vacPlant_deep8": 2},
    "absent": {"vacPlant_closed", "vacPlant_ref", "vacPlant_witnessed_w", "vacBun_satInh", "vacBun_imp",
               "vacBun_exInh", "vacBun_orInh",
               # a binder of an INHABITED proof-carrying structure is data
               "vacPlant_strOk", "vacPlant_strExt", "vacPlant_strWrap", "vacStrExt_exists",
               # generated theorems
               "VacStrEmpty.mk.inj", "VacStrEmpty.mk.injEq", "VacStrEmpty.mk.sizeOf_spec",
               "VacStrEmpty.hn", "VacPStr.lt", "vacF.congr_simp", "vacG.eq_def",
               # inhabited through `Nonempty`, and through an `Inhabited` instance (round 4)
               "vacPlant_strNe", "vacStrNe_nonempty", "vacPlant_strInh",
               # behind a chain of 9 definitions the telescope stops (round 4): no hypothesis is read
               "vacPlant_deep9",
               # an ∃ over a TYPE with the antecedent's binder typed by that witness: read in scope, no FAIL row
               "vacPlant_nestedFvar", "vacPlant_gatedFvar"},
    "uses": {"vacPlant_witnessed": 1, "vacPlant_exampleOnly": 0},
    "kind": {"VacStrEmpty": "STR", "VacStrOk": "STR", "VacStrExt": "STR", "VacStrWrap": "STR",
             "VacPStr": "PSTR", "VacBunOpen": "DEF", "VacStrSub": "STR", "VacStrNe": "STR",
             "VacStrInh": "STR"},
    # inhabited: VacStrOk by a closed def, VacStrExt by `∃ s : VacStrExt`, VacStrWrap only through VacStrOk
    "inhabited": {"VacStrOk", "VacStrExt", "VacStrWrap", "VacStrNe", "VacStrInh"},
    # a refutation stated over an uninhabited structure is not unconditional, so it is not recorded
    "refU": {"VacBunRefStr": 0, "VacBunEmpty": 1, "VacBunNe": 1, "VacBunTri": 1, "VacBunU": 1},
    "conditional_only": {"VacBunStrOnly"},
    "grown": {"VacBunOld"},
}
PLANT_REGISTRY = {b: {"bundle": b, "kind": "OPEN", "source": "plant", "nondegeneracy": "plant"}
                  for b in ("VacBunDeclared", "VacBunRef", "VacBunEmpty", "VacBunImp", "VacBunRefStr")}


def check_plants(thms, buns) -> list[str]:
    """Gate the plants against a CONSTRUCTED base and compare with PLANT_EXPECT. Returns failures."""
    pt = [r for r in thms if r["module"] == "PLANTS"]
    pb = [b for b in buns if b["module"] == "PLANTS"]
    byuser = {r["user"]: r for r in pt}
    bad = []
    for n, c in PLANT_EXPECT["class"].items():
        if byuser.get(n, {}).get("class") != c:
            bad.append(f"class {n}: expected {c}, read {byuser.get(n, {}).get('class')}")
    for n in PLANT_EXPECT["absent"]:
        if n in byuser:
            bad.append(f"{n} should not be a table row (class {byuser[n]['class']})")
    for n, u in PLANT_EXPECT["uses"].items():
        if byuser.get(n, {}).get("uses") != u:
            bad.append(f"uses {n}: expected {u}, read {byuser.get(n, {}).get('uses')}")
    for n, h in PLANT_EXPECT["hidden"].items():
        if byuser.get(n, {}).get("hidden") != h:
            bad.append(f"hidden {n}: expected {h}, read {byuser.get(n, {}).get('hidden')}")
    bybun = {b["bundle"]: b for b in pb}
    for n, k in PLANT_EXPECT["kind"].items():
        if bybun.get(n, {}).get("kind") != k:
            bad.append(f"kind {n}: expected {k}, read {bybun.get(n, {}).get('kind')}")
    for n in PLANT_EXPECT["inhabited"]:
        if not bybun.get(n, {}).get("inhU"):
            bad.append(f"{n} should be inhabited (inhU > 0), read {bybun.get(n, {}).get('inhU')}")
    for n, k in PLANT_EXPECT["refU"].items():
        if bybun.get(n, {}).get("refU") != k:
            bad.append(f"refU {n}: expected {k}, read {bybun.get(n, {}).get('refU')}")
    for n in PLANT_EXPECT["conditional_only"]:
        b = bybun.get(n, {})
        if b.get("inhU") != 0 or not b.get("inhC"):
            bad.append(f"{n} should have conditional inhabitants only, read inhU {b.get('inhU')} inhC {b.get('inhC')}")
    # the listed bundles: VacBunOld at its own body hash and fewer uses (GROWN, green); VacBunMoved at a
    # hash that is not its own (RED A1, changed). An unread hash would make both plants test nothing.
    old_h = bybun.get("VacBunOld", {}).get("bodyHash", "")
    if not old_h or old_h == "0":
        bad.append(f"VacBunOld has no body hash in the table ({old_h!r}): the body-hash plants test nothing")
    bl_buns = {"VacBunOld": {"bundle": "VacBunOld", "uses": "0", "bodyHash": old_h},
               "VacBunMoved": {"bundle": "VacBunMoved", "uses": "1", "bodyHash": "0"}}
    rb = byuser.get("vacPlant_renameBase")
    if rb is None or byuser.get("vacPlant_renamed", {}).get("tyHash") != rb["tyHash"]:
        bad.append("the rename pair does not share a statement hash: the rename plant tests nothing")
    # the base: every plant except the NEW ones; the rename's old name; the changed theorem's old hash
    base = {r["tyHash"] for r in pt if r["user"] not in PLANT_NEW}
    head = [r for r in pt if r["user"] != "vacPlant_renameBase"]
    if byuser.get("vacPlant_changed", {}).get("tyHash") in base:
        bad.append("vacPlant_changed's hash is in the base: the changed-statement plant tests nothing")
    v = evaluate(head, pb, base, PLANT_REGISTRY, bl_buns)
    got_b = {r["user"] for r in v["red_b"]}
    if got_b != PLANT_EXPECT["red_b"]:
        bad.append(f"RED B: expected {sorted(PLANT_EXPECT['red_b'])}, read {sorted(got_b)}")
    got_a1 = {b["bundle"] for b in v["red_a1"]}
    if got_a1 != PLANT_EXPECT["red_a1"]:
        bad.append(f"RED A1: expected {sorted(PLANT_EXPECT['red_a1'])}, read {sorted(got_a1)}")
    got_a2 = {b["bundle"]: b["alarms"] for b in v["red_a2"]}
    if got_a2 != PLANT_EXPECT["red_a2"]:
        bad.append(f"RED A2: expected {PLANT_EXPECT['red_a2']}, read {got_a2}")
    moved = [b for b in v["red_a1"] if b["bundle"] == "VacBunMoved"]
    if not moved or "changed since the baseline" not in moved[0].get("why", ""):
        bad.append(f"VacBunMoved should read RED A1 as changed since the baseline, read {moved}")
    got_g = {n for n, _, _ in v["grown"]}
    if got_g != PLANT_EXPECT["grown"]:
        bad.append(f"GROWN: expected {sorted(PLANT_EXPECT['grown'])}, read {sorted(got_g)}")
    print(f"vacuity plants: RED B {sorted(got_b)}; RED A1 {sorted(got_a1)}; RED A2 {got_a2}; "
          f"GROWN {sorted(got_g)}; stale {v['stale_reg'] + v['stale_bl']}")
    # the nested arm (report-only): exactly the two nested plants are NEW, and exactly the refuted one ALARMS
    if any("usesNested" in b for b in pb):
        nv = nested_report(pb, {}, {})
        if {x[0] for x in nv["new"]} != {"VacBunNested", "VacBunNestedEmpty", "VacBunTy"}:
            bad.append(f"nested NEW: expected VacBunNested, VacBunNestedEmpty, VacBunTy; read {sorted(x[0] for x in nv['new'])}")
        if {x[0] for x in nv["alarms"]} != {"VacBunNestedEmpty"}:
            bad.append(f"nested ALARM: expected VacBunNestedEmpty; read {sorted(x[0] for x in nv['alarms'])}")
    else:
        bad.append("the census has no usesNested column: the nested plants test nothing")
    # the gated arm (report-only): exactly the three uninhabited gated plants are NEW; the inhabited one is used
    # only gated and is not NEW
    if any("usesGated" in b for b in pb):
        gv = gated_report(pb, {}, {})
        if {x[0] for x in gv["new"]} != {"VacBunGatedBin", "VacBunGated", "VacBunGatedEx", "VacBunTyG"}:
            bad.append(f"gated NEW: expected VacBunGatedBin, VacBunGated, VacBunGatedEx, VacBunTyG; read {sorted(x[0] for x in gv['new'])}")
        gi = [b for b in pb if b["bundle"] == "VacBunGatedInh"]
        if not gi or gi[0].get("usesGated", 0) == 0 or gi[0]["inhU"] == 0:
            bad.append(f"gated: VacBunGatedInh should be used gated and inhabited, read {gi}")
    else:
        bad.append("the census has no usesGated column: the gated plants test nothing")
    return bad


def read_bl_gated(path: str) -> dict[str, dict] | None:
    """The gated arm's baseline (bundle -> row), or None when the file does not exist (the nested reader's rule)."""
    return read_bl_nested(path)


def print_gated(head_buns, registry, bl, path) -> None:
    """The gated arm's lines, printed before the verdict and never part of it (report-only)."""
    if not any("usesGated" in b for b in head_buns):
        print("vacuity gate: GATED (report-only): UNMEASURED: the head census has no usesGated column "
              "(a census older than the arm)")
        return
    g = gated_report(head_buns, registry, bl)
    for name, k, sample in g["new"]:
        print(f"GATED-NEW {name}: asserted by {k} hypothesis use(s) ONLY behind a Prop binder or under ∃/∧ "
              f"(e.g. {sample}), no unconditional inhabitant, no DECLARED-OPEN row, no gated baseline row (report-only)")
    for name, why in g["stale"]:
        print(f"GATED-STALE {name}: {why} (report-only)")
    src = "baseline ABSENT" if bl is None else f"baseline {len(bl)} rows ({os.path.relpath(path, ROOT)})"
    print(f"vacuity gate: GATED (report-only, never in the exit code): {g['only']} bundle(s) used only gated; "
          f"new={len(g['new'])} stale={len(g['stale'])} listed={len(g['listed'])}; {src}")


def cmd_gated_baseline(a) -> int:
    """Born green: the gated arm's baseline is the census's own list at one commit."""
    try:
        _, buns = read_census(a.src)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity gated-baseline: cannot read the census: {e}")
        return 2
    if not any("usesGated" in b for b in buns):
        print("vacuity gated-baseline: the census has no usesGated column (run the census with the arm)")
        return 2
    g = gated_report(buns, read_registry(REGISTRY), {})
    names = sorted(x[0] for x in g["new"])
    by = {b["bundle"]: b for b in buns}
    lines = ["# O114 gated arm baseline (REPORT-ONLY; salt's arm, ported in D518): bundles asserted by a hypothesis ONLY",
             "# behind a Prop binder or under an exists/and, with no unconditional inhabitant and no DECLARED-OPEN row.",
             "# Born from the census of " + a.commit + "; it shrinks as witnesses land. Written by",
             "# `vacuity_census.py gated-baseline`.",
             "bundle\tusesGated\tsampleGated"]
    for name in names:
        b = by[name]
        lines.append(f"{name}\t{b['usesGated']}\t{b.get('sampleGated', '')}")
    with open(BL_GATED, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"vacuity gated-baseline: wrote {len(names)} rows to {os.path.relpath(BL_GATED, ROOT)} "
          f"({g['only']} bundle(s) used only gated)")
    return 0


def cmd_nested_baseline(a) -> int:
    """Born green: the nested arm's baseline is the census's own list at one commit."""
    try:
        _, buns = read_census(a.src)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity nested-baseline: cannot read the census: {e}")
        return 2
    if not any("usesNested" in b for b in buns):
        print("vacuity nested-baseline: the census has no usesNested column (run the census with the arm)")
        return 2
    n = nested_report(buns, read_registry(REGISTRY), {})
    names = sorted({x[0] for x in n["new"]} | {x[0] for x in n["alarms"]})
    by = {b["bundle"]: b for b in buns}
    lines = ["# O114 nested arm baseline (REPORT-ONLY; salt's arm, ported in D518): bundles used as a hypothesis ONLY",
             "# inside a theorem's conclusion with no unconditional inhabitant and no DECLARED-OPEN row, and bundles",
             "# with a nested use refuted at its parameters. Born from the census of " + a.commit + "; it shrinks as",
             "# witnesses land. Written by `vacuity_census.py nested-baseline`.",
             "bundle	usesNested	alarmsNested	sampleNested"]
    for name in names:
        b = by[name]
        lines.append(f"{name}	{b['usesNested']}	{b['alarmsNested']}	{b.get('sampleNested', '')}")
    with open(BL_NESTED, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"vacuity nested-baseline: wrote {len(names)} rows to {os.path.relpath(BL_NESTED, ROOT)} "
          f"({len(n['new'])} uninhabited only-nested, {len(n['alarms'])} with a nested alarm)")
    return 0


def cmd_plants(a) -> int:
    if a.src:
        out = a.src  # a census already run with --plants: judge its PLANTS rows
    else:
        # removed at exit (scripts/scratch.py); X86LEAN_KEEP_SCRATCH=1 keeps it and prints its path
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import scratch
        out = os.path.join(scratch.mkdtemp("x86lean-vacuity-plants-"), "plants")
        rc = run_census(out, plants=True, corpus=a.with_corpus)
        if rc != 0:
            return rc
    thms, buns = read_census(out)
    bad = check_plants(thms, buns)
    for b in bad:
        print(f"PLANT FAIL {b}")
    print(f"vacuity plants: {'PASS' if not bad else 'FAIL'} ({len(bad)} failures); tables at {out}-*.tsv")
    return 0 if not bad else 1


def cmd_selftest(_a) -> int:
    """Each arm on a synthetic table, then a mutant of each arm: the arm must fire, the mutant must not."""
    T = lambda u, c, uses, h: {"user": u, "name": u, "module": "M", "class": c, "nProp": 1, "nSub": 0, "nStr": 0,
                               "hidden": 0, "uses": uses, "tyHash": h}
    B = lambda n, uses, inh, alarms, bh="7": {"bundle": n, "kind": "DEF", "module": "M", "arity": 1, "uses": uses,
                                             "usesClosed": 0, "inhU": inh, "inhC": 0, "refU": 1 if alarms else 0,
                                             "alarms": alarms, "bodyHash": bh, "sampleUse": "u",
                                             "sampleInh": "i" if inh else "", "sampleRef": "r",
                                             "sampleAlarm": "a" if alarms else ""}
    thms = [T("new_orphan", "H", 0, "1"), T("old_orphan", "H", 0, "2"), T("new_used", "H", 3, "3"),
            T("sub_orphan", "SUB", 0, "4"), T("unread", "FAIL", 0, "5"), T("str_orphan", "STR", 0, "6")]
    buns = [B("Open", 2, 0, 0), B("Inh", 2, 1, 0), B("Decl", 1, 0, 0), B("Old", 1, 0, 0), B("Refd", 1, 0, 1),
            B("GoneDecl", 0, 0, 0), B("Moved", 1, 0, 0, bh="8"), B("Grew", 5, 0, 0),
            dict(B("Pt", 2, 1, 0), inhC=2)]
    reg = {"Decl": {}, "Refd": {}, "GoneDecl": {}}
    bl = {"Old": {"uses": "1", "bodyHash": "7"}, "Moved": {"uses": "1", "bodyHash": "7"},
          "Grew": {"uses": "2", "bodyHash": "7"}}
    v = evaluate(thms, buns, {"2"}, reg, bl)
    fails = []
    want = {"red_b": {"new_orphan", "sub_orphan", "str_orphan"}, "red_a1": {"Open", "Moved"}, "red_a2": {"Refd"},
            "unread": {"unread"}, "grown": {"Grew"}, "single": {"Inh"}, "one_point": {"Pt"}}
    got = {"red_b": {r["user"] for r in v["red_b"]}, "red_a1": {b["bundle"] for b in v["red_a1"]},
           "red_a2": {b["bundle"] for b in v["red_a2"]}, "unread": {r["user"] for r in v["unread"]},
           "grown": {n for n, _, _ in v["grown"]}, "single": {s[0] for s in v["single"]},
           "one_point": {s[0] for s in v["one_point"]}}
    for k in want:
        if want[k] != got[k]:
            fails.append(f"{k}: expected {sorted(want[k])}, read {sorted(got[k])}")
    if [n for n, _ in v["stale_reg"]] != ["GoneDecl"]:
        fails.append(f"stale registry: expected ['GoneDecl'], read {v['stale_reg']}")
    # D668: a declared theorem is no finding, a declaration that fits nothing is stale, and a row without its reader is refused
    d = evaluate(thms, buns, {"2"}, reg, bl, {"new_orphan": {}, "new_used": {}, "gone": {}})
    if {r["user"] for r in d["red_b"]} != {"sub_orphan", "str_orphan"} or [n for n, _w in d["stale_unused"]] != ["gone", "new_used"]:
        fails.append(f"declared unused: read {[r['user'] for r in d['red_b']]}, stale {d['stale_unused']}")
    # reader-gemini at 586e309c: two private theorems of one name in two modules are two theorems, and a row stands for the one it names in full
    twins = [dict(T("foo", "H", 0, h), name=f"_private.X86.{m}.0.foo", module=f"X86.{m}") for m, h in (("A", "7"), ("B", "8"))]
    for un, left, stale in (({"_private.X86.A.0.foo": {}}, ["X86.B"], []), ({"foo": {}}, ["X86.A", "X86.B"], ["foo"])):
        d = evaluate(twins, buns, {"2"}, reg, bl, un)
        if [r["module"] for r in d["red_b"]] != left or [n for n, _w in d["stale_unused"]] != stale:
            fails.append(f"declared unused, private twins, {sorted(un)}: red {[r['module'] for r in d['red_b']]}, stale {d['stale_unused']}")
    with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
        for text in ("T\ta reason\ta reader\t12-22\n", "theorem\treason\treader\tdate\n\ta reason\ta reader\t12-22\n", None):
            f = os.path.join(td, "u.tsv" if text else "gone.tsv")
            if text:
                with open(f, "w", encoding="utf-8") as fh:
                    fh.write(text)
            try:
                read_unused(f)
                fails.append(f"declared unused, {text!r}: read, where a lost header, a row without its theorem or a file that is not there is refused")
            except ValueError:
                pass
        f = os.path.join(td, "u.tsv")
        for row, good in (("T\ta reason\ta reader\t12-22\n", True), ("T\ta reason\t\t12-22\n", False), ("T\t\ta reader\t12-22\n", False),
                          ("T\ta reason\ta reader\t12-22\nT\tanother\ta reader\t12-22\n", False), ("T\ta\treason\ta reader\t12-22\n", False), ("T\ta reason\ta reader\n", False)):
            with open(f, "w", encoding="utf-8") as fh:
                fh.write("theorem\treason\treader\tdate\n" + row)
            try:
                ok = set(read_unused(f)) == {"T"}
            except ValueError:
                ok = False
            if ok != good:
                fails.append(f"declared unused, the row {row!r}: read {ok}, expected {good}")
    # mutants: drop the reference set (old_orphan must turn RED), the registry (Decl must), the baseline
    # (Old must), the body pin (Moved must turn GREEN, so the arm is what made it red)
    m1 = evaluate(thms, buns, set(), reg, bl)
    if "old_orphan" not in {r["user"] for r in m1["red_b"]}:
        fails.append("mutant 1 (empty reference): old_orphan stayed green")
    m2 = evaluate(thms, buns, {"2"}, {}, bl)
    if "Decl" not in {b["bundle"] for b in m2["red_a1"]}:
        fails.append("mutant 2 (empty registry): Decl stayed green")
    m3 = evaluate(thms, buns, {"2"}, reg, {})
    if "Old" not in {b["bundle"] for b in m3["red_a1"]}:
        fails.append("mutant 3 (empty baseline): Old stayed green")
    m4 = evaluate(thms, buns, {"2"}, reg, {**bl, "Moved": {"uses": "1", "bodyHash": ""}})
    if "Moved" in {b["bundle"] for b in m4["red_a1"]}:
        fails.append("mutant 4 (body unpinned): Moved stayed red, so the body arm did not make it red")
    # mutants of the SINGLE arm's inputs: Inh with a conditional producer, a second inhabitant, no parameter,
    # no use; each must take it off the list, so each condition is what keeps it there
    for k, val in (("inhC", 1), ("inhU", 2), ("arity", 0), ("uses", 0)):
        mb = [dict(b, **{k: val}) if b["bundle"] == "Inh" else b for b in buns]
        if evaluate(thms, mb, {"2"}, reg, bl)["single"]:
            fails.append(f"mutant SINGLE ({k} = {val}): Inh stayed on the SINGLE list")
    # and of the ONE-POINT arm's: no conditional producer (it belongs to SINGLE then), a second inhabitant,
    # no parameter, no use; each must take Pt off the list
    for k, val in (("inhC", 0), ("inhU", 2), ("arity", 0), ("uses", 0)):
        mb = [dict(b, **{k: val}) if b["bundle"] == "Pt" else b for b in buns]
        if "Pt" in {s[0] for s in evaluate(thms, mb, {"2"}, reg, bl)["one_point"]}:
            fails.append(f"mutant ONE-POINT ({k} = {val}): Pt stayed on the ONE-POINT list")
    # a row of the list stands for one theorem: by name first, then for a renamed one. (rows, the theorems, those that have a row, the rows left over)
    for what, rows, idle, has, left in (
            ("its own", [("1", "a")], [T("a", "H", 0, "1")], {"a"}, []), ("the theorem has a use", [("1", "a")], [T("a", "H", 1, "1")], set(), [("1", "a")]),
            ("the theorem is gone", [("1", "a")], [T("b", "H", 0, "2")], set(), [("1", "a")]), ("restated", [("1", "a")], [T("a", "H", 0, "9")], set(), [("1", "a")]),
            ("renamed", [("1", "a")], [T("b", "H", 0, "1")], {"b"}, []), ("the same statement twice, one row", [("1", "a")], [T("b", "H", 0, "1"), T("a", "H", 0, "1")], {"a"}, []),
            ("the twin of a used one", [("1", "a"), ("1", "b")], [T("a", "H", 2, "1"), T("b", "H", 0, "1")], {"b"}, [("1", "a")]),
            ("two rows, the names in another order", [("1", "gone"), ("1", "a")], [T("a", "H", 0, "1"), T("c", "H", 0, "1")], {"a", "c"}, []),
            ("two rows, one theorem", [("1", "a"), ("1", "a")], [T("a", "H", 0, "1")], {"a"}, [("1", "a")]),
            ("two private theorems of one name", [("1", "a"), ("1", "a")], [dict(T("a", "H", 0, "1"), name="_private.M.0.a"), dict(T("a", "H", 0, "1"), name="_private.N.0.a")],
             {"_private.M.0.a", "_private.N.0.a"}, []), ("it carries no hypothesis", [("1", "a")], [T("a", "FAIL", 0, "1")], set(), [("1", "a")])):
        got_s = settle(rows, idle)
        if got_s != (has, left):
            fails.append(f"the list's rows, {what}: read {got_s}, expected {(has, left)}")
    # the gate's own exits, on tables written to disk: an empty census is UNMEASURED (rc 2), a census of
    # another tree (under half the theorems that the tree names) is UNMEASURED, and an UNREAD row is RED (rc 1)
    import contextlib, io
    THDR = "name\tuser\tmodule\tclass\tnProp\tnSub\tnStr\thidden\tuses\ttyHash\n"
    BHDR = ("bundle\tkind\tmodule\tarity\tuses\tusesClosed\tinhU\tinhC\trefU\talarms\tbodyHash\t"
            "sampleUse\tsampleInh\tsampleRef\tsampleAlarm\n")
    BROW = "Inh\tDEF\tM\t1\t1\t0\t1\t0\t0\t0\t7\tu\ti\t\t\n"
    ngate = [0]

    def gate_rc(rows: list[str], listed: list[str], report_only: bool = False, base_rows: list[str] | None = None,
                bundle_rows: str = BROW, registry: str | None = None, missing_head: bool = False,
                out: list | None = None, unused: str | None = None, uses: str | None = None, base_ref: str | None = None,
                nested: str | None = None, thdr: str = THDR, grown: str = "", bundles: str = "") -> int:
        ngate[0] += 1
        with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
            # a checkout of its own: the uses file and the lists stand on disk, and with a base ref they are committed there
            os.makedirs(os.path.join(td, "Tests"))
            uf = os.path.join(td, "Tests", "TheoremsUsed.lean")
            bl, bb = (os.path.join(td, os.path.relpath(p, ROOT)) for p in (BL_THMS, BL_BUNS))
            os.makedirs(os.path.dirname(bl))
            with open(bl, "w", encoding="utf-8") as f:
                f.write("tyHash\tname\n" + "".join(f"{h}\tx{h}\n" for h in listed))
            with open(bb, "w", encoding="utf-8") as f:
                f.write("bundle\tkind\tuses\tinhC\tbodyHash\n" + bundles)
            if uses is not None:
                with open(uf, "w", encoding="utf-8") as f:
                    f.write(uses)
            if base_ref is not None:
                for c in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "base"]):
                    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                                    "-C", td, *c], check=True, capture_output=True)
            pre = os.path.join(td, "t")
            if not missing_head:
                with open(pre + "-theorems.tsv", "w", encoding="utf-8") as f:
                    f.write(thdr + "".join(rows))
                with open(pre + "-bundles.tsv", "w", encoding="utf-8") as f:
                    f.write(BHDR + bundle_rows)
            base = None
            if base_rows is not None:
                base = os.path.join(td, "b")
                with open(base + "-theorems.tsv", "w", encoding="utf-8") as f:
                    f.write(THDR + "".join(base_rows))
                with open(base + "-bundles.tsv", "w", encoding="utf-8") as f:
                    f.write(BHDR + BROW)
            if grown:
                with open(bl, "a", encoding="utf-8") as f:
                    f.write(grown)
            reg = os.path.join(td, "none.tsv")
            if registry is not None:
                reg = os.path.join(td, "reg.tsv")
                with open(reg, "w", encoding="utf-8") as f:
                    f.write(registry)
            un = os.path.join(td, "un.tsv")
            with open(un, "w", encoding="utf-8") as f:
                f.write("theorem\treason\treader\tdate\n" + (unused or ""))
            ne = os.path.join(td, "nested.tsv")
            if nested is not None:
                with open(ne, "w", encoding="utf-8") as f:
                    f.write(nested)
            ns = argparse.Namespace(head=pre, base=base, registry=reg, baseline_theorems=bl, unused=un, root=td, baseline_nested=ne,
                                    baseline_bundles=bb, report_only=report_only,
                                    base_ref=base_ref, allow_repin=None)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
                rc = cmd_gate(ns)
            if out is not None:
                out.append(buf.getvalue())
            return rc
    row = lambda c, h: f"x{h}\tx{h}\tM\t{c}\t1\t0\t0\t0\t0\t{h}\n"   # without a use: `x1` and `x2` are the debt that the list holds
    if gate_rc([], ["1", "2"]) != 2:
        fails.append("gate: an empty census was not UNMEASURED (rc 2)")
    if gate_rc([row("H", "1")], ["1", "2", "3"]) != 2:
        fails.append("gate: a census holding 1 of 3 listed theorems was not UNMEASURED (rc 2)")
    if gate_rc([row("H", "1"), row("H", "2")], ["1", "2"]) != 0:
        fails.append("gate: a full census with nothing new did not read GREEN (rc 0)")
    # what says that this is a census of this corpus when the list is short or empty: the names that Tests/TheoremsUsed*.lean uses, half of them. The text is
    # not read as Lean reads it, so a comment is a name too, and one name more or less changes nothing
    named = lambda n, uses, h: f"{n}\t{n}\tM\tH\t1\t0\t0\t0\t{uses}\t{h}\n"
    full = [row("H", "1"), row("H", "2")]
    usefile = lambda *names: "namespace X86.Tests.Used\n" + "".join(f"theorem {n}_used : 1 = 1 := (Mmxs.{n} .q).trans rfl\n" for n in names) + "end X86.Tests.Used\n"
    ours, other = [named(f"X86.Mmxs.u{i}", 1, f"3{i}") for i in range(4)], [named(f"Z.v{i}", 1, f"4{i}") for i in range(9)]
    four = usefile("u0", "u1", "u2", "u3")
    for what, rows, listed, text, want in (
            ("nothing is listed, every use is there", ours, [], four, 0), ("two rows of the list, every use is there", full + ours, ["1", "2"], four, 0),
            ("half of the uses", ours[:2], [], four, 0), ("under half of the uses", ours[:1], [], four, 2), ("another tree, nothing listed", other, [], four, 2),
            ("another tree, a list of two", other, ["1", "2"], four, 2), ("another tree that holds the two listed", full + other, ["1", "2"], usefile("u0", "u1", "u2"), 2),
            ("an empty census, nothing listed", [], [], four, 2), ("nothing listed, no uses file", ours, [], None, 2), ("a list, no uses file", full, ["1", "2"], None, 0),
            ("a use inside a comment", ours, [], four + "/- theorem gone_used : 1 = 1 := gone -/\n", 0), ("a lemma, a witness", ours[:1], [], "lemma u0_witness : 1 = 1 := u0\n", 0),
            ("a theorem that is no use", ours[:1], [], usefile("u0") + "theorem helper : 1 = 1 := rfl\n", 0)):
        got = gate_rc(rows, listed, uses=text)
        if got != want:
            fails.append(f"gate, is it this corpus: {what}: rc {got}, expected {want}")
    # H1: the verdict is the last line, and a gate that fails on the way has none, whatever it found before
    lost9 = "fresh\tfresh\tM\tH\t1\t0\t0\t0\t0\t99\n"
    for what, kw, want, last in (("green", {}, 0, "vacuity gate: GREEN: "), ("an orphan", {"rows": [*full, lost9]}, 1, "vacuity gate: RED: "),
                                 ("an orphan, and a nested list without its header", {"rows": [*full, lost9], "nested": "bndle\tx\nFoo\t1\n"}, 2, "vacuity gate: UNMEASURED: cannot read an input: a table has no column 'bundle'"),
                                 ("a head table without its class", {"thdr": THDR.replace("class", "klass")}, 2, "vacuity gate: UNMEASURED: the gate itself failed: KeyError"),
                                 ("a row of the list without a name", {"grown": "9\n"}, 2, "vacuity gate: UNMEASURED: cannot read an input: a row of the theorem list has no hash or no name"),
                                 ("a cell with a line of its own", {"unused": '"T\nvacuity gate: GREEN: "\topen\tmath\t12-22\n'}, 2, "vacuity gate: UNMEASURED: cannot read an input")):
        gout = []
        got = gate_rc(**{"rows": full, "listed": ["1", "2"], "out": gout, **kw})
        if want < 2 and not all(f"vacuity gate: {arm} (report-only" in "".join(gout) for arm in ("NESTED", "GATED")):
            fails.append(f"gate, {what}: the nested or the gated arm printed no line")
        if got != want or not "".join(gout).splitlines()[-1].startswith(last):
            fails.append(f"gate, {what}: rc {got} (expected {want}), last line {''.join(gout).splitlines()[-1][:120]!r}")
    # The list is the debt and nothing else, so plain Tier B sees each lost use, whatever file held it, and no text and no base is asked. `one` had a use at the base
    # and `two` is the debt there; each case is a head. A row that exempts nothing is red in every list, because it is what would hide the next loss.
    two_ = row("H", "2")
    used1, bare1 = named("X86.one", 1, "1"), named("X86.one", 0, "1")
    red = lambda b=0, l=0, r=0: f"{'RED' if b + l + r else 'GREEN'}: B={b} A1=0 A2=0 U=0 L={l} R={r} grown=0"
    for what, rows, kw, want, last_, said in (
            ("nothing changed", [used1, two_], {}, 0, red(), "2 of the 2 theorems that this tree names"),
            ("`one` lost its use", [bare1, two_], {}, 1, red(b=1), "RED B  X86.one (M): a new H theorem"),
            ("the same, report-only", [bare1, two_], {"report_only": True}, 0, red(b=1), "RED B  X86.one"),
            ("`one` lost its use and is declared", [bare1, two_], {"unused": "X86.one\topen\tmath\t12-22\n"}, 0, red(), "1 theorem(s) DECLARED"),
            ("`one` lost its use, and a row was written for it", [bare1, two_], {"grown": "1\tX86.one\n"}, 1, red(r=1), "1\tX86.one"),
            ("`one` lost its use and has the statement of `two`", [named("X86.one", 0, "2"), two_], {}, 1, red(b=1), "RED B  X86.one"),
            ("the same, and a second row for that statement", [named("X86.one", 0, "2"), two_], {"grown": "2\tX86.one\n"}, 1, red(r=1), "RED R  scripts/vacuity/baseline-theorems.tsv: a key added since HEAD"),
            ("`two` has a use now, and its row stands", [used1, named("x2", 1, "2")], {}, 1, red(l=1), "RED L  baseline theorem x2: it has a use"),
            ("`two` is gone, and its row stands", [used1], {}, 1, red(l=1), "RED L  baseline theorem x2: no theorem here has its statement"),
            ("`two` is renamed", [used1, named("X86.deux", 0, "2")], {}, 0, red(), "GREEN"),
            ("`two` is restated", [used1, named("x2", 0, "9")], {}, 1, red(b=1, l=1), "RED B  x2 (M): a RESTATED H theorem"),
            ("a declared theorem has a use", [used1, two_], {"unused": "X86.one\topen\tmath\t12-22\n"}, 1, red(l=1), "RED L  DECLARED-UNUSED X86.one: it has a use"),
            ("a bundle is declared and inhabited", [used1, two_], {"registry": "bundle\tkind\tsource\tnondegeneracy\nInh\tOPEN\ts\tn\n"}, 1, red(l=1), "RED L  DECLARED-OPEN Inh: now inhabited"),
            ("a listed bundle is not there", [used1, two_], {"bundles": "Gone\tDEF\t1\t0\t7\n"}, 1, red(l=1), "RED L  baseline bundle Gone: not used")):
        gout = []
        got = gate_rc(rows, ["2"], **{"uses": usefile("one"), "out": gout, "base_ref": "HEAD", **kw})
        lines = "".join(gout).splitlines()
        if got != want or not lines[-1].startswith("vacuity gate: " + last_) or said not in "".join(gout):
            fails.append(f"gate, the list is the debt: {what}: rc {got} (expected {want}): {[x[:160] for x in lines if x.startswith(('RED', 'vacuity gate: UNM'))]}, last line {lines[-1][:100]!r}")
    # `prune` deletes the rows that exempt nothing, one line for one row, and no other; a census of another tree deletes nothing
    debt = [named("X86.used", 2, "1"), named("X86.bare", 0, "2"), named("X86.twin", 1, "3"), named("X86.twin2", 0, "3"), named("X86.moved", 1, "99"), named("X86.newname", 0, "5"), named("X86.dup", 0, "6")]
    rows_bl = [("1", "X86.used"), ("2", "X86.bare"), ("3", "X86.twin"), ("3", "X86.twin2"), ("4", "X86.moved"), ("5", "X86.oldname"), ("6", "X86.dup"), ("6", "X86.dup")]
    kept = [rows_bl[i] for i in (1, 3, 5, 6)]
    with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
        pre, bf = os.path.join(td, "t"), os.path.join(td, "bl.tsv")
        head_bl = "# a comment stays\ntyHash\tname\n"
        for census, want, left_ in ((debt, 0, kept), ([named("Z.a", 0, "1")], 2, rows_bl), ([], 2, rows_bl)):
            for part, body in (("theorems", THDR + "".join(census)), ("bundles", BHDR + BROW)):
                with open(f"{pre}-{part}.tsv", "w", encoding="utf-8") as f:
                    f.write(body)
            with open(bf, "w", encoding="utf-8") as f:
                f.write(head_bl + "".join(f"{h}\t{n}\n" for h, n in rows_bl))
            with contextlib.redirect_stdout(io.StringIO()):
                rc = cmd_prune(argparse.Namespace(src=pre, baseline_theorems=bf, root=td))
            with open(bf, encoding="utf-8") as f:
                got_t = f.read()
            if rc != want or got_t != head_bl + "".join(f"{h}\t{n}\n" for h, n in left_):
                fails.append(f"prune, a census of {len(census)} rows: rc {rc} (expected {want}), the list {got_t!r}")
        # an adoption lists what is open and nothing else, so the gate is green over it
        homes = {k: globals()[k] for k in ("BL_THMS", "BL_BUNS")}
        for part, body in (("theorems", THDR + "".join(debt)), ("bundles", BHDR + BROW)):
            with open(f"{pre}-{part}.tsv", "w", encoding="utf-8") as f:
                f.write(body)
        try:
            globals().update(BL_THMS=bf, BL_BUNS=os.path.join(td, "bb.tsv"))
            with contextlib.redirect_stdout(io.StringIO()):
                cmd_baseline(argparse.Namespace(src=pre, commit="x", note=None))
        finally:
            globals().update(homes)
        adopted, open_ = read_listed(bf), [("2", "X86.bare"), ("6", "X86.dup"), ("5", "X86.newname"), ("3", "X86.twin2")]
        if adopted != open_:
            fails.append(f"baseline: an adoption lists {adopted}, expected the theorems without a use, {open_}")
    # D668, through the gate itself: an orphan is red (rc 1); declared, it is green; a row with no reader makes the gate unmeasured, never green
    orphan = lambda n, h: f"{n}\t{n}\tM\tH\t1\t0\t0\t0\t0\t{h}\n"
    for n, un, rc, said, unsaid in (("fresh", None, 1, "fresh (M): a new H theorem with no use", "a RESTATED"),
                                    ("fresh", "fresh\topen\tmath\t12-22\n", 0, "1 theorem(s) DECLARED to have no use", "RED B"),
                                    ("fresh", "fresh\topen\t\t12-22\n", 2, "UNMEASURED: cannot read an input: DECLARED-UNUSED row for fresh", "RED B")):
        gout = []
        got = gate_rc([*full, orphan(n, "9")], ["1", "2"], out=gout, unused=un)
        if got != rc or said not in "".join(gout) or unsaid in "".join(gout):
            fails.append(f"gate: orphan {n}, declared {un!r}: rc {got} (expected {rc}), or its words: {''.join(gout)[:300]!r}")
    gout: list = []
    gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], out=gout)
    if "SINGLE Inh (M): its one producer is i; 0 of its 1 uses are at closed arguments\n" not in "".join(gout):
        fails.append("gate: the SINGLE line for Inh (one inhabitant, no conditional producer) was not printed")
    # the closed-use count is read from the bundle row, not fixed: 2 of 3 in this row
    gout = []
    gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], out=gout,
            bundle_rows="Inh\tDEF\tM\t1\t3\t2\t1\t0\t0\t0\t7\tu\ti\t\t\n")
    if "SINGLE Inh (M): its one producer is i; 2 of its 3 uses are at closed arguments\n" not in "".join(gout):
        fails.append("gate: the SINGLE line did not print the row's closed uses (2 of 3)")
    # a ONE-POINT row (inhU 1, inhC 3) prints its line, with its counts read from the row, and no SINGLE line
    gout = []
    if gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], out=gout,
               bundle_rows="Pt\tDEF\tM\t1\t4\t1\t1\t3\t0\t0\t7\tu\tp\t\t\n") != 0:
        fails.append("gate: a ONE-POINT row turned the verdict RED (it is disclosed, never gated)")
    if ("ONE-POINT Pt (M): its one unconditional inhabitant is p, beside 3 conditional producer(s); "
            "1 of its 4 uses are at closed arguments\n") not in "".join(gout) or "SINGLE Pt" in "".join(gout):
        fails.append("gate: the ONE-POINT line for Pt (inhU 1, inhC 3, 1 of 4 closed) was not printed alone")
    if gate_rc([row("H", "1"), row("H", "2"), row("FAIL", "9")], ["1", "2"]) != 1:
        fails.append("gate: an UNREAD row did not read RED (rc 1)")
    orphan = f"o\to\tM\tH\t1\t0\t0\t0\t0\t77\n"
    if gate_rc([row("H", "1"), row("H", "2"), orphan], ["1", "2"]) != 1:
        fails.append("gate: a new orphan did not read RED (rc 1)")
    if gate_rc([row("H", "1"), row("H", "2"), orphan], ["1", "2"], report_only=True) != 0:
        fails.append("gate: --report-only did not turn a RED into rc 0")
    if gate_rc([], ["1", "2"], report_only=True) != 2:
        fails.append("gate: --report-only turned UNMEASURED into a pass (must stay rc 2)")
    if gate_rc([row("H", "1"), row("H", "2"), orphan], ["1", "2"], base_rows=[orphan]) != 0:
        fails.append("gate: a statement in the --base census still read NEW (the base is not united)")
    if gate_rc([], ["1"], missing_head=True) != 2:
        fails.append("gate: an unreadable head did not exit rc 2")
    if gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], bundle_rows="") != 2:
        fails.append("gate: a head with no bundle rows was not refused (rc 2)")
    if gate_rc([row("H", "1"), row("H", "2")], ["1", "2"],
               registry="bundle\tkind\tsource\tnondegeneracy\nX\tOPEN\t\t\n", report_only=True) != 2:
        fails.append("gate: a DECLARED-OPEN row with no source was not UNMEASURED (rc 2) under --report-only")
    # the ratchet reads the file the gate reads: a key added to a copy of the theorem list is RED
    rel = os.path.relpath(BL_THMS, ROOT)
    have_head = subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"HEAD:{rel}"], capture_output=True).returncode == 0
    nratchet = 0
    if have_head and os.path.exists(BL_THMS):
        with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
            cp = os.path.join(td, "theorems.tsv")
            with open(BL_THMS, encoding="utf-8") as f:
                body = f.read()
            with open(cp, "w", encoding="utf-8") as f:
                f.write(body + "selftest-key\tselftest_planted\n")
            got_r = ratchet("HEAD", (cp, BL_BUNS))
            if not any("selftest-key" in ln for ln in got_r):
                fails.append(f"ratchet: a key added to the file the gate reads stayed green ({got_r})")
            with open(cp, "w", encoding="utf-8") as f:
                f.write(body)
            if ratchet("HEAD", (cp, BL_BUNS)):
                fails.append("ratchet: an unchanged copy read red")
            nratchet = 2
    brel = os.path.relpath(BL_BUNS, ROOT)
    have_bhead = subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"HEAD:{brel}"], capture_output=True).returncode == 0
    if have_head and have_bhead and os.path.exists(BL_BUNS):
        with open(BL_BUNS, encoding="utf-8") as f:
            blines = f.read().splitlines(keepends=True)
        hdr_i = next(i for i, ln in enumerate(blines) if ln.strip() and not ln.startswith("#"))
        cols = blines[hdr_i].rstrip("\n").split("\t")
        hi = cols.index("bodyHash") if "bodyHash" in cols else -1
        # the committed list's DATA rows: the re-pin and column arms read a pinned row, and a list emptied by
        # inhabitants (x86lean D519) has none, so those arms SKIP by name rather than index past the header
        brows = [ln for ln in blines[hdr_i + 1:] if ln.strip() and not ln.startswith("#")]
        first = brows[0].rstrip("\n").split("\t") if brows else []
        def bundle_copy(edit) -> list[str]:
            with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
                cp = os.path.join(td, "bundles.tsv")
                with open(cp, "w", encoding="utf-8") as f:
                    f.write(edit("".join(blines)))
                with contextlib.redirect_stdout(io.StringIO()):
                    return ratchet("HEAD", (BL_THMS, cp))
        if not any("selftest-bundle" in ln for ln in bundle_copy(lambda t: t + "selftest-bundle\tDEF\t1\t0\t1\n")):
            fails.append("ratchet: a key added to the bundle list stayed green")
        if hi >= 0 and len(first) > hi and first[hi]:
            old_row = "\t".join(first)
            for new_h, what in (("12345", "re-pinned"), ("", "blanked")):
                new_row = "\t".join(first[:hi] + [new_h] + first[hi + 1:])
                got_p = bundle_copy(lambda t: t.replace(old_row, new_row, 1))
                if not any("re-pinned" in ln for ln in got_p):
                    fails.append(f"ratchet: a {what} body hash on {first[0]} stayed green ({got_p})")
            with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
                cp = os.path.join(td, "bundles.tsv")
                with open(cp, "w", encoding="utf-8") as f:
                    f.write("".join(blines).replace(old_row, "\t".join(first[:hi] + ["12345"] + first[hi + 1:]), 1))
                with contextlib.redirect_stdout(io.StringIO()):
                    if ratchet("HEAD", (BL_THMS, cp), allow_repin="selftest"):
                        fails.append("ratchet: --allow-repin did not let a re-pin through")
            # --allow-repin lifts a re-pin, never an ADDED key (round 4, U3)
            with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
                cp = os.path.join(td, "bundles.tsv")
                with open(cp, "w", encoding="utf-8") as f:
                    f.write("".join(blines).replace(old_row, "\t".join(first[:hi] + ["12345"] + first[hi + 1:]), 1)
                            + "selftest-bundle\tDEF\t1\t0\t1\n")
                with contextlib.redirect_stdout(io.StringIO()):
                    got_k = ratchet("HEAD", (BL_THMS, cp), allow_repin="selftest")
                if not any("selftest-bundle" in ln for ln in got_k):
                    fails.append(f"ratchet: --allow-repin let an added key through ({got_k})")
            nratchet += 5
        else:
            print("vacuity selftest: SKIP the re-pin arms (the committed bundle list has no row, or its first row has no "
                  "body hash)")
        if hi >= 0 and brows:
            # the pin's COLUMN (round 4, U1): dropped (header and cells) or renamed, it is RED, and
            # --allow-repin does not lift it
            def drop_col(t: str) -> str:
                out = []
                for ln in t.splitlines(keepends=True):
                    if ln.strip() and not ln.startswith("#"):
                        c = ln.rstrip("\n").split("\t")
                        ln = "\t".join(c[:hi] + c[hi + 1:]) + "\n"
                    out.append(ln)
                return "".join(out)
            hdr_old = blines[hdr_i]
            hdr_new = hdr_old.replace("bodyHash", "bodyhash", 1)
            for edit, what, allow in ((drop_col, "dropped", None), (lambda t: t.replace(hdr_old, hdr_new, 1), "renamed", None),
                                      (drop_col, "dropped under --allow-repin", "selftest")):
                with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
                    cp = os.path.join(td, "bundles.tsv")
                    with open(cp, "w", encoding="utf-8") as f:
                        f.write(edit("".join(blines)))
                    with contextlib.redirect_stdout(io.StringIO()):
                        got_c = ratchet("HEAD", (BL_THMS, cp), allow_repin=allow)
                if not any("bodyHash column is gone" in ln for ln in got_c):
                    fails.append(f"ratchet: the bodyHash column {what} stayed green ({got_c[:2]})")
            nratchet += 3
        else:
            print("vacuity selftest: SKIP the column arms (the committed bundle list has no bodyHash column, or no row: "
                  "the ratchet reads a dropped column only over a list with a row)")
    else:
        print("vacuity selftest: SKIP the ratchet arms (the theorem list is not committed at HEAD here)")
    # the nested arm (report-only): an only-nested bundle with no inhabitant is NEW; a baseline row, a registry row
    # or an inhabitant silences it; a nested alarm is listed; a baseline row whose bundle became a binder is STALE.
    # Each mutant must flip its own arm.
    NB = lambda n, uses, inh, un, an: dict(B(n, uses, inh, 0), usesNested=un, alarmsNested=an, sampleNested="s")
    nbuns = [NB("NestOnly", 0, 0, 2, 0), NB("NestInh", 0, 1, 1, 0), NB("NestReg", 0, 0, 1, 0),
             NB("NestBl", 0, 0, 3, 0), NB("NestAlarm", 0, 0, 2, 2), NB("NestNowBinder", 1, 0, 1, 0),
             NB("Plain", 2, 0, 0, 0)]
    nv = nested_report(nbuns, {"NestReg": {}}, {"NestBl": {}, "NestNowBinder": {}})
    nwant = {"new": {"NestOnly", "NestAlarm"}, "alarms": {"NestAlarm"}, "stale": {"NestNowBinder"}}
    ngot = {"new": {x[0] for x in nv["new"]}, "alarms": {x[0] for x in nv["alarms"]},
            "stale": {x[0] for x in nv["stale"]}}
    for k in nwant:
        if nwant[k] != ngot[k]:
            fails.append(f"nested {k}: expected {sorted(nwant[k])}, read {sorted(ngot[k])}")
    if nv["only"] != 5:
        fails.append(f"nested only: expected 5, read {nv['only']}")
    nm1 = nested_report(nbuns, {}, {"NestBl": {}, "NestNowBinder": {}})
    if "NestReg" not in {x[0] for x in nm1["new"]}:
        fails.append("nested mutant 1 (empty registry): NestReg stayed silent")
    nm2 = nested_report(nbuns, {"NestReg": {}}, {})
    if "NestBl" not in {x[0] for x in nm2["new"]}:
        fails.append("nested mutant 2 (empty baseline): NestBl stayed silent")
    nm3 = nested_report([dict(b, usesNested=0, alarmsNested=0) for b in nbuns], {"NestReg": {}}, {"NestBl": {}})
    if nm3["new"] or nm3["alarms"]:
        fails.append(f"nested mutant 3 (no nested column values): still reported {nm3['new']} {nm3['alarms']}")
    # the gated arm (report-only): a bundle used ONLY gated with no inhabitant is NEW; a registry row, a baseline row
    # or an inhabitant silences it; a direct or nested use takes it off the arm; a baseline row whose bundle is now
    # read directly is STALE. Each mutant must flip its own arm.
    GB = lambda n, uses, inh, un, ug: dict(B(n, uses, inh, 0), usesNested=un, alarmsNested=0, sampleNested="s",
                                           usesGated=ug, sampleGated="g")
    gbuns = [GB("GateOnly", 0, 0, 0, 2), GB("GateInh", 0, 1, 0, 1), GB("GateReg", 0, 0, 0, 1),
             GB("GateBl", 0, 0, 0, 3), GB("GateAlsoDirect", 1, 0, 0, 1), GB("GateAlsoNested", 0, 0, 1, 1),
             GB("GateNowDirect", 1, 0, 0, 2), GB("Plain", 2, 0, 0, 0)]
    gv = gated_report(gbuns, {"GateReg": {}}, {"GateBl": {}, "GateNowDirect": {}})
    gwant = {"new": {"GateOnly"}, "listed": {"GateBl"}, "stale": {"GateNowDirect"}}
    ggot = {"new": {x[0] for x in gv["new"]}, "listed": set(gv["listed"]), "stale": {x[0] for x in gv["stale"]}}
    for k in gwant:
        if gwant[k] != ggot[k]:
            fails.append(f"gated {k}: expected {sorted(gwant[k])}, read {sorted(ggot[k])}")
    if gv["only"] != 4:
        fails.append(f"gated only: expected 4, read {gv['only']}")
    gm1 = gated_report(gbuns, {}, {"GateBl": {}, "GateNowDirect": {}})
    if "GateReg" not in {x[0] for x in gm1["new"]}:
        fails.append("gated mutant 1 (empty registry): GateReg stayed silent")
    gm2 = gated_report(gbuns, {"GateReg": {}}, {})
    if "GateBl" not in {x[0] for x in gm2["new"]}:
        fails.append("gated mutant 2 (empty baseline): GateBl stayed silent")
    gm3 = gated_report([dict(b, usesGated=0) for b in gbuns], {"GateReg": {}}, {"GateBl": {}})
    if gm3["new"] or gm3["only"]:
        fails.append(f"gated mutant 3 (no gated column values): still reported {gm3['new']}")
    # the arm's ABSENCE: a census older than the arm (no nested columns) must read UNMEASURED, never a count;
    # read_census must leave the column absent for that line to be reachable
    with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
        pre = os.path.join(td, "old")
        with open(pre + "-theorems.tsv", "w", encoding="utf-8") as f:
            f.write("name\tuser\tmodule\tclass\tnProp\tnSub\tnStr\thidden\tuses\ttyHash\n")
        with open(pre + "-bundles.tsv", "w", encoding="utf-8") as f:
            f.write("bundle\tkind\tmodule\tarity\tuses\tusesClosed\tinhU\tinhC\trefU\talarms\tbodyHash"
                    "\tsampleUse\tsampleInh\tsampleRef\tsampleAlarm\n"
                    "Old\tDEF\tM\t1\t1\t0\t0\t0\t0\t0\t7\tu\t[anonymous]\t[anonymous]\t[anonymous]\n")
        _, obuns = read_census(pre)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            print_nested(obuns, {}, None, os.path.join(td, "absent.tsv"))
        if "UNMEASURED" not in out.getvalue():
            fails.append(f"nested absent column: a census older than the arm read "
                         f"{out.getvalue().strip()[:70]!r}, not UNMEASURED")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            print_gated(obuns, {}, None, os.path.join(td, "absent.tsv"))
        if "UNMEASURED" not in out.getvalue():
            fails.append(f"gated absent column: a census older than the arm read "
                         f"{out.getvalue().strip()[:70]!r}, not UNMEASURED")
    # THE CORPUS ARM (the x86lean port, D518): the committed template imports each CORPUS module exactly once and its
    # module-prefix test (`isOurs`) names exactly CORPUS; a template missing one import is refused BY NAME; and the
    # --no-corpus strip leaves no corpus import and keeps `import Lean`. Read from the template's bytes, not retyped.
    with open(TEMPLATE, encoding="utf-8") as f:
        tsrc = f.read()
    if corpus_imports(tsrc):
        fails.append(f"corpus: the template does not import {corpus_imports(tsrc)} exactly once")
    ours = re.search(r"\ndef isOurs\b.*?\ndef ", tsrc, re.S)
    prefixes = set(re.findall(r"\(`([A-Za-z0-9_.]+)\)\.isPrefixOf", ours.group(0))) if ours else set()
    if prefixes != set(CORPUS):
        fails.append(f"corpus: the template's isOurs names {sorted(prefixes)}, CORPUS is {sorted(CORPUS)}")
    # Each mutant edits ONE corpus module's import line and must be refused naming exactly that module: the line
    # deleted, commented out with `--` (kent's LOW-1 on D518: a substring count passed it), wrapped in a `/- -/`
    # block on its own lines (a line-anchored `^import M$` passes that one), doubled, or moved below the header.
    # HELD OUT, must NOT be refused: the line with a trailing comment, which Lean reads as the import.
    nmut = 0
    for mod in CORPUS:
        line = f"import {mod}\n"
        if tsrc.count(line) != 1:
            fails.append(f"corpus mutant: the template has no single line {line.strip()!r} to mutate")
            continue
        head = tsrc.replace(line, "", 1)
        mutants = {"deleted": head, "commented": tsrc.replace(line, f"-- {line}", 1),
                   "block-commented": tsrc.replace(line, f"/-\n{line}-/\n", 1),
                   "doubled": tsrc.replace(line, line + line, 1), "below the header": head + "\n" + line}
        for what, msrc in mutants.items():
            nmut += 1
            if corpus_imports(msrc) != [mod]:
                fails.append(f"corpus mutant: a template with `import {mod}` {what} was not refused by name "
                             f"(read {corpus_imports(msrc)})")
        kept = tsrc.replace(line, f"import {mod} -- kept\n", 1)
        if corpus_imports(kept):
            fails.append(f"corpus held-out: `import {mod} -- kept` (an import to Lean) was refused as {corpus_imports(kept)}")
        if mod in [m for m, _, _ in header_import_spans(strip_corpus(kept))]:
            fails.append(f"corpus held-out: the strip left `import {mod} -- kept` in the header")
    stripped = strip_corpus(tsrc)
    left = [m for m, _, _ in header_import_spans(stripped)]
    if set(left) & set(CORPUS) or "Lean" not in left:
        fails.append(f"corpus: the --no-corpus strip left the header importing {left}")
    # THE LAKEFILE ARM (kent's NOTE-4): CORPUS is typed, so it is checked against the libraries lakefile.toml
    # declares (read from its bytes); a fourth `[[lean_lib]]` would otherwise sit outside the census with nothing red.
    try:
        with open(os.path.join(ROOT, "lakefile.toml"), encoding="utf-8") as f:
            ltext = f.read()
        libs = lakefile_libs(ltext)
        if sorted(libs) != sorted(CORPUS):
            fails.append(f"corpus: lakefile.toml declares the libraries {sorted(libs)}, CORPUS is {sorted(CORPUS)}")
        extra = lakefile_libs(ltext + '\n[[lean_lib]]\nname = "VacuityExtraLib"\n')
        if sorted(extra) == sorted(CORPUS):
            fails.append("corpus mutant: a lakefile with a fourth [[lean_lib]] read as CORPUS")
    except (OSError, ImportError, KeyError, ValueError) as e:
        fails.append(f"corpus: cannot read lakefile.toml's libraries ({type(e).__name__}: {e})")
    # THE SCRATCH ARM (kent's NOTE-4): a SIGTERM while Lean runs must not leave `ScratchVacuity*.lean` in the root.
    # Driven in a child process whose Lean route is a fake that SIGTERMs its own process (no Lean, no lake): the
    # real code exits 143 with the scratch removed; the mutant (the handler not installed) dies by the signal and
    # leaves the scratch, which this arm must see.
    child = ("import os, signal, sys\n"
             "sys.path.insert(0, sys.argv[1])\n"
             "import lean_route, vacuity_census as v\n"
             "def fake_run(*a, **k):\n"
             "    os.kill(os.getpid(), signal.SIGTERM)\n"
             "    raise RuntimeError('the SIGTERM did not interrupt the run')\n"
             "lean_route.run = fake_run\n"
             "lean_route.route = lambda root: ('fake', 'fake')\n"
             "lean_route.describe = lambda how, exe: 'lean-route: a selftest fake'\n"
             "if sys.argv[3] == 'mutant':\n"
             "    v.signal.signal = lambda *a, **k: signal.SIG_DFL\n"
             "sys.exit(v.run_census(os.path.join(sys.argv[2], 'out'), False, True, root=sys.argv[2]))\n")
    for kind, want_rc, want_left in (("real", 143, 0), ("mutant", -signal.SIGTERM, 1)):
        with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
            pr = subprocess.run([sys.executable, "-c", child, os.path.dirname(os.path.abspath(__file__)), td, kind],
                                capture_output=True, text=True, timeout=60)
            left_n = len([x for x in os.listdir(td) if x.startswith("ScratchVacuity")])
        if (pr.returncode, left_n) != (want_rc, want_left):
            fails.append(f"scratch arm ({kind}): rc {pr.returncode}, {left_n} scratch file(s) left; wanted rc {want_rc}"
                         f" and {want_left} ({(pr.stdout + pr.stderr).strip()[-200:]!r})")
    for f in fails:
        print(f"SELFTEST FAIL {f}")
    print(f"vacuity selftest: {'PASS' if not fails else 'FAIL'} (gated arm: 3 arms + 3 mutants + the absent column; nested arm: 3 arms + 3 mutants + the absent column; 7 arms, 8 mutants, coverage, {ngate[0]} runs of the gate, the list's rows, `prune`, the declared list and its private twins, the SINGLE line and its closed uses, the ONE-POINT line and 4 mutants, "
          f"{nratchet} ratchet arms; the corpus arm: imports, isOurs, {nmut} mutants + {len(CORPUS)} held out, the strip; "
          f"the lakefile arm and its mutant; the scratch arm and its mutant)")
    return 0 if not fails else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    c = sp.add_parser("census")
    c.add_argument("--out", required=True)
    c.add_argument("--plants", action="store_true")
    c.add_argument("--no-corpus", action="store_true",
                   help=f"leave out the corpus imports ({', '.join(CORPUS)}): the plants alone, no build needed")
    c.add_argument("--root", default=ROOT, help="the x86lean tree whose BUILT environment is read (default: this one)")
    c.set_defaults(fn=cmd_census)
    g = sp.add_parser("gate")
    g.add_argument("--head", required=True)
    g.add_argument("--base")
    g.add_argument("--registry", default=REGISTRY)
    g.add_argument("--baseline-theorems", default=BL_THMS)
    g.add_argument("--unused", default=UNUSED, help="the theorems declared to have no use, a reason and a reader each (D668)")
    g.add_argument("--baseline-bundles", default=BL_BUNS)
    g.add_argument("--baseline-nested", default=BL_NESTED)
    g.add_argument("--baseline-gated", default=BL_GATED)
    g.add_argument("--report-only", action="store_true")
    g.add_argument("--base-ref")
    g.add_argument("--allow-repin", metavar="REASON",
                   help="a toolchain regeneration: re-pinned bundle hashes print as REPIN, not RED")
    g.set_defaults(fn=cmd_gate, root=ROOT)
    pr = sp.add_parser("prune", help="delete the theorem list's rows that exempt nothing in a census of the whole tree (D668)")
    pr.add_argument("--from", dest="src", required=True)
    pr.set_defaults(fn=cmd_prune, baseline_theorems=BL_THMS, root=ROOT)
    f = sp.add_parser("baseline")
    f.add_argument("--from", dest="src", required=True)
    f.add_argument("--commit", required=True)
    f.add_argument("--note", action="append", help="a header line (repeatable): what the commit is, relative to main")
    f.set_defaults(fn=cmd_baseline)
    nb = sp.add_parser("nested-baseline",
                       help="write the nested arm's baseline from a census (every bundle used only nested, "
                            "uninhabited and unregistered, and every nested alarm)")
    nb.add_argument("--from", dest="src", required=True)
    nb.add_argument("--commit", required=True)
    nb.set_defaults(fn=cmd_nested_baseline)
    gb = sp.add_parser("gated-baseline",
                       help="write the gated arm's baseline from a census (every bundle asserted only behind a Prop "
                            "binder or under exists/and, uninhabited and unregistered)")
    gb.add_argument("--from", dest="src", required=True)
    gb.add_argument("--commit", required=True)
    gb.set_defaults(fn=cmd_gated_baseline)
    p = sp.add_parser("plants")
    p.add_argument("--with-corpus", action="store_true",
                   help=f"census the plants beside the corpus ({', '.join(CORPUS)}; needs the build)")
    p.add_argument("--from", dest="src", help="judge the PLANTS rows of a census already run with --plants")
    p.set_defaults(fn=cmd_plants)
    s = sp.add_parser("selftest")
    s.set_defaults(fn=cmd_selftest)
    a = ap.parse_args()
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())
