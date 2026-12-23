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
      PREFIX-modules.tsv lists the modules walked.
  gate --head PREFIX [--base PREFIX] [--report-only] [--base-ref REF]
      Read a census at the head and print every verdict. NEW = a theorem without a use that no row of
      scripts/vacuity/baseline-theorems.tsv stands for (and whose statement the base census, --base, has not).
      A row of a list that exempts nothing is a finding too. Exit 1 on a RED (0 under --report-only), 2 when an
      input cannot be read or the head census is not one of this whole tree (it says which modules it walked and
      how many rows each has; the modules are the tree's files, or it is UNMEASURED, never GREEN).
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
  - A row of the theorem list stands for the theorem it names, by the census's full name, at the statement it names. A
    renamed theorem is a new one: its row goes, and it wants a use or a row in DECLARED-UNUSED.tsv.
  - A row of DECLARED-UNUSED.tsv or DECLARED-OPEN.tsv holds for the statement or the body whose hash it gives. One
    that is restated is open again, and its reason has to be read again. A bundle's hash is of its own body: a
    definition that the body names may change under it.
  - A listed bundle is exempt while its body hash is the listed one, and the ratchet refuses a row
    with another cell than the base's (`--allow-repin REASON` lifts a hash alone, for a toolchain regeneration, printed per
    row) and a list without the `bodyHash` column when the base's list has it (not lifted by
    --allow-repin); more uses of it are printed (GROWN), not gated. That a pull request did not
    re-pin a hash or drop the column is the ratchet's, so only a run with --base-ref checks it.
  - With --base, a theorem whose statement the base census holds is asked for nothing, also on the day it loses
    its last use. ci.yml gives none, so there a lost use reads as a new theorem without one.
  - That the census is one of this whole tree is read from the modules it says it walked. That it read each theorem
    of a module rightly is what the plants ask.
  - "Not vacuous, but practically so" has no gate (salt's ruling, 2026-12-01, carried with the port):
    an instance goes to the owner."""


# ---------------------------------------------------------------- reading tables

def read_tsv(path: str) -> list[dict[str, str]]:
    with open(path, encoding="utf-8") as f:
        lines = [ln for ln in f if ln.strip() and not ln.startswith("#")]
    # no quoting: Lean writes none, and a quoted cell could hold a line break, so a line of its own in what the gate prints
    return list(csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE))


def read_census(prefix: str) -> tuple[list[dict], list[dict], dict[str, dict[str, int]]]:
    """The three tables of a census: theorems, bundles, and by its name each module it walked, with how many rows of the two it wrote there."""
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
    return thms, buns, {m: {k: int(r[k]) for k in ("theorems", "bundles")} for m, r in list_at(prefix + "-modules.tsv", MODULES).items()}


def read_bl_nested(path: str) -> dict[str, dict] | None:
    """The nested arm's baseline (bundle -> row), or None when the file does not exist."""
    if not os.path.exists(path):
        return None
    return {r["bundle"]: r for r in read_tsv(path)}


def declares(registry, b) -> bool:
    """Does a row of DECLARED-OPEN.tsv stand for this bundle, at the body that it has here?"""
    return registry.get(b["bundle"], {}).get("bodyHash") == str(b.get("bodyHash", ""))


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
                 if b["inhU"] == 0 and not declares(registry, b) and b["bundle"] not in bl)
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
                 if b["inhU"] == 0 and not declares(registry, b) and b["bundle"] not in bl)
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


# The four lists that exempt something, and a census's table of the modules it walked, each with its one header. SUBJECT is the column that names what a row stands for.
MODULES = "modules"
HEADERS = {MODULES: ("module", "theorems", "bundles"), BL_THMS: ("tyHash", "name"), BL_BUNS: ("bundle", "kind", "uses", "inhC", "bodyHash"), REGISTRY: ("bundle", "kind", "bodyHash", "source", "nondegeneracy"),
           UNUSED: ("theorem", "tyHash", "reason", "reader", "date")}
SUBJECT = {MODULES: "module", BL_THMS: "name", BL_BUNS: "bundle", REGISTRY: "bundle", UNUSED: "theorem"}
NUMBERS = {"theorems", "bundles", "tyHash", "uses", "inhC", "bodyHash"}


def plain(column: str, cell: str) -> bool:
    """Is this cell what a reader sees, and nothing else? A number in its one spelling where a number belongs; elsewhere words of printable ASCII, one space between two, with a letter or a digit among them."""
    return bool(re.fullmatch("0|[1-9][0-9]*" if column in NUMBERS else "(?=.*[0-9A-Za-z])[!-~]+( [!-~]+)*", cell))


def read_list(text: str, home: str, where: str) -> dict[str, dict[str, str]]:
    """The rows of a list, by what each stands for. One reader for the gate and for its ratchet, and nothing but the one form: exactly that header, each cell of
    each row `plain`, one row for one subject. (reader-gemini at 5dea2cb6: the gate took the last of two columns of one name and the ratchet the first, so a
    header with `tyHash` twice let any new row through.)"""
    head, out = HEADERS[home], {}
    rows = [ln.split("\t") for ln in text.split("\n") if ln.strip() and not ln.startswith("#")]
    if not rows or tuple(rows[0]) != head:
        raise ValueError(f"{where}: the header is not {' '.join(head)}")
    for cells in rows[1:]:
        r = dict(zip(head, cells))
        if len(cells) != len(head) or not all(map(plain, head, cells)):
            raise ValueError(f"{where}: a row has not {len(head)} plain cells ({', '.join(head)}: numbers, and words of printable ASCII with a letter or a digit): {ascii(cells)[:160]}")
        if r[SUBJECT[home]] in out:
            raise ValueError(f"{where}: a second row for {r[SUBJECT[home]]}")
        out[r[SUBJECT[home]]] = r
    return out


def list_at(path: str, home: str) -> dict[str, dict[str, str]]:
    with open(path, encoding="utf-8") as f:
        return read_list(f.read(), home, os.path.relpath(path, ROOT))


def tree_modules(root: str) -> set[str]:
    """The modules of the corpus that this tree has files for: each library's root file and what lies in its folder."""
    files = [f for lib in CORPUS for f in [f"{lib}.lean", *glob.glob(f"{lib}/**/*.lean", root_dir=root, recursive=True)] if os.path.exists(os.path.join(root, f))]
    return {f[:-len(".lean")].replace(os.sep, ".") for f in files}


def foreign(census: tuple, root: str) -> str:
    """Why this is no census of this whole tree, or "" when it is one: it walked the modules that the tree has files for, those and no other, and each table
    holds the rows of each module that the census says it wrote."""
    thms, buns, mods = census
    walked, files = set(mods), tree_modules(root)
    print(f"vacuity: coverage: the census walked {len(walked)} modules; this tree has {len(files)}")
    if walked != files:
        return f"it is no census of this whole tree: {', '.join(sorted(walked ^ files)[:5])}{' ..' if len(walked ^ files) > 5 else ''} on one side only"
    for what, table in (("theorems", thms), ("bundles", buns)):
        if not table:
            return f"its table of {what} is empty"
        if collections.Counter(r["module"] for r in table) != collections.Counter({m: n[what] for m, n in mods.items()}):
            return f"its table of {what} has not the rows that the census says it wrote"
    return ""


HYP_CLASSES = ("H", "SUB", "STR")


# ---------------------------------------------------------------- the gate

def evaluate(head_thms, head_buns, ref_hashes, registry, bl_bundles, unused=None, listed=None):
    """Pure verdict logic. Returns a dict of lists; every list is printed by the caller. `ref_hashes` are the statements of a base census."""
    red_b, unread, unused, listed = [], [], unused or {}, listed or {}
    # what is open: a theorem with a hypothesis, no use, and no declaration. A row of either list stands for the one it names, at the statement it names
    idle = {(r["name"], r["tyHash"]) for r in head_thms if r["class"] in HYP_CLASSES and r["uses"] == 0}
    rows, declared = ({(n, r["tyHash"]) for n, r in x.items()} for x in (listed, unused))
    open_ = idle - declared
    bare = open_ - rows
    for r in head_thms:
        if r["class"] not in HYP_CLASSES:
            unread.append(r)
        elif (r["name"], r["tyHash"]) in bare and r["tyHash"] not in ref_hashes:
            red_b.append(r)
    # a row of a list that exempts nothing, by its list: a finding each, for what it would hide later. Of a theorem that could not be read nothing is known, so its row
    # stays and nothing is said of it: that theorem is a finding itself, and `prune` would lose a row that the ratchet does not take back (reader-gemini at efe4eeb6)
    here, dark = {r["name"]: r["tyHash"] for r in head_thms}, {r["name"] for r in unread}
    why = lambda n, h: "no theorem with a hypothesis has that name here" if n not in here else "it has another statement here" if here[n] != h else "it has a use"
    stale_thms = [(n, "it is declared too" if (n, h) in declared & idle else why(n, h)) for n, h in sorted(rows - open_) if n not in dark]
    stale_unused = [(n, why(n, h)) for n, h in sorted(declared - idle) if n not in dark]
    red_a1, red_a2, stale_reg, stale_bl, grown = [], [], [], [], []
    used = {}
    for b in head_buns:
        used[b["bundle"]] = b
        if b["alarms"] > 0:
            red_a2.append(b)
        if b["uses"] > 0 and b["inhU"] == 0 and not declares(registry, b):
            was = bl_bundles.get(b["bundle"])
            if was is None:
                red_a1.append(b)
            elif was["bodyHash"] != str(b.get("bodyHash", "")):
                red_a1.append({**b, "why": f"its body changed since the baseline (listed {was['bodyHash']}, "
                                           f"now {b.get('bodyHash', '')})"})
            elif b["uses"] > int(was["uses"]):
                grown.append((b["bundle"], int(was["uses"]), b["uses"]))
    for name in sorted(registry):
        b = used.get(name)
        if b is None or b["uses"] == 0:
            stale_reg.append((name, "not used as a hypothesis at the head"))
        elif b["inhU"] > 0:
            stale_reg.append((name, f"now inhabited ({b['sampleInh']})"))
        elif not declares(registry, b):
            stale_reg.append((name, f"its body changed since the row was written (declared {registry[name]['bodyHash']}, now {b.get('bodyHash', '')})"))
    for name in sorted(bl_bundles):
        b = used.get(name)
        if b is None or b["uses"] == 0:
            stale_bl.append((name, "not used as a hypothesis at the head"))
        elif b["inhU"] > 0:
            stale_bl.append((name, f"now inhabited ({b['sampleInh']})"))
        elif declares(registry, b):
            stale_bl.append((name, "it is declared too"))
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
    """The two baseline lists only shrink: each row of a file the gate READ is a row of the committed list at base_ref, whole. So a row is never handed on, to
    another name or to another body: a pull request that changes a bundle's body may not re-pin it (`allow_repin` lifts a changed hash of a bundle, and no other cell). (reader-gemini at 9a3b5176: a rename was let through, and
    nothing asked whether the old theorem was gone.)"""
    added = []
    for path, home in zip(paths, (BL_THMS, BL_BUNS)):
        rel = os.path.relpath(home, ROOT)
        p = subprocess.run(["git", "-C", root, "show", f"{base_ref}:{rel}"], capture_output=True, text=True, encoding="utf-8")
        if p.returncode != 0:
            raise ValueError(f"{rel} cannot be read at {base_ref}: {p.stderr.strip()[:200]}")
        old, new = read_list(p.stdout, home, f"{rel} at {base_ref}"), list_at(path, home)
        for name, r in new.items():
            was = old.get(name)
            if r == was:
                continue
            if home == BL_THMS or was is None:
                added.append(f"{rel}: no row of {base_ref}'s list, which only shrinks. What has another name or statement is new: delete the row, then "
                             f"{'use the theorem or declare it' if home == BL_THMS else 'give the bundle an inhabitant or declare it'}. "
                             f"(Or {base_ref} has pruned the row since this branch left it.) The row: {name}")
                continue
            other = [c for c in r if r[c] != was[c]]
            msg = f"{rel}: {name} re-pinned since {base_ref} ({', '.join(f'{c} {was[c]} -> {r[c]}' for c in other)})"
            if allow_repin and other == ["bodyHash"]:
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
        census = read_census(a.head)
        head_thms, head_buns, _ = census
        ref, reference = set(), ""
        if a.base:
            base_thms, _, _ = read_census(a.base)
            ref = {r["tyHash"] for r in base_thms}
            reference = f" + base census {a.base} ({len(base_thms)} rows)"
        listed, bl_buns = list_at(a.baseline_theorems, BL_THMS), list_at(a.baseline_bundles, BL_BUNS)
        registry, unused = list_at(a.registry, REGISTRY), list_at(a.unused, UNUSED)
        nested_path, gated_path = getattr(a, "baseline_nested", BL_NESTED), getattr(a, "baseline_gated", BL_GATED)
        bl_nested, bl_gated = read_bl_nested(nested_path), read_bl_gated(gated_path)
        added = ratchet(a.base_ref, (a.baseline_theorems, a.baseline_bundles), a.allow_repin, a.root) if a.base_ref else []
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity gate: UNMEASURED: cannot read an input: {f'a table has no column {e}' if isinstance(e, KeyError) else e}")
        return 2
    print(f"vacuity gate: head {a.head}; reference: the list ({len(listed)} rows, {os.path.relpath(a.baseline_theorems, ROOT)}){reference}")
    print(f"vacuity gate: {len(head_thms)} theorem rows, {len(head_buns)} bundle rows, "
          f"{len(registry)} DECLARED-OPEN rows, {len(bl_buns)} baselined bundles")
    # a census that read nothing, a part, or another tree is never GREEN
    why = foreign(census, a.root)
    if why:
        print(f"vacuity gate: UNMEASURED: {why}")
        return 2
    v = evaluate(head_thms, head_buns, ref, registry, bl_buns, unused, listed)
    for r in v["red_b"]:
        # D668: a listed theorem whose statement has another hash now (a new field of the state gives one to every record update) is not a new one
        kind = (f"a RESTATED {r['class']} theorem (its name is on the adoption list, with another statement hash)" if r["name"] in listed
                else f"a new {r['class']} theorem")
        print(f"RED B  {r['user']} ({r['module']}): {kind} with no use. USE it at a point where it says something: the gate reads that\n"
              f"         there is a use, and a reader has to look at the value. E.g.\n         {witness_template(r)}\n"
              f"         or, for one that has none on purpose, a row for {r['name']} (tyHash {r['tyHash']}) in {os.path.relpath(a.unused, ROOT)} with a reason and a reader")
    if unused:
        print(f"vacuity gate: {len(unused)} theorem(s) DECLARED to have no use, each with a reason and a reader: {', '.join(sorted(unused))}")
    for b in v["red_a1"]:
        why = b.get("why") or "no DECLARED-OPEN row, no baseline row"
        print(f"RED A1 {b['bundle']} ({b.get('kind', 'DEF')}, {b['module']}): used as a hypothesis {b['uses']}x "
              f"(e.g. {b['sampleUse']}), no unconditional inhabitant; {why}. Add `theorem …_sat : {b['bundle']} <p₀>` "
              f"(for a structure: a closed `def` of it, or `∃ s : {b['bundle']}, …`) or a row in "
              f"{os.path.relpath(a.registry, ROOT)} (bodyHash {b.get('bodyHash', '')})")
    for b in v["red_a2"]:
        print(f"RED A2 {b['bundle']} ({b['module']}): {b['alarms']} hypothesis use(s) refuted AT THEIR PARAMETERS "
              f"(e.g. {b['sampleAlarm']} against {b['sampleRef']}): every theorem on such a use is vacuous")
    for r in v["unread"]:
        print(f"RED U  {r['user']} ({r['module']}, class {r['class']}): the census could not read its telescope, so it cannot be judged")
    # a row that exempts nothing hides the day its theorem loses its use, or its bundle its inhabitant: the list is what is open and nothing else
    idle_rows = [(what, *x) for what, key in (("baseline theorem", "stale_thms"), ("DECLARED-UNUSED", "stale_unused"), ("DECLARED-OPEN", "stale_reg"),
                                              ("baseline bundle", "stale_bl")) for x in v[key]]
    for what, name, why in idle_rows:
        print(f"RED L  {what} {name}: {why}. The row exempts nothing as it stands")
    if v["stale_thms"]:
        print(f"         (`vacuity_census.py prune --from {a.head}` deletes the theorem list's {len(v['stale_thms'])})")
    for name, was, now in v["grown"]:
        print(f"GROWN  baseline bundle {name}: {was} hypothesis uses listed, {now} at the head (reported, not gated)")
    nred = len(v["red_b"]) + len(v["red_a1"]) + len(v["red_a2"]) + len(v["unread"]) + len(idle_rows) + len(added)
    for ln in added:
        print(f"RED R  {ln}")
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
    for stale in (out + "-theorems.tsv", out + "-bundles.tsv", out + "-modules.tsv"):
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
          and os.path.exists(out + "-bundles.tsv") and os.path.exists(out + "-modules.tsv"))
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
        census = read_census(a.src)
        listed, unused = list_at(a.baseline_theorems, BL_THMS), list_at(a.unused, UNUSED)
        why = foreign(census, a.root)
        if why:
            raise ValueError(why)
        with open(a.baseline_theorems, encoding="utf-8") as f:
            lines = f.readlines()
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity prune: refused, nothing written: {e}")
        return 2
    dead = {(listed[n]["tyHash"], n) for n, _why in evaluate(*census[:2], set(), {}, {}, unused, listed)["stale_thms"]}
    left = [ln for ln in lines if tuple(ln.rstrip("\n").split("\t")) not in dead]
    with open(a.baseline_theorems, "w", encoding="utf-8") as f:
        f.writelines(left)
    print(f"vacuity prune: {len(lines) - len(left)} of the list's {len(listed)} rows deleted")
    return 0


def cmd_baseline(a) -> int:
    thms, buns, _ = read_census(a.src)
    planted = sum(1 for r in thms if r["module"] == "PLANTS") + sum(1 for b in buns if b["module"] == "PLANTS")
    thms = [r for r in thms if r["module"] != "PLANTS"]
    buns = [b for b in buns if b["module"] != "PLANTS"]
    if planted:
        print(f"vacuity baseline: {planted} PLANTS rows left out")
    hdr = (f"# O114 baseline list, from the vacuity census at x86lean {a.commit}. It ONLY SHRINKS:\n"
           f"# the gate's --base-ref arm refuses an added line. Regenerate it only on a toolchain change.\n"
           + "".join(f"# {n}\n" for n in (a.note or [])))
    rows = sorted(((r["tyHash"], r["name"]) for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0), key=lambda t: (t[1], t[0]))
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
    v = evaluate(head, pb, base, {n: {**r, "bodyHash": str(bybun.get(n, {}).get("bodyHash", ""))} for n, r in PLANT_REGISTRY.items()}, bl_buns)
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
        _, buns, _ = read_census(a.src)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity gated-baseline: cannot read the census: {e}")
        return 2
    if not any("usesGated" in b for b in buns):
        print("vacuity gated-baseline: the census has no usesGated column (run the census with the arm)")
        return 2
    g = gated_report(buns, list_at(REGISTRY, REGISTRY), {})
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
        _, buns, _ = read_census(a.src)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity nested-baseline: cannot read the census: {e}")
        return 2
    if not any("usesNested" in b for b in buns):
        print("vacuity nested-baseline: the census has no usesNested column (run the census with the arm)")
        return 2
    n = nested_report(buns, list_at(REGISTRY, REGISTRY), {})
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
    thms, buns, _ = read_census(out)
    bad = check_plants(thms, buns)
    for b in bad:
        print(f"PLANT FAIL {b}")
    print(f"vacuity plants: {'PASS' if not bad else 'FAIL'} ({len(bad)} failures); tables at {out}-*.tsv")
    return 0 if not bad else 1


def cmd_selftest(_a) -> int:
    """Each arm on a synthetic table, then a mutant of each arm: the arm must fire, the mutant must not."""
    T = lambda u, c, uses, h: {"user": u, "name": u, "module": "X86", "class": c, "nProp": 1, "nSub": 0, "nStr": 0,
                               "hidden": 0, "uses": uses, "tyHash": h}
    B = lambda n, uses, inh, alarms, bh="7": {"bundle": n, "kind": "DEF", "module": "X86", "arity": 1, "uses": uses,
                                             "usesClosed": 0, "inhU": inh, "inhC": 0, "refU": 1 if alarms else 0,
                                             "alarms": alarms, "bodyHash": bh, "sampleUse": "u",
                                             "sampleInh": "i" if inh else "", "sampleRef": "r",
                                             "sampleAlarm": "a" if alarms else ""}
    thms = [T("new_orphan", "H", 0, "1"), T("old_orphan", "H", 0, "2"), T("new_used", "H", 3, "3"),
            T("sub_orphan", "SUB", 0, "4"), T("unread", "FAIL", 0, "5"), T("str_orphan", "STR", 0, "6"), T("odd", "ODD", 0, "7")]
    buns = [B("Open", 2, 0, 0), B("Inh", 2, 1, 0), B("Decl", 1, 0, 0), B("Old", 1, 0, 0), B("Refd", 1, 0, 1),
            B("GoneDecl", 0, 0, 0), B("Moved", 1, 0, 0, bh="8"), B("Grew", 5, 0, 0),
            dict(B("Pt", 2, 1, 0), inhC=2)]
    reg = {n: {"bodyHash": "7"} for n in ("Decl", "Refd", "GoneDecl")}
    bl = {"Old": {"uses": "1", "bodyHash": "7"}, "Moved": {"uses": "1", "bodyHash": "7"},
          "Grew": {"uses": "2", "bodyHash": "7"}}
    v = evaluate(thms, buns, {"2"}, reg, bl)
    fails = []
    want = {"red_b": {"new_orphan", "sub_orphan", "str_orphan"}, "red_a1": {"Open", "Moved"}, "red_a2": {"Refd"},
            "unread": {"unread", "odd"}, "grown": {"Grew"}, "single": {"Inh"}, "one_point": {"Pt"}}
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
    d = evaluate(thms, buns, {"2"}, reg, bl, {n: {"tyHash": h} for n, h in (("new_orphan", "1"), ("new_used", "3"), ("gone", "1"))})
    if {r["user"] for r in d["red_b"]} != {"sub_orphan", "str_orphan"} or d["stale_unused"] != [("gone", "no theorem with a hypothesis has that name here"), ("new_used", "it has a use")]:
        fails.append(f"declared unused: read {[r['user'] for r in d['red_b']]}, stale {d['stale_unused']}")
    # reader-gemini at 586e309c: two private theorems of one name in two modules are two theorems, and a row stands for the one it names in full
    twins = [dict(T("foo", "H", 0, h), name=f"_private.X86.{m}.0.foo", module=f"X86.{m}") for m, h in (("A", "7"), ("B", "8"))]
    for un, left, stale in (({"_private.X86.A.0.foo": {"tyHash": "7"}}, ["X86.B"], []), ({"foo": {"tyHash": "7"}}, ["X86.A", "X86.B"], ["foo"]),
                            ({"_private.X86.A.0.foo": {"tyHash": "8"}}, ["X86.A", "X86.B"], ["_private.X86.A.0.foo"])):
        d = evaluate(twins, buns, {"2"}, reg, bl, un)
        if [r["module"] for r in d["red_b"]] != left or [n for n, _w in d["stale_unused"]] != stale:
            fails.append(f"declared unused, private twins, {sorted(un)}: red {[r['module'] for r in d['red_b']]}, stale {d['stale_unused']}")
    with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
        # one reader for the four lists and a census's table of modules, and one form: its header, each cell what a reader sees and nothing else (a word, no space at an
        # end, nothing that does not print, digits where a number belongs), one row for one subject; a file that is not there is refused too
        f = os.path.join(td, "l.tsv")
        digits = ("tyHash", "uses", "inhC", "bodyHash", "theorems", "bundles")   # named here again, so that a column which NUMBERS loses is red
        for home, head in HEADERS.items():
            hdr, good = "\t".join(head) + "\n", ["1" if c in digits else f"{c}1" for c in head]
            at, line = head.index(SUBJECT[home]), lambda cells: "\t".join(cells) + "\n"
            other = good[:at] + ["b"] + good[at + 1:]
            for what, text, want in (
                    ("one row", hdr + line(good), [good[at]]), ("a comment, an empty line, two rows", "# x\n" + hdr + "\n" + line(good) + line(other), [good[at], "b"]), ("no row", hdr, []),
                    ("no header", line(good), None), ("an empty file", "", None), ("a header with a column twice", head[0] + "\t" + hdr + line([good[0], *good]), None),
                    ("a header with the last column twice", hdr[:-1] + "\t" + head[-1] + "\n" + line([*good, good[-1]]), None), ("a column with another name", hdr.replace(head[-1], head[-1].upper()) + line(good), None),
                    ("a column gone", line(head[:-1]) + line(good[:-1]), None), ("two rows for one", hdr + line(good) + line([c if i == at else c + "x" for i, c in enumerate(good)]), None),
                    ("a cell too many", hdr + line([*good, "x"]), None), ("a cell too few", hdr + line(good[:-1]), None), ("a line of its own in a cell", hdr + line(['"' + good[0] + "\nx", *good[1:]]), None),
                    *((f"{c} {cell!r}", hdr + line([*good[:i], cell, *good[i + 1:]]), None) for i, c in enumerate(head)
                      for cell in ("", " ", good[i] + " ", " " + good[i], good[i] + "\u200b", "\u200b", good[i] + "\u2028x", good[i] + "\x0bx", "\u2800", "\u3164", good[i] + "\u2800", "\u3164" + good[i], good[i] + "  x", "-", "? .",
                                   *(("x", "-1", "1.0", "\u00b2", "\u0661", "01", "1 1") if c in digits else ()))),
                    ("no file", None, None)):
                if text is None:
                    os.remove(f)
                else:
                    with open(f, "w", encoding="utf-8") as fh:
                        fh.write(text)
                try:
                    got_l = list(list_at(f, home))
                except (ValueError, OSError):
                    got_l = None
                if got_l != want:
                    fails.append(f"the lists, {os.path.basename(home)}, {what}: read {got_l}, expected {want}")
    # a bundle that is declared and listed has a row too many, as a theorem has
    d = evaluate(thms, buns, {"2"}, {**reg, "Old": {"bodyHash": "7"}}, bl)
    if d["stale_bl"] != [("Old", "it is declared too")] or "Old" in {b["bundle"] for b in d["red_a1"]}:
        fails.append(f"declared open and listed: stale {d['stale_bl']}, red {[b['bundle'] for b in d['red_a1']]}")
    # a declared bundle with another body is open again, and its row says why it exempts nothing
    d = evaluate(thms, [dict(b, bodyHash="8") if b["bundle"] == "Decl" else b for b in buns], {"2"}, reg, bl)
    if {b["bundle"] for b in d["red_a1"]} != {"Open", "Moved", "Decl"} or ("Decl", "its body changed since the row was written (declared 7, now 8)") not in d["stale_reg"]:
        fails.append(f"declared open, another body: red {[b['bundle'] for b in d['red_a1']]}, stale {d['stale_reg']}")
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
    m4 = evaluate(thms, buns, {"2"}, reg, {**bl, "Moved": {"uses": "1", "bodyHash": "8"}})
    if "Moved" in {b["bundle"] for b in m4["red_a1"]}:
        fails.append("mutant 4 (pinned at its body): Moved stayed red, so the body arm did not make it red")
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
    # a row of the list stands for the theorem it names, in full, at the statement it names. (rows, the theorems, the declared, what is red B, the rows that exempt nothing and why)
    use, gone, other, decl = "it has a use", "no theorem with a hypothesis has that name here", "it has another statement here", "it is declared too"
    pa, pb = (lambda uses, m=m: dict(T("foo", "H", uses, "1"), name=f"_private.{m}.0.foo") for m in ("A", "B"))
    for what, rows, idle, un, red_, dead in (
            ("its own", {"a": "1"}, [T("a", "H", 0, "1")], (), [], {}), ("the theorem has a use", {"a": "1"}, [T("a", "H", 1, "1")], (), [], {"a": use}),
            ("the theorem is gone", {"a": "1"}, [T("b", "H", 0, "2")], (), ["b"], {"a": gone}), ("restated", {"a": "1"}, [T("a", "H", 0, "9")], (), ["a"], {"a": other}),
            ("renamed", {"a": "1"}, [T("b", "H", 0, "1")], (), ["b"], {"a": gone}), ("the same statement a second time", {"a": "1"}, [T("b", "H", 0, "1"), T("a", "H", 0, "1")], (), ["b"], {}),
            ("the twin of a used one", {"a": "1", "b": "1"}, [T("a", "H", 2, "1"), T("b", "H", 0, "1")], (), [], {"a": use}),
            ("a private theorem", {"_private.A.0.foo": "1"}, [pa(0)], (), [], {}), ("a private theorem has a use, another of its name has none", {"_private.A.0.foo": "1"}, [pb(0), pa(1)], (), ["_private.B.0.foo"], {"_private.A.0.foo": use}),
            ("a row by the short name", {"foo": "1"}, [pa(0)], (), ["_private.A.0.foo"], {"foo": gone}), ("listed and declared", {"a": "1"}, [T("a", "H", 0, "1")], ("a",), [], {"a": decl}), ("listed and declared, and it has a use", {"a": "1"}, [T("a", "H", 1, "1")], ("a",), [], {"a": use}),
            ("renamed and declared, and a new one with its statement", {"a": "1"}, [T("new", "H", 0, "1"), T("a2", "H", 0, "1")], ("a2",), ["new"], {"a": gone}),
            ("it can not be read", {"a": "1"}, [T("a", "FAIL", 0, "1")], (), [], {}), ("it can not be read, and has another hash", {"a": "1"}, [T("a", "FAIL", 0, "9")], (), [], {}),
            ("it has a class that this does not know", {"a": "1"}, [T("a", "ODD", 0, "1")], (), [], {}), ("declared, and it can not be read", {}, [T("a", "FAIL", 0, "1")], ("a",), [], {})):
        e = evaluate(idle, buns, set(), reg, bl, {n: {"tyHash": "1"} for n in un}, {n: {"tyHash": h, "name": n} for n, h in rows.items()})
        got_s = [r["name"] for r in e["red_b"]], dict(e["stale_thms"])
        if [r["name"] for r in e["unread"]] != [r["name"] for r in idle if r["class"] not in HYP_CLASSES] or (e["unread"] and e["stale_unused"]):
            fails.append(f"the list's rows, {what}: unread {[r['name'] for r in e['unread']]}, stale declarations {e['stale_unused']}")
        if got_s != (red_, dead):
            fails.append(f"the list's rows, {what}: read {got_s}, expected {(red_, dead)}")
    # the gate's own exits, on tables written to disk: an empty census is UNMEASURED (rc 2), a census of
    # another tree or of a part is UNMEASURED, and an UNREAD row is RED (rc 1)
    import contextlib, io
    THDR = "name\tuser\tmodule\tclass\tnProp\tnSub\tnStr\thidden\tuses\ttyHash\n"
    BHDR = ("bundle\tkind\tmodule\tarity\tuses\tusesClosed\tinhU\tinhC\trefU\talarms\tbodyHash\t"
            "sampleUse\tsampleInh\tsampleRef\tsampleAlarm\n")
    BROW = "Inh\tDEF\tX86\t1\t1\t0\t1\t0\t0\t0\t7\tu\ti\t\t\n"
    ngate = [0]

    def write_census(pre: str, rows: list[str], bundle_rows: str = BROW, thdr: str = THDR, mods: list | None = None) -> None:
        """The three tables; the third says what the first two hold, unless `mods` says otherwise."""
        count = lambda body: sum(ln.split("\t")[2] == "X86" for ln in body.splitlines())
        third = [("X86", count("".join(rows)), count(bundle_rows)), ("Tests", 0, 0)] if mods is None else mods
        for part, body in (("theorems", thdr + "".join(rows)), ("bundles", BHDR + bundle_rows), ("modules", "module\ttheorems\tbundles\n" + "".join("%s\t%s\t%s\n" % m for m in third))):
            with open(f"{pre}-{part}.tsv", "w", encoding="utf-8") as f:
                f.write(body)

    def write_tree(td: str, files: tuple = ("X86.lean", "Tests.lean", "Main.lean")) -> None:
        for f in files:
            os.makedirs(os.path.dirname(os.path.join(td, f)), exist_ok=True)
            open(os.path.join(td, f), "w", encoding="utf-8").close()

    def gate_rc(rows: list[str], listed: list[str], report_only: bool = False, base_rows: list[str] | None = None,
                bundle_rows: str = BROW, registry: str | None = None, missing_head: bool = False,
                out: list | None = None, unused: str | None = None, base_ref: str | None = None, mods: list | None = None, files: tuple = (), list_now: str | None = None,
                nested: str | None = None, thdr: str = THDR, grown: str = "", bundles: str = "", bundles_now: str | None = None, repin: str | None = None) -> int:
        ngate[0] += 1
        with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
            # a checkout of its own: the files of its modules and the lists stand on disk, and with a base ref they are committed there
            write_tree(td)
            write_tree(td, files)
            bl, bb = (os.path.join(td, os.path.relpath(p, ROOT)) for p in (BL_THMS, BL_BUNS))
            os.makedirs(os.path.dirname(bl))
            with open(bl, "w", encoding="utf-8") as f:
                f.write("tyHash\tname\n" + "".join(f"{h}\tx{h}\n" for h in listed))
            with open(bb, "w", encoding="utf-8") as f:
                f.write("bundle\tkind\tuses\tinhC\tbodyHash\n" + bundles)
            if base_ref is not None:
                for c in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "base"]):
                    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                                    "-C", td, *c], check=True, capture_output=True)
            pre = os.path.join(td, "t")
            if not missing_head:
                write_census(pre, rows, bundle_rows, thdr, mods)
            base = None
            if base_rows is not None:
                base = os.path.join(td, "b")
                write_census(base, base_rows)
            if grown:
                with open(bl, "a", encoding="utf-8") as f:
                    f.write(grown)
            if list_now is not None:
                with open(bl, "w", encoding="utf-8") as f:
                    f.write(list_now)
            if bundles_now == "GONE":
                os.remove(bb)
            elif bundles_now is not None:
                with open(bb, "w", encoding="utf-8") as f:
                    f.write(bundles_now)
            reg = os.path.join(td, "reg.tsv")
            with open(reg, "w", encoding="utf-8") as f:
                f.write(registry or "bundle\tkind\tbodyHash\tsource\tnondegeneracy\n")
            un = os.path.join(td, "un.tsv")
            with open(un, "w", encoding="utf-8") as f:
                f.write("theorem\ttyHash\treason\treader\tdate\n" + (unused or ""))
            ne = os.path.join(td, "nested.tsv")
            if nested is not None:
                with open(ne, "w", encoding="utf-8") as f:
                    f.write(nested)
            ns = argparse.Namespace(head=pre, base=base, registry=reg, baseline_theorems=bl, unused=un, root=td, baseline_nested=ne,
                                    baseline_bundles=bb, report_only=report_only,
                                    base_ref=base_ref, allow_repin=repin)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
                rc = cmd_gate(ns)
            if out is not None:
                out.append(buf.getvalue())
            return rc
    row = lambda c, h: f"x{h}\tx{h}\tX86\t{c}\t1\t0\t0\t0\t0\t{h}\n"   # without a use: `x1` and `x2` are the debt that the list holds
    if gate_rc([], ["1", "2"]) != 2:
        fails.append("gate: an empty census was not UNMEASURED (rc 2)")
    if gate_rc([row("H", "1"), row("H", "2")], ["1", "2"]) != 0:
        fails.append("gate: a full census with nothing new did not read GREEN (rc 0)")
    # what says that this is a census of this whole tree: the modules it walked are the ones that the tree has files for, and each table holds what the census wrote
    named = lambda n, uses, h: f"{n}\t{n}\tX86\tH\t1\t0\t0\t0\t{uses}\t{h}\n"
    full = [row("H", "1"), row("H", "2")]
    ok_mods = [("X86", 2, 1), ("Tests", 0, 0)]
    for what, kw, want in (("as it is", {}, 0), ("said in so many words", {"mods": ok_mods}, 0), ("in another order", {"mods": ok_mods[::-1]}, 0), ("nothing listed, one theorem with a use", {"rows": [named("X86.a", 1, "3")], "listed": []}, 0),
                           ("another tree", {"mods": [("Z", 2, 1)]}, 2), ("a module that the tree has not", {"mods": [*ok_mods, ("X86.Gone", 0, 0)]}, 2), ("a module that the census has not", {"files": ("X86/New.lean",)}, 2),
                           ("the tests left out", {"mods": ok_mods[:1]}, 2), ("no module", {"mods": []}, 2), ("a module in a folder's folder", {"files": ("X86/A/B.lean",), "mods": [*ok_mods, ("X86.A.B", 0, 0)]}, 0),
                           ("the third library", {"files": ("X86Native.lean",), "mods": [*ok_mods, ("X86Native", 0, 0)]}, 0), ("the third library left out", {"files": ("X86Native.lean",)}, 2),
                           ("a file of no library", {"files": ("X86Other/A.lean", "Other.lean")}, 0),
                           ("a theorem's row lost on the way", {"mods": [("X86", 3, 1), ok_mods[1]]}, 2), ("a row too many", {"mods": [("X86", 1, 1), ok_mods[1]]}, 2), ("a bundle's row lost", {"mods": [("X86", 2, 2), ok_mods[1]]}, 2),
                           ("a name that begins with a quotation mark", {"rows": [*full, '"q\t"q\tX86\tH\t1\t0\t0\t0\t1\t8\n']}, 0),
                           ("a row of no module", {"rows": [*full, "p\tp\tPLANTS\tH\t1\t0\t0\t0\t1\t8\n"]}, 2), ("nothing listed and no rows", {"rows": [], "listed": []}, 2)):
        got = gate_rc(**{"rows": full, "listed": ["1", "2"], **kw})
        if got != want:
            fails.append(f"gate, is it this whole tree: {what}: rc {got}, expected {want}")
    # H1: the verdict is the last line, and a gate that fails on the way has none, whatever it found before
    lost9 = "fresh\tfresh\tX86\tH\t1\t0\t0\t0\t0\t99\n"
    for what, kw, want, last in (("green", {}, 0, "vacuity gate: GREEN: "), ("an orphan", {"rows": [*full, lost9]}, 1, "vacuity gate: RED: "),
                                 ("an orphan, and a nested list without its header", {"rows": [*full, lost9], "nested": "bndle\tx\nFoo\t1\n"}, 2, "vacuity gate: UNMEASURED: cannot read an input: a table has no column 'bundle'"),
                                 ("a head table without its class", {"thdr": THDR.replace("class", "klass")}, 2, "vacuity gate: UNMEASURED: the gate itself failed: KeyError"),
                                 ("a row of the list without a name", {"grown": "9\n"}, 2, "vacuity gate: UNMEASURED: cannot read an input: "),
                                 ("a base that is not there", {"base_ref": "HEAD~9"}, 2, "vacuity gate: UNMEASURED: cannot read an input: scripts/vacuity/baseline-theorems.tsv cannot be read at HEAD~9"),
                                 ("a list with a column twice", {"list_now": "tyHash\ttyHash\tname\n1\t99\tfresh\n2\t2\tx2\n", "rows": [*full, lost9], "base_ref": "HEAD"}, 2, "vacuity gate: UNMEASURED: cannot read an input: "),
                                 ("a module twice in the census's table", {"mods": [("X86", 999, 999), *ok_mods]}, 2, "vacuity gate: UNMEASURED: cannot read an input: "),
                                 ("a module's rows are no number", {"mods": [("X86", "two", 1), ok_mods[1]]}, 2, "vacuity gate: UNMEASURED: cannot read an input: "),
                                 ("a cell with a line of its own", {"unused": '"T\nvacuity gate: GREEN: "\t9\topen\tmath\t12-22\n'}, 2, "vacuity gate: UNMEASURED: cannot read an input")):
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
    deux, added_ = "tyHash\tname\n2\tX86.deux\n", "no row of HEAD's list, which only shrinks. What has another name or statement is new: delete the row, then use the theorem or declare it. (Or HEAD has pruned the row since this branch left it.) The row: "
    red = lambda b=0, l=0, r=0: f"{'RED' if b + l + r else 'GREEN'}: B={b} A1=0 A2=0 U=0 L={l} R={r} grown=0"
    for what, rows, kw, want, last_, said in (
            ("nothing changed", [used1, two_], {}, 0, red(), "the census walked 2 modules; this tree has 2"),
            ("`one` lost its use", [bare1, two_], {}, 1, red(b=1), "RED B  X86.one (X86): a new H theorem"),
            ("the same, report-only", [bare1, two_], {"report_only": True}, 0, red(b=1), "RED B  X86.one"),
            ("`one` lost its use and is declared", [bare1, two_], {"unused": "X86.one\t1\topen\tmath\t12-22\n"}, 0, red(), "1 theorem(s) DECLARED"),
            ("`one` is declared, and is restated", [named("X86.one", 0, "5"), two_], {"unused": "X86.one\t1\topen\tmath\t12-22\n"}, 1, red(b=1, l=1), "RED L  DECLARED-UNUSED X86.one: it has another statement here"),
            ("`one` lost its use, and a row was written for it", [bare1, two_], {"grown": "1\tX86.one\n"}, 1, red(r=1), added_ + "X86.one"),
            ("`one` lost its use and has the statement of `two`", [named("X86.one", 0, "2"), two_], {}, 1, red(b=1), "RED B  X86.one"),
            ("the same, and a second row for that statement", [named("X86.one", 0, "2"), two_], {"grown": "2\tX86.one\n"}, 1, red(r=1), added_ + "X86.one"),
            ("`two` has a use now, and its row stands", [used1, named("x2", 1, "2")], {}, 1, red(l=1), "RED L  baseline theorem x2: it has a use"),
            ("`two` is gone, and its row stands", [used1], {}, 1, red(l=1), "RED L  baseline theorem x2: no theorem with a hypothesis has that name here."),
            ("`two` is renamed", [used1, named("X86.deux", 0, "2")], {}, 1, red(b=1, l=1), "RED L  baseline theorem x2: no theorem with a hypothesis has that name here."),
            ("`two` is renamed, and so is its row", [used1, named("X86.deux", 0, "2")], {"list_now": deux}, 1, red(r=1), added_ + "X86.deux"),
            ("`two` is renamed and declared, and its row is gone", [used1, named("X86.deux", 0, "2")], {"list_now": "tyHash\tname\n", "unused": "X86.deux\t2\topen\tmath\t12-22\n"}, 0, red(), "1 theorem(s) DECLARED"),
            ("`two` has a use, and its row is written for another of its statement that lost its own", [named("x2", 1, "2"), named("X86.deux", 0, "2")], {"list_now": deux}, 1, red(r=1), added_ + "X86.deux"),
            ("`two` is declared, and its row is written for a new one of its statement", [two_, named("X86.deux", 0, "2")], {"list_now": deux, "unused": "x2\t2\topen\tmath\t12-22\n"}, 1, red(r=1), added_ + "X86.deux"),
            ("`two` is restated, and so is its row, a re-pin allowed", [used1, named("x2", 0, "9")], {"list_now": "tyHash\tname\n9\tx2\n", "repin": "selftest"}, 1, red(r=1), added_ + "x2"),
            ("`two` is restated, and so is its row", [used1, named("x2", 0, "9")], {"list_now": "tyHash\tname\n9\tx2\n"}, 1, red(r=1), added_ + "x2"),
            ("the row of `two` is written for `one`", [bare1, two_], {"list_now": "tyHash\tname\n1\tX86.one\n"}, 1, red(b=1, r=1), "RED B  x2"),
            ("`two` is restated", [used1, named("x2", 0, "9")], {}, 1, red(b=1, l=1), "RED B  x2 (X86): a RESTATED H theorem"),
            ("a declared theorem has a use", [used1, two_], {"unused": "X86.one\t1\topen\tmath\t12-22\n"}, 1, red(l=1), "RED L  DECLARED-UNUSED X86.one: it has a use"),
            ("a bundle is declared and inhabited", [used1, two_], {"registry": "bundle\tkind\tbodyHash\tsource\tnondegeneracy\nInh\tOPEN\t7\ts\tn\n"}, 1, red(l=1), "RED L  DECLARED-OPEN Inh: now inhabited"),
            ("a listed bundle is not there", [used1, two_], {"bundles": "Gone\tDEF\t1\t0\t7\n"}, 1, red(l=1), "RED L  baseline bundle Gone: not used")):
        gout = []
        got = gate_rc(rows, ["2"], **{"out": gout, "base_ref": "HEAD", **kw})
        lines = "".join(gout).splitlines()
        if got != want or not lines[-1].startswith("vacuity gate: " + last_) or said not in "".join(gout):
            fails.append(f"gate, the list is the debt: {what}: rc {got} (expected {want}): {[x[:160] for x in lines if x.startswith(('RED', 'vacuity gate: UNM'))]}, last line {lines[-1][:100]!r}")
    # `prune` deletes the rows that exempt nothing, one line for one row, and no other; a census of another tree deletes nothing
    debt = [named("X86.used", 2, "1"), named("X86.bare", 0, "2"), named("X86.twin", 1, "3"), named("X86.twin2", 0, "3"), named("X86.moved", 1, "99"), named("X86.newname", 0, "5"), named("X86.dark", 0, "6").replace("\tH\t", "\tFAIL\t")]
    rows_bl = [("1", "X86.used"), ("2", "X86.bare"), ("3", "X86.twin"), ("3", "X86.twin2"), ("4", "X86.moved"), ("5", "X86.oldname"), ("6", "X86.dark")]
    kept = [rows_bl[1], rows_bl[6]]   # `twin2` is declared, so its row exempts nothing; `dark` could not be read, so nothing is known about its row
    with tempfile.TemporaryDirectory(prefix="x86lean-vacuity-selftest-") as td:
        pre, bf = os.path.join(td, "t"), os.path.join(td, "bl.tsv")
        head_bl = "# a comment stays\ntyHash\tname\n"
        write_tree(td)
        with open(os.path.join(td, "un.tsv"), "w", encoding="utf-8") as f:
            f.write("theorem\ttyHash\treason\treader\tdate\nX86.twin2\t3\topen\tmath\t12-23\n")
        for census, mods, want, left_ in ((debt, None, 0, kept), (debt, [("X86", len(debt), 1)], 2, rows_bl), ([], None, 2, rows_bl)):
            write_census(pre, census, mods=mods)
            with open(bf, "w", encoding="utf-8") as f:
                f.write(head_bl + "".join(f"{h}\t{n}\n" for h, n in rows_bl))
            with contextlib.redirect_stdout(io.StringIO()):
                rc = cmd_prune(argparse.Namespace(src=pre, baseline_theorems=bf, root=td, unused=os.path.join(td, "un.tsv")))
            with open(bf, encoding="utf-8") as f:
                got_t = f.read()
            if rc != want or got_t != head_bl + "".join(f"{h}\t{n}\n" for h, n in left_):
                fails.append(f"prune, a census of {len(census)} rows: rc {rc} (expected {want}), the list {got_t!r}")
        # an adoption lists what is open and nothing else, so the gate is green over it
        homes = {k: globals()[k] for k in ("BL_THMS", "BL_BUNS")}
        write_census(pre, [*debt, named("_private.X86.0.X86.p", 0, "7").replace("\t_private.X86.0.X86.p", "\tX86.p")])
        try:
            globals().update(BL_THMS=bf, BL_BUNS=os.path.join(td, "bb.tsv"))
            with contextlib.redirect_stdout(io.StringIO()):
                cmd_baseline(argparse.Namespace(src=pre, commit="x", note=None))
        finally:
            globals().update(homes)
        adopted, open_ = [(r["tyHash"], n) for n, r in list_at(bf, BL_THMS).items()], [("2", "X86.bare"), ("5", "X86.newname"), ("3", "X86.twin2"), ("7", "_private.X86.0.X86.p")]
        if adopted != open_:
            fails.append(f"baseline: an adoption lists {adopted}, expected the theorems without a use, {open_}")
    # D668, through the gate itself: an orphan is red (rc 1); declared, it is green; a row with no reader makes the gate unmeasured, never green
    orphan = lambda n, h: f"{n}\t{n}\tX86\tH\t1\t0\t0\t0\t0\t{h}\n"
    for n, un, rc, said, unsaid in (("fresh", None, 1, "fresh (X86): a new H theorem with no use", "a RESTATED"),
                                    ("fresh", "fresh\t9\topen\tmath\t12-22\n", 0, "1 theorem(s) DECLARED to have no use", "RED B"),
                                    ("fresh", "fresh\t9\topen\t\t12-22\n", 2, "UNMEASURED: cannot read an input: ", "RED B")):
        gout = []
        got = gate_rc([*full, orphan(n, "9")], ["1", "2"], out=gout, unused=un)
        if got != rc or said not in "".join(gout) or unsaid in "".join(gout):
            fails.append(f"gate: orphan {n}, declared {un!r}: rc {got} (expected {rc}), or its words: {''.join(gout)[:300]!r}")
    gout: list = []
    gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], out=gout)
    if "SINGLE Inh (X86): its one producer is i; 0 of its 1 uses are at closed arguments\n" not in "".join(gout):
        fails.append("gate: the SINGLE line for Inh (one inhabitant, no conditional producer) was not printed")
    # the closed-use count is read from the bundle row, not fixed: 2 of 3 in this row
    gout = []
    gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], out=gout,
            bundle_rows="Inh\tDEF\tX86\t1\t3\t2\t1\t0\t0\t0\t7\tu\ti\t\t\n")
    if "SINGLE Inh (X86): its one producer is i; 2 of its 3 uses are at closed arguments\n" not in "".join(gout):
        fails.append("gate: the SINGLE line did not print the row's closed uses (2 of 3)")
    # a ONE-POINT row (inhU 1, inhC 3) prints its line, with its counts read from the row, and no SINGLE line
    gout = []
    if gate_rc([row("H", "1"), row("H", "2")], ["1", "2"], out=gout,
               bundle_rows="Pt\tDEF\tX86\t1\t4\t1\t1\t3\t0\t0\t7\tu\tp\t\t\n") != 0:
        fails.append("gate: a ONE-POINT row turned the verdict RED (it is disclosed, never gated)")
    if ("ONE-POINT Pt (X86): its one unconditional inhabitant is p, beside 3 conditional producer(s); "
            "1 of its 4 uses are at closed arguments\n") not in "".join(gout) or "SINGLE Pt" in "".join(gout):
        fails.append("gate: the ONE-POINT line for Pt (inhU 1, inhC 3, 1 of 4 closed) was not printed alone")
    for cls in ("FAIL", "ODD"):
        if gate_rc([row("H", "1"), row("H", "2"), row(cls, "9")], ["1", "2"]) != 1:
            fails.append(f"gate: a row of class {cls} did not read RED (rc 1)")
    orphan = f"o\to\tX86\tH\t1\t0\t0\t0\t0\t77\n"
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
               registry="bundle\tkind\tbodyHash\tsource\tnondegeneracy\nX\tOPEN\t7\t\t\n", report_only=True) != 2:
        fails.append("gate: a DECLARED-OPEN row with no source was not UNMEASURED (rc 2) under --report-only")
    # The pins of the bundle list, through the gate, each case in a checkout of its own. (Until 12-23 these arms edited THIS checkout's lists against its HEAD: they were
    # red over a list that was not committed yet, and since D519 emptied the bundle list the pins had none.) `Old` is listed at body 7 and has no inhabitant.
    bun = lambda n, body: f"{n}\tDEF\tX86\t1\t1\t0\t0\t0\t0\t0\t{body}\tu\t\t\t\n"
    bhead, brow = "bundle\tkind\tuses\tinhC\tbodyHash\n", lambda n, body: f"{n}\tDEF\t1\t0\t{body}\n"
    npins = 0
    for what, body, now, repin, a1, r, said in (
            ("nothing changed", "7", None, None, 0, 0, "GREEN"), ("the body changed, the row stands", "8", None, None, 1, 0, "its body changed since the baseline (listed 7, now 8)"),
            ("the body changed and the row with it", "8", bhead + brow("Old", "8"), None, 0, 1, "Old re-pinned since HEAD (bodyHash 7 -> 8)"),
            ("the same, allowed", "8", bhead + brow("Old", "8"), "selftest", 0, 0, "REPIN  "), ("a second bundle, allowed", "7", bhead + brow("Old", "7") + brow("New", "7"), "selftest", 0, 1, "delete the row, then give the bundle an inhabitant or declare it."),
            ("the count of its uses is edited, a re-pin allowed", "7", bhead + "Old\tDEF\t9\t0\t7\n", "selftest", 0, 1, "Old re-pinned since HEAD (uses 1 -> 9)"),
            ("the hash and the count are edited, a re-pin allowed", "8", bhead + "Old\tDEF\t9\t0\t8\n", "selftest", 0, 1, "Old re-pinned since HEAD (uses 1 -> 9, bodyHash 7 -> 8)"),
            ("the count of its uses is edited", "7", bhead + "Old\tDEF\t9\t0\t7\n", None, 0, 1, "Old re-pinned since HEAD (uses 1 -> 9)"),
            ("the hash is blank", "8", bhead + brow("Old", ""), None, 0, None, "cannot read an input"), ("the column is gone, allowed", "8", "bundle\tkind\tuses\tinhC\nOld\tDEF\t1\t0\n", "selftest", 0, None, "cannot read an input"),
            ("two columns of one name", "8", bhead[:-1] + "\tbodyHash\nOld\tDEF\t1\t0\t7\t8\n", None, 0, None, "cannot read an input"), ("the list is deleted", "7", "GONE", None, 0, None, "cannot read an input")):
        gout = []
        npins += 1
        got = gate_rc([two_], ["2"], out=gout, base_ref="HEAD", bundles=brow("Old", "7"), bundles_now=now, repin=repin, bundle_rows=BROW + bun("Old", body) + (bun("New", "7") if "second bundle" in what else ""))
        last_ = "vacuity gate: UNMEASURED: " if r is None else f"vacuity gate: {'RED' if a1 + r else 'GREEN'}: B=0 A1={a1} A2=0 U=0 L=0 R={r} grown=0"
        if got != (2 if r is None else 1 if a1 + r else 0) or not "".join(gout).splitlines()[-1].startswith(last_) or said not in "".join(gout):
            fails.append(f"gate, the bundles' pins: {what}: rc {got}, last line {''.join(gout).splitlines()[-1][:100]!r}, expected {last_!r} and {said!r}")
    # the nested arm (report-only): an only-nested bundle with no inhabitant is NEW; a baseline row, a registry row
    # or an inhabitant silences it; a nested alarm is listed; a baseline row whose bundle became a binder is STALE.
    # Each mutant must flip its own arm.
    NB = lambda n, uses, inh, un, an: dict(B(n, uses, inh, 0), usesNested=un, alarmsNested=an, sampleNested="s")
    nbuns = [NB("NestOnly", 0, 0, 2, 0), NB("NestInh", 0, 1, 1, 0), NB("NestReg", 0, 0, 1, 0),
             NB("NestBl", 0, 0, 3, 0), NB("NestAlarm", 0, 0, 2, 2), NB("NestNowBinder", 1, 0, 1, 0),
             NB("Plain", 2, 0, 0, 0)]
    nreg, greg = {"NestReg": {"bodyHash": "7"}}, {"GateReg": {"bodyHash": "7"}}
    nv = nested_report(nbuns, nreg, {"NestBl": {}, "NestNowBinder": {}})
    nwant = {"new": {"NestOnly", "NestAlarm"}, "alarms": {"NestAlarm"}, "stale": {"NestNowBinder"}}
    ngot = {"new": {x[0] for x in nv["new"]}, "alarms": {x[0] for x in nv["alarms"]},
            "stale": {x[0] for x in nv["stale"]}}
    for k in nwant:
        if nwant[k] != ngot[k]:
            fails.append(f"nested {k}: expected {sorted(nwant[k])}, read {sorted(ngot[k])}")
    if nv["only"] != 5:
        fails.append(f"nested only: expected 5, read {nv['only']}")
    for name, report, reg_, one in (("NestReg", nested_report, nreg, dict(B("NestReg", 0, 0, 0), usesNested=1)), ("GateReg", gated_report, greg, dict(B("GateReg", 0, 0, 0), usesGated=1))):
        if report([one], reg_, {})["new"] or [x[0] for x in report([dict(one, bodyHash="8")], reg_, {})["new"]] != [name]:
            fails.append(f"{report.__name__}: a declared bundle is excused by its name and not by its body")
    nm1 = nested_report(nbuns, {}, {"NestBl": {}, "NestNowBinder": {}})
    if "NestReg" not in {x[0] for x in nm1["new"]}:
        fails.append("nested mutant 1 (empty registry): NestReg stayed silent")
    nm2 = nested_report(nbuns, nreg, {})
    if "NestBl" not in {x[0] for x in nm2["new"]}:
        fails.append("nested mutant 2 (empty baseline): NestBl stayed silent")
    nm3 = nested_report([dict(b, usesNested=0, alarmsNested=0) for b in nbuns], nreg, {"NestBl": {}})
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
    gv = gated_report(gbuns, greg, {"GateBl": {}, "GateNowDirect": {}})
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
    gm2 = gated_report(gbuns, greg, {})
    if "GateBl" not in {x[0] for x in gm2["new"]}:
        fails.append("gated mutant 2 (empty baseline): GateBl stayed silent")
    gm3 = gated_report([dict(b, usesGated=0) for b in gbuns], greg, {"GateBl": {}})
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
                    "Old\tDEF\tX86\t1\t1\t0\t0\t0\t0\t0\t7\tu\t[anonymous]\t[anonymous]\t[anonymous]\n")
        with open(pre + "-modules.tsv", "w", encoding="utf-8") as f:
            f.write("module\ttheorems\tbundles\n")
        _, obuns, _ = read_census(pre)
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
    ours = re.search(r"\ndef ourModule\b.*?\ndef ", tsrc, re.S)
    prefixes = set(re.findall(r"\(`([A-Za-z0-9_.]+)\)\.isPrefixOf", ours.group(0))) if ours else set()
    if prefixes != set(CORPUS):
        fails.append(f"corpus: the template's ourModule names {sorted(prefixes)}, CORPUS is {sorted(CORPUS)}")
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
    print(f"vacuity selftest: {'PASS' if not fails else 'FAIL'} (gated arm: 3 arms + 3 mutants + the absent column; nested arm: 3 arms + 3 mutants + the absent column; 7 arms, 8 mutants, the lists' one form, {ngate[0]} runs of the gate, the list's rows, `prune`, the declared list and its private twins, the SINGLE line and its closed uses, the ONE-POINT line and 4 mutants, "
          f"{npins} arms on the bundles' pins; the corpus arm: imports, isOurs, {nmut} mutants + {len(CORPUS)} held out, the strip; "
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
    pr.set_defaults(fn=cmd_prune, baseline_theorems=BL_THMS, unused=UNUSED, root=ROOT)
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
