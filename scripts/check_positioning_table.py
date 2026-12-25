#!/usr/bin/env python3
"""Gate the G1 positioning table's PROVENANCE MARKERS and its OWED count.

WHY THIS EXISTS.  `docs/TACAS-G1-POSITIONING.md` is built on one rule: every cell
comparing x86lean against another x86 semantics is MEASURED, RECORDED, or OWED,
and **no cell is estimated**.  A positioning table is the one place a referee can
check our claims about someone else's system against the source and we cannot, so
an unmarked cell there is the most expensive kind of unmarked cell in the campaign.

The rule was PROSE, and prose does not refuse.  On 2026-09-11 the file's own §2
said "Five OWED cells" and named seven, while the table carried FIFTEEN.  The
mechanism was not carelessness: §1b filled four cells and wrote the fills into
**§1b's narrative**, leaving the TABLE's cells reading OWED; §2 was then kept in
step with §1b rather than with the table.  Three registers, one of them
load-bearing, and the debt list tracked the wrong one.

  ==> A FILL WRITTEN INTO PROSE DOES NOT REACH THE TABLE.
  ==> AND EVERY ERROR RAN THE SAME WAY: UNDER-REPORTING THE DEBT.  A
      hand-maintained list of what is missing decays toward "less is missing".

WHAT THIS DOES, in two arms.

  ARM 1 (markers).  Every data cell of every non-exempt row must carry at least
  one marker from the declared vocabulary.  A cell with none is a FINDING: it is
  a claim about another project with no provenance, which is exactly the thing
  the file promises it does not contain.

  ARM 2 (the count).  The file declares `OWED-CELLS-NOW: <n>` once.  This script
  derives the count from the TABLE and refuses if they disagree.  The declared
  literal and the table are two sources; their agreement is the gate.  Nothing
  here is derived from the prose that the literal lives in.

EXEMPTIONS ARE DECLARED AND PRINTED, NEVER SILENT.  The `role here` row says what
each system is TO US ("primary differential oracle"), not what it IS; it makes no
claim about another project and carries no marker by design.  A tool has no
concept of "not applicable", so the rule is supplied here and the tool prints
what it excluded on every run.  An exempt label that meets no row, or two, is a
FINDING (D672, row 418): the first would excuse the next row of that name unseen,
and the second excuses a row that nobody declared.

⚖️ WHAT ITS ARMS ESTABLISH (row `LB`, declared not repaired):  **REACHABILITY ONLY.**
   Every arm plants a defect and watches it red: an unmarked cell, a mis-declared count, a
   deleted table. **None establishes RATE** — none asks whether a cell that is wrong ONE TIME
   IN N would be caught, because the gate reads a whole table on every run and the question
   does not arise for it. ⇒ Its silence means *no unmarked cell is present today*, and NOT
   *this file has no way to acquire one unseen*.
   ⇒ 🔑 ***AN INSTRUMENT'S SILENCE IS NOT A MEASUREMENT OF THE THING IT WAS SILENT
     ABOUT*** (row `LB`, 2026-09-11, three seats independently). The remedy the row
     prescribes is DECLARATION, not more arms — most such arms cannot be strengthened,
     and the cost is that a reachability arm's silence gets read as coverage.

LANE.  Personal lane.  Reads one file in this repository and nothing else.
"""
import argparse, os, re, sys, pathlib

import portable

DOC = pathlib.Path(__file__).resolve().parent.parent / "docs" / "TACAS-G1-POSITIONING.md"
COLUMNS = ["x86lean", "x86isa", "K", "Sail"]

# The declared marker vocabulary.  A cell must carry at least one of these.
MARKERS = ("MEASURED", "RECORDED", "OWED")

# Declared exemptions: row label -> why.  Printed on every run.
EXEMPT_ROWS = {
    "role here": "says what each system is TO US, not what it IS; makes no claim about another project",
}

DECL_RE = re.compile(r"^\s*OWED-CELLS-NOW:\s*(\d+)\s*$", re.M)


def table_rows(text):
    """Yield (row_label, [cell, ...]) for each data row of the §1 table."""
    for line in text.split("\n"):
        if not line.startswith("| **") or line.count("|") < 5:
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        label = re.sub(r"\*", "", cells[0]).strip()
        yield label, cells[1:5]


def scan(text):
    owed, unmarked, exempted = [], [], []
    for label, cells in table_rows(text):
        if label in EXEMPT_ROWS:
            exempted.append(label)
            continue
        for col, cell in zip(COLUMNS, cells):
            if "OWED" in cell:
                owed.append((col, label))
            if not any(m in cell for m in MARKERS):
                unmarked.append((col, label, cell[:60]))
    return owed, unmarked, exempted


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--count", action="store_true", help="print the derived OWED count and exit 0")
    ap.add_argument("--selftest", action="store_true", help="drive both arms with planted defects")
    ap.add_argument("--doc", default=str(DOC))
    a = ap.parse_args(argv)

    if a.selftest:
        return selftest()

    text = pathlib.Path(a.doc).read_text(encoding="utf-8")
    owed, unmarked, exempted = scan(text)
    rows_seen = len(list(table_rows(text)))

    if a.count:
        if not rows_seen:
            print("REFUSED: no data rows", file=sys.stderr)
            return 1
        print(len(owed))
        return 0

    return verdict(a.doc, owed, unmarked, exempted, rows_seen, DECL_RE.search(text))


@portable.finding_first
def verdict(doc, owed, unmarked, exempted, rows_seen, m):
    at = os.path.relpath(doc, DOC.parent.parent)
    print(f"positioning table: {doc}")

    # ⛔⛔ VERIFY BY ARTEFACT, NEVER BY AGREEMENT-ON-NOTHING. Council 2026-09-11
    # §7, ratified: *"An empty result presented as a success appeared at FOUR
    # independent layers today, two of them ours."* This gate was a fifth, and it
    # was MINE: with the table deleted entirely it printed
    #     "declared OWED-CELLS-NOW: 0 == table: 0  ok"    rc 0
    # because `declared == len(owed)` is `0 == 0` -- THE DECLARATION AND THE
    # DERIVATION AGREED BECAUSE BOTH WERE EMPTY. Driven, not reasoned: a file
    # carrying the declaration and no table at all passed.
    # ⇒ 🔑 A GATE WHOSE SUBJECT HAS VANISHED MUST REFUSE. Two arms agreeing to
    #   the case is not corroboration; here it was the absence of both.
    #   [[feedback-two-arms-that-agree-to-the-case]]
    if not rows_seen:
        portable.first_line(at, "its table has no data rows", "Restore the table, or tell this check where it is now")
        print("\n  FINDING: the §1 table has NO DATA ROWS. The gate's subject is gone "
              "(file renamed, table reformatted, or headings changed). A gate that cannot "
              "find its subject must REFUSE, not agree with a declaration about nothing.")
        return 1

    for r in exempted:
        print(f"  EXCLUDED row '{r}' -- {EXEMPT_ROWS[r]}")
    print(f"  derived OWED cells: {len(owed)}")
    for col, label in owed:
        print(f"    OWED  {col:8s} {label}")

    rc = 0
    if sorted(exempted) != sorted(EXEMPT_ROWS):
        rc = 1
        wrong = [(r, exempted.count(r)) for r in sorted({*exempted, *EXEMPT_ROWS}) if exempted.count(r) != 1]
        portable.first_line(at, f"the exemption '{wrong[0][0]}' meets {wrong[0][1]} rows", "It stands for one: correct EXEMPT_ROWS or the table", len(wrong) - 1)
        print(f"\n  FINDING: the declared exemptions {sorted(EXEMPT_ROWS)} met the rows {sorted(exempted)}: each stands for one row, no more and no fewer")
    if unmarked:
        rc = 1
        portable.first_line(at, f"the {unmarked[0][0]} cell of row '{unmarked[0][1]}' carries no marker", f"Mark it {', '.join(MARKERS[:-1])} or {MARKERS[-1]}",
                            len(unmarked) - 1)
        print(f"\n  FINDING: {len(unmarked)} cell(s) carry no {'/'.join(MARKERS)} marker:")
        for col, label, snippet in unmarked:
            print(f"    UNMARKED  {col:8s} {label}: {snippet!r}")

    if not m:
        portable.first_line(at, "no line 'OWED-CELLS-NOW: <n>'", f"Write it, with {len(owed)}")
        print("\n  FINDING: no 'OWED-CELLS-NOW: <n>' declaration in the document")
        return 1
    declared = int(m.group(1))
    if declared != len(owed):
        portable.first_line(at, f"OWED-CELLS-NOW says {declared} and the table has {len(owed)}", "Correct the line, or the cell that is wrong")
        print(f"\n  FINDING: declared OWED-CELLS-NOW: {declared} but the TABLE carries {len(owed)}")
        return 1
    print(f"  declared OWED-CELLS-NOW: {declared} == table: {len(owed)}  ok")
    return rc


# --------------------------------------------------------------------------
# THE SELFTEST DRIVES BOTH DIRECTIONS.  A gate that has only been watched
# passing has been probed for noise and not for silence: an arm that cannot
# fire is indistinguishable from an arm that found nothing.
# --------------------------------------------------------------------------
def selftest():
    import tempfile
    base = DOC.read_text(encoding="utf-8")
    arms, red = [], 0

    def run(name, text, expect_rc, expect_sub=None, first=None):
        nonlocal red
        with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False, encoding="utf-8") as fh:
            fh.write(text); path = fh.name
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(["--doc", path])
        os.unlink(path)
        out = buf.getvalue()
        said = out.split("\n", 1)[0]                     # D782: a red run begins with the file and the cause
        ok = (rc == expect_rc) and (expect_sub is None or expect_sub in out) and \
            (said.startswith(f"FAIL {os.path.relpath(path, DOC.parent.parent)}: {first}") if expect_rc else said.startswith("positioning table: "))
        arms.append((name, ok, rc, expect_rc))
        if not ok:
            red += 1
            print(f"  x {name}: rc={rc} expected {expect_rc}; output:\n{out}")
        else:
            print(f"  v {name}: rc={rc}")
        return rc

    print("check_positioning_table --selftest")

    # ---- CONTROL FIRST.  A broken harness reds every plant, and a plant probe
    # whose control has not run tells you nothing about the plants.
    run("control: the real document passes", base, 0, "ok")

    # ---- ⛔ THE VANISHED SUBJECT. Council §7's first ratified law, and this gate
    # was an instance of it until 2026-09-12: the declaration and the derivation
    # agreed because BOTH were empty.
    run("⛔ PLANT: the table DELETED ENTIRELY is a FINDING, not `0 == 0  ok`",
        "# G1\n\nprose only, no table\n\n```\n  OWED-CELLS-NOW: 0\n```\n", 1, "NO DATA ROWS", "its table has no data rows. ")

    # ---- ARM 1: an unmarked cell is caught.
    marked = "| **decode** |"
    i = base.index(marked)
    j = base.index("\n", i)
    row = base[i:j]
    cells = row.strip().strip("|").split("|")
    # cells[0] is the row label, so cells[1] is the x86lean column.  WHICH column
    # is immaterial to this arm -- what it proves is that a cell carrying no
    # marker is caught wherever it sits.
    cells[1] = " a thing, roughly "                # provenance marker stripped
    plant1 = base[:i] + "|" + "|".join(cells) + "|" + base[j:]
    run("PLANT 1: a cell with no marker is a FINDING", plant1, 1, "UNMARKED", "the x86lean cell of row 'decode' carries no marker. ")

    # ---- ARM 2: a declared count that disagrees with the table is caught,
    # in BOTH directions -- over-declared and under-declared.
    plant2 = base.replace("OWED-CELLS-NOW: 0", "OWED-CELLS-NOW: 3", 1)
    run("PLANT 2a: over-declared count is a FINDING", plant2, 1, "but the TABLE carries", "OWED-CELLS-NOW says 3 and the table has 0. ")

    # under-declared: put a real OWED back in the table, leave the literal at 0
    k = base.index("| **decode** |")
    l = base.index("\n", k)
    row2 = base[k:l]
    c2 = row2.strip().strip("|").split("|")
    c2[2] = " **OWED** "   # cells[0]=label, so this is the x86isa column
    plant3 = base[:k] + "|" + "|".join(c2) + "|" + base[l:]
    run("PLANT 2b: under-declared count is a FINDING", plant3, 1, "but the TABLE carries", "OWED-CELLS-NOW says 0 and the table has 1. ")

    # ---- ARM 3: a missing declaration is a FINDING, not a silent pass.
    plant4 = base.replace("OWED-CELLS-NOW: 0", "OWED-CELLS: nil", 1)
    run("PLANT 3: a missing declaration is a FINDING", plant4, 1, "no 'OWED-CELLS-NOW", "no line 'OWED-CELLS-NOW: <n>'. ")

    # ---- ARM 4: the EXEMPTION is real -- the exempt row is unmarked in the
    # live document, so if the exemption were dropped the control would red.
    # Prove the exemption is load-bearing rather than decorative.
    saved = EXEMPT_ROWS.copy()
    EXEMPT_ROWS.clear()
    run("PLANT 4: without the declared exemption the real doc REDS "
        "(the exemption is load-bearing, not decorative)", base, 1, "UNMARKED", "the x86lean cell of row 'role here' carries no marker (and ")
    EXEMPT_ROWS.update(saved)

    # ---- ARM 5 (D672): an exemption stands for ONE row.
    EXEMPT_ROWS["no such row"] = "a plant"
    run("PLANT 5a: an exemption that meets no row is a FINDING", base, 1, "each stands for one row", "the exemption 'no such row' meets 0 rows. ")
    del EXEMPT_ROWS["no such row"]
    m = base.index("| **" + next(iter(EXEMPT_ROWS)))
    n = base.index("\n", m) + 1
    run("PLANT 5b: a second row under an exempt label is a FINDING", base[:n] + base[m:n] + base[n:], 1, "each stands for one row", "the exemption 'role here' meets 2 rows. ")
    # both at once: as many rows as exemptions, and not the same ones
    EXEMPT_ROWS["no such row"] = "a plant"
    run("PLANT 5c: a dead exemption beside a second exempt row is a FINDING", base[:n] + base[m:n] + base[n:], 1, "each stands for one row", "the exemption 'no such row' meets 0 rows (and 1 more). ")
    del EXEMPT_ROWS["no such row"]

    print(f"\n  arms={len(arms)} red={red}")
    return 1 if red else 0


if __name__ == "__main__":
    sys.exit(main())
