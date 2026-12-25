#!/usr/bin/env python3
"""NOTHING IN THE MODEL LIBRARY MAY IMPORT THE NATIVE TIER (plan v1 §3.3), read from each file's import header.

The axiom gate catches the CONSEQUENCE (a native axiom that reaches a main-tier theorem); this catches the CAUSE and names the
way to it. `scripts/check_tier_isolation.sh` is the gate that CI and the prose name; it runs this file.

⭐ D760 (item 73). Until 2026-12-24 the gate was one `grep` for a line that begins with `import X86Native`. Driven:
  * `import X86.Syntax import X86Native` on one line, and `import` with the name on the next line, read CLEAN. Lean takes both.
  * so did `public import X86Native` and `import all X86Native`, the forms of a file that begins with `module`.
  * a tree without `X86/` read CLEAN, for `2>/dev/null` hid that grep had read nothing.
  * a file of X86/ that imports a third file which imports the native tier was not asked at all.
So the header is READ here: comments and doc comments go (they nest), then `module`, `prelude` and the imports, until the first word
that belongs to none of them. Prose that names the module is therefore no finding, as before. The imports are followed through every
file of this repository, so the finding is the whole way from X86 to X86Native.

NOT SEEN: a module of a package outside this repository that would import X86Native (none can: it is this repository's own); and a name in «» that holds a dot,
`import «Lab.Helper»`: Lean loads Lab.Helper.olean there, and this looks for Lab/Helper.lean (no file of ours has such a name).

    tier_isolation.py              rc 0 clean · rc 1 the tier is imported, or does not import X86 · rc 2 REFUSED: no library to read
    tier_isolation.py --selftest   planted trees, each red for its own reason, with the old grep beside them
"""
import os
import re
import sys
import tempfile

if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from portable import strict_flags, utf8_stdio
    utf8_stdio()
    strict_flags(__file__)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NATIVE = "X86Native"
PART = r"(?:«[^»]*»|[^\s«.]+)"      # a part in «» may hold a space or a line end, and `»` ends the name unless a dot follows
NAME = rf"{PART}(?:\.{PART})*|\S"


def without_comments(text):
    """The text with each comment as one space: `--` to the line's end, and `/- … -/`, which nests."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            # Lean's `whitespace` steps over the character behind the first `/-`, so `/-/-` opens ONE comment (`/--` and `/-!` are words of their own)
            depth, i = depth + 1, i + (2 if depth or text[i + 2:i + 3] in ("-", "!") else 3)
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
            out.append(" ")
        elif depth:
            i += 1
        elif text[i] == "«":      # a name in «» is one word, and `--` or `/-` in it is no comment
            end = text.find("»", i)
            end = len(text) if end < 0 else end + 1
            out.append(text[i:end])
            i = end
        elif two == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def imports(text):
    """The modules that a Lean file's header imports. The header ends at the first word that is not a part of it."""
    words, got, i = re.findall(NAME, without_comments(text)), [], 0
    while i < len(words) and words[i] in ("module", "prelude"):
        i += 1
    while i < len(words):
        while i < len(words) and words[i] in ("public", "private", "meta"):
            i += 1
        if i >= len(words) or words[i] != "import":
            break
        i += 1
        if i + 1 < len(words) and words[i] == "all":
            i += 1
        if i < len(words):
            got.append(words[i].replace("«", "").replace("»", ""))
        i += 1
    return got


def is_native(module):
    return module == NATIVE or module.startswith(NATIVE + ".")


def check(root):
    """(rc, lines)"""
    lib = sorted(os.path.relpath(os.path.join(d, f), root) for d, _s, fs in os.walk(os.path.join(root, "X86")) for f in fs if f.endswith(".lean"))
    if not lib or not os.path.exists(os.path.join(root, "X86.lean")):
        return 2, [f"⛔ tier isolation REFUSED: {len(lib)} file(s) under X86/ and "
                   f"{'an' if os.path.exists(os.path.join(root, 'X86.lean')) else 'no'} X86.lean: there is no model library to read here"]
    read = {}

    def of(path):
        if path not in read:
            with open(os.path.join(root, path), encoding="utf-8") as fh:
                read[path] = imports(fh.read())
        return read[path]
    ways, todo, seen = [], [(p, (p,)) for p in ["X86.lean"] + lib], set(["X86.lean"] + lib)
    while todo:
        path, way = todo.pop(0)
        for m in of(path):
            if is_native(m):
                ways.append(" → ".join(way + (m,)))
                continue
            p = m.replace(".", "/") + ".lean"
            if p not in seen and os.path.exists(os.path.join(root, p)):
                seen.add(p)
                todo.append((p, way + (p,)))
    if ways:
        return 1, ["⛔ tier isolation VIOLATED: the model library imports the native tier:"] + ["   " + w for w in ways]
    out = [f"tier isolation: CLEAN — X86.lean and the {len(lib)} modules under X86/ reach no import of {NATIVE} "
           f"({sum(map(len, read.values()))} imports read in {len(read)} files)"]
    native = os.path.join(root, NATIVE + ".lean")
    if not os.path.exists(native) or "X86" not in imports(open(native, encoding="utf-8").read()):
        return 1, out + [f"⛔ {NATIVE} must import X86"]
    return 0, out + [f"tier isolation: {NATIVE} imports X86, as the tier's definition requires"]


def old_gate(root):
    """What the gate was until D760, for the arms alone: True if it would have found a violation."""
    pat = re.compile(r"^[ \t]*import[ \t]+X86Native", re.M)
    paths = [os.path.join(d, f) for d, _s, fs in os.walk(os.path.join(root, "X86")) for f in fs if f.endswith(".lean")] + [os.path.join(root, "X86.lean")]
    return any(pat.search(open(p, encoding="utf-8").read()) for p in paths if os.path.exists(p))


def selftest():
    good = {"X86.lean": "import X86.Basic\nimport X86.Syntax\n", "X86/Basic.lean": "/- prose: import X86Native -/\nimport Init\n",
            "X86/Syntax.lean": "import X86.Basic\n\n/-- the tier says\nimport X86Native\nto a reader -/\ndef a := 1\n", "X86Native.lean": "/- a /- nested -/ note -/\nimport X86\n",
            "Lab.lean": "import X86.Basic\n"}
    syn = "X86/Syntax.lean"
    arms = [  # what, the change of the good tree, the exit code, words of the answer, does the old gate see it
        ("control: the tree as it should be", {}, 0, "2 modules under X86/", None),
        ("a plain import", {syn: "import X86.Basic\nimport X86Native\n"}, 1, "X86/Syntax.lean → X86Native", True),
        ("two imports on one line", {syn: "import X86.Basic import X86Native\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("the name on the next line", {syn: "import\n  X86Native\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("a comment between the two", {syn: "import /- the -/ X86Native\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("a public import", {syn: "module\npublic import X86Native\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("import all, and public meta", {syn: "module\npublic meta import X86.Basic\nimport all X86Native\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("a name in guillemets", {syn: "import «X86Native»\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("a comment that begins with a slash", {syn: "/-/-x-/\nimport X86Native\n"}, 1, "X86/Syntax.lean → X86Native", True),
        ("inside a comment `/-/-` opens two", {syn: "/- /-/- a -/ -/ import X86Native -/\nimport X86.Basic\n"}, 0, "CLEAN", None),
        ("behind a name with a space", {syn: "import «Foo Bar»\nimport X86Native\n"}, 1, "X86/Syntax.lean → X86Native", True),
        ("behind a name that holds two dashes", {syn: "import «Foo--Bar»\nimport X86Native\nimport «Baz»\n"}, 1, "X86/Syntax.lean → X86Native", True),
        ("behind a name that holds `/-`", {syn: "import «Foo/-Bar»\nimport X86Native\n"}, 1, "X86/Syntax.lean → X86Native", True),
        ("behind a name in «» without a space", {syn: "import «A»import X86Native\n"}, 1, "X86/Syntax.lean → X86Native", False),
        ("a module of the tier's own folder", {syn: "import X86Native.More\n"}, 1, "X86/Syntax.lean → X86Native.More", True),
        ("a dot alone ends the header", {syn: "import X86.Basic\n.\nimport X86Native\n"}, 0, "CLEAN", None),
        ("the root file itself", {"X86.lean": "import X86.Basic\nimport X86Native\n"}, 1, "X86.lean → X86Native", True),
        ("by way of a third file", {syn: "import Lab\n", "Lab.lean": "import X86.Basic\nimport X86Native\n"}, 1, "X86/Syntax.lean → Lab.lean → X86Native", False),
        ("the same third file, not imported by X86", {"Lab.lean": "import X86.Basic\nimport X86Native\n"}, 0, "CLEAN", None),
        ("another module whose name begins alike", {syn: "import X86NativeNot\n"}, 0, "CLEAN", None),
        ("an import after the header is text of a command", {syn: "import X86.Basic\ndef a := 1\nimport X86Native\n"}, 0, "CLEAN", None),
        ("no X86/ at all", {syn: None, "X86/Basic.lean": None}, 2, "REFUSED: 0 file(s)", False),
        ("no X86.lean", {"X86.lean": None}, 2, "no X86.lean", None),
        ("a tier that does not import X86", {"X86Native.lean": "import X86.Basic\n"}, 1, "must import X86", None),
        ("no tier at all", {"X86Native.lean": None}, 1, "must import X86", None),
    ]
    bad = 0
    for what, change, want, words, old in arms:
        with tempfile.TemporaryDirectory(prefix="x86lean-tier-") as d:
            for p, text in {**good, **change}.items():
                if text is not None:
                    os.makedirs(os.path.dirname(os.path.join(d, p)), exist_ok=True)
                    with open(os.path.join(d, p), "w", encoding="utf-8") as fh:
                        fh.write(text)
            rc, lines = check(d)
            ok = rc == want and words in "\n".join(lines) and (old is None or old_gate(d) == old)
        print(("  ✔ " if ok else "  ⛔ ") + what + ("; the old gate said CLEAN" if old is False else "") + ("" if ok else f"   GOT rc {rc}: {lines}"))
        bad += not ok
    print(f"tier_isolation selftest: {'PASS' if not bad else 'FAIL'} ({len(arms)} arms, {bad} red)")
    return 1 if bad else 0


if __name__ == "__main__":
    if "--selftest" in sys.argv[1:]:
        sys.exit(selftest())
    code, said = check(ROOT)
    print("\n".join(said), file=sys.stderr if code else sys.stdout)
    sys.exit(code)
