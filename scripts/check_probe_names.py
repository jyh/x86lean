#!/usr/bin/env python3
"""scripts/check_probe_names.py — row 244 (the Z3-C11b seal's §1): no two hwprobe sources DEFINE the same probe function name.

WHY. Every hwprobe set names its functions `<letter>_<name>` and the silicon join (`primitive_census.py`'s
SILICON_PATHS) attributes a probed row to a set BY NAME. Two seals on the Z3 stack (set BK's, `v_`, and set BL's, `p_`) called
their prefix "unused" after checking `FN(` labels and `<p>_vp` strings only; the older probes (the simda sets, the original
SSE set) define their functions with `.globl SYM(name)` and plain labels, which that check never read. The Z3-C11b seal's census
over every source found the two prefixes shared and, by luck, no NAME shared. This gate makes that census a refusal:
  ⛔ a name DEFINED in two `hwprobe/*.S` files is refused, naming the name and both files;
  ⛔ a `<stem>_bytes.py` key (a generator's declared encodings) that its own `<stem>_ops.S` does not define is refused.
A shared PREFIX is not refused (D373's two simda sets share `v_` by design); a shared NAME is.

WHAT COUNTS AS A DEFINITION, in a `.S` with its `/* */` comments, `//` comments and `#define` lines removed:
  `FN(name)` · `AT(name)` · `.globl SYM(name)` / `.global SYM(name)` · `.globl name` / `.globl _name` · a label
  `SYM(name):` or `name:` at the start of a line (numeric local labels are not names). Every operand of a `.globl` list is
  read, and `;` separates statements (D541 §2).
NOT READ (printed beside the verdict): functions defined in C (`*.c`), names a macro other than FN/AT/SYM builds, and the
generated rows headers (`*_rows.h`, untracked; each is its generator's own `.S` names).

Usage: check_probe_names.py [--root DIR] [--selftest]
  --root DIR   read DIR (a copy of hwprobe/) instead of the tree's hwprobe/ (the red-first run plants into a copy)
  rc 0 CLEAN · rc 1 a collision or an unpaired key, each named · rc 2 REFUSED: no .S file or no name was read
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import portable as P  # noqa: E402

DEFS = [
    ("FN", re.compile(r"(?m)^\s*FN\((\w+)\)")),
    ("AT", re.compile(r"(?m)^\s*AT\((\w+)\)")),
    ("SYM label", re.compile(r"(?m)^\s*SYM\((\w+)\)\s*:")),
    ("label", re.compile(r"(?m)^\s*([A-Za-z_]\w*)\s*:")),
]
# ⭐ D541 §2 (kent's LOW 2 on #263): a `.globl`/`.global` directive is read OPERAND BY OPERAND, so the second symbol of
# `.globl SYM(a), SYM(b)` is a definition too (the single-regex reader took the first only).
GLOBL = re.compile(r"\.glob(?:a)?l\s+([^\n]+)")
GLOBL_OPERAND = [("globl SYM", re.compile(r"^SYM\((\w+)\)$")), ("globl", re.compile(r"^_?([A-Za-z_]\w*)$"))]
KEY = re.compile(r'(?m)^\s*"(\w+)"\s*:')


def strip(text):
    """The `.S` text a definition is read from: comments and `#define` lines removed (the FN macro's own body names a
    parameter, never a function)."""
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    text = re.sub(r"(?m)^\s*#\s*define[^\n]*(?:\\\n[^\n]*)*", "", text)
    # ⭐ D541 §2 (kent's NOTE 2 on #263): `;` separates statements, so `nop; FN(x)` defines x at a statement start
    return text.replace(";", "\n")


def definitions(sources):
    """{name: {file, ...}} and {shape: count} over {file: text} of `.S` sources."""
    defs, shapes = {}, {}
    for f, text in sources.items():
        body = strip(text)
        found = [(shape, name) for shape, rx in DEFS for name in rx.findall(body)]
        for operands in GLOBL.findall(body):
            for op in operands.split(","):
                for shape, rx in GLOBL_OPERAND:
                    m = rx.match(op.strip())
                    if m:
                        found.append((shape, m.group(1)))
                        break
        for shape, name in found:
            if name == "SYM":
                continue
            defs.setdefault(name, set()).add(f)
            shapes[shape] = shapes.get(shape, 0) + 1
    return defs, shapes


def judge(sources, bytes_modules):
    """(rc, lines). sources: {file.S: text}; bytes_modules: {stem_bytes.py: text}."""
    defs, shapes = definitions(sources)
    out = []
    if not sources or not defs:
        return 2, ["⛔ check_probe_names: REFUSED — %d .S file(s) and %d name(s) read; a census of nothing is not CLEAN"
                   % (len(sources), len(defs))]
    bad = 0
    for name in sorted(defs):
        if len(defs[name]) > 1:
            out.append("⛔ %s is DEFINED in %d files: %s" % (name, len(defs[name]), ", ".join(sorted(defs[name]))))
            bad += 1
    keys = 0
    for bm, text in sorted(bytes_modules.items()):
        own = bm[:-len("_bytes.py")] + "_ops.S"
        for k in KEY.findall(text):
            keys += 1
            where = defs.get(k, set())
            if own not in where:
                out.append("⛔ %s declares %s, which its own %s does not define%s" % (
                    bm, k, own, (" (defined in %s)" % ", ".join(sorted(where))) if where else " (defined nowhere)"))
                bad += 1
    out.append("  NOT READ: functions defined in C (*.c), names built by a macro other than FN/AT/SYM, and the generated "
               "*_rows.h headers")
    out.append("  LIMIT: a plain label counts as a name (this gate's definition), so a local label like `done:` in two sets "
               "would refuse; the tree has none today (kent's NOTE 1 on #263)")
    verdict = ("check_probe_names: %s — %d .S file(s), %d defined name(s) (%s); %d bytes module(s), %d declared key(s); "
               "%d finding(s)" % ("CLEAN" if not bad else "FAILED", len(sources), len(defs),
                                  ", ".join("%s %d" % kv for kv in sorted(shapes.items())), len(bytes_modules), keys, bad))
    return (1 if bad else 0), out + [verdict]


def read_tree(hw):
    src = {os.path.basename(f): open(f, encoding="utf-8", errors="replace").read()
           for f in sorted(glob.glob(os.path.join(hw, "*.S")))}
    bm = {os.path.basename(f): open(f, encoding="utf-8").read() for f in sorted(glob.glob(os.path.join(hw, "*_bytes.py")))}
    return src, bm


def selftest():
    src, bm = read_tree(os.path.join(ROOT, "hwprobe"))
    defs, _ = definitions(src)
    ok = True

    def arm(what, cond):
        nonlocal ok
        print(("  ✔ " if cond else "  ⛔ ") + what)
        ok = ok and cond
    rc0, lines0 = judge(src, bm)
    arm("control: the tree reads CLEAN (%s)" % lines0[-1], rc0 == 0)
    # an existing name from each definition shape the tree uses, so every plant collides with a REAL name
    fn_name = next(n for n in sorted(defs) if any(re.search(r"(?m)^\s*FN\(%s\)" % n, strip(src[f])) for f in defs[n]))
    sym_name = next((n for n in sorted(defs)
                     if any(re.search(r"\.globl\s+SYM\(%s\)" % n, src[f]) and not re.search(r"FN\(%s\)" % n, src[f])
                            for f in defs[n])), None)
    arm("the tree has a `.globl SYM(...)`-only name to plant against (%s)" % sym_name, sym_name is not None)
    at_name = next((n for n in sorted(defs) if any(re.search(r"(?m)^\s*AT\(%s\)" % n, strip(src[f])) for f in defs[n])), None)
    arm("the tree has an `AT(...)` name to plant against (%s)" % at_name, at_name is not None)
    plants = [
        ("an FN(%s) in a new set" % fn_name, "FN(%s)\n" % fn_name),
        ("a `.globl SYM(%s)` in a new set (the shape set BK's and set BL's seals never read)" % sym_name,
         "        .globl SYM(%s)\nSYM(%s):\n" % (sym_name, sym_name)),
        ("a bare label %s: in a new set" % fn_name, "%s:\n        ret\n" % fn_name),
        ("a plain `.globl _%s` in a new set" % fn_name, "        .globl _%s\n" % fn_name),
        # ⭐ D541 §2 (kent's LOW 1 on #263): each shape ALONE, so no shape covers for another; before these, a reader
        # dropping AT, `.globl SYM` or the `SYM(name):` label alone left every arm green
        ("an AT(%s) alone in a new set" % at_name, "AT(%s)\n" % at_name),
        ("a lone `.globl SYM(%s)` in a new set" % sym_name, "        .globl SYM(%s)\n" % sym_name),
        ("a lone `SYM(%s):` label in a new set" % sym_name, "SYM(%s):\n" % sym_name),
        # kent's LOW 2: the second symbol of a directive; NOTE 2: a definition after `;`
        ("the SECOND symbol of `.globl SYM(zz_a), SYM(%s)`" % sym_name, "        .globl SYM(zz_a), SYM(%s)\n" % sym_name),
        ("an FN(%s) after `nop;` on one line" % fn_name, "        nop; FN(%s)\n" % fn_name),
    ]
    for what, text in plants:
        rc, lines = judge(dict(src, **{"zzplant_ops.S": text}), bm)
        hit = [l for l in lines if l.startswith("⛔ ") and "zzplant_ops.S" in l]
        arm("REFUSED: %s (rc %d, %d finding(s) naming the plant)" % (what, rc, len(hit)), rc == 1 and len(hit) == 1)
    # each comment plant is a shape a pattern WOULD read without the stripping (a line-start FN inside a block comment;
    # an unanchored `.globl SYM(...)` after `//`), so the arm tests the stripping, not the anchoring
    for what, text in [("a line-start FN(...) inside a /* block comment */", "/*\nFN(%s)\n*/\n" % fn_name),
                       ("a `.globl SYM(...)` after //", "        // .globl SYM(%s)\n" % sym_name),
                       ("the FN macro's own #define", "#define FN(name) .globl SYM(name); SYM(name):\n")]:
        rc, lines = judge(dict(src, **{"zzplant_ops.S": text}), bm)
        arm("NOT a definition: %s (rc %d)" % (what, rc), rc == 0)
    # the bytes arms plant a SYNTHETIC module paired with a real set (the tree may carry none: master predates them)
    own_s = next(f for f in sorted(src) if f.endswith("_ops.S") and any(f in fs for fs in defs.values()))
    own_name = next(n for n in sorted(defs) if defs[n] == {own_s})
    some_bm = own_s[:-len("_ops.S")] + "_bytes.py"
    base_bm = bm.get(some_bm, 'BYTES = {\n') + '    "%s": "90",\n' % own_name
    rc, lines = judge(src, dict(bm, **{some_bm: base_bm}))
    arm("control: a bytes module whose key its own %s defines reads CLEAN (rc %d)" % (own_s, rc), rc == 0)
    rc, lines = judge(src, dict(bm, **{some_bm: base_bm + '    "zz_not_defined_anywhere": "90",\n'}))
    arm("REFUSED: a bytes key its own .S does not define (rc %d)" % rc, rc == 1 and any("defined nowhere" in l for l in lines))
    other = next(n for n in sorted(defs) if own_s not in defs[n])
    rc, lines = judge(src, dict(bm, **{some_bm: base_bm + '    "%s": "90",\n' % other}))
    arm("REFUSED: a bytes key another set's .S defines (%s; rc %d)" % (other, rc),
        rc == 1 and any("defined in" in l for l in lines))
    rc, lines = judge({}, {})
    arm("REFUSED, rc 2: an empty population (rc %d)" % rc, rc == 2)
    rc, lines = judge({"zz_ops.S": "/* nothing */\n"}, {})
    arm("REFUSED, rc 2: sources with no name (rc %d)" % rc, rc == 2)
    print("✅ check_probe_names selftest" if ok else "⛔ check_probe_names selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    hw = os.path.join(ROOT, "hwprobe")
    if "--root" in sys.argv:
        i = sys.argv.index("--root")
        if i + 1 >= len(sys.argv):
            print("⛔ check_probe_names: --root needs a directory")
            return 2
        hw = sys.argv[i + 1]
    src, bm = read_tree(hw)
    rc, lines = judge(src, bm)
    print("\n".join(lines))
    return rc


if __name__ == "__main__":
    sys.exit(main())
