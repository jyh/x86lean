#!/usr/bin/env python3
"""scripts/evidence_table.py — D691 (row 444): what holds the rule of each instruction form, one line for each form.

    evidence_table.py --write        writes docs/EVIDENCE.tsv and docs/EVIDENCE.md
    evidence_table.py --check        rc 1 if they are not what this writes (no network, no Lean)
    evidence_table.py --selftest

A form is (mnemonic, operand shape, encoding): form_sweep.py's two, and whether the bytes are EVEX, for the model has one rule for VEX and another for
EVEX, and a probe of the one says nothing of the other. The lines are the forms that the census corpus holds and the model covers (docs/FORM-COVERAGE.md.json)
and the forms of the vectors and the probes beside them. Nothing here is typed: the vectors are read from their bytes, the probes from what their generators
print, the processors from hwprobe/READINGS.tsv, the tiers from docs/COVERAGE.md.
LANE. Personal lane, public sources only."""
import collections
import glob
import json
import os
import re
import sys

import portable as P

import demand_census as D
import form_sweep as F
import harvest_readings as H

ROOT = F.ROOT
TSV, MD = os.path.join(ROOT, "docs", "EVIDENCE.tsv"), os.path.join(ROOT, "docs", "EVIDENCE.md")
HEAD = "mnemonic\toperands\tencoding\tinstances\ttier\tvectors\tsets\tvendors"
EVEX, OTHER = "EVEX", "VEX or legacy"


def corpus_forms(data, tab):
    """{(mnemonic, shape, is-EVEX): instances} of the covered classes. The census's EVEX class holds the opmask instructions as well, whose encoding is VEX,
    and its bounded class holds both encodings: there COVERAGE.md's row says which."""
    out = collections.Counter()
    for mn, sh, _ad, cols in data["rows"]:
        out[mn, sh, False] += sum(cols.values())
    for cls, mn, sh, cols in data["referees"]:
        evex = cls == "silicon-evex" and not mn.startswith("k") or cls == "bound" and any(e and not o for _t, e, o in tab.get(mn, ()))
        out[mn, sh, evex] += sum(cols.values())
    bad = sorted(f[0] for f in out if not f[2] and re.search(r"(^|,)z|\{", f[1]))
    if bad:
        raise SystemExit("⛔ evidence_table REFUSES: a ZMM register or a mask says EVEX, and the census's class does not: %s" % ", ".join(bad[:5]))
    return out


def tiers(text):
    """{mnemonic: [(tier, is the row EVEX's, is it another's)]} from the tables of COVERAGE.md."""
    out = collections.defaultdict(list)
    for ln in text.split("\n"):
        m = re.match(r"\| `([^`]+)` \| (.*) \| (T-[a-z]+) \| ", ln)
        if m:
            shapes = m.group(2).replace("EVEX", "\0")
            out[m.group(1)].append((m.group(3), "\0" in shapes, "\0" not in shapes or "VEX" in shapes or "legacy" in shapes))
    return out


def tier_of(tab, mn, evex):
    last = mn.split()[-1]
    nm = last if last in tab else D.to_roster(last, None, set(tab))
    got = sorted({t for t, e, o in tab.get(nm, ()) if (e if evex else o)})
    return "/".join(got)


def placed(sources, sets):
    """({form: {probe}}, the sources that are no set's): a source is a generator's command, a `.S` file or a hand-written C file, and each must be some set's."""
    by = collections.defaultdict(set)
    for b, d in sets.items():
        for x in ([d["gen"]] if d["gen"] else []) + d["asm"] + list(H.BY_HAND.get(b, ())):
            by[x].add(b)
    lost = sorted({x for ss in sources.values() for x in ss if x not in by})
    return {f: set().union(*(by[x] for x in ss if x in by)) for f, ss in sources.items()}, lost


def lines(corpus, vecs, probes, standing, tab):
    out = []
    for f in sorted(set(corpus) | set(vecs) | set(probes), key=lambda f: (f[0].split()[-1], f[0], f[1], f[2])):
        read = {b: standing.get(b, {}) for b in probes.get(f, ())}
        who = sorted({H.vendor(p) for ps in read.values() for p in ps})
        out.append((f[0], f[1], EVEX if f[2] else OTHER, corpus.get(f, 0), tier_of(tab, f[0], f[2]), len(vecs.get(f, ())),
                    " ".join(sorted(b[:-6] if b.endswith("_probe") else b for b, ps in read.items() if ps)), "+".join(who)))
    return out


def kind(ln):
    """What the line stands on."""
    return {(1, 1): "both", (1, 0): "x86isa alone", (0, 1): "processors alone", (0, 0): "nothing"}[bool(ln[5]), bool(ln[7])]


def tsv(ls):
    return HEAD + "\n" + "".join("\t".join(str(x) if x != "" else "-" for x in ln) + "\n" for ln in ls)


def name(ln):
    return "`%s`%s" % (ln[0], " `%s`" % ln[1] if ln[1] else " (no operand)")


def page(ls, nsets, nproc):
    """docs/EVIDENCE.md. Every number is counted here from the lines."""
    kinds = ["both", "x86isa alone", "processors alone", "nothing"]
    n = collections.Counter((kind(x), x[2]) for x in ls)
    inst = collections.Counter()
    for x in ls:
        inst[kind(x)] += x[3]
    seen = [x for x in ls if x[3]]
    tot = lambda k: sum(n[k, e] for e in (OTHER, EVEX))
    none = [x for x in ls if kind(x) == "nothing"]
    one = [x for x in ls if x[7] and "+" not in x[7]]
    bare = [x for x in ls if x[4] == ""]
    b = ["# What holds the rule of each instruction form", "",
         "*Written by `scripts/evidence_table.py` (D691). Do not edit. The lines are in [EVIDENCE.tsv](EVIDENCE.tsv).*", "",
         "A person who asks why one rule of this model should be believed finds its line in the table: the instruction, the shape of its operands (AT&T order), and",
         "its encoding. The model has one rule for a VEX instruction and another for the EVEX one of the same name, so they have a line each.", "",
         "| column | what it says | what it does not say |", "|---|---|---|",
         "| `instances` | how often compiled code of the census corpus holds the form; 0 is a form that only a test has | that a rare form is right |",
         "| `tier` | how much of the result the theorem states (COVERAGE.md: T-exact, T-frame, T-bound); `-` where that table gives the form none | that the rule is the processor's |",
         "| `vectors` | the test vectors of this form on which the model was run beside ACL2 x86isa | that the manual was read twice: x86isa is one more model |",
         "| `sets` | the sets of `hwprobe` that run this form, where a processor has read their rows as they stand today | every value: the rows are chosen |",
         "| `vendors` | who made the processors that read them (READINGS.tsv has the processor, the run and the date) | what another processor does |", "",
         "A set is said for a form if one of its functions runs it. Which rows of the set are that form's is not counted here.",
         "**Not in this table yet:** the third computation of the differential's cases, the limits of the rules that were moved to see a row fail, and a comparison with a second",
         "model of the instruction set.", "",
         "## The counts", "", "%s lines, %s of them forms that the corpus holds. %d sets, read by %d different processors." % (f"{len(ls):,}", f"{len(seen):,}", nsets, nproc), "",
         "| the form stands on | lines | VEX or legacy | EVEX | instances in the corpus |", "|---|---:|---:|---:|---:|"]
    for k in kinds:
        b.append("| %s | %s | %s | %s | %s |" % ({"both": "x86isa and processors", "nothing": "**nothing of these**"}.get(k, k), *(f"{x:,}" for x in (tot(k), n[k, OTHER], n[k, EVEX], inst[k]))))
    b += ["", "**One of the two alone** holds %s of %s lines. For the processors' share that is no choice: x86isa refuses those instructions." % (f"{tot('x86isa alone') + tot('processors alone'):,}", f"{len(ls):,}"), "",
          "## Forms that nothing here holds", "", "The model covers each. No vector runs it, and no set that a processor has read as it stands today.", "", *(["- %s, %s, %s in the corpus" % (name(x), x[2], f"{x[3]:,}") for x in none] or ["None."]), "",
          "## Forms that one vendor's processors have read", "", *(["- %s, %s: %s" % (name(x), x[2], x[7]) for x in one] or ["None: each form that a processor has read was read by an Intel and by an AMD one."]), "",
          "## Forms with no tier in COVERAGE.md", "", "%s lines, %s of them EVEX: COVERAGE.md lists most EVEX instructions by name and gives them no tier." % (f"{len(bare):,}", f"{sum(x[2] == EVEX for x in bare):,}"), ""]
    return "\n".join(b)


def derive():
    data = json.load(open(F.DOC + ".json", encoding="utf-8"))
    vs, ps = {}, {}
    vecs = F.vectors()
    F.vector_forms(vecs, vs)
    texts = F.probe_texts()
    F.probe_forms(texts, glob.glob(os.path.join(ROOT, "hwprobe", "*_ops.S")) + [os.path.join(ROOT, "hwprobe", "mxcsr_main.S")], ps)
    sets, rows = H.today_rows({g: out.encode("utf-8") for g, rc, out in texts if rc == 0 and out})
    at, lost = placed(ps, sets)
    if lost:
        raise SystemExit("⛔ evidence_table REFUSES: no set of hwprobe.yml has the rows of %s" % ", ".join(lost))
    st = H.standing(H.load(), rows)
    tab = tiers(open(os.path.join(ROOT, "docs", "COVERAGE.md"), encoding="utf-8").read())
    ls = lines(corpus_forms(data, tab), vs, at, st, tab)
    if len(ls) < 1000 or sum(x[5] for x in ls) != len(vecs):
        raise SystemExit("⛔ evidence_table REFUSES: %d lines, %d of %d vectors placed" % (len(ls), sum(x[5] for x in ls), len(vecs)))
    return tsv(ls), page(ls, sum(1 for p in st.values() if p), len({x for p in st.values() for x in p}))


def main(argv):
    P.utf8_stdio()
    P.strict_flags(__file__, argv)
    if argv == ["--selftest"]:
        return selftest()
    if argv not in (["--write"], ["--check"]):
        print(__doc__)
        return 2
    red = 0
    for path, want in zip((TSV, MD), derive()):
        rel = os.path.relpath(path, ROOT)
        if argv == ["--write"]:
            open(path, "w", encoding="utf-8").write(want)
            print("wrote", rel)
        elif not os.path.isfile(path) or open(path, encoding="utf-8").read() != want:
            print("⛔ evidence_table: %s is not what this writes. Write it again: evidence_table.py --write" % rel)
            red = 1
    if argv == ["--check"] and not red:
        print("evidence_table: CLEAN — docs/EVIDENCE.tsv and docs/EVIDENCE.md are what the vectors, the probes and hwprobe/READINGS.tsv derive")
    return red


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
    tab = tiers("| `add` | r,r | T-exact | hand | - | Vol |\n| `vrcp14pd` | z,z - EVEX.512 only | T-bound | hand | - | Vol |\n| `vpaddd` | x,x,x - VEX.128 | T-exact | hand | - | Vol |\n"
                "| `vpaddd` | z,z,z - EVEX | T-frame | hand | - | Vol |\n| `vboth` | VEX.128 and EVEX | T-exact | hand | - | Vol |\n| not a row | T-exact |\n")
    say([tier_of(tab, "vpaddd", e) for e in (False, True)] == ["T-exact", "T-frame"] and [tier_of(tab, "vboth", e) for e in (False, True)] == ["T-exact"] * 2 and [tier_of(tab, "vrcp14pd", e) for e in (False, True)] == ["", "T-bound"],
        "a tier is its own encoding's, and a row that names both speaks for both")
    say([tier_of(tab, m, False) for m in ("addq", "lock addq", "nosuch")] == ["T-exact", "T-exact", ""], "an AT&T name and a locked one are found by the census's own mapping, and an unknown name has no tier")
    data = {"rows": [["addq", "r64,r64", "-", {"a": 3, "b": 1}], ["addq", "r64,r64", "m", {"a": 2}]], "referees": [["silicon-vex", "vpaddd", "m,x,x", {"a": 5}], ["silicon-evex", "vpaddd", "m,x,x", {"a": 7}],
                                                                                                                ["silicon-evex", "kmovw", "r32,k", {"a": 1}], ["bound", "vrcp14pd", "z,z", {"a": 2}]]}
    c = corpus_forms(data, tab)
    say(c == {("addq", "r64,r64", False): 6, ("vpaddd", "m,x,x", False): 5, ("vpaddd", "m,x,x", True): 7, ("kmovw", "r32,k", False): 1, ("vrcp14pd", "z,z", True): 2},
        "instances are summed over addresses and columns; VEX and EVEX are two lines; an opmask instruction is VEX; the bounded class asks COVERAGE.md")
    say(refuses(lambda: corpus_forms({"rows": [], "referees": [["silicon-vex", "vpaddd", "z,z,z", {"a": 1}]]}, tab), "vpaddd") and refuses(lambda: corpus_forms({"rows": [["addq", "x,x{%k}", "-", {"a": 1}]], "referees": []}, tab), "addq"),
        "a ZMM register or a mask on a line that is not EVEX is refused")
    # the join, from bytes: one VEX and one EVEX vpaddd of the same shape, and a vector
    ps, vs = {}, {}
    F.probe_forms([("mk_a_rows.py", 0, '  {"v", v_at, 4, {0xc5, 0xf1, 0xfe, 0x03}},\n'), ("mk_b_rows.py --set-b", 0, '  {"e", e_at, 6, {0x62, 0xf1, 0x75, 0x08, 0xfe, 0x03}},\n')], [], ps)
    say(ps == {("vpaddd", "m,x,x", False): {"mk_a_rows.py"}, ("vpaddd", "m,x,x", True): {"mk_b_rows.py --set-b"}}, "a probe's encoding is read from its bytes (%s)" % sorted(ps))
    F.vector_forms([("one", "4801c3"), ("two", "4801c3"), ("three", "f0480103")], vs)
    say(vs == {("addq", "r64,r64", False): {"one", "two"}, ("lock addq", "r64,m", False): {"three"}}, "two vectors of one form are two, and a locked one is another form (%s)" % vs)
    sets = {"a_probe": {"gen": "mk_a_rows.py", "asm": ["a_ops.S"], "steps": ["x"]}, "b_probe": {"gen": "mk_b_rows.py --set-b", "asm": ["a_ops.S"], "steps": ["x"]}}
    at, lost = placed({**ps, ("q", "", False): {"a_ops.S"}}, sets)
    say(at["vpaddd", "m,x,x", True] == {"b_probe"} and at["q", "", False] == {"a_probe", "b_probe"} and not lost, "a generator is its set, and a shared .S file is each of its sets")
    say(placed({("q", "", False): {"new_ops.S"}}, sets)[1] == ["new_ops.S"], "a source that is no set's is named, not passed over")
    say(placed({f: {"mmx87_probe.c"} for f in [("emms", "", False)]}, {"mmx87_probe": {"gen": None, "asm": [], "steps": ["x"]}})[0] == {("emms", "", False): {"mmx87_probe"}}, "a probe written by hand in C is its own set")
    amd, intel, v = "AMD EPYC 1", "Intel(R) 2", ("1", "a" * 12, "2026-12-23")
    full = {"a_probe": {amd: v, intel: v}, "b_probe": {amd: v}}
    ls = lines(c, vs, at, full, tab)
    by = {(x[0], x[1], x[2]): x for x in ls}
    say(by["vpaddd", "m,x,x", OTHER][6:] == ("a", "AMD+Intel") and by["vpaddd", "m,x,x", EVEX][6:] == ("b", "AMD") and by["addq", "r64,r64", OTHER][5] == 2 and by["lock addq", "r64,m", OTHER][3] == 0, "each column reaches its own line")
    say([kind(by[k]) for k in (("addq", "r64,r64", OTHER), ("vpaddd", "m,x,x", EVEX), ("kmovw", "r32,k", OTHER))] == ["x86isa alone", "processors alone", "nothing"], "what a line stands on")
    gone = {(x[0], x[1], x[2]): x for x in lines(c, vs, at, {"a_probe": {}, "b_probe": {amd: v}}, tab)}
    say(gone["vpaddd", "m,x,x", OTHER][6:] == ("", "") and kind(gone["vpaddd", "m,x,x", OTHER]) == "nothing", "a set whose rows have changed since they were read holds nothing")
    t, m = tsv(ls), page(ls, 2, 2)
    say(t.count("\n") == len(ls) + 1 and all(ln.count("\t") == 7 for ln in t.split("\n")[:-1]), "a line for each form, eight cells in each")
    say("`vpaddd` `m,x,x`, EVEX: AMD" in m and "`kmovw` `r32,k`, VEX or legacy, 1 in the corpus" in m, "the page names what nothing holds and what one vendor read")
    cells = [int(x.replace(",", "")) for ln in m.split("\n") if re.match(r"\| (x86isa|processors|\*\*nothing)", ln) for x in ln.split("|")[2:3]]
    say(sum(cells) == len(ls) and len(cells) == 4, "the four counts of the page are its lines (%s)" % cells)
    print("✅ evidence_table selftest" if ok else "⛔ evidence_table selftest FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
