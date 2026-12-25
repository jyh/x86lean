#!/usr/bin/env python3
"""hwprobe/legs_ran.py — D775 (row 541): what each machine of a run did with the ten sets that a processor may refuse.

Most sets of the probe run on every machine. Ten need a feature that a hosted machine may not have (AVX-512, VPCLMULQDQ and so on). There the leg
asks CPUID and the system, and writes one line into `<name>_leg.out`: `RAN <processor>` or `REFUSED <processor> ...`. This reads those lines.

- A LEG THAT SAID NOTHING IS A FAULT, rc 1: no file, an empty one, two lines, another word, or no processor named. Then nobody knows what it did.
- A SET THAT EVERY LEG REFUSED IS NO FAULT, rc 0 and a `::notice` with its name. It is the draw: the forge gave no processor with the feature. The run
  read nothing of that set, and nothing is credited: harvest_readings.py takes no reading from a leg that refused, and in EVIDENCE.md a set whose rows of
  today no processor has read stands without a vendor.
Until D775 ten jobs asked this, one for each set, and each was RED at such a draw. On 2026-12-24 that was three red runs, and nothing was wrong.

The systems, the leg files and the artifact that carries each are read from hwprobe.yml and held against SETS and against the pattern of the download,
at each run and in the selftest: a leg file that is written there and not named here is a fault too.

usage: legs_ran.py DIR        DIR holds one folder for each artifact, `<artifact>-<system>`, as actions/download-artifact leaves them
       legs_ran.py --selftest
rc: 0 each leg spoke; 1 a leg did not, or the lists differ; 2 refused (no such folder, or a workflow that is not to be read)"""
import contextlib
import fnmatch
import io
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FLOW = os.path.join(os.path.dirname(HERE), ".github", "workflows", "hwprobe.yml")
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))
import portable as P  # noqa: E402

# the leg file's name: (the set, the artifact that carries it, what the set needs beyond AVX2)
SETS = {
    "aesy": ("AR", "aes", "VPCLMULQDQ"),
    "evexmov": ("AT", "evexmov", "AVX512F, DQ, BW and VL"),
    "evexsh": ("AZ", "evexsh", "set AT's four and VPCLMULQDQ"),
    "evexvnni": ("BF", "evexvnni", "set AT's four and AVX512_VNNI"),
    "evexperm2": ("BG", "evexperm2", "set AT's four and AVX512_VBMI"),
    "evexvbmi2": ("BI", "evexvbmi2", "set AT's four and AVX512_VBMI2"),
    "evexqmul": ("BL", "evexqmul", "set AT's four and AVX512_VBMI"),
    "evexgf": ("BM", "evexgf", "set AT's four and GFNI"),
    "evexcd": ("BN", "evexcd", "set AT's four and AVX512CD"),
    "evexbcst": ("BR", "evexbcst", "set AT's four, AVX512_VNNI and GFNI"),
}
LINE = re.compile(r"(RAN|REFUSED) +([^\s(].*)")      # `REFUSED (the set AT cpuid output was not read)` names no processor


WRITES = r"(?:>|\btee(?: -a)?) *(?:[\w./-]*/)?%s_leg\.out"      # `> x_leg.out`, `> hwprobe/x_leg.out`, `tee x_leg.out`


def refuse(why):
    sys.stderr.write("⛔ legs_ran: %s\n" % why)
    raise SystemExit(2)


def flow(text):
    """What hwprobe.yml says: its systems, {leg file: (set, artifact)} and the artifacts that the download asks for."""
    code = "\n".join("" if ln.lstrip().startswith("#") else ln for ln in text.splitlines())
    systems = re.findall(r"^ +os: \[([^\]]+)\]$", code, re.M)
    asked = re.findall(r"^ +pattern: '\{([^{}]+)\}-\*'$", code, re.M)
    if len(systems) != 1 or len(asked) != 1:
        refuse("hwprobe.yml has %d lists of systems and %d patterns of the shape '{a,b}-*', and one of each is read" % (len(systems), len(asked)))
    ups = [(m.start(), m[1], m[2]) for m in re.finditer(r"^ +name: ([\w-]+)-\$\{\{ matrix\.os \}\}\n +path: hwprobe/(\S+)$", code, re.M)]
    legs = {}
    for name in dict.fromkeys(re.findall(WRITES % r"(\w+)", code)):
        last = [m.end() for m in re.finditer(WRITES % name, code)][-1]
        named = set(re.findall(r"refused set (\w+) by CPUID", code[:last].rpartition("--cpuid > %s_cpuid.out" % name)[2]))
        carried = [a for at, a, path in ups if at > last and fnmatch.fnmatch(name + "_leg.out", path)]
        legs[name] = ("/".join(sorted(named)) or "?", carried[0] if carried else "none")
    return [s.strip() for s in systems[0].split(",")], legs, [a.strip() for a in asked[0].split(",")]


def differ(legs, asked):
    """Where SETS, the leg files that hwprobe.yml writes and the artifacts that it downloads are not the same."""
    mine = {n: v[:2] for n, v in SETS.items()}
    out = ["`%s_leg.out`: hwprobe.yml has set %s in artifact %s, and SETS has %s" % (
        n, *legs.get(n, ("none", "none")), "set %s in artifact %s" % mine[n] if n in mine else "no such file")
        for n in sorted(set(mine) | set(legs)) if mine.get(n) != legs.get(n)]
    want = sorted(v[1] for v in SETS.values())
    if sorted(asked) != want:
        out.append("the download asks for %s, and SETS has %s" % (", ".join(sorted(asked)), ", ".join(want)))
    return out


def read(top, systems):
    """(faults, {set: [(system, RAN or REFUSED, processor)]})"""
    faults, said = [], {}
    for name, (st, artifact, _) in SETS.items():
        for system in systems:
            rel = "%s-%s/%s_leg.out" % (artifact, system, name)
            try:
                with open(os.path.join(top, rel), encoding="utf-8") as f:
                    lines = f.read().splitlines()
            except OSError:
                faults.append("set %s on %s: there is no %s" % (st, system, rel))
                continue
            m = LINE.fullmatch(lines[0]) if len(lines) == 1 else None
            if m:
                said.setdefault(st, []).append((system, m[1], " ".join(m[2].split())))
            else:
                faults.append("set %s on %s: %s is not one line `RAN <processor>` or `REFUSED <processor>`: %r" % (st, system, rel, "\n".join(lines)[:120]))
    return faults, said


def main(top, text=None):
    if not os.path.isdir(top):
        refuse("%s is no folder" % top)
    if text is None:
        with open(FLOW, encoding="utf-8") as f:
            text = f.read()
    systems, legs, asked = flow(text)
    faults, said = read(top, systems)
    faults = differ(legs, asked) + faults
    for st, got in said.items():
        print("set %s: %s" % (st, "; ".join("%s %s %s" % g for g in got)))
    for f in faults:
        print("⛔ " + f)
    none = [st for st, got in said.items() if len(got) == len(systems) and all(w == "REFUSED" for _, w, _ in got)]
    if none:
        print("::notice title=No processor for %d of the %d sets that one may refuse::No leg of this run read set %s. The forge drew no processor with what they need. That is no disagreement, and no reading either." % (
            len(none), len(SETS), ", ".join(none)))
    print("legs_ran: %d sets, %d systems, %d faults; read by a leg: %d; refused by each leg: %d" % (
        len(SETS), len(systems), len(faults), sum(any(w == "RAN" for _, w, _ in got) for got in said.values()), len(none)))
    return 1 if faults else 0


def selftest():
    bad = []

    def say(ok, what):
        print("  %s %s" % ("ok  " if ok else "⛔ FAIL", what))
        if not ok:
            bad.append(what)

    with open(FLOW, encoding="utf-8") as f:
        text = f.read()
    systems, legs, asked = flow(text)
    say(differ(legs, asked) == [] and len(systems) > 1, "hwprobe.yml as it stands: %d leg files, their sets and artifacts and the download's pattern are SETS (%s)" % (len(legs), ", ".join(systems)))

    def moved(old, new, count=-1):
        assert old in text, old
        _, a, b = flow(text.replace(old, new, count))
        return " | ".join(differ(a, b))
    say("`evexnew_leg.out`" in moved("> evexgf_leg.out", "> evexgf_leg.out; echo x > evexnew_leg.out", 1), "a leg file that hwprobe.yml writes and SETS does not name")
    for how in ("> hwprobe/evexnew_leg.out", "| tee evexnew_leg.out"):
        say("`evexnew_leg.out`" in moved("> evexgf_leg.out", "> evexgf_leg.out; echo x " + how, 1), "and one that is written by `%s`" % how)
    say("`evexgf_leg.out`: hwprobe.yml has set none" in moved("> evexgf_leg.out", "> evexgf_leg.txt"), "a leg file of SETS that hwprobe.yml writes no more")
    say("`evexgf_leg.out`: hwprobe.yml has set none" in " | ".join(differ(*flow(re.sub(r"(?m)^(.*> evexgf_leg\.out)$", r"# \1", text))[1:])), "and one that stands in a comment alone")
    say("in artifact evexg," in moved("name: evexgf-${{", "name: evexg-${{"), "an artifact under another name")
    say("in artifact none," in moved("path: hwprobe/evexgf*.out", "path: hwprobe/evexgf.out"), "an artifact that does not take the leg file along")
    say("set ZZ in artifact evexgf" in moved("refused set BM by CPUID", "refused set ZZ by CPUID"), "a set under another name")
    say("the download asks for" in moved(",evexgf", ""), "a download that leaves one artifact out")
    for what, new in (("no list of systems", text.replace("        os: [", "        so: [")), ("no pattern of the download", text.replace("pattern: '{", "pattern: '"))):
        try:
            flow(new)
            say(False, "a workflow with %s is refused" % what)
        except SystemExit as e:
            say(e.code == 2, "a workflow with %s is refused" % what)

    def run(change=None, word="RAN", flow_text=text):
        """main's rc and output over a folder where each leg says `word`, but for what `change` does to it."""
        with tempfile.TemporaryDirectory(prefix="x86lean-legs-") as td:
            for name, (_, artifact, _) in SETS.items():
                for s in systems:
                    os.makedirs(os.path.join(td, "%s-%s" % (artifact, s)), exist_ok=True)
                    with open(os.path.join(td, "%s-%s" % (artifact, s), name + "_leg.out"), "w", encoding="utf-8") as f:
                        f.write("%s Some Processor 7 @ 3.20GHz  \n" % word)
            if change:
                change(td)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main(td, flow_text)
            return rc, buf.getvalue()

    first, last = systems[0], systems[-1]

    def write(system, body, name="evexgf"):
        def go(td):
            with open(os.path.join(td, "%s-%s" % (SETS[name][1], system), name + "_leg.out"), "w", encoding="utf-8") as f:
                f.write(body)
        return go
    rc, out = run()
    say(rc == 0 and "::notice" not in out and "read by a leg: %d; refused by each leg: 0" % len(SETS) in out, "each leg ran each set: rc 0 and no notice")
    rc, out = run(write(last, "RAN   A Processor\n"))
    say(rc == 0 and "%s RAN A Processor" % last in out, "a brand that the processor pads with spaces on the left is a processor (evexmov_probe.c prints it as CPUID gives it)")
    rc, out = run(word="REFUSED")
    say(rc == 0 and all(re.search(r"::notice .*\b%s\b" % v[0], out) for v in SETS.values()), "each leg refused each set: rc 0 and one notice that names all %d" % len(SETS))
    rc, out = run(write(first, "RAN A Processor\n"), "REFUSED")
    say(rc == 0 and "read set " in out and not re.search(r"::notice .*\bBM\b", out) and re.search(r"::notice .*\bBN\b", out), "one leg ran one set: the notice names the others alone")
    for what, change in (
            ("an empty file", write(last, "")), ("two lines", write(last, "RAN A\nREFUSED A\n")), ("another word", write(last, "SKIPPED A\n")),
            ("the word in small letters", write(last, "ran A\n")), ("a word and no processor", write(last, "RAN \n")),
            ("a leg that could not name its processor", write(last, "REFUSED (the set AT cpuid output was not read) (set AT read AVX-512 absent, so set BM was not asked)\n")),
            ("no file", lambda td: os.remove(os.path.join(td, "evexgf-" + last, "evexgf_leg.out"))),
            ("the file in the folder of another system", lambda td: os.rename(os.path.join(td, "evexgf-" + last, "evexgf_leg.out"), os.path.join(td, "evexgf-" + first, "evexgf_leg2.out")))):
        for word in ("RAN", "REFUSED"):
            rc, out = run(change, word)
            hit = [ln for ln in out.splitlines() if ln.startswith("⛔")]
            say(rc == 1 and len(hit) == 1 and hit[0].startswith("⛔ set BM on %s: " % last) and not re.search(r"::notice .*\bBM\b", out), "%s, where the other legs say %s: rc 1, that leg alone is named, and its set is in no notice" % (what, word))
    more = text.replace("os: [%s" % systems[0], "os: [windows-latest, %s" % systems[0])
    rc, out = run(flow_text=more)
    say(rc == 1 and out.count("on windows-latest: there is no ") == len(SETS), "a system more in the matrix, and no word from it: %d faults" % len(SETS))
    rc, out = run(flow_text=text.replace("refused set BM by CPUID", "refused set ZZ by CPUID"))
    say(rc == 1 and "set ZZ in artifact evexgf" in out, "a run asks the lists too, and not the selftest alone")
    try:
        main(os.path.join(HERE, "no-such-folder"), text)
        say(False, "a folder that is not there is refused")
    except SystemExit as e:
        say(e.code == 2, "a folder that is not there is refused")
    print("✅ legs_ran selftest" if not bad else "⛔ legs_ran selftest: %d arm(s) red" % len(bad))
    return 1 if bad else 0


if __name__ == "__main__":
    P.utf8_stdio()
    P.strict_flags(__file__)
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if len(sys.argv) != 2:
        sys.stderr.write(__doc__ + "\n")
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
