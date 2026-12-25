#!/usr/bin/env python3
"""encoding_sweep.py — D524 (row 229): does the corpus run an EVEX ENCODING that no hwprobe function runs?

The census credits an EVEX mnemonic by its disassembly TEXT, and silicon referees the BYTES a probe function runs. Two
encodings can share one text: Z3-C4's §11 (row 228) found the census crediting vmovq's EVEX memory forms (277 instances) on silicon
rows of clang's encodings (F3 0F W1 7E, 66 0F W1 D6) while the corpus, built by GNU as, runs only GNU's (66 0F W1 6E,
66 0F W1 7E). This tool asks that question of EVERY mnemonic an EVEX probe referees:

  probes  every hwprobe/*_ops.S assembled by clang (x86-64 ELF); the instruction at each `<name>_at` label is the one
          the probe compares, so that is the encoding it runs
  corpus  every ELF file under --corpus (a symlink is the same binary: read once), unmasked EVEX instructions only
  key     map · pp · W · opcode · register/memory (ModRM.mod) · EVEX length (L'L)

A corpus key of a refereed mnemonic that no probe function runs is UNREFEREED. A known one is declared in
scripts/encoding_sweep_baseline.tsv with its reason; a NEW one fails (rc 1), and so does a baseline line whose key is
now refereed or gone (STALE: the declaration outlived its condition).

NOT READ, and printed beside every verdict: opmask, zeroing and embedded broadcast/rounding encodings (wave Z2's); VEX
and legacy encodings (their referee is the x86isa differential, through x86isa's own decoder, TRUSTBASE); a mnemonic no EVEX
probe referees (it is not credited on the EVEX line); the corpus's DEMAND for a key (instances are printed, not judged).

Usage: encoding_sweep.py --corpus DIR [--rev REV] [--json OUT]
         --rev REV  read the probes' *_ops.S at a git revision instead of the tree (red backwards: at d832bea the sweep
                    must report vmovq's two GNU memory encodings, the finding of Z3-C4's §11, row 228)
       encoding_sweep.py --selftest   (no corpus, no assembler: synthetic listings)
rc 0 clean (every unrefereed key baselined) · 1 a NEW key or a STALE baseline line · 2 refused (no probe function, no
corpus file or no unmasked EVEX instance read, or a baseline line malformed or duplicated) · an unknown flag is refused
by portable.strict_flags with its own rc (1)
"""
import collections
import contextlib
import io
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import portable as P  # noqa: E402

BASELINE = os.path.join(ROOT, "scripts", "encoding_sweep_baseline.tsv")
# An objdump line: address, the bytes column, the mnemonic, the operands. A FULL bytes column ends in a TAB, not a space
# (LLVM objdump, a 10-byte encoding): a regex that wants a space after every byte takes the last byte as the mnemonic
# and the instruction vanishes from its row (the scratch sweep's second needle defect, D524 §2). GNU objdump prints
# `{evex} ` before the mnemonic where the registers alone would allow a VEX encoding.
LINE = re.compile(r"^\s*[0-9a-f]+:\s+((?:[0-9a-f]{2}[ \t])+)\s*(?:\{evex\}\s+)?([a-z][a-z0-9.]*)\s*(.*)$")
LABEL = re.compile(r"^[0-9a-f]+ <_?(\w+)_at>:")
MAPS = {1: "0F", 2: "0F38", 3: "0F3A", 5: "MAP5", 6: "MAP6"}
PPS = {0: "NP", 1: "66", 2: "F3", 3: "F2"}
# ⭐ D524 §5 (the read's L3): a segment override (26 2E 36 3E 64 65) or an address-size prefix (67) may precede 62 on an EVEX
# instruction; the key reads past them. And kent's M1: the corpus prefilter reads both objdump dialects, LLVM's `: 62 ` and
# GNU's `:<TAB>62 `, a prefix or several between.
SKIP = (0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x67)
EVEX_AT = re.compile(r":\s+(?:(?:2e|26|36|3e|64|65|67)\s+)*62\s")


def insn(line):
    """(mnemonic, [byte ints], operands) of one objdump line, or None."""
    m = LINE.match(line)
    if not m:
        return None
    return m.group(2), [int(x, 16) for x in m.group(1).split()], m.group(3)


def evex_key(bs):
    """(key, plain) for an EVEX encoding, else None. `plain` is False for an opmask, zeroing or EVEX.b encoding.
    key = (map, pp, W, opcode, 'reg'|'mem', length in bits). ModRM.mod is IN the key: vmovq's GPR form and its memory
    form share 66 0F W1 6E, and without it the scratch sweep's control read 0 (D524 §2)."""
    while bs and bs[0] in SKIP:
        bs = bs[1:]
    if len(bs) < 6 or bs[0] != 0x62:
        return None
    p0, p1, p2, opc, modrm = bs[1], bs[2], bs[3], bs[4], bs[5]
    plain = (p2 & 7) == 0 and not (p2 >> 7) & 1 and not (p2 >> 4) & 1
    key = (MAPS.get(p0 & 7, "m%d" % (p0 & 7)), PPS[p1 & 3], p1 >> 7, opc, "reg" if modrm >> 6 == 3 else "mem",
           128 << ((p2 >> 5) & 3))
    return key, plain


def fmt(k):
    return "%s.%s.W%d %02X/%s.%d" % k


def probe_listing_keys(listing):
    """{mnemonic: {key}} and the function count from one probe object's `objdump -d` text: the first instruction after
    each `<name>_at>:` label."""
    keys, n, want = collections.defaultdict(set), 0, False
    for ln in listing.splitlines():
        if LABEL.match(ln):
            want = True
            continue
        if want:
            r = insn(ln)
            if r:
                want = False
                k = evex_key(r[1])
                if k:
                    keys[r[0]].add(k[0])
                    n += 1
    return keys, n


def probe_keys(rev=None):
    """{mnemonic: {key}}, sets read, functions read. Each *_ops.S assembled by clang, at the tree or at `rev`."""
    keys, sets, fns, refused = collections.defaultdict(set), 0, 0, []
    with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-") as td:
        hw = os.path.join(td, "hwprobe")
        if rev:
            os.makedirs(hw)
            names = subprocess.run(["git", "ls-tree", "--name-only", rev, "hwprobe/"], cwd=ROOT, capture_output=True,
                                   text=True, check=True).stdout.split()
            for nm in names:   # every file: an *_ops.S may include a sibling
                data = subprocess.run(["git", "show", "%s:%s" % (rev, nm)], cwd=ROOT, capture_output=True, check=True).stdout
                open(os.path.join(td, nm), "wb").write(data)
        else:
            hw = os.path.join(ROOT, "hwprobe")
        for s in sorted(glob.glob(os.path.join(hw, "*_ops.S"))):
            o = os.path.join(td, os.path.basename(s) + ".o")
            r = subprocess.run(["clang", "-target", "x86_64-unknown-linux-gnu", "-c", s, "-o", o], capture_output=True,
                               text=True)
            if r.returncode:
                refused.append(os.path.basename(s))
                continue
            k, n = probe_listing_keys(subprocess.run(["objdump", "-d", o], capture_output=True, text=True).stdout)
            if n:
                sets += 1
                fns += n
                for mn, ks in k.items():
                    keys[mn] |= ks
    return keys, sets, fns, refused


def elf_files(corpus):
    """Every regular ELF file under `corpus`, a symlink skipped (the file it names is read once, under its own name).
    `os.walk`, not `glob("**")`: the glob skips dot-directories, so libtool's `.libs/` went unread (kent's L2). And a
    symlinked DIRECTORY is not followed (row 249, kent's LOW 2 on the fix): a file reached through one is read once, under
    its real path, where `glob("**")` read it twice; a corpus with such a directory reads FEWER instances than it did."""
    out = []
    for f in sorted(os.path.join(d, n) for d, _ds, ns in os.walk(corpus) for n in ns):
        if os.path.islink(f) or not os.path.isfile(f):
            continue
        with open(f, "rb") as fh:
            if fh.read(4) == b"\x7fELF":
                out.append(f)
    return out


def objdump_lines(path):
    p = subprocess.Popen(["objdump", "-d", path], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    for ln in p.stdout:
        yield ln
    p.wait()


def corpus_keys(corpus, disasm=objdump_lines):
    """Counter[(mnemonic, key)], {(mnemonic, key): Counter[column]}, files read. Unmasked EVEX only."""
    cnt, cols, files = collections.Counter(), collections.defaultdict(collections.Counter), elf_files(corpus)
    for f in files:
        col = os.path.relpath(f, corpus).split(os.sep)[0]
        for ln in disasm(f):
            if not EVEX_AT.search(ln):
                continue
            r = insn(ln)
            k = r and evex_key(r[1])
            if not k or not k[1]:
                continue
            cnt[(r[0], k[0])] += 1
            cols[(r[0], k[0])][col] += 1
    return cnt, cols, len(files)


def read_baseline(path=BASELINE):
    """{(mnemonic, formatted key): reason}. A line is `mnemonic<TAB>key<TAB>reason`; `#` lines are comments."""
    out = {}
    if not os.path.exists(path):
        return out
    for i, ln in enumerate(open(path, encoding="utf-8"), 1):
        if not ln.strip() or ln.startswith("#"):
            continue
        f = ln.rstrip("\n").split("\t")
        if len(f) != 3 or not f[2].strip():
            raise ValueError("%s:%d: not `mnemonic<TAB>key<TAB>reason`" % (path, i))
        if (f[0], f[1]) in out:
            raise ValueError("%s:%d: %s %s is baselined twice" % (path, i, f[0], f[1]))
        out[(f[0], f[1])] = f[2]
    return out


def judge(probe, cnt, baseline):
    """(rows, new, accepted, stale). rows: every corpus (mnemonic, key) of a refereed mnemonic."""
    rows = []
    for (mn, k), n in sorted(cnt.items(), key=lambda x: (x[0][0], fmt(x[0][1]))):
        if mn in probe:
            rows.append((mn, k, n, k in probe[mn]))
    un = {(mn, fmt(k)): n for mn, k, n, ok in rows if not ok}
    new = sorted(x for x in un if x not in baseline)
    accepted = sorted(x for x in un if x in baseline)
    stale = sorted(x for x in baseline if x not in un)
    return rows, new, accepted, stale


LIMITS = ("NOT READ: opmask, zeroing and embedded broadcast/rounding encodings (Z2's); VEX and legacy encodings (the "
          "differential's, through x86isa's own decoder); mnemonics no EVEX probe referees; demand is printed, never judged; ModRM only "
          "as register (mod 11) or memory, so a memory form's addressing (displacement size, disp8*N compression, SIB, "
          "RIP-relative) is one key; a baseline reason's content (only its presence)")


def main_run(corpus, rev, out_json, probe_fn=probe_keys, corpus_fn=corpus_keys, baseline_path=BASELINE):
    """The gate's verdict: rc 0 CLEAN, 1 NEW or STALE, 2 REFUSED (nothing read, or an unreadable baseline). The probe and
    corpus sides are arguments so the selftest drives this function itself (kent's M3: it never ran before)."""
    # Row 249 (kent's LOW 1 on #257): the baseline is read FIRST, so a malformed or duplicated line refuses before the
    # corpus pass (an objdump of every file), not after it.
    try:
        baseline = read_baseline(baseline_path)
    except ValueError as e:
        print("⛔ encoding_sweep REFUSES: the baseline is unreadable: %s" % e)
        return 2
    probe, sets, fns, refused = probe_fn(rev)
    cnt, cols, nfiles = corpus_fn(corpus)
    if not fns or not nfiles or not sum(cnt.values()):
        print("⛔ encoding_sweep REFUSES: read %d probe function(s), %d corpus file(s) and %d unmasked EVEX instance(s); a "
              "sweep over nothing is not a clean sweep" % (fns, nfiles, sum(cnt.values())))
        return 2
    rows, new, accepted, stale = judge(probe, cnt, baseline)
    print("encoding_sweep: probes%s: %d sets, %d functions, %d EVEX mnemonics%s; corpus: %d ELF files, %d (mnemonic, "
          "encoding) pairs over refereed mnemonics, %d instances"
          % (" at " + rev if rev else "", sets, fns, len(probe),
             (" (assembler refused %s)" % ", ".join(refused)) if refused else "", nfiles, len(rows),
             sum(r[2] for r in rows)))
    for mn, k, n, ok in rows:
        if not ok:
            tag = "accepted" if (mn, fmt(k)) in accepted else "NEW"
            print("  %-8s %-16s %-20s %6d  %s   probe runs: %s" % (
                tag, mn, fmt(k), n, dict(cols[(mn, k)]), ", ".join(sorted(fmt(x) for x in probe[mn]))))
    for mn, kf in stale:
        print("  STALE    %-16s %-20s  baselined, but no corpus instance is unrefereed now: delete the line" % (mn, kf))
    if out_json:
        json.dump([{"mnemonic": mn, "encoding": fmt(k), "corpus": n, "refereed": ok, "columns": dict(cols[(mn, k)])}
                   for mn, k, n, ok in rows], open(out_json, "w", encoding="utf-8"), indent=1)
    verdict = "FAIL" if new or stale else "CLEAN"
    print("encoding_sweep: %s — %d unrefereed: %d NEW, %d accepted (baseline), %d stale baseline line(s). %s"
          % (verdict, len(new) + len(accepted), len(new), len(accepted), len(stale), LIMITS))
    return 1 if new or stale else 0


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and c
    # parsing: the TAB-terminated full bytes column, an ordinary line, GNU's {evex} pseudo-prefix
    full = "   4ec91: 62 e1 fd 08 6e 89 fe ff ff ff\tvmovq\t-0x2(%rcx), %xmm17"
    short = "  150a1: 62 f1 fd 08 d6 0b                \tvmovq\t%xmm1, (%rbx)"
    gnu = "   4:\t62 f1 fd 08 7e 0b    \t{evex} vmovq %xmm1,(%rbx)"
    a, b, c = insn(full), insn(short), insn(gnu)
    say(a and a[0] == "vmovq" and len(a[1]) == 10, "a FULL bytes column ending in a TAB parses as vmovq, 10 bytes (%s)"
        % ((a and (a[0], len(a[1]))),))
    say(b and b[0] == "vmovq" and len(b[1]) == 6 and c and c[0] == "vmovq" and len(c[1]) == 6,
        "an ordinary line and GNU's `{evex} vmovq` parse as vmovq, 6 bytes")
    # the key: register vs memory, length, the masked exclusion
    kr = evex_key([0x62, 0xf1, 0xfd, 0x08, 0x6e, 0xd0])[0]
    km = evex_key([0x62, 0xf1, 0xfd, 0x08, 0x6e, 0x13])[0]
    say(kr != km and fmt(kr) == "0F.66.W1 6E/reg.128" and fmt(km) == "0F.66.W1 6E/mem.128",
        "vmovq's GPR and memory forms share 66 0F W1 6E and differ in the key (%s | %s)" % (fmt(kr), fmt(km)))
    k512 = evex_key([0x62, 0xf1, 0xf5, 0x48, 0xef, 0x13])[0]
    k256 = evex_key([0x62, 0xf1, 0xf5, 0x28, 0xef, 0x13])[0]
    say(k512 != k256 and fmt(k256).endswith("mem.256"), "the EVEX length is in the key (%s | %s)" % (fmt(k256), fmt(k512)))
    say(not evex_key([0x62, 0xf1, 0xf5, 0x29, 0xef, 0x13])[1] and not evex_key([0x62, 0xf1, 0xf5, 0xa8, 0xef, 0x13])[1]
        and not evex_key([0x62, 0xf1, 0xf5, 0x38, 0xef, 0x13])[1] and evex_key([0x62, 0xf1, 0xf5, 0x28, 0xef, 0x13])[1],
        "an opmask, a zeroing and an EVEX.b encoding are not plain; the unmasked one is")
    say(evex_key([0xc5, 0xf9, 0xd6, 0x07, 0x00, 0x00]) is None, "a VEX encoding is not keyed")
    # the probe listing: the instruction AT each label, nothing else
    plist = ("0000000000000000 <y_f>:\n   0:\t62 f1 fd 08 6f 0f    \tvmovdqa64 (%rdi), %xmm1\n"
             "0000000000000006 <y_f_at>:\n   6:\t62 f1 fe 08 7e 13    \tvmovq (%rbx), %xmm2\n"
             "   c:\t62 f1 fd 08 d6 0b    \tvmovq %xmm1, (%rbx)\n")
    pk, pn = probe_listing_keys(plist)
    say(pn == 1 and set(pk) == {"vmovq"} and {fmt(k) for k in pk["vmovq"]} == {"0F.F3.W1 7E/mem.128"},
        "a probe listing yields the ONE instruction at its `_at` label (%d: %s)"
        % (pn, {m: sorted(fmt(k) for k in ks) for m, ks in pk.items()}))
    # the verdict: control, plant, baseline, stale — over the shape of Z3-C4's §11 (row 228)
    clang_ld = evex_key([0x62, 0xf1, 0xfe, 0x08, 0x7e, 0x13])[0]
    gnu_ld = evex_key([0x62, 0xf1, 0xfd, 0x08, 0x6e, 0x13])[0]
    probe = {"vmovq": {clang_ld, gnu_ld}}
    cnt = collections.Counter({("vmovq", gnu_ld): 105, ("vpaddd", gnu_ld): 9})
    rows, new, acc, stale = judge(probe, cnt, {})
    say(not new and not stale and len(rows) == 1,
        "CONTROL: the probe runs GNU's load, so the corpus's GNU load is refereed; vpaddd, unrefereed by any probe, is "
        "out of scope (%d row)" % len(rows))
    rows, new, acc, stale = judge({"vmovq": {clang_ld}}, cnt, {})
    say(new == [("vmovq", fmt(gnu_ld))], "PLANT: the probes at the base of Z3-C4's §11 (clang's load only) report GNU's load "
        "NEW (%s)" % new)
    bl = {("vmovq", fmt(gnu_ld)): "Z3-C4's §11 (row 228)"}
    rows, new, acc, stale = judge({"vmovq": {clang_ld}}, cnt, bl)
    say(not new and acc == [("vmovq", fmt(gnu_ld))] and not stale, "a baselined key is accepted, not NEW")
    rows, new, acc, stale = judge(probe, cnt, bl)
    say(stale == [("vmovq", fmt(gnu_ld))], "a baselined key the probes now run is STALE (%s)" % stale)
    # the corpus walk: a symlink is the same binary, read once; a non-ELF file is not read
    with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-st-") as td:
        os.makedirs(os.path.join(td, "col", "lib"))
        so = os.path.join(td, "col", "lib", "libx.so.1.0")
        open(so, "wb").write(b"\x7fELF" + b"\0" * 12)
        os.symlink(so, os.path.join(td, "col", "lib", "libx.so.1"))
        open(os.path.join(td, "col", "README"), "w", encoding="utf-8").write("not an ELF\n")
        fake = lambda _p: iter(["  10: 62 f1 fd 08 6e 13             \tvmovq\t(%rbx), %xmm2\n"])
        c2, cols2, nf = corpus_keys(td, disasm=fake)
        say(nf == 1 and c2[("vmovq", gnu_ld)] == 1 and dict(cols2[("vmovq", gnu_ld)]) == {"col": 1},
            "a file and its symlink are one binary, a non-ELF file is not read (%d file, %d instance)"
            % (nf, c2[("vmovq", gnu_ld)]))
    # the baseline file reads, and a malformed line refuses
    try:
        bl_real = read_baseline()
        say(all(len(k) == 2 for k in bl_real), "the committed baseline reads (%d line(s))" % len(bl_real))
    except ValueError as e:
        say(False, "the committed baseline reads (%s)" % e)
    with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False, encoding="utf-8") as fh:
        fh.write("vmovq\t0F.66.W1 6E/mem.128\n")
    try:
        read_baseline(fh.name)
        say(False, "a baseline line with no reason REFUSES")
    except ValueError:
        say(True, "a baseline line with no reason REFUSES")
    finally:
        os.remove(fh.name)
    # ⭐ D524 §5 (the non-author read of #257): the arms its findings showed missing, each red against the code they found.
    # M1: GNU objdump separates the address from the bytes with a TAB; the corpus prefilter must read that dialect too.
    gnu_tab = lambda _p: iter(["   4:\t62 f1 fd 08 6e 13    \tvmovq (%rbx),%xmm2\n"])
    with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-st-") as td:
        os.makedirs(os.path.join(td, "col"))
        open(os.path.join(td, "col", "a.so"), "wb").write(b"\x7fELF" + b"\0" * 12)
        c3, _cols3, _nf3 = corpus_keys(td, disasm=gnu_tab)
        say(c3[("vmovq", gnu_ld)] == 1, "M1: a GNU objdump line (colon, TAB, 62) is read as an instance (%d)"
            % c3[("vmovq", gnu_ld)])
        # L3: a segment or address-size prefix before 62 is legal on an EVEX instruction; the key reads past it.
        pfx = lambda _p: iter(["  10: 64 62 f1 fd 08 6e 13          \tvmovq\t%fs:(%rbx), %xmm2\n",
                               "  18: 67 62 f1 fd 08 6e 13          \tvmovq\t(%ebx), %xmm2\n"])
        c4, _cols4, _nf4 = corpus_keys(td, disasm=pfx)
        say(c4[("vmovq", gnu_ld)] == 2, "L3: an fs (64) and an addr32 (67) prefix before 62 are keyed past (%d of 2)"
            % c4[("vmovq", gnu_ld)])
    # L2: a file under a dot-directory (`.libs/`, libtool's) is read.
    with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-st-") as td:
        os.makedirs(os.path.join(td, "col", ".libs"))
        os.makedirs(os.path.join(td, "col", "lib"))
        for nm in (os.path.join(".libs", "x.so"), os.path.join("lib", "y.so")):
            open(os.path.join(td, "col", nm), "wb").write(b"\x7fELF" + b"\0" * 12)
        say(len(elf_files(td)) == 2, "L2: a file under a dot-directory is read (%d of 2 files)" % len(elf_files(td)))
    # M3 (length): every EVEX length is its own key, L'L 00, 01, 10.
    ls_ = [fmt(evex_key([0x62, 0xf1, 0xf5, p2, 0xef, 0x13])[0]).rsplit(".", 1)[1] for p2 in (0x08, 0x28, 0x48)]
    say(ls_ == ["128", "256", "512"], "M3: the three EVEX lengths key as 128, 256, 512 (%s)" % ls_)
    # M3 (main_run): the verdict a gate reads, driven through main_run itself with the probe and corpus sides faked.
    def run(probe, cnt, nfiles, baseline_text):
        with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-st-") as td:
            bp = os.path.join(td, "b.tsv")
            open(bp, "w", encoding="utf-8").write(baseline_text)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main_run(td, None, None, probe_fn=lambda _r: (probe, 1, 1, []),
                              corpus_fn=lambda _c: (cnt, collections.defaultdict(collections.Counter), nfiles),
                              baseline_path=bp)
            return rc
    one = collections.Counter({("vmovq", gnu_ld): 3})
    bl_line = "vmovq\t%s\tbaselined in this arm\n" % fmt(gnu_ld)
    rcs = [run({"vmovq": {gnu_ld}}, one, 1, ""), run({"vmovq": {clang_ld}}, one, 1, ""),
           run({"vmovq": {clang_ld}}, one, 1, bl_line), run({"vmovq": {gnu_ld}}, one, 1, bl_line),
           run({"vmovq": {gnu_ld}}, one, 0, ""), run({"vmovq": {gnu_ld}}, collections.Counter(), 1, ""),
           run({"vmovq": {gnu_ld}}, one, 1, "vmovq\tbad\n"), run({"vmovq": {clang_ld}}, one, 1, bl_line + bl_line)]
    say(rcs == [0, 1, 0, 1, 2, 2, 2, 2], "M3/L1, L4, L5: main_run's rc for CLEAN 0, NEW 1, baselined 0, STALE 1, no corpus "
        "file 2, no EVEX instance 2, a malformed baseline 2, a duplicate baseline key 2 (%s)" % rcs)
    # Row 249 (kent's two LOWs on #257's fix). LOW 2: a file under a symlinked directory is read once, under its real path.
    with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-st-") as td:
        os.makedirs(os.path.join(td, "col", "real"))
        open(os.path.join(td, "col", "real", "x.so"), "wb").write(b"\x7fELF" + b"\0" * 12)
        os.symlink(os.path.join(td, "col", "real"), os.path.join(td, "col", "lnk"))
        fs = elf_files(td)
        say(len(fs) == 1 and fs[0].endswith(os.path.join("real", "x.so")),
            "row 249: a file under a symlinked directory is read once, under its real path (%d)" % len(fs))
    # LOW 1: a malformed baseline refuses BEFORE the corpus side is called.
    calls = []
    with tempfile.TemporaryDirectory(prefix="x86lean-encsweep-st-") as td:
        bp = os.path.join(td, "b.tsv")
        open(bp, "w", encoding="utf-8").write("vmovq\tbad\n")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main_run(td, None, None, probe_fn=lambda _r: ({}, 1, 1, []),
                          corpus_fn=lambda _c: (calls.append(1), (collections.Counter(), {}, 0))[1], baseline_path=bp)
    say(rc == 2 and not calls, "row 249: a malformed baseline refuses (rc %d) before the corpus pass (%d call)"
        % (rc, len(calls)))
    print("✅ encoding_sweep selftest" if ok else "⛔ encoding_sweep selftest FAILED")
    return 0 if ok else 1


def main():
    P.strict_flags(__file__)
    if "--selftest" in sys.argv:
        return selftest()
    if "--corpus" not in sys.argv:
        print(__doc__)
        return 2
    a = sys.argv
    corpus = os.path.expanduser(a[a.index("--corpus") + 1])
    rev = a[a.index("--rev") + 1] if "--rev" in a else None
    out = a[a.index("--json") + 1] if "--json" in a else None
    return main_run(corpus, rev, out)


if __name__ == "__main__":
    sys.exit(main())
