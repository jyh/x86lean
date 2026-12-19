#!/usr/bin/env python3
"""form_sweep.py — D599 (row 310): how much of the census's COVERED figure is in a form no differential vector runs?

The census credits a MNEMONIC (docs/DEMAND-CENSUS.md: "an UPPER BOUND on form-level coverage"). The referee is run on FORMS: the 1,835 vectors of Tests/Vectors.lean. This tool
puts the two side by side. For every instruction of the corpus that `demand_census._decide` covers (class (a), the differential one), it reads

  shape    the operand kinds, in AT&T order: `i` an immediate, `m` an address, `r8` `r16` `r32` `r64` (and `h8`, AH to BH), `x` `y` `z` `mm` `k`, `rel` a branch target, `*` an indirect one
  address  what `Ea.offset` computes: the segment, a base, RIP or none, the index's scale, and whether there is a displacement. `%rsp` and `%r12` need a SIB byte and disp8 is not
           disp32, but those are the decoder's facts, not the model's, and they are one kind here

and asks whether some vector OF THAT PRINTED MNEMONIC has the shape, and whether ANY vector has the address. The vectors are read from their BYTES, through the same disassembler.
A form no vector runs is not a form the model lacks: it is one the words "differentially tested" do not reach.

THE TWO HALVES. The corpus half needs the binaries, and is committed (docs/FORM-COVERAGE.md.json). The vector half is in the tree. `--check` needs no corpus: it derives the document
from that JSON and from the vectors as they are now, so a vector added or dropped reds it until the document is written again.

NOT READ, and printed in the document: the silicon classes (their evidence is the hwprobe sets and the pins, not the vectors); the kernel's column; the encoding (`83 /7` and `81 /7`
are one shape; which of two encodings a byte string is, is XED's answer); an operand's VALUE (a shift by 0 is the shape a shift by 5 is).

Usage: form_sweep.py --corpus DIR     read the corpus, write the JSON and the document (about a minute)
       form_sweep.py --write          write the document again from the committed JSON (after a vector is added)
       form_sweep.py --check          rc 1 unless the document is what the JSON and the vectors derive
       form_sweep.py --selftest       no corpus
rc 0 done · 1 the document is stale, or a selftest arm is red · 2 refused (nothing read, or a total that is not the census's)"""
import collections
import contextlib
import io
import json
import multiprocessing
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import demand_census as D  # noqa: E402
import portable as P  # noqa: E402

DOC = os.path.join(ROOT, "docs", "FORM-COVERAGE.md")
KERNEL = "vmlinux-kernel"
PREFIXES = {"lock", "rep", "repe", "repne", "repz", "repnz", "notrack", "data16", "bnd", "addr32", "rex64"}
BRANCH = re.compile(r"^(?:j[a-z]+|call[ql]?|loop\w*|xbegin)$")
NAMED = {**{r: "r64" for r in "rax rbx rcx rdx rsi rdi rbp rsp".split()}, **{r: "r32" for r in "eax ebx ecx edx esi edi ebp esp".split()},
         **{r: "r16" for r in "ax bx cx dx si di bp sp".split()}, **{r: "r8" for r in "al bl cl dl sil dil bpl spl".split()}, **{r: "h8" for r in "ah bh ch dh".split()}}


def reg_kind(name):
    """The kind of a register's name, or None: a name this tool does not know is refused by its caller, never guessed."""
    if name in NAMED:
        return NAMED[name]
    m = re.fullmatch(r"r(?:[89]|1[0-5])([dwb]?)", name)
    if m:
        return {"": "r64", "d": "r32", "w": "r16", "b": "r8"}[m.group(1)]
    m = re.fullmatch(r"([xyz])mm\d+|(mm)[0-7]|(k)[0-7]|(st)(?:\(\d\))?|([cdefgs]s)|([cd]r\d+|db\d)", name)
    if m:
        return next(g if i < 4 else ("sreg", "sys")[i - 4] for i, g in enumerate(m.groups()) if g)
    return None


def operands(text):
    """The operands of one instruction's text: LLVM's annotation and a branch's `<symbol>` are not part of them."""
    text = re.sub(r"<[^>]*>", "", text.split("#", 1)[0])
    out, depth, cur = [], 0, ""
    for ch in text:
        depth += (ch in "({") - (ch in ")}")
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    return out + ([cur.strip()] if cur.strip() else [])


ADDRESS = re.compile(r"^(?:%(\w\w):)?(-?0x[0-9a-f]+|-?\d+)?(?:\(([^)]*)\))?$")


def address_kind(t):
    """`seg:base+index+disp` of an address, as `Ea.offset` sees it."""
    m = ADDRESS.match(t)
    if not m:
        raise ValueError("an address this tool cannot read: %r" % t)
    seg, disp, inner = m.groups()
    part = [x.strip().lstrip("%") for x in (inner or "").split(",")] + ["", ""]
    base, index, scale = part[0], part[1], part[2] or "1"
    b = "none" if not base else "rip" if base == "rip" else "base" if reg_kind(base) == "r64" else "base(%s)" % (reg_kind(base) or base)
    i = "-" if not index or index == "riz" else ("idx" if reg_kind(index) == "r64" else reg_kind(index) or index) + "*" + scale
    return "%s:%s+%s+%s" % (seg if seg in ("fs", "gs") else "-", b, i, "disp" if disp and int(disp, 0) else "0")


def form(mn, text):
    """(shape, address kind or "-") of one instruction."""
    kinds, ad = [], "-"
    for t in operands(text):
        star, t = "*" if t.startswith("*") else "", t.lstrip("*")
        deco = re.sub(r"%k\d", "%k", "".join(re.findall(r"\{[^}]*\}", t)))
        t = re.sub(r"\s*\{[^}]*\}", "", t).strip()
        if t.startswith("$"):
            k = "i"
        elif t.startswith("%") and ":" not in t and reg_kind(t[1:]):
            k = reg_kind(t[1:])
        elif BRANCH.match(mn) and not star and "(" not in t and not t.startswith("%"):
            k = "rel"
        elif t:
            k, ad = "m", address_kind(t)
        else:
            k = ""
        kinds.append(star + k + deco)
    return ",".join(kinds), ad


def instructions(lines):
    """(mnemonic, kind, operand text, is-EVEX) per instruction, by the census's own line rules: its regexes, its `int3` padding rule, its `lock` line."""
    run, lock = 0, False
    for ln in lines:
        ln, evex = D.raw_split(ln)
        m = D.INSN_RE.match(ln)
        if not m:
            continue
        mn, ops = m.group(2), m.group(3)
        if mn == "int3":
            run += 1
            continue
        if run == 1:
            yield "int3", "plain", "", False
        run = 0
        if mn == "lock" and not ops.strip():
            lock = True
            continue
        seg = D.SEGMENT_RE.search(ops) and D.to_roster(mn) != "nop"
        yield mn, "lock" if lock else "vector" if D.VECTOR_RE.search(ops) else "segment" if seg else "plain", ops, evex
        lock = False
    if run == 1:
        yield "int3", "plain", "", False


def unprefixed(mn, ops):
    """A `rep`-style prefix objdump prints as the mnemonic, moved in front: (prefixes and mnemonic, operands)."""
    pre = ""
    while mn in PREFIXES and ops.strip():
        pre, (mn, *rest) = pre + mn + " ", ops.split(None, 1)
        ops = rest[0] if rest else ""
    return pre + mn, ops


def read_file(job):
    """(column, {(mnemonic, shape, address): n} over class (a), instructions read, class-(a) instructions) of one ELF file."""
    col, path = job
    model, memo, cnt, total = D.model_mnemonics(), {}, collections.Counter(), 0
    with subprocess.Popen(D.OBJDUMP_DISASM + [path], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, bufsize=1 << 20) as pr:
        for mn, kind, ops, evex in instructions(pr.stdout):
            total += 1
            key = (mn, kind, ops, evex)
            got = memo.get(key)
            if got is None:
                cov = D._decide(D.width_key(mn, ops), D.isa_bucket(mn, ops, kind, evex), model)[1]
                name, rest = unprefixed(mn, ops)
                got = (name, *form(name.split()[-1], rest)) if cov else False
                if len(memo) > 400000:
                    memo.clear()
                memo[key] = got
            if got:
                cnt[got] += 1
        if pr.wait():
            raise SystemExit("⛔ form_sweep: objdump refused %s" % path)
    return col, cnt, total


def vectors(src=None):
    """[(id, bytes)] of every vector, or a refusal: the count parsed must be the count of `bytes :=` fields."""
    if src is None:
        src = open(os.path.join(ROOT, "Tests", "Vectors.lean"), encoding="utf-8").read()
    got = re.findall(r'id := "([^"]+)"\s*,\s*mnemonic := "[^"]+"\s*,\s*asm := "[^"]+"\s*,\s*bytes := "([0-9a-f]+)"', src)
    if not got or len(got) != src.count('bytes := "'):
        raise SystemExit("⛔ form_sweep REFUSES: %d vectors parsed of %d `bytes` fields" % (len(got), src.count('bytes := "')))
    return got


def vector_forms(vecs):
    """({mnemonic: {shape}}, {address kind: n}) from the vectors' bytes: clang lays the bytes out, objdump reads them."""
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-") as td:
        s, o = os.path.join(td, "v.S"), os.path.join(td, "v.o")
        with open(s, "w", encoding="utf-8") as fh:
            fh.write(".text\n" + "".join("v%d: .byte %s\n" % (n, ",".join("0x" + b[j:j + 2] for j in range(0, len(b), 2))) for n, (_i, b) in enumerate(vecs)))
        subprocess.run(["clang", "-target", "x86_64-unknown-linux-gnu", "-c", s, "-o", o], check=True)
        text = subprocess.run(D.OBJDUMP_DISASM + [o], capture_output=True, text=True, check=True).stdout
    shapes, addrs, read = collections.defaultdict(set), collections.Counter(), 0
    for part in re.split(r"(?m)^[0-9a-f]+ <v\d+>:$", text)[1:]:
        got = list(instructions(part.splitlines()))
        if not got:
            continue
        mn, _kind, ops, _evex = got[0]
        name, rest = unprefixed(mn, ops)
        sh, ad = form(name.split()[-1], rest)
        shapes[name].add(sh)
        addrs[ad] += ad != "-"
        read += 1
    if read != len(vecs):
        raise SystemExit("⛔ form_sweep REFUSES: %d of %d vectors read back from their bytes" % (read, len(vecs)))
    return shapes, addrs


def gaps(rows, shapes, addrs):
    """The covered instances no vector runs: ({(mnemonic, shape): {column: n}}, {address: {column: n}}, {address: n} run, covered, with an address)."""
    sh, ad, run, cov, mem = collections.defaultdict(collections.Counter), collections.defaultdict(collections.Counter), collections.Counter(), 0, 0
    for mn, shape, addr, cols in rows:
        n = sum(cols.values())
        cov += n
        if shape not in shapes.get(mn, ()):
            sh[(mn, shape)].update(cols)
        if addr != "-" and not mn.startswith("nop"):
            mem += n
            if addrs.get(addr):
                run[addr] += n
            else:
                ad[addr].update(cols)
    return sh, ad, run, cov, mem


def table(d, head):
    out = [head, "|---:|---|---|"]
    for k, c in sorted(d.items(), key=lambda x: (-sum(x[1].values()), x[0])):
        out.append("| %s | %s | %s |" % (format(sum(c.values()), ","), ("`%s` `%s`" % k if k[1] else "`%s` (no operand)" % k[0]) if isinstance(k, tuple) else "`%s`" % k,
                                         ", ".join("%s %s" % (g, format(n, ",")) for g, n in sorted(c.items(), key=lambda x: (-x[1], x[0])))))
    return out


def document(data, shapes, addrs, nvec):
    sh, ad, run, cov, mem = gaps(data["rows"], shapes, addrs)
    a, b = (sum(sum(c.values()) for c in d.values()) for d in (sh, ad))
    f = lambda n: format(n, ",")
    return "\n".join([
        "# What the covered figure's forms are, beside the forms a referee ran", "",
        "*Generated by `scripts/form_sweep.py` (D599). Do not edit.*", "",
        "`docs/DEMAND-CENSUS.md` credits a MNEMONIC. x86isa is run on FORMS: the %s vectors of `Tests/Vectors.lean`. This page counts, over the nine user-space columns, the covered" % f(nvec),
        "instances whose form no vector runs. The model has these forms; what they lack is a differential run. The counts are summed over columns of different classes: they order work,",
        "and the percentages are of this page's own total, never a coverage figure.", "",
        "- **Operand shapes:** %s of %s covered instances (%.2f %%), over %d (mnemonic, shape) pairs." % (f(a), f(cov), 100 * a / cov, len(sh)),
        "- **Addresses:** %s of %s covered instances with an address (%.2f %%), over %d address kinds; the vectors run %d of the corpus's %d." % (
            f(b), f(mem), 100 * b / mem, len(ad), len(run), len(run) + len(ad)), "",
        "An address kind is what the model's `Ea.offset` computes: `segment:base+index*scale+displacement`. `nop`'s operand is no access and is not counted.",
        "NOT READ: the silicon classes (their evidence is the hwprobe sets); the kernel's column; which of two encodings of one shape an instruction is (the decoder's question);",
        "operand values.", "",
        "## Addresses no vector runs", ""] + table(ad, "| instances | address | columns |") + ["",
        "## Operand shapes no vector of that mnemonic runs", ""] + table(sh, "| instances | form | columns |")) + "\n"


def refuse_totals(total, cov, census):
    """Why this pass is not the census's, or None: each column's instructions and covered instances must be the published ones."""
    for g in sorted(census):
        want = (census[g]["total"], census[g]["covered"])
        if (total.get(g), cov.get(g)) != want:
            return "%s: read %s instructions, %s covered; the census publishes %s and %s" % ((g, total.get(g), cov.get(g)) + want)
    return None


def sweep(corpus):
    jobs = [(g, f) for g in sorted(os.listdir(corpus)) if os.path.isdir(os.path.join(corpus, g))
            for f in D.elf_targets([os.path.join(d, n) for d, _s, ns in os.walk(os.path.join(corpus, g)) for n in ns])]
    jobs.sort(key=lambda j: -os.path.getsize(j[1]))
    rows, total, cov = collections.defaultdict(collections.Counter), collections.Counter(), collections.Counter()
    with multiprocessing.Pool(min(3, os.cpu_count() or 1)) as pool:
        for g, cnt, n in pool.imap_unordered(read_file, jobs):
            total[g] += n
            for key, k in cnt.items():
                cov[g] += k
                if g != KERNEL:
                    rows[key][g] += k
    J = json.load(open(os.path.join(ROOT, "docs", "DEMAND-CENSUS.md.json"), encoding="utf-8"))
    why = refuse_totals(total, cov, {g: c for g, c in J.items() if isinstance(c, dict) and "miss_by_ext" in c})
    if why or not rows:
        print("⛔ form_sweep REFUSES: %s" % (why or "nothing read"))
        return 2
    data = {"rows": [[*k, dict(sorted(c.items()))] for k, c in sorted(rows.items())]}
    with open(DOC + ".json", "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=0, sort_keys=True)
        fh.write("\n")
    return write()


def derive(doc=None, vecs=None):
    vecs = vecs or vectors()
    with open((doc or DOC) + ".json", encoding="utf-8") as fh:
        return document(json.load(fh), *vector_forms(vecs), len(vecs))


def write():
    text = derive()
    with open(DOC, "w", encoding="utf-8") as fh:
        fh.write(text)
    print("wrote %s\n%s" % (os.path.relpath(DOC, ROOT), "\n".join(ln for ln in text.split("\n") if ln.startswith("- **"))))
    return 0


def check(doc=None, census=None, vecs=None):
    """The three arguments are the selftest's: it drives this function, and not a part of it, over planted files (D599 §5)."""
    doc, census = doc or DOC, census or os.path.join(ROOT, "docs", "DEMAND-CENSUS.md.json")
    try:
        have, want = open(doc, encoding="utf-8").read(), derive(doc, vecs)
        J = json.load(open(census, encoding="utf-8"))
        rows = json.load(open(doc + ".json", encoding="utf-8"))["rows"]
    except (OSError, ValueError, KeyError) as e:
        print("⛔ form_sweep: docs/FORM-COVERAGE.md or its JSON cannot be read (%s)" % e)
        return 2
    cov = collections.Counter()
    for _mn, _sh, _ad, cols in rows:
        cov.update(cols)
    bad = {g: (cov.get(g, 0), c["covered"]) for g, c in J.items() if isinstance(c, dict) and "miss_by_ext" in c and g != KERNEL and cov.get(g, 0) != c["covered"]}
    if bad:
        print("⛔ form_sweep: the JSON's covered instances are not the census's: %s. The census moved: form_sweep.py --corpus DIR" % bad)
        return 1
    if have != want:
        a, b = have.split("\n"), want.split("\n")
        k = next(k for k in range(max(len(a), len(b))) if k >= len(a) or k >= len(b) or a[k] != b[k])
        print("⛔ form_sweep: docs/FORM-COVERAGE.md is not what its JSON and the vectors derive, first at line %d. Write it again: form_sweep.py --write" % (k + 1))
        return 1
    print("form_sweep: CLEAN — docs/FORM-COVERAGE.md is what its JSON and Tests/Vectors.lean derive, over the census's own covered figures")
    return 0


def selftest():
    ok = True

    def say(c, what):
        nonlocal ok
        print(("  ✔ " if c else "  ⛔ ") + what)
        ok = ok and bool(c)
    forms = [(("movw", "%ax, 0x8(%rbx,%rcx,2)"), ("r16,m", "-:base+idx*2+disp")), (("shll", "%cl, %r8d"), ("r8,r32", "-")), (("testb", "$0x1, %ah"), ("i,h8", "-")),
             (("leal", "(,%r9,8), %eax"), ("m,r32", "-:none+idx*8+0")), (("movq", "%fs:0x28, %rax"), ("m,r64", "fs:none+-+disp")), (("jmp", "0x10 <f+0x3>"), ("rel", "-")),
             (("jmpq", "*0x8(%rip)"), ("*m", "-:rip+-+disp")), (("callq", "*%rax"), ("*r64", "-")), (("movq", "0x0(%rsp), %rax"), ("m,r64", "-:base+-+0")),
             (("stosb", "%al, %es:(%rdi)"), ("r8,m", "-:base+-+0")), (("movaps", "(%r12), %xmm1    # xmm1 = mem[0],(%rax)"), ("m,x", "-:base+-+0")),
             (("vpgatherdd", "%ymm3, (%rax,%ymm1,4), %ymm2"), ("y,m,y", "-:base+y*4+0")), (("cmpl", "$0x0, 0x10"), ("i,m", "-:none+-+disp")), (("retq", ""), ("", "-")),
             (("leal", "(%rsi,%riz), %esi"), ("m,r32", "-:base+-+0"))]
    for (mn, text), want in forms:
        got = form(mn, text)
        say(got == want, "%-10s %-34s is %s%s" % (mn, text, got, "" if got == want else "   EXPECTED %s" % (want,)))
    try:
        address_kind("foo(%rax)")
        say(False, "an address this tool cannot read is refused")
    except ValueError:
        say(True, "an address this tool cannot read is refused")
    got = [x[:3] for x in instructions(["  1: 90    \tnop", "  2: cc    \tint3", "  3: cc    \tint3", "  4: f0    \tlock", "  5: 48 01 03    \taddq\t%rax, (%rbx)", "  8: cc    \tint3"])]
    say(got == [("nop", "plain", ""), ("addq", "lock", "%rax, (%rbx)"), ("int3", "plain", "")], "padding is dropped, a lone int3 is read, and `lock` joins the instruction it prefixes (%s)" % got)
    say(unprefixed("rep", "movsq (%rsi), %es:(%rdi)") == ("rep movsq", "(%rsi), %es:(%rdi)") and unprefixed("rep", "") == ("rep", ""), "a printed `rep` goes in front of the mnemonic it prefixes")
    # the vectors, from their bytes: the Lean text of this one LIES about its operand
    lie = 'id := "a", mnemonic := "mov", asm := "movl %ecx, %eax", bytes := "66890b"'
    sh, ad = vector_forms(vectors(lie))
    say(dict(sh) == {"movw": {"r16,m"}} and dict(ad) == {"-:base+-+0": 1}, "a vector is read from its BYTES, not from its `asm` text (%s)" % dict(sh))
    try:
        vectors(lie + ' bytes := "90"')
        say(False, "a `bytes` field that does not parse refuses the run")
    except SystemExit:
        say(True, "a `bytes` field that does not parse refuses the run")
    rows = [["movw", "r16,m", "-:base+idx*2+0", {"vpx": 5}], ["movw", "r16,m", "-:base+-+0", {"vpx": 2, "x264": 1}], ["shll", "r8,r32", "-", {"vpx": 7}], ["nopw", "m", "-:base+idx*1+0", {"vpx": 9}]]
    g = gaps(rows, {"movw": {"r16,m"}, "nopw": {"m"}, "sarl": {"r8,r32"}}, {"-:base+-+0": 1})
    say(dict(g[0]) == {("shll", "r8,r32"): {"vpx": 7}} and dict(g[1]) == {"-:base+idx*2+0": {"vpx": 5}} and g[2] == {"-:base+-+0": 3} and g[3:] == (24, 8),
        "a shape is asked of its own mnemonic, an address of every vector, and `nop` has no address")
    d1 = document({"rows": rows}, {"movw": {"r16,m"}, "nopw": {"m"}}, {"-:base+-+0": 1}, 2)
    d2 = document({"rows": rows}, {"movw": {"r16,m"}, "nopw": {"m"}, "shll": {"r8,r32"}}, {"-:base+-+0": 1, "-:base+idx*2+0": 1}, 4)
    say("7 of 24 covered" in d1 and "5 of 8 covered" in d1 and "0 of 24 covered" in d2 and "0 of 8 covered" in d2, "two vectors added move both figures of the document, and no row of the corpus's")
    c = {"vpx": {"total": 9, "covered": 8}}
    say(refuse_totals({"vpx": 9}, {"vpx": 8}, c) is None and refuse_totals({"vpx": 9}, {"vpx": 7}, c) and refuse_totals({"vpx": 8}, {"vpx": 8}, c) and refuse_totals({}, {}, c),
        "a pass whose instructions or covered instances are not the census's, or that missed a column, is refused")
    # `check` itself, whole, over planted files: kent's read of #283 left it returning 0 always and nothing here was red (D599 §5)
    with tempfile.TemporaryDirectory(prefix="x86lean-formsweep-check-") as td:
        doc, census = os.path.join(td, "F.md"), os.path.join(td, "C.json")
        one, two = vectors(lie), vectors(lie + ', id := "b", mnemonic := "mov", asm := "movw %ax, (%rbx,%rcx,2)", bytes := "6689044b"')

        def plant(text=None, rows=rows, covered=24, kernel=3):
            for f, t in ((doc + ".json", json.dumps({"rows": rows})), (census, json.dumps({"vpx": {"total": 99, "covered": covered - 1, "miss_by_ext": {}}, "x264": {"total": 9, "covered": 1, "miss_by_ext": {}},
                                                                                        KERNEL: {"total": 9, "covered": kernel, "miss_by_ext": {}}, "a note": "no column"}))):
                with open(f, "w", encoding="utf-8") as fh:
                    fh.write(t)
            with open(doc, "w", encoding="utf-8") as fh:
                fh.write(derive(doc, one) if text is None else text)

        def read(vecs=one):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = check(doc, census, vecs)
            return rc, out.getvalue()
        plant()
        good, (rc, out) = open(doc, encoding="utf-8").read(), read()
        say(rc == 0 and "CLEAN" in out, "--check: a document its JSON and the vectors derive is CLEAN, and the kernel's column is not asked of it (%d)" % rc)
        rc, out = read(two)
        say(rc == 1 and "first at line" in out, "--check: one vector added reds it (%d)" % rc)
        plant(good.replace("24 covered", "25 covered"))
        rc, out = read()
        say("25 covered" in open(doc, encoding="utf-8").read() and rc == 1 and "first at line 9." in out, "--check: a figure edited in the document reds it, and the line is named (%d)" % rc)
        plant(good + "a line more\n")
        rc, out = read()
        say(rc == 1 and "first at line" in out, "--check: a line added at its end reds it (%d)" % rc)
        plant(covered=25)
        rc, out = read()
        say(rc == 1 and "not the census's" in out and "'vpx': (23, 24)" in out and "x264" not in out, "--check: a census that counts one covered instance more than the JSON reds it, and names the column (%d)" % rc)
        plant()
        os.remove(census)
        rc, out = read()
        say(rc == 2 and "cannot be read" in out, "--check: a census that cannot be read is a refusal, rc 2 (%d)" % rc)
    print("form_sweep selftest: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main(argv):
    P.strict_flags(__file__, argv)
    if "--selftest" in argv:
        return selftest()
    if "--check" in argv:
        return check()
    if "--write" in argv:
        return write()
    if "--corpus" in argv and argv.index("--corpus") + 1 < len(argv):
        return sweep(argv[argv.index("--corpus") + 1])
    print(__doc__.split("Usage: ")[1])
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
