"""hwprobe/evexk_forms.py — D608 (row 320): the 119 EVEX forms of the corpus that no probe of their mnemonic had run, and how many instances each has.

FROM `scripts/form_sweep.py --corpus` (row 318, on a branch of its own) at the Z2 stack's tip, f469e906: its table "Silicon, EVEX", 1,412 of 47,365 credited instances. A line is `instances mnemonic shape`; the shape is
that tool's: the operand kinds in AT&T order, `{%k}` a write mask, `{z}` zeroing, `m` an address. The list is not kept in step by hand: after sets CP and CQ, the same tool reads 0 of them."""
import os
import re

TEXT = """
126 vpbroadcastq m,y{%k}
116 vptestnmb y,y,k
103 vptestnmd y,y,k
100 vpbroadcastd m,x{%k}
78 vptestmb y,y,k
70 vpbroadcastq m,x{%k}
59 vpcmpeqd m,y,k
43 vptestmd y,y,k
38 vpcmpeqb m,z,k
38 vptestmb z,z,k{%k}
30 vpmultishiftqb y,y,y{%k}
26 vpcmpeqd m,z,k
24 vpcmpleub z,z,k{%k}
24 vptestmb x,x,k
24 vptestmb y,y,k{%k}
23 vpbroadcastq m,z{%k}
22 vpcmpeqb y,y,k{%k}
22 vpcmpeqd m,y,k{%k}
21 vpbroadcastd m,y{%k}
20 vpcmpeqb x,x,k{%k}
20 vptestnmb y,y,k{%k}
16 vpcmplew z,z,k{%k}
16 vpmaxsw z,z,z{%k}{z}
15 vpcmpeqd y,y,k
12 vpbroadcastd m,z{%k}
12 vpbroadcastd r32,z{%k}{z}
10 vinserti64x2 i,m,z,z{%k}
10 vpcmpneqd m,y,k
10 vptestnmd y,y,k{%k}
9 vptestmd x,x,k
8 vmovddup m,z{%k}
8 vpaddsb z,z,z{%k}{z}
8 vpbroadcastq r64,z{%k}{z}
8 vpcmpnequb m,y,k
8 vpmulhrsw z,z,z{%k}{z}
8 vpmultishiftqb x,x,x{%k}
8 vpsubsb z,z,z{%k}{z}
6 vinserti32x4 i,m,z,z{%k}
6 vmovddup m,y{%k}
6 vmovdqa32 z,z{%k}{z}
6 vmovdqu16 m,z{%k}{z}
6 vpcmpneqb m,y,k
6 vpcmpneqb y,y,k
6 vpcmpneqb z,z,k{%k}
6 vptestmw y,y,k
5 vpandd m,z,z{%k}
5 vpbroadcastw m,z{%k}
5 vpcmpneqd m,z,k
5 vpcmpnltd m,z,k
5 vptestmd y,y,k{%k}
4 vpaddd m,z,z{%k}
4 vpcmpeqb m,x,k
4 vpcmpeqb m,x,k{%k}
4 vpcmpeqd m,x,k{%k}
4 vpcmpeqd x,x,k{%k}
4 vpcmpgtb m,x,k{%k}
4 vpcmpltd m,z,k
4 vpcmpneqb y,y,k{%k}
4 vpcmpneqd y,y,k
4 vpcmpneqd z,z,k{%k}
4 vpcmpnleub y,y,k
4 vpminub z,z,z{%k}{z}
4 vptestmd m{1to8},y,k
3 vmovdqu32 m,z{%k}{z}
3 vmovdqu8 m,z{%k}{z}
3 vpcmpled m,z,k
3 vpcmpneqd y,y,k{%k}
3 vpminub y,y,y{%k}{z}
3 vpsubw x,x,x{%k}
2 vmovdqu16 y,y{%k}
2 vmovdqu16 z,z{%k}{z}
2 vmovdqu8 m,y{%k}{z}
2 vmulpd {rn-sae},z,z,z{%k}
2 vpackuswb x,x,x{%k}
2 vpalignr i,x,x,x{%k}
2 vpalignr i,y,y,y{%k}
2 vpavgw y,y,y{%k}
2 vpavgw z,z,z{%k}{z}
2 vpbroadcastb m,z{%k}
2 vpcmpltud z,z,k{%k}
2 vpcmpneqb m,z,k
2 vpcmpneqw m,z,k
2 vpcmpnleuw m,y,k
2 vpcmpnltd m,z,k{%k}
2 vpcmpnltuw x,x,k
2 vpermb z,z,z{%k}{z}
2 vpermd z,z,z{%k}{z}
2 vpmaxub y,y,y{%k}
2 vpminud z,z,z{%k}{z}
2 vpmulhrsw x,x,x{%k}
2 vpsraw i,y,y{%k}
2 vptestmw x,x,k
2 vpunpckhdq y,y,y{%k}
2 vsubpd {rn-sae},z,z,z{%k}
2 vsubps {rn-sae},z,z,z{%k}
1 vmovdqu32 m,y{%k}{z}
1 vmovdqu8 y,y{%k}
1 vorpd m,z,z{%k}
1 vorps m,z,z{%k}
1 vpabsb z,z{%k}{z}
1 vpackuswb y,y,y{%k}
1 vpcmpgtd m,z,k{%k}
1 vpcmpgtw m,y,k
1 vpcmpgtw y,y,k
1 vpcmpltd m,z,k{%k}
1 vpcmpneqb m,y,k{%k}
1 vpcmpneqd m,y,k{%k}
1 vpcmpnequb m,y,k{%k}
1 vpcmpnleub x,x,k
1 vpcmpnltq m,z,k
1 vpermb y,y,y{%k}
1 vpminud y,y,y{%k}{z}
1 vpshufb y,y,y{%k}
1 vpshufd i,y,y{%k}
1 vpsubd m,z,z{%k}
1 vpternlogd i,y,y,y{%k}{z}
1 vpunpckhqdq y,y,y{%k}
1 vpunpcklbw y,y,y{%k}
1 vshufps i,x,x,x{%k}
"""
FORMS = [(mn, sh, int(n)) for n, mn, sh in (ln.split(" ", 2) for ln in TEXT.strip().split("\n"))]


def to_mask(shape):
    """Whether the form's destination is a mask register (set CQ), not a vector (set CP)."""
    return shape.rsplit(",", 1)[1].split("{")[0] == "k"


def general(t):
    """r32 or r64 for a general register; nothing for an operand that is a decoration alone; a KeyError for anything else."""
    if re.fullmatch(r"%e[a-ds][xpi]|%r\d+d", t):
        return "r32"
    if re.fullmatch(r"%r[a-ds][xpi]|%r\d+", t):
        return "r64"
    return {"": ""}[t]


def shape_of(text):
    """(mnemonic, shape) of one instruction as written here: form_sweep's spelling, from the text and not from its bytes."""
    mn, ops = text.split(" ", 1)
    kinds = []
    for t in re.split(r", (?![^(]*\))", ops):
        deco = re.sub(r"%k\d", "%k", "".join(re.findall(r"\{[^}]*\}", t)))
        t = re.sub(r"\s*\{[^}]*\}", "", t).strip()
        m = re.fullmatch(r"%([xyz])mm\d+|%(k)[0-7]", t)
        kinds.append(("i" if t.startswith("$") else "m" if re.match(r"-?\w*\(", t) else m.group(1) or m.group(2) if m else general(t)) + deco)
    return mn, ",".join(kinds)


def holders(forms):
    """{form: {the *_ops.S file: how many EVEX instructions of that form it has}} over EVERY such file here: the population that "no other row" speaks of.
    A line of one of the mnemonics that cannot be read is a refusal, not a file without rows."""
    here, res = os.path.dirname(os.path.abspath(__file__)), {f: {} for f in forms}
    for name in sorted(n for n in os.listdir(here) if n.endswith("_ops.S")):
        for line in open(os.path.join(here, name), encoding="utf-8"):
            m = re.match(r"\s+(?:\{evex\}\s*)?(v\w+)\s+(.*?)\s*/\* 62 ", line)
            if not m or m.group(1) not in {f[0] for f in forms}:
                continue
            try:
                f = shape_of("%s %s" % m.groups())
            except KeyError:
                raise SystemExit("⛔ evexk_forms: %s has a line of %s that is not read: %s" % (name, m.group(1), line.strip()))
            if f in res:
                res[f][name] = res[f].get(name, 0) + 1
    return res


if __name__ == "__main__":
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
    from portable import strict_flags
    strict_flags(__file__)
    print(__doc__)      # a library: each set's own selftest holds its half of the list
