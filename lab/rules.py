#!/usr/bin/env python3
"""Row 478 (D741): the 331 rows of D713's table that STOOD in the drive (D725) and have no theorem yet (D727), each under ONE rule, read from the source; no Lean.

    python3 lab/rules.py            print the groups and the checks; exit 1 where a row stands under no rule or two, where a rule names a row that is not one of the 331, or where a check fails
    python3 lab/rules.py --write    the same, and write lab/RULES-2026-12-24.tsv

seat  L: the definition itself is the same function.  K: it is, under a condition on its arguments that every caller keeps.
      C: the definition's VALUE moves and its callers cut the difference, so `the moved definition = the definition` (D727) is false of it.  -: another function.
What is checked: each row once, and the arithmetic of the rules that are finite or are about numbers.  That a rule is TRUE of its rows is a reading of the source by one person."""
import collections, math, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
rd = lambda f: [l.rstrip("\n").split("\t") for l in open(os.path.join(HERE, f), encoding="utf-8") if l[0].isdigit()]
done = {(r[2], r[1]) for f in ("SAME-2026-12-24.tsv", "SAME-SUB-2026-12-24.tsv") for r in rd(f)}
R = [r for r in rd("READ-NUM-2026-12-23.tsv") if r[8] == "same" and (r[0], r[1]) not in done]
G = {}


def g(code, seat, rule, rows):
    for k in rows.split():
        G.setdefault(k, []).append((code, seat, rule))


why = lambda s: " ".join(r[0] + r[1][0] for r in R if r[9].startswith(s))
g('QUOT', 'L', 'N/d does not move: finite over length, kind, size', why('a divisor of a count') + ' 4901i 4903i 6025i 6027i 5i 5745i 5749i 75i 755i 897i 1719i 1929i 2493i 2643i 2659i 4797i 5765i 5903i 5905i')
g('QUOT-W', 'K', 'N/w does not move for the widths that callers give (w >= 2, a divisor)', '967i 1361i 1363i 1365i 1551i 1569i 4543i')
g('QUOT-C', 'C', 'EvexLen.bits is one more; every call of it stands under a quotient that does not move', '3313i 3315i 3317i')
g('WIDER', 'L', 'the read falls to the 16-byte branch; vpmovxApply reads its low bytes only', '5o 5745o 5749o')
g('STEP-OUT', 'L', 'one step more of a fold: its term is shifted past the width (2275, 2551, 2625: and the function at 0 has no flag; 2015: and its flags are step 2 again)', '775i 795i 881i 1299i 1317i 1357i 1389i 1407i 1533i 1779i 1969i 2275i 2551i 2625i 2015i 2745i 4529i 4921i 5039i 5937i 5941i 5945i 5953i')
g('STEP-ZERO', 'L', 'one step more (899: two) reads a lane (4979: a bit) ABOVE the source, 0, and adds 0 with no flag; it is not shifted out', '1295i 1385i 1403i 1441i 1529i 2537i 4979i 6089i 6101i 899o')
g('BIT-ABOVE', 'L', 'one step more of a search looks above the register, where all is 0: 1975 wants a 1, finds none and gives its default, 16; 1985 wants a 0 and finds it at 16, which is the default', '1975i 1985i')
g('MM-HIGH', 'K', 'fewer steps for the 16: 897 out takes 15, 899 in takes 14; bytes 14 and 15 are not read, and they are 0, for the caller widens an MMX register (v < 2^64)', '897o 899i')
g('LEN17', 'C', 'an implicit length of 17 for 16: every comparison with an index below 16 agrees, and 1<<<17 = 1<<<16 = 0; needs that b has no 0 below its length', '1987i')
g('SHL-OUT', 'L', 'the turned top bit is shifted left out of the width', '21o 35o 47o 507o 685o 689o 693o 765o 813o 1001o 1013o 1025o 2345o 3341o 3669o 5063o 5857o 5999o 6059o 6071o')
g('SHL-OUT-W', 'K', 'the same, by (2i+1)*w: w >= 1', '1563o')
g('CUT-WRITE', 'L', 'the write behind it, in the same definition, takes fewer bits', '71o 837o 1941o 3629o 3683o 3693o 3695o 4545o 4547o')
g('LOW-HALF', 'L', 'the low 64 bits of a lanewise result read the low 64 of the operands (by kind)', '145o 149o 153o 157o 161o 165o 169o 845o 849o')
g('LOW-HALF-K', 'K', 'the same for every kind that mmxTaken has; haddw and six others read the high half, and both callers refuse them (D746; L until then)', '973o')
g('CALLEE-LOW', 'L', 'the callee reads the low lane alone (binary32 low 32; cvtpkAll widening, fmaLow low 64)', '85i 85o 105o 1107o 1109o 1115o 1117o 1997i 1997o 2003i 2003o 2613i 2613o 4765i 4765o 5799o 5805o 5813i 5813o 6093i 6093o 6097i 6097o')
g('SIGN', 'L', 'preFlags does not read the sign (2703 at binary32: nor any bit above the lane)', '2703i 2703o 6081i 6081o 6085i 6085o')
g('MOD', 'L', 'the bit is 0 modulo what is taken (32, 64, 4, 8)', '185i 185o 187i 187o 217i 217o 219i 219o 235i 235o 1323i 1323o 5965i 5965o 4521i 4521o')
g('SLICE', 'L', 'the product is read to bit 30 and moves from bit 31 up', '1445i 1445o 1447i 1447o')
g('EIGHT', 'L', 'eight terms, each with bit 63 turned: 8 * 2^63 = 0; nothing is cut', '1437o')
g('BOTH', 'C', 'the bit is turned in both sides of an equality, which stands in the caller', '4489o')
g('BOTH-HERE', 'L', 'the bit is turned in both sides of an equality of the same definition', '1963o')
g('CUT-CALLER', 'C', 'the value has the bit and each caller cuts it (a write of a length, a dword write, a low lane)', '893o 3327o 3331o 4761o 4853o 4855o 4857o 4859o 4991o 4993o 4997o 5047o 5053o 5899o')
g('LANE-MASK', 'C', 'the lane mask of an answer is wider; each caller cuts to the lane (2151 is Fmt.w, read by the lane masks alone)', '2017i 2017o 2153i 2153o 2179i 2179o 2553i 2553o 4225i 4225o 4279i 4279o 4799i 4799o 2151i')
g('ONE-BIT', 'L', 'one bit of the constant is read: bit 4, or the sign', '625i 627i 631i 631o 633i 633o 637i 637o 639i 639o')
g('UNREAD', 'L', 'the operand is not read (5807: by a widening kind)', '3411i 3411o 3429i 3429o 3433i 3433o 5807i 5807o')
g('ABOVE-COUNT', 'L', 'bit 63 of the opmask, and compress has 16 elements at most', '3285i 3285o')
g('STICKY', 'L', 'more working bits, a farther stand-in or a last unit far below a half: the answer rounds the same, by theorem: lab/SameRound.lean (D744)', '2041i 2043i 2043o 2207i 2207o 2211i 2215i 4823i 4823o 4827i 4831i 4833i 4833o 4835i')
g('STICKY-C', 'C', 'the value moves (half of a term that is all shifted out; the last bit of a root) and roundPack rounds the same', '2109i 2113i 2609i')
g('FUEL', 'L', 'more fuel, or the unit that the search does not need', '2591o 2593i 1663i 1663o 1667i')
g('BSQRT', 'K', 'the root under a start of 1 (n >= 1) or an end of n (n /= 1); the callers give n > 2^40', '1665i 1667o')
g('LOW-ZERO', 'L', 'the masked bit is 0: m is shifted by 21 at least', '2337i')
g('SET-BIT', 'L', 'the bit more is the sign, and the sign is set beside it', '2563i')
g('SATURATE', 'K', 'the next test answers the same where w <= bias f; each call has binary32 or binary64 and w = 32 or 64 (D742; L until then)', '2365i 2367i 2367o 2407i 2409i 2409o 2431i 2433i 2433o')
g('SATURATE-C', 'C', 'floorExp moves at or past 4096 and scalefLane is past every exponent', '4263i 4265i 4265o 4267i 4267o')
g('SGN-NAN', 'C', 'the sign moves for NaNs alone, and the caller has taken them out', '1679o 3909o')
g('ARITH', 'L', '(E - E%2)/2 = E/2; in the branch q0 = 2^53, E is odd and both are 0', '1617o 1633o 3881i 3889i 3891i')
g('DIV-NONE', 'L', 'no significand in range divides the number that is moved to or from, so the quotient is the same at each', '1705i 1705o 3899i 3951o')
g('NOT-SAME', '-', 'another function at 28 significands, inside the bound (line 257): no theorem', '3951i')
g('RANGE', 'K', 'the operand is under 8, or under 2^w', '1759i 3451i')
g('SIGN01', 'L', 'the sign is 0 or 1', '1821i')
g('REFUSED', 'L', 'finite over imm8: each value that moves is refused before', '1957o')
g('TWO-BRANCHES', 'L', 'imm8 15 goes to the general branch, which is roundLane at scale 0', '3733o 3745o')
g('SHIFT-WIDTH', 'L', 'a shift by the width of a truncated value is 0', '3531o 3537o')
g('LIMIT', 'L', 'at the limit both branches give the limit', '4605i')
g('LIMIT-K', 'K', 'at the limit both branches give the limit, where t <= f; each call narrows (D742; L until then)', '4589i')
g('DENORMAL', 'K', 'a denormal, or one unit more of it, is far below a half: where the exponent has 3 bits at least; shiftOut and roundsUp, not roundPack (D742; under STICKY until then)', '2441i')
g('LANE-ALL', 'L', 'cmpLane is all ones or 0, so bit 1 is bit 0', '3511i')
g('VIEW', 'C', 'IE in the view of MXCSR: nothing reads it, and the caller puts the old MXCSR back', '3623i 5061i 5067i')
g('NO-IE', 'L', 'the difference of two finite numbers has no IE', '4311i')
g('DEFAULT', 'L', 'the lookup never fails: a byte in a table of 256', '2757i 2757o')
g('ZERO', 'L', 'the mask after a gather is 0', '6013i 6013o')
g('KIND', 'K', 'a scalar FMA never has an alternating kind: step refuses it', '5885i')
g('DRAW', 'C', 'the start value stands above the n bits that are drawn; the three callers write n bits, or 64', '287i 287o')
g('IMUL', 'C', 'a wider product: the low half is the same, and the high half has more bits above its size, which the write cuts (at 64 the value has no more)', '379i')
g('DIV-ROOT', 'L', 'one significand in range divides 2^72 + 1, 14384033; there the quotient is one more and its root is the same', '1653i')

# D713's sentence names another reason than the source has: (how the sentence begins, the rules under which it is so)
OTHER = [("one lane or step more than the register has", {"QUOT", "QUOT-W", "MM-HIGH", "STEP-ZERO", "BIT-ABOVE", "LEN17"}),
         ("the bit is shifted out, cut off or masked", {"EIGHT", "BOTH-HERE"}), ("a working width, a stand-in", {"LANE-MASK", "LOW-ZERO", "SET-BIT"}), ("the next test gives the same", {"DENORMAL"}),
         ("the MMX operand", {"STEP-ZERO"}), ("the sign, which the flags do not read", {"CALLEE-LOW"}), ("128 * from / to only chooses", {"QUOT", "UNREAD"})]
keys = [r[0] + r[1][0] for r in R]
bad = [k for k in keys if len(G.get(k, [])) != 1] + [k for k in G if k not in set(keys)]
if bad:
    sys.exit(f"RED: under no rule or two, or not one of the {len(keys)} rows: {[(k, [x[0] for x in G.get(k, [])]) for k in bad]}")
c = collections.Counter(G[k][0] for k in keys)
for (a, b, t_), n in c.most_common():
    print(n, a, b, t_, sep="\t")
other = [r for r in R if any(r[9].startswith(w) and G[r[0] + r[1][0]][0][0] in cs for w, cs in OTHER)]
print(f"{len(keys)} rows, {len(c)} rules, seats {dict(collections.Counter(G[k][0][1] for k in keys))}; D713's sentence names another reason for {len(other)} of them")
# arithmetic of the finite and the number rules
sz = (8, 16, 32, 64); L = (128, 256, 512); T = []
def t(n, ok): T.append((n, ok))
t('QUOT divisors', all(N // (d - 1) == N // d for N in L for d in (32, 64, 128)))
t('QUOT dividends', all((N + 1) // w == N // w for N in (64,) + L for w in (8, 16, 32, 64)))
t('QUOT from/to', all((N + 1) * f // o == N * f // o for N in L for f in sz for o in sz if f < o))
t('REFUSED', all((i // 63 % 2 == i // 64 % 2) or i % 4 in (1, 3) or i // 4 % 4 in (1, 3) for i in range(256)))
t('MM-HIGH: 127/8 and 128/9 are 15 and 14 steps for 16; STEP-ZERO: 128/7 is two more', (127 // 8, 128 // 9, 128 // 8, 128 // 7) == (15, 14, 16, 18))
# the step past the end of each fold, from the source: (how far its term is shifted, the width of what it is put into); None: it is added or put in unshifted
PAST = {'775i': (8 * 16, 128), '795i': (4 * 32, 128), '881i': (8 * 8, 64), '1299i': ((4 + 4) * 16, 128), '1317i': (4 * 32, 128), '1357i': (16 * 8, 128), '1389i': ((8 + 8) * 8, 128), '1407i': ((4 + 4) * 16, 128),
        '1533i': ((8 + 8) * 8, 128), '1779i': (16 * 8, 128), '1969i': (16, 16), '2275i': (32 * 4, 128), '2551i': (64 * 2, 128), '2625i': (32 * 4, 128), '2015i': (32 * 4, 128), '2745i': (8 * 16, 128), '4529i': (8 * 8, 64),
        '4921i': (4 * 64, 256), '5039i': (32 * 4, 128), '5937i': (4 * 32, 128), '5941i': (8 * 16, 128), '5945i': (4 * 32, 128), '5953i': (8 * 32, 256),
        '1295i': ((0 + 4) * 16, 128), '1385i': ((0 + 8) * 8, 128), '1403i': ((0 + 4) * 16, 128), '1529i': ((0 + 8) * 8, 128), '2537i': (32 * 2, 128), '4979i': (64, 128), '899o': (17, 64), '1441i': None, '6089i': None, '6101i': None}
of = lambda rule: {k for k in G if G[k][0][0] == rule}
t('STEP-OUT: the term past the end is shifted out; STEP-ZERO: it is not', {k for k, v in PAST.items() if v and v[0] >= v[1]} == of('STEP-OUT') and {k for k, v in PAST.items() if not v or v[0] < v[1]} == of('STEP-ZERO'))
find = lambda n, p: next((i for i in range(n) if p(i)), None)      # List.find? over List.range n
t('BIT-ABOVE: at 17 steps 1975 finds nothing, 1985 finds 16, and both give 16', of('BIT-ABOVE') == {'1975i', '1985i'} and find(17, lambda j: 0 >> j & 1) is None and find(17, lambda i: (2**128 - 1) >> (8 * i) & 255 == 0) == 16 and find(16, lambda i: (2**128 - 1) >> (8 * i) & 255 == 0) is None)
def go(f, n, lo, hi):
    while f and lo + 1 < hi:
        m = (lo + hi) // 2; f -= 1
        if m * m <= n: lo = m
        else: hi = m
    return lo
def differ(h): return [n for n in range(3000) if h(n) != math.isqrt(n)]
t('FUEL', not differ(lambda n: go(n, n, 0, n + 1)) and not differ(lambda n: go(n + 1, n, 0, n + 2)))
t('BSQRT start 1 differs at', differ(lambda n: go(n + 1, n, 1, n + 1))); t('BSQRT end n differs at', differ(lambda n: go(n + 1, n, 0, n)))

# DIV-NONE, DIV-ROOT: (N+1)//m differs from N//m where m divides N+1, and (N-1)//m where m divides N. The factors are written down, and their product and the primality of each are checked.
def prime(n):       # Miller-Rabin on 13 bases: a proof below 3.3 * 10^24, which holds every factor here
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    return n in PB or n > 41 and all(n % a and (pow(a, d, n) == 1 or any(pow(a, d << i, n) == n - 1 for i in range(s))) for a in PB)
PB = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
def within(M, fs, lo, hi):
    assert math.prod(fs) == M and all(map(prime, fs)), M
    ds = {1}
    for p in fs: ds |= {a * p for a in ds}
    return sorted(m for m in ds if lo <= m < hi)
t('DIV-NONE 1705', within(2**47 + 1, [3, 283, 165768537521], 2**23 + 1, 2**24) == [] == within(2**47, [2] * 47, 2**23 + 1, 2**24))
t('DIV-NONE 3951 out', within(2**105, [2] * 105, 2**52 + 1, 2**53) == [])
t('DIV-NONE 3899', within(2**158 + 1, [5, 317, 381364611866507317969, 604462909806215075725313], 2**52, 2**54) == [])
D = within(2**72 + 1, [97, 257, 577, 673, 487824887233], 2**23, 2**25)      # the odd 2^24 + 1 is no m2: above 2^24 it is twice a significand
t('DIV-ROOT 1653', D == [14384033, 2**24 + 1] and all(math.isqrt((2**72 + 1) // m) == math.isqrt(2**72 // m) for m in D))
t('NOT-SAME 3951 in: 28 significands, the count of line 257', len(within(2**105 + 1, [3, 3, 11, 43, 211, 281, 331, 5419, 86171, 664441, 1564921], 2**52 + 1, 2**53)) == 28)
# DRAW, IMUL: the value moves and what is written does not
def drawn(bits, v):
    for b in reversed(bits): v = (v << 1) % 2**64 | b
    return v
def sv(w, x): return x - 2**w if x >> (w - 1) else x
def pair(w, a, b, k): p = sv(w, a) * sv(w, b) % 2**(k * w); return p % 2**w, (p >> w) % 2**64
rng = random.Random(478); dr, im = [], []
for w in sz:
    for _ in range(2000):
        bits = [rng.getrandbits(1) for _ in range(w)]; a = drawn(bits, 0); dr += [(a != b, (a - b) % 2**w == 0) for b in (drawn(bits, 1), drawn(bits, 2**64 - 1))]
    E = [0, 1, 2**(w - 1) - 1, 2**(w - 1), 2**w - 1] + [rng.getrandbits(w) for _ in range(60)]
    for x in E:
        for y in E: (l, h), (l3, h3) = pair(w, x, y, 2), pair(w, x, y, 3); im.append((h != h3, l == l3 and (h - h3) % 2**w == 0))
t('DRAW', any(m for m, _ in dr) and all(o for _, o in dr)); t('IMUL', any(m for m, _ in im) and all(o for _, o in im))
t('STICKY has its theorems: the rows of SAME-ROUND', sorted(k for k in G if G[k][0][0] == 'STICKY') == sorted(r[2] + r[1][0] for r in rd('SAME-ROUND-2026-12-24.tsv')))
for x in T: print('CHECK', *x)
if "--write" in sys.argv:
    with open(os.path.join(HERE, "RULES-2026-12-24.tsv"), "w", encoding="utf-8") as f:
        f.write("# Row 478 (D741): the 331 rows of READ-NUM-2026-12-23.tsv that stood in the drive and have no theorem, each under one rule; made by lab/rules.py, which says what the seats are. `other`: D713's sentence names another reason than the source has.\nsite\tway\tdefinition\trule\tseat\twhat it says\tD713's sentence\tthe sentence\n")
        for r in R: k = r[0] + r[1][0]; f.write("\t".join([r[0], r[1], r[3]] + list(G[k][0]) + [r[9], "other" if r in other else "holds"]) + "\n")
sys.exit(not all(o for n, o in T if 'differs' not in n))
