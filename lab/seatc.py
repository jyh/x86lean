#!/usr/bin/env python3
"""Row 504 (c), P3 of D741: for each of the 50 rows of seat C an argument at which the moved definition gives ANOTHER value, and WHERE the two values differ. By numbers; no Lean ran and nothing here is a proof.

    python3 lab/seatc.py              the 50 rows, the controls and the plants; exit 1 where a row has no witness, a claim fails, a control moves, a plant stays green or a source line is not found once
    python3 lab/seatc.py --write      the same, and write lab/SEATC-2026-12-24.tsv

The definitions are mirrored in Python integers with the number that moves as a parameter: a literal goes up by one (`in`) or down by one (`out`), the top bit of a width is turned (`out`), as D713 has it.
What holds the mirror to the model: each row names the source text that it mirrors, which must stand in the file exactly as often as it says. That the mirror READS that text rightly is one person's reading.
A definition with a lane mask is mirrored at the exits that name `lane`; at the others the number does not stand, and the mirror says None."""
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__)); X = os.path.join(HERE, "..", "X86")
sys.path.insert(0, HERE)
SRC = {f: " ".join(open(os.path.join(X, f + ".lean"), encoding="utf-8").read().split()) for f in ("Oracle", "Value", "Semantics", "Bound", "Bound14", "SoftFloat", "Evex")}
rnd = random.Random(504); M64 = 2**64 - 1; r64 = lambda: rnd.getrandbits(64)
B = {False: (8, 23), True: (11, 52)}                                       # binary32, binary64

# ---- fields of a format, on a 64-bit carrier
def parts(f, x): ew, mw = f; return x >> mw & 2**ew - 1, x & 2**mw - 1, x >> ew + mw & 1
def nan(f, x): e, m, _ = parts(f, x); return e == 2**f[0] - 1 and m != 0
def snan(f, x): return nan(f, x) and not x >> f[1] - 1 & 1
def inf(f, x): e, m, _ = parts(f, x); return e == 2**f[0] - 1 and m == 0
def zero(f, x): e, m, _ = parts(f, x); return e == 0 and m == 0
def den(f, x): e, m, _ = parts(f, x); return e == 0 and m != 0
def shl(v, n): return v << n & M64 if n < 64 else 0
def lane(f, one, w=1): return shl(one, w + f[0] + f[1]) - 1 & M64        # (one <<< f.w) - 1, and f.w = w + ew + mw
quiet = lambda f: shl(1, f[1] - 1)
sbit = lambda f: shl(1, f[0] + f[1])
def two_nan(f, a, b, L): q = quiet(f); return (((a | q) & L, int(snan(f, a) or snan(f, b))) if nan(f, a) else ((b | q) & L, int(snan(f, a) or snan(f, b))) if nan(f, b) else None)
def fdiv(d, a, b, one=1, w=1): return two_nan(B[d], a, b, lane(B[d], one, w))
fmul = fdiv
def faddsub(d, sub, a, b, one=1):
    f = B[d]; L = lane(f, one); r = two_nan(f, a, b, L)
    if r or inf(f, a) or inf(f, b) or zero(f, a) and zero(f, b): return r
    if zero(f, b): return a & L, (2 | 0x10000 if den(f, a) else 0)
    return ((b ^ sbit(f) if sub else b) & L, 2 | 0x10000 if den(f, b) else 0) if zero(f, a) else None
def fsqrt(d, x, one=1):
    f = B[d]; L = lane(f, one)
    if nan(f, x): return (x | quiet(f)) & L, int(snan(f, x))
    if zero(f, x): return x & L, 0
    return (x & L, 0) if inf(f, x) and not parts(f, x)[2] else None
def ffma(d, x, y, z, one=1):
    f = B[d]; L = lane(f, one); s = int(any(snan(f, v) for v in (x, y, z)))
    return next((((v | quiet(f)) & L, s) for v in (x, y, z) if nan(f, v)), None)
def scalef(d, a, b, one=1):
    f = B[d]; L = lane(f, one)
    if nan(f, a) and inf(f, b) and not snan(f, a): return None
    r = two_nan(f, a, b, L)
    if r or inf(f, b): return r
    return (a & L, 2 if den(f, a) else 0) if inf(f, a) or zero(f, a) else None
def rangel(d, a, b, one=1):
    f = B[d]; L = lane(f, one)
    return next((((v | quiet(f)) & L, 1) for v in (a, b) if snan(f, v)), None)
# ---- the others
def draw(bits, c=0): return (shl(draw(bits[1:], c), 1) | bits[0]) if bits else c & M64      # n + 1: the first bit drawn is the lowest
def sval(w, x): x &= 2**w - 1; return x - 2**w if x >> w - 1 else x
def imul(w, a, b, two=2): n = sval(w, a) * sval(w, b) % 2**(two * w); return n % 2**w & M64, n >> w & M64
def turn(w, v): return v ^ 1 << w - 1
def mask(lw, v, top=False):                                               # movmskLane; pmovmskbLane at 8
    a = 0
    for i in range(128 // lw): b = v >> lw * i + lw - 1 & 1; a |= shl(turn(64, b) if top is True else b & 2**63 - 1 if top == "lost" else b, i)
    return a
def implen(x, dflt=16): return next((i for i in range(16) if x >> 8 * i & 255 == 0), dflt)
def shiftout(m, s, two=2, half0=0): t = min(max(s, 0), max(m.bit_length() - 1, 0) + two); return (m << -s, 0, half0) if s <= 0 else (m >> t, m % 2**t, 2**(t - 1))
def root(k, n, r, one=1):
    while k: k -= 1; c = r | one << k; r = c if c * c <= n else r
    return r
def floorexp(d, b, twelve=12, neg8=8192, pos8=8192):                      # d: one of the two formats, or a pair of widths
    f = B.get(d, d); e, m, s = parts(f, b); bias = 2**(f[0] - 1) - 1
    if zero(f, b): return 0
    if e < bias: return -1 if s else 0
    if e >= bias + twelve: return -neg8 if s else pos8
    c = 2**max(f[1] - (e - bias), 0); q, t = divmod(m + 2**f[1], c); return (-q if t == 0 else -q - 1) if s else q
def saeview(mx, k=0x1F80): return mx | k
def erview(mx, rc, k6=0x6000, k1=0x1F80): return (mx & ~k6 & 2**32 - 1 | rc << 13) | k1
def read(n, m, at=None, top=()):                                          # a memory read of n bytes at offsets of 16; `top` names the bits turned
    v = int.from_bytes(m[:n], "little")
    for b in top: v ^= 1 << b
    return v
def ddup(ln, m, q=False, z=False): v = sum((int.from_bytes(m[16 * i:16 * i + 8], "little") ^ (q << 127)) << 128 * i for i in range(ln)); return v ^ (z << 511)

# ---- arguments
def fl(d):
    f = B[d]; ew, mw = f; e = rnd.choice([0, 0, 1, 2**(ew - 1) - 1, 2**(ew - 1) + 10, 2**(ew - 1) + 11, 2**(ew - 1) + 12, 2**ew - 2, 2**ew - 1, 2**ew - 1, rnd.getrandbits(ew)])
    m = rnd.choice([0, 0, 1, 2**(mw - 1), 2**(mw - 1) - 1, 2**mw - 1, rnd.getrandbits(mw)]); hi = 0 if d else rnd.choice([0, 1, 2, 2**31, 2**32 - 1, rnd.getrandbits(32)])
    return hi << 32 | rnd.getrandbits(1) << ew + mw | e << mw | m
dbl = lambda: bool(rnd.getrandbits(1)); byts = lambda: bytes(rnd.choice([0, 255, 128, rnd.getrandbits(8)]) for _ in range(64))
v128 = lambda: int.from_bytes(byts()[:16], "little"); nz128 = lambda: int.from_bytes(bytes(rnd.randint(1, 255) for _ in range(16)), "little")
mxv = lambda: rnd.choice([0x1F80, 0, 1, 0x1F81, 0x7FFF, rnd.getrandbits(16)])
def num(n): return rnd.getrandbits(rnd.randint(1, n))
def flt(n, *pre):                                                         # a format, the arguments `pre`, and n operands of that format
    def g(): d = dbl(); return (d, *(p() for p in pre), *(fl(d) for _ in range(n)))
    return g
two, one_, three = flt(2), flt(1), flt(3); addsub = flt(2, dbl)

# ---- where the two values differ: o is the definition's value, n the moved one
W = lambda a: 1 + sum(B[a[0]])
def above(a, o, n): return (o[0] ^ n[0]) % 2**W(a) == 0 and o[1] == n[1]
def bits(*bs): t = sum(1 << b for b in bs); return lambda a, o, n: o ^ n == t
def past(a, o, n): return (o > 0) == (n > 0) and min(abs(o), abs(n)) >= 4096
def nan_in(f): return lambda a, o, n: a[0] >= 2**(sum(f) + 1) or nan(f, a[0])
def rounds(a, o, n): return o[:2] == n[:2] and (o[1] == 0 or ((o[1] > o[2]) - (o[1] < o[2])) == ((n[1] > n[2]) - (n[1] < n[2])))

LM = "bits at or above the lane alone, and the flags are the same"
ROWS = []
def row(site, way, f, text, k, args, fn, moved, claim, says, same_at=None): ROWS.append((site, way, f, text, k, args, fn, moved, claim, says, same_at))
def lanes(site, args, fn, name, f="SoftFloat"):
    for way, o in (("in", 2), ("out", 0)):
        row(site, way, f, name + " let f := if dbl then SoftFloat.binary64 else SoftFloat.binary32 let lane : BitVec 64 := (1 <<< f.w) - 1" if f == "Semantics" else name + " let lane : BitVec 64 := (1 <<< f.w) - 1", 1, args,
            fn, lambda *a, fn=fn, o=o: fn(*a, one=o), above, LM, ("binary64", lambda a: a[0]))
drawargs = lambda: ([rnd.getrandbits(1) for _ in range(rnd.choice([0, 1, 8, 16, 32, 64]))],)
for way, c in (("in", 1), ("out", M64)):
    row(287, way, "Oracle", "| 0 => (0, o) | n + 1 => let (b, o₁) := o.draw let (v, o₂) := o₁.drawVal n ((v <<< 1) ||| (if b then 1 else 0), o₂)", 1, drawargs, draw, lambda b, c=c: draw(b, c),
        lambda a, o, n: (o ^ n) % 2**len(a[0]) == 0, "bits at or above the count that is drawn", ("a count of 64", lambda a: len(a[0]) == 64))
row(379, "in", "Value", "let n : Nat := (p % ((2 : Int) ^ (2 * sz.bits))).toNat (BitVec.ofNat 64 (n % 2 ^ sz.bits), BitVec.ofNat 64 (n / 2 ^ sz.bits))", 1, lambda: (rnd.choice([8, 16, 32, 64]), r64(), r64()), imul, lambda *a: imul(*a, two=3),
    lambda a, o, n: o[0] == n[0] and (o[1] ^ n[1]) % 2**a[0] == 0, "the high half, at or above its size; the low half is the same", ("size 64", lambda a: a[0] == 64))
row(893, "out", "Semantics", "(fun acc i => acc ||| (((v >>> (8 * i + (8 - 1))) &&& 1).setWidth 64 <<< i)) 0", 1, lambda: (8, v128()), mask, lambda *a: mask(*a, top=True), bits(63), "bit 63 alone, at every argument: only the term of lane 0 keeps it")
row(1679, "out", "Bound", "def sgn (x : Nat) : Nat := x / 2147483648", 1, lambda: (rnd.choice([2**31, 2**32]) - rnd.randint(0, 3) if dbl() else num(32),), lambda x: x // 2**31, lambda x: x // (2**31 - 1), nan_in(B[False]), "under 2^32 at a NaN alone")
row(1987, "in", "Semantics", "((List.range 16).find? fun i => (x >>> (8 * i)).setWidth 8 == 0).getD 16", 1, lambda: ((nz128 if dbl() else v128)(),), implen, lambda x: implen(x, 17), lambda a, o, n: (o, n) == (16, 17), "17 for 16, where no byte is 0")
lanes(2017, two, fdiv, "def fdiv (f : Fmt) (rc : Nat) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=")
SH = "let t : Nat := min s.toNat (Nat.log2 m + 2) if s ≤ 0 then (m <<< s.natAbs, 0, 0) else (m >>> t, m % 2 ^ t, 2 ^ (t - 1))"; sh = lambda: (num(rnd.choice([3, 12, 60])), rnd.randint(-6, 70))
row(2109, "in", "SoftFloat", SH, 1, sh, shiftout, lambda m, s: shiftout(m, s, two=3), rounds, "the half alone, and the rest is on the same side of it")
row(2113, "in", "SoftFloat", SH, 1, sh, shiftout, lambda m, s: shiftout(m, s, half0=1), lambda a, o, n: rounds(a, o, n) and o[1] == 0, "the half alone, where the rest is 0")
row(2151, "in", "SoftFloat", "def w (f : Fmt) : Nat := 1 + f.ew + f.mw", 1, lambda: (dbl(),), lambda d: 1 + sum(B[d]), lambda d: 2 + sum(B[d]), lambda a, o, n: n == o + 1, "one more, at every format")
lanes(2153, two, fmul, "def fmul (f : Fmt) (rc : Nat) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=")
lanes(2179, addsub, faddsub, "def faddsub (f : Fmt) (rc : Nat) (sub : Bool) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=")
lanes(2553, one_, fsqrt, "def fsqrt (f : Fmt) (rc : Nat) (x : BitVec 64) : BitVec 64 × BitVec 32 :=")
def rootargs(): n = rnd.choice([num(12), num(60), num(30)**2]); return max(n.bit_length() - 1, 0) // 2 + 1, n, 0
row(2609, "in", "SoftFloat", "let c := r ||| (1 <<< k) isqrtGo k n (if c * c ≤ n then c else r)", 1, rootargs, root, lambda *a: root(*a, one=2), lambda a, o, n: o == n + 1 and n % 2 == 0, "the last bit of the root alone, lost: from 0, with the steps that fsqrt gives")
for site, i in ((3313, 0), (3315, 1), (3317, 2)):
    N = 128 << i; row(site, "in", "Semantics", "| .l128 => 128 | .l256 => 256 | .l512 => 512", 1, lambda: (rnd.randint(0, 2),), lambda l: 128 << l, lambda l, i=i: (128 << l) + (l == i),
        lambda a, o, n: n == o + 1 and all(n * k // d == o * k // d for d in (2, 8, 16, 32, 64, 128) for k in (1, 8, 16, 32) if k < d), "one more at its length; each quotient by 2 and by 8 to 128, and each `bits * from / to` with from < to and `to` a divisor of 128, is the same", ("the other two lengths", lambda a, i=i: a[0] != i))
ev = lambda *t: lambda: (rnd.randint(0, 2), byts())
def rdev(l, m, top=None): return read(16 << l, m, top=(511,) if top == l else ())
for site, l, t in ((3327, 0, "| .l128 => (s.readMem128 a).setWidth 512"), (3331, 1, "| .l256 => (s.readMem128 (a + 16) ++ s.readMem128 a).setWidth 512")):
    row(site, "out", "Evex", t, 1, ev(), rdev, lambda *a, l=l: rdev(*a, top=l), bits(511), "bit 511 alone, at every state of its length", ("the other two lengths", lambda a, l=l: a[0] != l))
row(3623, "in", "Semantics", "def mxcsrSaeView (mx : BitVec 32) : BitVec 32 := mx ||| 0x1F80#32", 1, lambda: (mxv(),), saeview, lambda m: saeview(m, 0x1F81), bits(0), "bit 0, IE, alone: set where it was clear")
row(3909, "out", "Bound14", "def sgn64 (x : Nat) : Nat := x / 9223372036854775808", 1, lambda: (rnd.choice([2**63, 2**64]) - rnd.randint(0, 3) if dbl() else num(64),), lambda x: x // 2**63, lambda x: x // (2**63 - 1), nan_in(B[True]), "under 2^64 at a NaN alone")
lanes(4225, two, scalef, "def scalefLane (dbl : Bool) (rc : Nat) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=", "Semantics")
FE = "else if e ≥ bias + 12 then (if neg then -8192 else 8192) else let m := (f.mant b).toNat + 2 ^ f.mw let c := 2 ^ (f.mw - (e - bias)) let q : Int := (m / c : Nat) if neg then (if m % c == 0 then -q else -q - 1) else q"
for site, way, kw in ((4263, "in", dict(twelve=13)), (4265, "in", dict(neg8=8193)), (4265, "out", dict(neg8=8191)), (4267, "in", dict(pos8=8193)), (4267, "out", dict(pos8=8191))):
    row(site, way, "Semantics", FE, 1, one_, floorexp, lambda *a, kw=kw: floorexp(*a, **kw), past, "both values are 4096 or more from 0, on the same side" + (", where the fraction has 12 bits at least" if site == 4263 else ""))
lanes(4279, two, rangel, "def rangeLane (dbl : Bool) (imm : BitVec 4) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=", "Semantics")
dwa = lambda: (int.from_bytes(byts(), "little"), rnd.randint(0, 15)); dw = lambda v, i: v >> 32 * i & 2**32 - 1
row(4489, "out", "Semantics", "def dwordAt (v : BitVec 512) (i : Nat) : BitVec 32 := v.extractLsb' (32 * i) 32", 1, dwa, dw, lambda v, i: turn(32, dw(v, i)), bits(31), "bit 31 alone, at every argument")
row(4761, "out", "Semantics", "| .l128 => (s.readMem .q a).setWidth 512", 1, lambda: (byts(),), lambda m: read(8, m), lambda m: read(8, m, top=(511,)), bits(511), "bit 511 alone, at every state (a widening kind at 128)")
lanes(4799, three, ffma, "def ffma (f : Fmt) (rc : Nat) (np nz : Bool) (x y z : BitVec 64) : BitVec 64 × BitVec 32 :=")
pw = lambda: (rnd.choice([16, 32, 64, 128, 256]), byts()); pm = lambda b, m: read(b // 8, m)
row(4853, "out", "Semantics", "if bits = 256 then s.readEvex .l256 a else (pmovxRead s a bits).setWidth 512", 1, pw, pm, lambda b, m: read(b // 8, m, top=(511,) if b != 256 else ()), bits(511), "bit 511 alone, at every state of a count other than 256", ("256 bits", lambda a: a[0] == 256))
for site, k, t in ((4855, 16, "if bits = 16 then (s.readMem .w a).setWidth 128"), (4857, 32, "else if bits = 32 then (s.readMem .d a).setWidth 128"), (4859, 64, "else if bits = 64 then (s.readMem .q a).setWidth 128")):
    row(site, "out", "Semantics", t, 1, lambda: (rnd.choice([16, 32, 64, 128]), byts()), pm, lambda b, m, k=k: read(b // 8, m, top=(127,) if b == k else ()), bits(127), f"bit 127 alone, at every state of a count of {k}", ("the other counts", lambda a, k=k: a[0] != k))
da = lambda: (rnd.choice([1, 2, 4]), byts()); DD = "| .l128 => (q a).setWidth 512 | .l256 => (q (a + 16) ++ q a).setWidth 512 | .l512 => (q (a + 48) ++ q (a + 32)) ++ (q (a + 16) ++ q a)"
row(4991, "out", "Evex", "let q := fun (b : BitVec 64) => (s.readMem .q b).setWidth 128", 1, da, ddup, lambda n, m: ddup(n, m, q=True), lambda a, o, n: o ^ n == sum(1 << 128 * i + 127 for i in range(a[0])), "the top bit of each lane of the length, at every state: ddup reads the low quadword")
for site, k in ((4993, 1), (4997, 2)): row(site, "out", "Evex", DD, 1, da, ddup, lambda n, m, k=k: ddup(n, m, z=n == k), bits(511), "bit 511 alone, at every state of its length", ("the other two lengths", lambda a, k=k: a[0] != k))
for site, l, t in ((5047, 0, "| .l128 => (f 0).setWidth 512"), (5053, 1, "| .l256 => (f 1 ++ f 0).setWidth 512")):
    row(site, "out", "Semantics", t + (" | .l256 => (f 1 ++ f 0).setWidth 512" if l == 0 else " | .l512 => zlanes f"), 1, ev(), rdev, lambda *a, l=l: rdev(*a, top=l), bits(511), "bit 511 alone, at every function of its length", ("the other two lengths", lambda a, l=l: a[0] != l))
ER = "((mx &&& ~~~0x6000#32) ||| (rc.setWidth 32 <<< 13)) ||| 0x1F80#32"; era = lambda: (mxv(), rnd.randint(0, 3))
row(5061, "in", "Semantics", ER, 1, era, erview, lambda *a: erview(*a, k6=0x6001), bits(0), "bit 0, IE, alone: cleared where it was set")
row(5067, "in", "Semantics", ER, 1, era, erview, lambda *a: erview(*a, k1=0x1F81), bits(0), "bit 0, IE, alone: set where it was clear")
row(5899, "out", "Semantics", "(fun acc i => acc ||| (((v >>> (k.laneBits * i + (k.laneBits - 1))) &&& 1).setWidth 64 <<< i)) 0", 1, lambda: (rnd.choice([8, 32, 64]), v128()), mask, lambda *a: mask(*a, top=True), bits(63), "bit 63 alone, at every argument")

def ask(args, fn, moved, claim, same_at, n):
    """-> asked, moved, the first witness (the one of least text among the first 50), the first argument at which the claim fails, the first at which it moves where it should not"""
    w, k, bad, leak = [], 0, None, None
    for _ in range(n):
        a = args(); o, v = fn(*a), moved(*a)
        if o == v: continue
        k += 1
        if len(w) < 50: w.append((len(repr(a)), repr(a), a, o, v))
        if same_at and same_at[1](a): leak = leak or a
        if not claim(a, o, v): bad = bad or (a, o, v)
    return n, k, min(w)[2:] if w else None, bad, leak
def show(x): return hex(x) if type(x) is int and x > 9 else x.hex() if type(x) is bytes else "(" + ", ".join(map(show, x)) + ")" if type(x) in (tuple, list) else str(x)

if __name__ == "__main__":
    N = 6000; red = []; out = []
    want = {(r[0], r[1]) for r in (l.rstrip("\n").split("\t") for l in open(os.path.join(HERE, "RULES-2026-12-24.tsv"), encoding="utf-8")) if len(r) > 4 and r[4] == "C"}
    name = {(r[0], r[1]): r[2:4] for r in (l.rstrip("\n").split("\t") for l in open(os.path.join(HERE, "RULES-2026-12-24.tsv"), encoding="utf-8")) if len(r) > 4}
    have = [(str(r[0]), r[1]) for r in ROWS]
    if set(have) != want or len(have) != len(want): red.append(f"the rows are not the 50 of seat C: missing {sorted(want - set(have))}, not of it {sorted(set(have) - want)}, given {len(have)}")
    for site, way, f, text, k, args, fn, moved, claim, says, same_at in ROWS:
        if (c := SRC[f].count(" ".join(text.split()))) != k: red.append(f"{site} {way}: its source text stands {c} times in {f}.lean, not {k}: {text[:60]}")
        n, m, w, bad, leak = ask(args, fn, moved, claim, same_at, N)
        if not w: red.append(f"{site} {way}: NO WITNESS in {n}")
        if bad: red.append(f"{site} {way}: the claim fails at {show(bad[0])}: {show(bad[1])} -> {show(bad[2])}")
        if leak: red.append(f"{site} {way}: it moves at {same_at[0]}: {show(leak)}")
        d, rule = name.get((str(site), way), ("?", "?")); out.append([str(site), way, d, rule, *(map(show, w) if w else ("-",) * 3), str(m), str(n), says, "" if not same_at else same_at[0]])
        print(f"{site} {way:3} {d:24} moves at {m:4} of {n}: {show(w[0])[:70] if w else '-'}: {show(w[1])[:44] if w else '-'} -> {show(w[2])[:44] if w else '-'}")
    # every exit that names `lane` is one that the mirror has: the count in the body of each definition, to the next definition or comment
    exits = dict(fdiv=2, fmul=2, faddsub=4, fsqrt=3, ffma=3, scalefLane=3, rangeLane=2)
    for d, k in exits.items():
        t = SRC["Semantics" if d.endswith("Lane") else "SoftFloat"].split(f"def {d} (")[1].split("/--")[0].split(" def ")[0]; c = t.replace("(", " ").replace(")", " ").replace(",", " ").split().count("lane")
        if c != k + 1: red.append(f"{d} names lane {c} times, and the mirror has {k} exits and the binding")
    print("exits that name lane: " + ", ".join(f"{d} {k}" for d, k in exits.items()))
    # the calls that meet another floorExp: the same rounded result and flags for every exponent of 4096 or more, by D742's mirror of roundPack
    import sticky_real as S
    q = 0
    for ew, mw in B.values():
        F = S.F(ew, mw)
        for _ in range(3000):
            x = rnd.choice([0, 1, 2**mw - 1, rnd.getrandbits(mw)]) | rnd.choice([0, 1, 2**ew - 2, rnd.randrange(2**ew - 1)]) << mw
            if x == 0: continue
            m, e = S.sig(F, x)
            for rc in range(4):
                for neg in (False, True):
                    for s in (1, -1): r = {S.rp(F, rc, neg, m, e + s * v) for v in (4096, 5000, 8191, 8192, 8193)}; q += 1; len(r) == 1 or red.append(f"roundPack parts at {ew, mw, rc, neg, hex(x), s}")
    print(f"roundPack at e + 4096, 5000, 8191, 8192, 8193 and their negatives: {q} asked, one answer each" if not any("roundPack" in r for r in red) else "roundPack PARTS")
    # 4263 at other formats (gemini's read, 12-24): the two formats that are drawn above can not show it. It moves at the exponent bias + 12 alone, so every fraction there is asked, both signs
    small = {}
    for mw in range(15):
        f = (5, mw); got = [(floorexp(f, b), floorexp(f, b, twelve=13)) for b in (s << 5 + mw | 27 << mw | m for s in (0, 1) for m in range(2**mw))]
        small[mw] = {past(None, o, n) for o, n in got if o != n}
    print("4263 at an exponent of 5 bits: the claim holds at every argument that moves for a fraction of " + ", ".join(str(k) for k, v in small.items() if v == {True}) + " bits, and at none for " + ", ".join(str(k) for k, v in small.items() if v == {False}))
    if any(v != {k >= 12} for k, v in small.items()): red.append(f"4263: the limit of 12 bits is not where the claim turns: {small}")
    # controls: the same code on moves that D713 has as the same function by construction, or that a theorem of D727 has: none may move
    ctl = [("the top bit of a widening, lost (893, 5899)", lambda: (rnd.choice([8, 32, 64]), v128()), mask, lambda *a: mask(*a, top="lost")), ("a lane mask at binary64", lambda: (True, fl(True), fl(True)), fdiv, lambda *a: fdiv(*a, one=2)), ("the width of binary64", lambda: (True, fl(True), fl(True)), fdiv, lambda *a: fdiv(*a, w=2))]
    for t, args, fn, mv in ctl:
        n, m, *_ = ask(args, fn, mv, lambda *a: True, None, N); print(f"control, {t}: moves at {m} of {n}"); m and red.append(f"control moves: {t}")
    # plants: a claim one bit too strong must be red
    pl = [("2017 in, the lane one bit wider", two, fdiv, lambda *a: fdiv(*a, one=2), lambda a, o, n: (o[0] ^ n[0]) % 2**(W(a) + 1) == 0), ("379 in, the high half one bit more", lambda: (8, r64(), r64()), imul, lambda *a: imul(*a, two=3), lambda a, o, n: (o[1] ^ n[1]) % 2**9 == 0),
          ("2109, the clamp one less", sh, shiftout, lambda m, s: shiftout(m, s, two=1), rounds), ("4263, the limit one less", one_, floorexp, lambda *a: floorexp(*a, twelve=11), past), ("2113, a rest of 1 for 0", sh, shiftout, lambda m, s: (lambda r: (r[0], 1, 0) if s <= 0 else r)(shiftout(m, s)), rounds)]
    for t, args, fn, mv, cl in pl:
        *_, bad, _ = ask(args, fn, mv, cl, None, N); print(f"plant, {t}: {'red' if bad else 'GREEN'}"); bad or red.append(f"plant stays green: {t}")
    print(f"{len(ROWS)} rows, {sum(r[4] != '-' for r in out)} with a witness; {len(red)} red"); [print("RED:", r) for r in red]
    if "--write" in sys.argv and not red:
        with open(os.path.join(HERE, "SEATC-2026-12-24.tsv"), "w", encoding="utf-8") as fh:
            fh.write("# Row 504 (c), P3 of D741: for each of the 50 rows of seat C an argument at which the moved definition gives another value, and where the two differ; by numbers, made by lab/seatc.py, which says what the arguments are. No Lean ran. A length stands as 0, 1, 2 for 128, 256, 512 bits, and in 4991 to 4997 as its count of lanes, 1, 2, 4.\n")
            fh.write("site\tway\tdefinition\trule\targument\tthe definition\tmoved\tmoves at\tof\twhere the two differ\tnever moved at\n" + "".join("\t".join(r) + "\n" for r in out))
    sys.exit(bool(red))
