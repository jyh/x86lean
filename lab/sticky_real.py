"""Row 504 (a), D742: the definitions of SoftFloat in Python integers at binary32 and binary64, held to the machine's own double arithmetic; then each moved number of rule STICKY on cases built at the edges. usage: sticky_real.py SECONDS-A-ROW"""
import math, random, struct, sys, time, concurrent.futures as cf
class F:
    def __init__(s, ew, mw): s.ew, s.mw, s.B = ew, mw, 2**(ew-1)-1
D = dict(CLAMP=2, HALF0=0, DA=2, DB=4, AK=3, Y1=1, Y2=1, FK1=4, FB=1, FA=2, FK2=5, FA2=1, CVZ=0)
def lg(m): return max(m.bit_length()-1, 0)
def so(m, s, P):
    if s <= 0: return m << -s, 0, P['HALF0']
    t = min(s, lg(m)+P['CLAMP']); return m >> t, m & ((1 << t)-1), 1 << (t-1)
def up(rc, neg, q, r, h): return r != 0 and ((r > h or (r == h and q & 1 == 1)) if rc == 0 else neg if rc == 1 else (not neg) if rc == 2 else False)
def rp(f, rc, neg, m, e, P=D):
    mw, B = f.mw, f.B; sN = lg(m)+1-(mw+1); sS = 1-B-mw-e; q, r, h = so(m, max(sN, sS), P); q1 = q+up(rc, neg, q, r, h)
    k = max(e+sN+mw+B-1, 0) if sS <= sN else 0; bits = (k << mw)+q1; sg = (1 << (f.ew+mw)) if neg else 0; top = ((1 << f.ew)-1) << mw
    if bits < top:
        a, b, c = so(m, sN, P); a += up(rc, neg, a, b, c); lead = e+sN+(mw+1 if a == 1 << (mw+1) else mw)
        return sg+bits, (0x10000 if r == 0 else 0x30) if lead < 1-B else (0 if r == 0 else 0x20)
    return sg+(top if (True if rc == 0 else neg if rc == 1 else (not neg) if rc == 2 else False) else top-1), 0x28
def sig(f, x): e = (x >> f.mw) & ((1 << f.ew)-1); m = x & ((1 << f.mw)-1); return (m, 1-f.B-f.mw) if e == 0 else (m+(1 << f.mw), e-f.B-f.mw)
def div(f, rc, neg, x, y, P=D):
    (a, ea), (b, eb) = sig(f, x), sig(f, y); kk = P['DA']*f.mw+P['DB']; q, t = divmod(a << kk, b); return rp(f, rc, neg, 2*q+(t != 0), ea-eb-kk-1, P)
def fin(f, rc, sa, sb, x, y, e, P):
    v = (-x if sa else x)+(-y if sb else y); return ((1 << (f.ew+f.mw)) if rc == 1 else 0, 0) if v == 0 else rp(f, rc, v < 0, abs(v), e, P)
def add(f, rc, sa, sb, x, y, P=D):
    (a, ea), (b, eb) = sig(f, x), sig(f, y); d = ea-eb
    if abs(d) <= f.mw+P['AK']: return fin(f, rc, sa, sb, a << d, b, eb, P) if d >= 0 else fin(f, rc, sa, sb, a, b << -d, ea, P)
    return fin(f, rc, sa, sb, a << 3, P['Y1'], ea-3, P) if d > 0 else fin(f, rc, sa, sb, P['Y2'], b << 3, eb-3, P)
def fma(f, rc, sp, sz, x, y, z, P=D):
    (a, ea), (b, eb), (c, ez) = sig(f, x), sig(f, y), sig(f, z); p, ep = a*b, ea+eb
    if f.mw+P['FK1'] <= ep-ez: return fin(f, rc, sp, sz, p << 3, P['FB'], ep-3, P)
    if P['FA']*f.mw+P['FK2'] <= ez-ep: return fin(f, rc, sp, sz, P['FA2'], c << 3, ez-3, P)
    return fin(f, rc, sp, sz, p, c << (ez-ep), ep, P) if ep <= ez else fin(f, rc, sp, sz, p << (ep-ez), c, ez, P)
def cvt(f, w, rc, neg, x, P=D):
    e = (x >> f.mw) & ((1 << f.ew)-1); m = (x & ((1 << f.mw)-1))+(P['CVZ'] if e == 0 else 1 << f.mw)
    if e == (1 << f.ew)-1 or f.B+w <= e: return 1 << (w-1), 1
    q, r, h = so(m, f.B+f.mw-max(e, 1), P); n = q+up(rc, neg, q, r, h)
    return ((-n if neg else n) % (1 << w), 0x20 if r else 0) if (n <= 1 << (w-1) if neg else n < 1 << (w-1)) else (1 << (w-1), 1)
rnd = random.Random(20261224)
def pick(f, near=None):
    ms = [0, 1, 2, 3, (1 << f.mw)-1, (1 << f.mw)-2, 1 << (f.mw-1), (1 << (f.mw-1))-1, (1 << (f.mw-1))+1, rnd.getrandbits(f.mw)]; E = (1 << f.ew)-2
    e = rnd.choice([0, 0, 1, 2, E, rnd.randint(0, E), f.B, f.B+rnd.randint(-f.mw-6, f.mw+6)]) if near is None else min(max(near, 0), E)
    return max((e << f.mw) | rnd.choice(ms), 1)
def ex(f, x): return max((x >> f.mw) & ((1 << f.ew)-1), 1)
fl = lambda x: struct.unpack('<d', struct.pack('<Q', x))[0]; un = lambda v: struct.unpack('<Q', struct.pack('<d', v))[0]
S, G = F(8, 23), F(11, 52)
def machine(T):
    t0 = time.time(); n = bad = 0      # the mirror against the machine, round to nearest
    while time.time()-t0 < T:
        x, y, z = pick(G), pick(G), pick(G); a, b, c = map(fl, (x, y, z)); s = rnd.getrandbits(1)
        want = [add(G, 0, False, bool(s), x, y)[0] == un(a+(-b if s else b)), div(G, 0, False, x, y)[0] == un(a/b)]
        try: want.append(fma(G, 0, False, bool(s), x, y, z)[0] == un(math.fma(a, b, -c if s else c)))
        except OverflowError: pass
        n += len(want); bad += want.count(False)
    return bad, (f'mirror against the machine: {n} asked, {bad} differ')
mv = [('CLAMP', 1), ('HALF0', 1), ('DA', 1), ('DA', -1), ('DB', 1), ('DB', -1), ('AK', 1), ('AK', -1), ('AK', -2), ('Y1', 1), ('Y1', -1), ('Y2', 1), ('FK1', 1), ('FK1', -1), ('FK1', -2), ('FB', 1), ('FB', -1), ('FA', 1), ('FA', -1), ('FK2', 1), ('FK2', -1), ('FA2', 1), ('CVZ', 1)]
def row(a):
    (k, d), T = a; rnd.seed(f'{k}{d}')
    if 1:
        Q = dict(D); Q[k] += d; t0 = time.time(); n = r = bad = 0; first = ''
        while time.time()-t0 < T:
            for f in (S, G):
                rc, s, u = rnd.randrange(4), bool(rnd.getrandbits(1)), bool(rnd.getrandbits(1)); x = pick(f); L = []
                if k in ('CLAMP', 'HALF0', 'DA', 'DB'): y = pick(f); L.append((div, (f, rc, s, x, y)))
                if k in ('CLAMP', 'HALF0', 'AK', 'Y1', 'Y2'): y = pick(f, rnd.choice([None, ex(f, x)+rnd.choice([-1, 1])*(f.mw+rnd.randint(0, 6))])); L.append((add, (f, rc, s, u, x, y)))
                if k in ('CLAMP', 'HALF0', 'FK1', 'FB', 'FA', 'FK2', 'FA2'):
                    y = pick(f); g = ex(f, x)+ex(f, y)-f.B-f.mw; z = pick(f, rnd.choice([None, g-f.mw-rnd.randint(1, 7), g+2*f.mw+rnd.randint(1, 8), g+3*f.mw+rnd.randint(1, 8)])); L.append((fma, (f, rc, s, u, x, y, z)))
                if k in ('CLAMP', 'HALF0', 'CVZ'): L.append((cvt, (f, rnd.choice([32, 64]), rc, s, x)))
                for h, a in L:
                    n += 1
                    if h(*a) != h(*a, Q): bad += 1; first = first or f'{h.__name__} mw{f.mw} rc{rc} ' + ' '.join(hex(v) for v in a[2:] if v is not True and v is not False)
        return bad, (f'{k:6}{d:+d}  asked {n:7}  {"SAME" if not bad else f"MOVES {bad}  {first}"}')
if __name__ == '__main__':
    T = float(sys.argv[1])
    with cf.ProcessPoolExecutor(8) as P:
        m, rs = P.submit(machine, T), list(P.map(row, [(x, T) for x in mv])); m = m.result()
    print(m[1]); [print(s) for _, s in rs]; seen = {('DA', -1), ('AK', -2), ('Y1', -1), ('FB', -1), ('FA', -1), ('FK1', -2)}      # a pin or a case sees the first, third, fourth and fifth; two steps are outside the table
    sys.exit(m[0] != 0 or any(b and x not in seen for x, (b, _) in zip(mv, rs)))
