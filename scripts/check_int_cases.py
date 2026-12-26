#!/usr/bin/env python3
"""check_int_cases.py -- the integer, packed-integer, move and branch cases of a differential run, computed a third time (row 426).

One instruction is read from the vector's assembly text and run here on the case's pre-state, by rules written from the SDM. The WHOLE
post-state is asked of both records: what the instruction writes, that nothing else moved, that it stops where it must, and that the
fields the model calls undefined are the ones that the SDM does. x86isa's record must read the same, but where
`check_declared_values.py` computes that it is wrong.

One rule is x86isa's and not the SDM's: after the last iteration of a repeated string form RIP stays (60 cases of 24 vectors; D46).

    x86lean-diff emit-asm run/all.s all
    check_int_cases.py run/lean.txt run/oracle.txt run/all.s
    check_int_cases.py --selftest        (the judge's arms and the reader's, over made cases)

rc 0 every field as computed; 1 a finding; 2 nothing was judged. The forms that are not computed, and the cases that read a byte the
records do not show, are counted beside the verdict.
"""
import argparse, collections, itertools, multiprocessing, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_declared_values import Pre, SAME, by_vector, hexw, join, lanes, rules, sgn, whole_run  # noqa: E402

M64 = (1 << 64) - 1
NAMES = ('ax', 'cx', 'dx', 'bx', 'sp', 'bp', 'si', 'di')
REG = {}
for _r in NAMES:
    REG.update({'r' + _r: ('r' + _r, 64, 0), 'e' + _r: ('r' + _r, 32, 0), _r: ('r' + _r, 16, 0), (_r[0] if _r[1] == 'x' else _r) + 'l': ('r' + _r, 8, 0)})
for _r in 'acdb':
    REG[_r + 'h'] = ('r' + _r + 'x', 8, 8)
for _i in range(8, 16):
    REG.update({f'r{_i}': (f'r{_i}', 64, 0), f'r{_i}d': (f'r{_i}', 32, 0), f'r{_i}w': (f'r{_i}', 16, 0), f'r{_i}b': (f'r{_i}', 8, 0)})
WID = {'b': 8, 'w': 16, 'l': 32, 'q': 64}
FLAGS = ('cf', 'pf', 'af', 'zf', 'sf', 'of')
# The harness's own segment bases, which the records do not show (`mkPre` of Tests/Vectors.lean). A load through FS with no displacement and no
# index has another one there (`fsBareBase`), so that it reads 0x2010. A base that is wrong here is a finding, or a case that is not computed.
SEG = {None: 0, 'fs': 0x1fd8, 'gs': 0x1fe8}


class Unseen(Exception):
    """A byte that the records do not show decides this case."""


class Stop(Exception):
    """The instruction faults: both sides must refuse."""


class State:
    def __init__(self, pre, length):
        self.f, self.g, self.len = pre, dict(pre), length
        self.mem, self.undef = dict(Pre(pre).mem), set()
        self.next = (int(pre['rip'], 16) + length) & M64

    def reg(self, n):
        return int(self.g[n], 16)

    def flag(self, **k):
        for n, v in k.items():
            self.g[n] = str(int(v))

    def un(self, *names):
        self.undef |= set(names)

    def offset(self, o):
        """The effective address, which LEA writes: the segment's base is no part of it."""
        _, _seg, disp, base, index, scale = o
        return (disp + (self.next if base == 'rip' else self.reg(base) if base else 0) + (self.reg(index) * scale if index else 0)) & M64

    def ea(self, o):
        _, seg, disp, base, index, _scale = o
        bare = seg == 'fs' and not disp and not index
        return (self.offset(o) + ((0x10 if base else 0x2010) if bare else SEG[seg])) & M64

    def load(self, a, n):
        self.canon(a)
        b = [self.mem.get((a + i) & M64) for i in range(n)]
        if None in b:
            raise Unseen
        return sum(x << 8 * i for i, x in enumerate(b))

    def store(self, a, n, v):
        self.canon(a)
        for i in range(n):
            if (a + i) & M64 in self.mem:
                self.mem[(a + i) & M64] = v >> 8 * i & 255

    def canon(self, a):
        if a + (1 << 47) & M64 >= 1 << 48:
            raise Stop

    def get(self, o, w):
        if o[0] == 'i':
            return o[1] & ((1 << w) - 1)
        if o[0] == 'r':
            return self.reg(o[1]) >> o[3] & ((1 << w) - 1)
        if o[0] == 'm':
            return self.load(self.ea(o), w // 8)
        if o[0] == 'y' and w == 256:
            return self.reg(f'ymmhi{o[1]}') << 128 | self.reg(f'xmm{o[1]}')
        return self.reg(f'mm{o[1]}' if o[0] == 'mm' else f'xmm{o[1]}') & ((1 << w) - 1)

    def put(self, o, w, v):
        v &= (1 << w) - 1
        if o[0] == 'r':
            old = self.reg(o[1])
            self.g[o[1]] = hexw(v if w >= 32 else old & ~(((1 << w) - 1) << o[3]) | v << o[3], 64)
        elif o[0] == 'm':
            self.store(self.ea(o), w // 8, v)
        elif o[0] == 'mm':
            self.g[f'mm{o[1]}'] = hexw(v, 64)
        else:  # xmm, the low w bits
            k = f'xmm{o[1]}'
            self.g[k] = hexw(self.reg(k) >> w << w | v, 128)

    def vput(self, o, w, v):
        """A VEX destination: every bit above the vector length is cleared."""
        self.g[f'xmm{o[1]}'], self.g[f'ymmhi{o[1]}'], self.g[f'zmmhi{o[1]}'] = hexw(v, 128), hexw(v >> 128 if w == 256 else 0, 128), '0' * 64

    def szp(self, r, w):
        self.flag(zf=r & ((1 << w) - 1) == 0, sf=r >> (w - 1) & 1, pf=bin(r & 255).count('1') % 2 == 0)

    def add(self, a, b, c, w, keep_cf=False):
        r = a + b + c
        self.szp(r, w)
        self.flag(af=(a & 15) + (b & 15) + c > 15, of=(~(a ^ b) & (a ^ r)) >> (w - 1) & 1)
        keep_cf or self.flag(cf=r >> w)
        return r & ((1 << w) - 1)

    def sub(self, a, b, c, w, keep_cf=False):
        r = a - b - c
        self.szp(r & ((1 << w) - 1), w)
        self.flag(af=(a & 15) - (b & 15) - c < 0, of=((a ^ b) & (a ^ r)) >> (w - 1) & 1)
        keep_cf or self.flag(cf=r < 0)
        return r & ((1 << w) - 1)

    def cc(self, c):
        z = {k: self.g[k] == '1' for k in FLAGS}
        neg = len(c) > 1 and c[0] == 'n' and c != 'np' or c in ('np', 'ae', 'a', 'ge', 'g')
        base = {'np': 'p', 'ae': 'b', 'a': 'be', 'ge': 'l', 'g': 'le'}.get(c, c[1:] if neg else c)
        return {'o': z['of'], 'b': z['cf'], 'e': z['zf'], 'be': z['cf'] or z['zf'], 's': z['sf'], 'p': z['pf'], 'l': z['sf'] != z['of'],
                'le': z['zf'] or z['sf'] != z['of']}[base] != neg

    def push(self, w, v):
        sp = self.reg('rsp') - w // 8 & M64
        self.store(sp, w // 8, v)
        self.g['rsp'] = hexw(sp, 64)

    def pop(self, w):
        v = self.load(self.reg('rsp'), w // 8)
        self.g['rsp'] = hexw(self.reg('rsp') + w // 8, 64)
        return v

    def jump(self, a):
        self.canon(a & M64)
        self.next = a & M64

    def done(self):
        for k, v in self.f.items():
            if k.startswith('mem@'):
                self.g[k] = ''.join('%02x' % self.mem[int(k[4:], 16) + i] for i in range(len(v) // 2))
        self.g['rip'] = hexw(self.next, 64)
        return self.g


def operand(t):
    t = t.strip()
    if t[0] == '$':
        return 'i', int(t[1:], 0)
    if t[0] == '%' and ':' not in t:
        n = t[1:]
        if n in REG:
            r, w, sh = REG[n]
            return 'r', r, w, sh
        m = re.fullmatch(r'(xmm|ymm|mm)(\d+)', n)
        if not m:
            raise KeyError(t)
        return {'xmm': 'x', 'ymm': 'y', 'mm': 'mm'}[m[1]], int(m[2])
    if t[0] == '.':
        return 'j', int(t[1:], 0)
    m = re.fullmatch(r'(?:%([fg]s):)?(-?(?:0x)?[0-9a-f]+)?(?:\((?:%(\w+))?(?:,\s*%(\w+)(?:,\s*(\d+))?)?\))?', t)
    if not m or t == '':
        raise KeyError(t)
    return 'm', m[1], int(m[2] or '0', 0), m[3], m[4], int(m[5] or 1)


# ── general-purpose forms: (state, operands in Intel order, width) ──────────────────────────────────────────────────────
def alu(k):
    def f(s, o, w):
        d, a, b = o[0], s.get(o[0], w), sgn(o[1][1], 64) & ((1 << w) - 1) if o[1][0] == 'i' else s.get(o[1], w)
        c = int(s.g['cf'])
        if k in ('and', 'or', 'xor', 'test'):
            r = a & b if k in ('and', 'test') else a | b if k == 'or' else a ^ b
            s.szp(r, w)
            s.flag(cf=0, of=0)
            s.un('af')
        else:
            r = {'add': lambda: s.add(a, b, 0, w), 'adc': lambda: s.add(a, b, c, w), 'sub': lambda: s.sub(a, b, 0, w),
                 'cmp': lambda: s.sub(a, b, 0, w), 'sbb': lambda: s.sub(a, b, c, w)}[k]()
        if k not in ('cmp', 'test'):
            s.put(d, w, r)
    return f


def one(k):
    def f(s, o, w):
        a = s.get(o[0], w)
        s.put(o[0], w, {'inc': lambda: s.add(a, 1, 0, w, True), 'dec': lambda: s.sub(a, 1, 0, w, True), 'neg': lambda: s.sub(0, a, 0, w),
                        'not': lambda: ~a}[k]())
    return f


def count(s, o, w):
    return (s.reg('rcx') if len(o) == 1 or o[-1][0] == 'r' else o[-1][1] if o[-1][0] == 'i' else 1) & (63 if w == 64 else 31)


def shift(k):
    def f(s, o, w):
        n = 1 if len(o) == 1 else count(s, o, w)
        a, c, m = s.get(o[0], w), int(s.g['cf']), (1 << w) - 1
        msb = lambda v: v >> (w - 1) & 1
        if n == 0:
            return s.put(o[0], w, a)
        if k in ('shl', 'shr', 'sar'):
            r = a << n & m if k == 'shl' else a >> n if k == 'shr' else sgn(a, w) >> n & m
            c = a << n >> w & 1 if k == 'shl' else (a if k == 'shr' else sgn(a, w)) >> (n - 1) & 1
            s.szp(r, w)
            s.flag(cf=c, of=msb(r) ^ c if k == 'shl' else msb(a) if k == 'shr' else 0)
            s.un('af', *(['cf'] if n >= w and k != 'sar' else []))
        elif k in ('rol', 'ror'):
            t = n % w
            r = (a << t | a >> (w - t)) & m if k == 'rol' else (a >> t | a << (w - t)) & m
            c = r & 1 if k == 'rol' else msb(r)
            s.flag(cf=c, of=msb(r) ^ c if k == 'rol' else msb(r) ^ r >> (w - 2) & 1)
        else:
            t, big = n % (w + 1), a | c << w
            r = (big << t | big >> (w + 1 - t)) if k == 'rcl' else (big >> t | big << (w + 1 - t))
            s.flag(cf=r >> w & 1, of=msb(r) ^ r >> w & 1 if k == 'rcl' else msb(r) ^ r >> (w - 2) & 1)
            r &= m
        if n != 1:
            s.un('of')
        s.put(o[0], w, r)
    return f


def shd(left):
    def f(s, o, w):
        n = (s.reg('rcx') if o[2][0] == 'r' else o[2][1]) & (63 if w == 64 else 31)
        a, b = s.get(o[0], w), s.get(o[1], w)
        if n == 0:
            return s.put(o[0], w, a)
        if n > w:
            if o[0][0] != 'r':
                raise Stop  # an undefined result in memory: the model declines
            return s.un(*FLAGS, f'{o[0][1]}.lo{w}')
        big = (a << w | b) << n if left else (b << w | a) >> n
        r, c = (big >> w, a >> (w - n) & 1) if left else (big, a >> (n - 1) & 1)
        r &= (1 << w) - 1
        s.szp(r, w)
        s.flag(cf=c, of=(r ^ a) >> (w - 1) & 1)
        s.un('af', *(['of'] if n != 1 else []))
        s.put(o[0], w, r)
    return f


def mul(signed):
    def f(s, o, w):
        if len(o) > 1:  # imul r, r/m or imul r, r/m, imm
            x, y = (sgn(s.get(q, w), w) for q in (o[-2:] if len(o) == 3 else o))
            v = x * y
            s.put(o[0], w, v)
        else:
            x, y = s.reg('rax') & ((1 << w) - 1), s.get(o[0], w)
            v = sgn(x, w) * sgn(y, w) if signed else x * y
            wide(s, w, v & ((1 << 2 * w) - 1))
        s.flag(cf=(sgn(v, w) if signed else v & ((1 << w) - 1)) != v, of=(sgn(v, w) if signed else v & ((1 << w) - 1)) != v)
        s.un('sf', 'zf', 'af', 'pf')
    return f


def wide(s, w, v):
    if w == 8:
        s.put(('r', 'rax', 16, 0), 16, v)
    else:
        s.put(('r', 'rax', w, 0), w, v)
        s.put(('r', 'rdx', w, 0), w, v >> w)


def div(signed):
    def f(s, o, w):
        m = (1 << w) - 1
        n = s.reg('rax') & 0xffff if w == 8 else (s.reg('rdx') & m) << w | s.reg('rax') & m
        d = s.get(o[0], w)
        if signed:
            n, d = sgn(n, 2 * w), sgn(d, w)
        if d == 0:
            raise Stop
        q = abs(n) // abs(d) * (1 if (n < 0) == (d < 0) else -1)
        if not (-(1 << (w - 1)) <= q < 1 << (w - 1) if signed else q <= m):
            raise Stop
        r = n - q * d
        wide(s, w, (r & m) << w | q & m)
        s.un(*FLAGS)
    return f


def bit(k):
    def f(s, o, w):
        n = s.get(o[1], w) if o[1][0] == 'r' else o[1][1]
        if o[0][0] == 'm' and o[1][0] == 'r':
            a = s.ea(o[0]) + (sgn(n, w) >> 3) & M64
            n, v = n & 7, s.load(a, 1)
            put = lambda x: s.store(a, 1, x)
        else:
            n, v = n % w, s.get(o[0], w)
            put = lambda x: s.put(o[0], w, x)
        s.flag(cf=v >> n & 1)
        s.un('of', 'sf', 'af', 'pf')
        if k != 'bt':
            put(v | 1 << n if k == 'bts' else v & ~(1 << n) if k == 'btr' else v ^ 1 << n)
    return f


def scan(k):
    def f(s, o, w):
        v = s.get(o[1], w)
        if k in ('bsf', 'bsr'):
            s.flag(zf=v == 0)
            s.un('cf', 'of', 'sf', 'af', 'pf')
            if v:  # at a zero source the destination is unmodified (SDM 093US, D346)
                s.put(o[0], w, v.bit_length() - 1 if k == 'bsr' else (v & -v).bit_length() - 1)
        elif k == 'popcnt':
            s.put(o[0], w, bin(v).count('1'))
            s.flag(zf=v == 0, cf=0, of=0, sf=0, af=0, pf=0)
        else:
            r = w - v.bit_length() if k == 'lzcnt' else (v & -v).bit_length() - 1 if v else w
            s.put(o[0], w, r)
            s.flag(cf=v == 0, zf=r == 0)
            s.un('of', 'sf', 'af', 'pf')
    return f


def blsi(s, o, w):
    v = s.get(o[1], w)
    r = v & -v
    s.put(o[0], w, r)
    s.szp(r, w)
    s.flag(cf=v != 0, of=0)
    s.un('af', 'pf')


def shx(k):
    def f(s, o, w):
        v, n = s.get(o[1], w), s.get(o[2], w) % w
        s.put(o[0], w, v << n if k == 'shlx' else v >> n if k == 'shrx' else sgn(v, w) >> n)
    return f


def adx(fl):
    def f(s, o, w):
        r = s.get(o[0], w) + s.get(o[1], w) + int(s.g[fl])
        s.put(o[0], w, r)
        s.flag(**{fl: r >> w})
    return f


def both(s, w, *writes):
    """Two writes in the SDM's order, but memory first: the address is the old state's (D676)."""
    for o, v in sorted(writes, key=lambda x: x[0][0] != 'm'):
        s.put(o, w, v)


def xchg(s, o, w):
    a, b = s.get(o[0], w), s.get(o[1], w)
    both(s, w, (o[0], b), (o[1], a))


def xadd(s, o, w):
    a, b = s.get(o[0], w), s.get(o[1], w)
    r = s.add(a, b, 0, w)
    both(s, w, (o[1], a), (o[0], r))


def cmpxchg(s, o, w):
    acc, d = ('r', 'rax', w, 0), s.get(o[0], w)
    a = s.get(acc, w)
    s.sub(a, d, 0, w)
    if a == d:
        s.put(o[0], w, s.get(o[1], w))
    else:
        both(s, w, (acc, d), *([(o[0], d)] if o[0][0] == 'm' else []))


def cmpxchg8b(s, o, w):
    d, lo = s.get(o[0], 64), 0xffffffff
    eq = d == (s.reg('rdx') & lo) << 32 | s.reg('rax') & lo
    s.flag(zf=eq)
    if eq:
        s.put(o[0], 64, (s.reg('rcx') & lo) << 32 | s.reg('rbx') & lo)
    else:
        wide(s, 32, d)


def mov(s, o, w):
    s.put(o[0], w, sgn(o[1][1], 64) if o[1][0] == 'i' else s.get(o[1], w))


def bswap(s, o, w):
    s.put(o[0], w, int.from_bytes(s.get(o[0], w).to_bytes(w // 8, 'little'), 'big'))


def movbe(s, o, w):
    s.put(o[0], w, int.from_bytes(s.get(o[1], w).to_bytes(w // 8, 'little'), 'big'))


GPR = {**{k: alu(k) for k in ('add', 'or', 'adc', 'sbb', 'and', 'sub', 'xor', 'cmp', 'test')}, **{k: one(k) for k in ('inc', 'dec', 'neg', 'not')},
       **{k: shift(k) for k in ('shl', 'shr', 'sar', 'rol', 'ror', 'rcl', 'rcr')}, 'shld': shd(True), 'shrd': shd(False), 'mul': mul(False), 'imul': mul(True),
       'div': div(False), 'idiv': div(True), **{k: bit(k) for k in ('bt', 'bts', 'btr', 'btc')}, **{k: scan(k) for k in ('bsf', 'bsr', 'lzcnt', 'tzcnt', 'popcnt')},
       'blsi': blsi, 'shlx': shx('shlx'), 'shrx': shx('shrx'), 'sarx': shx('sarx'), 'adcx': adx('cf'), 'adox': adx('of'), 'xchg': xchg, 'xadd': xadd,
       'cmpxchg': cmpxchg, 'mov': mov, 'movabs': mov, 'bswap': bswap, 'movbe': movbe,
       'lea': lambda s, o, w: s.put(o[0], w, s.offset(o[1])), 'nop': lambda s, o, w: None,
       'push': lambda s, o, w: s.push(w, sgn(o[0][1], 64) if o[0][0] == 'i' else s.get(o[0], w)),
       'pop': lambda s, o, w: s.put(o[0], w, s.pop(w))}
LOCKED = ('add', 'adc', 'and', 'btc', 'btr', 'bts', 'cmpxchg', 'cmpxchg8b', 'dec', 'inc', 'neg', 'not', 'or', 'sbb', 'sub', 'xadd', 'xor', 'xchg')
RFL = (('cf', 0), ('pf', 2), ('af', 4), ('zf', 6), ('sf', 7), ('if', 9), ('df', 10), ('of', 11), ('nt', 14), ('id', 21))


def pushf(s):
    s.push(64, sum(int(s.g[n]) << b for n, b in RFL) | 2 | int(s.g['iopl']) << 12)


def ext(frm, to):
    return lambda s: s.put(('r', 'rax', to, 0), to, sgn(s.reg('rax'), frm))


def spread(w):
    return lambda s: s.put(('r', 'rdx', w, 0), w, -(s.reg('rax') >> (w - 1) & 1))


def leave(s):
    s.g['rsp'] = s.g['rbp']
    s.g['rbp'] = hexw(s.pop(64), 64)


def stop(s):
    raise Stop


NONE = {'cbtw': ext(8, 16), 'cwtl': ext(16, 32), 'cltq': ext(32, 64), 'cwtd': spread(16), 'cltd': spread(32), 'cqto': spread(64), 'nop': lambda s: None,
        'endbr64': lambda s: None, 'pause': lambda s: None, 'sfence': lambda s: None, 'lfence': lambda s: None, 'clc': lambda s: s.flag(cf=0), 'stc': lambda s: s.flag(cf=1),
        'cmc': lambda s: s.flag(cf=s.g['cf'] == '0'), 'cld': lambda s: s.flag(df=0), 'std': lambda s: s.flag(df=1), 'pushfq': pushf, 'leaveq': leave,
        'retq': lambda s: s.jump(s.pop(64)), 'ud2': stop, 'int3': stop,
        'vzeroupper': lambda s: s.g.update({f'{k}{i}': '0' * n for i in range(16) for k, n in (('ymmhi', 32), ('zmmhi', 64))})}


def string(op, w, rep):
    """One MOVS, STOS, LODS, CMPS or SCAS. A repeated one makes ONE iteration, as the model's step and x86isa's do: RIP stays, and
    the step that finds the count 0 moves on (measured of x86isa, `X86/Semantics.lean` at the repeat prefixes); a comparison that ends the loop moves on at once."""
    acc = ('r', 'rax', w, 0)

    def step(s):
        d = (-1 if s.g['df'] == '1' else 1) * w // 8
        si, di = s.reg('rsi'), s.reg('rdi')
        if op == 'movs':
            s.store(di, w // 8, s.load(si, w // 8))
        elif op == 'stos':
            s.store(di, w // 8, s.get(acc, w))
        elif op == 'lods':
            s.put(acc, w, s.load(si, w // 8))
        else:
            s.sub(s.load(si, w // 8) if op == 'cmps' else s.get(acc, w), s.load(di, w // 8), 0, w)
        if op in ('movs', 'lods', 'cmps'):
            s.g['rsi'] = hexw(si + d, 64)
        if op != 'lods':
            s.g['rdi'] = hexw(di + d, 64)

    def f(s):
        if not rep:
            return step(s)
        if not s.reg('rcx'):
            return
        step(s)
        s.g['rcx'] = hexw(s.reg('rcx') - 1, 64)
        if not (op in ('cmps', 'scas') and s.g['zf'] != ('1' if rep == 'repe' else '0')):
            s.next = int(s.f['rip'], 16)
    return f


# ── packed forms ────────────────────────────────────────────────────────────────────────────────────────────────────────
def sat(lo, hi, f, signed=True):
    return lambda x, y, w: max(lo(w), min(hi(w), f(sgn(x, w), sgn(y, w)) if signed else f(x, y)))


_s, _u = (lambda w: -(1 << (w - 1)), lambda w: (1 << (w - 1)) - 1), (lambda w: 0, lambda w: (1 << w) - 1)
LANE = {'add': lambda x, y, w: x + y, 'sub': lambda x, y, w: x - y, 'adds': sat(*_s, lambda x, y: x + y), 'subs': sat(*_s, lambda x, y: x - y),
        'addus': sat(*_u, lambda x, y: x + y, False), 'subus': sat(*_u, lambda x, y: x - y, False), 'cmpeq': lambda x, y, w: -(x == y),
        'cmpgt': lambda x, y, w: -(sgn(x, w) > sgn(y, w)), 'mull': lambda x, y, w: sgn(x, w) * sgn(y, w), 'mulh': lambda x, y, w: sgn(x, w) * sgn(y, w) >> w}
BITS = {'and': lambda x, y: x & y, 'andn': lambda x, y: ~x & y, 'or': lambda x, y: x | y, 'xor': lambda x, y: x ^ y}


def packed(mn):
    """A two-source packed form: (a, b, bits) -> value; None when `mn` is not one."""
    m = re.fullmatch(r'p(adds|addus|subs|subus|add|sub|cmpeq|cmpgt|mull|mulh)([bwdq])', mn)
    if m:
        w = {'b': 8, 'w': 16, 'd': 32, 'q': 64}[m[2]]
        return lambda a, b, n: join([LANE[m[1]](x, y, w) for x, y in zip(lanes(a, w, n), lanes(b, w, n))], w)
    m = re.fullmatch(r'p?(andn|and|or|xor)(ps|pd)?', mn)
    if m and (mn[0] == 'p') != bool(m[2]):
        return lambda a, b, n: BITS[m[1]](a, b) & ((1 << n) - 1)
    m = re.fullmatch(r'p?unpck([lh])(bw|wd|dq|qdq|ps|pd)', mn)
    if m:
        w = {'bw': 8, 'wd': 16, 'dq': 32, 'qdq': 64, 'ps': 32, 'pd': 64}[m[2]]
        half = lambda v, n: lanes(v, w, n)[:n // w // 2] if m[1] == 'l' else lanes(v, w, n)[n // w // 2:]
        return lambda a, b, n: join([z for xy in zip(half(a, n), half(b, n)) for z in xy], w)
    m = re.fullmatch(r'pack(ss|us)(wb|dw)', mn)
    if m:
        w = 16 if m[2] == 'wb' else 32
        lo, hi = _s if m[1] == 'ss' else _u
        return lambda a, b, n: join([max(lo(w // 2), min(hi(w // 2), sgn(x, w))) for x in lanes(a, w, n) + lanes(b, w, n)], w // 2)
    if mn == 'pmaddwd':
        def f(a, b, n):
            x, y = ([sgn(z, 16) for z in lanes(v, 16, n)] for v in (a, b))
            return join([x[i] * y[i] + x[i + 1] * y[i + 1] for i in range(0, n // 16, 2)], 32)
        return f
    return None


def pshift(mn):
    m = re.fullmatch(r'ps(ll|rl|ra)([wdq])', mn)
    if not m:
        return None
    w = {'w': 16, 'd': 32, 'q': 64}[m[2]]
    one_lane = {'ll': lambda x, c: x << c if c < w else 0, 'rl': lambda x, c: x >> c if c < w else 0, 'ra': lambda x, c: sgn(x, w) >> min(c, w - 1)}[m[1]]
    return lambda a, c, n: join([one_lane(x, c) for x in lanes(a, w, n)], w)


ALIGNED = ('movdqa', 'movaps', 'movapd')
PLAIN = ALIGNED + ('movdqu', 'movups', 'movupd', 'movddup')


def vector(mn, o):
    """A form with an xmm, ymm or mm operand as a function of the state; `o` in Intel order. None when it is not computed here."""
    vex, base = mn[0] == 'v', mn[1:] if mn[0] == 'v' else mn
    mm = any(q[0] == 'mm' for q in o)
    n = 256 if any(q[0] == 'y' for q in o) else 64 if mm else 128
    d = o[0]

    def src(s, q, w, strict=True):
        if q[0] == 'm' and strict and not vex and w == 128 and s.ea(q) % 16:
            raise Stop
        return s.get(q, w)

    def put(s, v, w=n):
        s.vput(d, n, v & ((1 << w) - 1)) if vex and d[0] in 'xy' else s.put(d, w, v)

    def touch(f):
        def g(s):
            f(s)
            if mm:
                s.g['fptag'], s.g['fptop'] = '0000', '0'
        return g
    two = packed(base)
    if vex and not two and base not in PLAIN:
        return None  # three operands, or a destination cleared above the vector: not computed here
    if two:
        return touch(lambda s: put(s, two(src(s, o[-2] if vex else d, n), src(s, o[-1], n), n)))
    sh = pshift(base)
    if sh:
        return touch(lambda s: put(s, sh(s.get(d, n), o[1][1] if o[1][0] == 'i' else src(s, o[1], n) & M64, n)))
    if base in ('pslldq', 'psrldq'):
        return lambda s: put(s, s.get(d, 128) << 8 * min(o[1][1], 16) if base == 'pslldq' else s.get(d, 128) >> 8 * min(o[1][1], 16))
    if base in ('movdqa', 'movdqu', 'movaps', 'movups', 'movapd', 'movupd'):
        def f(s):
            q = next((q for q in o if q[0] == 'm'), None)
            if q and base in ALIGNED and s.ea(q) % (n // 8):
                raise Stop
            put(s, s.get(o[1], n))
        return f
    if base in ('movd', 'movq'):
        w = 32 if base == 'movd' else 64

        def f(s):
            v = s.get(o[1], w)
            if d[0] == 'x':
                s.put(d, 128, v)
            elif d[0] == 'mm':
                s.put(d, 64, v)
            else:
                s.put(d, w, v)
        return touch(f)
    if base in ('movss', 'movsd'):
        w = 32 if base == 'movss' else 64
        return lambda s: s.put(d, 128 if d[0] == 'x' and o[1][0] == 'm' else w, s.get(o[1], w))
    if base in ('movlps', 'movlpd', 'movhps', 'movhpd', 'movhlps', 'movlhps'):
        def f(s):
            hi = base in ('movhps', 'movhpd', 'movlhps')
            if d[0] == 'm':
                return s.put(d, 64, s.get(o[1], 128) >> (64 if hi else 0))
            v = s.get(o[1], 64) if o[1][0] == 'm' else s.get(o[1], 128) >> (64 if base == 'movhlps' else 0) & M64
            s.put(d, 128, v << 64 | s.get(d, 64) if hi else s.get(d, 128) >> 64 << 64 | v)
        return f
    if base == 'movddup':
        return lambda s: put(s, join([x for x in lanes(s.get(o[1], 64 if n == 128 else 256), 64, n)[:: 2] for _ in 'ab'], 64))
    if base == 'pmovmskb':
        return lambda s: s.put(d, 32, sum((x >> 7) << i for i, x in enumerate(lanes(s.get(o[1], 128), 8, 128))))
    if base in ('pshufd', 'pshuflw', 'pshufhw'):
        def f(s):
            v, i = src(s, o[1], 128), [o[2][1] >> 2 * k & 3 for k in range(4)]
            if base == 'pshufd':
                return put(s, join([lanes(v, 32, 128)[k] for k in i], 32))
            x = lanes(v, 16, 128)
            put(s, join([x[k] for k in i] + x[4:] if base == 'pshuflw' else x[:4] + [x[4 + k] for k in i], 16))
        return f
    if base in ('shufps', 'shufpd'):
        def f(s):
            w = 32 if base == 'shufps' else 64
            a, b, i = lanes(s.get(d, 128), w, 128), lanes(src(s, o[1], 128), w, 128), o[2][1]
            put(s, join([a[i & 3], a[i >> 2 & 3], b[i >> 4 & 3], b[i >> 6 & 3]] if w == 32 else [a[i & 1], b[i >> 1 & 1]], w))
        return f
    return None


CC = 'o|no|b|ae|e|ne|be|a|s|ns|p|np|l|ge|le|g'


def read(asm):
    """The instruction as a function that runs it on a State; None when it is not computed here."""
    pre, t = [], asm.split(None, 1)
    while t and t[0] in ('lock', 'rep', 'repe', 'repne', 'addr32'):
        pre.append(t[0])
        t = t[1].split(None, 1) if len(t) > 1 else []
    if not t:
        return None
    mn, rest = t[0], t[1] if len(t) > 1 else ''
    m = re.fullmatch(r'(movs|stos|lods|cmps|scas)([bwlq])', mn)
    if m and not rest:
        if pre not in ([], ['rep'], ['repe'], ['repne']):
            return None
        return string(m[1], WID[m[2]], pre[0] if pre else '')
    if not rest:
        return NONE.get(mn) if not pre or (pre, mn) == (['rep'], 'retq') else None
    star = rest[0] == '*'
    try:
        o = [operand(x) for x in re.split(r',\s*(?![^(]*\))', rest.lstrip('*'))][::-1]
    except (KeyError, ValueError):
        return None
    if mn[:4] == 'pref':
        return lambda s: None
    if mn in ('jmp', 'call', 'callq') and star or o[0][0] == 'j':
        a32 = 'addr32' in pre

        def f(s):
            to = s.get(o[0], 64) if star else int(s.f['rip'], 16) + a32 + o[0][1]  # `.` is where the opcode stands, after a prefix
            if mn.startswith('call'):
                s.canon(to & M64)
                s.push(64, s.next)
            elif mn.startswith('loop'):
                w = 32 if a32 else 64
                s.put(('r', 'rcx', w, 0), w, s.reg('rcx') - 1)
                if not s.reg('rcx') or mn[4:] and (s.g['zf'] == '1') != (mn == 'loope'):
                    return
            elif mn in ('jrcxz', 'jecxz'):
                if s.reg('rcx') & (0xffffffff if mn == 'jecxz' else M64):
                    return
            elif mn != 'jmp' and not s.cc(mn[1:]):
                return
            s.jump(to)
        return f if mn in ('jmp', 'call', 'callq', 'loop', 'loope', 'loopne', 'jrcxz', 'jecxz') or re.fullmatch(f'j({CC})', mn) else None
    if any(q[0] in ('x', 'y', 'mm') for q in o):
        return vector(mn, o) if not pre else None
    if mn == 'cmpxchg8b':
        return lambda s: cmpxchg8b(s, o, 64)
    m = re.fullmatch(f'set({CC})', mn)
    if m:
        return lambda s: s.put(o[0], 8, int(s.cc(m[1])))
    m = re.fullmatch(f'cmov({CC})([wlq]?)', mn)
    if m:
        def f(s):
            v = s.get(o[1], o[0][2])
            s.put(o[0], o[0][2], v if s.cc(m[1]) else s.get(o[0], o[0][2]))
        return f
    m = re.fullmatch(r'mov([zs])([bwl])([wlq])', mn)
    if m:
        a, b = WID[m[2]], WID[m[3]]
        return lambda s: s.put(o[0], b, sgn(s.get(o[1], a), a) if m[1] == 's' else s.get(o[1], a))
    base, w = (mn, next((q[2] for q in o if q[0] == 'r'), 64)) if mn in GPR else (mn[:-1], WID.get(mn[-1]))
    if base not in GPR or not w:
        return None
    if 'lock' in pre and (base not in LOCKED or o[0][0] != 'm'):
        return stop
    return lambda s: GPR[base](s, o, w)


def records(path, names, part=0, parts=1):
    """The named vectors' cases, one at a time: (case, length, PRE, POST, UNDEF); every `parts`-th vector of the file, from `part`."""
    cur, last, k, mine = None, None, -1, False
    for l in open(path, encoding="utf-8"):
        h = l[:5]
        if h == 'CASE ':
            if cur:
                yield cur
            t = dict(x.split('=', 1) for x in l.split()[1:])
            v = t['id'].split('/')[0]
            if v != last:
                last, k = v, k + 1
                mine = v in names and k % parts == part
            cur = [t['id'], int(t['len']), None, None, ()] if mine else None
        elif cur:
            if h == 'UNDEF':
                cur[4] = [x for x in l[5:].strip().split(',') if x and x != '-']
            elif h in ('PRE r', 'POST '):
                cur[2 if h[1] == 'R' else 3] = dict(x.split('=', 1) for x in l.split()[1:])
    if cur:
        yield cur


def judge(lean, oracle, ops):
    """Both record streams, in the same order. (findings, counts)"""
    known, bad, n, seen = rules(), [], collections.Counter(), set()
    for a, b in itertools.zip_longest(lean, oracle):
        if not a or not b or a[0] != b[0] or not a[2] or not a[3] or not b[3]:
            bad.append(f'{(a or b)[0]}: a record is missing, cut or out of its place; nothing after it was asked')
            break
        (i, length, pre, post, und), o = a, (None, None, b[3])
        v = i.split('/')[0]
        seen.add(v)
        s, halts = State(pre, length), False
        try:
            ops[v](s)
            want = s.done()
        except Unseen:
            n['unseen'] += 1
            n[v, 'unseen'] += 1
            continue
        except Stop:
            halts = True
        real = post['refused'] == '1', o[2]['refused'] == '1'
        wrong = {k: w for k, w in known[v](Pre(pre), length).items() if w != SAME} if v in known else {}
        if real != (halts, halts) and 'refused' not in wrong:
            bad.append(f'{i}: the model {"stops" if real[0] else "runs"}, x86isa {"stops" if real[1] else "runs"}; computed: it {"stops" if halts else "runs"}')
            continue
        n['stops' if halts else 'cases'] += 1
        n[v, 'stops' if halts else 'cases'] += 1
        if halts:
            continue
        if set(und) != s.undef:
            bad.append(f'{i}: undefined for the model {sorted(und)}; computed {sorted(s.undef)}')
        drawn = {u.split('.lo')[0]: int(u.split('.lo')[1]) // 4 for u in s.undef if '.lo' in u}  # a register's low digits that are drawn
        for f, x in post.items():
            if f in s.undef:
                n['undefined'] += 1
                continue
            n['fields'] += 1
            y, z = wrong[f][1] if f in wrong else want[f], o[2][f]
            if f in drawn:  # what lies above them is computed
                n['drawn'] += 1
                k = len(x) - drawn[f]
                n['written'] += want[f][:k] != pre[f][:k]
                if (x[:k], z[:k]) != (want[f][:k], y[:k]):
                    bad.append(f'{i} {f}: model {x}, x86isa {z}; computed {want[f][:k]} above the drawn digits')
                continue
            n['written'] += want[f] != pre[f]
            if (x, z) != (want[f], y):
                bad.append(f'{i} {f}: model {x}, x86isa {o[2][f]}; computed {want[f]}' + (f' and {y} for x86isa' if y != want[f] else ''))
    n['vectors'] = len(seen)
    return bad, n


def part(job):
    """One of the independent parts, in a process of its own."""
    files, k, parts = job
    ops = forms(files[2])[1]
    return judge(records(files[0], ops, k, parts), records(files[1], ops, k, parts), ops)


def forms(path):
    asm = {v: s.strip() for v, _, s in (l.partition(':') for l in open(path, encoding="utf-8")) if s.strip()}
    return asm, {v: f for v, f in ((v, read(s)) for v, s in asm.items()) if f}


def selftest():
    import copy
    pre = {**{r: hexw(0x1337 * (i + 1), 64) for i, r in enumerate(['r' + x for x in NAMES] + [f'r{i}' for i in range(8, 16)])}, **{k: '0' for k in FLAGS},
           'df': '0', 'if': '1', 'iopl': '0', 'nt': '0', 'id': '0', 'rip': hexw(0x400000, 64), 'refused': '0', 'mem@0000000000001fe0': '00' * 64}
    ok = []

    def say(name, good, what):
        ok.append(good)
        print(f"  {'ok ' if good else 'RED'} {name}: {what}")

    f = read('andq %rcx, %rax')
    s = State(pre, 3)
    f(s)
    post = dict(s.done())
    for name, change, want in (('control', lambda a, b: None, None), ('the model wrong where it writes', lambda a, b: a[3].update(rax='0' * 16), 'rax'),
                               ('x86isa wrong where it writes', lambda a, b: b[3].update(zf='1'), 'zf'),
                               ('both move a register that nothing writes', lambda a, b: [x[3].update(r9='0' * 16) for x in (a, b)], 'r9'),
                               ('both leave RIP', lambda a, b: [x[3].update(rip=pre['rip']) for x in (a, b)], 'rip'),
                               ('a flag called undefined that is not', lambda a, b: a[4].append('zf'), 'undefined for the model'),
                               ('an undefined flag not called so', lambda a, b: a[4].clear(), 'undefined for the model'),
                               ('both stop', lambda a, b: [x[3].update(refused='1') for x in (a, b)], 'the model stops'),
                               ('another case in its place', lambda a, b: b.__setitem__(0, 'v/1'), 'out of its place')):
        a, b = ['v/0', 3, dict(pre), dict(post), ['af']], ['v/0', 3, None, dict(post), []]
        change(a, b)
        bad, n = judge(iter([a]), iter([b]), {'v': f})
        say(name, not bad and n['v', 'cases'] == n['cases'] == 1 if want is None else len(bad) == 1 and want in bad[0], bad[0][:100] if bad else 'no finding')
    f = read('shldw $0x14, %cx, %ax')
    s = State(pre, 5)
    f(s)
    post, und = dict(s.done()), sorted(s.undef)
    for name, change, want in (('a drawn low part, drawn otherwise by the two', lambda a, b: b[3].update(rax=b[3]['rax'][:12] + 'beef'), None),
                               ('the model wrong above a drawn low part', lambda a, b: a[3].update(rax='0000000000010000'), 'above the drawn digits'),
                               ('x86isa wrong above a drawn low part', lambda a, b: b[3].update(rax='0000000000010000'), 'above the drawn digits'),
                               ('the whole register called undefined', lambda a, b: a.__setitem__(4, [u.replace('.lo16', '') for u in und]), 'undefined for the model')):
        a, b = ['v/0', 5, dict(pre), dict(post), list(und)], ['v/0', 5, None, dict(post), []]
        change(a, b)
        bad, _ = judge(iter([a]), iter([b]), {'v': f})
        say(name, not bad if want is None else len(bad) == 1 and want in bad[0], bad[0][:100] if bad else 'no finding')
    halt = read('shldw $0x14, %cx, (%rbx)')
    a, b = (['v/0', 5, {**pre, 'rbx': hexw(0x1fe0, 64)}, dict(pre), []] for _ in 'ab')
    bad, _ = judge(iter([a]), iter([b]), {'v': halt})
    say('an undefined result in memory stops', len(bad) == 1 and 'computed: it stops' in bad[0], bad[:1])
    _, n = judge(*(iter([['v/0', 5, {**pre, 'rbx': hexw(0x1fe0, 64)}, {**pre, 'refused': '1'}, []]]) for _ in 'ab'), {'v': halt})
    far = judge(*(iter([['v/0', 3, {**pre, 'rbx': hexw(0x900000, 64)}, dict(pre), []]]) for _ in 'ab'), {'v': read('movq (%rbx), %rax')})[1]
    say('a case that stops and one that is not computed are counted as that, by vector', [{k: c for k, c in x.items() if isinstance(k, tuple)} for x in (n, far)] == [{('v', 'stops'): 1}, {('v', 'unseen'): 1}], 'one each')
    halt = read('lock movq %rax, (%rbx)')
    a, b = (['v/0', 4, dict(pre), dict(pre), []] for _ in 'ab')
    bad, _ = judge(iter([a]), iter([b]), {'v': halt})
    say('both run what must stop', len(bad) == 1 and 'computed: it stops' in bad[0], bad[:1])
    at = {'rbx': hexw(0x1fe0, 64), 'mem@0000000000001fe0': '01' + '00' * 63}
    for t, want in (('xaddq %rbx, (%rbx)', '%02x%02x' % (0xe1, 0x1f)), ('xchgq (%rbx), %rbx', 'e01f'), ('xchgq %rbx, (%rbx)', 'e01f')):
        s = State({**pre, **at}, 4)
        read(t)(s)
        g = s.done()
        say(f'{t} stores where it loaded', (g['rbx'], g['mem@0000000000001fe0'][:4]) == (hexw(1, 64), want), g['mem@0000000000001fe0'][:16])
    # XADD of one register keeps the sum. CMPXCHG, unequal: RAX is loaded and the old value goes back to the OLD address, not to the one loaded (0x2000, in the window)
    for t, regs, m, want in (('xaddq %rbx, %rbx', {'rbx': hexw(5, 64)}, '00' * 64, ('rbx', 10)),
                             ('cmpxchgq %rcx, (%rax)', {'rax': hexw(0x1fe0, 64)}, '0020' + '00' * 62, ('rax', 0x2000))):
        s = State({**pre, **regs, 'mem@0000000000001fe0': m}, 4)
        read(t)(s)
        g = s.done()
        say(f'{t}: the register is loaded, the memory stands', (int(g[want[0]], 16), g['mem@0000000000001fe0']) == (want[1], m), g[want[0]])
    # D795: a segment's base is part of the address of a load and a store, each segment its own, and no part of what LEA writes
    m = {'mem@0000000000001fe0': ''.join('%02x' % i for i in range(64)), 'rax': hexw(7, 64), 'rbx': hexw(0x2000, 64)}
    for t, k, want in (('movq %fs:0x28, %rax', 'rax', '2726252423222120'), ('movq %gs:0x28, %rax', 'rax', '3736353433323130'), ('leaq %fs:0x28, %rax', 'rax', hexw(0x28, 64)),
                       ('leaq %gs:-8(%rax), %rax', 'rax', hexw(M64, 64)), ('movq %rax, %fs:0x28', 'mem@0000000000001fe0', '07' + '00' * 7),
                       ('movq %fs:0x0, %rax', 'rax', '3736353433323130'), ('movq %fs:(%rbx), %rax', 'rax', '3736353433323130')):
        s = State({**pre, **m}, 9)
        read(t)(s)
        g = s.done()[k]
        say(f'{t} with a base for each segment', (g[64:80] if k[0] == 'm' else g) == want, want)
    none = [t for t in ('cpuid', 'rdtsc', 'popfq', 'ud1l %eax, %ecx', 'vpermq $1, %ymm0, %ymm1', 'addsd %xmm1, %xmm0', 'lock paddb %xmm1, %xmm0', 'paddz %xmm1, %xmm0',
                        'addz %rcx, %rax', 'addq %rzx, %rax', 'vmovd %ecx, %xmm0', 'vmovlps (%rbx), %xmm1, %xmm0', 'vpsllw %xmm1, %xmm2, %xmm0', 'addr32 movsb') if read(t)]
    say('forms that are not computed are not read', not none, none or '14 of 14 give nothing')
    f, s = read('incq %rax'), State(pre, 3)
    f(s)
    say('the command itself, over a run of one case: its list, and none with a finding', whole_run(__file__, 'v', 'incq %rax', 3, pre, s.done(), '--parts', '1'), 'rc 0 and 1')
    print(f'check_int_cases selftest: {sum(ok)} of {len(ok)} arms as wanted')
    return 0 if all(ok) else 1


def main():
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs=3, metavar='LEAN ORACLE ASM')
    ap.add_argument('--by-vector', metavar='FILE', help='with no finding, write what was computed for each vector (D695)')
    ap.add_argument('--parts', type=int, default=4, help='processes, each over its own vectors (default 4)')
    a = ap.parse_args()
    try:
        asm, ops = forms(a.files[2])
        with multiprocessing.Pool(a.parts) as pool:
            got = pool.map(part, [(a.files, k, a.parts) for k in range(a.parts)])
        bad, n = [b for g, _ in got for b in g], sum((c for _, c in got), collections.Counter())
        if not n['vectors']:
            raise ValueError('no record of a vector that is computed here')
    except (OSError, ValueError, KeyError) as e:
        print(f'REFUSED, nothing was judged: {e!r}')
        return 2
    print(f"integer cases: {n['fields']} fields computed over {n['cases']} cases of {n['vectors']} vectors, {n['written']} of them moved by the "
          f"instruction; {n['stops']} more cases stop; {n['undefined']} undefined fields and {n['drawn']} drawn low parts, the same as the model's; findings {len(bad)}")
    print(f"NOT COMPUTED: {n['unseen']} cases that turn on a byte outside the records; vectors of other forms: {len(asm) - len(ops)}")
    print('\n'.join('  ' + b for b in bad[:60]))
    if a.by_vector and not bad:
        by_vector(a.by_vector, collections.Counter({k: c for k, c in n.items() if isinstance(k, tuple)}))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
