#!/usr/bin/env python3
"""check_sse_arith.py -- the SSE floating-point cases of a differential run, values and exception flags computed a third time (row 424).

Every scalar and packed add, sub, mul, div, sqrt, min, max, cmp, (u)comis and conversion of the run's vectors is computed here in exact
integers from the pre-state, rounded once by MXCSR.RC, with the six sticky flags; the operands come from the vector's own assembly text.
The model's record must read what is computed. x86isa's must too, but where `check_declared_values.py` computes that it is wrong.

    x86lean-diff emit-asm run/all.s all
    check_sse_arith.py run/lean.txt run/oracle.txt run/all.s
    check_sse_arith.py --selftest        (no run is needed: the rows of hwprobe/mk_rows.py, which processors of two vendors have read)

rc 0 every value as computed; 1 a finding; 2 nothing was judged. A case that stops is computed too (D702): a 16-byte operand in memory at an
address that is no multiple of 16 (SDM Vol. 1, 11.4.1: #GP), or an exception whose mask in MXCSR is clear (D730; 11.5.2: #XM), and nothing else here. NOT ASKED: a field that these instructions do not write;
of a case that stops, anything but that both sides refuse; a case under DAZ or FTZ, which is refused by name, unless the address of its 16-byte operand stops it before MXCSR is asked;
the VEX and EVEX forms, which are not in a differential's floating-point part.
"""
import argparse, collections, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_declared_values import Fp, INDEF, MX, Pre, SAME, by_vector, hexw, whole_run, join, lanes, records, rules, sgn  # noqa: E402

IE, DE, ZE, OE, UE, PE = (1 << i for i in range(6))
TINY = 1 << 6           # no bit of MXCSR: a tiny result that is exact, which raises UE when UM is clear and nothing when it is set (SDM Vol. 1, 4.9.1.5)
XM = '#XM'              # beside the fields of an instruction: does a flag that it raises have its mask clear?
SIZE = {'s': 32, 'd': 64}


def fit(sign, num, exp, sticky, w, rc):
    """(bits, flags) of (num + a part under 1 if sticky) * 2**exp. Tininess is found AFTER rounding, as x86 does: with the format's
    precision and no lower bound on the exponent (SDM Vol. 1, 4.9.1.5)."""
    m = 23 if w == 32 else 52
    bias = (1 << (w - 2 - m)) - 1

    def cut(q):
        """num * 2**exp in units of 2**q, rounded: (units, inexact)"""
        d = q - exp
        if d <= 0:
            assert not sticky
            return num << -d, False
        keep, half = num >> d, num >> (d - 1) & 1
        rest = bool(num & ((1 << (d - 1)) - 1)) or sticky
        up = half and (rest or keep & 1) if rc == 0 else (half or rest) if rc == 1 and sign or rc == 2 and not sign else 0
        return keep + bool(up), bool(half or rest)

    if num == 0 and not sticky:
        return sign << (w - 1), 0
    free = num.bit_length() + exp - (m + 1)
    low = 1 - bias - m
    k, _ = cut(free)
    tiny = k.bit_length() + free <= low + m
    q = max(free, low)
    k, inexact = cut(q)
    if k >> (m + 1):
        k, q = k >> 1, q + 1
    e = q + bias + m if k >> m else 0
    fl = PE * inexact | (UE if inexact else TINY) * tiny
    if e > 2 * bias:
        away = rc == 0 or rc == 1 and sign or rc == 2 and not sign
        e, k, fl = 2 * bias + (1 if away else 0), 0 if away else (1 << m) - 1, OE | PE
    return sign << (w - 1) | e << m | k & ((1 << m) - 1), fl


def nans(a, b):
    """The NaN result of a two-operand instruction, the first operand's if it is one; None when neither is."""
    if a.nan or b.nan:
        return (a if a.nan else b).quiet, IE * (a.snan or b.snan)


def denormal(*xs):
    return DE * any(x.exp_field == 0 and x.frac != 0 for x in xs)


def add(a, b, w, rc, flip=0):
    if nans(a, b):
        return nans(a, b)
    sb = b.sign ^ flip
    if a.inf and b.inf and a.sign != sb:
        return INDEF[w][0], IE
    fl = denormal(a, b)
    if a.inf or b.inf:
        return (a.v if a.inf else b.v ^ flip << (w - 1)), fl
    e = min(a.exp, b.exp)
    n = (-1) ** a.sign * (a.num << a.exp - e) + (-1) ** sb * (b.num << b.exp - e)
    if n == 0:
        s = a.sign if a.sign == sb else rc == 1
        return int(s) << (w - 1), fl
    v, g = fit(int(n < 0), abs(n), e, False, w, rc)
    return v, fl | g


def mul(a, b, w, rc):
    if nans(a, b):
        return nans(a, b)
    if a.inf and b.zero or a.zero and b.inf:
        return INDEF[w][0], IE
    s, fl = a.sign ^ b.sign, denormal(a, b)
    if a.inf or b.inf:
        return s << (w - 1) | INF[w], fl
    v, g = fit(s, a.num * b.num, a.exp + b.exp, False, w, rc)
    return v, fl | g


def div(a, b, w, rc):
    if nans(a, b):
        return nans(a, b)
    if a.zero and b.zero or a.inf and b.inf:
        return INDEF[w][0], IE
    s, fl = a.sign ^ b.sign, denormal(a, b)
    if b.zero and not a.inf:
        return s << (w - 1) | INF[w], ZE
    if a.inf:
        return s << (w - 1) | INF[w], fl
    if b.inf:
        return s << (w - 1), fl
    up = 120
    q, r = divmod(a.num << up, b.num)
    v, g = fit(s, q, a.exp - b.exp - up, r != 0, w, rc)
    return v, fl | g


def sqrt(_, a, w, rc):
    import math
    if a.nan:
        return a.quiet, IE * a.snan
    if a.sign and not a.zero:
        return INDEF[w][0], IE
    if a.zero or a.inf:
        return a.v, 0
    up = 120 + a.exp % 2
    q = math.isqrt(a.num << up)
    v, g = fit(0, q, (a.exp - up) // 2, q * q != a.num << up, w, rc)
    return v, denormal(a) | g


INF = {32: 0x7f800000, 64: 0x7ff << 52}


def order(a, b):
    """-1, 0 or 1 of two numbers, neither a NaN; an infinity is larger than any finite value."""
    key = lambda x: (-1) ** x.sign * (x.v & ~(1 << (x.w - 1)))
    p, q = key(a), key(b)
    return (p > q) - (p < q)


def minmax(want):
    def f(a, b, w, rc):
        if a.nan or b.nan:
            return b.v, IE
        return (a.v if order(a, b) == want else b.v), denormal(a, b)
    return f


def cmp(pred):
    neg = pred.startswith('n')
    base = pred[1:] if neg else pred

    def f(a, b, w, rc):
        un = a.nan or b.nan
        t = un if base == 'unord' else not un if base == 'ord' else not un and {'eq': order(a, b) == 0, 'lt': order(a, b) < 0, 'le': order(a, b) <= 0}[base]
        fl = IE * bool(un if base in ('lt', 'le') else a.snan or b.snan) if un else denormal(a, b)
        return ((1 << w) - 1) * (t != neg), fl
    return f


def widen(a, rc):
    if a.nan:
        return a.sign << 63 | INF[64] | a.frac << 29 | 1 << 51, IE * a.snan
    return (a.sign << 63 | INF[64], 0) if a.inf else (fit(a.sign, a.num, a.exp, False, 64, rc)[0], denormal(a))


def narrow(a, rc):
    if a.nan:
        return a.sign << 31 | INF[32] | a.frac >> 29 | 1 << 22, IE * a.snan
    if a.inf:
        return a.sign << 31 | INF[32], 0
    v, g = fit(a.sign, a.num, a.exp, False, 32, rc)
    return v, denormal(a) | g


def toint(a, n, rc):
    bad = 1 << (n - 1), IE
    if a.nan or a.inf:
        return bad
    k, rest = (a.num << a.exp, 0) if a.exp >= 0 else divmod(a.num, 1 << -a.exp)
    if rest:
        two = 2 * rest - (1 << -a.exp)
        k += rc == 0 and (two > 0 or two == 0 and k & 1) or rc == 1 and a.sign or rc == 2 and not a.sign
    k = -k if a.sign else k
    return (k & ((1 << n) - 1), PE * bool(rest)) if -(1 << (n - 1)) <= k < 1 << (n - 1) else bad


REG = {'eax': 'rax', 'ecx': 'rcx', 'edx': 'rdx', 'ebx': 'rbx', 'esi': 'rsi', 'edi': 'rdi', 'ebp': 'rbp', 'esp': 'rsp'}
TWO = {'add': add, 'sub': lambda a, b, w, rc: add(a, b, w, rc, 1), 'mul': mul, 'div': div, 'sqrt': sqrt, 'min': minmax(-1), 'max': minmax(1)}
SHAPE = re.compile(r'(add|sub|mul|div|sqrt|min|max|cmp(?=eq|lt|le|unord|neq|nlt|nle|ord))(eq|lt|le|unord|neq|nlt|nle|ord)?([sp])([sd])$')


def read(asm):
    """The instruction as a function of a pre-state, {field: value}; None when it is not one of these."""
    t = re.match(r'(\w+)\s+(.*)$', asm)
    if not t:
        return None
    mn, ops = t[1], [x.strip() for x in re.split(r',\s*(?![^(]*\))', t[2])]
    m, c = SHAPE.match(mn), re.match(r'cvt(t?)(ss|sd|si|ps|pd)2(ss|sd|si|ps|pd)([lq]?)$', mn)
    u = re.match(r'(u?)comis([sd])$', mn)
    if not (m or c or u) or len(ops) != 2:
        return None
    src, dst = ops
    at = re.match(r'(-?0x[0-9a-f]+|-?\d+)?\(%(\w+)\)$', src)

    def val(p, n):
        """The source operand's low n bits."""
        if src.startswith('%xmm'):
            return p.r(src[1:]) & ((1 << n) - 1)
        if src.startswith('%'):
            return p.r(gpr(src)) & ((1 << n) - 1)
        v = at and p.load(ea(p), n // 8)
        if v is None:
            raise ValueError(f'{asm}: its source is not read here')
        return v

    def ea(p):
        return p.r(at[2]) + int(at[1] or '0', 0)

    def stops(p):
        """An operand of 16 bytes in memory must stand at a multiple of 16; a shorter one may stand anywhere. And an exception that is not masked stops the step."""
        return bool(at and (m and m[3] == 'p' or c and c[2] == 'pd') and ea(p) % 16) or f(p)[XM]

    def out(p, lo, bits, fl):
        """xmm destination: `lo` in its low `bits`, the rest kept."""
        d = dst[1:]
        return {d: hexw(p.r(d) >> bits << bits | lo, 128), **sticky(p, fl)}

    if u:
        w = SIZE[u[2]]

        def f(p):
            rounding(p)         # for its refusal of DAZ and FTZ alone: a compare rounds nothing
            a, b = Fp(p.r(dst[1:]) & ((1 << w) - 1), w), Fp(val(p, w), w)
            un = a.nan or b.nan
            o = None if un else order(a, b)
            bad = a.snan or b.snan if u[1] else un
            return {'zf': str(int(un or o == 0)), 'pf': str(int(un)), 'cf': str(int(un or o < 0)), 'of': '0', 'sf': '0', 'af': '0',
                    **sticky(p, IE * bool(bad) if un else denormal(a, b))}
    elif m:
        w, op = SIZE[m[4]], TWO.get(m[1]) or cmp(m[2])

        def f(p):
            rc, n = rounding(p), w if m[3] == 's' else 128
            rs = [op(Fp(x, w), Fp(y, w), w, rc) for x, y in zip(lanes(p.r(dst[1:]), w, n), lanes(val(p, n), w, n))]
            return out(p, join([v for v, _ in rs], w), n, any_of(rs))
    elif c[3] == 'si':
        w, n, d = SIZE[c[2][1]], 64 if dst[1:].startswith('r') and not dst.endswith('d') else 32, gpr(dst)

        def f(p):
            rc = rounding(p)    # asked of a truncation too, for the same refusal
            v, fl = toint(Fp(val(p, w), w), n, 3 if c[1] else rc)
            return {d: hexw(v, 64), **sticky(p, fl)}
    elif c[2] == 'si':
        w, n = SIZE[c[3][1]], 64 if c[4] == 'q' else 32

        def f(p):
            k = sgn(val(p, n), n)
            v, fl = fit(int(k < 0), abs(k), 0, False, w, rounding(p))
            return out(p, v, w, fl)
    else:
        a, b, fn = SIZE[c[2][1]], SIZE[c[3][1]], widen if c[3][1] == 'd' else narrow

        def f(p):
            n = 1 if c[2][0] == 's' else 2
            rs = [fn(Fp(x, a), rounding(p)) for x in lanes(val(p, a * n), a, a * n)]
            return out(p, join([v for v, _ in rs], b), b if n == 1 else 128, any_of(rs))
    f.stops = stops
    return f


def gpr(x):
    x = x[1:]
    return REG.get(x) or (x[:-1] if re.match(r'r\d+d$', x) else x)


def rounding(p):
    """MXCSR.RC. DAZ and FTZ change values, and are not computed here; a clear mask changes none, for the step stops (`trap`)."""
    c = int(p.f['mxcsr.ctl'], 16)
    if c & 0x8040:
        raise ValueError(f'MXCSR control {c:04x}: DAZ or FTZ, which this does not compute')
    return c >> 13 & 3


def any_of(rs):
    fl = 0
    for _, g in rs:
        fl |= g
    return fl


def trap(p, fl):
    """#XM (SDM Vol. 1, 11.5.2 and 11.5.3): an exception raised while its mask, bit 7 to 12 of MXCSR, is clear. Then no result is written and the step stops."""
    return bool((fl & 0x3f | (UE if fl & TINY else 0)) & ~(int(p.f['mxcsr.ctl'], 16) >> 7))


def sticky(p, fl):
    return {XM: trap(p, fl), **{'mxcsr.' + n: str(int(p.f['mxcsr.' + n] == '1' or fl >> i & 1)) for i, n in enumerate(MX)}}


def judge(lean, oracle, ops):
    known, bad, n = rules(), [], dict(cases=0, values=0, refused=0, declared=0, per=collections.Counter())
    for i, (length, pre, post) in lean.items():
        v = i.split('/')[0]
        o = oracle.get(i)
        if o is None or not pre or not post or not o[2]:
            bad.append(f'{i}: a record is missing or cut')
            continue
        p = Pre(pre)
        halts, real = ops[v].stops(p), (post['refused'] == '1', o[2]['refused'] == '1')
        if real != (halts, halts):
            bad.append(f'{i}: the model {"stops" if real[0] else "runs"}, x86isa {"stops" if real[1] else "runs"}; computed: it {"stops" if halts else "runs"}')
            continue
        if halts:
            n['refused'] += 1
            n['per'][v, 'stops'] += 1
            continue
        n['cases'] += 1
        n['per'][v, 'cases'] += 1
        wrong = known[v](p, length) if v in known else {}
        for f, w in ops[v](p).items():
            if f == XM:
                continue
            n['values'] += 1
            y = wrong.get(f, SAME)
            y = w if y == SAME else y[1]
            n['declared'] += y != w
            if (post[f], o[2][f]) != (w, y):
                bad.append(f'{i} {f}: model {post[f]}, x86isa {o[2][f]}; computed {w}' + (f' and {y} for x86isa' if y != w else ''))
    return bad, n


def selftest():
    import copy
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'hwprobe'))
    import mk_rows as M
    M.build()
    M.build_packed()
    text = lambda fn: {'cvtsi2sd': 'cvtsi2sdl %edi, %xmm0', 'cvtsi2ss': 'cvtsi2ssl %edi, %xmm0', 'cvtsi2sdq': 'cvtsi2sdq %rdi, %xmm0',
                       'cvtsi2ssq': 'cvtsi2ssq %rdi, %xmm0', 'cvtss2sd': 'cvtss2sd %xmm0, %xmm1', 'cvtsd2ss': 'cvtsd2ss %xmm0, %xmm1',
                       'sqrtss': 'sqrtss %xmm0, %xmm1', 'sqrtsd': 'sqrtsd %xmm0, %xmm1'}.get(fn) or (
        f'{fn[:-1]} %xmm0, %rax' if fn.endswith('siq') else f'{fn} %xmm0, %eax' if fn.endswith('si') else f'{fn} %xmm1, %xmm0')
    EFL = (('cf', 0), ('pf', 2), ('af', 4), ('zf', 6), ('sf', 7), ('of', 11))

    def run(fn, mx, a, b, mask, flip=0):
        """(the result under `mask`, the flags) of one row, both operands in the registers that its bytes name"""
        asm = text(fn[2:])
        first = asm.split()[1].startswith(('%xmm0', '%edi', '%rdi'))  # the source is `a`, the destination holds `b`
        dst = asm.split()[-1][1:]
        f = {'xmm0': hexw(a, 128), 'xmm1': hexw(b, 128), 'rdi': hexw(a, 64), 'rax': '0' * 16, 'mxcsr.ctl': hexw(mx & 0xffc0, 16),
             **{'mxcsr.' + n: str(mx >> i & 1) for i, n in enumerate(MX)}}
        if first and dst == 'xmm0':
            f['xmm0'] = hexw(b, 128)
        o = read(asm)(Pre(f))
        v = sum(int(o[n]) << i for n, i in EFL) if 'comis' in fn else int(o[gpr('%' + dst)], 16)
        return v & mask, sum(int(o['mxcsr.' + n]) << i for i, n in enumerate(MX))

    rows = [(n, fn, mx, a, b, want & mask, mask, fl) for n, fn, mx, a, b, want, mask, fl in M.ROWS] + [
        (n, fn, mx, a, b, want, (1 << 128) - 1, fl) for n, fn, mx, a, b, want, fl in M.PROWS]
    off = [(n, got) for n, fn, mx, a, b, want, mask, fl in rows for got in [run(fn, mx, a, b, mask)] if got != (want, fl | mx & 63)]
    ok = [not off]
    print(f"  {'ok ' if not off else 'RED'} {len(rows) - len(off)} of {len(rows)} rows of the hardware referee, {len({r[1] for r in rows})} instructions: {off[:12] or 'the same'}")
    # the judge: a made case, then one change at a time
    p = {**{f'xmm{i}': hexw(0x3ff8000000000000 + i, 128) for i in range(16)}, 'mxcsr.ctl': '1f80', 'refused': '0', **{'mxcsr.' + n: '0' for n in MX}}
    asm = {'v': read('mulsd %xmm1, %xmm0')}
    post = {**p, **asm['v'](Pre(p))}
    for name, change, want in (('control', lambda l, o: None, 0), ('the model wrong', lambda l, o: l['v/0'][2].update(xmm0='0' * 32), 1),
                               ('x86isa wrong', lambda l, o: o['v/0'][2].update({'mxcsr.pe': '0'}), 1), ('both wrong alike',
                               lambda l, o: [x['v/0'][2].update({'mxcsr.ue': '1'}) for x in (l, o)], 1), ('no answer', lambda l, o: o.clear(), 1)):
        l, o = {'v/0': [4, dict(p), dict(post)]}, {'v/0': [4, None, dict(post)]}
        change(l, o)
        bad, n = judge(l, o, asm)
        ok.append(len(bad) == want and (name == 'no answer' or n['values'] == 7 and dict(n['per']) == {('v', 'cases'): 1}))
        print(f"  {'ok ' if ok[-1] else 'RED'} {name}: {bad[0][:120] if bad else 'no finding'}")
    # D702: a case that stops. The same bytes at 1000H and at 1008H, under an operand of 16 bytes and under one of 8.
    def stop(text, base, model, isa):
        q = {**p, 'rbx': hexw(base, 64), 'mem@0000000000001000': '00' * 64}
        f = read(text)
        end = lambda s: {**q, **f(Pre(q)), 'refused': str(int(s))}
        bad, n = judge({'v/0': [4, dict(q), end(model)]}, {'v/0': [4, None, end(isa)]}, {'v': f})
        return len(bad), dict(n['per'])
    ran, stopped = (0, {('v', 'cases'): 1}), (0, {('v', 'stops'): 1})
    for what, got, want in (
            ('a 16-byte operand at 1, 8 and 15 past a multiple of 16 stops, and is counted as one that stops', [stop(t, b, 1, 1) for t, b in (('addps (%rbx), %xmm0', 0x1008), ('cvtpd2ps (%rbx), %xmm0', 0x1008), ('addps -0x10(%rbx), %xmm0', 0x1018), ('addps (%rbx), %xmm0', 0x1001), ('addps (%rbx), %xmm0', 0x100f))], [stopped] * 5),
            ('the same at a multiple of 16 runs, by the address and not by the base', [stop('addps (%rbx), %xmm0', 0x1000, 0, 0), stop('addps 8(%rbx), %xmm0', 0x1008, 0, 0)], [ran] * 2),
            ('a shorter operand, and a register, run at any address', [stop(t, 0x1008, 0, 0) for t in ('addsd (%rbx), %xmm0', 'cvtps2pd (%rbx), %xmm0', 'addps %xmm1, %xmm0')], [ran] * 3),
            ('both refuse, and nothing says that it stops: a finding', [stop('addps (%rbx), %xmm0', 0x1000, 1, 1), stop('addsd (%rbx), %xmm0', 0x1008, 1, 1)], [(1, {})] * 2),
            ('one alone refuses, or both run where it stops: a finding', [stop('addps (%rbx), %xmm0', 0x1008, a, b) for a, b in ((0, 1), (1, 0), (0, 0))], [(1, {})] * 3)):
        ok.append(got == want)
        print(f"  {'ok ' if ok[-1] else 'RED'} {what}" + ('' if ok[-1] else f': {got}'))
    # D730: an exception whose mask is clear. One bit of MXCSR's masks at a time; the operands in XMM0 (the destination) and XMM1.
    def xm(text, ctl, x0, x1, model=1, isa=1):
        q = {**p, 'xmm0': hexw(x0, 128), 'xmm1': hexw(x1, 128), 'mxcsr.ctl': hexw(ctl, 16)}
        f = read(text)
        end = lambda s: {**q, **f(Pre(q)), 'refused': str(int(s))}
        bad, n = judge({'v/0': [4, dict(q), end(model)]}, {'v/0': [4, None, end(isa)]}, {'v': f})
        return len(bad), dict(n['per'])
    # one form of each branch of `read`, at a denormal source, which DAZ would make a zero
    FORMS = [f'{o} %xmm1, %xmm0' for o in ('addsd', 'comisd', 'ucomiss', 'cvtsd2ss', 'cvtps2pd')] + ['cvttsd2si %xmm1, %eax', 'cvtss2si %xmm1, %eax', 'cvtsi2sdl %eax, %xmm0']

    def asked(text, ctl, rax=1):
        """Does it stop? None if it is refused by name."""
        try:
            return read(text).stops(Pre({**p, 'rax': hexw(rax, 64), 'xmm0': hexw(0x3FF << 52, 128), 'xmm1': hexw(1, 128), 'mxcsr.ctl': hexw(ctl, 16)}))
        except ValueError as e:
            return None if 'DAZ or FTZ' in str(e) else str(e)
    flush = 0x1ec0, 0x0fc0, 0x9f80
    one, two, big, snan, qnan, den, least = 0x3FF << 52, 0x400 << 52, 0x7FE << 52, 0x7FF0000000000001, 0x7FF8 << 48, 1, 1 << 52
    third, half = 0x3FD5555555555555, 0x3FE << 52
    raise_ = {'IE': (0x80, 'addsd', one, snan), 'DE': (0x100, 'addsd', one, den), 'ZE': (0x200, 'divsd', one, 0), 'OE': (0x400, 'mulsd', big, two), 'UE': (0x800, 'mulsd', least, third),
              'PE': (0x1000, 'mulsd', third, third)}
    for what, got, want in (
            ('each of the six exceptions stops the step when its own mask is clear', [xm(f'{o} %xmm1, %xmm0', 0x1f80 & ~b, x, y) for b, o, x, y in raise_.values()], [stopped] * 6),
            ('IE, ZE and PE, which can be raised alone, run when every mask but their own is clear', [xm(f'{o} %xmm1, %xmm0', b, x, y, 0, 0) for k, (b, o, x, y) in raise_.items() if k in ('IE', 'ZE', 'PE')], [ran] * 3),
            ('with the invalid mask clear, a quiet NaN runs', [xm('addsd %xmm1, %xmm0', 0x1f00, one, qnan, 0, 0)], [ran]),
            ('an exact tiny product stops under a clear UM, and runs under a set one', [xm('mulsd %xmm1, %xmm0', 0x1780, least, half), xm('mulsd %xmm1, %xmm0', 0x1f80, least, half, 0, 0)], [stopped, ran]),
            ('one lane of a packed form is enough, and a lane above a scalar is not read', [xm(f'{o} %xmm1, %xmm0', 0x1f00, one | one << 64, one | snan << 64, k, k) for o, k in (('addpd', 1), ('addsd', 0))], [stopped, ran]),
            ('a compare and a conversion stop too', [xm(t, 0x1f00, one, snan) for t in ('comisd %xmm1, %xmm0', 'cvtsd2ss %xmm1, %xmm0', 'cvttsd2si %xmm1, %eax')], [stopped] * 3),
            ('under DAZ or FTZ no form that is reached is computed, a compare and a truncation among them', [asked(t, c) for c in flush for t in FORMS], [None] * 3 * len(FORMS)),
            ('under them too a 16-byte operand at no multiple of 16 stops, and at a multiple it is refused by name', [asked('addps (%rax), %xmm0', c, a) for c in flush for a in (8, 0x1000)], [True, None] * 3),
            ('both run where it stops, or one alone does: a finding', [xm('addsd %xmm1, %xmm0', 0x1f00, one, snan, a, b) for a, b in ((0, 0), (0, 1), (1, 0))], [(1, {})] * 3)):
        ok.append(got == want)
        print(f"  {'ok ' if ok[-1] else 'RED'} {what}" + ('' if ok[-1] else f': {got}'))
    ok.append(whole_run(__file__, 'v', 'mulsd %xmm1, %xmm0', 4, p, post))
    print(f"  {'ok ' if ok[-1] else 'RED'} the command itself, over a run of one case: its list, and none with a finding")
    print(f'check_sse_arith selftest: {sum(ok)} of {len(ok)} arms as wanted')
    return 0 if all(ok) else 1


def main():
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs=3, metavar='LEAN ORACLE ASM')
    ap.add_argument('--by-vector', metavar='FILE', help='with no finding, write what was computed for each vector (D695)')
    a = ap.parse_args()
    try:
        ops = {v: read(s.strip()) for v, _, s in (l.partition(':') for l in open(a.files[2], encoding="utf-8")) if s}
        ops = {v: f for v, f in ops.items() if f}
        l, o = records(a.files[0], ops), records(a.files[1], ops)
        if not l or not o:
            raise ValueError('no record of a floating-point vector')
        bad, n = judge(l, o, ops)
    except (OSError, ValueError, KeyError) as e:
        print(f'REFUSED, nothing was judged: {e!r}')
        return 2
    print(f"sse arithmetic: {n['values']} values and flags computed over {n['cases']} cases of {len({i.split('/')[0] for i in l})} vectors "
          f"({n['refused']} more computed to stop, and they do; {n['declared']} where x86isa is computed to differ); findings {len(bad)}")
    print('\n'.join('  ' + b for b in bad[:40]))
    if a.by_vector and not bad:
        by_vector(a.by_vector, n['per'])
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
