#!/usr/bin/env python3
"""check_declared_values.py -- the differential's declared differences, both values computed a second time (D673, row 422).

`knownDivergences` (Main.lean) names the vectors, fields and pre-states where x86isa is known to be wrong. An entry excuses a
disagreement; it does not say what either side should have read, so a model that is wrong in an excused field passed the
differential (D673 section 1). This script computes both values from the pre-state alone, by a rule written here from the SDM and
a rule written here from x86isa's source, and asks the two record files for exactly those, at EVERY state of each declared vector:

  - where the two rules differ, the model must read the SDM's value, x86isa its own, and the entry must list the state;
  - where they agree, or where the rule computes no value ("same"), the two records must agree and no entry may list the state.

    x86lean-diff declared run/declared.txt
    check_declared_values.py run/lean.txt run/oracle.txt run/declared.txt
    check_declared_values.py --selftest          (no record is needed: made records, each arm red by one change)

rc 0 every value as computed; 1 a finding; 2 a file or a rule is missing, so nothing was read.
NOT ASKED: a field that no entry names (`compare` holds it to agreement); a case where both sides refuse. `same` holds the model
to x86isa's value and not to the SDM's: the quotients, roots and conversions outside the declared defect are not computed here.
"""
import argparse, re, sys

FFFF = (1 << 128) - 1


class Pre:
    """One case's pre-state: registers, MXCSR's parts, x87 tags, and the bytes of the emitted windows."""
    def __init__(self, fields):
        self.f = fields
        self.mem = {}
        for k, v in fields.items():
            if k.startswith('mem@'):
                for i in range(0, len(v), 2):
                    self.mem[int(k[4:], 16) + i // 2] = int(v[i:i + 2], 16)

    def r(self, name):
        return int(self.f[name], 16)

    def load(self, addr, n):
        b = [self.mem.get(addr + i) for i in range(n)]
        return None if None in b else sum(x << (8 * i) for i, x in enumerate(b))


def lanes(v, w, total):
    return [(v >> i) & ((1 << w) - 1) for i in range(0, total, w)]


def join(ls, w):
    return sum((x & ((1 << w) - 1)) << (w * i) for i, x in enumerate(ls))


def sgn(v, w):
    v &= (1 << w) - 1
    return v - (1 << w) if v >> (w - 1) else v


def hexw(v, w):
    return '%0*x' % (w // 4, v & ((1 << w) - 1))


class Fp:
    """The classes of one binary32 or binary64 value; no arithmetic."""
    def __init__(self, v, w):
        m = 23 if w == 32 else 52
        self.sign, e, self.frac = v >> (w - 1), (v >> m) & ((1 << (w - 1 - m)) - 1), v & ((1 << m) - 1)
        top = e == (1 << (w - 1 - m)) - 1
        self.nan, self.inf, self.zero = top and self.frac != 0, top and self.frac == 0, e == 0 and self.frac == 0
        self.snan = self.nan and not self.frac >> (m - 1)


INDEF = {32: (0xffc00000, 0x7fc00000), 64: (0xfff8000000000000, 0x7ff8000000000000)}
SAME = 'same'


# Each rule returns {field: (the SDM's value, x86isa's value)}, or SAME for a field at a state where it computes no value.
def pack(dst, src, w, mem=None):
    """PACKSSWB/PACKSSDW mm: signed saturation (SDM); x86isa instructions/pack.lisp packss-spec-one saturates unsigned (D409)."""
    def rule(p, _):
        s = p.load(p.r('rbx'), 8) if mem else p.r(src)
        xs, h = [sgn(x, w) for x in lanes(p.r(dst), w, 64) + lanes(s, w, 64)], w // 2
        lim = 1 << (h - 1)
        return {dst: (hexw(join([max(-lim, min(lim - 1, x)) for x in xs], h), 64),
                      hexw(join([max(0, min((1 << h) - 1, x)) for x in xs], h), 64))}
    return rule


def pmaddwd(dst, src, mem=None):
    """PMADDWD mm: 16-bit products summed in 32 bits (SDM); x86isa calls simd-muladd-spec at chunk size 16, so 8-bit ones in 16 (D405)."""
    def rule(p, _):
        s = p.load(p.r('rbx'), 8) if mem else p.r(src)
        def madd(w):
            a, b = ([sgn(x, w) for x in lanes(v, w, 64)] for v in (p.r(dst), s))
            return hexw(join([a[i] * b[i] + a[i + 1] * b[i + 1] for i in range(0, len(a), 2)], 2 * w), 64)
        return {dst: (madd(16), madd(8))}
    return rule


def mmxstore(p, _):
    """MOVD/MOVQ from mm: an MMX instruction sets every tag valid and TOP to 0 (SDM Vol. 1, 9.5.1); x86isa's leave both (D403)."""
    return {'fptag': ('0000', p.f['fptag']), 'fptop': ('0', p.f['fptop'])}


def movx(dst, n, src=None):
    """MOVD/MOVQ to xmm: bits above the operand are cleared (SDM); x86isa keeps them (D93, D356)."""
    def rule(p, _):
        s = p.r(src) if src else p.load(p.r('rbx'), n // 8)
        s &= (1 << n) - 1
        return {dst: (hexw(s, 128), hexw(p.r(dst) >> n << n | s, 128))}
    return rule


def shift(kind, w):
    """PSLL/PSRL/PSRA by a register: the count is SRC[63:0] (SDM); x86isa reads all 128 bits (D108)."""
    def by(v, c):
        if kind == 'sra':
            return hexw(join([sgn(x, w) >> min(c, w - 1) for x in lanes(v, w, 128)], w), 128)
        return hexw(join([0 if c >= w else x << c if kind == 'sll' else x >> c for x in lanes(v, w, 128)], w), 128)
    return lambda p, _: {'xmm0': (by(p.r('xmm0'), p.r('xmm1') & ((1 << 64) - 1)), by(p.r('xmm0'), p.r('xmm1')))}


def comis(a, w, b=None):
    """COMISS/COMISD: IE at any NaN (SDM); x86isa runs UCOMIS, IE at a signalling one alone (D266, D357). IE is sticky."""
    def rule(p, _):
        ops = [Fp(p.r(a) & ((1 << w) - 1), w), Fp(p.r(b) & ((1 << w) - 1) if b else p.load(p.r('rbx'), w // 8), w)]
        ie = p.f['mxcsr.ie'] == '1'
        return {'mxcsr.ie': (str(int(ie or any(o.nan for o in ops))), str(int(ie or any(o.snan for o in ops))))}
    return rule


def cvt(dst, w, n, src=None):
    """CVTSI2SS/SD of integer 0: +0 in every rounding mode (IEEE 754, SDM); x86isa gives -0 when RC rounds down (D266, D276)."""
    def rule(p, _):
        s = p.r(src) if src else p.load(p.r('rbx'), n // 8)
        if s & ((1 << n) - 1):
            return {dst: SAME}
        hi, down = p.r(dst) >> w << w, p.r('mxcsr.ctl') >> 13 & 3 == 1
        return {dst: (hexw(hi, 128), hexw(hi | (down << (w - 1)), 128))}
    return rule


def indef(dst, w, bad, scalar):
    """An invalid lane reads the QNaN indefinite, sign set (SDM Vol. 1, table 4-3); x86isa's `rtl::indef` has no sign (D271, D292, D441,
    D600). `bad` says which lanes are invalid. A scalar form is computed whole; in a packed one the other lanes are asked to agree."""
    def rule(p, _):
        hit, d = bad(p), p.r(dst)
        if scalar:
            return {dst: tuple(hexw(d >> w << w | q, 128) for q in INDEF[w]) if hit[0] else SAME}
        return {dst: ('lanes', w, hit) if any(hit) else SAME}
    return rule


def sqrt_bad(src, w, scalar):
    def bad(p):
        fs = [Fp(x, w) for x in lanes(p.r(src), w, 128)]
        return [bool(f.sign and not f.zero and not f.nan) for f in (fs[:1] if scalar else fs)]
    return bad


def div_bad(w, off=None):
    def bad(p):
        a = lanes(p.r('xmm0'), w, 128)
        b = lanes(p.r('xmm1'), w, 128) if off is None else [p.load(p.r('rbx') + off, w // 8)]
        return [bool(x.zero and y.zero or x.inf and y.inf) for x, y in ((Fp(m, w), Fp(n, w)) for m, n in zip(a, b))]
    return bad


def bits(op, w, off, disp=0, base=None):
    """BT/BTS/BTR/BTC m, r: bit (offset mod 8) of the byte at base + floor(offset/8) (SDM Vol. 2A, 3.1.1.9); x86isa's bit number is
    (mod (abs offset) 8) (D331, D355, D619). A byte outside the emitted windows is asked to agree."""
    def rule(p, _):
        n = sgn(p.r(off), w)
        ea = (p.r('rbx') if base is None else base) + disp + (n >> 3)
        byte, out = p.load(ea, 1), {}
        win = next((k for k in p.f if k.startswith('mem@') and 0 <= ea - int(k[4:], 16) < len(p.f[k]) // 2), None)
        if byte is None:
            return {'cf': SAME, 'mem@0000000000001fe0': SAME}
        nb = [n % 8, abs(n) % 8]
        out['cf'] = tuple(str(byte >> i & 1) for i in nb)
        new = [byte if op == 'bt' else byte | 1 << i if op == 'bts' else byte & ~(1 << i) if op == 'btr' else byte ^ 1 << i for i in nb]
        at = 2 * (ea - int(win[4:], 16))
        out[win] = tuple(p.f[win][:at] + '%02x' % b + p.f[win][at + 2:] for b in new)
        return out
    return rule


def vandps(dst, a, b=None, disp=0):
    """VANDPS ymm: AND in both halves (SDM); x86isa's inst-listing row passes *OP-XOR* (D344, D353)."""
    def rule(p, _):
        n = dst[3:]
        m = None if b else p.load(p.r('rbx') + disp, 32)
        two = [(p.r('xmm' + b), p.r('ymmhi' + b)) if b else (m & FFFF, m >> 128)][0]
        one = (p.r('xmm' + a), p.r('ymmhi' + a))
        return {k + n: (hexw(x & y, 128), hexw(x ^ y, 128)) for k, x, y in zip(('xmm', 'ymmhi'), one, two)}
    return rule


MX = ('ie', 'de', 'ze', 'oe', 'ue', 'pe')


def ldmxcsr(disp):
    """LDMXCSR m32: #GP(0) at a bit outside MXCSR_MASK, here 0xffff, and nothing is loaded (SDM); x86isa loads the value (D432)."""
    def rule(p, length):
        v = p.load(p.r('rbx') + disp, 4)
        new = {'mxcsr.' + n: str(v >> i & 1) for i, n in enumerate(MX)}
        new.update({'mxcsr.ctl': hexw(v & 0xffc0, 16), 'rip': hexw(p.r('rip') + length, 64), 'refused': '0'})
        fault = v >> 16 != 0
        return {k: ((p.f[k] if k != 'refused' else '1') if fault else y, y) for k, y in new.items()}
    return rule


def rules():
    R = {'mmx_packsswb_rr': pack('mm0', 'mm1', 16), 'mmx_packsswb_rm': pack('mm2', None, 16, True),
         'mmx_packssdw_rr': pack('mm0', 'mm1', 32), 'mmx_packssdw_rm': pack('mm2', None, 32, True),
         'mmx_pmaddwd_rr': pmaddwd('mm0', 'mm1'), 'mmx_pmaddwd_rm': pmaddwd('mm2', None, True),
         'movd_to_x': movx('xmm0', 32, 'rcx'), 'movq_to_x': movx('xmm0', 64, 'rcx'),
         'movd_ld_x0': movx('xmm0', 32), 'movd_ld_x9': movx('xmm9', 32),
         'comisd_x1_x0': comis('xmm0', 64, 'xmm1'), 'comisd_x0_x0': comis('xmm0', 64, 'xmm0'),
         'comiss_x1_x0': comis('xmm0', 32, 'xmm1'), 'comiss_x5_x3': comis('xmm3', 32, 'xmm5'),
         'comiss_m_x1': comis('xmm1', 32), 'comiss_m_x9': comis('xmm9', 32),
         'comisd_m_x1': comis('xmm1', 64), 'comisd_m_x9': comis('xmm9', 64),
         'cvtsi2sdl_ecx_x0': cvt('xmm0', 64, 32, 'rcx'), 'cvtsi2sdl_ecx_x9': cvt('xmm9', 64, 32, 'rcx'),
         'cvtsi2sdl_edx_x0': cvt('xmm0', 64, 32, 'rdx'), 'cvtsi2sdl_m': cvt('xmm0', 64, 32),
         'cvtsi2sdq_rcx_x0': cvt('xmm0', 64, 64, 'rcx'), 'cvtsi2ssl_ecx_x0': cvt('xmm0', 32, 32, 'rcx'),
         'cvtsi2ssl_m': cvt('xmm0', 32, 32), 'cvtsi2ssq_rcx_x0': cvt('xmm0', 32, 64, 'rcx'),
         'divsd_m10': indef('xmm0', 64, div_bad(64, 0x10), True), 'divss_m12': indef('xmm0', 32, div_bad(32, 0x12), True),
         'fm_divps_rr': indef('xmm0', 32, div_bad(32), False),
         'vandps_yyy': vandps('xmm0', '2', '1'), 'vandps_yym': vandps('xmm0', '2'), 'vandps_y9y13m_u': vandps('xmm9', '13', None, -0x11),
         'ldmxcsr_m': ldmxcsr(0), 'ldmxcsr_m4': ldmxcsr(4),
         'btr_gs_q': bits('btr', 64, 'rcx', 0, 0x2000), 'lock_btr_mr_q': bits('btr', 64, 'rcx'), 'lock_btsl_neg': bits('bts', 32, 'rdx', 0x10)}
    for v in ('mmx_movd_from', 'mmx_movq_from', 'mmx_movd_st', 'mmx_movq_st'):
        R[v] = mmxstore
    for k in ('sll', 'srl', 'sra'):
        for c, w in (('w', 16), ('d', 32), ('q', 64)):
            if k + c != 'sraq':
                R[f'p{k}{c}_x'] = shift(k, w)
    for v, s, d in (('x0_x1', 'xmm0', 'xmm1'), ('x15_x2', 'xmm15', 'xmm2')):
        for t, w in (('sd', 64), ('ss', 32)):
            R[f'sqrt{t}_{v}'] = indef(d, w, sqrt_bad(s, w, True), True)
    for v, s, d, w in (('sqrtps_x0_x1', 'xmm0', 'xmm1', 32), ('sqrtps_x0_x0', 'xmm0', 'xmm0', 32),
                       ('sqrtpd_x0_x1', 'xmm0', 'xmm1', 64), ('sqrtpd_x10_x13', 'xmm10', 'xmm13', 64)):
        R[v] = indef(d, w, sqrt_bad(s, w, False), False)
    for op in ('bt', 'bts', 'btr', 'btc'):
        for c, w in (('w', 16), ('l', 32), ('q', 64)):
            R[f'{op}_mr_neg_{c}'] = bits(op, w, 'rdx', 0x10)
            if op in ('btr', 'btc'):  # `bt_mr_*` and `bts_mr_*` never differ, so they have no entry
                R[f'{op}_mr_{c}'] = bits(op, w, 'rcx')
    return R


def differ(want, x, y):
    """(is this what was computed, do the two rules differ here), for one field's two recorded values."""
    if want == SAME:
        return x == y, False
    if want[0] == 'lanes':
        _, w, hit = want
        n = w // 4
        a, b = ([v[i:i + n] for i in range(len(v) - n, -1, -n)] for v in (x, y))
        q = tuple(hexw(v, w) for v in INDEF[w])
        return len(a) == len(b) == len(hit) and all((m, k) == q if h else m == k for m, k, h in zip(a, b, hit)), True
    return (x, y) == want, want[0] != want[1]


def records(path, names):
    """{case id: (its length in bytes, PRE, POST)} of the named vectors; an oracle file has no PRE line."""
    out, cur = {}, None
    with open(path) as g:
        for l in g:
            if l.startswith('CASE '):
                t = dict(x.split('=', 1) for x in l.split()[1:])
                cur = [int(t['len']), None, None] if t['id'].split('/')[0] in names else None
                if cur is not None:
                    if t['id'] in out:
                        raise ValueError(f'{path}: case {t["id"]} is there twice')
                    out[t['id']] = cur
            elif cur is not None and l.startswith(('PRE ', 'POST ')):
                cur[1 if l[1] == 'R' else 2] = dict(x.split('=', 1) for x in l.split()[1:])
    return out


def declared(path):
    """The entries as `x86lean-diff declared` prints them: vector, field, states (comma-separated), tab-separated; the count last."""
    out, n, lines = {}, None, 0
    for l in open(path).read().splitlines():
        t = l.split('\t')
        if t[0] == 'ENTRIES':
            n = int(t[1])
            continue
        if n is not None or len(t) != 3 or not re.fullmatch(r'\d+(,\d+)*', t[2]):
            raise ValueError(f'{path}: not an entry: {l[:90]!r}')
        lines += 1
        s = out.setdefault((t[0], t[1]), [])
        s.extend(int(x) for x in t[2].split(','))
    if n is None or n != lines or not out:
        raise ValueError(f'{path}: {lines} entries, and its last line says {n}')
    return out


def judge(lean, oracle, decl, R):
    """(findings, counts): `computed` values, `same` ones asked for agreement alone, `declared` differences confirmed, `refused` cases"""
    n = dict(computed=0, same=0, declared=0, refused=0)
    names = {v for v, _ in decl}
    bad = [f'{v}: an entry and no rule here; write the two rules' for v in sorted(names - set(R))]
    bad += [f'{v}: a rule here and no entry' for v in sorted(set(R) - names)]
    hits, norule = {}, set()
    for i, (length, pre, post) in lean.items():
        v, s = i.split('/')
        if v not in R:
            continue
        o = oracle.get(i)
        if o is None or not pre or not post or not o[2]:
            bad.append(f'{i}: a record is missing or cut')
            continue
        if post.get('refused') == '1' == o[2].get('refused'):
            n['refused'] += 1
            continue
        want = R[v](Pre(pre), length)
        for f in sorted({f for w, f in decl if w == v} - set(want)):
            if (v, f) not in norule:
                norule.add((v, f))
                bad.append(f'{v}/{f}: an entry and no rule for that field')
        for f, w in want.items():
            x, y = post.get(f), o[2].get(f)
            ok, d = differ(w, x, y) if x is not None and y is not None else (False, False)
            n['same' if w == SAME else 'computed'] += 1
            n['declared'] += ok and d
            if d:
                hits.setdefault((v, f), set()).add(int(s))
            if not ok:
                w = f'({w[0]}, {w[1]})' if w != SAME and w[0] != 'lanes' else 'the same value' if w == SAME else f'the indefinite in lanes {w[2]}'
                bad.append(f'{i} {f}: model {x}, x86isa {y}; computed {w}')
    for k in sorted(set(decl) | set(hits)):
        if k[0] not in R or k[0] not in names or k in norule:
            continue  # said already
        a, b = decl.get(k, []), hits.get(k, set())
        if len(a) != len(set(a)):
            bad.append(f'{k[0]}/{k[1]}: a state is listed twice: {sorted(x for x in set(a) if a.count(x) > 1)}')
        if set(a) != b:
            bad.append(f'{k[0]}/{k[1]}: listed and not computed to differ {sorted(set(a) - b)}; computed and not listed {sorted(b - set(a))}')
    return bad, n


def made(R, states=40):
    """Records that obey the rules, over drawn pre-states with the values the rules turn on: (lean, oracle, declared)."""
    import random
    rnd = random.Random(673)
    hot = [0, 0x7fc0000000000000, 0x7f8000007f800000, 0xffc00000, 0x7ff0000000000001, 0x8000000080000000, 1 << 63, 3, (1 << 64) - 1, 0x7f800001, 1 << 20]
    lean, oracle, decl = {}, {}, {}
    for v, rule in R.items():
        for s in range(states):
            q = lambda: rnd.choice(hot) if rnd.random() < .6 else rnd.getrandbits(64)
            f = {x: hexw(q(), 64) for x in ('rcx', 'rdx')}
            if v.startswith(('bt', 'lock')):  # a bit offset that stays in the window, on both sides of the base
                f.update({x: hexw(rnd.randrange(-120, 120), 64) for x in ('rcx', 'rdx')})
            f.update({k + str(i): hexw(q() << 64 | q() if s > 1 else 0, 128) for i in range(16) for k in ('xmm', 'ymmhi')})
            f.update({f'mm{i}': hexw(q(), 64) for i in range(8)})
            f.update({'mxcsr.' + n: rnd.choice('01') for n in MX})
            f.update({'mxcsr.ctl': rnd.choice(('1f80', '3f80', '5f80', '7f80')), 'fptag': 'ffff', 'fptop': str(rnd.randrange(8)), 'rip': hexw(0x400000, 64),
                      'refused': '0', 'cf': '0', 'rbx': hexw(0x2000, 64),
                      'mem@0000000000001fe0': ''.join(rnd.choice(('00', 'ff', '%02x' % rnd.getrandbits(8))) if s > 1 else '00' for _ in range(64))})
            if s == 1:  # integer 0 with RC rounding down
                f.update({'rcx': '0' * 16, 'rdx': '0' * 16, 'mxcsr.ctl': '3f80'})
            x, y = dict(f), dict(f)
            for k, w in rule(Pre(f), 4).items():
                if w != SAME and w[0] == 'lanes':
                    n, a, b = w[1] // 4, '', ''
                    for h in reversed(w[2]):
                        a, b = a + (hexw(INDEF[w[1]][0], w[1]) if h else '1' * n), b + (hexw(INDEF[w[1]][1], w[1]) if h else '1' * n)
                    w = (a, b)
                if w != SAME:
                    x[k], y[k] = w
                    if w[0] != w[1]:
                        decl.setdefault((v, k), []).append(s)
            lean[f'{v}/{s}'], oracle[f'{v}/{s}'] = [4, f, x], [4, None, y]
    return lean, oracle, decl


def selftest():
    import copy, os, tempfile
    R = rules()
    base = made(R)
    ok = [0, 0]

    def arm(name, change, want):
        l, o, d, r = (copy.deepcopy(base[0]), copy.deepcopy(base[1]), copy.deepcopy(base[2]), dict(R)) if change else (*base, R)
        if change:
            change(l, o, d, r)
        bad, n = judge(l, o, d, r)
        good = (not bad) if want is None else len(bad) == 1 and want in bad[0]
        ok[0] += good
        ok[1] += 1
        print(f"  {'ok ' if good else 'RED'} {name}: {bad[0][:110] if bad else 'no finding'}{f' and {len(bad) - 1} more' if len(bad) > 1 else ''}")
        return n

    n = arm('control, records that obey the rules', None, None)
    print(f"      {len(R)} rules, {n['computed']} values computed, {n['same']} asked for agreement, {n['declared']} differ")
    live = all(any(v == k[0] for k in base[2]) for v in R)
    ok[0] += live
    ok[1] += 1
    print(f"  {'ok ' if live else 'RED'} every rule differs at some made state")
    k0, k1 = ('psllw_x', 'xmm0'), ('vandps_yyy', 'ymmhi0')
    s0, s1 = base[2][k0][0], base[2][k1][0]
    quiet = next(s for s in range(40) if s not in base[2][k0])
    bit = lambda h: ('0' if h[0] != '0' else '1') + h[1:]
    same = next(i for i in base[0] if i.startswith('divsd_m10/') and int(i.split('/')[1]) not in base[2]['divsd_m10', 'xmm0'])
    lane = next(i for i in base[0] if i.startswith('sqrtps_x0_x1/') and int(i.split('/')[1]) in base[2]['sqrtps_x0_x1', 'xmm1'])
    put = lambda which, i, f, g: lambda l, o, d, r: (l, o)[which][i][2].update({f: g((l, o)[which][i][2][f])})
    arm('the model wrong at a listed state', put(0, f'vandps_yyy/{s1}', 'ymmhi0', bit), f'vandps_yyy/{s1} ymmhi0')
    arm('x86isa wrong in another way at a listed state', put(1, f'vandps_yyy/{s1}', 'ymmhi0', bit), f'vandps_yyy/{s1} ymmhi0')
    arm("the model reads x86isa's value at a listed state",
        lambda l, o, d, r: l[f'psllw_x/{s0}'][2].update(xmm0=o[f'psllw_x/{s0}'][2]['xmm0']), f'psllw_x/{s0} xmm0')
    arm('the model wrong at a state that is not listed', put(0, f'psllw_x/{quiet}', 'xmm0', bit), f'psllw_x/{quiet} xmm0')
    def both(l, o, d, r):
        l[f'psllw_x/{quiet}'][2]['xmm0'] = o[f'psllw_x/{quiet}'][2]['xmm0'] = bit(l[f'psllw_x/{quiet}'][2]['xmm0'])
    arm('both wrong alike at a state that is not listed', both, f'psllw_x/{quiet} xmm0')
    arm('the two sides disagree where no value is computed', put(0, same, 'xmm0', bit), f'{same} xmm0')
    arm('a good lane differs beside an indefinite one', put(0, lane, 'xmm1', lambda h: ''.join('2' if c == '1' else c for c in h)
        if '1' in h else 'ffc00001' + h[8:]), f'{lane} xmm1')
    arm('a state is listed where the rules agree', lambda l, o, d, r: d[k0].append(quiet), f'listed and not computed to differ [{quiet}]')
    arm('a state is left out', lambda l, o, d, r: d[k0].remove(s0), f'computed and not listed [{s0}]')
    arm('a state is listed twice', lambda l, o, d, r: d[k0].append(s0), 'a state is listed twice')
    arm('an entry with no rule', lambda l, o, d, r: r.pop('psllw_x'), 'psllw_x: an entry and no rule here')
    arm('an entry whose field has no rule', lambda l, o, d, r: d.update({('psllw_x', 'rax'): [1]}), 'psllw_x/rax: an entry and no rule')
    arm('a rule with no entry', lambda l, o, d, r: d.pop(k0), 'psllw_x: a rule here and no entry')
    arm('a case that x86isa did not answer', lambda l, o, d, r: o.pop(f'psllw_x/{quiet}'), f'psllw_x/{quiet}: a record is missing')

    def text(recs, pre):
        return ''.join(f'CASE id={i} mnemonic=m bytes=90 len={r[0]}\n' + ''.join(
            f'{k} ' + ' '.join(f'{a}={b}' for a, b in g.items()) + '\n' for k, g in (('PRE', r[1]), ('POST', r[2])) if g and (pre or k == 'POST'))
            for i, r in recs.items())
    good = {'l': text(base[0], True), 'o': text(base[1], False),
            'd': ''.join(f"{v}\t{k}\t{','.join(map(str, s))}\n" for (v, k), s in base[2].items()) + f'ENTRIES\t{len(base[2])}\n'}
    with tempfile.TemporaryDirectory() as tmp:
        for name, change, want in (
                ('the three files, whole', {}, 0),
                ('a model value changed in the file', {'l': lambda x: x.replace('fptag=0000', 'fptag=0001', 1)}, 1),
                ('no record of a declared vector', {'l': lambda x: 'CASE id=other/0 mnemonic=m bytes=90 len=1\n'}, 2),
                ('a case twice', {'o': lambda x: x + x[:x.index('CASE', 9)]}, 2),
                ('the list with no last line', {'d': lambda x: x[:x.index('ENTRIES')]}, 2),
                ('the list with an entry gone', {'d': lambda x: x[x.index('\n') + 1:]}, 2),
                ('an entry with no states', {'d': lambda x: x.replace('\n', '\t\n', 1).replace(x.split('\n')[0].split('\t')[2] + '\t', '', 1)}, 2),
                ('no list', {'d': None}, 2)):
            names = []
            for k in 'lod':
                names.append(os.path.join(tmp, k))
                f = change.get(k, lambda x: x)
                if f is None:
                    os.path.exists(names[-1]) and os.remove(names[-1])
                else:
                    open(names[-1], 'w').write(f(good[k]))
            rc, said = check(*names)
            ok[0] += rc == want
            ok[1] += 1
            print(f"  {'ok ' if rc == want else 'RED'} {name}: rc {rc}, {said[0][:110]}")
    print(f'check_declared_values selftest: {ok[0]} of {ok[1]} arms as wanted')
    return 0 if ok[0] == ok[1] else 1


def check(lean, oracle, decl):
    """(rc, the lines to print)"""
    try:
        R = rules()
        d = declared(decl)
        l, o = records(lean, R), records(oracle, R)
        if not l or not o:
            raise ValueError(f'{lean if not l else oracle}: no record of a declared vector')
    except (OSError, ValueError, KeyError) as e:
        return 2, [f'REFUSED, nothing was judged: {e}']
    bad, n = judge(l, o, d, R)
    head = (f"declared values: {n['declared']} declared differences, both sides as computed; {n['computed']} values computed and {n['same']} asked for "
            f"agreement alone, over {len(l)} cases of {len(R)} vectors ({n['refused']} refused by both); findings {len(bad)}")
    return (1 if bad else 0), [head] + ['  ' + b for b in bad[:40]] + ([f'  and {len(bad) - 40} more'] if len(bad) > 40 else []) + [
        'NOT ASKED: a field that no entry names, and whether a value asked for agreement alone is the SDM\'s.']


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='*', metavar='LEAN ORACLE DECLARED')
    ap.add_argument('--selftest', action='store_true')
    a = ap.parse_args()
    if a.selftest != (not a.files) or len(a.files) not in (0, 3):
        ap.error('three files, or --selftest alone')
    if a.selftest:
        sys.exit(selftest())
    rc, said = check(*a.files)
    print('\n'.join(said))
    sys.exit(rc)
