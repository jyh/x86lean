#!/usr/bin/env python3
"""check_declared_values.py -- the differential's declared differences, both values computed a second time (D673, row 422).

`knownDivergences` (Main.lean) names the vectors, fields and pre-states where x86isa is known to be wrong. An entry excuses a
disagreement; it does not say what either side should have read, so a model that is wrong in an excused field passed the
differential (D673 section 1). This script computes both values from the pre-state alone, by a rule written here from the SDM and
a rule written here from x86isa's source, and asks the two record files for exactly those, at EVERY state of each declared vector:

  - where the two rules differ, the model must read the SDM's value, x86isa its own, and the entry must list the state;
  - where they agree, both must read that value and no entry may list the state.

    x86lean-diff declared run/declared.txt
    check_declared_values.py run/lean.txt run/oracle.txt run/declared.txt
    check_declared_values.py --selftest          (no record is needed: made records, each arm red by one change)

rc 0 every value as computed; 1 a finding; 2 a file or a rule is missing, so nothing was read.
NOT ASKED: a field that no entry names (`compare` holds it to agreement); a case where both sides refuse. ONE VALUE IS NOT COMPUTED
("same", the two records must agree): CF after a BT whose byte is outside the memory that the records show.
Quotients, roots and conversions are computed in exact integers and rounded once, by MXCSR.RC; every exception is masked in these states
and none sets DAZ or FTZ, or the script refuses.
"""
import argparse, math, re, sys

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
    """One binary32 or binary64 value: its class, and num/2**-exp exactly when it is finite."""
    def __init__(self, v, w):
        m = 23 if w == 32 else 52
        bias = (1 << (w - 2 - m)) - 1
        self.v, self.sign, e, self.frac = v, v >> (w - 1), (v >> m) & (2 * bias + 1), v & ((1 << m) - 1)
        top = e == 2 * bias + 1
        self.nan, self.inf, self.zero = top and self.frac != 0, top and self.frac == 0, e == 0 and self.frac == 0
        self.snan = self.nan and not self.frac >> (m - 1)
        self.w, self.exp_field = w, e
        self.num, self.exp = (self.frac | (1 << m if e else 0)), max(e, 1) - bias - m
        self.quiet = v | 1 << (m - 1)


def rounded(sign, num, exp, sticky, w, rc):
    """The binary`w` nearest to (-1)^sign * (num + a part under 1 if `sticky`) * 2^exp, in the direction rc (0 nearest even, 1 down, 2 up, 3
    zero). `num` must carry more than the format's bits when `sticky` is set."""
    m = 23 if w == 32 else 52
    bias = (1 << (w - 2 - m)) - 1
    if num == 0 and not sticky:
        return sign << (w - 1)
    q = max(num.bit_length() + exp - (m + 1), 1 - bias - m)  # the exponent of the last kept bit
    drop = q - exp
    if drop <= 0:
        assert not sticky
        keep, half, rest = num << -drop, 0, False
    else:
        keep, half, rest = num >> drop, num >> (drop - 1) & 1, bool(num & ((1 << (drop - 1)) - 1)) or sticky
    up = {0: half and (rest or keep & 1), 1: sign and (half or rest), 2: not sign and (half or rest), 3: 0}[rc]
    keep += bool(up)
    if keep >> (m + 1):
        keep, q = keep >> 1, q + 1
    e = q + bias + m if keep >> m else 0
    if e > 2 * bias:  # overflow: infinity, or the largest finite value when RC points the other way
        away = rc == 0 or rc == 1 and sign or rc == 2 and not sign
        e, keep = (2 * bias + 1, 0) if away else (2 * bias, (1 << (m + 1)) - 1)
    return sign << (w - 1) | e << m | keep & ((1 << m) - 1)


def divide(a, b, w, rc):
    """None when invalid."""
    s, m = a.sign ^ b.sign, 23 if w == 32 else 52
    if a.nan or b.nan:
        return a.quiet if a.nan else b.quiet
    if a.zero and b.zero or a.inf and b.inf:
        return None
    if a.inf or b.zero:
        return s << (w - 1) | ((1 << (w - 1)) - 1) >> m << m
    if a.zero or b.inf:
        return s << (w - 1)
    up = 2 * m + 8  # an inexact quotient shows within these bits, so its remainder never decides
    q, r = divmod(a.num << up, b.num)
    return rounded(s, q, a.exp - b.exp - up, r != 0, w, rc)


def root(a, w, rc):
    """None when invalid."""
    if a.nan:
        return a.quiet
    if a.zero or a.inf and not a.sign:
        return a.v
    if a.sign:
        return None
    up = 2 * 60 + a.exp % 2
    n = a.num << up
    q = math.isqrt(n)
    return rounded(0, q, (a.exp - up) // 2, q * q != n, w, rc)


INDEF = {32: (0xffc00000, 0x7fc00000), 64: (0xfff8000000000000, 0x7ff8000000000000)}
SAME = 'same'


# Each rule returns {field: (the SDM's value, x86isa's value)}, or SAME where it computes no value.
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


def rounding(p):
    c = p.r('mxcsr.ctl')
    if c & 0x8040 or c & 0x1f80 != 0x1f80:
        raise ValueError(f'MXCSR control {c:04x}: DAZ, FTZ or an unmasked exception, which this does not compute')
    return c >> 13 & 3


def cvt(dst, w, n, src=None):
    """CVTSI2SS/SD: the integer rounded once, and 0 is +0 in every mode (IEEE 754, SDM); x86isa gives -0 when RC rounds down (D266, D276)."""
    def rule(p, _):
        s, rc = sgn(p.r(src) if src else p.load(p.r('rbx'), n // 8), n), rounding(p)
        v = rounded(int(s < 0), abs(s), 0, False, w, rc)
        hi = p.r(dst) >> w << w
        return {dst: (hexw(hi | v, 128), hexw(hi | (1 << (w - 1) if s == 0 and rc == 1 else v), 128))}
    return rule


def arith(dst, w, scalar, operands, op):
    """DIVPx, SQRTPx and their scalar forms. An invalid lane reads the QNaN indefinite, sign set (SDM Vol. 1, table 4-3); x86isa's
    `rtl::indef` has no sign (D271, D292, D441, D600)."""
    def rule(p, _):
        rc, d, out = rounding(p), lanes(p.r(dst), w, 128), []
        for i, xs in enumerate(zip(*operands(p))):
            v = op(*(Fp(x, w) for x in xs), w, rc) if i == 0 or not scalar else d[i]
            out.append(INDEF[w] if v is None else (v, v))
        out += [(x, x) for x in d[len(out):]]
        return {dst: tuple(hexw(join([o[side] for o in out], w), 128) for side in (0, 1))}
    return rule


def bits(op, w, off, disp=0, base=None):
    """BT/BTS/BTR/BTC m, r: bit (offset mod 8) of the byte at base + floor(offset/8) (SDM Vol. 2A, 3.1.1.9); x86isa's bit number is
    (mod (abs offset) 8) (D331, D355, D619). A byte outside the emitted windows is asked to agree."""
    def rule(p, _):
        n = sgn(p.r(off), w)
        ea = (p.r('rbx') if base is None else base) + disp + (n >> 3)
        byte, out = p.load(ea, 1), {}
        win = next((k for k in p.f if k.startswith('mem@') and 0 <= ea - int(k[4:], 16) < len(p.f[k]) // 2), None)
        if byte is None:
            return {'cf': SAME, 'mem@0000000000001fe0': (p.f['mem@0000000000001fe0'],) * 2}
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
         'divsd_m10': arith('xmm0', 64, True, lambda p: (lanes(p.r('xmm0'), 64, 128), [p.load(p.r('rbx') + 0x10, 8)]), divide),
         'divss_m12': arith('xmm0', 32, True, lambda p: (lanes(p.r('xmm0'), 32, 128), [p.load(p.r('rbx') + 0x12, 4)]), divide),
         'fm_divps_rr': arith('xmm0', 32, False, lambda p: (lanes(p.r('xmm0'), 32, 128), lanes(p.r('xmm1'), 32, 128)), divide),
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
            R[f'sqrt{t}_{v}'] = arith(d, w, True, lambda p, s=s, w=w: (lanes(p.r(s), w, 128),), root)
    for v, s, d, w in (('sqrtps_x0_x1', 'xmm0', 'xmm1', 32), ('sqrtps_x0_x0', 'xmm0', 'xmm0', 32),
                       ('sqrtpd_x0_x1', 'xmm0', 'xmm1', 64), ('sqrtpd_x10_x13', 'xmm10', 'xmm13', 64)):
        R[v] = arith(d, w, False, lambda p, s=s, w=w: (lanes(p.r(s), w, 128),), root)
    R['sqrtps_m'] = arith('xmm0', 32, False, lambda p: (lanes(p.load(p.r('rbx'), 16), 32, 128),), root)      # D711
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
    return (x, y) == want, want[0] != want[1]


def records(path, names):
    """{case id: (its length in bytes, PRE, POST)} of the named vectors; an oracle file has no PRE line."""
    out, cur = {}, None
    with open(path, encoding="utf-8") as g:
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
    for l in open(path, encoding="utf-8").read().splitlines():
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
                w = 'the same value' if w == SAME else f'({w[0]}, {w[1]})'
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


def made(R, states=40, most=600):
    """Records that obey the rules, over drawn pre-states with the values the rules turn on: (lean, oracle, declared). `states` for each vector, and more until its two
    sides have differed once, `most` at the most: a rule that never differs there is a finding of the self-test, not a draw's bad luck."""
    import random
    hot = [0, 0x7fc0000000000000, 0x7f8000007f800000, 0xffc00000, 0x7ff0000000000001, 0x8000000080000000, 1 << 63, 3, (1 << 64) - 1, 0x7f800001, 1 << 20]
    lean, oracle, decl = {}, {}, {}
    for v, rule in R.items():
        rnd = random.Random('673 ' + v)      # a stream for each vector: one shared stream gave every later vector other states when a rule was added (D711)
        for s in range(most):
            if s >= states and any(k[0] == v for k in decl):
                break
            q = lambda: rnd.choice(hot) if rnd.random() < .6 else rnd.getrandbits(64)
            f = {x: hexw(q(), 64) for x in ('rcx', 'rdx')}
            if v.startswith(('bt', 'lock')):  # a bit offset on both sides of the base, inside the window and outside it
                f.update({x: hexw(rnd.randrange(-400, 400), 64) for x in ('rcx', 'rdx')})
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
                if w != SAME:
                    x[k], y[k] = w
                    if w[0] != w[1]:
                        decl.setdefault((v, k), []).append(s)
            lean[f'{v}/{s}'], oracle[f'{v}/{s}'] = [4, f, x], [4, None, y]
    return lean, oracle, decl


def against_host(n=4000):
    """`divide`, `root` and `rounded` against this machine's own arithmetic (nearest even), and the directed modes against the nearest one:
    (cases, the first that differs). binary32 goes through binary64, which is exact enough for one quotient, root or conversion."""
    import random, struct
    rnd, enc = random.Random(1985), lambda x, w: int.from_bytes(struct.pack('<d' if w == 64 else '<f', x), 'little')
    dec = lambda v, w: struct.unpack('<d' if w == 64 else '<f', v.to_bytes(w // 8, 'little'))[0]
    hot = {64: [1, (1 << 52) - 1, 1 << 52, 0x7fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001], 32: [1, (1 << 23) - 1, 1 << 23, 0x7f7fffff, 0x3f800000, 0x3f800001]}
    seen = 0
    for i in range(n):
        w = (64, 32)[i & 1]
        a, b = (rnd.choice(hot[w]) if rnd.random() < .3 else rnd.getrandbits(w - 1) for _ in 'ab')
        fa, fb, k = Fp(a | rnd.getrandbits(1) << (w - 1), w), Fp(b, w), rnd.getrandbits(64) >> rnd.randrange(64)
        for name, f, host in (('divide', lambda rc: divide(fa, fb, w, rc), lambda: dec(fa.v, w) / dec(fb.v, w)), ('root', lambda rc: root(fb, w, rc), lambda: math.sqrt(dec(b, w))),
                              ('convert', lambda rc: rounded(0, k, 0, False, w, rc), lambda: float(k) if w == 64 or k < 1 << 53 else None)):
            if fa.nan or fa.inf or fb.nan or fb.inf or fb.zero:
                continue
            h = host()
            if h is None or w == 32 and abs(h) > 3.4e38 or w == 32 and h != 0 and abs(h) < 1.2e-38 or w == 64 and math.isinf(h):
                continue
            near, down, up, zero = (f(rc) for rc in range(4))
            neg = near >> (w - 1)
            lo, hi = (up, down) if neg else (down, up)  # by magnitude
            seen += 1
            if near != enc(h, w) or near not in (lo, hi) or hi - lo not in (0, 1) or zero != lo:
                return seen, f'{name} binary{w} {fa.v:x} {b:x} {k:x}: {near:x} {down:x} {up:x} {zero:x}, this machine {enc(h, w):x}'
    return seen, None


def by_vector(path, per):
    """The list behind a checker's totals (D695): for each vector the cases computed, the cases that stop, and the cases not computed. `per` is {(vector, kind): cases}."""
    with open(path, 'w', encoding='utf-8') as o:
        for v in sorted({v for v, _ in per}):
            o.write('\t'.join([v] + [str(per[v, k]) for k in ('cases', 'stops', 'unseen')]) + '\n')


def whole_run(script, v, asm, length, pre, post, *more):
    """For a checker's self-test: its own command over a run of one case. True if it writes that case's list and, with one register wrong on both sides, rc 1 and none."""
    import os, subprocess, tempfile
    got = []
    with tempfile.TemporaryDirectory(prefix="x86lean-") as d:
        at = lambda n: os.path.join(d, n)
        line = lambda k, f: k + ' ' + ' '.join(f'{a}={b}' for a, b in f.items()) + '\n'
        for x in (post, {k: 'f' * len(w) if k in ('xmm0', 'rax') else w for k, w in post.items()}):
            for n, body in (('lean', f'CASE id={v}/0 len={length}\n' + line('PRE', pre) + line('POST', x) + 'UNDEF -\n'), ('oracle', f'CASE id={v}/0 len={length}\n' + line('POST', x)), ('asm', f'{v}: {asm}\n')):
                with open(at(n), 'w', encoding='utf-8') as o:
                    o.write(body)
            r = subprocess.run([sys.executable, script, at('lean'), at('oracle'), at('asm'), '--by-vector', at(f'list{len(got)}'), *more], capture_output=True, text=True, encoding='utf-8')
            got.append((r.returncode, open(at(f'list{len(got)}'), encoding='utf-8').read() if os.path.exists(at(f'list{len(got)}')) else None))
    return got == [(0, f'{v}\t1\t0\t0\n'), (1, None)] or print('   ', got, r.stdout[-300:], r.stderr[-300:]) or False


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
    seen, off = against_host()
    ok[0] += off is None and seen > 6000
    ok[1] += 1
    print(f"  {'ok ' if off is None and seen > 6000 else 'RED'} {seen} quotients, roots and conversions against this machine's own: {off or 'the same'}")
    tie = (1 << 60) + (1 << 7)  # 61 bits, the 8 below binary64's: exactly half
    rest = [rounded(0, tie, 0, s, 64, 0) - rounded(0, 1 << 60, 0, False, 64, 0) for s in (False, True)] + [
        rounded(0, 1 << 60, 0, True, 64, rc) - rounded(0, 1 << 60, 0, False, 64, rc) for rc in range(4)]
    ok[0] += rest == [0, 1, 0, 0, 1, 0]
    ok[1] += 1
    print(f"  {'ok ' if rest == [0, 1, 0, 0, 1, 0] else 'RED'} a remainder below the kept bits: breaks a tie upward, and alone moves only the upward mode: {rest}")
    # a root that only its remainder tells from a binary64 number: r = 1 + a/2^52 with a*a = -7 mod 2^52, and x = r*r + 7/2^104
    a = 1
    for k in range(3, 60):
        a += (a * a + 7 >> k & 1) << (k - 1)
    a = next(c for c in (a % (1 << 51), -a % (1 << 51)) if (c * c + 7) % (1 << 52) == 0 and 5 * c < 2 << 52)
    x = Fp(1023 << 52 | 2 * a + (a * a + 7 >> 52), 64)
    hard = [root(x, 64, rc) - (1023 << 52 | a) for rc in range(4)]
    ok[0] += hard == [0, 0, 1, 0]
    ok[1] += 1
    print(f"  {'ok ' if hard == [0, 0, 1, 0] else 'RED'} the root of {x.v:x} is above {1023 << 52 | a:x} by its remainder alone: {hard}")
    k0, k1 = ('psllw_x', 'xmm0'), ('vandps_yyy', 'ymmhi0')
    s0, s1 = base[2][k0][0], base[2][k1][0]
    quiet = next(s for s in range(40) if s not in base[2][k0])
    bit = lambda h: ('0' if h[0] != '0' else '1') + h[1:]
    same = next(i for i, r in base[0].items() if i.startswith('bt_mr_neg_l/') and R['bt_mr_neg_l'](Pre(r[1]), 4)['cf'] == SAME)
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
    arm('the two sides disagree where no value is computed', put(0, same, 'cf', bit), f'{same} cf')
    arm('the model wrong in one lane of a root with an indefinite lane', put(0, lane, 'xmm1', bit), f'{lane} xmm1')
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
    with tempfile.TemporaryDirectory(prefix='x86lean-') as tmp:
        for name, change, want in (
                ('the three files, whole', {}, 0),
                ('a model value changed in the file', {'l': lambda x: x.replace('fptag=0000', 'fptag=0001', 1)}, 1),
                ('no record of a declared vector', {'l': lambda x: 'CASE id=other/0 mnemonic=m bytes=90 len=1\n'}, 2),
                ('a state with DAZ set', {'l': lambda x: x.replace('mxcsr.ctl=1f80', 'mxcsr.ctl=1fc0')}, 2),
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
                    open(names[-1], 'w', encoding="utf-8").write(f(good[k]))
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
        bad, n = judge(l, o, d, R)
    except (OSError, ValueError, KeyError) as e:
        return 2, [f'REFUSED, nothing was judged: {e}']
    head = (f"declared values: {n['declared']} declared differences, both sides as computed; {n['computed']} values computed and {n['same']} asked for "
            f"agreement alone (CF from a byte outside the records), over {len(l)} cases of {len(R)} vectors ({n['refused']} refused by both); findings {len(bad)}")
    return (1 if bad else 0), [head] + ['  ' + b for b in bad[:40]] + ([f'  and {len(bad) - 40} more'] if len(bad) > 40 else []) + [
        'NOT ASKED: a field that no entry names, and a case that both sides refuse.']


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
