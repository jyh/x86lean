"""x86lean's answers (cases.txt, POST and the undefined list) against Rattle's model (drive's OUT lines). Silence is never agreement: every case is
counted once, in one class, and the classes must add up to the cases read."""
import collections, sys
cases, outs, plant = sys.argv[1], sys.argv[2], '--plant' in sys.argv
want = {}; cur = None; states = []
kv = lambda s: dict(x.split('=', 1) for x in s.split())
for l in open(cases):
    t, r = (l.rstrip('\n').split(' ', 1) + [''])[:2]
    if t == 'STATE': states.append(kv(r.split(' ', 1)[1]))
    elif t == 'CASE': cur = r.split()
    elif t == 'POST': want[cur[0]] = (cur[1], int(cur[2]), set(cur[3].split(',')) - {'-'}, kv(r))
cls = collections.Counter(); by = collections.defaultdict(collections.Counter); shown = {}; seen = set(); und = collections.Counter(); drawn = 0
empty = lambda tag: [int(tag, 16) >> 2 * i & 3 == 3 for i in range(8)]
for l in open(outs):
    head, changed, isopen = l.rstrip('\n').split('|')
    h = head.split(); cid, end, end2 = h[1], h[2], h[3]; name = cid.rsplit('/', 1)[0]
    assert cid not in seen; seen.add(cid)
    code, si, u, post = want[cid]; pre = states[si]
    his = kv(changed); isopen = set(x for x in isopen.strip().split(',') if x)
    ours = dict(post)
    if plant and cid.endswith('/0') and 'rip' in ours: ours['rip'] = f"{int(ours['rip'], 16) ^ 1:016x}"
    refused = ours.pop('refused', '0') == '1'
    if end.startswith('stuck') or end in ('stop', 'resume'): c, why = end, end
    elif end != end2: c, why = 'the end is open', end + '/' + end2
    elif refused and end.startswith('raise'): c, why = 'both refuse', end
    elif refused: c, why = 'DIFFER', 'ours refuses'
    elif end.startswith('raise'): c, why = 'DIFFER', 'theirs ' + end
    else:
        uk = {x.split('.')[0] for x in u}
        bad = []
        for k in sorted(set(ours) | set(his)):
            if k in uk: continue
            a, b = ours.get(k, pre.get(k, '0' * 16)), his.get(k, pre.get(k, '0' * 16))
            if k == 'fptag': a, b = empty(a), empty(b)
            if a != b: bad.append(k + ('?' if k in isopen else ''))
        c, why = ('DIFFER', ','.join(bad)) if bad else ('agree', '')
        und['both undefined' if u and isopen else 'ours only' if u else 'theirs only' if isopen else 'neither'] += 1
    cls[c] += 1
    if c not in ('agree', 'both refuse'):
        by[name][c + ': ' + why] += 1; shown.setdefault((name, c + ': ' + why), (cid, code))
print('cases read', len(want), ' answered', len(seen), ' vectors', len({c.rsplit('/', 1)[0] for c in seen}))
assert sum(cls.values()) == len(seen)
if len(seen) != len(want): print('MISSING', sorted(set(want) - seen)[:10]); sys.exit(2)
for k, v in cls.most_common(): print(f'{v:7d}  {k}')
print('undefined results:', dict(und))
print('vectors with a case that does not agree:', len(by))
shape = collections.defaultdict(list)
for n, c in by.items():
    for w, k in c.items(): shape[w].append((n, k))
for w, ns in sorted(shape.items(), key=lambda x: -len(x[1])):
    e = shown[(ns[0][0], w)]
    print(f'  {len(ns):5d} vectors {sum(k for _, k in ns):6d} cases  {w[:110]}   first: {e[0]} {e[1]}   {" ".join(n for n, _ in ns[:8])}')
