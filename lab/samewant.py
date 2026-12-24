# Row 472: the moved models of D713's table by the numbers of this build. usage: samewant.py SITES OUTDIR -> want.txt (one number a line), map.tsv (number, old site, way, group, module, definition, kind, number moved, reason)
import sys, random, os
sites, out = sys.argv[1:3]; here = os.path.dirname(os.path.abspath(__file__))
tab = [l.rstrip('\n').split('\t') for l in open(here + '/READ-NUM-2026-12-23.tsv', encoding='utf-8') if l[0].isdigit()]
old = list(dict.fromkeys((int(r[0]), r[3], r[4], r[5]) for r in tab))
new = [l.rstrip('\n').split('\t') for l in open(sites, encoding='utf-8') if l.startswith('SITE\t')]
N = [(int(c[1]), c[3].split('.0.')[-1].removeprefix('X86.'), c[4], c[5]) for c in new]
key = lambda x: (x[1], x[2], x[3].replace('\u21a6', '=>')[:36])   # one build prints fun x => and the other its arrow
if len(old) != len(N): raise SystemExit(f'{len(old)} sites in the table, {len(N)} in the build')
M, j = {}, 0
for o in old:
    if key(N[j]) != key(o): raise SystemExit('no place for %r: %r stands there' % (o, N[j]))
    M[o[0]] = N[j][0]; j += 1
rows = {c: [r for r in tab if r[8] == c] for c in ('same', 'GAP', 'seen')}
pick = random.Random(472).sample(rows['seen'], 400)
with open(out + '/map.tsv', 'w', encoding='utf-8') as f, open(out + '/want.txt', 'w') as g:
    for grp, rs in (('same', rows['same']), ('GAP', rows['GAP']), ('seen', pick)):
        for r in rs:
            e = M[int(r[0])] + (r[1] == 'out'); g.write(f'{e}\n'); f.write('\t'.join([str(e), r[0], r[1], grp] + r[2:6] + [r[9]]) + '\n')
print('sites', len(N), 'mapped', len(M), {c: len(rows[c]) for c in rows})
