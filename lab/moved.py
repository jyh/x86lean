# D730, P4: one number of the model moved, in the source, and the emission beside the one of the model of today: which cases see it, new or old. usage: moved.py SITE
# A case sees it when a field differs that neither record calls undefined. The proofs are left out of the build: some of them say the number.
import collections, json, subprocess, sys
MOVES = {
 '131': ('X86/Semantics.lean', '(s.setMm dst ((s.readMem sz a).setWidth 64)).setRip nr', '(s.setMm dst ((s.readMem sz a).setWidth 64 &&& 0x7FFFFFFFFFFFFFFF)).setRip nr'),
 '175': ('X86/Semantics.lean', '        let cnt := ((s.getXmm src).setWidth 64).toNat\n        (s.setXmm dst (vshiftApply op w (s.getXmm dst) cnt)).setRip nr', '        let cnt := ((s.getXmm src).setWidth 64 &&& 0x7FFFFFFFFFFFFFFF).toNat\n        (s.setXmm dst (vshiftApply op w (s.getXmm dst) cnt)).setRip nr'),
 '341': ('X86/Flags.lean', 'decide (2 ^ sz.bits ≤ Value.uval sz a + Value.uval sz b + (if cin then 1 else 0))', 'decide (2 ^ sz.bits ≤ Value.uval sz a + Value.uval sz b + (if cin then 2 else 0))'),
 '2085': ('X86/SoftFloat.lean', "(if qn' == 2 ^ (f.mw + 1) then f.mw + 1 else f.mw)", "(if qn' == 2 ^ (f.mw + 1) then f.mw + 2 else f.mw)"),
 '3499': ('X86/State.lean', '  else if (fl ||| fl >>> 12) &&& ~~~(s.mxcsr >>> 7) &&& 0x3F#32 != 0#32 then', '  else if (fl ||| fl >>> 12) &&& ~~~(s.mxcsr >>> 7) &&& 0x3E#32 != 0#32 then'),
}
site = sys.argv[1]; p, a, b = MOVES[site]; OLD = json.load(open('lab/old_counts.json'))
if site == '3499':      # `withSimd_sticky`, a theorem beside the definition, says the same mask and fails when the number moves; it is set aside, for the cases are asked here
    t = open(p, encoding='utf-8').read(); q = '  simp only [withSimd, hs, h, BitVec.or_zero]\n'; assert t.count(q) == 1; open(p, 'w', encoding='utf-8').write(t.replace(q, '  sorry\n'))
u = open('X86.lean').read()
for m in ('Theorems', 'Program', 'Logic', 'Effects'): assert u.count(f'import X86.{m}\n') == 1; u = u.replace(f'import X86.{m}\n', '')
open('X86.lean', 'w').write(u)
def build(out):
    r = subprocess.run(['lake', 'build', 'x86lean-diff'], capture_output=True, text=True)
    if r.returncode: print((r.stdout + r.stderr)[-3000:]); sys.exit(f'{site}: {out} DID NOT BUILD')
    subprocess.run(['.lake/build/bin/x86lean-diff', 'emit', out], check=True, stdout=subprocess.DEVNULL)
build('today.txt'); s = open(p, encoding='utf-8').read(); assert s.count(a) == 1, (site, s.count(a)); open(p, 'w', encoding='utf-8').write(s.replace(a, b)); build('moved.txt')
def cases(f):
    c = None
    for l in open(f, encoding='utf-8'):
        if l.startswith('CASE '):
            if c: yield c
            c = [l]
        else: c.append(l)
    yield c
n = 0; seen = {'new': collections.Counter(), 'old': collections.Counter()}; fields = collections.Counter(); und = 0
for x, y in zip(cases('today.txt'), cases('moved.txt'), strict=True):
    n += 1; assert x[0] == y[0]
    if x == y: continue
    g = lambda c, h: next((l.split()[1:] for l in c if l.startswith(h + ' ')), [])
    U = set(','.join(g(x, 'UNDEF') + g(y, 'UNDEF')).split(',')); P, Q = (dict(t.split('=', 1) for t in g(c, 'POST') if '=' in t) for c in (x, y))
    d = {k for k in P.keys() | Q.keys() if P.get(k) != Q.get(k)} - U
    if not d: und += 1; continue
    v, i = x[0].split()[1][3:].split('/'); seen['new' if int(i) >= OLD.get(v, 0) else 'old'][v] += 1; fields.update(d)
print(f'SITE {site}: {n} cases; seen by {sum(seen["new"].values())} new cases of {len(seen["new"])} vectors and {sum(seen["old"].values())} older ones; differ in undefined fields alone: {und}; fields {dict(fields.most_common(6))}')
for k in seen: print(' ', k, dict(sorted(seen[k].items())))
ok = bool(seen['new']) and not seen['old']; print('P4', site, 'HELD' if ok else 'NOT HELD'); sys.exit(not ok)
