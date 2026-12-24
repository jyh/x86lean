# D735, P3: the count of PSLLW by a register cut to 63 bits, in the source of a throwaway checkout; three readings of `count_with_bit_63`.
#   today   the model as it is, Tests/Numbers.lean as it is: no error (the control: the file elaborates over X86.Semantics alone)
#   cut     the model cut, the same file: an error, and every error stands inside `count_with_bit_63`
#   before  the model cut, the file of f4bef5cf (the word is 0x8000): no error, so that theorem could not fail to the left
import re, subprocess, sys
P, Q = 'X86/Semantics.lean', 'Tests/Numbers.lean'
A = '        let cnt := ((s.getXmm src).setWidth 64).toNat\n        (s.setXmm dst (vshiftApply op w (s.getXmm dst) cnt)).setRip nr'
B = A.replace('((s.getXmm src).setWidth 64).toNat', '(match op with | .sll => ((s.getXmm src).setWidth 63).toNat | _ => ((s.getXmm src).setWidth 64).toNat)')
def file(ref):
    t = subprocess.run(['git', 'show', f'{ref}:{Q}'], capture_output=True, text=True, check=True).stdout
    assert t.startswith('import X86\n'); return 'import X86.Semantics\n' + t[len('import X86\n'):]
def read(name, ref):
    b = subprocess.run(['lake', 'build', 'X86.Semantics'], capture_output=True, text=True)
    if b.returncode: print((b.stdout + b.stderr)[-3000:]); sys.exit(f'{name}: X86.Semantics DID NOT BUILD')
    t = file(ref); open('N.lean', 'w', encoding='utf-8').write(t); L = t.split('\n')
    r = subprocess.run(['lake', 'env', 'lean', 'N.lean'], capture_output=True, text=True); o = r.stdout + r.stderr
    at = [int(m[1]) for m in re.finditer(r'^N\.lean:(\d+):\d+: error', o, re.M)]
    # the declaration an error stands in: the nearest `theorem` or `def` at or above its line
    who = [next((L[k].split()[1] for k in range(n - 1, -1, -1) if re.match(r'(theorem|def) ', L[k])), '?') for n in at]
    n = sum(1 for x in L if x.startswith('theorem ')); print(f'{name}: rc {r.returncode}, {n} theorems, errors {len(at)} in {sorted(set(who))}'); print(o[:1200])
    return r.returncode, sorted(set(who))
s = open(P, encoding='utf-8').read(); assert s.count(A) == 1, s.count(A)
one = read('today', sys.argv[1]); open(P, 'w', encoding='utf-8').write(s.replace(A, B)); two = read('cut', sys.argv[1]); three = read('before', 'f4bef5cf')
ok = one == (0, []) and two[0] != 0 and two[1] == ['count_with_bit_63'] and three == (0, []); print('P3', 'HELD' if ok else 'NOT HELD', one, two, three); sys.exit(not ok)
