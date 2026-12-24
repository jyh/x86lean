import sys
M = {'wrap': ('if w ≤ k then', 'if w < k then', 2), 'late': ('if f.mw ≤ k then', 'if f.mw ≤ k + 1 then', 3)}
a, b, n = M[sys.argv[1]]
p = "X86/SoftFloat.lean"; t = open(p, encoding="utf-8").read()
assert t.count(a) == n, (t.count(a), n)
open(p, "w", encoding="utf-8").write(t.replace(a, b)); print("moved", n, "places:", a, "->", b)
