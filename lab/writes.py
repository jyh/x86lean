import collections, sys
c = collections.Counter(); n = 0
for ln in open(sys.argv[1], encoding="utf-8", errors="replace"):
    p, _, e = ln.rstrip("\n").rpartition(" "); n += 1
    if "__pycache__" not in p and "/.git/" not in p: c[p] += "CREATE" in e or "MOVED_TO" in e
print(n, "events;", len(c), "paths outside __pycache__ and .git;", sum(v > 1 for v in c.values()), "made more than once")
for p in sorted(c, key=lambda p: (-c[p], p))[:60]: print("  ", c[p], p)
