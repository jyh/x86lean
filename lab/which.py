import re, sys
# the theorems of the files that a build log calls red, and nothing else
log = open(sys.argv[1], encoding="utf-8", errors="replace").read(); got = set()
for f, n in re.findall(r"error: ([\w/]+\.lean):(\d+):", log):
    ls = open(f, encoding="utf-8").read().split("\n")[:int(n)]
    got.add(f + " " + next((m.group(1) for m in (re.match(r"(?:theorem|def|example) ?(\S*)", x) for x in reversed(ls)) if m), "?"))
print("RED:", sorted(got) or "nothing named"); print("tagged errors", len(re.findall(r"(?m)^error", log)))
