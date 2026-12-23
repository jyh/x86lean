import sys
for f in sys.argv[1:]:
    L = open(f, encoding="utf-8").read().split("\n")
    L.insert(1, 'if __name__ == "__main__" and "--check" in __import__("sys").argv: raise SystemExit("planted red")')
    open(f, "w", encoding="utf-8").write("\n".join(L))
