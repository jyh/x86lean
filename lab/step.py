"""The text of ci.yml's vacuity step, as GitHub hands it to bash."""
y = open(".github/workflows/ci.yml", encoding="utf-8").read()
i = y.index("        id: vacuity")
t = y[y.index("        run: |\n", i) + 15:y.index("      - name: Upload the vacuity census tables")]
print("\n".join(l[10:] for l in t.split("\n")))
