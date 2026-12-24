# legs-735 (row 458): the pins of every test module in N shards, the cases of the differential in 4 jobs of 4 processes; over the moved numbers. usage: mk735.py ROOT N
import glob, os, re, sys, yaml
R, N = sys.argv[1], int(sys.argv[2]); L = R + "/lab"
mods = sorted("Tests." + os.path.basename(p)[:-5] for p in glob.glob(R + "/Tests/*.lean"))
nm = lambda m: "T_" + m.replace(".", "_")
w = {m: sum(1 for _ in open(R + "/" + m.replace(".", "/") + ".lean", encoding="utf-8")) + 150 for m in mods}
bins = [[0, []] for _ in range(N)]
for m in sorted(mods, key=lambda m: -w[m]): b = min(bins, key=lambda b: b[0]); b[0] += w[m]; b[1].append(m)
assert sorted(sum((b[1] for b in bins), [])) == mods
for p in glob.glob(L + "/Pins/*.lean") + glob.glob(L + "/Shard[0-9]*.lean"): os.remove(p)
for m in mods: open(f"{L}/Pins/{m.replace('.', '_')}.lean", "w").write(f"import Model\nimport Moved.Gen\nimport {m}\nset_option compiler.extract_closed false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ngen_pins {m} as {nm(m)}\n")
main = lambda ms: "".join(f"import Pins.{m.replace('.', '_')}\n" for m in ms) + "import Moved.Drive\nunsafe def main (args : List String) : IO UInt32 := Moved.drivePins [" + ", ".join(f'("{m}", {nm(m)})' for m in ms) + "] Mv.siteRows args\n"
lake = open(R + "/lakefile.toml", encoding="utf-8").read().split("\n# LAB (row 4")[0] + '\n# LAB (row 458): the numbers of the model, moved in the model. Never on the stack.\n[[lean_lib]]\nname = "Moved"\nsrcDir = "lab"\nglobs = ["Moved.+", "Model", "Cases", "CaseCopies", "Pins.+"]\n'
for n, r in [("runcases", "RunCases"), ("shardnear", "ShardNear")] + [(f"shard{i}", f"Shard{i}") for i in range(N)]: lake += f'\n[[lean_exe]]\nname = "{n}"\nroot = "{r}"\nsrcDir = "lab"\n'
for i, (_, ms) in enumerate(bins): open(f"{L}/Shard{i}.lean", "w").write(main(ms))
open(R + "/lakefile.toml", "w", encoding="utf-8").write(lake)
ELAN = 'curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none; echo "$HOME/.elan/bin" >> "$GITHUB_PATH"'
def job(name, ks, build, before, cmd): return f"""  {name}:
    runs-on: ubuntu-latest
    timeout-minutes: 150
    strategy:
      fail-fast: false
      matrix: {{ k: {ks} }}
    steps:
      - uses: actions/checkout@v4
        with: {{ persist-credentials: false, fetch-depth: 1 }}
      - run: {ELAN}
      - run: time lake build {build} > build.txt 2>&1 || {{ grep -aE 'error' -A9 build.txt | cut -c1-400 | head -80; exit 1; }}
      - run: grep -aE 'theorems .* pins|sites [0-9]+' build.txt | cut -c1-300
{before}      - run: |
          for j in 0 1 2 3; do python3 lab/drive.py o$j.txt 90 {cmd} & done; wait
          grep -ahE '^(CONTROL|END|STOPPED|SKIPPED|PROCESS)' o?.txt | cut -c1-300; grep -avhE '^(CONTROL|END|STOPPED|SKIPPED|PROCESS|PINS|CASES)' o?.txt | sort | uniq -c | sort -rn | cut -c1-200 | head -5
          test $(cat o?.txt | grep -c '^PROCESS rc 0') = 4
      - uses: actions/upload-artifact@v4
        if: always()
        with: {{ name: '{name}-${{{{ matrix.k }}}}', path: 'o?.txt', retention-days: 14 }}
"""
Y = f"""name: legs-735

# D713 (row 458): each number of the model that no comparison reads, moved in a compiled copy of it, asked by the pins of every test module and by the cases of the differential. Never merged.
on:
  push:
    branches: ['paris/legs-735']
permissions:
  contents: read
jobs:
""" + job("pins", list(range(N)), "shard${{ matrix.k }}", "", ".lake/build/bin/shard${{ matrix.k }} --shard $j 4 --stop 1") + job("cases", [0, 1, 2, 3], "x86lean-diff runcases", "      - run: lake env .lake/build/bin/x86lean-diff declared declared.txt\n", ".lake/build/bin/runcases declared.txt --shard $((4 * ${{ matrix.k }} + j)) 16 --stop 1")
open(R + "/.github/workflows/legs-735.yml", "w").write(Y); print(list(yaml.safe_load(Y)["jobs"]), "modules", len(mods), "shards", [(k, len(ms)) for k, ms in bins])
