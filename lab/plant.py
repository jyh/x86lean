"""Wrong values in the uses that row 411 changed after its read, one at a time: Lean must refuse each, at that theorem. Four files side by side at most."""
import concurrent.futures as cf, os, re, subprocess, sys
P = [("Tests/TheoremsUsed2.lean", "sha256rnds2_reads_xmm0_low_used", "8C08400107 :=", "8C08400106 :="), ("Tests/TheoremsUsed2.lean", "sha_msg_ignores_xmm0_used", "2 9 = 0x04008004080100030600C00204008001", "2 9 = 0x04008004080100030600C00204008000"),
     ("Tests/TheoremsUsed3.lean", "sha256msg1_reads_src2_low_used", "0x100000002 0 = 0x04008004080100030600C00204008001", "0x100000002 0 = 0x14008004080100030600C00204008001"), ("Tests/TheoremsUsed3.lean", "sha256msg2_reads_src2_high_used", "0 = 0x980140F55400A08C0003C00200022001", "0 = 0x980140F55400A08C0003C00200022000"),
     ("Tests/TheoremsUsed3.lean", "sha256msg1_reads_src2_low_used", "shaA 0x100000002 2 0", "shaA 0x100000002 3 0"),
     ("Tests/TheoremsUsed4.lean", "runP_safe_used", "(runP one 3 u).regs.get .rax = 12", "(runP one 3 u).regs.get .rax = 13"), ("Tests/TheoremsUsed4.lean", "read_of_agreeOutside_disjoint_used", "low2.read 0x2000 = 7", "low2.read 0x2000 = 8"),
     ("Tests/TheoremsUsed4.lean", "read_of_agreeOutside_disjoint_used", "low2.read 0xFF0 = 2", "low2.read 0xFF0 = 0"), ("Tests/TheoremsUsed4.lean", "read_of_agreeOutside_disjoint_used", "low1.write 0xFF0 2", "low1.write 0x2000 2"),
     ("Tests/TheoremsUsed4.lean", "runP_safe_used", "  runP_safe one (·.regs = u.regs)", "  runP_safe one (·.rip = u.rip)"),
     ("Tests/Logic.lean", "hyps_default", "loaded_empty _", "holdsBytes_nil _ _")]
def go(k):
    f, name, a, b = P[k]; t = open(f, encoding="utf-8").read(); assert t.count(a) == 1, (name, t.count(a), a); q = f"LabPlant{k}.lean"; open(q, "w", encoding="utf-8").write(t.replace(a, b))
    r = subprocess.run(["lake", "env", "lean", q], capture_output=True, text=True); out = r.stdout + r.stderr; L = t.replace(a, b).split("\n"); hit = set()
    for m in re.finditer(re.escape(q) + r":(\d+):\d+: error", out):
        i = int(m[1]) - 1
        while i >= 0 and not re.match(r"(theorem|def|abbrev) ", L[i]): i -= 1
        hit.add(L[i].split()[1])
    return name, b[:44], r.returncode, sorted(hit), name in hit
with cf.ThreadPoolExecutor(4) as ex: R = list(ex.map(go, range(len(P))))
for r in R: print("PLANT", "red  " if r[4] else "GREEN", *r[:4], sep=" | ")
print("PLANTS red at their own theorem:", sum(r[4] for r in R), "of", len(R)); sys.exit(0 if all(r[4] for r in R) else 1)
