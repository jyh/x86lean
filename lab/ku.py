import json, os, sys
sys.path.insert(0, "scripts"); import ku_delta as k
mods = ["Tests.TheoremsUsed2", "Tests.TheoremsUsed3", "Tests.TheoremsUsed4", "Tests.Logic"]; wt = os.path.abspath(".")
print("LEG", json.dumps(k.ku_of(wt, mods, build=k.shard_build(wt, mods))))
