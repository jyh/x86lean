"""Faults planted in the two scripts, each in a throwaway repository, the self-test run there; WORKERS side by side. usage: mut410e.py SCRATCH [WORKERS]"""
import subprocess,sys,os,glob,shutil,time,concurrent.futures as cf
L=sys.argv[1]; W=int(sys.argv[2]) if len(sys.argv)>2 else 8; V,F="scripts/vacuity_census.py","scripts/preflight_flags.py"
G=["git","-c","user.name=t","-c","user.email=t@example.invalid","-c","commit.gpgsign=false","-c","core.hooksPath=/dev/null"]
M=[("CONTROL, in a copy",V,None,None),("CONTROL, in a copy",F,None,None),
# the list's rows
("a used theorem keeps its row",V,'        if r["class"] in HYP_CLASSES and r["uses"] == 0:\n            idle.setdefault(r["tyHash"]','        if r["class"] in HYP_CLASSES:\n            idle.setdefault(r["tyHash"]'),
("a row exempts a statement",V,'r["name"] not in has_row and','r["tyHash"] not in {h for h, _n in listed} and'),
("a row stands for two",V,'if r["name"] not in has and (r["user"]','if (r["user"]'),
("no name first",V,"for by_name in (True, False):","for by_name in (False,):"),
("no rename",V,"for by_name in (True, False):","for by_name in (True,):"),
("a name alone is enough",V,'idle.get(h, []) if r["name"]','sum(idle.values(), []) if r["name"]'),
("dead rows are not said",V,'(("baseline theorem", "stale_thms"), ','('),
("stale declarations are not said",V,'("DECLARED-UNUSED", "stale_unused"), ',''),
("stale open bundles are not said",V,'("DECLARED-OPEN", "stale_reg"),',''),
("stale listed bundles are not said",V,'("baseline bundle", "stale_bl"))',')'),
("dead rows are said, not counted",V,' + len(v["unread"]) + len(idle_rows)',' + len(v["unread"])'),
("L is not in the verdict",V," L={len(idle_rows)}",""),
("both reasons read alike",V,"if h in here else 'no theorem here","if True else 'no theorem here"),
("the list's rows are not handed over",V,"bl_buns, unused, listed)","bl_buns, unused)"),
("a row without a name",V,"    if not all(h and n for h, n in rows):","    if False:"),
# the ratchet
("rows are not counted",V,'            if old[ln.split("\\t")[0]] < 0:','            if ln.split("\\t")[0] not in old:'),
("growth is said, not counted",V,"        nred += len(added)\n","        nred += 0\n"),
("the lists of this checkout",V,"a.allow_repin, a.root)","a.allow_repin)"),
("a re-pin is nothing",V,"                    if was and now != was:","                    if False:"),
("a blank is no re-pin",V,"                    if was and now != was:","                    if was and now and now != was:"),
("a re-pin is never allowed",V,"                        if allow_repin:","                        if False:"),
("the column may go",V,'            if "bodyHash" in ohdr and "bodyHash" not in nhdr and len(new) > 1:','            if False:'),
("any spelling of the column",V,'"bodyHash" not in nhdr and','"bodyhash" not in [x.lower() for x in nhdr] and'),
("--allow-repin lifts everything",V,"    return added\n\n\ndef witness_template","    return [] if allow_repin else added\n\n\ndef witness_template"),
("a changed body is not seen",V,'            elif (listed.get("bodyHash") or "") not in ("", str(b.get("bodyHash", ""))):','            elif False:'),
("a deleted list is fine",V,'            added.append(f"{os.path.relpath(path, root)}: cannot be read ({e})")','            pass'),
# the floor
("no floor",V,"    if why:\n        print(f\"vacuity gate: UNMEASURED: {why}\")\n        return 2","    if why:\n        print(why)"),
("a third is enough",V,"held * 2 >= len(names)","held * 3 >= len(names)"),
("all of them are asked",V,"held * 2 >= len(names)","held >= len(names)"),
("no name is no question",V,"if head_thms and head_buns and names and held","if head_thms and head_buns and held"),
("no bundles is no question",V,"if head_thms and head_buns and names","if head_thms and names"),
("the uses files are not read",V,'"TheoremsUsed*.lean")):\n        with','"NoSuch*.lean")):\n        with'),
("the list names nothing",V,"    out = {last(n) for _h, n in listed}\n","    out = set()\n"),
("no lemma",V,"(?:theorem|lemma)\\s+(\\S+)_","(?:theorem)\\s+(\\S+)_"),
("no witness",V,"_(?:used|witness)\\b","_(?:used)\\b"),
("an adoption lists the used",V,'for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0), key','for r in thms if r["class"] in HYP_CLASSES), key'),
("an adoption lists a statement once",V,'    rows = sorted(((r["tyHash"], r["user"]) for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0), key=lambda t: (t[1], t[0]))','    rows = sorted({t[0]: t for t in ((r["tyHash"], r["class"]) for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0)}.values())'),
# prune
("prune takes any census",V,"        if why:\n            raise ValueError(why)","        if False:\n            raise ValueError(why)"),
("prune takes both of two rows",V,"            dead[key] -= 1\n","            pass\n"),
("prune drops the comments",V,"        if dead[key]:\n","        if dead[key] or ln[0] == '#':\n"),
# the verdict
("a failing gate ends with 1",V,"        print(f\"vacuity gate: UNMEASURED: the gate itself failed: {type(e).__name__}: {e}\")\n        return 2","        return 1"),
("no nested and no gated arm",V,"    print_nested(head_buns, registry, bl_nested, nested_path)\n    print_gated(head_buns, registry, bl_gated, gated_path)\n    verdict = ","    verdict = "),
("an arm after the verdict",V,"    return 0 if (nred == 0 or a.report_only) else 1\n","    print_nested(head_buns, registry, bl_nested, nested_path)\n    return 0 if (nred == 0 or a.report_only) else 1\n"),
("the nested list read late",V,"bl_nested, bl_gated = read_bl_nested(nested_path), read_bl_gated(gated_path)","bl_nested, bl_gated = None, None"),
("quoting back",V,', quoting=csv.QUOTE_NONE))\n\n\ndef read_census','))\n\n\ndef read_census'),
("a declared theorem is a finding",V,' and r["name"] not in unused:',':'),
("a second declaration",V,"if name in out or None in r","if None in r"),
("a cell too many",V,"or None in r or None in r.values()","or None in r.values()"),
("a cell too few",V,"or None in r or None in r.values()","or None in r"),
("a lost header is not named",V,"{f'a table has no column {e}' if isinstance(e, KeyError) else e}","{e}"),
("a restated theorem reads new",V,'if r["user"] in bl_names','if False'),
("the base census is not united",V,'            ref = {r["tyHash"] for r in base_thms}\n','            ref = set()\n'),
# the workflow
("the file's keys are not asked",F,'("the file", doc, TOP_KEYS), ','("the file", {}, TOP_KEYS), '),
("the job's keys are not asked",F,'("the build job", job, JOB_KEYS))','("the build job", {}, JOB_KEYS))'),
("a step's keys are not asked",F,"        if extra:\n","        if False:\n"),
("a step may name its shell",F,'STEP_KEYS = {','STEP_KEYS = {"shell", '),
("a step may be soft",F,'STEP_KEYS = {','STEP_KEYS = {"continue-on-error", '),
("a job may wait for another",F,'JOB_KEYS = {','JOB_KEYS = {"needs", '),
("the file may set defaults",F,'TOP_KEYS = {','TOP_KEYS = {"defaults", '),
("a key may stand twice",F,"            if len(out) != len(node.value):","            if False:"),
("YAML 1.1's values",F,"class Text(yaml.BaseLoader):","class Text(yaml.SafeLoader):"),
("every action may be soft",F,'if str(st.get("uses")).startswith(UPLOAD) else','if "uses" in st else'),
("no action may be soft",F,'UPLOAD_KEYS if str(st.get("uses")).startswith(UPLOAD) else STEP_KEYS','STEP_KEYS'),
("the upload may run something",F,'"continue-on-error", "uses", "with"}','"continue-on-error", "uses", "with", "run"}'),
("no parser, no question",F,'return [("UNREAD", "ci.yml", "no YAML parser here','return [] and [("UNREAD", "ci.yml", "no YAML parser here'),
("what does not parse is fine",F,'return [("UNREAD", "ci.yml", "not read as a workflow','return [] and [("UNREAD", "ci.yml", "not read as a workflow'),
("LOW-1: the count asks again",F,'(0 if unread else len(commands(yml)))','(len(commands(yml)))'),
("a step need be no mapping",F," or not all(isinstance(st, dict) for st in job[\"steps\"])",""),
("a skipped command is not said",F,'                    rows.append(("SKIP", c, SKIPS[c]))\n','                    pass\n')]
def go(k):
    n,f,a,b=M[k]; d=os.path.join(L,"m410e_%d"%k); shutil.rmtree(d,ignore_errors=True); os.makedirs(d+"/Tests"); [shutil.copytree(x,os.path.join(d,x),ignore=shutil.ignore_patterns("__pycache__")) for x in ("scripts",".github")]
    for x in ["lakefile.toml","lean-toolchain",*glob.glob("Tests/TheoremsUsed*.lean")]: shutil.copy(x,os.path.join(d,x))
    t=open(f,encoding="utf-8").read()
    if a is not None:
        assert t.count(a)==1,(n,t.count(a)); open(os.path.join(d,f),"w",encoding="utf-8").write(t.replace(a,b))
    for c in (["init","-q"],["add","-A"],["commit","-q","-m","x"]): subprocess.run(G+["-C",d]+c,check=True,capture_output=True)
    r=subprocess.run(["nice","-n","10",sys.executable,f,"selftest" if f==V else "--selftest"],cwd=d,capture_output=True,text=True); shutil.rmtree(d)
    bad=[x for x in r.stdout.splitlines() if x.startswith("SELFTEST FAIL") or "⛔ " in x and "selftest" not in x]
    return n,r.returncode,len(bad),(bad or [r.stderr.strip()[-150:]])[0][:170]
if __name__=="__main__":
    t0=time.time()
    with cf.ThreadPoolExecutor(W) as ex: res=list(ex.map(go,range(len(M))))
    for r in res: print("%s %-36s rc %d · %d · %s"%(("GREEN" if r[1]==0 else "red  "),*r))
    print("faults",len([m for m in M if m[2]]),"| green:",[r[0] for r in res if r[1]==0],"| %.0f s"%(time.time()-t0)); sys.exit(0 if [r[0] for r in res if r[1]==0]==["CONTROL, in a copy"]*2 else 1)
