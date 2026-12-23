"""Faults planted in the two scripts, each in a throwaway repository, the self-test run there; WORKERS side by side. usage: mut410i.py SCRATCH [WORKERS]"""
import subprocess,sys,os,glob,shutil,time,concurrent.futures as cf
L=sys.argv[1]; W=int(sys.argv[2]) if len(sys.argv)>2 else 8; V,F="scripts/vacuity_census.py","scripts/preflight_flags.py"
G=["git","-c","user.name=t","-c","user.email=t@example.invalid","-c","commit.gpgsign=false","-c","core.hooksPath=/dev/null"]
M=[("CONTROL, in a copy",V,None,None),("CONTROL, in a copy",F,None,None),
# the list's rows
("a used theorem keeps its row",V,' and r["uses"] == 0}\n    rows, declared','}\n    rows, declared'),
("a declared theorem keeps its row",V,"    open_ = idle - declared\n","    open_ = idle\n"),
("a declaration holds for a name",V,"    open_ = idle - declared\n","    open_ = {x for x in idle if x[0] not in unused}\n"),
("a declared bundle may have another body",V,'not declares(registry, b):\n            was = bl','b["bundle"] not in registry:\n            was = bl'),
("the nested arm excuses by name",V,'b.get("sampleNested", "")) for b in only\n                 if b["inhU"] == 0 and not declares(registry, b)','b.get("sampleNested", "")) for b in only\n                 if b["inhU"] == 0 and b["bundle"] not in registry'),
("the gated arm excuses by name",V,'b.get("sampleGated", "")) for b in only\n                 if b["inhU"] == 0 and not declares(registry, b)','b.get("sampleGated", "")) for b in only\n                 if b["inhU"] == 0 and b["bundle"] not in registry'),
("a bundle is declared and listed",V,"        elif declares(registry, b):","        elif False:"),
("a used theorem is said to be declared",V,"in declared & idle else why","in declared else why"),
("a declared bundle with another body is not said",V,'        elif not declares(registry, b):','        elif False:'),
("a row by the short name",V,'idle = {(r["name"], r["tyHash"])','idle = {(r["user"], r["tyHash"])'),
("a row exempts a statement",V,'(r["name"], r["tyHash"]) in bare and','(r["name"], r["tyHash"]) in open_ and r["tyHash"] not in {h for _n, h in rows} and'),
("a row exempts a name",V,'(r["name"], r["tyHash"]) in bare and','(r["name"], r["tyHash"]) in open_ and r["name"] not in listed and'),
("dead rows are not said",V,'(("baseline theorem", "stale_thms"), ','('),
("stale declarations are not said",V,'("DECLARED-UNUSED", "stale_unused"), ',''),
("stale open bundles are not said",V,'("DECLARED-OPEN", "stale_reg"),',''),
("stale listed bundles are not said",V,'("baseline bundle", "stale_bl"))',')'),
("dead rows are said, not counted",V,' + len(idle_rows) + len(added)\n',' + len(added)\n'),
("L is not in the verdict",V," L={len(idle_rows)}",""),
("the list's rows are not handed over",V,"bl_buns, unused, listed)","bl_buns, unused)"),
# the lists' one form
("any header",V,"    if not rows or tuple(rows[0]) != head:","    if not rows:"),
("an empty file is an empty list",V,"    if not rows or tuple(rows[0]) != head:","    if rows and tuple(rows[0]) != head:"),
("any number of cells",V,"if len(cells) != len(head) or not all(","if not all("),
("a cell may be anything",V,"if len(cells) != len(head) or not all(map(plain, head, cells)):","if len(cells) != len(head):"),
("a number may be a word",V,'if column in NUMBERS else','if False else'),
("a number may have two spellings",V,'"0|[1-9][0-9]*"','"[0-9]+"'),
("a cell need hold no word",V,'(?=.*[0-9A-Za-z])',''),
("a cell may be blank",V,'"(?=.*[0-9A-Za-z])[!-~]+( [!-~]+)*"','"[ -~]*"'),
("a space may stand at an end",V,'"(?=.*[0-9A-Za-z])[!-~]+( [!-~]+)*"','"[ -~]*[!-~][ -~]*"'),
("a cell may hold what is not ASCII",V,'"(?=.*[0-9A-Za-z])[!-~]+( [!-~]+)*"','"[^ \\s]+( [^ \\s]+)*"'),
*((f"{c} need be no number",V,f'"{c}"'+x,y) for c,x,y in (("theorems",', "bundles", "tyHash"','"bundles", "tyHash"'),("bundles",', "tyHash", "uses", "inhC"','"tyHash", "uses", "inhC"'),("tyHash",', "uses", "inhC", "bodyHash"}','"uses", "inhC", "bodyHash"}'),
   ("uses",', "inhC", "bodyHash"}','"inhC", "bodyHash"}'),("inhC",', "bodyHash"}','"bodyHash"}'))),("bodyHash need be no number",V,', "inhC", "bodyHash"}',', "inhC"}'),
("the modules by the old reader",V,'for m, r in list_at(prefix + "-modules.tsv", MODULES).items()}','for m, r in ((x["module"], x) for x in read_tsv(prefix + "-modules.tsv"))}'),
("a class that is not known is nothing",V,'        if r["class"] not in HYP_CLASSES:\n            unread','        if r["class"] == "FAIL":\n            unread'),
("prune takes the row of what can not be read",V,"sorted(rows - open_) if n not in dark]","sorted(rows - open_)]"),
("a declaration of what can not be read is dead",V,"sorted(declared - idle) if n not in dark]","sorted(declared - idle)]"),
("a restated row has a use",V,'"it has another statement here" if here[n] != h else ',''),
("a second row for one subject",V,"        if r[SUBJECT[home]] in out:","        if False:"),
# the ratchet
("a row's name may change",V,"            if r == was:",'            if r == was or home == BL_THMS and r["tyHash"] in {x["tyHash"] for x in old.values()}:'),
("a row's statement may change",V,"            if r == was:","            if r == was or home == BL_THMS and was:"),
("a new row is nothing",V,"            if r == was:","            if r == was or was is None:"),
("only the hash of a bundle is a pin",V,"            if r == was:",'            if r == was or was and home == BL_BUNS and r["bodyHash"] == was["bodyHash"]:'),
("a restated row is a re-pin",V,"            if home == BL_THMS or was is None:","            if was is None:"),
("growth is said, not counted",V,' + len(idle_rows) + len(added)\n',' + len(idle_rows)\n'),
("the lists of this checkout",V,"a.allow_repin, a.root) if a.base_ref","a.allow_repin) if a.base_ref"),
("no base, no question",V,'            raise ValueError(f"{rel} cannot be read at','            continue\n            raise ValueError(f"{rel} cannot be read at'),
("a re-pin is nothing",V,'            msg = f"{rel}: {name} re-pinned','            continue\n            msg = f"{rel}: {name} re-pinned'),
("a re-pin is never allowed",V,"            if allow_repin and other ==","            if False and other =="),
("--allow-repin lifts each cell",V,' and other == ["bodyHash"]:',':'),
("--allow-repin lifts the theorem list too",V,"            if home == BL_THMS or was is None:","            if was is None or home == BL_THMS and not allow_repin:"),
("--allow-repin lifts everything",V,"    return added\n\n\ndef witness_template","    return [] if allow_repin else added\n\n\ndef witness_template"),
("a changed body is not seen",V,'            elif was["bodyHash"] != str(','            elif False and was["bodyHash"] != str('),
# is it a census of this whole tree
("nobody asks whether it is this tree",V,"    if why:\n        print(f\"vacuity gate: UNMEASURED: {why}\")\n        return 2","    if why:\n        print(why)"),
("a part is enough",V,"    if walked != files:","    if not walked <= files:"),
("more than the tree is fine",V,"    if walked != files:","    if not files <= walked:"),
("the rows are not counted",V,'        if collections.Counter(r["module"] for r in table) !=','        if False and collections.Counter(r["module"] for r in table) !='),
("an empty table is fine",V,"        if not table:","        if False:"),
("folders are not looked into",V,'glob.glob(f"{lib}/**/*.lean", root_dir=root, recursive=True)','glob.glob(f"{lib}/*.lean", root_dir=root)'),
("a library's own file is left out",V,'for f in [f"{lib}.lean", *glob','for f in [*glob'),
("two libraries are enough",V,"files = [f for lib in CORPUS for f","files = [f for lib in CORPUS[::2] for f"),
# prune, and an adoption
("prune takes any census",V,"        if why:\n            raise ValueError(why)","        if False:\n            raise ValueError(why)"),
("prune drops the comments",V,'.split("\\t")) not in dead]','.split("\\t")) not in dead and ln[0] != "#"]'),
("prune does not ask the declared",V,"set(), {}, {}, unused, listed)","set(), {}, {}, {}, listed)"),
("an adoption lists the used",V,'for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0), key','for r in thms if r["class"] in HYP_CLASSES), key'),
("an adoption lists short names",V,'rows = sorted(((r["tyHash"], r["name"]) for r','rows = sorted(((r["tyHash"], r["user"]) for r'),
# the verdict
("a failing gate ends with 1",V,"        print(f\"vacuity gate: UNMEASURED: the gate itself failed: {type(e).__name__}: {e}\")\n        return 2","        return 1"),
("no nested and no gated arm",V,"    print_nested(head_buns, registry, bl_nested, nested_path)\n    print_gated(head_buns, registry, bl_gated, gated_path)\n    verdict = ","    verdict = "),
("an arm after the verdict",V,"    return 0 if (nred == 0 or a.report_only) else 1\n","    print_nested(head_buns, registry, bl_nested, nested_path)\n    return 0 if (nred == 0 or a.report_only) else 1\n"),
("the nested list read late",V,"bl_nested, bl_gated = read_bl_nested(nested_path), read_bl_gated(gated_path)","bl_nested, bl_gated = None, None"),
("quoting back",V,', quoting=csv.QUOTE_NONE))\n\n\ndef read_census','))\n\n\ndef read_census'),
("a lost header is not named",V,"{f'a table has no column {e}' if isinstance(e, KeyError) else e}","{e}"),
("a restated theorem reads new",V,'if r["name"] in listed','if False'),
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
    n,f,a,b=M[k]; d=os.path.join(L,"m410e_%d"%k); shutil.rmtree(d,ignore_errors=True); os.makedirs(d+"/Tests"); [open(os.path.join(d,x),"w").close() for x in ()]; [shutil.copytree(x,os.path.join(d,x),ignore=shutil.ignore_patterns("__pycache__")) for x in ("scripts",".github")]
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
