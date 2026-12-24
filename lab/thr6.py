# Row 450: a rule that a row file takes from ANOTHER row file, its limits moved by a step, asked over THIS file's rows (D686 asked the other file's).
# usage: thr6.py W OUT WORKERS name[:chunks] ...   Sites and moves are thr5.py's, const and var both. A move swaps the code of one top-level function of the module it stands in.
import ast, collections, contextlib, io, json, multiprocessing as mp, os, signal, sys, time, types
W, OUT, NW = sys.argv[1], sys.argv[2], int(sys.argv[3]); H = W + "/hwprobe"
sys.path[:0] = [H, W + "/scripts"]; sys.dont_write_bytecode = True; os.chdir(W); BUDGET = int(os.environ.get("BUDGET", "50"))
src5 = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "thr5.py"), encoding="utf-8").read()
a, b = src5.index("SKIP = {"), src5.index("def load("); c, d = src5.index("def sites("), src5.index("def one(")
MODE = "const"; exec(src5[a:b]); exec(src5[c:d]); SKIP -= {"build"}
class Late(Exception): pass
def alarm(*_): raise Late()
def quiet(f, *x):
    with contextlib.redirect_stdout(io.StringIO()): return f(*x)
def clear():
    for x in list(sys.modules.values()):
        if (getattr(x, "__file__", None) or "").startswith(H):
            for g in list(vars(x).values()):
                if hasattr(g, "cache_clear"): g.cache_clear()
def build(m):
    """What the file wants: what `build` returns AND every list of rows that it fills (88 of 96 return nothing: the first form of this drive compared None with None)."""
    clear(); r = quiet(m.build)
    return repr((r, [(k, v) for k, v in sorted(vars(m).items()) if "ROWS" in k and isinstance(v, (list, dict))]))
BOOM = (lambda *a, **k: 1 // 0).__code__
def one(job):
    global MODE
    import importlib
    nm, ch, nc = job; me = f"{H}/mk_{nm}_rows.py"; t0 = time.time(); before = set(sys.modules)
    try:
        m = quiet(importlib.import_module, f"mk_{nm}_rows"); base = build(m)
        M = sys.monitoring; got = collections.defaultdict(set); M.use_tool_id(3, "thr6")
        def f(code, line):
            if code.co_filename.startswith(H) and code.co_filename != me: got[code.co_filename].add(line)
            return M.DISABLE
        M.register_callback(3, M.events.LINE, f); M.set_events(3, M.events.LINE); same = build(m) == base; M.set_events(3, 0); M.free_tool_id(3)
        assert same, "the rows are not the same twice"
    except BaseException as e: return dict(name=nm, chunk=ch, error=repr(e)[:200])
    S = []
    mods = {os.path.abspath(x.__file__): x for x in list(sys.modules.values()) if getattr(x, "__file__", None)}
    for p in sorted(got):
        tree = ast.parse(open(p, encoding="utf-8").read())
        for MODE in ("const", "var"): S += [(p, tree, *s) for s in sites(tree, got[p])]
    r = collections.Counter(); un = []; dead = []; t1 = time.time(); signal.signal(signal.SIGALRM, alarm); src = {p: open(p, encoding="utf-8").read().split("\n") for p in got}
    live = {}
    def reached(p, tf, f):
        """The control: with this function broken, is the build another one? If not, a move in it that is not seen says nothing."""
        if (p, tf) not in live:
            keep = f.__code__; f.__code__ = BOOM; signal.alarm(20)
            try: live[p, tf] = build(m) != base
            except BaseException: live[p, tf] = True
            signal.alarm(0); f.__code__ = keep
        return live[p, tf]
    for p, tree, n, k, fn, tf in S[ch::nc]:
        if time.time() - t1 > BUDGET: r["not reached"] += 1; continue
        txt = ast.unparse(n)[:110]; undo = apply(n, k); moved = ast.unparse(n)[:110]; f = getattr(mods[p], tf, None)
        code = next((x for x in compile(tree, p, "exec").co_consts if isinstance(x, types.CodeType) and x.co_name == tf), None); undo()
        while hasattr(f, "__wrapped__"): f = f.__wrapped__
        if not isinstance(f, types.FunctionType) or code is None or code.co_freevars != f.__code__.co_freevars: r["not swapped"] += 1; continue
        if not reached(p, tf, f): r["not reached by a swap"] += 1; dead.append((os.path.basename(p), tf)); continue
        keep = f.__code__; f.__code__ = code; signal.alarm(20)
        try: same = build(m) == base; r["unseen" if same else "seen"] += 1
        except Late: same = False; r["never ends"] += 1
        except BaseException as e: same = False; r["stop " + type(e).__name__] += 1
        signal.alarm(0); f.__code__ = keep
        if same: un.append((os.path.basename(p), n.lineno, fn, txt, moved, src[p][n.lineno - 1].strip()[:150]))
    try: back = build(m) == base
    except BaseException as e: back = False
    return dict(name=nm, chunk=ch, sites=len(S), **r, back=back, files=sorted(os.path.basename(p) for p in got), unseen_list=un, dead=sorted(set(dead)), warm=round(t1 - t0), secs=round(time.time() - t1))
if __name__ == "__main__":
    jobs = [(x.split(":")[0], c, int(x.split(":")[1]) if ":" in x else 1) for x in sys.argv[4:] for c in range(int(x.split(":")[1]) if ":" in x else 1)]
    with mp.get_context("spawn").Pool(NW, maxtasksperchild=1) as pool, open(OUT, "w") as o:
        for x in pool.imap_unordered(one, jobs, chunksize=1): o.write(json.dumps(x) + "\n"); o.flush(); print({k: v for k, v in x.items() if k not in ("unseen_list", "files", "dead")}, flush=True)
