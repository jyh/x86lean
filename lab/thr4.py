# thr3.py with an alarm for each move: a moved limit can make a loop that never ends, and BUDGET is asked between moves only (legs-714, 40 min, two legs).
# the same as thr2.py, but a move swaps the code of its one top-level function instead of running the whole module again (20 to 40 s for two files).
# row 436, the rest: limits moved by a step in hwprobe/mk_evex*_rows.py. usage: thr2.py W OUT const|var WORKERS name[:chunks] ...
# const: as thr_evex.py. var: a limit that is an expression (x % w, x & m, min/max(.., w), range(.., n), x < n): n becomes n+1 and n-1.
import ast, collections, contextlib, io, json, multiprocessing as mp, os, signal, sys, time, types
class Hang(BaseException): pass
def ring(*_): raise Hang('no end')
W, OUT, MODE, NW = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]); H = W + "/hwprobe"
sys.path[:0] = [H, W + "/scripts"]; sys.dont_write_bytecode = True; os.chdir(W); BUDGET = int(os.environ.get("BUDGET", "75"))
SKIP = {'selftest','main','header','asm','bytes_module','gnu_as','_gnu_bytes','ops','guard_names','model_kinds','disagreements','missed','applies','encoding_ok','rank','build'}
FLIP = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt}
C = lambda e: isinstance(e, ast.Constant)
def load(tree, p):
    m = types.ModuleType('mutant'); m.__file__ = p; sys.modules['mutant'] = m
    with contextlib.redirect_stdout(io.StringIO()): exec(compile(tree, p, 'exec'), m.__dict__)
    return m
def build(m):
    with contextlib.redirect_stdout(io.StringIO()): m.build()
    return repr(m.ROWS)
def lines_of(m, p):
    M = sys.monitoring; got = set(); M.use_tool_id(3, "thr2")
    def f(code, line):
        if code.co_filename == p: got.add(line)
        return M.DISABLE
    M.register_callback(3, M.events.LINE, f); M.set_events(3, M.events.LINE); build(m); M.set_events(3, 0); M.free_tool_id(3); return got
def sites(tree, lines):
    out = []; top = {}
    for f in tree.body:
        if isinstance(f, ast.FunctionDef):
            for n in ast.walk(f): top[id(n)] = f.name; deft = lambda e: any(isinstance(n, ast.Name) and n.id == 'defect' for n in ast.walk(e))
    def go(n, fn):
        if isinstance(n, ast.FunctionDef):
            if fn is None and n.name in SKIP: return
            fn = n.name
        if fn and isinstance(n, (ast.If, ast.IfExp)) and deft(n.test):
            for c in (n.orelse if isinstance(n.orelse, list) else [n.orelse]): go(c, fn)
            return
        if fn and hasattr(n, 'lineno') and n.lineno in lines:
            call = isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
            if MODE == 'const':
                if isinstance(n, ast.Compare):
                    out.extend((n, ('op', k), fn) for k, o in enumerate(n.ops) if type(o) in FLIP)
                    for k, e in enumerate([n.left] + n.comparators):
                        if C(e) and type(e.value) is int: out.extend((n, ('cmp', k, d), fn) for d in (1, -1))
                if call and n.func.id in ('min', 'max'):
                    for k, e in enumerate(n.args):
                        if C(e) and type(e.value) is int: out.extend((n, ('arg', k, d), fn) for d in (1, -1))
                if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Mod, ast.BitAnd)) and C(n.right) and type(n.right.value) is int: out.extend((n, ('right', 0, d), fn) for d in (1, -1))
            else:
                if isinstance(n, ast.Compare):
                    for k, (o, e) in enumerate(zip(n.ops, n.comparators)):
                        if type(o) in FLIP and not C(e): out.extend((n, ('cmp', k + 1, d), fn) for d in (1, -1))
                if call and n.func.id in ('min', 'max', 'range') and not any(isinstance(a, (ast.GeneratorExp, ast.Starred)) for a in n.args) and (n.func.id == 'range' or len(n.args) > 1):
                    ks = [0 if len(n.args) == 1 else 1] if n.func.id == 'range' else range(len(n.args))
                    out.extend((n, ('arg', k, d), fn) for k in ks if not (C(n.args[k]) and n.func.id != 'range') for d in (1, -1))
                if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mod) and not C(n.right) and not (C(n.left) and isinstance(n.left.value, str)) and not isinstance(n.left, ast.JoinedStr): out.extend((n, ('right', 0, d), fn) for d in (1, -1))
        for c in ast.iter_child_nodes(n): go(c, fn)
    go(tree, None); return [(n, k, fn, top[id(n)]) for n, k, fn in out]
def apply(n, k):
    if k[0] == 'op': o = n.ops[k[1]]; n.ops[k[1]] = FLIP[type(o)](); return lambda: n.ops.__setitem__(k[1], o)
    L, i = (n.comparators, k[1] - 1) if k[0] == 'cmp' and k[1] else (n.args, k[1]) if k[0] == 'arg' else (None, 'left' if k[0] == 'cmp' else 'right')
    e = getattr(n, i) if L is None else L[i]
    v = ast.copy_location(ast.Constant(e.value + k[2]), e) if C(e) else ast.fix_missing_locations(ast.copy_location(ast.BinOp(e, ast.Add(), ast.Constant(k[2])), e))
    put = (lambda x: setattr(n, i, x)) if L is None else (lambda x: L.__setitem__(i, x)); put(v); return lambda: put(e)
def one(job):
    nm, c, nc = job; p = f'{H}/mk_{nm}_rows.py'; src = open(p, encoding='utf-8').read(); tree = ast.parse(src); L = src.split('\n'); t0 = time.time()
    try:
        m = load(tree, p); base = build(m); lines = lines_of(m, p); assert build(m) == base, 'the rows are not the same twice'
    except BaseException as e: return dict(name=nm, chunk=c, error=repr(e)[:200])
    assert m.__dict__ is not None; warm = time.time() - t0; t1 = time.time(); build(m); each = time.time() - t1; limit = max(5.0, 10 * each); signal.signal(signal.SIGALRM, ring); S = sites(tree, lines); r = collections.Counter(); un = []; nr = []; stops = []; t0 = time.time()
    for n, k, fn, tf in S[c::nc]:
        txt = ast.unparse(n)[:110]
        if time.time() - t0 > BUDGET: r['not reached'] += 1; nr.append((n.lineno, fn, txt)); continue
        undo = apply(n, k); moved = ast.unparse(n)[:110]
        f = m.__dict__[tf]; keep = f.__code__
        new = next(x for x in compile(tree, p, 'exec').co_consts if isinstance(x, types.CodeType) and x.co_name == tf); assert new.co_freevars == keep.co_freevars == ()
        f.__code__ = new
        signal.setitimer(signal.ITIMER_REAL, limit, 1.0)
        try: same = build(m) == base; signal.setitimer(signal.ITIMER_REAL, 0); r['unseen' if same else 'seen'] += 1
        except BaseException as e: signal.setitimer(signal.ITIMER_REAL, 0); same = False; r['stop ' + type(e).__name__] += 1; stops.append((type(e).__name__, n.lineno, fn, txt, moved, str(e)[:90]))
        undo(); f.__code__ = keep
        if same: un.append((n.lineno, fn, txt, moved, L[n.lineno - 1].strip()[:140]))
    assert build(m) == base, 'the module did not come back'
    return dict(name=nm, chunk=c, sites=len(S), **r, unseen_list=un, not_reached=nr, stops=stops, warm=round(warm), each=round(each, 2), limit=round(limit, 1), secs=round(time.time() - t0))
if __name__ == '__main__':
    jobs = [(a.split(':')[0], c, int(a.split(':')[1]) if ':' in a else 1) for a in sys.argv[5:] for c in range(int(a.split(':')[1]) if ':' in a else 1) if c % int(os.environ.get('OF', '1')) == int(os.environ.get('PART', '0'))]
    with mp.get_context('fork').Pool(NW, maxtasksperchild=1) as pool, open(OUT, 'w') as o:
        for x in pool.imap_unordered(one, jobs, chunksize=1): o.write(json.dumps(x) + '\n'); o.flush(); print({k: v for k, v in x.items() if k not in ('unseen_list', 'not_reached', 'stops')}, flush=True)
