#!/usr/bin/env python3
"""wf482.py OLD NEW: row 482, after bench's wf469.py. CI's own steps for the commit subjects, as scrub.yml has them (taken out of the file, the forge's variable filled in), run on scratch clones of this
checkout at OLD and at NEW. Three branches over the default branch: a clean one (the control: it has to pass in both), one push that brings a refused subject AND the row that accepts it, and the same in
two pushes, the row in the second. The word is the gate's own and is never printed."""
import hashlib, importlib.util, json, os, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = tempfile.mkdtemp()
def git(d, *a): return subprocess.run(['git', '-C', d, '-c', 'user.name=t', '-c', 'user.email=t@example.com', '-c', 'core.hooksPath=/dev/null', *a], capture_output=True, text=True, check=True).stdout.strip()
def steps(d):
    y = json.loads(subprocess.run(['ruby', '-ryaml', '-rjson', '-e', 'puts JSON.dump(YAML.load(STDIN.read))'], stdin=open(d + '/.github/workflows/scrub.yml'), capture_output=True, text=True, check=True).stdout)
    got = [s['run'] for s in y['jobs']['private-paths']['steps'] if 'check_pr_descriptions.py --range' in s.get('run', '') or 'check_pr_descriptions.py --history' in s.get('run', '')]
    return [g.replace('${{ github.event.repository.default_branch }}', 'master') for g in got]
bad = 0
for name, sha, want in (('old', sys.argv[1], (0, 0, 0)), ('new', sys.argv[2], (0, 1, 1))):
    d = W + '/' + name
    subprocess.run(['git', 'clone', '-q', '--shared', '--no-checkout', ROOT, d], check=True, capture_output=True); git(d, 'checkout', '-q', '-B', 'x', sha)
    git(d, 'update-ref', 'refs/remotes/origin/master', 'HEAD'); ss = steps(d)
    def ci(before):
        env = dict(os.environ, BEFORE=before, GITHUB_EVENT_NAME='push', GITHUB_REF='refs/heads/x', GITHUB_REF_NAME='x', GITHUB_HEAD_REF='', GITHUB_SHA='', PYTHONDONTWRITEBYTECODE='1'); rcs, out = [], ''
        for s in ss:
            r = subprocess.run(['bash', '--noprofile', '--norc', '-eo', 'pipefail', '-c', s], cwd=d, env=env, capture_output=True, text=True, stdin=subprocess.DEVNULL); rcs.append(r.returncode); out += r.stdout + r.stderr
        return rcs, out
    git(d, 'commit', '-q', '--allow-empty', '-m', 'A clean subject'); clean, cout = ci('')
    spec = importlib.util.spec_from_file_location('g_' + name, d + '/scripts/check_pr_descriptions.py'); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    word = sorted(m.lane_words(), key=len)[-1]; subject = 'tidy ' + word; git(d, 'commit', '-q', '--allow-empty', '-m', subject); sub = git(d, 'rev-parse', 'HEAD')
    with open(d + '/scripts/subject_debt_baseline.tsv', 'a') as f: f.write('%s\t%s\n' % (sub, hashlib.sha256(subject.encode()).hexdigest()[:16]))
    git(d, 'commit', '-qam', 'The list'); one, o1 = ci(''); two, o2 = ci(sub)
    got = tuple(int(any(r)) for r in (clean, one, two)); ok = got == want; bad += not ok
    print('ASKED wf482 %s steps %d · clean %s · one push %s · two pushes %s · wanted %s: %s · the word printed: %s' % (name, len(ss), clean, one, two, want, 'as wanted' if ok else 'NOT AS WANTED', word in cout + o1 + o2))
    if not ok: print('\n'.join(l[:300].replace(word, '<word>') for l in (cout if got[0] else o1 + o2).splitlines()[-12:]))
sys.exit(bad)
