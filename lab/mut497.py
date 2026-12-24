#!/usr/bin/env python3
"""mut497.py WHAT: plant one fault of row 497 in this checkout's hook or prover (gemini's items 3, 4 and 7), so that the prover of before and of after can be asked about it."""
import sys
H, P = '.githooks/pre-push', '.githooks/prove_pre_push.sh'
def r(p, a, b):
    s = open(p, encoding='utf-8').read(); assert s.count(a) == 1, (s.count(a), a); open(p, 'w', encoding='utf-8').write(s.replace(a, b))
w = sys.argv[1]; first = 'echo "own output: the proof\'s stderr is captured and scanned" >&2\n'; arm1 = '  bad=0\n\n  # ---- ARM 1'
if w == 'exit0': r(P, first, first + 'exit 0\n')
elif w == 'first-ref': r(H, 'done < "$TMPIN"\n', 'done <<ONE\n$(head -1 "$TMPIN")\nONE\n')
elif w == 'last-ref': r(H, arm1, arm1.replace('bad=0', 'bad=0; status=0'))
elif w == 'tag-no-scan': r(H, '  if [ "$scan_rc" -ne 0 ]; then\n', '  case "${remote_ref:-}" in refs/tags/*) scan_rc=0 ;; esac\n  if [ "$scan_rc" -ne 0 ]; then\n')
elif w == 'tag-no-subject': r(H, '--range "$RANGE" --public "$LISTS" ) < /dev/null; then', '--range "$RANGE" --public "$LISTS" ) < /dev/null && case "${remote_ref:-}" in refs/tags/*) false ;; esac; then')
elif w != 'real': sys.exit('no such fault: ' + w)
