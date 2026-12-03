#!/usr/bin/env python3
"""D456 — WHICH LEGACY SSE MEMORY FORMS DOES THE REFERENCE MODEL REFUSE ONLY WHEN UNALIGNED? Asked by execution.

D454 §2 read x86isa's source (acl2 c8897a34) and split the forms whose 16-byte #GP x86lean carries by theorem alone
into two halves: those whose `def-inst` holds an explicit `(mod addr 16)` halt, and those that do not (SHUFPS/SHUFPD
pass only `inst-ac?`, which is #AC-gated; CVTDQ2PS and its siblings have a NIL semantic function). A source reading
is one axis. This probe asks the other one, the reference model itself, before any vector is built on the answer.

  oracle_alignment_probe.py CASES.lsp [--acl2 PATH]

CASES.lsp is a run's own `x86lean-diff emit-acl2` output (`run/cases.lsp`). The probe cuts two cases from it, verbatim,
as CONTROLS: `pand_m_unal/0` (unaligned, refused since D110) and `addps_m0/0` (aligned, executed). Every probe case
is a copy of `addps_m0/0` with ONLY its instruction bytes changed (:len, :bytes and the code bytes in :mem), so each
form is asked twice at one pre-state: at 0x8(%rbx) = 0x2008 (unaligned) and at an aligned address. CVTPD2PS's
aligned twin sits at -0x10(%rbx) = 0x1ff0 because the pre-state holds a zero quadword at 0x2000 and at 0x2010, and a
zero operand raises the reference model's RTL guard (SSE-POST-COMP, U /= 0): no reading at all (DECISIONS, the
cvtss2sd guard entry), which aborts every case after it.

Prints one row per form: refused when unaligned, refused when aligned, and the verdict that follows. Exit 1 if a
control misreads (the harness, not the forms, would then be what is measured) or a case yields no record.
NOT ASKED: why a refusal happened (`refused` is one bit; the halt's reason is not in the record); any pre-state
but this one; the VEX forms.
"""
import os, re, subprocess, sys, tempfile

PROBES = [  # (form, unaligned bytes, aligned bytes)
    ('ADDPS',    '0f 58 43 08',       '0f 58 43 10'),
    ('ADDPD',    '66 0f 58 43 08',    '66 0f 58 43 10'),
    ('SQRTPS',   '0f 51 43 08',       '0f 51 43 10'),
    ('CMPPS',    '0f c2 43 08 00',    '0f c2 43 10 00'),
    ('CMPPD',    '66 0f c2 43 08 00', '66 0f c2 43 10 00'),
    ('CVTPD2PS', '66 0f 5a 43 08',    '66 0f 5a 43 f0'),
    ('SHUFPS',   '0f c6 43 08 00',    '0f c6 43 10 00'),
    ('CVTDQ2PS', '0f 5b 43 08',       '0f 5b 43 10'),
]
CONTROLS = {'pand_m_unal/0': '1', 'addps_m0/0': '0'}  # id -> the refused bit it must read


def cut(src):
    out, cur, buf = {}, None, []
    with open(src, encoding='utf-8') as f:
        for line in f:
            m = re.match(r'\s*\(:id "([^"]+)"', line)
            if m:
                if cur in CONTROLS:
                    out[cur] = ''.join(buf)
                if len(out) == len(CONTROLS):
                    break
                cur, buf = m.group(1), []
            if cur is not None:
                buf.append(line)
    if cur in CONTROLS and cur not in out:
        out[cur] = ''.join(buf)
    missing = set(CONTROLS) - set(out)
    if missing:
        sys.exit(f'oracle_alignment_probe: REFUSED -- {src} has no case {sorted(missing)}')
    return out


def variant(base, cid, hexs):
    bs = [int(x, 16) for x in hexs.split()]
    t = base.replace('(:id "addps_m0/0"', f'(:id "{cid}"', 1)
    for pat, rep in ((r':len 3\b', f':len {len(bs)}'),
                     (r':bytes \(#x0f #x58 #x03\)', ':bytes (' + ' '.join(f'#x{b:02x}' for b in bs) + ')')):
        t, n = re.subn(pat, rep, t, count=1)
        if n != 1:
            sys.exit(f'oracle_alignment_probe: REFUSED -- addps_m0/0 no longer matches {pat!r}')
    t, n = re.subn(r'\(#x00000000004000[0-9a-f]{2} \. #x[0-9a-f]{2}\) ?', '', t)
    if n != 3:
        sys.exit(f'oracle_alignment_probe: REFUSED -- addps_m0/0 carries {n} code bytes, not 3')
    code = ' '.join(f'(#x{0x400000 + i:016x} . #x{b:02x})' for i, b in enumerate(bs))
    return t.replace(':mem (', ':mem (' + code + ' ', 1)


def main():
    from portable import strict_flags  # an unknown flag refuses instead of running the oracle (check_flag_strictness)
    strict_flags(__file__)
    args = sys.argv[1:]
    if not args or args[0].startswith('-'):
        sys.exit(__doc__)
    acl2 = args[args.index('--acl2') + 1] if '--acl2' in args else os.path.join(os.getcwd(), 'vendor/acl2/saved_acl2')
    ctl = cut(args[0])
    cases = [ctl['pand_m_unal/0'], ctl['addps_m0/0']]
    for form, un, al in PROBES:
        cases += [variant(ctl['addps_m0/0'], f'{form}_unal', un), variant(ctl['addps_m0/0'], f'{form}_al', al)]
    tmp = tempfile.mkdtemp(prefix='x86lean-oracle-alignment-')
    cpath, dpath = os.path.join(tmp, 'cases.lsp'), os.path.join(tmp, 'drive.lsp')
    with open(cpath, 'w', encoding='utf-8') as f:
        f.write('(in-package "X86ISA")\n\n(defconst *x86lean-cases*\n \'(\n' + ''.join(cases) + '))\n')
    with open(dpath, 'w', encoding='utf-8') as f:
        f.write('(include-book "projects/x86isa/tools/execution/init-state" :dir :system :ttags :all)\n'
                '(include-book "projects/x86isa/machine/x86" :dir :system :ttags :all)\n'
                '(set-fmt-hard-right-margin 100000 state)\n(set-fmt-soft-right-margin 99000 state)\n'
                '(ld "scripts/x86isa_driver.lisp")\n'
                f'(ld "{cpath}")\n(in-package "X86ISA")\n(x86l-run-all *x86lean-cases* x86 state)\n')
    with open(dpath, encoding='utf-8') as fin:
        r = subprocess.run([acl2], stdin=fin, capture_output=True, text=True, encoding='utf-8', errors='replace')
    ids = re.findall(r'^CASE id=(\S+)', r.stdout, re.M)
    bits = re.findall(r'^POST .* refused=(\d)', r.stdout, re.M)
    print(f'oracle_alignment_probe: {len(cases)} cases asked, {len(ids)} records, {len(bits)} refused bits '
          f'({r.stdout.count("ACL2 Error")} ACL2 errors); scratch {tmp}')
    if len(ids) != len(cases) or len(bits) != len(cases):
        print('  ⛔ a case yielded no record: the run aborted (an ACL2 error stops every case after it).')
        return 1
    got = dict(zip(ids, bits))
    bad = [f'{c} read refused={got[c]}, must be {v}' for c, v in CONTROLS.items() if got[c] != v]
    for c, v in CONTROLS.items():
        print(f'  CONTROL {c:16} refused={got[c]} (must be {v})')
    print(f'  {"form":9} unaligned aligned  verdict')
    for form, _, _ in PROBES:
        u, a = got[f'{form}_unal'], got[f'{form}_al']
        verdict = {('1', '0'): 'REFUSES ONLY UNALIGNED: the rule is implemented, a run can test it',
                   ('0', '0'): 'EXECUTES BOTH: the rule is not implemented',
                   ('1', '1'): 'REFUSES BOTH: the form is not executed, a mutual refusal would be silence'}.get(
                       (u, a), 'RUNS ONLY UNALIGNED: unexpected')
        print(f'  {form:9} {u:9} {a:8} {verdict}')
    if bad:
        print('  ⛔ CONTROL MISREAD: ' + '; '.join(bad))
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
