#!/usr/bin/env python3
"""one_register_count.py [REF]: of the mnemonics that have a vector with registers in two places or more, how many have no vector
with one register in two of them (the paper, Section 5.1).

It reads the text of Tests/Vectors.lean at REF (default: 7e634fe, the commit that the paper describes): the fields `mnemonic` and `asm` of each vector. A PLACE is an operand that is a register, or the base or the
index of a memory operand. %al, %ah, %ax, %eax and %rax are one register, and so are %xmm1 and %ymm1. A register that an instruction uses without naming it (RAX in CMPXCHG, RSP in PUSH) is not counted.
NOT SEEN: whether the encoding lets two places be one register, and what the model does when they are.
"""
import collections, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def register(name):
    m = re.fullmatch(r'[xyz]mm(\d+)', name)
    if m: return 'vector ' + m[1]
    if re.fullmatch(r'(mm|k)\d', name): return name
    m = re.fullmatch(r'(r\d+)[bwdl]?', name)
    if m: return m[1]
    m = re.fullmatch(r'[re]?([acdb])[xlh]|[re]?(sp|bp|si|di)l?', name)
    if m: return m[1] or m[2]
    raise SystemExit('an unknown register: ' + name)


def places(asm):
    rest = re.sub(r'^((lock|rep\w*)\s+)*\S+\s*', '', asm)
    return [register(r) for r in re.findall(r'%(\w+)', re.sub(r'%[c-gs]s:', '', rest)) if r != 'rip']


def count(text):
    vectors = re.findall(r'mnemonic := "([^"]+)",\s*asm := "([^"]+)"', text)
    assert vectors and len(vectors) == text.count('mnemonic := "') == text.count('asm := "'), 'a vector is not read'
    two, twice = collections.Counter(), collections.defaultdict(list)
    for mnemonic, asm in vectors:
        p = places(asm)
        two[mnemonic] += len(p) > 1
        if len(set(p)) < len(p): twice[mnemonic].append(asm)
    two = [m for m in two if two[m]]
    return len(vectors), len({m for m, _ in vectors}), len(two), len([m for m in two if m not in twice]), dict(twice)


def main():
    a = 'mnemonic := "xadd", asm := "xaddq %rax, (%rbx)"'; b = 'mnemonic := "xadd", asm := "lock xaddb %bl, (%rcx,%rbx,2)"'      # the count must be able to move
    assert count(a)[2:4] == (1, 1) and count(a + b)[2:4] == (1, 0)
    ref = sys.argv[1] if len(sys.argv) > 1 else '7e634fe'
    n, mnemonics, two, none, twice = count(subprocess.run(['git', '-C', HERE, 'show', ref + ':Tests/Vectors.lean'], capture_output=True, text=True, check=True).stdout)
    print(f'{ref}: {n} vectors, {mnemonics} mnemonics; {two} mnemonics have a vector with registers in two places or more; in {none} of the {two} no vector has one register in two of them')
    for m in sorted(twice): print('  ', m, '|', '; '.join(twice[m]))


if __name__ == '__main__': main()
