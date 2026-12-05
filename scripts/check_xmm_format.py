#!/usr/bin/env python3
"""⭐⭐⭐ THE XMM HALF OF THE RECORD FORMAT, HELD ACROSS THE LANGUAGE BOUNDARY.

P2 vector wave, batch 0.  The differential record's sixteen `xmmN=` fields are
produced TWICE — by `Cpu.renderXmms` in `X86/Serialize.lean` and by `x86l-xmms`
in `scripts/x86isa_driver.lisp` — because neither toolchain can read the other's
source.  That is the same duplicate the watch windows are, and it fails the same
way: any drift makes every rendered record differ and the whole run comes back
as disagreement.

⛔ AND IT FAILS EXPENSIVELY.  Discovering it costs a full ACL2 run — four
minutes to be told that a name, a width or an order changed.  `check_windows.py`
was written in P1 batch 15 for exactly this and catches its subject in 20 ms;
this is that gate for the register half, written on the day the field was added
rather than after the first run that pays for it.

WHAT IT CHECKS, and each is a way the two sides can disagree while both look
right in isolation:
  * the NAMES and their ORDER — `xmm0 … xmm15`, produced by a fold on one side
    and a recursion on the other;
  * the WIDTH — 32 hex digits, 128 bits.  A 16-digit reading would render the
    low half of every register and compare it happily against a full one.
  * the COUNT — sixteen.  A register file that lost one is a register nobody
    compares, and an unobserved register reports agreement.

`--selftest` mutates EACH side separately, and mutates the WIDTH as well as a
name, because a gate that only ever checked names would pass a half-width
reading — which is the failure that would silently halve the observation.
"""
import os, re, sys

# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS. This script dispatched on
# `"--x" in sys.argv` and otherwise fell through to its main path, so a mistyped
# flag did not fail — it RAN. Measured 2026-09-09: `threads_ab.py` given a bogus
# flag started `lake env lean -D profiler=true`, saturated a core for 300+ s on a
# shared machine, and orphaned past its caller. See portable.strict_flags.
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)

LEAN = "X86/Serialize.lean"
LISP = "scripts/x86isa_driver.lisp"


def lean_spec(text):
    """(prefix, hex-digit count) from `Cpu.renderXmms`."""
    m = re.search(r'def Cpu\.renderXmms.*?s!"\{(\w+)\.name\}=\{(\w+) hi\}\{(\w+) lo\}"',
                  text, re.S)
    if not m:
        return None
    # both halves come from the same fixed-width printer
    w = {"hex64": 16}.get(m.group(2))
    if w is None or m.group(2) != m.group(3):
        return None
    return ("xmm", 2 * w)


def lisp_spec(text):
    """(prefix, hex-digit count) from `x86l-xmms`."""
    m = re.search(r'\(defun x86l-xmms\s.*?"\s*(xmm)"\s*.*?\(x86l-hex \(rx128 i x86\) (\d+)\)',
                  text, re.S)
    if not m:
        return None
    return (m.group(1), int(m.group(2)))


def lean_ymm_spec(text):
    """(prefix, hex-digit count) from `Cpu.renderYmmHis` (V3, D341)."""
    m = re.search(r'def Cpu\.renderYmmHis.*?let v := s\.xmm\.hi\.get r.*?'
                  r's!"(ymmhi)\{r\.index\.val\}=\{(\w+) hi\}\{(\w+) lo\}"', text, re.S)
    if not m:
        return None
    w = {"hex64": 16}.get(m.group(2))
    if w is None or m.group(2) != m.group(3):
        return None
    return (m.group(1), 2 * w)


def lisp_ymm_spec(text):
    """(prefix, hex-digit count) from `x86l-ymmhis`: bits 255:128 of `rz256`."""
    m = re.search(r'\(defun x86l-ymmhis\s.*?"\s*(ymmhi)"\s*.*?'
                  r'\(x86l-hex \(ash \(rz256 i x86\) -128\) (\d+)\)', text, re.S)
    if not m:
        return None
    return (m.group(1), int(m.group(2)))


def ymm_compare(lean_text, lisp_text):
    """V3 (D341): the `ymmhiN=` half of the record, held across the boundary."""
    out = []
    ls, ps = lean_ymm_spec(lean_text), lisp_ymm_spec(lisp_text)
    if ls is None:
        out.append("could not parse Cpu.renderYmmHis in " + LEAN)
    if ps is None:
        out.append("could not parse x86l-ymmhis (rz256 >> 128) in " + LISP)
    if ls and ps:
        if ls[0] != ps[0]:
            out.append(f"upper-half NAME prefix differs: Lean {ls[0]!r}, Lisp {ps[0]!r}")
        if ls[1] != ps[1]:
            out.append(f"upper-half WIDTH differs: Lean {ls[1]} hex digits, Lisp {ps[1]}")
    m = re.search(r'\(defun x86l-ymmhis\s.*?\(>= i (\d+)\)', lisp_text, re.S)
    if not m or int(m.group(1)) != 16:
        out.append("the Lisp side does not walk 16 upper halves")
    # ⛔ ORDER: the ymmhi fields come AFTER the xmm fields on BOTH sides.
    if not re.search(r'\(x86l-xmms 0 "" x86\)\s*\(x86l-ymmhis 0 "" x86\)', lisp_text):
        out.append("the Lisp POST line does not call x86l-ymmhis right after x86l-xmms")
    if not re.search(r's\.renderXmms, s\.renderYmmHis,', lean_text):
        out.append("the Lean record does not call renderYmmHis right after renderXmms")
    # ⛔ THE SEED: written after :xmms, through wz256, keeping the low half (rz128).
    if not re.search(r'\(wz256 i \(logior \(ash \(n128 hi\) 128\) \(rz128 i x86\)\) x86\)', lisp_text):
        out.append("x86l-set-ymmhis no longer writes (hi << 128) | rz128 through wz256 — "
                   "the seed would clobber the low half")
    if not re.search(r'\(x86l-set-xmms xmms x86\)\)\s*(;;[^\n]*\n\s*)*\(x86 \(x86l-set-ymmhis 0 ymmhis x86\)\)',
                     lisp_text):
        out.append("x86l-set-ymmhis is not applied right after x86l-set-xmms")
    return out


def lean_zmm_spec(text):
    """(prefix, hex-digit count) from `Cpu.renderZmmHis` (Z1-0, D481): bits 511:256 as four 64-bit words."""
    m = re.search(r'def Cpu\.renderZmmHis.*?let v := s\.xmm\.zhi\.get r.*?'
                  r's!"(zmmhi)\{r\.index\.val\}=\{(\w+) a\}\{(\w+) b\}\{(\w+) c\}\{(\w+) d\}"', text, re.S)
    if not m or len({m.group(k) for k in (2, 3, 4, 5)}) != 1 or m.group(2) != "hex64":
        return None
    return (m.group(1), 4 * 16)


def lisp_zmm_spec(text):
    """(prefix, hex-digit count) from `x86l-zmmhis`: bits 511:256 of `rz512`."""
    m = re.search(r'\(defun x86l-zmmhis\s.*?"\s*(zmmhi)"\s*.*?'
                  r'\(x86l-hex \(ash \(rz512 i x86\) -256\) (\d+)\)', text, re.S)
    if not m:
        return None
    return (m.group(1), int(m.group(2)))


def zmm_compare(lean_text, lisp_text):
    """Z1-0 (D481): the `zmmhiN=` fields (bits 511:256 of ZMM0-15), held across the boundary as D341 held `ymmhiN=`."""
    out = []
    ls, ps = lean_zmm_spec(lean_text), lisp_zmm_spec(lisp_text)
    if ls is None:
        out.append("could not parse Cpu.renderZmmHis (four hex64 words of s.xmm.zhi) in " + LEAN)
    if ps is None:
        out.append("could not parse x86l-zmmhis (rz512 >> 256) in " + LISP)
    if ls and ps:
        if ls[0] != ps[0]:
            out.append(f"zmm upper NAME prefix differs: Lean {ls[0]!r}, Lisp {ps[0]!r}")
        if ls[1] != ps[1]:
            out.append(f"zmm upper WIDTH differs: Lean {ls[1]} hex digits, Lisp {ps[1]}")
    m = re.search(r'\(defun x86l-zmmhis\s.*?\(>= i (\d+)\)', lisp_text, re.S)
    if not m or int(m.group(1)) != 16:
        out.append("the Lisp side does not walk 16 zmm upper parts")
    # ⛔ ORDER: the zmmhi fields come right AFTER the ymmhi fields on BOTH sides.
    if not re.search(r'\(x86l-ymmhis 0 "" x86\)\s*\(x86l-zmmhis 0 "" x86\)', lisp_text):
        out.append("the Lisp POST line does not call x86l-zmmhis right after x86l-ymmhis")
    if not re.search(r's\.renderYmmHis, s\.renderZmmHis,', lean_text):
        out.append("the Lean record does not call renderZmmHis right after renderYmmHis")
    # ⛔ THE SEED: through wz512, keeping bits 255:0 (rz256), applied right after the ymmhi seed.
    if not re.search(r'\(wz512 i \(logior \(ash \(loghead 256 hi\) 256\) \(rz256 i x86\)\) x86\)', lisp_text):
        out.append("x86l-set-zmmhis no longer writes (hi << 256) | rz256 through wz512 — the seed would clobber bits 255:0")
    if not re.search(r'\(x86 \(x86l-set-ymmhis 0 ymmhis x86\)\)\s*(;;[^\n]*\n\s*)*\(x86 \(x86l-set-zmmhis 0 zmmhis x86\)\)',
                     lisp_text):
        out.append("x86l-set-zmmhis is not applied right after x86l-set-ymmhis")
    return out


def count_spec(text, pat):
    m = re.search(pat, text)
    return int(m.group(1)) if m else None


def read(p):
    return open(p, encoding="utf-8").read()


def compare(lean_text, lisp_text):
    """Returns a list of disagreements; empty means the two sides match."""
    out = []
    ls, ps = lean_spec(lean_text), lisp_spec(lisp_text)
    if ls is None:
        out.append("could not parse Cpu.renderXmms in " + LEAN)
    if ps is None:
        out.append("could not parse x86l-xmms in " + LISP)
    if ls and ps:
        if ls[0] != ps[0]:
            out.append(f"register NAME prefix differs: Lean {ls[0]!r}, Lisp {ps[0]!r}")
        if ls[1] != ps[1]:
            out.append(f"register WIDTH differs: Lean {ls[1]} hex digits, "
                       f"Lisp {ps[1]} — a half-width reading compares happily "
                       f"against a full one")
    # the COUNT, from each side's own bound
    pc = count_spec(lisp_text, r'\(>= i (\d+)\)')
    if pc is None:
        out.append("could not find the register COUNT bound in " + LISP)
    elif pc != 16:
        out.append(f"the Lisp side walks {pc} registers, not 16")
    if lean_text.count("XmmReg.all") == 0:
        out.append("the Lean side no longer folds over XmmReg.all")
    # ⛔ AND THAT EACH SIDE STILL CALLS ITS OWN RENDERER.  A function that is
    # defined and not called is the quietest way for sixteen registers to leave
    # a record: both files still parse, both still describe the same format, and
    # the field simply is not there — which is the unobserved region again.
    if not re.search(r'\(x86l-xmms 0 "" x86\)', lisp_text):
        out.append("the Lisp POST line no longer calls x86l-xmms — the "
                   "registers would silently leave the record")
    if not re.search(r's\.renderXmms', lean_text):
        out.append("the Lean record no longer calls renderXmms — the "
                   "registers would silently leave the record")
    out += ymm_compare(lean_text, lisp_text)
    out += zmm_compare(lean_text, lisp_text)
    return out


def selftest():
    lean, lisp = read(LEAN), read(LISP)
    arms, ok = [], True
    base = compare(lean, lisp)
    arms.append(("control: the shipped two sides agree", not base))
    arms.append(("the Lisp side reads 16 hex digits (half width)",
                 bool(compare(lean, lisp.replace("(rx128 i x86) 32", "(rx128 i x86) 16")))))
    arms.append(("the Lisp side walks 8 registers",
                 bool(compare(lean, lisp.replace("(>= i 16)", "(>= i 8)")))))
    arms.append(("the Lean side loses its printer",
                 bool(compare(lean.replace("{hex64 hi}{hex64 lo}", "{hex64 lo}"), lisp))))
    arms.append(("the Lisp side loses its function",
                 bool(compare(lean, lisp.replace("(defun x86l-xmms ", "(defun x86l-xmmsXX ")))))
    arms.append(("the Lisp POST line stops CALLING it",
                 bool(compare(lean, lisp.replace('(x86l-xmms 0 "" x86)', '""')))))
    arms.append(("the Lean record stops CALLING it",
                 bool(compare(lean.replace("s.renderXmms", '""'), lisp))))
    # ⭐ V3 (D341): the upper-half arms, each side mutated separately.
    arms.append(("ymm: the Lisp side reads 16 hex digits (half width)",
                 bool(compare(lean, lisp.replace("(rz256 i x86) -128) 32", "(rz256 i x86) -128) 16")))))
    arms.append(("ymm: the Lisp side reads the LOW half (no shift)",
                 bool(compare(lean, lisp.replace("(ash (rz256 i x86) -128)", "(rz128 i x86)")))))
    arms.append(("ymm: the Lean side prints the low half",
                 bool(compare(lean.replace("let v := s.xmm.hi.get r", "let v := s.xmm.get r"), lisp))))
    arms.append(("ymm: the Lean name prefix changes",
                 bool(compare(lean.replace('s!"ymmhi{r.index.val}', 's!"ymm{r.index.val}'), lisp))))
    arms.append(("ymm: the Lisp POST line stops CALLING it",
                 bool(compare(lean, lisp.replace('(x86l-ymmhis 0 "" x86)', '""')))))
    arms.append(("ymm: the Lean record stops CALLING it",
                 bool(compare(lean.replace("s.renderYmmHis,", ""), lisp))))
    arms.append(("ymm: the seed writes the upper half alone (clobbers the low)",
                 bool(compare(lean, lisp.replace("(logior (ash (n128 hi) 128) (rz128 i x86))",
                                                 "(ash (n128 hi) 128)")))))
    arms.append(("ymm: the seed is never applied",
                 bool(compare(lean, lisp.replace("(x86 (x86l-set-ymmhis 0 ymmhis x86))", "")))))
    # ⭐ Z1-0 (D481): the zmm upper arms, each side mutated separately.
    arms.append(("zmm: the Lisp side reads 32 hex digits (half width)",
                 bool(compare(lean, lisp.replace("(rz512 i x86) -256) 64", "(rz512 i x86) -256) 32")))))
    arms.append(("zmm: the Lisp side reads bits 255:0 (no shift)",
                 bool(compare(lean, lisp.replace("(ash (rz512 i x86) -256)", "(rz256 i x86)")))))
    arms.append(("zmm: the Lean side prints the ymm upper half instead",
                 bool(compare(lean.replace("let v := s.xmm.zhi.get r", "let v := s.xmm.hi.get r"), lisp))))
    arms.append(("zmm: the Lean side prints three words (192 bits)",
                 bool(compare(lean.replace("={hex64 a}{hex64 b}{hex64 c}{hex64 d}", "={hex64 b}{hex64 c}{hex64 d}"), lisp))))
    arms.append(("zmm: the Lisp POST line stops CALLING it",
                 bool(compare(lean, lisp.replace('(x86l-zmmhis 0 "" x86)', '""')))))
    arms.append(("zmm: the Lean record stops CALLING it",
                 bool(compare(lean.replace("s.renderZmmHis,", ""), lisp))))
    arms.append(("zmm: the seed writes bits 511:256 alone (clobbers 255:0)",
                 bool(compare(lean, lisp.replace("(logior (ash (loghead 256 hi) 256) (rz256 i x86))",
                                                 "(ash (loghead 256 hi) 256)")))))
    arms.append(("zmm: the seed is never applied",
                 bool(compare(lean, lisp.replace("(x86 (x86l-set-zmmhis 0 zmmhis x86))", "")))))
    for name, good in arms:
        print(("  ✔ " if good else "  ✖ ") + name)
        ok = ok and good
    print("✅ check_xmm_format selftest: each side mutated separately, name and "
          "WIDTH both driven" if ok else "⛔ check_xmm_format selftest FAILED")
    sys.exit(0 if ok else 1)


if "--selftest" in sys.argv:
    selftest()

bad = compare(read(LEAN), read(LISP))
if bad:
    print("⛔ THE XMM RECORD FORMAT DIFFERS between Lean and the ACL2 driver:")
    for b in bad:
        print("   " + b)
    print("   Any drift here makes every rendered record differ and the whole "
          "differential run come back as disagreement.")
    sys.exit(1)
print("✅ xmm record format agrees: 16 registers and 16 ymm upper halves (32 hex digits each) and 16 zmm upper "
      "parts (64 hex digits each), on both sides of the oracle boundary")
