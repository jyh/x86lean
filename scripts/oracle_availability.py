#!/usr/bin/env python3
"""⭐⭐ P1 BATCH 21 — THE UNAVAILABLE LIST, MEASURED INSTEAD OF DECLARED.

`claimed_forms.py --remaining` partitions the unclaimed roster rows into three
buckets: rows with no encoding (DERIVED), rows the oracle cannot execute, and
AVAILABLE WORK.  Until this batch the second bucket was a HARD-CODED SET OF NINE
MNEMONICS written down at batch 18, and D61 recorded what that costs:

  ⇒ 🔑 A DECLARED LIST INHERITS THE DIRECTION OF ITS DEFAULT.  This one defaults
  to *available*, so every gap in it INVENTS work.  `movnti` was measured
  UNAVAILABLE at batch 20 (82/82 refused, with an identical-shape control that
  executed 82/82 in the same run) — and the finding was written into D61 and
  into docs/COVERAGE.md and into NEITHER GATE.  Three batches of prose said the
  list had been corrected while `--remaining` went on printing `movnti` under
  AVAILABLE WORK.  ⇒ 🔑 A CITATION IS AN UNGATED CLAIM.

So the list is now MEASURED, by executing one form per mnemonic on the oracle
over the real pre-states, and the measurement is GATED IN BOTH DIRECTIONS:

  * a mnemonic declared UNAVAILABLE that starts executing is a FINDING — the
    oracle has gained it and the roster's residue is stale;
  * a mnemonic declared AVAILABLE that refuses is a FINDING — the direction that
    invents work, which is the one nobody polices.

⚠️ EVERY RUN CARRIES A POSITIVE CONTROL, `movl %ecx,(%rbx)`, which must execute
at every pre-state.  A run in which everything refuses is what a broken harness
looks like, and without the control it is indistinguishable from a true reading.
The control is the identical SHAPE and ADDRESS as `movnti`, so its success
places the refusal on the OPCODE rather than on the memory access (D61's first
route, re-run rather than cited).

⚠️ ONE FORM PER MNEMONIC, NOT ONE PER ROW.  x86isa implements an instruction or
it does not; the register and memory shapes of an unimplemented mnemonic are the
same missing semantic function.  The forms below are the `l`-width shapes and
the count of ROWS each mnemonic stands for is `claimed_forms.py`'s business, not
this file's.

LANE.  Personal lane; ACL2 x86isa is BSD-3 and is CONSULTED BY EXECUTION.

Usage:  oracle_availability.py [--check] [--selftest]
"""
import collections, contextlib, io, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import scratch  # scratch dirs that get removed (591 MB leak, 2026-09-09)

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

# ⭐⭐⭐ THE BUCKET RULE IS THE CENSUS'S, IMPORTED — NOT A SECOND ONE THAT AGREES
# WITH IT (D143). `demand_census.isa_bucket` is the TOTAL rule that produced the
# demand side of the join; computing the probe side with a different function is
# two rules for one partition, and the gate that was supposed to notice checks
# the VOCABULARY (is every probe bucket a census bucket) and not the RULE, so it
# passes whenever both names exist. Measured before the change: the two agreed on
# 256 of 256 rows both classified, and disagreed on none — which is exactly why a
# duplicate born in agreement survives to diverge on the next ordinary append.
# ⛔ The import is safe in this direction only: `demand_census` imports nothing
# local and guards its own `main`, while `p2_roster` imports both.
# [[feedback-duplicate-born-in-agreement]] [[feedback-a-join-on-a-lossy-key]]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import portable
import demand_census as _DC

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
ACL2 = os.environ.get("ACL2", os.path.join(root, "vendor", "acl2", "saved_acl2"))

# ⭐ THE TABLE.  `expect` is what this repository claims about the oracle, and
# the run below is what the oracle says.  The bytes are clang's, not mine
# (`clang -target x86_64-unknown-linux-gnu`), and the asm is beside them so a
# reader can re-assemble any line.
# ⭐ The address every probe case enters at, and where its bytes are placed.  ONE
# name, because the stall test in `measure` compares against it and a second
# literal would drift from the one `rewrite` uses.
ENTRY_RIP = 0x400000

# ⛔ BOTH FIELDS REQUIRED, AND `rip` PINNED TO THE PRODUCER'S WIDTH.  See the long
# note in `measure`: these two patterns are what stop an unreadable record from
# being scored as a successful execution.
RE_REFUSED = re.compile(r"\brefused=([01])\b")
RE_RIP = re.compile(r"\brip=([0-9a-f]{16})\b")

FORMS = [
    # (mnemonic,   asm,                       bytes,                expect)
    # ⚠️ `expect` is now THREE-VALUED: refuses · executes · stalls (D170).
    ("andn",    "andnl %ecx, %edx, %eax",   "c4e268f2c1",         "refuses"),
    ("bextr",   "bextrl %ecx, %edx, %eax",  "c4e270f7c2",         "refuses"),
    ("blsmsk",  "blsmskl %ecx, %eax",       "c4e278f3d1",         "refuses"),
    ("blsr",    "blsrl %ecx, %eax",         "c4e278f3c9",         "refuses"),
    ("bzhi",    "bzhil %ecx, %edx, %eax",   "c4e270f5c2",         "refuses"),
    ("mulx",    "mulxl %ecx, %edx, %eax",   "c4e26bf6c1",         "refuses"),
    ("pdep",    "pdepl %ecx, %edx, %eax",   "c4e26bf5c1",         "refuses"),
    ("pext",    "pextl %ecx, %edx, %eax",   "c4e26af5c1",         "refuses"),
    ("rorx",    "rorxl $3, %ecx, %eax",     "c4e37bf0c103",       "refuses"),
    # ⭐ D330 (W1b): the two ADX forms, MEASURED here before their constructor was written, because the
    # silicon referee is only the right referee for a form the oracle cannot run.  First declared
    # `refuses` (the commission's expectation, by analogy with `mulx` above) and MEASURED `executes`,
    # 88 of 88 each, with both controls behaving — so ADCX/ADOX are differential rows and `mulx` alone
    # is refereed by silicon.  The row stays here so the reading is re-taken on every run.
    ("adcx",    "adcxl %ecx, %eax",         "660f38f6c1",         "executes"),
    ("adox",    "adoxl %ecx, %eax",         "f30f38f6c1",         "executes"),
    # ⭐ D336 (V1b): the six SSSE3/SSE4.1 shuffle/insert/extract mnemonics, DECLARED `refuses` from
    # x86isa's catalogue (a `'NIL` semantic function for each) and MEASURED here before any
    # constructor's referee was fixed — D330's lesson, since the catalogue is a hypothesis.  A
    # mnemonic that executes would be a differential row instead of a silicon one.
    ("pshufb",  "pshufb %xmm1, %xmm0",      "660f3800c1",         "refuses"),
    ("palignr", "palignr $3, %xmm1, %xmm0", "660f3a0fc103",       "refuses"),
    ("pinsrd",  "pinsrd $1, %ecx, %xmm0",   "660f3a22c101",       "refuses"),
    ("pinsrq",  "pinsrq $1, %rcx, %xmm0",   "66480f3a22c101",     "refuses"),
    ("pextrd",  "pextrd $1, %xmm1, %eax",   "660f3a16c801",       "refuses"),
    ("pextrq",  "pextrq $1, %xmm1, %rax",   "66480f3a16c801",     "refuses"),
    # ⭐ D338 (V2): the three SHA-NI mnemonics vale-sha256 needs, DECLARED `refuses` from x86isa's
    # catalogue and MEASURED here before any referee is fixed (D330's lesson).  sha256rnds2's third
    # operand is the IMPLICIT %xmm0, so its destination here is %xmm2.
    ("sha256msg1",  "sha256msg1 %xmm1, %xmm0",   "0f38ccc1",     "refuses"),
    ("sha256msg2",  "sha256msg2 %xmm1, %xmm0",   "0f38cdc1",     "refuses"),
    ("sha256rnds2", "sha256rnds2 %xmm1, %xmm2",  "0f38cbd1",     "refuses"),
    # ⭐ D339 (V3, scoping): the forms the primitive census's ladder step 5 needs for vale-aesgcm.
    # DECLARED from x86isa's inst-listing (a semantic function named ⇒ `executes`; 'NIL or none
    # found ⇒ `refuses`) and MEASURED here before any design is fixed: whether the oracle runs
    # VEX at all decides whether V3 is a differential wave (and its record needs YMM's upper
    # half) or a silicon one.
    ("aesenc",      "aesenc %xmm1, %xmm0",                    "660f38dcc1",     "refuses"),
    ("aesenclast",  "aesenclast %xmm1, %xmm0",                "660f38ddc1",     "refuses"),
    ("pclmulqdq",   "pclmulqdq $0, %xmm1, %xmm0",             "660f3a44c100",   "refuses"),
    ("vpaddd",      "vpaddd %xmm1, %xmm2, %xmm0",             "c5e9fec1",       "executes"),
    ("vpxor",       "vpxor %xmm1, %xmm2, %xmm0",              "c5e9efc1",       "executes"),
    ("vpshufb",     "vpshufb %xmm1, %xmm2, %xmm0",            "c4e26900c1",     "refuses"),
    ("vpalignr",    "vpalignr $3, %xmm1, %xmm2, %xmm0",       "c4e3690fc103",   "refuses"),
    ("vpslldq",     "vpslldq $3, %xmm1, %xmm0",               "c5f973f903",     "refuses"),
    ("vpsrldq",     "vpsrldq $3, %xmm1, %xmm0",               "c5f973d903",     "refuses"),
    ("vaesenc",     "vaesenc %xmm1, %xmm2, %xmm0",            "c4e269dcc1",     "refuses"),
    ("vaesenclast", "vaesenclast %xmm1, %xmm2, %xmm0",        "c4e269ddc1",     "refuses"),
    ("vpclmulqdq",  "vpclmulqdq $0, %xmm1, %xmm2, %xmm0",     "c4e36944c100",   "refuses"),
    # ⭐ D342 (V4, part (b)): the VEX memory form vale-aesgcm needs, DECLARED `executes` (x86isa's VPXOR
    # semantic function takes the memory shape the register form already runs) and MEASURED here before
    # its referee is fixed. Executing sends it to the differential beside `vpxor xmm,xmm,xmm`; the nine
    # vale-aesgcm refusers above (all but legacy `pclmulqdq`) are re-read by the same run (D342 prediction 1).
    ("vpxor m,xmm", "vpxor (%rbx), %xmm2, %xmm0",             "c5e9ef03",       "executes"),
    # ⭐ V3 (D341) P6, MEASURED 2026-10-14: x86isa EXECUTES VEX.256 (VEX.L = 1) of `vpaddd` and `vmovdqa` at 88/88, so
    # D341's prediction of #UD was wrong. Those two were `NOTTAKEN:` rows until V6.
    # ⭐ V6 (D344) P1, MEASURED 2026-10-16 before any model work: VEX.256 of all 33 V3 twins plus V3's six
    # off-xmm0/1/2 register rows, clang's bytes, each EXECUTES at 88/88. V6 takes them as differential vectors.
    ("V6:vmovdqa256", "vmovdqa %ymm1, %ymm0", "c5fd6fc1", "executes"),
    ("V6:vmovdqu256", "vmovdqu %ymm1, %ymm0", "c5fe6fc1", "executes"),
    ("V6:vmovaps256", "vmovaps %ymm1, %ymm0", "c5fc28c1", "executes"),
    ("V6:vmovups256", "vmovups %ymm1, %ymm0", "c5fc10c1", "executes"),
    ("V6:vmovapd256", "vmovapd %ymm1, %ymm0", "c5fd28c1", "executes"),
    ("V6:vmovupd256", "vmovupd %ymm1, %ymm0", "c5fd10c1", "executes"),
    ("V6:vmovddup256", "vmovddup %ymm1, %ymm0", "c5ff12c1", "executes"),
    ("V6:vpaddb256", "vpaddb %ymm1, %ymm2, %ymm0", "c5edfcc1", "executes"),
    ("V6:vpaddw256", "vpaddw %ymm1, %ymm2, %ymm0", "c5edfdc1", "executes"),
    ("V6:vpaddd256", "vpaddd %ymm1, %ymm2, %ymm0", "c5edfec1", "executes"),
    ("V6:vpaddq256", "vpaddq %ymm1, %ymm2, %ymm0", "c5edd4c1", "executes"),
    ("V6:vpsubb256", "vpsubb %ymm1, %ymm2, %ymm0", "c5edf8c1", "executes"),
    ("V6:vpsubw256", "vpsubw %ymm1, %ymm2, %ymm0", "c5edf9c1", "executes"),
    ("V6:vpsubd256", "vpsubd %ymm1, %ymm2, %ymm0", "c5edfac1", "executes"),
    ("V6:vpsubq256", "vpsubq %ymm1, %ymm2, %ymm0", "c5edfbc1", "executes"),
    ("V6:vpand256", "vpand %ymm1, %ymm2, %ymm0", "c5eddbc1", "executes"),
    ("V6:vpandn256", "vpandn %ymm1, %ymm2, %ymm0", "c5eddfc1", "executes"),
    ("V6:vpor256", "vpor %ymm1, %ymm2, %ymm0", "c5edebc1", "executes"),
    ("V6:vpxor256", "vpxor %ymm1, %ymm2, %ymm0", "c5edefc1", "executes"),
    ("V6:vandps256", "vandps %ymm1, %ymm2, %ymm0", "c5ec54c1", "executes"),
    ("V6:vandpd256", "vandpd %ymm1, %ymm2, %ymm0", "c5ed54c1", "executes"),
    ("V6:vandnps256", "vandnps %ymm1, %ymm2, %ymm0", "c5ec55c1", "executes"),
    ("V6:vandnpd256", "vandnpd %ymm1, %ymm2, %ymm0", "c5ed55c1", "executes"),
    ("V6:vorps256", "vorps %ymm1, %ymm2, %ymm0", "c5ec56c1", "executes"),
    ("V6:vorpd256", "vorpd %ymm1, %ymm2, %ymm0", "c5ed56c1", "executes"),
    ("V6:vxorps256", "vxorps %ymm1, %ymm2, %ymm0", "c5ec57c1", "executes"),
    ("V6:vxorpd256", "vxorpd %ymm1, %ymm2, %ymm0", "c5ed57c1", "executes"),
    ("V6:vpcmpeqb256", "vpcmpeqb %ymm1, %ymm2, %ymm0", "c5ed74c1", "executes"),
    ("V6:vpcmpeqw256", "vpcmpeqw %ymm1, %ymm2, %ymm0", "c5ed75c1", "executes"),
    ("V6:vpcmpeqd256", "vpcmpeqd %ymm1, %ymm2, %ymm0", "c5ed76c1", "executes"),
    ("V6:vpcmpgtb256", "vpcmpgtb %ymm1, %ymm2, %ymm0", "c5ed64c1", "executes"),
    ("V6:vpcmpgtw256", "vpcmpgtw %ymm1, %ymm2, %ymm0", "c5ed65c1", "executes"),
    ("V6:vpcmpgtd256", "vpcmpgtd %ymm1, %ymm2, %ymm0", "c5ed66c1", "executes"),
    ("V6:vmovdqa256_hi", "vmovdqa %ymm9, %ymm4", "c57d7fcc", "executes"),
    ("V6:vmovdqu256_hi", "vmovdqu %ymm5, %ymm12", "c57e6fe5", "executes"),
    ("V6:vmovddup256_hi", "vmovddup %ymm11, %ymm3", "c4c17f12db", "executes"),
    ("V6:vpsubd256_hi", "vpsubd %ymm13, %ymm10, %ymm7", "c4c12dfafd", "executes"),
    ("V6:vpandn256_hi", "vpandn %ymm3, %ymm14, %ymm9", "c50ddfcb", "executes"),
    ("V6:vpcmpgtb256_hi", "vpcmpgtb %ymm8, %ymm5, %ymm15", "c4415564f8", "executes"),
    # ⭐ D345 (V7) P1, MEASURED 2026-10-16 before any design: the VEX.128 and VEX.256 twins of eleven main-table forms
    # each REFUSE at 88/88 (the V6 rows and both controls executed in the same run), so V7 is refereed by silicon.
    ("V7:vshufps128i", "vshufps $0x1b, %xmm1, %xmm2, %xmm0", "c5e8c6c11b", "refuses"),
    ("V7:vshufps256i", "vshufps $0x1b, %ymm1, %ymm2, %ymm0", "c5ecc6c11b", "refuses"),
    ("V7:vpsrad128", "vpsrad %xmm1, %xmm2, %xmm0", "c5e9e2c1", "refuses"),
    ("V7:vpsrad256", "vpsrad %xmm1, %ymm2, %ymm0", "c5ede2c1", "refuses"),
    ("V7:vpsrad128i", "vpsrad $0x3, %xmm1, %xmm0", "c5f972e103", "refuses"),
    ("V7:vpsrad256i", "vpsrad $0x3, %ymm1, %ymm0", "c5fd72e103", "refuses"),
    ("V7:vaddps128", "vaddps %xmm1, %xmm2, %xmm0", "c5e858c1", "refuses"),
    ("V7:vaddps256", "vaddps %ymm1, %ymm2, %ymm0", "c5ec58c1", "refuses"),
    ("V7:vsubps128", "vsubps %xmm1, %xmm2, %xmm0", "c5e85cc1", "refuses"),
    ("V7:vsubps256", "vsubps %ymm1, %ymm2, %ymm0", "c5ec5cc1", "refuses"),
    ("V7:vmulps128", "vmulps %xmm1, %xmm2, %xmm0", "c5e859c1", "refuses"),
    ("V7:vmulps256", "vmulps %ymm1, %ymm2, %ymm0", "c5ec59c1", "refuses"),
    ("V7:vpunpcklwd128", "vpunpcklwd %xmm1, %xmm2, %xmm0", "c5e961c1", "refuses"),
    ("V7:vpunpcklwd256", "vpunpcklwd %ymm1, %ymm2, %ymm0", "c5ed61c1", "refuses"),
    ("V7:vpunpckhwd128", "vpunpckhwd %xmm1, %xmm2, %xmm0", "c5e969c1", "refuses"),
    ("V7:vpunpckhwd256", "vpunpckhwd %ymm1, %ymm2, %ymm0", "c5ed69c1", "refuses"),
    ("V7:vpunpcklbw128", "vpunpcklbw %xmm1, %xmm2, %xmm0", "c5e960c1", "refuses"),
    ("V7:vpunpcklbw256", "vpunpcklbw %ymm1, %ymm2, %ymm0", "c5ed60c1", "refuses"),
    ("V7:vpackuswb128", "vpackuswb %xmm1, %xmm2, %xmm0", "c5e967c1", "refuses"),
    ("V7:vpackuswb256", "vpackuswb %ymm1, %ymm2, %ymm0", "c5ed67c1", "refuses"),
    ("V7:vpsraw128", "vpsraw %xmm1, %xmm2, %xmm0", "c5e9e1c1", "refuses"),
    ("V7:vpsraw256", "vpsraw %xmm1, %ymm2, %ymm0", "c5ede1c1", "refuses"),
    ("V7:vpsraw128i", "vpsraw $0x3, %xmm1, %xmm0", "c5f971e103", "refuses"),
    ("V7:vpsraw256i", "vpsraw $0x3, %ymm1, %ymm0", "c5fd71e103", "refuses"),
    ("V7:vpmovmskb128", "vpmovmskb %xmm1, %eax", "c5f9d7c1", "refuses"),
    ("V7:vpmovmskb256", "vpmovmskb %ymm1, %eax", "c5fdd7c1", "refuses"),
    # ⭐ D348 (V8b) P1, MEASURED 2026-10-19 before any design: the VEX.128 and VEX.256 register twins of four D335 kinds
    # each REFUSE at 88/88 (CONTROL:mov and V6:vpaddw256 executed, V7:vpackuswb256 and movnti refused, in the same run),
    # so V8b is refereed by silicon. `vpmaddwd` at VEX.128 had never been asked; the other seven agree with batch 21/24/25.
    ("V8b:vpmaddwd128", "vpmaddwd %xmm1, %xmm2, %xmm0", "c5e9f5c1", "refuses"),
    ("V8b:vpmaddwd256", "vpmaddwd %ymm1, %ymm2, %ymm0", "c5edf5c1", "refuses"),
    ("V8b:vpmulhrsw128", "vpmulhrsw %xmm1, %xmm2, %xmm0", "c4e2690bc1", "refuses"),
    ("V8b:vpmulhrsw256", "vpmulhrsw %ymm1, %ymm2, %ymm0", "c4e26d0bc1", "refuses"),
    ("V8b:vpmaddubsw128", "vpmaddubsw %xmm1, %xmm2, %xmm0", "c4e26904c1", "refuses"),
    ("V8b:vpmaddubsw256", "vpmaddubsw %ymm1, %ymm2, %ymm0", "c4e26d04c1", "refuses"),
    ("V8b:vpackssdw128", "vpackssdw %xmm1, %xmm2, %xmm0", "c5e96bc1", "refuses"),
    ("V8b:vpackssdw256", "vpackssdw %ymm1, %ymm2, %ymm0", "c5ed6bc1", "refuses"),
    # ⭐ D350 (V8c) P1, MEASURED 2026-10-20 before any design: vpbroadcastd (reg and m32) and the four V8b twins' memory
    # forms each REFUSE at 88/88, while V4's VEX memory form `vpxor m,xmm` EXECUTES in the same run (so the refusal is on
    # the opcode, not the VEX memory access); CONTROL:mov and V6:vpaddw256 executed, movnti and V7:vpackuswb256 refused.
    ("V8c:vpbroadcastd128r", "vpbroadcastd %xmm1, %xmm0", "c4e27958c1", "refuses"),
    ("V8c:vpbroadcastd256r", "vpbroadcastd %xmm1, %ymm0", "c4e27d58c1", "refuses"),
    ("V8c:vpbroadcastd128m", "vpbroadcastd (%rbx), %xmm0", "c4e2795803", "refuses"),
    ("V8c:vpbroadcastd256m", "vpbroadcastd (%rbx), %ymm0", "c4e27d5803", "refuses"),
    ("V8c:vpmaddwd128m", "vpmaddwd (%rbx), %xmm2, %xmm0", "c5e9f503", "refuses"),
    ("V8c:vpmaddwd256m", "vpmaddwd (%rbx), %ymm2, %ymm0", "c5edf503", "refuses"),
    ("V8c:vpmulhrsw128m", "vpmulhrsw (%rbx), %xmm2, %xmm0", "c4e2690b03", "refuses"),
    ("V8c:vpmulhrsw256m", "vpmulhrsw (%rbx), %ymm2, %ymm0", "c4e26d0b03", "refuses"),
    ("V8c:vpmaddubsw128m", "vpmaddubsw (%rbx), %xmm2, %xmm0", "c4e2690403", "refuses"),
    ("V8c:vpmaddubsw256m", "vpmaddubsw (%rbx), %ymm2, %ymm0", "c4e26d0403", "refuses"),
    # ⭐ D353 (V9a) P1, MEASURED 2026-10-22 before any design: the VEX.128 and VEX.256 memory twins of the 26
    # differentially tested packed binary kinds, and (for V9b, not yet taken) the six VEX moves' loads and stores,
    # all EXECUTE at 88/88; CONTROL:mov and `vpxor m,xmm` executed and movnti refused 88/88 in the same run.
    ("V9:vpaddb128_m", "vpaddb (%rbx), %xmm2, %xmm0", "c5e9fc03", "executes"),
    ("V9:vpaddb256_m", "vpaddb (%rbx), %ymm2, %ymm0", "c5edfc03", "executes"),
    ("V9:vpaddw128_m", "vpaddw (%rbx), %xmm2, %xmm0", "c5e9fd03", "executes"),
    ("V9:vpaddw256_m", "vpaddw (%rbx), %ymm2, %ymm0", "c5edfd03", "executes"),
    ("V9:vpaddd128_m", "vpaddd (%rbx), %xmm2, %xmm0", "c5e9fe03", "executes"),
    ("V9:vpaddd256_m", "vpaddd (%rbx), %ymm2, %ymm0", "c5edfe03", "executes"),
    ("V9:vpaddq128_m", "vpaddq (%rbx), %xmm2, %xmm0", "c5e9d403", "executes"),
    ("V9:vpaddq256_m", "vpaddq (%rbx), %ymm2, %ymm0", "c5edd403", "executes"),
    ("V9:vpsubb128_m", "vpsubb (%rbx), %xmm2, %xmm0", "c5e9f803", "executes"),
    ("V9:vpsubb256_m", "vpsubb (%rbx), %ymm2, %ymm0", "c5edf803", "executes"),
    ("V9:vpsubw128_m", "vpsubw (%rbx), %xmm2, %xmm0", "c5e9f903", "executes"),
    ("V9:vpsubw256_m", "vpsubw (%rbx), %ymm2, %ymm0", "c5edf903", "executes"),
    ("V9:vpsubd128_m", "vpsubd (%rbx), %xmm2, %xmm0", "c5e9fa03", "executes"),
    ("V9:vpsubd256_m", "vpsubd (%rbx), %ymm2, %ymm0", "c5edfa03", "executes"),
    ("V9:vpsubq128_m", "vpsubq (%rbx), %xmm2, %xmm0", "c5e9fb03", "executes"),
    ("V9:vpsubq256_m", "vpsubq (%rbx), %ymm2, %ymm0", "c5edfb03", "executes"),
    ("V9:vpxor128_m", "vpxor (%rbx), %xmm2, %xmm0", "c5e9ef03", "executes"),
    ("V9:vpxor256_m", "vpxor (%rbx), %ymm2, %ymm0", "c5edef03", "executes"),
    ("V9:vpand128_m", "vpand (%rbx), %xmm2, %xmm0", "c5e9db03", "executes"),
    ("V9:vpand256_m", "vpand (%rbx), %ymm2, %ymm0", "c5eddb03", "executes"),
    ("V9:vpor128_m", "vpor (%rbx), %xmm2, %xmm0", "c5e9eb03", "executes"),
    ("V9:vpor256_m", "vpor (%rbx), %ymm2, %ymm0", "c5edeb03", "executes"),
    ("V9:vpandn128_m", "vpandn (%rbx), %xmm2, %xmm0", "c5e9df03", "executes"),
    ("V9:vpandn256_m", "vpandn (%rbx), %ymm2, %ymm0", "c5eddf03", "executes"),
    ("V9:vandnps128_m", "vandnps (%rbx), %xmm2, %xmm0", "c5e85503", "executes"),
    ("V9:vandnps256_m", "vandnps (%rbx), %ymm2, %ymm0", "c5ec5503", "executes"),
    ("V9:vandnpd128_m", "vandnpd (%rbx), %xmm2, %xmm0", "c5e95503", "executes"),
    ("V9:vandnpd256_m", "vandnpd (%rbx), %ymm2, %ymm0", "c5ed5503", "executes"),
    ("V9:vandps128_m", "vandps (%rbx), %xmm2, %xmm0", "c5e85403", "executes"),
    ("V9:vandps256_m", "vandps (%rbx), %ymm2, %ymm0", "c5ec5403", "executes"),
    ("V9:vandpd128_m", "vandpd (%rbx), %xmm2, %xmm0", "c5e95403", "executes"),
    ("V9:vandpd256_m", "vandpd (%rbx), %ymm2, %ymm0", "c5ed5403", "executes"),
    ("V9:vorps128_m", "vorps (%rbx), %xmm2, %xmm0", "c5e85603", "executes"),
    ("V9:vorps256_m", "vorps (%rbx), %ymm2, %ymm0", "c5ec5603", "executes"),
    ("V9:vorpd128_m", "vorpd (%rbx), %xmm2, %xmm0", "c5e95603", "executes"),
    ("V9:vorpd256_m", "vorpd (%rbx), %ymm2, %ymm0", "c5ed5603", "executes"),
    ("V9:vxorps128_m", "vxorps (%rbx), %xmm2, %xmm0", "c5e85703", "executes"),
    ("V9:vxorps256_m", "vxorps (%rbx), %ymm2, %ymm0", "c5ec5703", "executes"),
    ("V9:vxorpd128_m", "vxorpd (%rbx), %xmm2, %xmm0", "c5e95703", "executes"),
    ("V9:vxorpd256_m", "vxorpd (%rbx), %ymm2, %ymm0", "c5ed5703", "executes"),
    ("V9:vpcmpeqb128_m", "vpcmpeqb (%rbx), %xmm2, %xmm0", "c5e97403", "executes"),
    ("V9:vpcmpeqb256_m", "vpcmpeqb (%rbx), %ymm2, %ymm0", "c5ed7403", "executes"),
    ("V9:vpcmpeqw128_m", "vpcmpeqw (%rbx), %xmm2, %xmm0", "c5e97503", "executes"),
    ("V9:vpcmpeqw256_m", "vpcmpeqw (%rbx), %ymm2, %ymm0", "c5ed7503", "executes"),
    ("V9:vpcmpeqd128_m", "vpcmpeqd (%rbx), %xmm2, %xmm0", "c5e97603", "executes"),
    ("V9:vpcmpeqd256_m", "vpcmpeqd (%rbx), %ymm2, %ymm0", "c5ed7603", "executes"),
    ("V9:vpcmpgtb128_m", "vpcmpgtb (%rbx), %xmm2, %xmm0", "c5e96403", "executes"),
    ("V9:vpcmpgtb256_m", "vpcmpgtb (%rbx), %ymm2, %ymm0", "c5ed6403", "executes"),
    ("V9:vpcmpgtw128_m", "vpcmpgtw (%rbx), %xmm2, %xmm0", "c5e96503", "executes"),
    ("V9:vpcmpgtw256_m", "vpcmpgtw (%rbx), %ymm2, %ymm0", "c5ed6503", "executes"),
    ("V9:vpcmpgtd128_m", "vpcmpgtd (%rbx), %xmm2, %xmm0", "c5e96603", "executes"),
    ("V9:vpcmpgtd256_m", "vpcmpgtd (%rbx), %ymm2, %ymm0", "c5ed6603", "executes"),
    ("V9:vmovdqa128_ld", "vmovdqa (%rbx), %xmm0", "c5f96f03", "executes"),
    ("V9:vmovdqa128_st", "vmovdqa %xmm1, (%rbx)", "c5f97f0b", "executes"),
    ("V9:vmovdqa256_ld", "vmovdqa (%rbx), %ymm0", "c5fd6f03", "executes"),
    ("V9:vmovdqa256_st", "vmovdqa %ymm1, (%rbx)", "c5fd7f0b", "executes"),
    ("V9:vmovdqu128_ld", "vmovdqu (%rbx), %xmm0", "c5fa6f03", "executes"),
    ("V9:vmovdqu128_st", "vmovdqu %xmm1, (%rbx)", "c5fa7f0b", "executes"),
    ("V9:vmovdqu256_ld", "vmovdqu (%rbx), %ymm0", "c5fe6f03", "executes"),
    ("V9:vmovdqu256_st", "vmovdqu %ymm1, (%rbx)", "c5fe7f0b", "executes"),
    ("V9:vmovups128_ld", "vmovups (%rbx), %xmm0", "c5f81003", "executes"),
    ("V9:vmovups128_st", "vmovups %xmm1, (%rbx)", "c5f8110b", "executes"),
    ("V9:vmovups256_ld", "vmovups (%rbx), %ymm0", "c5fc1003", "executes"),
    ("V9:vmovups256_st", "vmovups %ymm1, (%rbx)", "c5fc110b", "executes"),
    ("V9:vmovaps128_ld", "vmovaps (%rbx), %xmm0", "c5f82803", "executes"),
    ("V9:vmovaps128_st", "vmovaps %xmm1, (%rbx)", "c5f8290b", "executes"),
    ("V9:vmovaps256_ld", "vmovaps (%rbx), %ymm0", "c5fc2803", "executes"),
    ("V9:vmovaps256_st", "vmovaps %ymm1, (%rbx)", "c5fc290b", "executes"),
    ("V9:vmovupd128_ld", "vmovupd (%rbx), %xmm0", "c5f91003", "executes"),
    ("V9:vmovupd128_st", "vmovupd %xmm1, (%rbx)", "c5f9110b", "executes"),
    ("V9:vmovupd256_ld", "vmovupd (%rbx), %ymm0", "c5fd1003", "executes"),
    ("V9:vmovupd256_st", "vmovupd %ymm1, (%rbx)", "c5fd110b", "executes"),
    ("V9:vmovapd128_ld", "vmovapd (%rbx), %xmm0", "c5f92803", "executes"),
    ("V9:vmovapd128_st", "vmovapd %xmm1, (%rbx)", "c5f9290b", "executes"),
    ("V9:vmovapd256_ld", "vmovapd (%rbx), %ymm0", "c5fd2803", "executes"),
    ("V9:vmovapd256_st", "vmovapd %ymm1, (%rbx)", "c5fd290b", "executes"),
    ("V8c:vpackssdw128m", "vpackssdw (%rbx), %xmm2, %xmm0", "c5e96b03", "refuses"),
    ("V8c:vpackssdw256m", "vpackssdw (%rbx), %ymm2, %ymm0", "c5ed6b03", "refuses"),
    # The #UD encodings: a two-operand form with VEX.vvvv != 1111b (clang's c5f96fc1 / c5fb12c1 with vvvv rewritten
    # to 0010b — no assembler emits them), and a legacy 66 / REX prefix before VEX (clang's c5e9fec1 with the byte
    # prepended). x86isa REFUSES all four at 88/88, agreeing with SDM Vol. 2A §2.3.1 / §2.3.2 / §2.3.5 / §2.3.6.
    ("UD:vmovdqa_vvvv",     ".byte 0xc5,0xe9,0x6f,0xc1",      "c5e96fc1",       "refuses"),
    ("UD:vmovddup_vvvv",    ".byte 0xc5,0xeb,0x12,0xc1",      "c5eb12c1",       "refuses"),
    ("UD:66_vpaddd",        ".byte 0x66,0xc5,0xe9,0xfe,0xc1", "66c5e9fec1",     "refuses"),
    ("UD:rex_vpaddd",       ".byte 0x40,0xc5,0xe9,0xfe,0xc1", "40c5e9fec1",     "refuses"),
    # ⭐ Z1-2 (D483 P1): the four EVEX integer moves, one register form at each length, at registers 0-15 and at
    # 16-31 (bytes: clang's). x86isa implements 0 of its 1,375 EVEX entries (D450 §4), so all 24 are declared to
    # refuse; `V6:vmovdqa256` above is their control (the VEX.256 twin executes). An x86isa that starts executing one
    # is a finding, and the ZMM16-31 record channel would then have a subject (D483 §2.7).
    ("Z1-2:vmovdqa32_z", "vmovdqa32 %zmm1, %zmm0", "62f17d486fc1", "refuses"),
    ("Z1-2:vmovdqa32_z_hi", "vmovdqa32 %zmm17, %zmm16", "62a17d486fc1", "refuses"),
    ("Z1-2:vmovdqa32_y", "vmovdqa32 %ymm1, %ymm0", "62f17d286fc1", "refuses"),
    ("Z1-2:vmovdqa32_y_hi", "vmovdqa32 %ymm17, %ymm16", "62a17d286fc1", "refuses"),
    ("Z1-2:vmovdqa32_x", "vmovdqa32 %xmm1, %xmm0", "62f17d086fc1", "refuses"),
    ("Z1-2:vmovdqa32_x_hi", "vmovdqa32 %xmm17, %xmm16", "62a17d086fc1", "refuses"),
    ("Z1-2:vmovdqa64_z", "vmovdqa64 %zmm1, %zmm0", "62f1fd486fc1", "refuses"),
    ("Z1-2:vmovdqa64_z_hi", "vmovdqa64 %zmm17, %zmm16", "62a1fd486fc1", "refuses"),
    ("Z1-2:vmovdqa64_y", "vmovdqa64 %ymm1, %ymm0", "62f1fd286fc1", "refuses"),
    ("Z1-2:vmovdqa64_y_hi", "vmovdqa64 %ymm17, %ymm16", "62a1fd286fc1", "refuses"),
    ("Z1-2:vmovdqa64_x", "vmovdqa64 %xmm1, %xmm0", "62f1fd086fc1", "refuses"),
    ("Z1-2:vmovdqa64_x_hi", "vmovdqa64 %xmm17, %xmm16", "62a1fd086fc1", "refuses"),
    ("Z1-2:vmovdqu32_z", "vmovdqu32 %zmm1, %zmm0", "62f17e486fc1", "refuses"),
    ("Z1-2:vmovdqu32_z_hi", "vmovdqu32 %zmm17, %zmm16", "62a17e486fc1", "refuses"),
    ("Z1-2:vmovdqu32_y", "vmovdqu32 %ymm1, %ymm0", "62f17e286fc1", "refuses"),
    ("Z1-2:vmovdqu32_y_hi", "vmovdqu32 %ymm17, %ymm16", "62a17e286fc1", "refuses"),
    ("Z1-2:vmovdqu32_x", "vmovdqu32 %xmm1, %xmm0", "62f17e086fc1", "refuses"),
    ("Z1-2:vmovdqu32_x_hi", "vmovdqu32 %xmm17, %xmm16", "62a17e086fc1", "refuses"),
    ("Z1-2:vmovdqu64_z", "vmovdqu64 %zmm1, %zmm0", "62f1fe486fc1", "refuses"),
    ("Z1-2:vmovdqu64_z_hi", "vmovdqu64 %zmm17, %zmm16", "62a1fe486fc1", "refuses"),
    ("Z1-2:vmovdqu64_y", "vmovdqu64 %ymm1, %ymm0", "62f1fe286fc1", "refuses"),
    ("Z1-2:vmovdqu64_y_hi", "vmovdqu64 %ymm17, %ymm16", "62a1fe286fc1", "refuses"),
    ("Z1-2:vmovdqu64_x", "vmovdqu64 %xmm1, %xmm0", "62f1fe086fc1", "refuses"),
    ("Z1-2:vmovdqu64_x_hi", "vmovdqu64 %xmm17, %xmm16", "62a1fe086fc1", "refuses"),
    # ⭐ Z2-5b (D578 P2): the byte and word moves, one encoding per mnemonic at each width, at registers 0-15 and 16-31
    # (bytes: clang's). Measured before the rows' notes cited it: each refuses at all 91 pre-states, `V6:vpxor256` beside
    # them executing at all 91.
    ("Z2-5b:vmovdqu8_z", "vmovdqu8 %zmm1, %zmm0", "62f17f486fc1", "refuses"),
    ("Z2-5b:vmovdqu8_z_hi", "vmovdqu8 %zmm17, %zmm16", "62a17f486fc1", "refuses"),
    ("Z2-5b:vmovdqu8_y", "vmovdqu8 %ymm1, %ymm0", "62f17f286fc1", "refuses"),
    ("Z2-5b:vmovdqu8_y_hi", "vmovdqu8 %ymm17, %ymm16", "62a17f286fc1", "refuses"),
    ("Z2-5b:vmovdqu8_x", "vmovdqu8 %xmm1, %xmm0", "62f17f086fc1", "refuses"),
    ("Z2-5b:vmovdqu8_x_hi", "vmovdqu8 %xmm17, %xmm16", "62a17f086fc1", "refuses"),
    ("Z2-5b:vmovdqu16_z", "vmovdqu16 %zmm1, %zmm0", "62f1ff486fc1", "refuses"),
    ("Z2-5b:vmovdqu16_z_hi", "vmovdqu16 %zmm17, %zmm16", "62a1ff486fc1", "refuses"),
    ("Z2-5b:vmovdqu16_y", "vmovdqu16 %ymm1, %ymm0", "62f1ff286fc1", "refuses"),
    ("Z2-5b:vmovdqu16_y_hi", "vmovdqu16 %ymm17, %ymm16", "62a1ff286fc1", "refuses"),
    ("Z2-5b:vmovdqu16_x", "vmovdqu16 %xmm1, %xmm0", "62f1ff086fc1", "refuses"),
    ("Z2-5b:vmovdqu16_x_hi", "vmovdqu16 %xmm17, %xmm16", "62a1ff086fc1", "refuses"),
    # ⭐ Z2-3b (D579 P2): a write-masked store of each move that takes an opmask, and an aligned masked load, merge and zero.
    ("Z2-3b:vmovaps_mz_k", "vmovaps %zmm17, (%rbx) {%k3}", "62e17c4b290b", "refuses"),
    ("Z2-3b:vmovdqa32_mz_k", "vmovdqa32 %zmm1, (%rbx) {%k6}", "62f17d4e7f0b", "refuses"),
    ("Z2-3b:vmovdqa64_mz_k", "vmovdqa64 %zmm17, (%rbx) {%k2}", "62e1fd4a7f0b", "refuses"),
    ("Z2-3b:vmovdqu16_mz_k", "vmovdqu16 %zmm1, (%rbx) {%k5}", "62f1ff4d7f0b", "refuses"),
    ("Z2-3b:vmovdqu32_mz_k", "vmovdqu32 %zmm17, (%rbx) {%k1}", "62e17e497f0b", "refuses"),
    ("Z2-3b:vmovdqu64_mz_k", "vmovdqu64 %zmm1, (%rbx) {%k4}", "62f1fe4c7f0b", "refuses"),
    ("Z2-3b:vmovdqu8_mz_k", "vmovdqu8 %zmm17, (%rbx) {%k7}", "62e17f4f7f0b", "refuses"),
    ("Z2-3b:vmovups_mz_k", "vmovups %zmm1, (%rbx) {%k3}", "62f17c4b110b", "refuses"),
    ("Z2-3b:vmovaps_kxm", "vmovaps (%rbx), %xmm18 {%k3}", "62e17c0b2813", "refuses"),
    ("Z2-3b:vmovaps_kzm_z", "vmovaps (%rbx), %zmm2 {%k6} {z}", "62f17cce2813", "refuses"),
    # ⭐ Z1-3 (D484 P1): the rest of class B, one encoding per mnemonic at each width the corpus uses, at registers
    # 0-15 and 16-31 (bytes: clang's). Declared to refuse, as Z1-2's; `V6:vpxor256` and its siblings above are the
    # control (their VEX.256 twins execute).
    ("Z1-3:vpxord_z", "vpxord %zmm1, %zmm2, %zmm0", "62f16d48efc1", "refuses"),
    ("Z1-3:vpxord_z_hi", "vpxord %zmm17, %zmm18, %zmm16", "62a16d40efc1", "refuses"),
    ("Z1-3:vpxord_y", "vpxord %ymm1, %ymm2, %ymm0", "62f16d28efc1", "refuses"),
    ("Z1-3:vpxord_y_hi", "vpxord %ymm17, %ymm18, %ymm16", "62a16d20efc1", "refuses"),
    ("Z1-3:vpxord_x", "vpxord %xmm1, %xmm2, %xmm0", "62f16d08efc1", "refuses"),
    ("Z1-3:vpxord_x_hi", "vpxord %xmm17, %xmm18, %xmm16", "62a16d00efc1", "refuses"),
    ("Z1-3:vpxorq_z", "vpxorq %zmm1, %zmm2, %zmm0", "62f1ed48efc1", "refuses"),
    ("Z1-3:vpxorq_z_hi", "vpxorq %zmm17, %zmm18, %zmm16", "62a1ed40efc1", "refuses"),
    ("Z1-3:vpxorq_y", "vpxorq %ymm1, %ymm2, %ymm0", "62f1ed28efc1", "refuses"),
    ("Z1-3:vpxorq_y_hi", "vpxorq %ymm17, %ymm18, %ymm16", "62a1ed20efc1", "refuses"),
    ("Z1-3:vpxorq_x", "vpxorq %xmm1, %xmm2, %xmm0", "62f1ed08efc1", "refuses"),
    ("Z1-3:vpxorq_x_hi", "vpxorq %xmm17, %xmm18, %xmm16", "62a1ed00efc1", "refuses"),
    ("Z1-3:vpord_z", "vpord %zmm1, %zmm2, %zmm0", "62f16d48ebc1", "refuses"),
    ("Z1-3:vpord_z_hi", "vpord %zmm17, %zmm18, %zmm16", "62a16d40ebc1", "refuses"),
    ("Z1-3:vpord_y", "vpord %ymm1, %ymm2, %ymm0", "62f16d28ebc1", "refuses"),
    ("Z1-3:vpord_y_hi", "vpord %ymm17, %ymm18, %ymm16", "62a16d20ebc1", "refuses"),
    ("Z1-3:vpord_x", "vpord %xmm1, %xmm2, %xmm0", "62f16d08ebc1", "refuses"),
    ("Z1-3:vpord_x_hi", "vpord %xmm17, %xmm18, %xmm16", "62a16d00ebc1", "refuses"),
    ("Z1-3:vporq_z", "vporq %zmm1, %zmm2, %zmm0", "62f1ed48ebc1", "refuses"),
    ("Z1-3:vporq_z_hi", "vporq %zmm17, %zmm18, %zmm16", "62a1ed40ebc1", "refuses"),
    ("Z1-3:vporq_y", "vporq %ymm1, %ymm2, %ymm0", "62f1ed28ebc1", "refuses"),
    ("Z1-3:vporq_y_hi", "vporq %ymm17, %ymm18, %ymm16", "62a1ed20ebc1", "refuses"),
    ("Z1-3:vporq_x", "vporq %xmm1, %xmm2, %xmm0", "62f1ed08ebc1", "refuses"),
    ("Z1-3:vporq_x_hi", "vporq %xmm17, %xmm18, %xmm16", "62a1ed00ebc1", "refuses"),
    ("Z1-3:vpandd_z", "vpandd %zmm1, %zmm2, %zmm0", "62f16d48dbc1", "refuses"),
    ("Z1-3:vpandd_z_hi", "vpandd %zmm17, %zmm18, %zmm16", "62a16d40dbc1", "refuses"),
    ("Z1-3:vpandd_y", "vpandd %ymm1, %ymm2, %ymm0", "62f16d28dbc1", "refuses"),
    ("Z1-3:vpandd_y_hi", "vpandd %ymm17, %ymm18, %ymm16", "62a16d20dbc1", "refuses"),
    ("Z1-3:vpandd_x", "vpandd %xmm1, %xmm2, %xmm0", "62f16d08dbc1", "refuses"),
    ("Z1-3:vpandd_x_hi", "vpandd %xmm17, %xmm18, %xmm16", "62a16d00dbc1", "refuses"),
    ("Z1-3:vpandq_z", "vpandq %zmm1, %zmm2, %zmm0", "62f1ed48dbc1", "refuses"),
    ("Z1-3:vpandq_z_hi", "vpandq %zmm17, %zmm18, %zmm16", "62a1ed40dbc1", "refuses"),
    ("Z1-3:vpandq_y", "vpandq %ymm1, %ymm2, %ymm0", "62f1ed28dbc1", "refuses"),
    ("Z1-3:vpandq_y_hi", "vpandq %ymm17, %ymm18, %ymm16", "62a1ed20dbc1", "refuses"),
    ("Z1-3:vpandq_x", "vpandq %xmm1, %xmm2, %xmm0", "62f1ed08dbc1", "refuses"),
    ("Z1-3:vpandq_x_hi", "vpandq %xmm17, %xmm18, %xmm16", "62a1ed00dbc1", "refuses"),
    ("Z1-3:vpandnd_z", "vpandnd %zmm1, %zmm2, %zmm0", "62f16d48dfc1", "refuses"),
    ("Z1-3:vpandnd_z_hi", "vpandnd %zmm17, %zmm18, %zmm16", "62a16d40dfc1", "refuses"),
    ("Z1-3:vpandnd_y", "vpandnd %ymm1, %ymm2, %ymm0", "62f16d28dfc1", "refuses"),
    ("Z1-3:vpandnd_y_hi", "vpandnd %ymm17, %ymm18, %ymm16", "62a16d20dfc1", "refuses"),
    ("Z1-3:vpandnd_x", "vpandnd %xmm1, %xmm2, %xmm0", "62f16d08dfc1", "refuses"),
    ("Z1-3:vpandnd_x_hi", "vpandnd %xmm17, %xmm18, %xmm16", "62a16d00dfc1", "refuses"),
    ("Z1-3:vpandnq_z", "vpandnq %zmm1, %zmm2, %zmm0", "62f1ed48dfc1", "refuses"),
    ("Z1-3:vpandnq_z_hi", "vpandnq %zmm17, %zmm18, %zmm16", "62a1ed40dfc1", "refuses"),
    ("Z1-3:vpandnq_y", "vpandnq %ymm1, %ymm2, %ymm0", "62f1ed28dfc1", "refuses"),
    ("Z1-3:vpandnq_y_hi", "vpandnq %ymm17, %ymm18, %ymm16", "62a1ed20dfc1", "refuses"),
    ("Z1-3:vpandnq_x", "vpandnq %xmm1, %xmm2, %xmm0", "62f1ed08dfc1", "refuses"),
    ("Z1-3:vpandnq_x_hi", "vpandnq %xmm17, %xmm18, %xmm16", "62a1ed00dfc1", "refuses"),
    ("Z1-3:vinserti32x4_z", "vinserti32x4 $1, %xmm1, %zmm2, %zmm0", "62f36d4838c101", "refuses"),
    ("Z1-3:vextracti32x4_z", "vextracti32x4 $1, %zmm1, %xmm0", "62f37d4839c801", "refuses"),
    ("Z1-3:vbroadcasti32x4_z", "vbroadcasti32x4 (%rbx), %zmm0", "62f27d485a03", "refuses"),
    ("Z1-3:vinserti32x4_z_hi", "vinserti32x4 $1, %xmm17, %zmm18, %zmm16", "62a36d4038c101", "refuses"),
    ("Z1-3:vextracti32x4_z_hi", "vextracti32x4 $1, %zmm17, %xmm16", "62a37d4839c801", "refuses"),
    ("Z1-3:vbroadcasti32x4_z_hi", "vbroadcasti32x4 (%rbx), %zmm16", "62e27d485a03", "refuses"),
    ("Z1-3:vinserti32x4_y", "vinserti32x4 $1, %xmm1, %ymm2, %ymm0", "62f36d2838c101", "refuses"),
    ("Z1-3:vextracti32x4_y", "vextracti32x4 $1, %ymm1, %xmm0", "62f37d2839c801", "refuses"),
    ("Z1-3:vbroadcasti32x4_y", "vbroadcasti32x4 (%rbx), %ymm0", "62f27d285a03", "refuses"),
    ("Z1-3:vinserti32x4_y_hi", "vinserti32x4 $1, %xmm17, %ymm18, %ymm16", "62a36d2038c101", "refuses"),
    ("Z1-3:vextracti32x4_y_hi", "vextracti32x4 $1, %ymm17, %xmm16", "62a37d2839c801", "refuses"),
    ("Z1-3:vbroadcasti32x4_y_hi", "vbroadcasti32x4 (%rbx), %ymm16", "62e27d285a03", "refuses"),
    # ⭐ Z1-4 (D485 P1): family A1, the 56 `vbinApply` kinds of class A, one encoding per mnemonic at each width the
    # corpus uses, at registers 16-31 and in EVEX form at registers 0-15 (`{evex}` in the asm where clang would choose
    # VEX). Bytes: clang's, from one assembly unit, each read back as EVEX (62) and as its own mnemonic. Declared to
    # refuse; `V6:vpaddb256` ... `V6:vpsubq256` and `V6:vandps256`/`vandpd256` above are the control.
    ("Z1-4:vpaddw_z", "vpaddw %zmm1, %zmm2, %zmm0", "62f16d48fdc1", "refuses"),
    ("Z1-4:vpaddw_z_hi", "vpaddw %zmm17, %zmm18, %zmm16", "62a16d40fdc1", "refuses"),
    ("Z1-4:vpaddw_y", "{evex} vpaddw %ymm1, %ymm2, %ymm0", "62f16d28fdc1", "refuses"),
    ("Z1-4:vpaddw_y_hi", "vpaddw %ymm17, %ymm18, %ymm16", "62a16d20fdc1", "refuses"),
    ("Z1-4:vpaddw_x", "{evex} vpaddw %xmm1, %xmm2, %xmm0", "62f16d08fdc1", "refuses"),
    ("Z1-4:vpaddw_x_hi", "vpaddw %xmm17, %xmm18, %xmm16", "62a16d00fdc1", "refuses"),
    ("Z1-4:vpmulhrsw_z", "vpmulhrsw %zmm1, %zmm2, %zmm0", "62f26d480bc1", "refuses"),
    ("Z1-4:vpmulhrsw_z_hi", "vpmulhrsw %zmm17, %zmm18, %zmm16", "62a26d400bc1", "refuses"),
    ("Z1-4:vpmulhrsw_y", "{evex} vpmulhrsw %ymm1, %ymm2, %ymm0", "62f26d280bc1", "refuses"),
    ("Z1-4:vpmulhrsw_y_hi", "vpmulhrsw %ymm17, %ymm18, %ymm16", "62a26d200bc1", "refuses"),
    ("Z1-4:vpmulhrsw_x", "{evex} vpmulhrsw %xmm1, %xmm2, %xmm0", "62f26d080bc1", "refuses"),
    ("Z1-4:vpmulhrsw_x_hi", "vpmulhrsw %xmm17, %xmm18, %xmm16", "62a26d000bc1", "refuses"),
    ("Z1-4:vpaddd_z", "vpaddd %zmm1, %zmm2, %zmm0", "62f16d48fec1", "refuses"),
    ("Z1-4:vpaddd_z_hi", "vpaddd %zmm17, %zmm18, %zmm16", "62a16d40fec1", "refuses"),
    ("Z1-4:vpaddd_y", "{evex} vpaddd %ymm1, %ymm2, %ymm0", "62f16d28fec1", "refuses"),
    ("Z1-4:vpaddd_y_hi", "vpaddd %ymm17, %ymm18, %ymm16", "62a16d20fec1", "refuses"),
    ("Z1-4:vpaddd_x", "{evex} vpaddd %xmm1, %xmm2, %xmm0", "62f16d08fec1", "refuses"),
    ("Z1-4:vpaddd_x_hi", "vpaddd %xmm17, %xmm18, %xmm16", "62a16d00fec1", "refuses"),
    ("Z1-4:vpmulld_z", "vpmulld %zmm1, %zmm2, %zmm0", "62f26d4840c1", "refuses"),
    ("Z1-4:vpmulld_z_hi", "vpmulld %zmm17, %zmm18, %zmm16", "62a26d4040c1", "refuses"),
    ("Z1-4:vpmulld_y", "{evex} vpmulld %ymm1, %ymm2, %ymm0", "62f26d2840c1", "refuses"),
    ("Z1-4:vpmulld_y_hi", "vpmulld %ymm17, %ymm18, %ymm16", "62a26d2040c1", "refuses"),
    ("Z1-4:vpmaddubsw_z", "vpmaddubsw %zmm1, %zmm2, %zmm0", "62f26d4804c1", "refuses"),
    ("Z1-4:vpmaddubsw_z_hi", "vpmaddubsw %zmm17, %zmm18, %zmm16", "62a26d4004c1", "refuses"),
    ("Z1-4:vpmaddubsw_y", "{evex} vpmaddubsw %ymm1, %ymm2, %ymm0", "62f26d2804c1", "refuses"),
    ("Z1-4:vpmaddubsw_y_hi", "vpmaddubsw %ymm17, %ymm18, %ymm16", "62a26d2004c1", "refuses"),
    ("Z1-4:vpmaddubsw_x", "{evex} vpmaddubsw %xmm1, %xmm2, %xmm0", "62f26d0804c1", "refuses"),
    ("Z1-4:vpmaddubsw_x_hi", "vpmaddubsw %xmm17, %xmm18, %xmm16", "62a26d0004c1", "refuses"),
    ("Z1-4:vpshufb_z", "vpshufb %zmm1, %zmm2, %zmm0", "62f26d4800c1", "refuses"),
    ("Z1-4:vpshufb_z_hi", "vpshufb %zmm17, %zmm18, %zmm16", "62a26d4000c1", "refuses"),
    ("Z1-4:vpshufb_y", "{evex} vpshufb %ymm1, %ymm2, %ymm0", "62f26d2800c1", "refuses"),
    ("Z1-4:vpshufb_y_hi", "vpshufb %ymm17, %ymm18, %ymm16", "62a26d2000c1", "refuses"),
    ("Z1-4:vpshufb_x", "{evex} vpshufb %xmm1, %xmm2, %xmm0", "62f26d0800c1", "refuses"),
    ("Z1-4:vpshufb_x_hi", "vpshufb %xmm17, %xmm18, %xmm16", "62a26d0000c1", "refuses"),
    ("Z1-4:vpaddsw_z", "vpaddsw %zmm1, %zmm2, %zmm0", "62f16d48edc1", "refuses"),
    ("Z1-4:vpaddsw_z_hi", "vpaddsw %zmm17, %zmm18, %zmm16", "62a16d40edc1", "refuses"),
    ("Z1-4:vpaddsw_y", "{evex} vpaddsw %ymm1, %ymm2, %ymm0", "62f16d28edc1", "refuses"),
    ("Z1-4:vpaddsw_y_hi", "vpaddsw %ymm17, %ymm18, %ymm16", "62a16d20edc1", "refuses"),
    ("Z1-4:vpaddsw_x", "{evex} vpaddsw %xmm1, %xmm2, %xmm0", "62f16d08edc1", "refuses"),
    ("Z1-4:vpaddsw_x_hi", "vpaddsw %xmm17, %xmm18, %xmm16", "62a16d00edc1", "refuses"),
    ("Z1-4:vpunpcklwd_z", "vpunpcklwd %zmm1, %zmm2, %zmm0", "62f16d4861c1", "refuses"),
    ("Z1-4:vpunpcklwd_z_hi", "vpunpcklwd %zmm17, %zmm18, %zmm16", "62a16d4061c1", "refuses"),
    ("Z1-4:vpunpcklwd_y", "{evex} vpunpcklwd %ymm1, %ymm2, %ymm0", "62f16d2861c1", "refuses"),
    ("Z1-4:vpunpcklwd_y_hi", "vpunpcklwd %ymm17, %ymm18, %ymm16", "62a16d2061c1", "refuses"),
    ("Z1-4:vpunpcklwd_x", "{evex} vpunpcklwd %xmm1, %xmm2, %xmm0", "62f16d0861c1", "refuses"),
    ("Z1-4:vpunpcklwd_x_hi", "vpunpcklwd %xmm17, %xmm18, %xmm16", "62a16d0061c1", "refuses"),
    ("Z1-4:vpunpckhwd_z", "vpunpckhwd %zmm1, %zmm2, %zmm0", "62f16d4869c1", "refuses"),
    ("Z1-4:vpunpckhwd_z_hi", "vpunpckhwd %zmm17, %zmm18, %zmm16", "62a16d4069c1", "refuses"),
    ("Z1-4:vpunpckhwd_y", "{evex} vpunpckhwd %ymm1, %ymm2, %ymm0", "62f16d2869c1", "refuses"),
    ("Z1-4:vpunpckhwd_y_hi", "vpunpckhwd %ymm17, %ymm18, %ymm16", "62a16d2069c1", "refuses"),
    ("Z1-4:vpunpckhwd_x", "{evex} vpunpckhwd %xmm1, %xmm2, %xmm0", "62f16d0869c1", "refuses"),
    ("Z1-4:vpunpckhwd_x_hi", "vpunpckhwd %xmm17, %xmm18, %xmm16", "62a16d0069c1", "refuses"),
    ("Z1-4:vpsubw_z", "vpsubw %zmm1, %zmm2, %zmm0", "62f16d48f9c1", "refuses"),
    ("Z1-4:vpsubw_z_hi", "vpsubw %zmm17, %zmm18, %zmm16", "62a16d40f9c1", "refuses"),
    ("Z1-4:vpsubw_y", "{evex} vpsubw %ymm1, %ymm2, %ymm0", "62f16d28f9c1", "refuses"),
    ("Z1-4:vpsubw_y_hi", "vpsubw %ymm17, %ymm18, %ymm16", "62a16d20f9c1", "refuses"),
    ("Z1-4:vpsubw_x", "{evex} vpsubw %xmm1, %xmm2, %xmm0", "62f16d08f9c1", "refuses"),
    ("Z1-4:vpsubw_x_hi", "vpsubw %xmm17, %xmm18, %xmm16", "62a16d00f9c1", "refuses"),
    ("Z1-4:vpsubd_z", "vpsubd %zmm1, %zmm2, %zmm0", "62f16d48fac1", "refuses"),
    ("Z1-4:vpsubd_z_hi", "vpsubd %zmm17, %zmm18, %zmm16", "62a16d40fac1", "refuses"),
    ("Z1-4:vpsubsw_z", "vpsubsw %zmm1, %zmm2, %zmm0", "62f16d48e9c1", "refuses"),
    ("Z1-4:vpsubsw_z_hi", "vpsubsw %zmm17, %zmm18, %zmm16", "62a16d40e9c1", "refuses"),
    ("Z1-4:vpsubsw_y", "{evex} vpsubsw %ymm1, %ymm2, %ymm0", "62f16d28e9c1", "refuses"),
    ("Z1-4:vpsubsw_y_hi", "vpsubsw %ymm17, %ymm18, %ymm16", "62a16d20e9c1", "refuses"),
    ("Z1-4:vpsubsw_x", "{evex} vpsubsw %xmm1, %xmm2, %xmm0", "62f16d08e9c1", "refuses"),
    ("Z1-4:vpsubsw_x_hi", "vpsubsw %xmm17, %xmm18, %xmm16", "62a16d00e9c1", "refuses"),
    ("Z1-4:vpackssdw_z", "vpackssdw %zmm1, %zmm2, %zmm0", "62f16d486bc1", "refuses"),
    ("Z1-4:vpackssdw_z_hi", "vpackssdw %zmm17, %zmm18, %zmm16", "62a16d406bc1", "refuses"),
    ("Z1-4:vpackssdw_y", "{evex} vpackssdw %ymm1, %ymm2, %ymm0", "62f16d286bc1", "refuses"),
    ("Z1-4:vpackssdw_y_hi", "vpackssdw %ymm17, %ymm18, %ymm16", "62a16d206bc1", "refuses"),
    ("Z1-4:vpackssdw_x", "{evex} vpackssdw %xmm1, %xmm2, %xmm0", "62f16d086bc1", "refuses"),
    ("Z1-4:vpackssdw_x_hi", "vpackssdw %xmm17, %xmm18, %xmm16", "62a16d006bc1", "refuses"),
    ("Z1-4:vpackuswb_z", "vpackuswb %zmm1, %zmm2, %zmm0", "62f16d4867c1", "refuses"),
    ("Z1-4:vpackuswb_z_hi", "vpackuswb %zmm17, %zmm18, %zmm16", "62a16d4067c1", "refuses"),
    ("Z1-4:vpackuswb_y", "{evex} vpackuswb %ymm1, %ymm2, %ymm0", "62f16d2867c1", "refuses"),
    ("Z1-4:vpackuswb_y_hi", "vpackuswb %ymm17, %ymm18, %ymm16", "62a16d2067c1", "refuses"),
    ("Z1-4:vpackuswb_x", "{evex} vpackuswb %xmm1, %xmm2, %xmm0", "62f16d0867c1", "refuses"),
    ("Z1-4:vpackuswb_x_hi", "vpackuswb %xmm17, %xmm18, %xmm16", "62a16d0067c1", "refuses"),
    ("Z1-4:vpunpcklbw_z", "vpunpcklbw %zmm1, %zmm2, %zmm0", "62f16d4860c1", "refuses"),
    ("Z1-4:vpunpcklbw_z_hi", "vpunpcklbw %zmm17, %zmm18, %zmm16", "62a16d4060c1", "refuses"),
    ("Z1-4:vpunpcklbw_y", "{evex} vpunpcklbw %ymm1, %ymm2, %ymm0", "62f16d2860c1", "refuses"),
    ("Z1-4:vpunpcklbw_y_hi", "vpunpcklbw %ymm17, %ymm18, %ymm16", "62a16d2060c1", "refuses"),
    ("Z1-4:vpunpcklbw_x", "{evex} vpunpcklbw %xmm1, %xmm2, %xmm0", "62f16d0860c1", "refuses"),
    ("Z1-4:vpunpcklbw_x_hi", "vpunpcklbw %xmm17, %xmm18, %xmm16", "62a16d0060c1", "refuses"),
    ("Z1-4:vpminsd_z", "vpminsd %zmm1, %zmm2, %zmm0", "62f26d4839c1", "refuses"),
    ("Z1-4:vpminsd_z_hi", "vpminsd %zmm17, %zmm18, %zmm16", "62a26d4039c1", "refuses"),
    ("Z1-4:vpmaxsd_z", "vpmaxsd %zmm1, %zmm2, %zmm0", "62f26d483dc1", "refuses"),
    ("Z1-4:vpmaxsd_z_hi", "vpmaxsd %zmm17, %zmm18, %zmm16", "62a26d403dc1", "refuses"),
    ("Z1-4:vpunpckhbw_z", "vpunpckhbw %zmm1, %zmm2, %zmm0", "62f16d4868c1", "refuses"),
    ("Z1-4:vpunpckhbw_z_hi", "vpunpckhbw %zmm17, %zmm18, %zmm16", "62a16d4068c1", "refuses"),
    ("Z1-4:vpunpckhbw_y", "{evex} vpunpckhbw %ymm1, %ymm2, %ymm0", "62f16d2868c1", "refuses"),
    ("Z1-4:vpunpckhbw_y_hi", "vpunpckhbw %ymm17, %ymm18, %ymm16", "62a16d2068c1", "refuses"),
    ("Z1-4:vpunpcklqdq_z", "vpunpcklqdq %zmm1, %zmm2, %zmm0", "62f1ed486cc1", "refuses"),
    ("Z1-4:vpunpcklqdq_z_hi", "vpunpcklqdq %zmm17, %zmm18, %zmm16", "62a1ed406cc1", "refuses"),
    ("Z1-4:vpunpcklqdq_y", "{evex} vpunpcklqdq %ymm1, %ymm2, %ymm0", "62f1ed286cc1", "refuses"),
    ("Z1-4:vpunpcklqdq_y_hi", "vpunpcklqdq %ymm17, %ymm18, %ymm16", "62a1ed206cc1", "refuses"),
    ("Z1-4:vpunpcklqdq_x", "{evex} vpunpcklqdq %xmm1, %xmm2, %xmm0", "62f1ed086cc1", "refuses"),
    ("Z1-4:vpunpcklqdq_x_hi", "vpunpcklqdq %xmm17, %xmm18, %xmm16", "62a1ed006cc1", "refuses"),
    ("Z1-4:vpunpckhqdq_z", "vpunpckhqdq %zmm1, %zmm2, %zmm0", "62f1ed486dc1", "refuses"),
    ("Z1-4:vpunpckhqdq_z_hi", "vpunpckhqdq %zmm17, %zmm18, %zmm16", "62a1ed406dc1", "refuses"),
    ("Z1-4:vpunpckhqdq_y", "{evex} vpunpckhqdq %ymm1, %ymm2, %ymm0", "62f1ed286dc1", "refuses"),
    ("Z1-4:vpunpckhqdq_y_hi", "vpunpckhqdq %ymm17, %ymm18, %ymm16", "62a1ed206dc1", "refuses"),
    ("Z1-4:vpunpckhqdq_x", "{evex} vpunpckhqdq %xmm1, %xmm2, %xmm0", "62f1ed086dc1", "refuses"),
    ("Z1-4:vpunpckhqdq_x_hi", "vpunpckhqdq %xmm17, %xmm18, %xmm16", "62a1ed006dc1", "refuses"),
    ("Z1-4:vpunpckldq_z", "vpunpckldq %zmm1, %zmm2, %zmm0", "62f16d4862c1", "refuses"),
    ("Z1-4:vpunpckldq_z_hi", "vpunpckldq %zmm17, %zmm18, %zmm16", "62a16d4062c1", "refuses"),
    ("Z1-4:vpunpckldq_y", "{evex} vpunpckldq %ymm1, %ymm2, %ymm0", "62f16d2862c1", "refuses"),
    ("Z1-4:vpunpckldq_y_hi", "vpunpckldq %ymm17, %ymm18, %ymm16", "62a16d2062c1", "refuses"),
    ("Z1-4:vpunpckldq_x", "{evex} vpunpckldq %xmm1, %xmm2, %xmm0", "62f16d0862c1", "refuses"),
    ("Z1-4:vpunpckldq_x_hi", "vpunpckldq %xmm17, %xmm18, %xmm16", "62a16d0062c1", "refuses"),
    ("Z1-4:vpmullw_z", "vpmullw %zmm1, %zmm2, %zmm0", "62f16d48d5c1", "refuses"),
    ("Z1-4:vpmullw_z_hi", "vpmullw %zmm17, %zmm18, %zmm16", "62a16d40d5c1", "refuses"),
    ("Z1-4:vpmullw_y", "{evex} vpmullw %ymm1, %ymm2, %ymm0", "62f16d28d5c1", "refuses"),
    ("Z1-4:vpmullw_y_hi", "vpmullw %ymm17, %ymm18, %ymm16", "62a16d20d5c1", "refuses"),
    ("Z1-4:vpmullw_x", "{evex} vpmullw %xmm1, %xmm2, %xmm0", "62f16d08d5c1", "refuses"),
    ("Z1-4:vpmullw_x_hi", "vpmullw %xmm17, %xmm18, %xmm16", "62a16d00d5c1", "refuses"),
    ("Z1-4:vpunpckhdq_z", "vpunpckhdq %zmm1, %zmm2, %zmm0", "62f16d486ac1", "refuses"),
    ("Z1-4:vpunpckhdq_z_hi", "vpunpckhdq %zmm17, %zmm18, %zmm16", "62a16d406ac1", "refuses"),
    ("Z1-4:vpunpckhdq_y", "{evex} vpunpckhdq %ymm1, %ymm2, %ymm0", "62f16d286ac1", "refuses"),
    ("Z1-4:vpunpckhdq_y_hi", "vpunpckhdq %ymm17, %ymm18, %ymm16", "62a16d206ac1", "refuses"),
    ("Z1-4:vpsubusb_z", "vpsubusb %zmm1, %zmm2, %zmm0", "62f16d48d8c1", "refuses"),
    ("Z1-4:vpsubusb_z_hi", "vpsubusb %zmm17, %zmm18, %zmm16", "62a16d40d8c1", "refuses"),
    ("Z1-4:vpsubusb_y", "{evex} vpsubusb %ymm1, %ymm2, %ymm0", "62f16d28d8c1", "refuses"),
    ("Z1-4:vpsubusb_y_hi", "vpsubusb %ymm17, %ymm18, %ymm16", "62a16d20d8c1", "refuses"),
    ("Z1-4:vpminub_z", "vpminub %zmm1, %zmm2, %zmm0", "62f16d48dac1", "refuses"),
    ("Z1-4:vpminub_z_hi", "vpminub %zmm17, %zmm18, %zmm16", "62a16d40dac1", "refuses"),
    ("Z1-4:vpminub_y", "{evex} vpminub %ymm1, %ymm2, %ymm0", "62f16d28dac1", "refuses"),
    ("Z1-4:vpminub_y_hi", "vpminub %ymm17, %ymm18, %ymm16", "62a16d20dac1", "refuses"),
    ("Z1-4:vpminub_x", "{evex} vpminub %xmm1, %xmm2, %xmm0", "62f16d08dac1", "refuses"),
    ("Z1-4:vpminub_x_hi", "vpminub %xmm17, %xmm18, %xmm16", "62a16d00dac1", "refuses"),
    ("Z1-4:vpmaddwd_z", "vpmaddwd %zmm1, %zmm2, %zmm0", "62f16d48f5c1", "refuses"),
    ("Z1-4:vpmaddwd_z_hi", "vpmaddwd %zmm17, %zmm18, %zmm16", "62a16d40f5c1", "refuses"),
    ("Z1-4:vpmaddwd_y", "{evex} vpmaddwd %ymm1, %ymm2, %ymm0", "62f16d28f5c1", "refuses"),
    ("Z1-4:vpmaddwd_y_hi", "vpmaddwd %ymm17, %ymm18, %ymm16", "62a16d20f5c1", "refuses"),
    ("Z1-4:vpmaddwd_x", "{evex} vpmaddwd %xmm1, %xmm2, %xmm0", "62f16d08f5c1", "refuses"),
    ("Z1-4:vpmaddwd_x_hi", "vpmaddwd %xmm17, %xmm18, %xmm16", "62a16d00f5c1", "refuses"),
    ("Z1-4:vpsubb_z", "vpsubb %zmm1, %zmm2, %zmm0", "62f16d48f8c1", "refuses"),
    ("Z1-4:vpsubb_z_hi", "vpsubb %zmm17, %zmm18, %zmm16", "62a16d40f8c1", "refuses"),
    ("Z1-4:vpsubb_y", "{evex} vpsubb %ymm1, %ymm2, %ymm0", "62f16d28f8c1", "refuses"),
    ("Z1-4:vpsubb_y_hi", "vpsubb %ymm17, %ymm18, %ymm16", "62a16d20f8c1", "refuses"),
    ("Z1-4:vpsubb_x", "{evex} vpsubb %xmm1, %xmm2, %xmm0", "62f16d08f8c1", "refuses"),
    ("Z1-4:vpsubb_x_hi", "vpsubb %xmm17, %xmm18, %xmm16", "62a16d00f8c1", "refuses"),
    ("Z1-4:vpminsw_z", "vpminsw %zmm1, %zmm2, %zmm0", "62f16d48eac1", "refuses"),
    ("Z1-4:vpminsw_z_hi", "vpminsw %zmm17, %zmm18, %zmm16", "62a16d40eac1", "refuses"),
    ("Z1-4:vpminsw_y", "{evex} vpminsw %ymm1, %ymm2, %ymm0", "62f16d28eac1", "refuses"),
    ("Z1-4:vpminsw_y_hi", "vpminsw %ymm17, %ymm18, %ymm16", "62a16d20eac1", "refuses"),
    ("Z1-4:vpminsw_x", "{evex} vpminsw %xmm1, %xmm2, %xmm0", "62f16d08eac1", "refuses"),
    ("Z1-4:vpminsw_x_hi", "vpminsw %xmm17, %xmm18, %xmm16", "62a16d00eac1", "refuses"),
    ("Z1-4:vpmaxsw_z", "vpmaxsw %zmm1, %zmm2, %zmm0", "62f16d48eec1", "refuses"),
    ("Z1-4:vpmaxsw_z_hi", "vpmaxsw %zmm17, %zmm18, %zmm16", "62a16d40eec1", "refuses"),
    ("Z1-4:vpmaxsw_y", "{evex} vpmaxsw %ymm1, %ymm2, %ymm0", "62f16d28eec1", "refuses"),
    ("Z1-4:vpmaxsw_y_hi", "vpmaxsw %ymm17, %ymm18, %ymm16", "62a16d20eec1", "refuses"),
    ("Z1-4:vpmaxsw_x", "{evex} vpmaxsw %xmm1, %xmm2, %xmm0", "62f16d08eec1", "refuses"),
    ("Z1-4:vpmaxsw_x_hi", "vpmaxsw %xmm17, %xmm18, %xmm16", "62a16d00eec1", "refuses"),
    ("Z1-4:vpsadbw_z", "vpsadbw %zmm1, %zmm2, %zmm0", "62f16d48f6c1", "refuses"),
    ("Z1-4:vpsadbw_z_hi", "vpsadbw %zmm17, %zmm18, %zmm16", "62a16d40f6c1", "refuses"),
    ("Z1-4:vpsadbw_y", "{evex} vpsadbw %ymm1, %ymm2, %ymm0", "62f16d28f6c1", "refuses"),
    ("Z1-4:vpsadbw_y_hi", "vpsadbw %ymm17, %ymm18, %ymm16", "62a16d20f6c1", "refuses"),
    ("Z1-4:vpmulhw_z", "vpmulhw %zmm1, %zmm2, %zmm0", "62f16d48e5c1", "refuses"),
    ("Z1-4:vpmulhw_z_hi", "vpmulhw %zmm17, %zmm18, %zmm16", "62a16d40e5c1", "refuses"),
    ("Z1-4:vpmulhw_y", "{evex} vpmulhw %ymm1, %ymm2, %ymm0", "62f16d28e5c1", "refuses"),
    ("Z1-4:vpmulhw_y_hi", "vpmulhw %ymm17, %ymm18, %ymm16", "62a16d20e5c1", "refuses"),
    ("Z1-4:vpmulhw_x", "{evex} vpmulhw %xmm1, %xmm2, %xmm0", "62f16d08e5c1", "refuses"),
    ("Z1-4:vpmulhw_x_hi", "vpmulhw %xmm17, %xmm18, %xmm16", "62a16d00e5c1", "refuses"),
    ("Z1-4:vpmaxub_z", "vpmaxub %zmm1, %zmm2, %zmm0", "62f16d48dec1", "refuses"),
    ("Z1-4:vpmaxub_z_hi", "vpmaxub %zmm17, %zmm18, %zmm16", "62a16d40dec1", "refuses"),
    ("Z1-4:vpmaxub_y", "{evex} vpmaxub %ymm1, %ymm2, %ymm0", "62f16d28dec1", "refuses"),
    ("Z1-4:vpmaxub_y_hi", "vpmaxub %ymm17, %ymm18, %ymm16", "62a16d20dec1", "refuses"),
    ("Z1-4:vpsubusw_z", "vpsubusw %zmm1, %zmm2, %zmm0", "62f16d48d9c1", "refuses"),
    ("Z1-4:vpsubusw_z_hi", "vpsubusw %zmm17, %zmm18, %zmm16", "62a16d40d9c1", "refuses"),
    ("Z1-4:vpsubusw_y", "{evex} vpsubusw %ymm1, %ymm2, %ymm0", "62f16d28d9c1", "refuses"),
    ("Z1-4:vpsubusw_y_hi", "vpsubusw %ymm17, %ymm18, %ymm16", "62a16d20d9c1", "refuses"),
    ("Z1-4:vpaddb_z", "vpaddb %zmm1, %zmm2, %zmm0", "62f16d48fcc1", "refuses"),
    ("Z1-4:vpaddb_z_hi", "vpaddb %zmm17, %zmm18, %zmm16", "62a16d40fcc1", "refuses"),
    ("Z1-4:vpaddb_y", "{evex} vpaddb %ymm1, %ymm2, %ymm0", "62f16d28fcc1", "refuses"),
    ("Z1-4:vpaddb_y_hi", "vpaddb %ymm17, %ymm18, %ymm16", "62a16d20fcc1", "refuses"),
    ("Z1-4:vpaddsb_z", "vpaddsb %zmm1, %zmm2, %zmm0", "62f16d48ecc1", "refuses"),
    ("Z1-4:vpaddsb_z_hi", "vpaddsb %zmm17, %zmm18, %zmm16", "62a16d40ecc1", "refuses"),
    ("Z1-4:vpavgw_z", "vpavgw %zmm1, %zmm2, %zmm0", "62f16d48e3c1", "refuses"),
    ("Z1-4:vpavgw_z_hi", "vpavgw %zmm17, %zmm18, %zmm16", "62a16d40e3c1", "refuses"),
    ("Z1-4:vpavgw_y", "{evex} vpavgw %ymm1, %ymm2, %ymm0", "62f16d28e3c1", "refuses"),
    ("Z1-4:vpavgw_y_hi", "vpavgw %ymm17, %ymm18, %ymm16", "62a16d20e3c1", "refuses"),
    ("Z1-4:vpavgw_x", "{evex} vpavgw %xmm1, %xmm2, %xmm0", "62f16d08e3c1", "refuses"),
    ("Z1-4:vpavgw_x_hi", "vpavgw %xmm17, %xmm18, %xmm16", "62a16d00e3c1", "refuses"),
    ("Z1-4:vpackusdw_z", "vpackusdw %zmm1, %zmm2, %zmm0", "62f26d482bc1", "refuses"),
    ("Z1-4:vpackusdw_z_hi", "vpackusdw %zmm17, %zmm18, %zmm16", "62a26d402bc1", "refuses"),
    ("Z1-4:vpackusdw_y", "{evex} vpackusdw %ymm1, %ymm2, %ymm0", "62f26d282bc1", "refuses"),
    ("Z1-4:vpackusdw_y_hi", "vpackusdw %ymm17, %ymm18, %ymm16", "62a26d202bc1", "refuses"),
    ("Z1-4:vpackusdw_x", "{evex} vpackusdw %xmm1, %xmm2, %xmm0", "62f26d082bc1", "refuses"),
    ("Z1-4:vpackusdw_x_hi", "vpackusdw %xmm17, %xmm18, %xmm16", "62a26d002bc1", "refuses"),
    ("Z1-4:vpmaxuw_z", "vpmaxuw %zmm1, %zmm2, %zmm0", "62f26d483ec1", "refuses"),
    ("Z1-4:vpmaxuw_z_hi", "vpmaxuw %zmm17, %zmm18, %zmm16", "62a26d403ec1", "refuses"),
    ("Z1-4:vpminud_z", "vpminud %zmm1, %zmm2, %zmm0", "62f26d483bc1", "refuses"),
    ("Z1-4:vpminud_z_hi", "vpminud %zmm17, %zmm18, %zmm16", "62a26d403bc1", "refuses"),
    ("Z1-4:vpminud_y", "{evex} vpminud %ymm1, %ymm2, %ymm0", "62f26d283bc1", "refuses"),
    ("Z1-4:vpminud_y_hi", "vpminud %ymm17, %ymm18, %ymm16", "62a26d203bc1", "refuses"),
    ("Z1-4:vpminuw_z", "vpminuw %zmm1, %zmm2, %zmm0", "62f26d483ac1", "refuses"),
    ("Z1-4:vpminuw_z_hi", "vpminuw %zmm17, %zmm18, %zmm16", "62a26d403ac1", "refuses"),
    ("Z1-4:vpminuw_y", "{evex} vpminuw %ymm1, %ymm2, %ymm0", "62f26d283ac1", "refuses"),
    ("Z1-4:vpminuw_y_hi", "vpminuw %ymm17, %ymm18, %ymm16", "62a26d203ac1", "refuses"),
    ("Z1-4:vpminuw_x", "{evex} vpminuw %xmm1, %xmm2, %xmm0", "62f26d083ac1", "refuses"),
    ("Z1-4:vpminuw_x_hi", "vpminuw %xmm17, %xmm18, %xmm16", "62a26d003ac1", "refuses"),
    ("Z1-4:vandpd_z", "vandpd %zmm1, %zmm2, %zmm0", "62f1ed4854c1", "refuses"),
    ("Z1-4:vandpd_z_hi", "vandpd %zmm17, %zmm18, %zmm16", "62a1ed4054c1", "refuses"),
    ("Z1-4:vpaddq_z", "vpaddq %zmm1, %zmm2, %zmm0", "62f1ed48d4c1", "refuses"),
    ("Z1-4:vpaddq_z_hi", "vpaddq %zmm17, %zmm18, %zmm16", "62a1ed40d4c1", "refuses"),
    ("Z1-4:vandps_z", "vandps %zmm1, %zmm2, %zmm0", "62f16c4854c1", "refuses"),
    ("Z1-4:vandps_z_hi", "vandps %zmm17, %zmm18, %zmm16", "62a16c4054c1", "refuses"),
    ("Z1-4:vpacksswb_z", "vpacksswb %zmm1, %zmm2, %zmm0", "62f16d4863c1", "refuses"),
    ("Z1-4:vpacksswb_z_hi", "vpacksswb %zmm17, %zmm18, %zmm16", "62a16d4063c1", "refuses"),
    ("Z1-4:vpacksswb_y", "{evex} vpacksswb %ymm1, %ymm2, %ymm0", "62f16d2863c1", "refuses"),
    ("Z1-4:vpacksswb_y_hi", "vpacksswb %ymm17, %ymm18, %ymm16", "62a16d2063c1", "refuses"),
    ("Z1-4:vpacksswb_x", "{evex} vpacksswb %xmm1, %xmm2, %xmm0", "62f16d0863c1", "refuses"),
    ("Z1-4:vpacksswb_x_hi", "vpacksswb %xmm17, %xmm18, %xmm16", "62a16d0063c1", "refuses"),
    ("Z1-4:vpaddusw_z", "vpaddusw %zmm1, %zmm2, %zmm0", "62f16d48ddc1", "refuses"),
    ("Z1-4:vpaddusw_z_hi", "vpaddusw %zmm17, %zmm18, %zmm16", "62a16d40ddc1", "refuses"),
    ("Z1-4:vpaddusb_z", "vpaddusb %zmm1, %zmm2, %zmm0", "62f16d48dcc1", "refuses"),
    ("Z1-4:vpaddusb_z_hi", "vpaddusb %zmm17, %zmm18, %zmm16", "62a16d40dcc1", "refuses"),
    ("Z1-4:vpaddusb_y", "{evex} vpaddusb %ymm1, %ymm2, %ymm0", "62f16d28dcc1", "refuses"),
    ("Z1-4:vpaddusb_y_hi", "vpaddusb %ymm17, %ymm18, %ymm16", "62a16d20dcc1", "refuses"),
    ("Z1-4:vorpd_z", "vorpd %zmm1, %zmm2, %zmm0", "62f1ed4856c1", "refuses"),
    ("Z1-4:vorpd_z_hi", "vorpd %zmm17, %zmm18, %zmm16", "62a1ed4056c1", "refuses"),
    ("Z1-4:vxorpd_z", "vxorpd %zmm1, %zmm2, %zmm0", "62f1ed4857c1", "refuses"),
    ("Z1-4:vxorpd_z_hi", "vxorpd %zmm17, %zmm18, %zmm16", "62a1ed4057c1", "refuses"),
    ("Z1-4:vxorps_z", "vxorps %zmm1, %zmm2, %zmm0", "62f16c4857c1", "refuses"),
    ("Z1-4:vxorps_z_hi", "vxorps %zmm17, %zmm18, %zmm16", "62a16c4057c1", "refuses"),
    ("Z1-4:vpavgb_z", "vpavgb %zmm1, %zmm2, %zmm0", "62f16d48e0c1", "refuses"),
    ("Z1-4:vpavgb_z_hi", "vpavgb %zmm17, %zmm18, %zmm16", "62a16d40e0c1", "refuses"),
    ("Z1-4:vpavgb_y", "{evex} vpavgb %ymm1, %ymm2, %ymm0", "62f16d28e0c1", "refuses"),
    ("Z1-4:vpavgb_y_hi", "vpavgb %ymm17, %ymm18, %ymm16", "62a16d20e0c1", "refuses"),
    ("Z1-4:vpsubsb_z", "vpsubsb %zmm1, %zmm2, %zmm0", "62f16d48e8c1", "refuses"),
    ("Z1-4:vpsubsb_z_hi", "vpsubsb %zmm17, %zmm18, %zmm16", "62a16d40e8c1", "refuses"),
    ("Z1-4:vorps_z", "vorps %zmm1, %zmm2, %zmm0", "62f16c4856c1", "refuses"),
    ("Z1-4:vorps_z_hi", "vorps %zmm17, %zmm18, %zmm16", "62a16c4056c1", "refuses"),
    ("Z1-4:vpmulhuw_z", "vpmulhuw %zmm1, %zmm2, %zmm0", "62f16d48e4c1", "refuses"),
    ("Z1-4:vpmulhuw_z_hi", "vpmulhuw %zmm17, %zmm18, %zmm16", "62a16d40e4c1", "refuses"),
    ("Z1-4:vandnps_z", "vandnps %zmm1, %zmm2, %zmm0", "62f16c4855c1", "refuses"),
    ("Z1-4:vandnps_z_hi", "vandnps %zmm17, %zmm18, %zmm16", "62a16c4055c1", "refuses"),
    ("Z1-4:vandnpd_z", "vandnpd %zmm1, %zmm2, %zmm0", "62f1ed4855c1", "refuses"),
    ("Z1-4:vandnpd_z_hi", "vandnpd %zmm17, %zmm18, %zmm16", "62a1ed4055c1", "refuses"),
    ("Z1-4:vpsubq_z", "vpsubq %zmm1, %zmm2, %zmm0", "62f1ed48fbc1", "refuses"),
    ("Z1-4:vpsubq_z_hi", "vpsubq %zmm17, %zmm18, %zmm16", "62a1ed40fbc1", "refuses"),
    # ⭐ Z1-5 (D487 P1): family A2, the shifts, one encoding per (mnemonic, spelling, width) cell the corpus uses (33), at
    # registers 16-31 and in EVEX form at registers 0-15 (`{evex}` where clang would choose VEX). The imm forms are NDD: the
    # destination is EVEX.vvvv plus V′. `_mzz` reads a 16-byte COUNT, `_imz` a len/8-byte SOURCE (EVEX-only). Bytes: clang's,
    # one assembly unit, each read back as EVEX (62) and as its own mnemonic. Declared to refuse; the control is the
    # legacy SSE shifts below, which execute (D487 §4: the `V7:` VEX.256 twins above refuse too).
    ("Z1-5:vpsrad_izz", "vpsrad $0x5, %zmm1, %zmm0", "62f17d4872e105", "refuses"),
    ("Z1-5:vpsrad_izz_hi", "vpsrad $0x5, %zmm17, %zmm16", "62b17d4072e105", "refuses"),
    ("Z1-5:vpsrad_iyy", "{evex} vpsrad $0x5, %ymm1, %ymm0", "62f17d2872e105", "refuses"),
    ("Z1-5:vpsrad_iyy_hi", "vpsrad $0x5, %ymm17, %ymm16", "62b17d2072e105", "refuses"),
    ("Z1-5:vpsrad_ixx", "{evex} vpsrad $0x5, %xmm1, %xmm0", "62f17d0872e105", "refuses"),
    ("Z1-5:vpsrad_ixx_hi", "vpsrad $0x5, %xmm17, %xmm16", "62b17d0072e105", "refuses"),
    ("Z1-5:vpsrlw_izz", "vpsrlw $0x5, %zmm1, %zmm0", "62f17d4871d105", "refuses"),
    ("Z1-5:vpsrlw_izz_hi", "vpsrlw $0x5, %zmm17, %zmm16", "62b17d4071d105", "refuses"),
    ("Z1-5:vpsrlw_iyy", "{evex} vpsrlw $0x5, %ymm1, %ymm0", "62f17d2871d105", "refuses"),
    ("Z1-5:vpsrlw_iyy_hi", "vpsrlw $0x5, %ymm17, %ymm16", "62b17d2071d105", "refuses"),
    ("Z1-5:vpsrlw_mzz", "vpsrlw (%rbx), %zmm2, %zmm0", "62f16d48d103", "refuses"),
    ("Z1-5:vpsrlw_mzz_hi", "vpsrlw (%rbx), %zmm18, %zmm16", "62e16d40d103", "refuses"),
    ("Z1-5:vpsrlw_ixx", "{evex} vpsrlw $0x5, %xmm1, %xmm0", "62f17d0871d105", "refuses"),
    ("Z1-5:vpsrlw_ixx_hi", "vpsrlw $0x5, %xmm17, %xmm16", "62b17d0071d105", "refuses"),
    ("Z1-5:vpsrlw_imz", "vpsrlw $0x5, (%rbx), %zmm0", "62f17d48711305", "refuses"),
    ("Z1-5:vpsrlw_imz_hi", "vpsrlw $0x5, (%rbx), %zmm16", "62f17d40711305", "refuses"),
    ("Z1-5:vpslld_izz", "vpslld $0x5, %zmm1, %zmm0", "62f17d4872f105", "refuses"),
    ("Z1-5:vpslld_izz_hi", "vpslld $0x5, %zmm17, %zmm16", "62b17d4072f105", "refuses"),
    ("Z1-5:vpslld_iyy", "{evex} vpslld $0x5, %ymm1, %ymm0", "62f17d2872f105", "refuses"),
    ("Z1-5:vpslld_iyy_hi", "vpslld $0x5, %ymm17, %ymm16", "62b17d2072f105", "refuses"),
    ("Z1-5:vpslld_ixx", "{evex} vpslld $0x5, %xmm1, %xmm0", "62f17d0872f105", "refuses"),
    ("Z1-5:vpslld_ixx_hi", "vpslld $0x5, %xmm17, %xmm16", "62b17d0072f105", "refuses"),
    ("Z1-5:vpsraw_izz", "vpsraw $0x5, %zmm1, %zmm0", "62f17d4871e105", "refuses"),
    ("Z1-5:vpsraw_izz_hi", "vpsraw $0x5, %zmm17, %zmm16", "62b17d4071e105", "refuses"),
    ("Z1-5:vpsraw_iyy", "{evex} vpsraw $0x5, %ymm1, %ymm0", "62f17d2871e105", "refuses"),
    ("Z1-5:vpsraw_iyy_hi", "vpsraw $0x5, %ymm17, %ymm16", "62b17d2071e105", "refuses"),
    ("Z1-5:vpsraw_ixx", "{evex} vpsraw $0x5, %xmm1, %xmm0", "62f17d0871e105", "refuses"),
    ("Z1-5:vpsraw_ixx_hi", "vpsraw $0x5, %xmm17, %xmm16", "62b17d0071e105", "refuses"),
    ("Z1-5:vpsrld_izz", "vpsrld $0x5, %zmm1, %zmm0", "62f17d4872d105", "refuses"),
    ("Z1-5:vpsrld_izz_hi", "vpsrld $0x5, %zmm17, %zmm16", "62b17d4072d105", "refuses"),
    ("Z1-5:vpsrld_ixx", "{evex} vpsrld $0x5, %xmm1, %xmm0", "62f17d0872d105", "refuses"),
    ("Z1-5:vpsrld_ixx_hi", "vpsrld $0x5, %xmm17, %xmm16", "62b17d0072d105", "refuses"),
    ("Z1-5:vpsrld_iyy", "{evex} vpsrld $0x5, %ymm1, %ymm0", "62f17d2872d105", "refuses"),
    ("Z1-5:vpsrld_iyy_hi", "vpsrld $0x5, %ymm17, %ymm16", "62b17d2072d105", "refuses"),
    ("Z1-5:vpsrld_imz", "vpsrld $0x5, (%rbx), %zmm0", "62f17d48721305", "refuses"),
    ("Z1-5:vpsrld_imz_hi", "vpsrld $0x5, (%rbx), %zmm16", "62f17d40721305", "refuses"),
    ("Z1-5:vpsravd_zzz", "vpsravd %zmm1, %zmm2, %zmm0", "62f26d4846c1", "refuses"),
    ("Z1-5:vpsravd_zzz_hi", "vpsravd %zmm17, %zmm18, %zmm16", "62a26d4046c1", "refuses"),
    ("Z1-5:vpsrlq_izz", "vpsrlq $0x5, %zmm1, %zmm0", "62f1fd4873d105", "refuses"),
    ("Z1-5:vpsrlq_izz_hi", "vpsrlq $0x5, %zmm17, %zmm16", "62b1fd4073d105", "refuses"),
    ("Z1-5:vpsrlq_imz", "vpsrlq $0x5, (%rbx), %zmm0", "62f1fd48731305", "refuses"),
    ("Z1-5:vpsrlq_imz_hi", "vpsrlq $0x5, (%rbx), %zmm16", "62f1fd40731305", "refuses"),
    ("Z1-5:vpsrlq_mzz", "vpsrlq (%rbx), %zmm2, %zmm0", "62f1ed48d303", "refuses"),
    ("Z1-5:vpsrlq_mzz_hi", "vpsrlq (%rbx), %zmm18, %zmm16", "62e1ed40d303", "refuses"),
    ("Z1-5:vpsrlq_iyy", "{evex} vpsrlq $0x5, %ymm1, %ymm0", "62f1fd2873d105", "refuses"),
    ("Z1-5:vpsrlq_iyy_hi", "vpsrlq $0x5, %ymm17, %ymm16", "62b1fd2073d105", "refuses"),
    ("Z1-5:vpsrlq_ixx", "{evex} vpsrlq $0x5, %xmm1, %xmm0", "62f1fd0873d105", "refuses"),
    ("Z1-5:vpsrlq_ixx_hi", "vpsrlq $0x5, %xmm17, %xmm16", "62b1fd0073d105", "refuses"),
    ("Z1-5:vpsllw_izz", "vpsllw $0x5, %zmm1, %zmm0", "62f17d4871f105", "refuses"),
    ("Z1-5:vpsllw_izz_hi", "vpsllw $0x5, %zmm17, %zmm16", "62b17d4071f105", "refuses"),
    ("Z1-5:vpsllw_iyy", "{evex} vpsllw $0x5, %ymm1, %ymm0", "62f17d2871f105", "refuses"),
    ("Z1-5:vpsllw_iyy_hi", "vpsllw $0x5, %ymm17, %ymm16", "62b17d2071f105", "refuses"),
    ("Z1-5:vpsllq_izz", "vpsllq $0x5, %zmm1, %zmm0", "62f1fd4873f105", "refuses"),
    ("Z1-5:vpsllq_izz_hi", "vpsllq $0x5, %zmm17, %zmm16", "62b1fd4073f105", "refuses"),
    ("Z1-5:vpsrldq_izz", "vpsrldq $0x5, %zmm1, %zmm0", "62f17d4873d905", "refuses"),
    ("Z1-5:vpsrldq_izz_hi", "vpsrldq $0x5, %zmm17, %zmm16", "62b17d4073d905", "refuses"),
    ("Z1-5:vpsrldq_iyy", "{evex} vpsrldq $0x5, %ymm1, %ymm0", "62f17d2873d905", "refuses"),
    ("Z1-5:vpsrldq_iyy_hi", "vpsrldq $0x5, %ymm17, %ymm16", "62b17d2073d905", "refuses"),
    ("Z1-5:vpsrldq_ixx", "{evex} vpsrldq $0x5, %xmm1, %xmm0", "62f17d0873d905", "refuses"),
    ("Z1-5:vpsrldq_ixx_hi", "vpsrldq $0x5, %xmm17, %xmm16", "62b17d0073d905", "refuses"),
    ("Z1-5:vpslldq_izz", "vpslldq $0x5, %zmm1, %zmm0", "62f17d4873f905", "refuses"),
    ("Z1-5:vpslldq_izz_hi", "vpslldq $0x5, %zmm17, %zmm16", "62b17d4073f905", "refuses"),
    ("Z1-5:vpsllvd_zzz", "vpsllvd %zmm1, %zmm2, %zmm0", "62f26d4847c1", "refuses"),
    ("Z1-5:vpsllvd_zzz_hi", "vpsllvd %zmm17, %zmm18, %zmm16", "62a26d4047c1", "refuses"),
    ("Z1-5:vpsrlvd_xxx", "{evex} vpsrlvd %xmm1, %xmm2, %xmm0", "62f26d0845c1", "refuses"),
    ("Z1-5:vpsrlvd_xxx_hi", "vpsrlvd %xmm17, %xmm18, %xmm16", "62a26d0045c1", "refuses"),
    # ⭐ Z1-6 (D488 P1): family A3, the moves, one encoding per (mnemonic, shape, width) cell the model gains (21: vmovaps
    # and vmovups register/load/store at x, y and z; vmovntdq store at x, y and z), at registers 16-31 and in EVEX form at
    # registers 0-15 (`{evex}` where clang would choose VEX). Bytes: clang's, one assembly unit, each read back as EVEX (62)
    # and as its own mnemonic. Declared to refuse; the control is the ten VEX twins above (`V6:vmov{aps,ups}256`,
    # `V9:vmov{ups,aps}{128,256}_{ld,st}`), declared `executes` (D488 §3, read before the seal).
    ("Z1-6:vmovaps_rx", "{evex} vmovaps %xmm1, %xmm0", "62f17c0828c1", "refuses"),
    ("Z1-6:vmovaps_rx_hi", "vmovaps %xmm17, %xmm16", "62a17c0828c1", "refuses"),
    ("Z1-6:vmovaps_ry", "{evex} vmovaps %ymm1, %ymm0", "62f17c2828c1", "refuses"),
    ("Z1-6:vmovaps_ry_hi", "vmovaps %ymm17, %ymm16", "62a17c2828c1", "refuses"),
    ("Z1-6:vmovaps_rz", "vmovaps %zmm1, %zmm0", "62f17c4828c1", "refuses"),
    ("Z1-6:vmovaps_rz_hi", "vmovaps %zmm17, %zmm16", "62a17c4828c1", "refuses"),
    ("Z1-6:vmovaps_lx", "{evex} vmovaps (%rbx), %xmm0", "62f17c082803", "refuses"),
    ("Z1-6:vmovaps_lx_hi", "vmovaps (%rbx), %xmm16", "62e17c082803", "refuses"),
    ("Z1-6:vmovaps_ly", "{evex} vmovaps (%rbx), %ymm0", "62f17c282803", "refuses"),
    ("Z1-6:vmovaps_ly_hi", "vmovaps (%rbx), %ymm16", "62e17c282803", "refuses"),
    ("Z1-6:vmovaps_lz", "vmovaps (%rbx), %zmm0", "62f17c482803", "refuses"),
    ("Z1-6:vmovaps_lz_hi", "vmovaps (%rbx), %zmm16", "62e17c482803", "refuses"),
    ("Z1-6:vmovaps_sx", "{evex} vmovaps %xmm1, (%rbx)", "62f17c08290b", "refuses"),
    ("Z1-6:vmovaps_sx_hi", "vmovaps %xmm17, (%rbx)", "62e17c08290b", "refuses"),
    ("Z1-6:vmovaps_sy", "{evex} vmovaps %ymm1, (%rbx)", "62f17c28290b", "refuses"),
    ("Z1-6:vmovaps_sy_hi", "vmovaps %ymm17, (%rbx)", "62e17c28290b", "refuses"),
    ("Z1-6:vmovaps_sz", "vmovaps %zmm1, (%rbx)", "62f17c48290b", "refuses"),
    ("Z1-6:vmovaps_sz_hi", "vmovaps %zmm17, (%rbx)", "62e17c48290b", "refuses"),
    ("Z1-6:vmovups_rx", "{evex} vmovups %xmm1, %xmm0", "62f17c0810c1", "refuses"),
    ("Z1-6:vmovups_rx_hi", "vmovups %xmm17, %xmm16", "62a17c0810c1", "refuses"),
    ("Z1-6:vmovups_ry", "{evex} vmovups %ymm1, %ymm0", "62f17c2810c1", "refuses"),
    ("Z1-6:vmovups_ry_hi", "vmovups %ymm17, %ymm16", "62a17c2810c1", "refuses"),
    ("Z1-6:vmovups_rz", "vmovups %zmm1, %zmm0", "62f17c4810c1", "refuses"),
    ("Z1-6:vmovups_rz_hi", "vmovups %zmm17, %zmm16", "62a17c4810c1", "refuses"),
    ("Z1-6:vmovups_lx", "{evex} vmovups (%rbx), %xmm0", "62f17c081003", "refuses"),
    ("Z1-6:vmovups_lx_hi", "vmovups (%rbx), %xmm16", "62e17c081003", "refuses"),
    ("Z1-6:vmovups_ly", "{evex} vmovups (%rbx), %ymm0", "62f17c281003", "refuses"),
    ("Z1-6:vmovups_ly_hi", "vmovups (%rbx), %ymm16", "62e17c281003", "refuses"),
    ("Z1-6:vmovups_lz", "vmovups (%rbx), %zmm0", "62f17c481003", "refuses"),
    ("Z1-6:vmovups_lz_hi", "vmovups (%rbx), %zmm16", "62e17c481003", "refuses"),
    ("Z1-6:vmovups_sx", "{evex} vmovups %xmm1, (%rbx)", "62f17c08110b", "refuses"),
    ("Z1-6:vmovups_sx_hi", "vmovups %xmm17, (%rbx)", "62e17c08110b", "refuses"),
    ("Z1-6:vmovups_sy", "{evex} vmovups %ymm1, (%rbx)", "62f17c28110b", "refuses"),
    ("Z1-6:vmovups_sy_hi", "vmovups %ymm17, (%rbx)", "62e17c28110b", "refuses"),
    ("Z1-6:vmovups_sz", "vmovups %zmm1, (%rbx)", "62f17c48110b", "refuses"),
    ("Z1-6:vmovups_sz_hi", "vmovups %zmm17, (%rbx)", "62e17c48110b", "refuses"),
    ("Z1-6:vmovntdq_sx", "{evex} vmovntdq %xmm1, (%rbx)", "62f17d08e70b", "refuses"),
    ("Z1-6:vmovntdq_sx_hi", "vmovntdq %xmm17, (%rbx)", "62e17d08e70b", "refuses"),
    ("Z1-6:vmovntdq_sy", "{evex} vmovntdq %ymm1, (%rbx)", "62f17d28e70b", "refuses"),
    ("Z1-6:vmovntdq_sy_hi", "vmovntdq %ymm17, (%rbx)", "62e17d28e70b", "refuses"),
    ("Z1-6:vmovntdq_sz", "vmovntdq %zmm1, (%rbx)", "62f17d48e70b", "refuses"),
    ("Z1-6:vmovntdq_sz_hi", "vmovntdq %zmm17, (%rbx)", "62e17d48e70b", "refuses"),
    # ⭐ Z1-7 (D489 P1): family A4, the broadcasts, one encoding per (mnemonic, source, width) cell the model gains (46:
    # vpbroadcastb/w/d/q from xmm, memory and a GPR at x, y and z; vbroadcastss from xmm and memory at x, y and z;
    # vbroadcastsd at y and z), with the vector destination in 16-31 and in EVEX form at 0-15 (`{evex}` where clang would
    # choose VEX; the GPR source is EVEX-only). Bytes: clang's, one assembly unit, each read back as EVEX (62) and as its
    # own mnemonic. Declared to refuse; the control is the four `V8c:` VEX twins above, which REFUSE (D489 §3).
    ("Z1-7:vpbroadcastb_xx", "{evex} vpbroadcastb %xmm1, %xmm0", "62f27d0878c1", "refuses"),
    ("Z1-7:vpbroadcastb_xx_hi", "vpbroadcastb %xmm17, %xmm16", "62a27d0878c1", "refuses"),
    ("Z1-7:vpbroadcastb_xy", "{evex} vpbroadcastb %xmm1, %ymm0", "62f27d2878c1", "refuses"),
    ("Z1-7:vpbroadcastb_xy_hi", "vpbroadcastb %xmm17, %ymm16", "62a27d2878c1", "refuses"),
    ("Z1-7:vpbroadcastb_xz", "vpbroadcastb %xmm1, %zmm0", "62f27d4878c1", "refuses"),
    ("Z1-7:vpbroadcastb_xz_hi", "vpbroadcastb %xmm17, %zmm16", "62a27d4878c1", "refuses"),
    ("Z1-7:vpbroadcastb_mx", "{evex} vpbroadcastb (%rbx), %xmm0", "62f27d087803", "refuses"),
    ("Z1-7:vpbroadcastb_mx_hi", "vpbroadcastb (%rbx), %xmm16", "62e27d087803", "refuses"),
    ("Z1-7:vpbroadcastb_my", "{evex} vpbroadcastb (%rbx), %ymm0", "62f27d287803", "refuses"),
    ("Z1-7:vpbroadcastb_my_hi", "vpbroadcastb (%rbx), %ymm16", "62e27d287803", "refuses"),
    ("Z1-7:vpbroadcastb_mz", "vpbroadcastb (%rbx), %zmm0", "62f27d487803", "refuses"),
    ("Z1-7:vpbroadcastb_mz_hi", "vpbroadcastb (%rbx), %zmm16", "62e27d487803", "refuses"),
    ("Z1-7:vpbroadcastb_gx", "vpbroadcastb %ecx, %xmm0", "62f27d087ac1", "refuses"),
    ("Z1-7:vpbroadcastb_gx_hi", "vpbroadcastb %ecx, %xmm16", "62e27d087ac1", "refuses"),
    ("Z1-7:vpbroadcastb_gy", "vpbroadcastb %ecx, %ymm0", "62f27d287ac1", "refuses"),
    ("Z1-7:vpbroadcastb_gy_hi", "vpbroadcastb %ecx, %ymm16", "62e27d287ac1", "refuses"),
    ("Z1-7:vpbroadcastb_gz", "vpbroadcastb %ecx, %zmm0", "62f27d487ac1", "refuses"),
    ("Z1-7:vpbroadcastb_gz_hi", "vpbroadcastb %ecx, %zmm16", "62e27d487ac1", "refuses"),
    ("Z1-7:vpbroadcastw_xx", "{evex} vpbroadcastw %xmm1, %xmm0", "62f27d0879c1", "refuses"),
    ("Z1-7:vpbroadcastw_xx_hi", "vpbroadcastw %xmm17, %xmm16", "62a27d0879c1", "refuses"),
    ("Z1-7:vpbroadcastw_xy", "{evex} vpbroadcastw %xmm1, %ymm0", "62f27d2879c1", "refuses"),
    ("Z1-7:vpbroadcastw_xy_hi", "vpbroadcastw %xmm17, %ymm16", "62a27d2879c1", "refuses"),
    ("Z1-7:vpbroadcastw_xz", "vpbroadcastw %xmm1, %zmm0", "62f27d4879c1", "refuses"),
    ("Z1-7:vpbroadcastw_xz_hi", "vpbroadcastw %xmm17, %zmm16", "62a27d4879c1", "refuses"),
    ("Z1-7:vpbroadcastw_mx", "{evex} vpbroadcastw (%rbx), %xmm0", "62f27d087903", "refuses"),
    ("Z1-7:vpbroadcastw_mx_hi", "vpbroadcastw (%rbx), %xmm16", "62e27d087903", "refuses"),
    ("Z1-7:vpbroadcastw_my", "{evex} vpbroadcastw (%rbx), %ymm0", "62f27d287903", "refuses"),
    ("Z1-7:vpbroadcastw_my_hi", "vpbroadcastw (%rbx), %ymm16", "62e27d287903", "refuses"),
    ("Z1-7:vpbroadcastw_mz", "vpbroadcastw (%rbx), %zmm0", "62f27d487903", "refuses"),
    ("Z1-7:vpbroadcastw_mz_hi", "vpbroadcastw (%rbx), %zmm16", "62e27d487903", "refuses"),
    ("Z1-7:vpbroadcastw_gx", "vpbroadcastw %ecx, %xmm0", "62f27d087bc1", "refuses"),
    ("Z1-7:vpbroadcastw_gx_hi", "vpbroadcastw %ecx, %xmm16", "62e27d087bc1", "refuses"),
    ("Z1-7:vpbroadcastw_gy", "vpbroadcastw %ecx, %ymm0", "62f27d287bc1", "refuses"),
    ("Z1-7:vpbroadcastw_gy_hi", "vpbroadcastw %ecx, %ymm16", "62e27d287bc1", "refuses"),
    ("Z1-7:vpbroadcastw_gz", "vpbroadcastw %ecx, %zmm0", "62f27d487bc1", "refuses"),
    ("Z1-7:vpbroadcastw_gz_hi", "vpbroadcastw %ecx, %zmm16", "62e27d487bc1", "refuses"),
    ("Z1-7:vpbroadcastd_xx", "{evex} vpbroadcastd %xmm1, %xmm0", "62f27d0858c1", "refuses"),
    ("Z1-7:vpbroadcastd_xx_hi", "vpbroadcastd %xmm17, %xmm16", "62a27d0858c1", "refuses"),
    ("Z1-7:vpbroadcastd_xy", "{evex} vpbroadcastd %xmm1, %ymm0", "62f27d2858c1", "refuses"),
    ("Z1-7:vpbroadcastd_xy_hi", "vpbroadcastd %xmm17, %ymm16", "62a27d2858c1", "refuses"),
    ("Z1-7:vpbroadcastd_xz", "vpbroadcastd %xmm1, %zmm0", "62f27d4858c1", "refuses"),
    ("Z1-7:vpbroadcastd_xz_hi", "vpbroadcastd %xmm17, %zmm16", "62a27d4858c1", "refuses"),
    ("Z1-7:vpbroadcastd_mx", "{evex} vpbroadcastd (%rbx), %xmm0", "62f27d085803", "refuses"),
    ("Z1-7:vpbroadcastd_mx_hi", "vpbroadcastd (%rbx), %xmm16", "62e27d085803", "refuses"),
    ("Z1-7:vpbroadcastd_my", "{evex} vpbroadcastd (%rbx), %ymm0", "62f27d285803", "refuses"),
    ("Z1-7:vpbroadcastd_my_hi", "vpbroadcastd (%rbx), %ymm16", "62e27d285803", "refuses"),
    ("Z1-7:vpbroadcastd_mz", "vpbroadcastd (%rbx), %zmm0", "62f27d485803", "refuses"),
    ("Z1-7:vpbroadcastd_mz_hi", "vpbroadcastd (%rbx), %zmm16", "62e27d485803", "refuses"),
    ("Z1-7:vpbroadcastd_gx", "vpbroadcastd %ecx, %xmm0", "62f27d087cc1", "refuses"),
    ("Z1-7:vpbroadcastd_gx_hi", "vpbroadcastd %ecx, %xmm16", "62e27d087cc1", "refuses"),
    ("Z1-7:vpbroadcastd_gy", "vpbroadcastd %ecx, %ymm0", "62f27d287cc1", "refuses"),
    ("Z1-7:vpbroadcastd_gy_hi", "vpbroadcastd %ecx, %ymm16", "62e27d287cc1", "refuses"),
    ("Z1-7:vpbroadcastd_gz", "vpbroadcastd %ecx, %zmm0", "62f27d487cc1", "refuses"),
    ("Z1-7:vpbroadcastd_gz_hi", "vpbroadcastd %ecx, %zmm16", "62e27d487cc1", "refuses"),
    ("Z1-7:vpbroadcastq_xx", "{evex} vpbroadcastq %xmm1, %xmm0", "62f2fd0859c1", "refuses"),
    ("Z1-7:vpbroadcastq_xx_hi", "vpbroadcastq %xmm17, %xmm16", "62a2fd0859c1", "refuses"),
    ("Z1-7:vpbroadcastq_xy", "{evex} vpbroadcastq %xmm1, %ymm0", "62f2fd2859c1", "refuses"),
    ("Z1-7:vpbroadcastq_xy_hi", "vpbroadcastq %xmm17, %ymm16", "62a2fd2859c1", "refuses"),
    ("Z1-7:vpbroadcastq_xz", "vpbroadcastq %xmm1, %zmm0", "62f2fd4859c1", "refuses"),
    ("Z1-7:vpbroadcastq_xz_hi", "vpbroadcastq %xmm17, %zmm16", "62a2fd4859c1", "refuses"),
    ("Z1-7:vpbroadcastq_mx", "{evex} vpbroadcastq (%rbx), %xmm0", "62f2fd085903", "refuses"),
    ("Z1-7:vpbroadcastq_mx_hi", "vpbroadcastq (%rbx), %xmm16", "62e2fd085903", "refuses"),
    ("Z1-7:vpbroadcastq_my", "{evex} vpbroadcastq (%rbx), %ymm0", "62f2fd285903", "refuses"),
    ("Z1-7:vpbroadcastq_my_hi", "vpbroadcastq (%rbx), %ymm16", "62e2fd285903", "refuses"),
    ("Z1-7:vpbroadcastq_mz", "vpbroadcastq (%rbx), %zmm0", "62f2fd485903", "refuses"),
    ("Z1-7:vpbroadcastq_mz_hi", "vpbroadcastq (%rbx), %zmm16", "62e2fd485903", "refuses"),
    ("Z1-7:vpbroadcastq_gx", "vpbroadcastq %rcx, %xmm0", "62f2fd087cc1", "refuses"),
    ("Z1-7:vpbroadcastq_gx_hi", "vpbroadcastq %rcx, %xmm16", "62e2fd087cc1", "refuses"),
    ("Z1-7:vpbroadcastq_gy", "vpbroadcastq %rcx, %ymm0", "62f2fd287cc1", "refuses"),
    ("Z1-7:vpbroadcastq_gy_hi", "vpbroadcastq %rcx, %ymm16", "62e2fd287cc1", "refuses"),
    ("Z1-7:vpbroadcastq_gz", "vpbroadcastq %rcx, %zmm0", "62f2fd487cc1", "refuses"),
    ("Z1-7:vpbroadcastq_gz_hi", "vpbroadcastq %rcx, %zmm16", "62e2fd487cc1", "refuses"),
    ("Z1-7:vbroadcastss_xx", "{evex} vbroadcastss %xmm1, %xmm0", "62f27d0818c1", "refuses"),
    ("Z1-7:vbroadcastss_xx_hi", "vbroadcastss %xmm17, %xmm16", "62a27d0818c1", "refuses"),
    ("Z1-7:vbroadcastss_xy", "{evex} vbroadcastss %xmm1, %ymm0", "62f27d2818c1", "refuses"),
    ("Z1-7:vbroadcastss_xy_hi", "vbroadcastss %xmm17, %ymm16", "62a27d2818c1", "refuses"),
    ("Z1-7:vbroadcastss_xz", "vbroadcastss %xmm1, %zmm0", "62f27d4818c1", "refuses"),
    ("Z1-7:vbroadcastss_xz_hi", "vbroadcastss %xmm17, %zmm16", "62a27d4818c1", "refuses"),
    ("Z1-7:vbroadcastss_mx", "{evex} vbroadcastss (%rbx), %xmm0", "62f27d081803", "refuses"),
    ("Z1-7:vbroadcastss_mx_hi", "vbroadcastss (%rbx), %xmm16", "62e27d081803", "refuses"),
    ("Z1-7:vbroadcastss_my", "{evex} vbroadcastss (%rbx), %ymm0", "62f27d281803", "refuses"),
    ("Z1-7:vbroadcastss_my_hi", "vbroadcastss (%rbx), %ymm16", "62e27d281803", "refuses"),
    ("Z1-7:vbroadcastss_mz", "vbroadcastss (%rbx), %zmm0", "62f27d481803", "refuses"),
    ("Z1-7:vbroadcastss_mz_hi", "vbroadcastss (%rbx), %zmm16", "62e27d481803", "refuses"),
    ("Z1-7:vbroadcastsd_xy", "{evex} vbroadcastsd %xmm1, %ymm0", "62f2fd2819c1", "refuses"),
    ("Z1-7:vbroadcastsd_xy_hi", "vbroadcastsd %xmm17, %ymm16", "62a2fd2819c1", "refuses"),
    ("Z1-7:vbroadcastsd_xz", "vbroadcastsd %xmm1, %zmm0", "62f2fd4819c1", "refuses"),
    ("Z1-7:vbroadcastsd_xz_hi", "vbroadcastsd %xmm17, %zmm16", "62a2fd4819c1", "refuses"),
    ("Z1-7:vbroadcastsd_my", "{evex} vbroadcastsd (%rbx), %ymm0", "62f2fd281903", "refuses"),
    ("Z1-7:vbroadcastsd_my_hi", "vbroadcastsd (%rbx), %ymm16", "62e2fd281903", "refuses"),
    ("Z1-7:vbroadcastsd_mz", "vbroadcastsd (%rbx), %zmm0", "62f2fd481903", "refuses"),
    ("Z1-7:vbroadcastsd_mz_hi", "vbroadcastsd (%rbx), %zmm16", "62e2fd481903", "refuses"),
    # ⭐ Z1-8 (D490 P1): family A5, the in-lane imm shuffles, dups, abs and clmul, one encoding per (mnemonic, source,
    # width) cell the model gains (78: the 13 mnemonics with a register and a memory source at x, y and z), with the
    # vector destination in 16-31 and in EVEX form at 0-15 (`{evex}` where clang would choose VEX: every A5 mnemonic has
    # a VEX spelling at x and y). Bytes: clang's, one assembly unit, each read back as EVEX (62) and as its own mnemonic.
    # Declared to refuse; the control is the VEX twins above, which behave both ways: `V6:vmovddup256` and
    # `V6:vmovddup256_hi` EXECUTE, and `vpalignr`, `vpclmulqdq`, `V7:vshufps128i` and `V7:vshufps256i` refuse (D490 §3).
    ("Z1-8:vpabsw_rx", "{evex} vpabsw %xmm1, %xmm0", "62f27d081dc1", "refuses"),
    ("Z1-8:vpabsw_rx_hi", "vpabsw %xmm17, %xmm16", "62a27d081dc1", "refuses"),
    ("Z1-8:vpabsw_ry", "{evex} vpabsw %ymm1, %ymm0", "62f27d281dc1", "refuses"),
    ("Z1-8:vpabsw_ry_hi", "vpabsw %ymm17, %ymm16", "62a27d281dc1", "refuses"),
    ("Z1-8:vpabsw_rz", "vpabsw %zmm1, %zmm0", "62f27d481dc1", "refuses"),
    ("Z1-8:vpabsw_rz_hi", "vpabsw %zmm17, %zmm16", "62a27d481dc1", "refuses"),
    ("Z1-8:vpabsw_mx", "{evex} vpabsw (%rbx), %xmm0", "62f27d081d03", "refuses"),
    ("Z1-8:vpabsw_mx_hi", "vpabsw (%rbx), %xmm16", "62e27d081d03", "refuses"),
    ("Z1-8:vpabsw_my", "{evex} vpabsw (%rbx), %ymm0", "62f27d281d03", "refuses"),
    ("Z1-8:vpabsw_my_hi", "vpabsw (%rbx), %ymm16", "62e27d281d03", "refuses"),
    ("Z1-8:vpabsw_mz", "vpabsw (%rbx), %zmm0", "62f27d481d03", "refuses"),
    ("Z1-8:vpabsw_mz_hi", "vpabsw (%rbx), %zmm16", "62e27d481d03", "refuses"),
    ("Z1-8:vpalignr_rx", "{evex} vpalignr $0x3, %xmm1, %xmm2, %xmm0", "62f36d080fc103", "refuses"),
    ("Z1-8:vpalignr_rx_hi", "vpalignr $0x3, %xmm17, %xmm18, %xmm16", "62a36d000fc103", "refuses"),
    ("Z1-8:vpalignr_ry", "{evex} vpalignr $0x3, %ymm1, %ymm2, %ymm0", "62f36d280fc103", "refuses"),
    ("Z1-8:vpalignr_ry_hi", "vpalignr $0x3, %ymm17, %ymm18, %ymm16", "62a36d200fc103", "refuses"),
    ("Z1-8:vpalignr_rz", "vpalignr $0x3, %zmm1, %zmm2, %zmm0", "62f36d480fc103", "refuses"),
    ("Z1-8:vpalignr_rz_hi", "vpalignr $0x3, %zmm17, %zmm18, %zmm16", "62a36d400fc103", "refuses"),
    ("Z1-8:vpalignr_mx", "{evex} vpalignr $0x3, (%rbx), %xmm2, %xmm0", "62f36d080f0303", "refuses"),
    ("Z1-8:vpalignr_mx_hi", "vpalignr $0x3, (%rbx), %xmm18, %xmm16", "62e36d000f0303", "refuses"),
    ("Z1-8:vpalignr_my", "{evex} vpalignr $0x3, (%rbx), %ymm2, %ymm0", "62f36d280f0303", "refuses"),
    ("Z1-8:vpalignr_my_hi", "vpalignr $0x3, (%rbx), %ymm18, %ymm16", "62e36d200f0303", "refuses"),
    ("Z1-8:vpalignr_mz", "vpalignr $0x3, (%rbx), %zmm2, %zmm0", "62f36d480f0303", "refuses"),
    ("Z1-8:vpalignr_mz_hi", "vpalignr $0x3, (%rbx), %zmm18, %zmm16", "62e36d400f0303", "refuses"),
    ("Z1-8:vpshufd_rx", "{evex} vpshufd $0x1b, %xmm1, %xmm0", "62f17d0870c11b", "refuses"),
    ("Z1-8:vpshufd_rx_hi", "vpshufd $0x1b, %xmm17, %xmm16", "62a17d0870c11b", "refuses"),
    ("Z1-8:vpshufd_ry", "{evex} vpshufd $0x1b, %ymm1, %ymm0", "62f17d2870c11b", "refuses"),
    ("Z1-8:vpshufd_ry_hi", "vpshufd $0x1b, %ymm17, %ymm16", "62a17d2870c11b", "refuses"),
    ("Z1-8:vpshufd_rz", "vpshufd $0x1b, %zmm1, %zmm0", "62f17d4870c11b", "refuses"),
    ("Z1-8:vpshufd_rz_hi", "vpshufd $0x1b, %zmm17, %zmm16", "62a17d4870c11b", "refuses"),
    ("Z1-8:vpshufd_mx", "{evex} vpshufd $0x1b, (%rbx), %xmm0", "62f17d0870031b", "refuses"),
    ("Z1-8:vpshufd_mx_hi", "vpshufd $0x1b, (%rbx), %xmm16", "62e17d0870031b", "refuses"),
    ("Z1-8:vpshufd_my", "{evex} vpshufd $0x1b, (%rbx), %ymm0", "62f17d2870031b", "refuses"),
    ("Z1-8:vpshufd_my_hi", "vpshufd $0x1b, (%rbx), %ymm16", "62e17d2870031b", "refuses"),
    ("Z1-8:vpshufd_mz", "vpshufd $0x1b, (%rbx), %zmm0", "62f17d4870031b", "refuses"),
    ("Z1-8:vpshufd_mz_hi", "vpshufd $0x1b, (%rbx), %zmm16", "62e17d4870031b", "refuses"),
    ("Z1-8:vshufpd_rx", "{evex} vshufpd $0x1b, %xmm1, %xmm2, %xmm0", "62f1ed08c6c11b", "refuses"),
    ("Z1-8:vshufpd_rx_hi", "vshufpd $0x1b, %xmm17, %xmm18, %xmm16", "62a1ed00c6c11b", "refuses"),
    ("Z1-8:vshufpd_ry", "{evex} vshufpd $0x1b, %ymm1, %ymm2, %ymm0", "62f1ed28c6c11b", "refuses"),
    ("Z1-8:vshufpd_ry_hi", "vshufpd $0x1b, %ymm17, %ymm18, %ymm16", "62a1ed20c6c11b", "refuses"),
    ("Z1-8:vshufpd_rz", "vshufpd $0x1b, %zmm1, %zmm2, %zmm0", "62f1ed48c6c11b", "refuses"),
    ("Z1-8:vshufpd_rz_hi", "vshufpd $0x1b, %zmm17, %zmm18, %zmm16", "62a1ed40c6c11b", "refuses"),
    ("Z1-8:vshufpd_mx", "{evex} vshufpd $0x1b, (%rbx), %xmm2, %xmm0", "62f1ed08c6031b", "refuses"),
    ("Z1-8:vshufpd_mx_hi", "vshufpd $0x1b, (%rbx), %xmm18, %xmm16", "62e1ed00c6031b", "refuses"),
    ("Z1-8:vshufpd_my", "{evex} vshufpd $0x1b, (%rbx), %ymm2, %ymm0", "62f1ed28c6031b", "refuses"),
    ("Z1-8:vshufpd_my_hi", "vshufpd $0x1b, (%rbx), %ymm18, %ymm16", "62e1ed20c6031b", "refuses"),
    ("Z1-8:vshufpd_mz", "vshufpd $0x1b, (%rbx), %zmm2, %zmm0", "62f1ed48c6031b", "refuses"),
    ("Z1-8:vshufpd_mz_hi", "vshufpd $0x1b, (%rbx), %zmm18, %zmm16", "62e1ed40c6031b", "refuses"),
    ("Z1-8:vmovshdup_rx", "{evex} vmovshdup %xmm1, %xmm0", "62f17e0816c1", "refuses"),
    ("Z1-8:vmovshdup_rx_hi", "vmovshdup %xmm17, %xmm16", "62a17e0816c1", "refuses"),
    ("Z1-8:vmovshdup_ry", "{evex} vmovshdup %ymm1, %ymm0", "62f17e2816c1", "refuses"),
    ("Z1-8:vmovshdup_ry_hi", "vmovshdup %ymm17, %ymm16", "62a17e2816c1", "refuses"),
    ("Z1-8:vmovshdup_rz", "vmovshdup %zmm1, %zmm0", "62f17e4816c1", "refuses"),
    ("Z1-8:vmovshdup_rz_hi", "vmovshdup %zmm17, %zmm16", "62a17e4816c1", "refuses"),
    ("Z1-8:vmovshdup_mx", "{evex} vmovshdup (%rbx), %xmm0", "62f17e081603", "refuses"),
    ("Z1-8:vmovshdup_mx_hi", "vmovshdup (%rbx), %xmm16", "62e17e081603", "refuses"),
    ("Z1-8:vmovshdup_my", "{evex} vmovshdup (%rbx), %ymm0", "62f17e281603", "refuses"),
    ("Z1-8:vmovshdup_my_hi", "vmovshdup (%rbx), %ymm16", "62e17e281603", "refuses"),
    ("Z1-8:vmovshdup_mz", "vmovshdup (%rbx), %zmm0", "62f17e481603", "refuses"),
    ("Z1-8:vmovshdup_mz_hi", "vmovshdup (%rbx), %zmm16", "62e17e481603", "refuses"),
    ("Z1-8:vshufps_rx", "{evex} vshufps $0x1b, %xmm1, %xmm2, %xmm0", "62f16c08c6c11b", "refuses"),
    ("Z1-8:vshufps_rx_hi", "vshufps $0x1b, %xmm17, %xmm18, %xmm16", "62a16c00c6c11b", "refuses"),
    ("Z1-8:vshufps_ry", "{evex} vshufps $0x1b, %ymm1, %ymm2, %ymm0", "62f16c28c6c11b", "refuses"),
    ("Z1-8:vshufps_ry_hi", "vshufps $0x1b, %ymm17, %ymm18, %ymm16", "62a16c20c6c11b", "refuses"),
    ("Z1-8:vshufps_rz", "vshufps $0x1b, %zmm1, %zmm2, %zmm0", "62f16c48c6c11b", "refuses"),
    ("Z1-8:vshufps_rz_hi", "vshufps $0x1b, %zmm17, %zmm18, %zmm16", "62a16c40c6c11b", "refuses"),
    ("Z1-8:vshufps_mx", "{evex} vshufps $0x1b, (%rbx), %xmm2, %xmm0", "62f16c08c6031b", "refuses"),
    ("Z1-8:vshufps_mx_hi", "vshufps $0x1b, (%rbx), %xmm18, %xmm16", "62e16c00c6031b", "refuses"),
    ("Z1-8:vshufps_my", "{evex} vshufps $0x1b, (%rbx), %ymm2, %ymm0", "62f16c28c6031b", "refuses"),
    ("Z1-8:vshufps_my_hi", "vshufps $0x1b, (%rbx), %ymm18, %ymm16", "62e16c20c6031b", "refuses"),
    ("Z1-8:vshufps_mz", "vshufps $0x1b, (%rbx), %zmm2, %zmm0", "62f16c48c6031b", "refuses"),
    ("Z1-8:vshufps_mz_hi", "vshufps $0x1b, (%rbx), %zmm18, %zmm16", "62e16c40c6031b", "refuses"),
    ("Z1-8:vmovsldup_rx", "{evex} vmovsldup %xmm1, %xmm0", "62f17e0812c1", "refuses"),
    ("Z1-8:vmovsldup_rx_hi", "vmovsldup %xmm17, %xmm16", "62a17e0812c1", "refuses"),
    ("Z1-8:vmovsldup_ry", "{evex} vmovsldup %ymm1, %ymm0", "62f17e2812c1", "refuses"),
    ("Z1-8:vmovsldup_ry_hi", "vmovsldup %ymm17, %ymm16", "62a17e2812c1", "refuses"),
    ("Z1-8:vmovsldup_rz", "vmovsldup %zmm1, %zmm0", "62f17e4812c1", "refuses"),
    ("Z1-8:vmovsldup_rz_hi", "vmovsldup %zmm17, %zmm16", "62a17e4812c1", "refuses"),
    ("Z1-8:vmovsldup_mx", "{evex} vmovsldup (%rbx), %xmm0", "62f17e081203", "refuses"),
    ("Z1-8:vmovsldup_mx_hi", "vmovsldup (%rbx), %xmm16", "62e17e081203", "refuses"),
    ("Z1-8:vmovsldup_my", "{evex} vmovsldup (%rbx), %ymm0", "62f17e281203", "refuses"),
    ("Z1-8:vmovsldup_my_hi", "vmovsldup (%rbx), %ymm16", "62e17e281203", "refuses"),
    ("Z1-8:vmovsldup_mz", "vmovsldup (%rbx), %zmm0", "62f17e481203", "refuses"),
    ("Z1-8:vmovsldup_mz_hi", "vmovsldup (%rbx), %zmm16", "62e17e481203", "refuses"),
    ("Z1-8:vmovddup_rx", "{evex} vmovddup %xmm1, %xmm0", "62f1ff0812c1", "refuses"),
    ("Z1-8:vmovddup_rx_hi", "vmovddup %xmm17, %xmm16", "62a1ff0812c1", "refuses"),
    ("Z1-8:vmovddup_ry", "{evex} vmovddup %ymm1, %ymm0", "62f1ff2812c1", "refuses"),
    ("Z1-8:vmovddup_ry_hi", "vmovddup %ymm17, %ymm16", "62a1ff2812c1", "refuses"),
    ("Z1-8:vmovddup_rz", "vmovddup %zmm1, %zmm0", "62f1ff4812c1", "refuses"),
    ("Z1-8:vmovddup_rz_hi", "vmovddup %zmm17, %zmm16", "62a1ff4812c1", "refuses"),
    ("Z1-8:vmovddup_mx", "{evex} vmovddup (%rbx), %xmm0", "62f1ff081203", "refuses"),
    ("Z1-8:vmovddup_mx_hi", "vmovddup (%rbx), %xmm16", "62e1ff081203", "refuses"),
    ("Z1-8:vmovddup_my", "{evex} vmovddup (%rbx), %ymm0", "62f1ff281203", "refuses"),
    ("Z1-8:vmovddup_my_hi", "vmovddup (%rbx), %ymm16", "62e1ff281203", "refuses"),
    ("Z1-8:vmovddup_mz", "vmovddup (%rbx), %zmm0", "62f1ff481203", "refuses"),
    ("Z1-8:vmovddup_mz_hi", "vmovddup (%rbx), %zmm16", "62e1ff481203", "refuses"),
    ("Z1-8:vpclmulqdq_rx", "{evex} vpclmulqdq $0x0, %xmm1, %xmm2, %xmm0", "62f36d0844c100", "refuses"),
    ("Z1-8:vpclmulqdq_rx_hi", "vpclmulqdq $0x0, %xmm17, %xmm18, %xmm16", "62a36d0044c100", "refuses"),
    ("Z1-8:vpclmulqdq_ry", "{evex} vpclmulqdq $0x0, %ymm1, %ymm2, %ymm0", "62f36d2844c100", "refuses"),
    ("Z1-8:vpclmulqdq_ry_hi", "vpclmulqdq $0x0, %ymm17, %ymm18, %ymm16", "62a36d2044c100", "refuses"),
    ("Z1-8:vpclmulqdq_rz", "vpclmulqdq $0x0, %zmm1, %zmm2, %zmm0", "62f36d4844c100", "refuses"),
    ("Z1-8:vpclmulqdq_rz_hi", "vpclmulqdq $0x0, %zmm17, %zmm18, %zmm16", "62a36d4044c100", "refuses"),
    ("Z1-8:vpclmulqdq_mx", "{evex} vpclmulqdq $0x0, (%rbx), %xmm2, %xmm0", "62f36d08440300", "refuses"),
    ("Z1-8:vpclmulqdq_mx_hi", "vpclmulqdq $0x0, (%rbx), %xmm18, %xmm16", "62e36d00440300", "refuses"),
    ("Z1-8:vpclmulqdq_my", "{evex} vpclmulqdq $0x0, (%rbx), %ymm2, %ymm0", "62f36d28440300", "refuses"),
    ("Z1-8:vpclmulqdq_my_hi", "vpclmulqdq $0x0, (%rbx), %ymm18, %ymm16", "62e36d20440300", "refuses"),
    ("Z1-8:vpclmulqdq_mz", "vpclmulqdq $0x0, (%rbx), %zmm2, %zmm0", "62f36d48440300", "refuses"),
    ("Z1-8:vpclmulqdq_mz_hi", "vpclmulqdq $0x0, (%rbx), %zmm18, %zmm16", "62e36d40440300", "refuses"),
    ("Z1-8:vpabsd_rx", "{evex} vpabsd %xmm1, %xmm0", "62f27d081ec1", "refuses"),
    ("Z1-8:vpabsd_rx_hi", "vpabsd %xmm17, %xmm16", "62a27d081ec1", "refuses"),
    ("Z1-8:vpabsd_ry", "{evex} vpabsd %ymm1, %ymm0", "62f27d281ec1", "refuses"),
    ("Z1-8:vpabsd_ry_hi", "vpabsd %ymm17, %ymm16", "62a27d281ec1", "refuses"),
    ("Z1-8:vpabsd_rz", "vpabsd %zmm1, %zmm0", "62f27d481ec1", "refuses"),
    ("Z1-8:vpabsd_rz_hi", "vpabsd %zmm17, %zmm16", "62a27d481ec1", "refuses"),
    ("Z1-8:vpabsd_mx", "{evex} vpabsd (%rbx), %xmm0", "62f27d081e03", "refuses"),
    ("Z1-8:vpabsd_mx_hi", "vpabsd (%rbx), %xmm16", "62e27d081e03", "refuses"),
    ("Z1-8:vpabsd_my", "{evex} vpabsd (%rbx), %ymm0", "62f27d281e03", "refuses"),
    ("Z1-8:vpabsd_my_hi", "vpabsd (%rbx), %ymm16", "62e27d281e03", "refuses"),
    ("Z1-8:vpabsd_mz", "vpabsd (%rbx), %zmm0", "62f27d481e03", "refuses"),
    ("Z1-8:vpabsd_mz_hi", "vpabsd (%rbx), %zmm16", "62e27d481e03", "refuses"),
    ("Z1-8:vpabsb_rx", "{evex} vpabsb %xmm1, %xmm0", "62f27d081cc1", "refuses"),
    ("Z1-8:vpabsb_rx_hi", "vpabsb %xmm17, %xmm16", "62a27d081cc1", "refuses"),
    ("Z1-8:vpabsb_ry", "{evex} vpabsb %ymm1, %ymm0", "62f27d281cc1", "refuses"),
    ("Z1-8:vpabsb_ry_hi", "vpabsb %ymm17, %ymm16", "62a27d281cc1", "refuses"),
    ("Z1-8:vpabsb_rz", "vpabsb %zmm1, %zmm0", "62f27d481cc1", "refuses"),
    ("Z1-8:vpabsb_rz_hi", "vpabsb %zmm17, %zmm16", "62a27d481cc1", "refuses"),
    ("Z1-8:vpabsb_mx", "{evex} vpabsb (%rbx), %xmm0", "62f27d081c03", "refuses"),
    ("Z1-8:vpabsb_mx_hi", "vpabsb (%rbx), %xmm16", "62e27d081c03", "refuses"),
    ("Z1-8:vpabsb_my", "{evex} vpabsb (%rbx), %ymm0", "62f27d281c03", "refuses"),
    ("Z1-8:vpabsb_my_hi", "vpabsb (%rbx), %ymm16", "62e27d281c03", "refuses"),
    ("Z1-8:vpabsb_mz", "vpabsb (%rbx), %zmm0", "62f27d481c03", "refuses"),
    ("Z1-8:vpabsb_mz_hi", "vpabsb (%rbx), %zmm16", "62e27d481c03", "refuses"),
    ("Z1-8:vpshufhw_rx", "{evex} vpshufhw $0x1b, %xmm1, %xmm0", "62f17e0870c11b", "refuses"),
    ("Z1-8:vpshufhw_rx_hi", "vpshufhw $0x1b, %xmm17, %xmm16", "62a17e0870c11b", "refuses"),
    ("Z1-8:vpshufhw_ry", "{evex} vpshufhw $0x1b, %ymm1, %ymm0", "62f17e2870c11b", "refuses"),
    ("Z1-8:vpshufhw_ry_hi", "vpshufhw $0x1b, %ymm17, %ymm16", "62a17e2870c11b", "refuses"),
    ("Z1-8:vpshufhw_rz", "vpshufhw $0x1b, %zmm1, %zmm0", "62f17e4870c11b", "refuses"),
    ("Z1-8:vpshufhw_rz_hi", "vpshufhw $0x1b, %zmm17, %zmm16", "62a17e4870c11b", "refuses"),
    ("Z1-8:vpshufhw_mx", "{evex} vpshufhw $0x1b, (%rbx), %xmm0", "62f17e0870031b", "refuses"),
    ("Z1-8:vpshufhw_mx_hi", "vpshufhw $0x1b, (%rbx), %xmm16", "62e17e0870031b", "refuses"),
    ("Z1-8:vpshufhw_my", "{evex} vpshufhw $0x1b, (%rbx), %ymm0", "62f17e2870031b", "refuses"),
    ("Z1-8:vpshufhw_my_hi", "vpshufhw $0x1b, (%rbx), %ymm16", "62e17e2870031b", "refuses"),
    ("Z1-8:vpshufhw_mz", "vpshufhw $0x1b, (%rbx), %zmm0", "62f17e4870031b", "refuses"),
    ("Z1-8:vpshufhw_mz_hi", "vpshufhw $0x1b, (%rbx), %zmm16", "62e17e4870031b", "refuses"),
    ("Z1-8:vpshuflw_rx", "{evex} vpshuflw $0x1b, %xmm1, %xmm0", "62f17f0870c11b", "refuses"),
    ("Z1-8:vpshuflw_rx_hi", "vpshuflw $0x1b, %xmm17, %xmm16", "62a17f0870c11b", "refuses"),
    ("Z1-8:vpshuflw_ry", "{evex} vpshuflw $0x1b, %ymm1, %ymm0", "62f17f2870c11b", "refuses"),
    ("Z1-8:vpshuflw_ry_hi", "vpshuflw $0x1b, %ymm17, %ymm16", "62a17f2870c11b", "refuses"),
    ("Z1-8:vpshuflw_rz", "vpshuflw $0x1b, %zmm1, %zmm0", "62f17f4870c11b", "refuses"),
    ("Z1-8:vpshuflw_rz_hi", "vpshuflw $0x1b, %zmm17, %zmm16", "62a17f4870c11b", "refuses"),
    ("Z1-8:vpshuflw_mx", "{evex} vpshuflw $0x1b, (%rbx), %xmm0", "62f17f0870031b", "refuses"),
    ("Z1-8:vpshuflw_mx_hi", "vpshuflw $0x1b, (%rbx), %xmm16", "62e17f0870031b", "refuses"),
    ("Z1-8:vpshuflw_my", "{evex} vpshuflw $0x1b, (%rbx), %ymm0", "62f17f2870031b", "refuses"),
    ("Z1-8:vpshuflw_my_hi", "vpshuflw $0x1b, (%rbx), %ymm16", "62e17f2870031b", "refuses"),
    ("Z1-8:vpshuflw_mz", "vpshuflw $0x1b, (%rbx), %zmm0", "62f17f4870031b", "refuses"),
    ("Z1-8:vpshuflw_mz_hi", "vpshuflw $0x1b, (%rbx), %zmm16", "62e17f4870031b", "refuses"),
    # ⭐ Z1-9 (D492 P1): family A6, the cross-lane permutes, one encoding per (mnemonic, form, source, width) cell the
    # model gains (24: VPERMQ and VPERMPD by imm8 and by a variable index, the latter EVEX-only; VPERMD; VPERMPS; register
    # and memory; EVEX.256 and EVEX.512, none having an EVEX.128 form), with the vector destination in 16-31 and in EVEX
    # form at 0-15 (`{evex}` where clang would choose VEX). Bytes: clang's, one assembly unit, each read back as EVEX (62)
    # and as its own mnemonic. Declared to refuse; FORMS carries no A6 VEX twin, so the control is the gate's own (D492 §3).
    ("Z1-9:vpermq_i_ry", "{evex} vpermq $0x1b, %ymm1, %ymm0", "62f3fd2800c11b", "refuses"),
    ("Z1-9:vpermq_i_ry_hi", "vpermq $0x1b, %ymm17, %ymm16", "62a3fd2800c11b", "refuses"),
    ("Z1-9:vpermq_i_rz", "vpermq $0x1b, %zmm1, %zmm0", "62f3fd4800c11b", "refuses"),
    ("Z1-9:vpermq_i_rz_hi", "vpermq $0x1b, %zmm17, %zmm16", "62a3fd4800c11b", "refuses"),
    ("Z1-9:vpermq_i_my", "{evex} vpermq $0x1b, (%rbx), %ymm0", "62f3fd2800031b", "refuses"),
    ("Z1-9:vpermq_i_my_hi", "vpermq $0x1b, (%rbx), %ymm16", "62e3fd2800031b", "refuses"),
    ("Z1-9:vpermq_i_mz", "vpermq $0x1b, (%rbx), %zmm0", "62f3fd4800031b", "refuses"),
    ("Z1-9:vpermq_i_mz_hi", "vpermq $0x1b, (%rbx), %zmm16", "62e3fd4800031b", "refuses"),
    ("Z1-9:vpermq_v_ry", "vpermq %ymm1, %ymm2, %ymm0", "62f2ed2836c1", "refuses"),
    ("Z1-9:vpermq_v_ry_hi", "vpermq %ymm17, %ymm18, %ymm16", "62a2ed2036c1", "refuses"),
    ("Z1-9:vpermq_v_rz", "vpermq %zmm1, %zmm2, %zmm0", "62f2ed4836c1", "refuses"),
    ("Z1-9:vpermq_v_rz_hi", "vpermq %zmm17, %zmm18, %zmm16", "62a2ed4036c1", "refuses"),
    ("Z1-9:vpermq_v_my", "vpermq (%rbx), %ymm2, %ymm0", "62f2ed283603", "refuses"),
    ("Z1-9:vpermq_v_my_hi", "vpermq (%rbx), %ymm18, %ymm16", "62e2ed203603", "refuses"),
    ("Z1-9:vpermq_v_mz", "vpermq (%rbx), %zmm2, %zmm0", "62f2ed483603", "refuses"),
    ("Z1-9:vpermq_v_mz_hi", "vpermq (%rbx), %zmm18, %zmm16", "62e2ed403603", "refuses"),
    ("Z1-9:vpermpd_i_ry", "{evex} vpermpd $0x1b, %ymm1, %ymm0", "62f3fd2801c11b", "refuses"),
    ("Z1-9:vpermpd_i_ry_hi", "vpermpd $0x1b, %ymm17, %ymm16", "62a3fd2801c11b", "refuses"),
    ("Z1-9:vpermpd_i_rz", "vpermpd $0x1b, %zmm1, %zmm0", "62f3fd4801c11b", "refuses"),
    ("Z1-9:vpermpd_i_rz_hi", "vpermpd $0x1b, %zmm17, %zmm16", "62a3fd4801c11b", "refuses"),
    ("Z1-9:vpermpd_i_my", "{evex} vpermpd $0x1b, (%rbx), %ymm0", "62f3fd2801031b", "refuses"),
    ("Z1-9:vpermpd_i_my_hi", "vpermpd $0x1b, (%rbx), %ymm16", "62e3fd2801031b", "refuses"),
    ("Z1-9:vpermpd_i_mz", "vpermpd $0x1b, (%rbx), %zmm0", "62f3fd4801031b", "refuses"),
    ("Z1-9:vpermpd_i_mz_hi", "vpermpd $0x1b, (%rbx), %zmm16", "62e3fd4801031b", "refuses"),
    ("Z1-9:vpermpd_v_ry", "vpermpd %ymm1, %ymm2, %ymm0", "62f2ed2816c1", "refuses"),
    ("Z1-9:vpermpd_v_ry_hi", "vpermpd %ymm17, %ymm18, %ymm16", "62a2ed2016c1", "refuses"),
    ("Z1-9:vpermpd_v_rz", "vpermpd %zmm1, %zmm2, %zmm0", "62f2ed4816c1", "refuses"),
    ("Z1-9:vpermpd_v_rz_hi", "vpermpd %zmm17, %zmm18, %zmm16", "62a2ed4016c1", "refuses"),
    ("Z1-9:vpermpd_v_my", "vpermpd (%rbx), %ymm2, %ymm0", "62f2ed281603", "refuses"),
    ("Z1-9:vpermpd_v_my_hi", "vpermpd (%rbx), %ymm18, %ymm16", "62e2ed201603", "refuses"),
    ("Z1-9:vpermpd_v_mz", "vpermpd (%rbx), %zmm2, %zmm0", "62f2ed481603", "refuses"),
    ("Z1-9:vpermpd_v_mz_hi", "vpermpd (%rbx), %zmm18, %zmm16", "62e2ed401603", "refuses"),
    ("Z1-9:vpermd_ry", "{evex} vpermd %ymm1, %ymm2, %ymm0", "62f26d2836c1", "refuses"),
    ("Z1-9:vpermd_ry_hi", "vpermd %ymm17, %ymm18, %ymm16", "62a26d2036c1", "refuses"),
    ("Z1-9:vpermd_rz", "vpermd %zmm1, %zmm2, %zmm0", "62f26d4836c1", "refuses"),
    ("Z1-9:vpermd_rz_hi", "vpermd %zmm17, %zmm18, %zmm16", "62a26d4036c1", "refuses"),
    ("Z1-9:vpermd_my", "{evex} vpermd (%rbx), %ymm2, %ymm0", "62f26d283603", "refuses"),
    ("Z1-9:vpermd_my_hi", "vpermd (%rbx), %ymm18, %ymm16", "62e26d203603", "refuses"),
    ("Z1-9:vpermd_mz", "vpermd (%rbx), %zmm2, %zmm0", "62f26d483603", "refuses"),
    ("Z1-9:vpermd_mz_hi", "vpermd (%rbx), %zmm18, %zmm16", "62e26d403603", "refuses"),
    ("Z1-9:vpermps_ry", "{evex} vpermps %ymm1, %ymm2, %ymm0", "62f26d2816c1", "refuses"),
    ("Z1-9:vpermps_ry_hi", "vpermps %ymm17, %ymm18, %ymm16", "62a26d2016c1", "refuses"),
    ("Z1-9:vpermps_rz", "vpermps %zmm1, %zmm2, %zmm0", "62f26d4816c1", "refuses"),
    ("Z1-9:vpermps_rz_hi", "vpermps %zmm17, %zmm18, %zmm16", "62a26d4016c1", "refuses"),
    ("Z1-9:vpermps_my", "{evex} vpermps (%rbx), %ymm2, %ymm0", "62f26d281603", "refuses"),
    ("Z1-9:vpermps_my_hi", "vpermps (%rbx), %ymm18, %ymm16", "62e26d201603", "refuses"),
    ("Z1-9:vpermps_mz", "vpermps (%rbx), %zmm2, %zmm0", "62f26d481603", "refuses"),
    ("Z1-9:vpermps_mz_hi", "vpermps (%rbx), %zmm18, %zmm16", "62e26d401603", "refuses"),
    # ⭐ Z1-9 second half (D493 P1): family A7, the widening moves, one encoding per (kind, source, width) cell the model
    # gains (72: the 12 VPMOVSX/VPMOVZX kinds; register and memory; EVEX.128, EVEX.256 and EVEX.512), with the vector
    # destination in 16-31 and in EVEX form at 0-15 (`{evex}` at 128 and 256 bits, where every kind has a VEX spelling);
    # the source register sized to the operand (len*f/t bits: ymm only at EVEX.512 for bw, wd and dq). Bytes: clang's, one
    # assembly unit, each read back as EVEX (62) and as its own mnemonic. Declared to refuse; no A7 twin executes
    # (`vpmovzxbw_y` above and the legacy forms refuse, D427), so the control is the gate's own (D493 §3).
    ("Z1-9b:vpmovzxbw_rx", "{evex} vpmovzxbw %xmm1, %xmm0", "62f27d0830c1", "refuses"),
    ("Z1-9b:vpmovzxbw_rx_hi", "vpmovzxbw %xmm17, %xmm16", "62a27d0830c1", "refuses"),
    ("Z1-9b:vpmovzxbw_ry", "{evex} vpmovzxbw %xmm1, %ymm0", "62f27d2830c1", "refuses"),
    ("Z1-9b:vpmovzxbw_ry_hi", "vpmovzxbw %xmm17, %ymm16", "62a27d2830c1", "refuses"),
    ("Z1-9b:vpmovzxbw_rz", "vpmovzxbw %ymm1, %zmm0", "62f27d4830c1", "refuses"),
    ("Z1-9b:vpmovzxbw_rz_hi", "vpmovzxbw %ymm17, %zmm16", "62a27d4830c1", "refuses"),
    ("Z1-9b:vpmovzxbw_mx", "{evex} vpmovzxbw (%rbx), %xmm0", "62f27d083003", "refuses"),
    ("Z1-9b:vpmovzxbw_mx_hi", "vpmovzxbw (%rbx), %xmm16", "62e27d083003", "refuses"),
    ("Z1-9b:vpmovzxbw_my", "{evex} vpmovzxbw (%rbx), %ymm0", "62f27d283003", "refuses"),
    ("Z1-9b:vpmovzxbw_my_hi", "vpmovzxbw (%rbx), %ymm16", "62e27d283003", "refuses"),
    ("Z1-9b:vpmovzxbw_mz", "vpmovzxbw (%rbx), %zmm0", "62f27d483003", "refuses"),
    ("Z1-9b:vpmovzxbw_mz_hi", "vpmovzxbw (%rbx), %zmm16", "62e27d483003", "refuses"),
    ("Z1-9b:vpmovzxwd_rx", "{evex} vpmovzxwd %xmm1, %xmm0", "62f27d0833c1", "refuses"),
    ("Z1-9b:vpmovzxwd_rx_hi", "vpmovzxwd %xmm17, %xmm16", "62a27d0833c1", "refuses"),
    ("Z1-9b:vpmovzxwd_ry", "{evex} vpmovzxwd %xmm1, %ymm0", "62f27d2833c1", "refuses"),
    ("Z1-9b:vpmovzxwd_ry_hi", "vpmovzxwd %xmm17, %ymm16", "62a27d2833c1", "refuses"),
    ("Z1-9b:vpmovzxwd_rz", "vpmovzxwd %ymm1, %zmm0", "62f27d4833c1", "refuses"),
    ("Z1-9b:vpmovzxwd_rz_hi", "vpmovzxwd %ymm17, %zmm16", "62a27d4833c1", "refuses"),
    ("Z1-9b:vpmovzxwd_mx", "{evex} vpmovzxwd (%rbx), %xmm0", "62f27d083303", "refuses"),
    ("Z1-9b:vpmovzxwd_mx_hi", "vpmovzxwd (%rbx), %xmm16", "62e27d083303", "refuses"),
    ("Z1-9b:vpmovzxwd_my", "{evex} vpmovzxwd (%rbx), %ymm0", "62f27d283303", "refuses"),
    ("Z1-9b:vpmovzxwd_my_hi", "vpmovzxwd (%rbx), %ymm16", "62e27d283303", "refuses"),
    ("Z1-9b:vpmovzxwd_mz", "vpmovzxwd (%rbx), %zmm0", "62f27d483303", "refuses"),
    ("Z1-9b:vpmovzxwd_mz_hi", "vpmovzxwd (%rbx), %zmm16", "62e27d483303", "refuses"),
    ("Z1-9b:vpmovzxbq_rx", "{evex} vpmovzxbq %xmm1, %xmm0", "62f27d0832c1", "refuses"),
    ("Z1-9b:vpmovzxbq_rx_hi", "vpmovzxbq %xmm17, %xmm16", "62a27d0832c1", "refuses"),
    ("Z1-9b:vpmovzxbq_ry", "{evex} vpmovzxbq %xmm1, %ymm0", "62f27d2832c1", "refuses"),
    ("Z1-9b:vpmovzxbq_ry_hi", "vpmovzxbq %xmm17, %ymm16", "62a27d2832c1", "refuses"),
    ("Z1-9b:vpmovzxbq_rz", "vpmovzxbq %xmm1, %zmm0", "62f27d4832c1", "refuses"),
    ("Z1-9b:vpmovzxbq_rz_hi", "vpmovzxbq %xmm17, %zmm16", "62a27d4832c1", "refuses"),
    ("Z1-9b:vpmovzxbq_mx", "{evex} vpmovzxbq (%rbx), %xmm0", "62f27d083203", "refuses"),
    ("Z1-9b:vpmovzxbq_mx_hi", "vpmovzxbq (%rbx), %xmm16", "62e27d083203", "refuses"),
    ("Z1-9b:vpmovzxbq_my", "{evex} vpmovzxbq (%rbx), %ymm0", "62f27d283203", "refuses"),
    ("Z1-9b:vpmovzxbq_my_hi", "vpmovzxbq (%rbx), %ymm16", "62e27d283203", "refuses"),
    ("Z1-9b:vpmovzxbq_mz", "vpmovzxbq (%rbx), %zmm0", "62f27d483203", "refuses"),
    ("Z1-9b:vpmovzxbq_mz_hi", "vpmovzxbq (%rbx), %zmm16", "62e27d483203", "refuses"),
    ("Z1-9b:vpmovzxdq_rx", "{evex} vpmovzxdq %xmm1, %xmm0", "62f27d0835c1", "refuses"),
    ("Z1-9b:vpmovzxdq_rx_hi", "vpmovzxdq %xmm17, %xmm16", "62a27d0835c1", "refuses"),
    ("Z1-9b:vpmovzxdq_ry", "{evex} vpmovzxdq %xmm1, %ymm0", "62f27d2835c1", "refuses"),
    ("Z1-9b:vpmovzxdq_ry_hi", "vpmovzxdq %xmm17, %ymm16", "62a27d2835c1", "refuses"),
    ("Z1-9b:vpmovzxdq_rz", "vpmovzxdq %ymm1, %zmm0", "62f27d4835c1", "refuses"),
    ("Z1-9b:vpmovzxdq_rz_hi", "vpmovzxdq %ymm17, %zmm16", "62a27d4835c1", "refuses"),
    ("Z1-9b:vpmovzxdq_mx", "{evex} vpmovzxdq (%rbx), %xmm0", "62f27d083503", "refuses"),
    ("Z1-9b:vpmovzxdq_mx_hi", "vpmovzxdq (%rbx), %xmm16", "62e27d083503", "refuses"),
    ("Z1-9b:vpmovzxdq_my", "{evex} vpmovzxdq (%rbx), %ymm0", "62f27d283503", "refuses"),
    ("Z1-9b:vpmovzxdq_my_hi", "vpmovzxdq (%rbx), %ymm16", "62e27d283503", "refuses"),
    ("Z1-9b:vpmovzxdq_mz", "vpmovzxdq (%rbx), %zmm0", "62f27d483503", "refuses"),
    ("Z1-9b:vpmovzxdq_mz_hi", "vpmovzxdq (%rbx), %zmm16", "62e27d483503", "refuses"),
    ("Z1-9b:vpmovzxbd_rx", "{evex} vpmovzxbd %xmm1, %xmm0", "62f27d0831c1", "refuses"),
    ("Z1-9b:vpmovzxbd_rx_hi", "vpmovzxbd %xmm17, %xmm16", "62a27d0831c1", "refuses"),
    ("Z1-9b:vpmovzxbd_ry", "{evex} vpmovzxbd %xmm1, %ymm0", "62f27d2831c1", "refuses"),
    ("Z1-9b:vpmovzxbd_ry_hi", "vpmovzxbd %xmm17, %ymm16", "62a27d2831c1", "refuses"),
    ("Z1-9b:vpmovzxbd_rz", "vpmovzxbd %xmm1, %zmm0", "62f27d4831c1", "refuses"),
    ("Z1-9b:vpmovzxbd_rz_hi", "vpmovzxbd %xmm17, %zmm16", "62a27d4831c1", "refuses"),
    ("Z1-9b:vpmovzxbd_mx", "{evex} vpmovzxbd (%rbx), %xmm0", "62f27d083103", "refuses"),
    ("Z1-9b:vpmovzxbd_mx_hi", "vpmovzxbd (%rbx), %xmm16", "62e27d083103", "refuses"),
    ("Z1-9b:vpmovzxbd_my", "{evex} vpmovzxbd (%rbx), %ymm0", "62f27d283103", "refuses"),
    ("Z1-9b:vpmovzxbd_my_hi", "vpmovzxbd (%rbx), %ymm16", "62e27d283103", "refuses"),
    ("Z1-9b:vpmovzxbd_mz", "vpmovzxbd (%rbx), %zmm0", "62f27d483103", "refuses"),
    ("Z1-9b:vpmovzxbd_mz_hi", "vpmovzxbd (%rbx), %zmm16", "62e27d483103", "refuses"),
    ("Z1-9b:vpmovsxbw_rx", "{evex} vpmovsxbw %xmm1, %xmm0", "62f27d0820c1", "refuses"),
    ("Z1-9b:vpmovsxbw_rx_hi", "vpmovsxbw %xmm17, %xmm16", "62a27d0820c1", "refuses"),
    ("Z1-9b:vpmovsxbw_ry", "{evex} vpmovsxbw %xmm1, %ymm0", "62f27d2820c1", "refuses"),
    ("Z1-9b:vpmovsxbw_ry_hi", "vpmovsxbw %xmm17, %ymm16", "62a27d2820c1", "refuses"),
    ("Z1-9b:vpmovsxbw_rz", "vpmovsxbw %ymm1, %zmm0", "62f27d4820c1", "refuses"),
    ("Z1-9b:vpmovsxbw_rz_hi", "vpmovsxbw %ymm17, %zmm16", "62a27d4820c1", "refuses"),
    ("Z1-9b:vpmovsxbw_mx", "{evex} vpmovsxbw (%rbx), %xmm0", "62f27d082003", "refuses"),
    ("Z1-9b:vpmovsxbw_mx_hi", "vpmovsxbw (%rbx), %xmm16", "62e27d082003", "refuses"),
    ("Z1-9b:vpmovsxbw_my", "{evex} vpmovsxbw (%rbx), %ymm0", "62f27d282003", "refuses"),
    ("Z1-9b:vpmovsxbw_my_hi", "vpmovsxbw (%rbx), %ymm16", "62e27d282003", "refuses"),
    ("Z1-9b:vpmovsxbw_mz", "vpmovsxbw (%rbx), %zmm0", "62f27d482003", "refuses"),
    ("Z1-9b:vpmovsxbw_mz_hi", "vpmovsxbw (%rbx), %zmm16", "62e27d482003", "refuses"),
    ("Z1-9b:vpmovsxbd_rx", "{evex} vpmovsxbd %xmm1, %xmm0", "62f27d0821c1", "refuses"),
    ("Z1-9b:vpmovsxbd_rx_hi", "vpmovsxbd %xmm17, %xmm16", "62a27d0821c1", "refuses"),
    ("Z1-9b:vpmovsxbd_ry", "{evex} vpmovsxbd %xmm1, %ymm0", "62f27d2821c1", "refuses"),
    ("Z1-9b:vpmovsxbd_ry_hi", "vpmovsxbd %xmm17, %ymm16", "62a27d2821c1", "refuses"),
    ("Z1-9b:vpmovsxbd_rz", "vpmovsxbd %xmm1, %zmm0", "62f27d4821c1", "refuses"),
    ("Z1-9b:vpmovsxbd_rz_hi", "vpmovsxbd %xmm17, %zmm16", "62a27d4821c1", "refuses"),
    ("Z1-9b:vpmovsxbd_mx", "{evex} vpmovsxbd (%rbx), %xmm0", "62f27d082103", "refuses"),
    ("Z1-9b:vpmovsxbd_mx_hi", "vpmovsxbd (%rbx), %xmm16", "62e27d082103", "refuses"),
    ("Z1-9b:vpmovsxbd_my", "{evex} vpmovsxbd (%rbx), %ymm0", "62f27d282103", "refuses"),
    ("Z1-9b:vpmovsxbd_my_hi", "vpmovsxbd (%rbx), %ymm16", "62e27d282103", "refuses"),
    ("Z1-9b:vpmovsxbd_mz", "vpmovsxbd (%rbx), %zmm0", "62f27d482103", "refuses"),
    ("Z1-9b:vpmovsxbd_mz_hi", "vpmovsxbd (%rbx), %zmm16", "62e27d482103", "refuses"),
    ("Z1-9b:vpmovsxbq_rx", "{evex} vpmovsxbq %xmm1, %xmm0", "62f27d0822c1", "refuses"),
    ("Z1-9b:vpmovsxbq_rx_hi", "vpmovsxbq %xmm17, %xmm16", "62a27d0822c1", "refuses"),
    ("Z1-9b:vpmovsxbq_ry", "{evex} vpmovsxbq %xmm1, %ymm0", "62f27d2822c1", "refuses"),
    ("Z1-9b:vpmovsxbq_ry_hi", "vpmovsxbq %xmm17, %ymm16", "62a27d2822c1", "refuses"),
    ("Z1-9b:vpmovsxbq_rz", "vpmovsxbq %xmm1, %zmm0", "62f27d4822c1", "refuses"),
    ("Z1-9b:vpmovsxbq_rz_hi", "vpmovsxbq %xmm17, %zmm16", "62a27d4822c1", "refuses"),
    ("Z1-9b:vpmovsxbq_mx", "{evex} vpmovsxbq (%rbx), %xmm0", "62f27d082203", "refuses"),
    ("Z1-9b:vpmovsxbq_mx_hi", "vpmovsxbq (%rbx), %xmm16", "62e27d082203", "refuses"),
    ("Z1-9b:vpmovsxbq_my", "{evex} vpmovsxbq (%rbx), %ymm0", "62f27d282203", "refuses"),
    ("Z1-9b:vpmovsxbq_my_hi", "vpmovsxbq (%rbx), %ymm16", "62e27d282203", "refuses"),
    ("Z1-9b:vpmovsxbq_mz", "vpmovsxbq (%rbx), %zmm0", "62f27d482203", "refuses"),
    ("Z1-9b:vpmovsxbq_mz_hi", "vpmovsxbq (%rbx), %zmm16", "62e27d482203", "refuses"),
    ("Z1-9b:vpmovsxdq_rx", "{evex} vpmovsxdq %xmm1, %xmm0", "62f27d0825c1", "refuses"),
    ("Z1-9b:vpmovsxdq_rx_hi", "vpmovsxdq %xmm17, %xmm16", "62a27d0825c1", "refuses"),
    ("Z1-9b:vpmovsxdq_ry", "{evex} vpmovsxdq %xmm1, %ymm0", "62f27d2825c1", "refuses"),
    ("Z1-9b:vpmovsxdq_ry_hi", "vpmovsxdq %xmm17, %ymm16", "62a27d2825c1", "refuses"),
    ("Z1-9b:vpmovsxdq_rz", "vpmovsxdq %ymm1, %zmm0", "62f27d4825c1", "refuses"),
    ("Z1-9b:vpmovsxdq_rz_hi", "vpmovsxdq %ymm17, %zmm16", "62a27d4825c1", "refuses"),
    ("Z1-9b:vpmovsxdq_mx", "{evex} vpmovsxdq (%rbx), %xmm0", "62f27d082503", "refuses"),
    ("Z1-9b:vpmovsxdq_mx_hi", "vpmovsxdq (%rbx), %xmm16", "62e27d082503", "refuses"),
    ("Z1-9b:vpmovsxdq_my", "{evex} vpmovsxdq (%rbx), %ymm0", "62f27d282503", "refuses"),
    ("Z1-9b:vpmovsxdq_my_hi", "vpmovsxdq (%rbx), %ymm16", "62e27d282503", "refuses"),
    ("Z1-9b:vpmovsxdq_mz", "vpmovsxdq (%rbx), %zmm0", "62f27d482503", "refuses"),
    ("Z1-9b:vpmovsxdq_mz_hi", "vpmovsxdq (%rbx), %zmm16", "62e27d482503", "refuses"),
    ("Z1-9b:vpmovsxwd_rx", "{evex} vpmovsxwd %xmm1, %xmm0", "62f27d0823c1", "refuses"),
    ("Z1-9b:vpmovsxwd_rx_hi", "vpmovsxwd %xmm17, %xmm16", "62a27d0823c1", "refuses"),
    ("Z1-9b:vpmovsxwd_ry", "{evex} vpmovsxwd %xmm1, %ymm0", "62f27d2823c1", "refuses"),
    ("Z1-9b:vpmovsxwd_ry_hi", "vpmovsxwd %xmm17, %ymm16", "62a27d2823c1", "refuses"),
    ("Z1-9b:vpmovsxwd_rz", "vpmovsxwd %ymm1, %zmm0", "62f27d4823c1", "refuses"),
    ("Z1-9b:vpmovsxwd_rz_hi", "vpmovsxwd %ymm17, %zmm16", "62a27d4823c1", "refuses"),
    ("Z1-9b:vpmovsxwd_mx", "{evex} vpmovsxwd (%rbx), %xmm0", "62f27d082303", "refuses"),
    ("Z1-9b:vpmovsxwd_mx_hi", "vpmovsxwd (%rbx), %xmm16", "62e27d082303", "refuses"),
    ("Z1-9b:vpmovsxwd_my", "{evex} vpmovsxwd (%rbx), %ymm0", "62f27d282303", "refuses"),
    ("Z1-9b:vpmovsxwd_my_hi", "vpmovsxwd (%rbx), %ymm16", "62e27d282303", "refuses"),
    ("Z1-9b:vpmovsxwd_mz", "vpmovsxwd (%rbx), %zmm0", "62f27d482303", "refuses"),
    ("Z1-9b:vpmovsxwd_mz_hi", "vpmovsxwd (%rbx), %zmm16", "62e27d482303", "refuses"),
    ("Z1-9b:vpmovsxwq_rx", "{evex} vpmovsxwq %xmm1, %xmm0", "62f27d0824c1", "refuses"),
    ("Z1-9b:vpmovsxwq_rx_hi", "vpmovsxwq %xmm17, %xmm16", "62a27d0824c1", "refuses"),
    ("Z1-9b:vpmovsxwq_ry", "{evex} vpmovsxwq %xmm1, %ymm0", "62f27d2824c1", "refuses"),
    ("Z1-9b:vpmovsxwq_ry_hi", "vpmovsxwq %xmm17, %ymm16", "62a27d2824c1", "refuses"),
    ("Z1-9b:vpmovsxwq_rz", "vpmovsxwq %xmm1, %zmm0", "62f27d4824c1", "refuses"),
    ("Z1-9b:vpmovsxwq_rz_hi", "vpmovsxwq %xmm17, %zmm16", "62a27d4824c1", "refuses"),
    ("Z1-9b:vpmovsxwq_mx", "{evex} vpmovsxwq (%rbx), %xmm0", "62f27d082403", "refuses"),
    ("Z1-9b:vpmovsxwq_mx_hi", "vpmovsxwq (%rbx), %xmm16", "62e27d082403", "refuses"),
    ("Z1-9b:vpmovsxwq_my", "{evex} vpmovsxwq (%rbx), %ymm0", "62f27d282403", "refuses"),
    ("Z1-9b:vpmovsxwq_my_hi", "vpmovsxwq (%rbx), %ymm16", "62e27d282403", "refuses"),
    ("Z1-9b:vpmovsxwq_mz", "vpmovsxwq (%rbx), %zmm0", "62f27d482403", "refuses"),
    ("Z1-9b:vpmovsxwq_mz_hi", "vpmovsxwq (%rbx), %zmm16", "62e27d482403", "refuses"),
    ("Z1-9b:vpmovzxwq_rx", "{evex} vpmovzxwq %xmm1, %xmm0", "62f27d0834c1", "refuses"),
    ("Z1-9b:vpmovzxwq_rx_hi", "vpmovzxwq %xmm17, %xmm16", "62a27d0834c1", "refuses"),
    ("Z1-9b:vpmovzxwq_ry", "{evex} vpmovzxwq %xmm1, %ymm0", "62f27d2834c1", "refuses"),
    ("Z1-9b:vpmovzxwq_ry_hi", "vpmovzxwq %xmm17, %ymm16", "62a27d2834c1", "refuses"),
    ("Z1-9b:vpmovzxwq_rz", "vpmovzxwq %xmm1, %zmm0", "62f27d4834c1", "refuses"),
    ("Z1-9b:vpmovzxwq_rz_hi", "vpmovzxwq %xmm17, %zmm16", "62a27d4834c1", "refuses"),
    ("Z1-9b:vpmovzxwq_mx", "{evex} vpmovzxwq (%rbx), %xmm0", "62f27d083403", "refuses"),
    ("Z1-9b:vpmovzxwq_mx_hi", "vpmovzxwq (%rbx), %xmm16", "62e27d083403", "refuses"),
    ("Z1-9b:vpmovzxwq_my", "{evex} vpmovzxwq (%rbx), %ymm0", "62f27d283403", "refuses"),
    ("Z1-9b:vpmovzxwq_my_hi", "vpmovzxwq (%rbx), %ymm16", "62e27d283403", "refuses"),
    ("Z1-9b:vpmovzxwq_mz", "vpmovzxwq (%rbx), %zmm0", "62f27d483403", "refuses"),
    ("Z1-9b:vpmovzxwq_mz_hi", "vpmovzxwq (%rbx), %zmm16", "62e27d483403", "refuses"),
    # ⭐ Z1-10 (D494 P1): family A8, FP arithmetic, FMA and the packed conversions, one encoding per (kind, source, width)
    # cell the model gains (294: 49 kinds = add/sub/mul x ps/pd, the 36 packed FMA3 kinds, the 7 packed conversions;
    # register and memory; EVEX.128, EVEX.256 and EVEX.512), with the vector destination in 16-31 and in EVEX form at 0-15
    # (`{evex}` at 128 and 256 bits, where every kind has a VEX spelling). A conversion's register is sized to its operand
    # (a widening reads len/2 bits, a narrowing writes len/2), and a narrowing's 128/256-bit memory form carries the x/y
    # suffix. Bytes: clang's, one assembly unit, each read back as EVEX (62) and as its own mnemonic. Declared to refuse;
    # no A8 twin executes (V7's vaddps/vsubps/vmulps refuse; x86isa refuses the VEX pd arithmetic, FMA3 and the VEX
    # conversions, D434-D436 §1), so the control is the gate's own (D494 §3).
    ("Z1-10:vfmadd213pd_rx", "{evex} vfmadd213pd %xmm2, %xmm1, %xmm0", "62f2f508a8c2", "refuses"),
    ("Z1-10:vfmadd213pd_rx_hi", "vfmadd213pd %xmm18, %xmm17, %xmm16", "62a2f500a8c2", "refuses"),
    ("Z1-10:vfmadd213pd_ry", "{evex} vfmadd213pd %ymm2, %ymm1, %ymm0", "62f2f528a8c2", "refuses"),
    ("Z1-10:vfmadd213pd_ry_hi", "vfmadd213pd %ymm18, %ymm17, %ymm16", "62a2f520a8c2", "refuses"),
    ("Z1-10:vfmadd213pd_rz", "vfmadd213pd %zmm2, %zmm1, %zmm0", "62f2f548a8c2", "refuses"),
    ("Z1-10:vfmadd213pd_rz_hi", "vfmadd213pd %zmm18, %zmm17, %zmm16", "62a2f540a8c2", "refuses"),
    ("Z1-10:vfmadd213pd_mx", "{evex} vfmadd213pd (%rbx), %xmm1, %xmm0", "62f2f508a803", "refuses"),
    ("Z1-10:vfmadd213pd_mx_hi", "vfmadd213pd (%rbx), %xmm17, %xmm16", "62e2f500a803", "refuses"),
    ("Z1-10:vfmadd213pd_my", "{evex} vfmadd213pd (%rbx), %ymm1, %ymm0", "62f2f528a803", "refuses"),
    ("Z1-10:vfmadd213pd_my_hi", "vfmadd213pd (%rbx), %ymm17, %ymm16", "62e2f520a803", "refuses"),
    ("Z1-10:vfmadd213pd_mz", "vfmadd213pd (%rbx), %zmm1, %zmm0", "62f2f548a803", "refuses"),
    ("Z1-10:vfmadd213pd_mz_hi", "vfmadd213pd (%rbx), %zmm17, %zmm16", "62e2f540a803", "refuses"),
    ("Z1-10:vfmadd213ps_rx", "{evex} vfmadd213ps %xmm2, %xmm1, %xmm0", "62f27508a8c2", "refuses"),
    ("Z1-10:vfmadd213ps_rx_hi", "vfmadd213ps %xmm18, %xmm17, %xmm16", "62a27500a8c2", "refuses"),
    ("Z1-10:vfmadd213ps_ry", "{evex} vfmadd213ps %ymm2, %ymm1, %ymm0", "62f27528a8c2", "refuses"),
    ("Z1-10:vfmadd213ps_ry_hi", "vfmadd213ps %ymm18, %ymm17, %ymm16", "62a27520a8c2", "refuses"),
    ("Z1-10:vfmadd213ps_rz", "vfmadd213ps %zmm2, %zmm1, %zmm0", "62f27548a8c2", "refuses"),
    ("Z1-10:vfmadd213ps_rz_hi", "vfmadd213ps %zmm18, %zmm17, %zmm16", "62a27540a8c2", "refuses"),
    ("Z1-10:vfmadd213ps_mx", "{evex} vfmadd213ps (%rbx), %xmm1, %xmm0", "62f27508a803", "refuses"),
    ("Z1-10:vfmadd213ps_mx_hi", "vfmadd213ps (%rbx), %xmm17, %xmm16", "62e27500a803", "refuses"),
    ("Z1-10:vfmadd213ps_my", "{evex} vfmadd213ps (%rbx), %ymm1, %ymm0", "62f27528a803", "refuses"),
    ("Z1-10:vfmadd213ps_my_hi", "vfmadd213ps (%rbx), %ymm17, %ymm16", "62e27520a803", "refuses"),
    ("Z1-10:vfmadd213ps_mz", "vfmadd213ps (%rbx), %zmm1, %zmm0", "62f27548a803", "refuses"),
    ("Z1-10:vfmadd213ps_mz_hi", "vfmadd213ps (%rbx), %zmm17, %zmm16", "62e27540a803", "refuses"),
    ("Z1-10:vsubpd_rx", "{evex} vsubpd %xmm2, %xmm1, %xmm0", "62f1f5085cc2", "refuses"),
    ("Z1-10:vsubpd_rx_hi", "vsubpd %xmm18, %xmm17, %xmm16", "62a1f5005cc2", "refuses"),
    ("Z1-10:vsubpd_ry", "{evex} vsubpd %ymm2, %ymm1, %ymm0", "62f1f5285cc2", "refuses"),
    ("Z1-10:vsubpd_ry_hi", "vsubpd %ymm18, %ymm17, %ymm16", "62a1f5205cc2", "refuses"),
    ("Z1-10:vsubpd_rz", "vsubpd %zmm2, %zmm1, %zmm0", "62f1f5485cc2", "refuses"),
    ("Z1-10:vsubpd_rz_hi", "vsubpd %zmm18, %zmm17, %zmm16", "62a1f5405cc2", "refuses"),
    ("Z1-10:vsubpd_mx", "{evex} vsubpd (%rbx), %xmm1, %xmm0", "62f1f5085c03", "refuses"),
    ("Z1-10:vsubpd_mx_hi", "vsubpd (%rbx), %xmm17, %xmm16", "62e1f5005c03", "refuses"),
    ("Z1-10:vsubpd_my", "{evex} vsubpd (%rbx), %ymm1, %ymm0", "62f1f5285c03", "refuses"),
    ("Z1-10:vsubpd_my_hi", "vsubpd (%rbx), %ymm17, %ymm16", "62e1f5205c03", "refuses"),
    ("Z1-10:vsubpd_mz", "vsubpd (%rbx), %zmm1, %zmm0", "62f1f5485c03", "refuses"),
    ("Z1-10:vsubpd_mz_hi", "vsubpd (%rbx), %zmm17, %zmm16", "62e1f5405c03", "refuses"),
    ("Z1-10:vmulpd_rx", "{evex} vmulpd %xmm2, %xmm1, %xmm0", "62f1f50859c2", "refuses"),
    ("Z1-10:vmulpd_rx_hi", "vmulpd %xmm18, %xmm17, %xmm16", "62a1f50059c2", "refuses"),
    ("Z1-10:vmulpd_ry", "{evex} vmulpd %ymm2, %ymm1, %ymm0", "62f1f52859c2", "refuses"),
    ("Z1-10:vmulpd_ry_hi", "vmulpd %ymm18, %ymm17, %ymm16", "62a1f52059c2", "refuses"),
    ("Z1-10:vmulpd_rz", "vmulpd %zmm2, %zmm1, %zmm0", "62f1f54859c2", "refuses"),
    ("Z1-10:vmulpd_rz_hi", "vmulpd %zmm18, %zmm17, %zmm16", "62a1f54059c2", "refuses"),
    ("Z1-10:vmulpd_mx", "{evex} vmulpd (%rbx), %xmm1, %xmm0", "62f1f5085903", "refuses"),
    ("Z1-10:vmulpd_mx_hi", "vmulpd (%rbx), %xmm17, %xmm16", "62e1f5005903", "refuses"),
    ("Z1-10:vmulpd_my", "{evex} vmulpd (%rbx), %ymm1, %ymm0", "62f1f5285903", "refuses"),
    ("Z1-10:vmulpd_my_hi", "vmulpd (%rbx), %ymm17, %ymm16", "62e1f5205903", "refuses"),
    ("Z1-10:vmulpd_mz", "vmulpd (%rbx), %zmm1, %zmm0", "62f1f5485903", "refuses"),
    ("Z1-10:vmulpd_mz_hi", "vmulpd (%rbx), %zmm17, %zmm16", "62e1f5405903", "refuses"),
    ("Z1-10:vaddpd_rx", "{evex} vaddpd %xmm2, %xmm1, %xmm0", "62f1f50858c2", "refuses"),
    ("Z1-10:vaddpd_rx_hi", "vaddpd %xmm18, %xmm17, %xmm16", "62a1f50058c2", "refuses"),
    ("Z1-10:vaddpd_ry", "{evex} vaddpd %ymm2, %ymm1, %ymm0", "62f1f52858c2", "refuses"),
    ("Z1-10:vaddpd_ry_hi", "vaddpd %ymm18, %ymm17, %ymm16", "62a1f52058c2", "refuses"),
    ("Z1-10:vaddpd_rz", "vaddpd %zmm2, %zmm1, %zmm0", "62f1f54858c2", "refuses"),
    ("Z1-10:vaddpd_rz_hi", "vaddpd %zmm18, %zmm17, %zmm16", "62a1f54058c2", "refuses"),
    ("Z1-10:vaddpd_mx", "{evex} vaddpd (%rbx), %xmm1, %xmm0", "62f1f5085803", "refuses"),
    ("Z1-10:vaddpd_mx_hi", "vaddpd (%rbx), %xmm17, %xmm16", "62e1f5005803", "refuses"),
    ("Z1-10:vaddpd_my", "{evex} vaddpd (%rbx), %ymm1, %ymm0", "62f1f5285803", "refuses"),
    ("Z1-10:vaddpd_my_hi", "vaddpd (%rbx), %ymm17, %ymm16", "62e1f5205803", "refuses"),
    ("Z1-10:vaddpd_mz", "vaddpd (%rbx), %zmm1, %zmm0", "62f1f5485803", "refuses"),
    ("Z1-10:vaddpd_mz_hi", "vaddpd (%rbx), %zmm17, %zmm16", "62e1f5405803", "refuses"),
    ("Z1-10:vmulps_rx", "{evex} vmulps %xmm2, %xmm1, %xmm0", "62f1740859c2", "refuses"),
    ("Z1-10:vmulps_rx_hi", "vmulps %xmm18, %xmm17, %xmm16", "62a1740059c2", "refuses"),
    ("Z1-10:vmulps_ry", "{evex} vmulps %ymm2, %ymm1, %ymm0", "62f1742859c2", "refuses"),
    ("Z1-10:vmulps_ry_hi", "vmulps %ymm18, %ymm17, %ymm16", "62a1742059c2", "refuses"),
    ("Z1-10:vmulps_rz", "vmulps %zmm2, %zmm1, %zmm0", "62f1744859c2", "refuses"),
    ("Z1-10:vmulps_rz_hi", "vmulps %zmm18, %zmm17, %zmm16", "62a1744059c2", "refuses"),
    ("Z1-10:vmulps_mx", "{evex} vmulps (%rbx), %xmm1, %xmm0", "62f174085903", "refuses"),
    ("Z1-10:vmulps_mx_hi", "vmulps (%rbx), %xmm17, %xmm16", "62e174005903", "refuses"),
    ("Z1-10:vmulps_my", "{evex} vmulps (%rbx), %ymm1, %ymm0", "62f174285903", "refuses"),
    ("Z1-10:vmulps_my_hi", "vmulps (%rbx), %ymm17, %ymm16", "62e174205903", "refuses"),
    ("Z1-10:vmulps_mz", "vmulps (%rbx), %zmm1, %zmm0", "62f174485903", "refuses"),
    ("Z1-10:vmulps_mz_hi", "vmulps (%rbx), %zmm17, %zmm16", "62e174405903", "refuses"),
    ("Z1-10:vfnmadd231pd_rx", "{evex} vfnmadd231pd %xmm2, %xmm1, %xmm0", "62f2f508bcc2", "refuses"),
    ("Z1-10:vfnmadd231pd_rx_hi", "vfnmadd231pd %xmm18, %xmm17, %xmm16", "62a2f500bcc2", "refuses"),
    ("Z1-10:vfnmadd231pd_ry", "{evex} vfnmadd231pd %ymm2, %ymm1, %ymm0", "62f2f528bcc2", "refuses"),
    ("Z1-10:vfnmadd231pd_ry_hi", "vfnmadd231pd %ymm18, %ymm17, %ymm16", "62a2f520bcc2", "refuses"),
    ("Z1-10:vfnmadd231pd_rz", "vfnmadd231pd %zmm2, %zmm1, %zmm0", "62f2f548bcc2", "refuses"),
    ("Z1-10:vfnmadd231pd_rz_hi", "vfnmadd231pd %zmm18, %zmm17, %zmm16", "62a2f540bcc2", "refuses"),
    ("Z1-10:vfnmadd231pd_mx", "{evex} vfnmadd231pd (%rbx), %xmm1, %xmm0", "62f2f508bc03", "refuses"),
    ("Z1-10:vfnmadd231pd_mx_hi", "vfnmadd231pd (%rbx), %xmm17, %xmm16", "62e2f500bc03", "refuses"),
    ("Z1-10:vfnmadd231pd_my", "{evex} vfnmadd231pd (%rbx), %ymm1, %ymm0", "62f2f528bc03", "refuses"),
    ("Z1-10:vfnmadd231pd_my_hi", "vfnmadd231pd (%rbx), %ymm17, %ymm16", "62e2f520bc03", "refuses"),
    ("Z1-10:vfnmadd231pd_mz", "vfnmadd231pd (%rbx), %zmm1, %zmm0", "62f2f548bc03", "refuses"),
    ("Z1-10:vfnmadd231pd_mz_hi", "vfnmadd231pd (%rbx), %zmm17, %zmm16", "62e2f540bc03", "refuses"),
    ("Z1-10:vfnmadd231ps_rx", "{evex} vfnmadd231ps %xmm2, %xmm1, %xmm0", "62f27508bcc2", "refuses"),
    ("Z1-10:vfnmadd231ps_rx_hi", "vfnmadd231ps %xmm18, %xmm17, %xmm16", "62a27500bcc2", "refuses"),
    ("Z1-10:vfnmadd231ps_ry", "{evex} vfnmadd231ps %ymm2, %ymm1, %ymm0", "62f27528bcc2", "refuses"),
    ("Z1-10:vfnmadd231ps_ry_hi", "vfnmadd231ps %ymm18, %ymm17, %ymm16", "62a27520bcc2", "refuses"),
    ("Z1-10:vfnmadd231ps_rz", "vfnmadd231ps %zmm2, %zmm1, %zmm0", "62f27548bcc2", "refuses"),
    ("Z1-10:vfnmadd231ps_rz_hi", "vfnmadd231ps %zmm18, %zmm17, %zmm16", "62a27540bcc2", "refuses"),
    ("Z1-10:vfnmadd231ps_mx", "{evex} vfnmadd231ps (%rbx), %xmm1, %xmm0", "62f27508bc03", "refuses"),
    ("Z1-10:vfnmadd231ps_mx_hi", "vfnmadd231ps (%rbx), %xmm17, %xmm16", "62e27500bc03", "refuses"),
    ("Z1-10:vfnmadd231ps_my", "{evex} vfnmadd231ps (%rbx), %ymm1, %ymm0", "62f27528bc03", "refuses"),
    ("Z1-10:vfnmadd231ps_my_hi", "vfnmadd231ps (%rbx), %ymm17, %ymm16", "62e27520bc03", "refuses"),
    ("Z1-10:vfnmadd231ps_mz", "vfnmadd231ps (%rbx), %zmm1, %zmm0", "62f27548bc03", "refuses"),
    ("Z1-10:vfnmadd231ps_mz_hi", "vfnmadd231ps (%rbx), %zmm17, %zmm16", "62e27540bc03", "refuses"),
    ("Z1-10:vcvtdq2ps_rx", "{evex} vcvtdq2ps %xmm1, %xmm0", "62f17c085bc1", "refuses"),
    ("Z1-10:vcvtdq2ps_rx_hi", "vcvtdq2ps %xmm17, %xmm16", "62a17c085bc1", "refuses"),
    ("Z1-10:vcvtdq2ps_ry", "{evex} vcvtdq2ps %ymm1, %ymm0", "62f17c285bc1", "refuses"),
    ("Z1-10:vcvtdq2ps_ry_hi", "vcvtdq2ps %ymm17, %ymm16", "62a17c285bc1", "refuses"),
    ("Z1-10:vcvtdq2ps_rz", "vcvtdq2ps %zmm1, %zmm0", "62f17c485bc1", "refuses"),
    ("Z1-10:vcvtdq2ps_rz_hi", "vcvtdq2ps %zmm17, %zmm16", "62a17c485bc1", "refuses"),
    ("Z1-10:vcvtdq2ps_mx", "{evex} vcvtdq2ps (%rbx), %xmm0", "62f17c085b03", "refuses"),
    ("Z1-10:vcvtdq2ps_mx_hi", "vcvtdq2ps (%rbx), %xmm16", "62e17c085b03", "refuses"),
    ("Z1-10:vcvtdq2ps_my", "{evex} vcvtdq2ps (%rbx), %ymm0", "62f17c285b03", "refuses"),
    ("Z1-10:vcvtdq2ps_my_hi", "vcvtdq2ps (%rbx), %ymm16", "62e17c285b03", "refuses"),
    ("Z1-10:vcvtdq2ps_mz", "vcvtdq2ps (%rbx), %zmm0", "62f17c485b03", "refuses"),
    ("Z1-10:vcvtdq2ps_mz_hi", "vcvtdq2ps (%rbx), %zmm16", "62e17c485b03", "refuses"),
    ("Z1-10:vsubps_rx", "{evex} vsubps %xmm2, %xmm1, %xmm0", "62f174085cc2", "refuses"),
    ("Z1-10:vsubps_rx_hi", "vsubps %xmm18, %xmm17, %xmm16", "62a174005cc2", "refuses"),
    ("Z1-10:vsubps_ry", "{evex} vsubps %ymm2, %ymm1, %ymm0", "62f174285cc2", "refuses"),
    ("Z1-10:vsubps_ry_hi", "vsubps %ymm18, %ymm17, %ymm16", "62a174205cc2", "refuses"),
    ("Z1-10:vsubps_rz", "vsubps %zmm2, %zmm1, %zmm0", "62f174485cc2", "refuses"),
    ("Z1-10:vsubps_rz_hi", "vsubps %zmm18, %zmm17, %zmm16", "62a174405cc2", "refuses"),
    ("Z1-10:vsubps_mx", "{evex} vsubps (%rbx), %xmm1, %xmm0", "62f174085c03", "refuses"),
    ("Z1-10:vsubps_mx_hi", "vsubps (%rbx), %xmm17, %xmm16", "62e174005c03", "refuses"),
    ("Z1-10:vsubps_my", "{evex} vsubps (%rbx), %ymm1, %ymm0", "62f174285c03", "refuses"),
    ("Z1-10:vsubps_my_hi", "vsubps (%rbx), %ymm17, %ymm16", "62e174205c03", "refuses"),
    ("Z1-10:vsubps_mz", "vsubps (%rbx), %zmm1, %zmm0", "62f174485c03", "refuses"),
    ("Z1-10:vsubps_mz_hi", "vsubps (%rbx), %zmm17, %zmm16", "62e174405c03", "refuses"),
    ("Z1-10:vcvtps2pd_rx", "{evex} vcvtps2pd %xmm1, %xmm0", "62f17c085ac1", "refuses"),
    ("Z1-10:vcvtps2pd_rx_hi", "vcvtps2pd %xmm17, %xmm16", "62a17c085ac1", "refuses"),
    ("Z1-10:vcvtps2pd_ry", "{evex} vcvtps2pd %xmm1, %ymm0", "62f17c285ac1", "refuses"),
    ("Z1-10:vcvtps2pd_ry_hi", "vcvtps2pd %xmm17, %ymm16", "62a17c285ac1", "refuses"),
    ("Z1-10:vcvtps2pd_rz", "vcvtps2pd %ymm1, %zmm0", "62f17c485ac1", "refuses"),
    ("Z1-10:vcvtps2pd_rz_hi", "vcvtps2pd %ymm17, %zmm16", "62a17c485ac1", "refuses"),
    ("Z1-10:vcvtps2pd_mx", "{evex} vcvtps2pd (%rbx), %xmm0", "62f17c085a03", "refuses"),
    ("Z1-10:vcvtps2pd_mx_hi", "vcvtps2pd (%rbx), %xmm16", "62e17c085a03", "refuses"),
    ("Z1-10:vcvtps2pd_my", "{evex} vcvtps2pd (%rbx), %ymm0", "62f17c285a03", "refuses"),
    ("Z1-10:vcvtps2pd_my_hi", "vcvtps2pd (%rbx), %ymm16", "62e17c285a03", "refuses"),
    ("Z1-10:vcvtps2pd_mz", "vcvtps2pd (%rbx), %zmm0", "62f17c485a03", "refuses"),
    ("Z1-10:vcvtps2pd_mz_hi", "vcvtps2pd (%rbx), %zmm16", "62e17c485a03", "refuses"),
    ("Z1-10:vfmsub213pd_rx", "{evex} vfmsub213pd %xmm2, %xmm1, %xmm0", "62f2f508aac2", "refuses"),
    ("Z1-10:vfmsub213pd_rx_hi", "vfmsub213pd %xmm18, %xmm17, %xmm16", "62a2f500aac2", "refuses"),
    ("Z1-10:vfmsub213pd_ry", "{evex} vfmsub213pd %ymm2, %ymm1, %ymm0", "62f2f528aac2", "refuses"),
    ("Z1-10:vfmsub213pd_ry_hi", "vfmsub213pd %ymm18, %ymm17, %ymm16", "62a2f520aac2", "refuses"),
    ("Z1-10:vfmsub213pd_rz", "vfmsub213pd %zmm2, %zmm1, %zmm0", "62f2f548aac2", "refuses"),
    ("Z1-10:vfmsub213pd_rz_hi", "vfmsub213pd %zmm18, %zmm17, %zmm16", "62a2f540aac2", "refuses"),
    ("Z1-10:vfmsub213pd_mx", "{evex} vfmsub213pd (%rbx), %xmm1, %xmm0", "62f2f508aa03", "refuses"),
    ("Z1-10:vfmsub213pd_mx_hi", "vfmsub213pd (%rbx), %xmm17, %xmm16", "62e2f500aa03", "refuses"),
    ("Z1-10:vfmsub213pd_my", "{evex} vfmsub213pd (%rbx), %ymm1, %ymm0", "62f2f528aa03", "refuses"),
    ("Z1-10:vfmsub213pd_my_hi", "vfmsub213pd (%rbx), %ymm17, %ymm16", "62e2f520aa03", "refuses"),
    ("Z1-10:vfmsub213pd_mz", "vfmsub213pd (%rbx), %zmm1, %zmm0", "62f2f548aa03", "refuses"),
    ("Z1-10:vfmsub213pd_mz_hi", "vfmsub213pd (%rbx), %zmm17, %zmm16", "62e2f540aa03", "refuses"),
    ("Z1-10:vcvtdq2pd_rx", "{evex} vcvtdq2pd %xmm1, %xmm0", "62f17e08e6c1", "refuses"),
    ("Z1-10:vcvtdq2pd_rx_hi", "vcvtdq2pd %xmm17, %xmm16", "62a17e08e6c1", "refuses"),
    ("Z1-10:vcvtdq2pd_ry", "{evex} vcvtdq2pd %xmm1, %ymm0", "62f17e28e6c1", "refuses"),
    ("Z1-10:vcvtdq2pd_ry_hi", "vcvtdq2pd %xmm17, %ymm16", "62a17e28e6c1", "refuses"),
    ("Z1-10:vcvtdq2pd_rz", "vcvtdq2pd %ymm1, %zmm0", "62f17e48e6c1", "refuses"),
    ("Z1-10:vcvtdq2pd_rz_hi", "vcvtdq2pd %ymm17, %zmm16", "62a17e48e6c1", "refuses"),
    ("Z1-10:vcvtdq2pd_mx", "{evex} vcvtdq2pd (%rbx), %xmm0", "62f17e08e603", "refuses"),
    ("Z1-10:vcvtdq2pd_mx_hi", "vcvtdq2pd (%rbx), %xmm16", "62e17e08e603", "refuses"),
    ("Z1-10:vcvtdq2pd_my", "{evex} vcvtdq2pd (%rbx), %ymm0", "62f17e28e603", "refuses"),
    ("Z1-10:vcvtdq2pd_my_hi", "vcvtdq2pd (%rbx), %ymm16", "62e17e28e603", "refuses"),
    ("Z1-10:vcvtdq2pd_mz", "vcvtdq2pd (%rbx), %zmm0", "62f17e48e603", "refuses"),
    ("Z1-10:vcvtdq2pd_mz_hi", "vcvtdq2pd (%rbx), %zmm16", "62e17e48e603", "refuses"),
    ("Z1-10:vfmadd231pd_rx", "{evex} vfmadd231pd %xmm2, %xmm1, %xmm0", "62f2f508b8c2", "refuses"),
    ("Z1-10:vfmadd231pd_rx_hi", "vfmadd231pd %xmm18, %xmm17, %xmm16", "62a2f500b8c2", "refuses"),
    ("Z1-10:vfmadd231pd_ry", "{evex} vfmadd231pd %ymm2, %ymm1, %ymm0", "62f2f528b8c2", "refuses"),
    ("Z1-10:vfmadd231pd_ry_hi", "vfmadd231pd %ymm18, %ymm17, %ymm16", "62a2f520b8c2", "refuses"),
    ("Z1-10:vfmadd231pd_rz", "vfmadd231pd %zmm2, %zmm1, %zmm0", "62f2f548b8c2", "refuses"),
    ("Z1-10:vfmadd231pd_rz_hi", "vfmadd231pd %zmm18, %zmm17, %zmm16", "62a2f540b8c2", "refuses"),
    ("Z1-10:vfmadd231pd_mx", "{evex} vfmadd231pd (%rbx), %xmm1, %xmm0", "62f2f508b803", "refuses"),
    ("Z1-10:vfmadd231pd_mx_hi", "vfmadd231pd (%rbx), %xmm17, %xmm16", "62e2f500b803", "refuses"),
    ("Z1-10:vfmadd231pd_my", "{evex} vfmadd231pd (%rbx), %ymm1, %ymm0", "62f2f528b803", "refuses"),
    ("Z1-10:vfmadd231pd_my_hi", "vfmadd231pd (%rbx), %ymm17, %ymm16", "62e2f520b803", "refuses"),
    ("Z1-10:vfmadd231pd_mz", "vfmadd231pd (%rbx), %zmm1, %zmm0", "62f2f548b803", "refuses"),
    ("Z1-10:vfmadd231pd_mz_hi", "vfmadd231pd (%rbx), %zmm17, %zmm16", "62e2f540b803", "refuses"),
    ("Z1-10:vfnmadd132pd_rx", "{evex} vfnmadd132pd %xmm2, %xmm1, %xmm0", "62f2f5089cc2", "refuses"),
    ("Z1-10:vfnmadd132pd_rx_hi", "vfnmadd132pd %xmm18, %xmm17, %xmm16", "62a2f5009cc2", "refuses"),
    ("Z1-10:vfnmadd132pd_ry", "{evex} vfnmadd132pd %ymm2, %ymm1, %ymm0", "62f2f5289cc2", "refuses"),
    ("Z1-10:vfnmadd132pd_ry_hi", "vfnmadd132pd %ymm18, %ymm17, %ymm16", "62a2f5209cc2", "refuses"),
    ("Z1-10:vfnmadd132pd_rz", "vfnmadd132pd %zmm2, %zmm1, %zmm0", "62f2f5489cc2", "refuses"),
    ("Z1-10:vfnmadd132pd_rz_hi", "vfnmadd132pd %zmm18, %zmm17, %zmm16", "62a2f5409cc2", "refuses"),
    ("Z1-10:vfnmadd132pd_mx", "{evex} vfnmadd132pd (%rbx), %xmm1, %xmm0", "62f2f5089c03", "refuses"),
    ("Z1-10:vfnmadd132pd_mx_hi", "vfnmadd132pd (%rbx), %xmm17, %xmm16", "62e2f5009c03", "refuses"),
    ("Z1-10:vfnmadd132pd_my", "{evex} vfnmadd132pd (%rbx), %ymm1, %ymm0", "62f2f5289c03", "refuses"),
    ("Z1-10:vfnmadd132pd_my_hi", "vfnmadd132pd (%rbx), %ymm17, %ymm16", "62e2f5209c03", "refuses"),
    ("Z1-10:vfnmadd132pd_mz", "vfnmadd132pd (%rbx), %zmm1, %zmm0", "62f2f5489c03", "refuses"),
    ("Z1-10:vfnmadd132pd_mz_hi", "vfnmadd132pd (%rbx), %zmm17, %zmm16", "62e2f5409c03", "refuses"),
    ("Z1-10:vfnmadd132ps_rx", "{evex} vfnmadd132ps %xmm2, %xmm1, %xmm0", "62f275089cc2", "refuses"),
    ("Z1-10:vfnmadd132ps_rx_hi", "vfnmadd132ps %xmm18, %xmm17, %xmm16", "62a275009cc2", "refuses"),
    ("Z1-10:vfnmadd132ps_ry", "{evex} vfnmadd132ps %ymm2, %ymm1, %ymm0", "62f275289cc2", "refuses"),
    ("Z1-10:vfnmadd132ps_ry_hi", "vfnmadd132ps %ymm18, %ymm17, %ymm16", "62a275209cc2", "refuses"),
    ("Z1-10:vfnmadd132ps_rz", "vfnmadd132ps %zmm2, %zmm1, %zmm0", "62f275489cc2", "refuses"),
    ("Z1-10:vfnmadd132ps_rz_hi", "vfnmadd132ps %zmm18, %zmm17, %zmm16", "62a275409cc2", "refuses"),
    ("Z1-10:vfnmadd132ps_mx", "{evex} vfnmadd132ps (%rbx), %xmm1, %xmm0", "62f275089c03", "refuses"),
    ("Z1-10:vfnmadd132ps_mx_hi", "vfnmadd132ps (%rbx), %xmm17, %xmm16", "62e275009c03", "refuses"),
    ("Z1-10:vfnmadd132ps_my", "{evex} vfnmadd132ps (%rbx), %ymm1, %ymm0", "62f275289c03", "refuses"),
    ("Z1-10:vfnmadd132ps_my_hi", "vfnmadd132ps (%rbx), %ymm17, %ymm16", "62e275209c03", "refuses"),
    ("Z1-10:vfnmadd132ps_mz", "vfnmadd132ps (%rbx), %zmm1, %zmm0", "62f275489c03", "refuses"),
    ("Z1-10:vfnmadd132ps_mz_hi", "vfnmadd132ps (%rbx), %zmm17, %zmm16", "62e275409c03", "refuses"),
    ("Z1-10:vaddps_rx", "{evex} vaddps %xmm2, %xmm1, %xmm0", "62f1740858c2", "refuses"),
    ("Z1-10:vaddps_rx_hi", "vaddps %xmm18, %xmm17, %xmm16", "62a1740058c2", "refuses"),
    ("Z1-10:vaddps_ry", "{evex} vaddps %ymm2, %ymm1, %ymm0", "62f1742858c2", "refuses"),
    ("Z1-10:vaddps_ry_hi", "vaddps %ymm18, %ymm17, %ymm16", "62a1742058c2", "refuses"),
    ("Z1-10:vaddps_rz", "vaddps %zmm2, %zmm1, %zmm0", "62f1744858c2", "refuses"),
    ("Z1-10:vaddps_rz_hi", "vaddps %zmm18, %zmm17, %zmm16", "62a1744058c2", "refuses"),
    ("Z1-10:vaddps_mx", "{evex} vaddps (%rbx), %xmm1, %xmm0", "62f174085803", "refuses"),
    ("Z1-10:vaddps_mx_hi", "vaddps (%rbx), %xmm17, %xmm16", "62e174005803", "refuses"),
    ("Z1-10:vaddps_my", "{evex} vaddps (%rbx), %ymm1, %ymm0", "62f174285803", "refuses"),
    ("Z1-10:vaddps_my_hi", "vaddps (%rbx), %ymm17, %ymm16", "62e174205803", "refuses"),
    ("Z1-10:vaddps_mz", "vaddps (%rbx), %zmm1, %zmm0", "62f174485803", "refuses"),
    ("Z1-10:vaddps_mz_hi", "vaddps (%rbx), %zmm17, %zmm16", "62e174405803", "refuses"),
    ("Z1-10:vcvtpd2ps_rx", "{evex} vcvtpd2ps %xmm1, %xmm0", "62f1fd085ac1", "refuses"),
    ("Z1-10:vcvtpd2ps_rx_hi", "vcvtpd2ps %xmm17, %xmm16", "62a1fd085ac1", "refuses"),
    ("Z1-10:vcvtpd2ps_ry", "{evex} vcvtpd2ps %ymm1, %xmm0", "62f1fd285ac1", "refuses"),
    ("Z1-10:vcvtpd2ps_ry_hi", "vcvtpd2ps %ymm17, %xmm16", "62a1fd285ac1", "refuses"),
    ("Z1-10:vcvtpd2ps_rz", "vcvtpd2ps %zmm1, %ymm0", "62f1fd485ac1", "refuses"),
    ("Z1-10:vcvtpd2ps_rz_hi", "vcvtpd2ps %zmm17, %ymm16", "62a1fd485ac1", "refuses"),
    ("Z1-10:vcvtpd2ps_mx", "{evex} vcvtpd2psx (%rbx), %xmm0", "62f1fd085a03", "refuses"),
    ("Z1-10:vcvtpd2ps_mx_hi", "vcvtpd2psx (%rbx), %xmm16", "62e1fd085a03", "refuses"),
    ("Z1-10:vcvtpd2ps_my", "{evex} vcvtpd2psy (%rbx), %xmm0", "62f1fd285a03", "refuses"),
    ("Z1-10:vcvtpd2ps_my_hi", "vcvtpd2psy (%rbx), %xmm16", "62e1fd285a03", "refuses"),
    ("Z1-10:vcvtpd2ps_mz", "vcvtpd2ps (%rbx), %ymm0", "62f1fd485a03", "refuses"),
    ("Z1-10:vcvtpd2ps_mz_hi", "vcvtpd2ps (%rbx), %ymm16", "62e1fd485a03", "refuses"),
    ("Z1-10:vcvttps2dq_rx", "{evex} vcvttps2dq %xmm1, %xmm0", "62f17e085bc1", "refuses"),
    ("Z1-10:vcvttps2dq_rx_hi", "vcvttps2dq %xmm17, %xmm16", "62a17e085bc1", "refuses"),
    ("Z1-10:vcvttps2dq_ry", "{evex} vcvttps2dq %ymm1, %ymm0", "62f17e285bc1", "refuses"),
    ("Z1-10:vcvttps2dq_ry_hi", "vcvttps2dq %ymm17, %ymm16", "62a17e285bc1", "refuses"),
    ("Z1-10:vcvttps2dq_rz", "vcvttps2dq %zmm1, %zmm0", "62f17e485bc1", "refuses"),
    ("Z1-10:vcvttps2dq_rz_hi", "vcvttps2dq %zmm17, %zmm16", "62a17e485bc1", "refuses"),
    ("Z1-10:vcvttps2dq_mx", "{evex} vcvttps2dq (%rbx), %xmm0", "62f17e085b03", "refuses"),
    ("Z1-10:vcvttps2dq_mx_hi", "vcvttps2dq (%rbx), %xmm16", "62e17e085b03", "refuses"),
    ("Z1-10:vcvttps2dq_my", "{evex} vcvttps2dq (%rbx), %ymm0", "62f17e285b03", "refuses"),
    ("Z1-10:vcvttps2dq_my_hi", "vcvttps2dq (%rbx), %ymm16", "62e17e285b03", "refuses"),
    ("Z1-10:vcvttps2dq_mz", "vcvttps2dq (%rbx), %zmm0", "62f17e485b03", "refuses"),
    ("Z1-10:vcvttps2dq_mz_hi", "vcvttps2dq (%rbx), %zmm16", "62e17e485b03", "refuses"),
    ("Z1-10:vfmadd132pd_rx", "{evex} vfmadd132pd %xmm2, %xmm1, %xmm0", "62f2f50898c2", "refuses"),
    ("Z1-10:vfmadd132pd_rx_hi", "vfmadd132pd %xmm18, %xmm17, %xmm16", "62a2f50098c2", "refuses"),
    ("Z1-10:vfmadd132pd_ry", "{evex} vfmadd132pd %ymm2, %ymm1, %ymm0", "62f2f52898c2", "refuses"),
    ("Z1-10:vfmadd132pd_ry_hi", "vfmadd132pd %ymm18, %ymm17, %ymm16", "62a2f52098c2", "refuses"),
    ("Z1-10:vfmadd132pd_rz", "vfmadd132pd %zmm2, %zmm1, %zmm0", "62f2f54898c2", "refuses"),
    ("Z1-10:vfmadd132pd_rz_hi", "vfmadd132pd %zmm18, %zmm17, %zmm16", "62a2f54098c2", "refuses"),
    ("Z1-10:vfmadd132pd_mx", "{evex} vfmadd132pd (%rbx), %xmm1, %xmm0", "62f2f5089803", "refuses"),
    ("Z1-10:vfmadd132pd_mx_hi", "vfmadd132pd (%rbx), %xmm17, %xmm16", "62e2f5009803", "refuses"),
    ("Z1-10:vfmadd132pd_my", "{evex} vfmadd132pd (%rbx), %ymm1, %ymm0", "62f2f5289803", "refuses"),
    ("Z1-10:vfmadd132pd_my_hi", "vfmadd132pd (%rbx), %ymm17, %ymm16", "62e2f5209803", "refuses"),
    ("Z1-10:vfmadd132pd_mz", "vfmadd132pd (%rbx), %zmm1, %zmm0", "62f2f5489803", "refuses"),
    ("Z1-10:vfmadd132pd_mz_hi", "vfmadd132pd (%rbx), %zmm17, %zmm16", "62e2f5409803", "refuses"),
    ("Z1-10:vfmadd132ps_rx", "{evex} vfmadd132ps %xmm2, %xmm1, %xmm0", "62f2750898c2", "refuses"),
    ("Z1-10:vfmadd132ps_rx_hi", "vfmadd132ps %xmm18, %xmm17, %xmm16", "62a2750098c2", "refuses"),
    ("Z1-10:vfmadd132ps_ry", "{evex} vfmadd132ps %ymm2, %ymm1, %ymm0", "62f2752898c2", "refuses"),
    ("Z1-10:vfmadd132ps_ry_hi", "vfmadd132ps %ymm18, %ymm17, %ymm16", "62a2752098c2", "refuses"),
    ("Z1-10:vfmadd132ps_rz", "vfmadd132ps %zmm2, %zmm1, %zmm0", "62f2754898c2", "refuses"),
    ("Z1-10:vfmadd132ps_rz_hi", "vfmadd132ps %zmm18, %zmm17, %zmm16", "62a2754098c2", "refuses"),
    ("Z1-10:vfmadd132ps_mx", "{evex} vfmadd132ps (%rbx), %xmm1, %xmm0", "62f275089803", "refuses"),
    ("Z1-10:vfmadd132ps_mx_hi", "vfmadd132ps (%rbx), %xmm17, %xmm16", "62e275009803", "refuses"),
    ("Z1-10:vfmadd132ps_my", "{evex} vfmadd132ps (%rbx), %ymm1, %ymm0", "62f275289803", "refuses"),
    ("Z1-10:vfmadd132ps_my_hi", "vfmadd132ps (%rbx), %ymm17, %ymm16", "62e275209803", "refuses"),
    ("Z1-10:vfmadd132ps_mz", "vfmadd132ps (%rbx), %zmm1, %zmm0", "62f275489803", "refuses"),
    ("Z1-10:vfmadd132ps_mz_hi", "vfmadd132ps (%rbx), %zmm17, %zmm16", "62e275409803", "refuses"),
    ("Z1-10:vfnmadd213pd_rx", "{evex} vfnmadd213pd %xmm2, %xmm1, %xmm0", "62f2f508acc2", "refuses"),
    ("Z1-10:vfnmadd213pd_rx_hi", "vfnmadd213pd %xmm18, %xmm17, %xmm16", "62a2f500acc2", "refuses"),
    ("Z1-10:vfnmadd213pd_ry", "{evex} vfnmadd213pd %ymm2, %ymm1, %ymm0", "62f2f528acc2", "refuses"),
    ("Z1-10:vfnmadd213pd_ry_hi", "vfnmadd213pd %ymm18, %ymm17, %ymm16", "62a2f520acc2", "refuses"),
    ("Z1-10:vfnmadd213pd_rz", "vfnmadd213pd %zmm2, %zmm1, %zmm0", "62f2f548acc2", "refuses"),
    ("Z1-10:vfnmadd213pd_rz_hi", "vfnmadd213pd %zmm18, %zmm17, %zmm16", "62a2f540acc2", "refuses"),
    ("Z1-10:vfnmadd213pd_mx", "{evex} vfnmadd213pd (%rbx), %xmm1, %xmm0", "62f2f508ac03", "refuses"),
    ("Z1-10:vfnmadd213pd_mx_hi", "vfnmadd213pd (%rbx), %xmm17, %xmm16", "62e2f500ac03", "refuses"),
    ("Z1-10:vfnmadd213pd_my", "{evex} vfnmadd213pd (%rbx), %ymm1, %ymm0", "62f2f528ac03", "refuses"),
    ("Z1-10:vfnmadd213pd_my_hi", "vfnmadd213pd (%rbx), %ymm17, %ymm16", "62e2f520ac03", "refuses"),
    ("Z1-10:vfnmadd213pd_mz", "vfnmadd213pd (%rbx), %zmm1, %zmm0", "62f2f548ac03", "refuses"),
    ("Z1-10:vfnmadd213pd_mz_hi", "vfnmadd213pd (%rbx), %zmm17, %zmm16", "62e2f540ac03", "refuses"),
    ("Z1-10:vfnmadd213ps_rx", "{evex} vfnmadd213ps %xmm2, %xmm1, %xmm0", "62f27508acc2", "refuses"),
    ("Z1-10:vfnmadd213ps_rx_hi", "vfnmadd213ps %xmm18, %xmm17, %xmm16", "62a27500acc2", "refuses"),
    ("Z1-10:vfnmadd213ps_ry", "{evex} vfnmadd213ps %ymm2, %ymm1, %ymm0", "62f27528acc2", "refuses"),
    ("Z1-10:vfnmadd213ps_ry_hi", "vfnmadd213ps %ymm18, %ymm17, %ymm16", "62a27520acc2", "refuses"),
    ("Z1-10:vfnmadd213ps_rz", "vfnmadd213ps %zmm2, %zmm1, %zmm0", "62f27548acc2", "refuses"),
    ("Z1-10:vfnmadd213ps_rz_hi", "vfnmadd213ps %zmm18, %zmm17, %zmm16", "62a27540acc2", "refuses"),
    ("Z1-10:vfnmadd213ps_mx", "{evex} vfnmadd213ps (%rbx), %xmm1, %xmm0", "62f27508ac03", "refuses"),
    ("Z1-10:vfnmadd213ps_mx_hi", "vfnmadd213ps (%rbx), %xmm17, %xmm16", "62e27500ac03", "refuses"),
    ("Z1-10:vfnmadd213ps_my", "{evex} vfnmadd213ps (%rbx), %ymm1, %ymm0", "62f27528ac03", "refuses"),
    ("Z1-10:vfnmadd213ps_my_hi", "vfnmadd213ps (%rbx), %ymm17, %ymm16", "62e27520ac03", "refuses"),
    ("Z1-10:vfnmadd213ps_mz", "vfnmadd213ps (%rbx), %zmm1, %zmm0", "62f27548ac03", "refuses"),
    ("Z1-10:vfnmadd213ps_mz_hi", "vfnmadd213ps (%rbx), %zmm17, %zmm16", "62e27540ac03", "refuses"),
    ("Z1-10:vfmadd231ps_rx", "{evex} vfmadd231ps %xmm2, %xmm1, %xmm0", "62f27508b8c2", "refuses"),
    ("Z1-10:vfmadd231ps_rx_hi", "vfmadd231ps %xmm18, %xmm17, %xmm16", "62a27500b8c2", "refuses"),
    ("Z1-10:vfmadd231ps_ry", "{evex} vfmadd231ps %ymm2, %ymm1, %ymm0", "62f27528b8c2", "refuses"),
    ("Z1-10:vfmadd231ps_ry_hi", "vfmadd231ps %ymm18, %ymm17, %ymm16", "62a27520b8c2", "refuses"),
    ("Z1-10:vfmadd231ps_rz", "vfmadd231ps %zmm2, %zmm1, %zmm0", "62f27548b8c2", "refuses"),
    ("Z1-10:vfmadd231ps_rz_hi", "vfmadd231ps %zmm18, %zmm17, %zmm16", "62a27540b8c2", "refuses"),
    ("Z1-10:vfmadd231ps_mx", "{evex} vfmadd231ps (%rbx), %xmm1, %xmm0", "62f27508b803", "refuses"),
    ("Z1-10:vfmadd231ps_mx_hi", "vfmadd231ps (%rbx), %xmm17, %xmm16", "62e27500b803", "refuses"),
    ("Z1-10:vfmadd231ps_my", "{evex} vfmadd231ps (%rbx), %ymm1, %ymm0", "62f27528b803", "refuses"),
    ("Z1-10:vfmadd231ps_my_hi", "vfmadd231ps (%rbx), %ymm17, %ymm16", "62e27520b803", "refuses"),
    ("Z1-10:vfmadd231ps_mz", "vfmadd231ps (%rbx), %zmm1, %zmm0", "62f27548b803", "refuses"),
    ("Z1-10:vfmadd231ps_mz_hi", "vfmadd231ps (%rbx), %zmm17, %zmm16", "62e27540b803", "refuses"),
    ("Z1-10:vcvtps2dq_rx", "{evex} vcvtps2dq %xmm1, %xmm0", "62f17d085bc1", "refuses"),
    ("Z1-10:vcvtps2dq_rx_hi", "vcvtps2dq %xmm17, %xmm16", "62a17d085bc1", "refuses"),
    ("Z1-10:vcvtps2dq_ry", "{evex} vcvtps2dq %ymm1, %ymm0", "62f17d285bc1", "refuses"),
    ("Z1-10:vcvtps2dq_ry_hi", "vcvtps2dq %ymm17, %ymm16", "62a17d285bc1", "refuses"),
    ("Z1-10:vcvtps2dq_rz", "vcvtps2dq %zmm1, %zmm0", "62f17d485bc1", "refuses"),
    ("Z1-10:vcvtps2dq_rz_hi", "vcvtps2dq %zmm17, %zmm16", "62a17d485bc1", "refuses"),
    ("Z1-10:vcvtps2dq_mx", "{evex} vcvtps2dq (%rbx), %xmm0", "62f17d085b03", "refuses"),
    ("Z1-10:vcvtps2dq_mx_hi", "vcvtps2dq (%rbx), %xmm16", "62e17d085b03", "refuses"),
    ("Z1-10:vcvtps2dq_my", "{evex} vcvtps2dq (%rbx), %ymm0", "62f17d285b03", "refuses"),
    ("Z1-10:vcvtps2dq_my_hi", "vcvtps2dq (%rbx), %ymm16", "62e17d285b03", "refuses"),
    ("Z1-10:vcvtps2dq_mz", "vcvtps2dq (%rbx), %zmm0", "62f17d485b03", "refuses"),
    ("Z1-10:vcvtps2dq_mz_hi", "vcvtps2dq (%rbx), %zmm16", "62e17d485b03", "refuses"),
    ("Z1-10:vcvttpd2dq_rx", "{evex} vcvttpd2dq %xmm1, %xmm0", "62f1fd08e6c1", "refuses"),
    ("Z1-10:vcvttpd2dq_rx_hi", "vcvttpd2dq %xmm17, %xmm16", "62a1fd08e6c1", "refuses"),
    ("Z1-10:vcvttpd2dq_ry", "{evex} vcvttpd2dq %ymm1, %xmm0", "62f1fd28e6c1", "refuses"),
    ("Z1-10:vcvttpd2dq_ry_hi", "vcvttpd2dq %ymm17, %xmm16", "62a1fd28e6c1", "refuses"),
    ("Z1-10:vcvttpd2dq_rz", "vcvttpd2dq %zmm1, %ymm0", "62f1fd48e6c1", "refuses"),
    ("Z1-10:vcvttpd2dq_rz_hi", "vcvttpd2dq %zmm17, %ymm16", "62a1fd48e6c1", "refuses"),
    ("Z1-10:vcvttpd2dq_mx", "{evex} vcvttpd2dqx (%rbx), %xmm0", "62f1fd08e603", "refuses"),
    ("Z1-10:vcvttpd2dq_mx_hi", "vcvttpd2dqx (%rbx), %xmm16", "62e1fd08e603", "refuses"),
    ("Z1-10:vcvttpd2dq_my", "{evex} vcvttpd2dqy (%rbx), %xmm0", "62f1fd28e603", "refuses"),
    ("Z1-10:vcvttpd2dq_my_hi", "vcvttpd2dqy (%rbx), %xmm16", "62e1fd28e603", "refuses"),
    ("Z1-10:vcvttpd2dq_mz", "vcvttpd2dq (%rbx), %ymm0", "62f1fd48e603", "refuses"),
    ("Z1-10:vcvttpd2dq_mz_hi", "vcvttpd2dq (%rbx), %ymm16", "62e1fd48e603", "refuses"),
    ("Z1-10:vfmaddsub132pd_rx", "{evex} vfmaddsub132pd %xmm2, %xmm1, %xmm0", "62f2f50896c2", "refuses"),
    ("Z1-10:vfmaddsub132pd_rx_hi", "vfmaddsub132pd %xmm18, %xmm17, %xmm16", "62a2f50096c2", "refuses"),
    ("Z1-10:vfmaddsub132pd_ry", "{evex} vfmaddsub132pd %ymm2, %ymm1, %ymm0", "62f2f52896c2", "refuses"),
    ("Z1-10:vfmaddsub132pd_ry_hi", "vfmaddsub132pd %ymm18, %ymm17, %ymm16", "62a2f52096c2", "refuses"),
    ("Z1-10:vfmaddsub132pd_rz", "vfmaddsub132pd %zmm2, %zmm1, %zmm0", "62f2f54896c2", "refuses"),
    ("Z1-10:vfmaddsub132pd_rz_hi", "vfmaddsub132pd %zmm18, %zmm17, %zmm16", "62a2f54096c2", "refuses"),
    ("Z1-10:vfmaddsub132pd_mx", "{evex} vfmaddsub132pd (%rbx), %xmm1, %xmm0", "62f2f5089603", "refuses"),
    ("Z1-10:vfmaddsub132pd_mx_hi", "vfmaddsub132pd (%rbx), %xmm17, %xmm16", "62e2f5009603", "refuses"),
    ("Z1-10:vfmaddsub132pd_my", "{evex} vfmaddsub132pd (%rbx), %ymm1, %ymm0", "62f2f5289603", "refuses"),
    ("Z1-10:vfmaddsub132pd_my_hi", "vfmaddsub132pd (%rbx), %ymm17, %ymm16", "62e2f5209603", "refuses"),
    ("Z1-10:vfmaddsub132pd_mz", "vfmaddsub132pd (%rbx), %zmm1, %zmm0", "62f2f5489603", "refuses"),
    ("Z1-10:vfmaddsub132pd_mz_hi", "vfmaddsub132pd (%rbx), %zmm17, %zmm16", "62e2f5409603", "refuses"),
    ("Z1-10:vfmaddsub132ps_rx", "{evex} vfmaddsub132ps %xmm2, %xmm1, %xmm0", "62f2750896c2", "refuses"),
    ("Z1-10:vfmaddsub132ps_rx_hi", "vfmaddsub132ps %xmm18, %xmm17, %xmm16", "62a2750096c2", "refuses"),
    ("Z1-10:vfmaddsub132ps_ry", "{evex} vfmaddsub132ps %ymm2, %ymm1, %ymm0", "62f2752896c2", "refuses"),
    ("Z1-10:vfmaddsub132ps_ry_hi", "vfmaddsub132ps %ymm18, %ymm17, %ymm16", "62a2752096c2", "refuses"),
    ("Z1-10:vfmaddsub132ps_rz", "vfmaddsub132ps %zmm2, %zmm1, %zmm0", "62f2754896c2", "refuses"),
    ("Z1-10:vfmaddsub132ps_rz_hi", "vfmaddsub132ps %zmm18, %zmm17, %zmm16", "62a2754096c2", "refuses"),
    ("Z1-10:vfmaddsub132ps_mx", "{evex} vfmaddsub132ps (%rbx), %xmm1, %xmm0", "62f275089603", "refuses"),
    ("Z1-10:vfmaddsub132ps_mx_hi", "vfmaddsub132ps (%rbx), %xmm17, %xmm16", "62e275009603", "refuses"),
    ("Z1-10:vfmaddsub132ps_my", "{evex} vfmaddsub132ps (%rbx), %ymm1, %ymm0", "62f275289603", "refuses"),
    ("Z1-10:vfmaddsub132ps_my_hi", "vfmaddsub132ps (%rbx), %ymm17, %ymm16", "62e275209603", "refuses"),
    ("Z1-10:vfmaddsub132ps_mz", "vfmaddsub132ps (%rbx), %zmm1, %zmm0", "62f275489603", "refuses"),
    ("Z1-10:vfmaddsub132ps_mz_hi", "vfmaddsub132ps (%rbx), %zmm17, %zmm16", "62e275409603", "refuses"),
    ("Z1-10:vfmaddsub213pd_rx", "{evex} vfmaddsub213pd %xmm2, %xmm1, %xmm0", "62f2f508a6c2", "refuses"),
    ("Z1-10:vfmaddsub213pd_rx_hi", "vfmaddsub213pd %xmm18, %xmm17, %xmm16", "62a2f500a6c2", "refuses"),
    ("Z1-10:vfmaddsub213pd_ry", "{evex} vfmaddsub213pd %ymm2, %ymm1, %ymm0", "62f2f528a6c2", "refuses"),
    ("Z1-10:vfmaddsub213pd_ry_hi", "vfmaddsub213pd %ymm18, %ymm17, %ymm16", "62a2f520a6c2", "refuses"),
    ("Z1-10:vfmaddsub213pd_rz", "vfmaddsub213pd %zmm2, %zmm1, %zmm0", "62f2f548a6c2", "refuses"),
    ("Z1-10:vfmaddsub213pd_rz_hi", "vfmaddsub213pd %zmm18, %zmm17, %zmm16", "62a2f540a6c2", "refuses"),
    ("Z1-10:vfmaddsub213pd_mx", "{evex} vfmaddsub213pd (%rbx), %xmm1, %xmm0", "62f2f508a603", "refuses"),
    ("Z1-10:vfmaddsub213pd_mx_hi", "vfmaddsub213pd (%rbx), %xmm17, %xmm16", "62e2f500a603", "refuses"),
    ("Z1-10:vfmaddsub213pd_my", "{evex} vfmaddsub213pd (%rbx), %ymm1, %ymm0", "62f2f528a603", "refuses"),
    ("Z1-10:vfmaddsub213pd_my_hi", "vfmaddsub213pd (%rbx), %ymm17, %ymm16", "62e2f520a603", "refuses"),
    ("Z1-10:vfmaddsub213pd_mz", "vfmaddsub213pd (%rbx), %zmm1, %zmm0", "62f2f548a603", "refuses"),
    ("Z1-10:vfmaddsub213pd_mz_hi", "vfmaddsub213pd (%rbx), %zmm17, %zmm16", "62e2f540a603", "refuses"),
    ("Z1-10:vfmaddsub213ps_rx", "{evex} vfmaddsub213ps %xmm2, %xmm1, %xmm0", "62f27508a6c2", "refuses"),
    ("Z1-10:vfmaddsub213ps_rx_hi", "vfmaddsub213ps %xmm18, %xmm17, %xmm16", "62a27500a6c2", "refuses"),
    ("Z1-10:vfmaddsub213ps_ry", "{evex} vfmaddsub213ps %ymm2, %ymm1, %ymm0", "62f27528a6c2", "refuses"),
    ("Z1-10:vfmaddsub213ps_ry_hi", "vfmaddsub213ps %ymm18, %ymm17, %ymm16", "62a27520a6c2", "refuses"),
    ("Z1-10:vfmaddsub213ps_rz", "vfmaddsub213ps %zmm2, %zmm1, %zmm0", "62f27548a6c2", "refuses"),
    ("Z1-10:vfmaddsub213ps_rz_hi", "vfmaddsub213ps %zmm18, %zmm17, %zmm16", "62a27540a6c2", "refuses"),
    ("Z1-10:vfmaddsub213ps_mx", "{evex} vfmaddsub213ps (%rbx), %xmm1, %xmm0", "62f27508a603", "refuses"),
    ("Z1-10:vfmaddsub213ps_mx_hi", "vfmaddsub213ps (%rbx), %xmm17, %xmm16", "62e27500a603", "refuses"),
    ("Z1-10:vfmaddsub213ps_my", "{evex} vfmaddsub213ps (%rbx), %ymm1, %ymm0", "62f27528a603", "refuses"),
    ("Z1-10:vfmaddsub213ps_my_hi", "vfmaddsub213ps (%rbx), %ymm17, %ymm16", "62e27520a603", "refuses"),
    ("Z1-10:vfmaddsub213ps_mz", "vfmaddsub213ps (%rbx), %zmm1, %zmm0", "62f27548a603", "refuses"),
    ("Z1-10:vfmaddsub213ps_mz_hi", "vfmaddsub213ps (%rbx), %zmm17, %zmm16", "62e27540a603", "refuses"),
    ("Z1-10:vfmaddsub231pd_rx", "{evex} vfmaddsub231pd %xmm2, %xmm1, %xmm0", "62f2f508b6c2", "refuses"),
    ("Z1-10:vfmaddsub231pd_rx_hi", "vfmaddsub231pd %xmm18, %xmm17, %xmm16", "62a2f500b6c2", "refuses"),
    ("Z1-10:vfmaddsub231pd_ry", "{evex} vfmaddsub231pd %ymm2, %ymm1, %ymm0", "62f2f528b6c2", "refuses"),
    ("Z1-10:vfmaddsub231pd_ry_hi", "vfmaddsub231pd %ymm18, %ymm17, %ymm16", "62a2f520b6c2", "refuses"),
    ("Z1-10:vfmaddsub231pd_rz", "vfmaddsub231pd %zmm2, %zmm1, %zmm0", "62f2f548b6c2", "refuses"),
    ("Z1-10:vfmaddsub231pd_rz_hi", "vfmaddsub231pd %zmm18, %zmm17, %zmm16", "62a2f540b6c2", "refuses"),
    ("Z1-10:vfmaddsub231pd_mx", "{evex} vfmaddsub231pd (%rbx), %xmm1, %xmm0", "62f2f508b603", "refuses"),
    ("Z1-10:vfmaddsub231pd_mx_hi", "vfmaddsub231pd (%rbx), %xmm17, %xmm16", "62e2f500b603", "refuses"),
    ("Z1-10:vfmaddsub231pd_my", "{evex} vfmaddsub231pd (%rbx), %ymm1, %ymm0", "62f2f528b603", "refuses"),
    ("Z1-10:vfmaddsub231pd_my_hi", "vfmaddsub231pd (%rbx), %ymm17, %ymm16", "62e2f520b603", "refuses"),
    ("Z1-10:vfmaddsub231pd_mz", "vfmaddsub231pd (%rbx), %zmm1, %zmm0", "62f2f548b603", "refuses"),
    ("Z1-10:vfmaddsub231pd_mz_hi", "vfmaddsub231pd (%rbx), %zmm17, %zmm16", "62e2f540b603", "refuses"),
    ("Z1-10:vfmaddsub231ps_rx", "{evex} vfmaddsub231ps %xmm2, %xmm1, %xmm0", "62f27508b6c2", "refuses"),
    ("Z1-10:vfmaddsub231ps_rx_hi", "vfmaddsub231ps %xmm18, %xmm17, %xmm16", "62a27500b6c2", "refuses"),
    ("Z1-10:vfmaddsub231ps_ry", "{evex} vfmaddsub231ps %ymm2, %ymm1, %ymm0", "62f27528b6c2", "refuses"),
    ("Z1-10:vfmaddsub231ps_ry_hi", "vfmaddsub231ps %ymm18, %ymm17, %ymm16", "62a27520b6c2", "refuses"),
    ("Z1-10:vfmaddsub231ps_rz", "vfmaddsub231ps %zmm2, %zmm1, %zmm0", "62f27548b6c2", "refuses"),
    ("Z1-10:vfmaddsub231ps_rz_hi", "vfmaddsub231ps %zmm18, %zmm17, %zmm16", "62a27540b6c2", "refuses"),
    ("Z1-10:vfmaddsub231ps_mx", "{evex} vfmaddsub231ps (%rbx), %xmm1, %xmm0", "62f27508b603", "refuses"),
    ("Z1-10:vfmaddsub231ps_mx_hi", "vfmaddsub231ps (%rbx), %xmm17, %xmm16", "62e27500b603", "refuses"),
    ("Z1-10:vfmaddsub231ps_my", "{evex} vfmaddsub231ps (%rbx), %ymm1, %ymm0", "62f27528b603", "refuses"),
    ("Z1-10:vfmaddsub231ps_my_hi", "vfmaddsub231ps (%rbx), %ymm17, %ymm16", "62e27520b603", "refuses"),
    ("Z1-10:vfmaddsub231ps_mz", "vfmaddsub231ps (%rbx), %zmm1, %zmm0", "62f27548b603", "refuses"),
    ("Z1-10:vfmaddsub231ps_mz_hi", "vfmaddsub231ps (%rbx), %zmm17, %zmm16", "62e27540b603", "refuses"),
    ("Z1-10:vfmsub132pd_rx", "{evex} vfmsub132pd %xmm2, %xmm1, %xmm0", "62f2f5089ac2", "refuses"),
    ("Z1-10:vfmsub132pd_rx_hi", "vfmsub132pd %xmm18, %xmm17, %xmm16", "62a2f5009ac2", "refuses"),
    ("Z1-10:vfmsub132pd_ry", "{evex} vfmsub132pd %ymm2, %ymm1, %ymm0", "62f2f5289ac2", "refuses"),
    ("Z1-10:vfmsub132pd_ry_hi", "vfmsub132pd %ymm18, %ymm17, %ymm16", "62a2f5209ac2", "refuses"),
    ("Z1-10:vfmsub132pd_rz", "vfmsub132pd %zmm2, %zmm1, %zmm0", "62f2f5489ac2", "refuses"),
    ("Z1-10:vfmsub132pd_rz_hi", "vfmsub132pd %zmm18, %zmm17, %zmm16", "62a2f5409ac2", "refuses"),
    ("Z1-10:vfmsub132pd_mx", "{evex} vfmsub132pd (%rbx), %xmm1, %xmm0", "62f2f5089a03", "refuses"),
    ("Z1-10:vfmsub132pd_mx_hi", "vfmsub132pd (%rbx), %xmm17, %xmm16", "62e2f5009a03", "refuses"),
    ("Z1-10:vfmsub132pd_my", "{evex} vfmsub132pd (%rbx), %ymm1, %ymm0", "62f2f5289a03", "refuses"),
    ("Z1-10:vfmsub132pd_my_hi", "vfmsub132pd (%rbx), %ymm17, %ymm16", "62e2f5209a03", "refuses"),
    ("Z1-10:vfmsub132pd_mz", "vfmsub132pd (%rbx), %zmm1, %zmm0", "62f2f5489a03", "refuses"),
    ("Z1-10:vfmsub132pd_mz_hi", "vfmsub132pd (%rbx), %zmm17, %zmm16", "62e2f5409a03", "refuses"),
    ("Z1-10:vfmsub132ps_rx", "{evex} vfmsub132ps %xmm2, %xmm1, %xmm0", "62f275089ac2", "refuses"),
    ("Z1-10:vfmsub132ps_rx_hi", "vfmsub132ps %xmm18, %xmm17, %xmm16", "62a275009ac2", "refuses"),
    ("Z1-10:vfmsub132ps_ry", "{evex} vfmsub132ps %ymm2, %ymm1, %ymm0", "62f275289ac2", "refuses"),
    ("Z1-10:vfmsub132ps_ry_hi", "vfmsub132ps %ymm18, %ymm17, %ymm16", "62a275209ac2", "refuses"),
    ("Z1-10:vfmsub132ps_rz", "vfmsub132ps %zmm2, %zmm1, %zmm0", "62f275489ac2", "refuses"),
    ("Z1-10:vfmsub132ps_rz_hi", "vfmsub132ps %zmm18, %zmm17, %zmm16", "62a275409ac2", "refuses"),
    ("Z1-10:vfmsub132ps_mx", "{evex} vfmsub132ps (%rbx), %xmm1, %xmm0", "62f275089a03", "refuses"),
    ("Z1-10:vfmsub132ps_mx_hi", "vfmsub132ps (%rbx), %xmm17, %xmm16", "62e275009a03", "refuses"),
    ("Z1-10:vfmsub132ps_my", "{evex} vfmsub132ps (%rbx), %ymm1, %ymm0", "62f275289a03", "refuses"),
    ("Z1-10:vfmsub132ps_my_hi", "vfmsub132ps (%rbx), %ymm17, %ymm16", "62e275209a03", "refuses"),
    ("Z1-10:vfmsub132ps_mz", "vfmsub132ps (%rbx), %zmm1, %zmm0", "62f275489a03", "refuses"),
    ("Z1-10:vfmsub132ps_mz_hi", "vfmsub132ps (%rbx), %zmm17, %zmm16", "62e275409a03", "refuses"),
    ("Z1-10:vfmsub213ps_rx", "{evex} vfmsub213ps %xmm2, %xmm1, %xmm0", "62f27508aac2", "refuses"),
    ("Z1-10:vfmsub213ps_rx_hi", "vfmsub213ps %xmm18, %xmm17, %xmm16", "62a27500aac2", "refuses"),
    ("Z1-10:vfmsub213ps_ry", "{evex} vfmsub213ps %ymm2, %ymm1, %ymm0", "62f27528aac2", "refuses"),
    ("Z1-10:vfmsub213ps_ry_hi", "vfmsub213ps %ymm18, %ymm17, %ymm16", "62a27520aac2", "refuses"),
    ("Z1-10:vfmsub213ps_rz", "vfmsub213ps %zmm2, %zmm1, %zmm0", "62f27548aac2", "refuses"),
    ("Z1-10:vfmsub213ps_rz_hi", "vfmsub213ps %zmm18, %zmm17, %zmm16", "62a27540aac2", "refuses"),
    ("Z1-10:vfmsub213ps_mx", "{evex} vfmsub213ps (%rbx), %xmm1, %xmm0", "62f27508aa03", "refuses"),
    ("Z1-10:vfmsub213ps_mx_hi", "vfmsub213ps (%rbx), %xmm17, %xmm16", "62e27500aa03", "refuses"),
    ("Z1-10:vfmsub213ps_my", "{evex} vfmsub213ps (%rbx), %ymm1, %ymm0", "62f27528aa03", "refuses"),
    ("Z1-10:vfmsub213ps_my_hi", "vfmsub213ps (%rbx), %ymm17, %ymm16", "62e27520aa03", "refuses"),
    ("Z1-10:vfmsub213ps_mz", "vfmsub213ps (%rbx), %zmm1, %zmm0", "62f27548aa03", "refuses"),
    ("Z1-10:vfmsub213ps_mz_hi", "vfmsub213ps (%rbx), %zmm17, %zmm16", "62e27540aa03", "refuses"),
    ("Z1-10:vfmsub231pd_rx", "{evex} vfmsub231pd %xmm2, %xmm1, %xmm0", "62f2f508bac2", "refuses"),
    ("Z1-10:vfmsub231pd_rx_hi", "vfmsub231pd %xmm18, %xmm17, %xmm16", "62a2f500bac2", "refuses"),
    ("Z1-10:vfmsub231pd_ry", "{evex} vfmsub231pd %ymm2, %ymm1, %ymm0", "62f2f528bac2", "refuses"),
    ("Z1-10:vfmsub231pd_ry_hi", "vfmsub231pd %ymm18, %ymm17, %ymm16", "62a2f520bac2", "refuses"),
    ("Z1-10:vfmsub231pd_rz", "vfmsub231pd %zmm2, %zmm1, %zmm0", "62f2f548bac2", "refuses"),
    ("Z1-10:vfmsub231pd_rz_hi", "vfmsub231pd %zmm18, %zmm17, %zmm16", "62a2f540bac2", "refuses"),
    ("Z1-10:vfmsub231pd_mx", "{evex} vfmsub231pd (%rbx), %xmm1, %xmm0", "62f2f508ba03", "refuses"),
    ("Z1-10:vfmsub231pd_mx_hi", "vfmsub231pd (%rbx), %xmm17, %xmm16", "62e2f500ba03", "refuses"),
    ("Z1-10:vfmsub231pd_my", "{evex} vfmsub231pd (%rbx), %ymm1, %ymm0", "62f2f528ba03", "refuses"),
    ("Z1-10:vfmsub231pd_my_hi", "vfmsub231pd (%rbx), %ymm17, %ymm16", "62e2f520ba03", "refuses"),
    ("Z1-10:vfmsub231pd_mz", "vfmsub231pd (%rbx), %zmm1, %zmm0", "62f2f548ba03", "refuses"),
    ("Z1-10:vfmsub231pd_mz_hi", "vfmsub231pd (%rbx), %zmm17, %zmm16", "62e2f540ba03", "refuses"),
    ("Z1-10:vfmsub231ps_rx", "{evex} vfmsub231ps %xmm2, %xmm1, %xmm0", "62f27508bac2", "refuses"),
    ("Z1-10:vfmsub231ps_rx_hi", "vfmsub231ps %xmm18, %xmm17, %xmm16", "62a27500bac2", "refuses"),
    ("Z1-10:vfmsub231ps_ry", "{evex} vfmsub231ps %ymm2, %ymm1, %ymm0", "62f27528bac2", "refuses"),
    ("Z1-10:vfmsub231ps_ry_hi", "vfmsub231ps %ymm18, %ymm17, %ymm16", "62a27520bac2", "refuses"),
    ("Z1-10:vfmsub231ps_rz", "vfmsub231ps %zmm2, %zmm1, %zmm0", "62f27548bac2", "refuses"),
    ("Z1-10:vfmsub231ps_rz_hi", "vfmsub231ps %zmm18, %zmm17, %zmm16", "62a27540bac2", "refuses"),
    ("Z1-10:vfmsub231ps_mx", "{evex} vfmsub231ps (%rbx), %xmm1, %xmm0", "62f27508ba03", "refuses"),
    ("Z1-10:vfmsub231ps_mx_hi", "vfmsub231ps (%rbx), %xmm17, %xmm16", "62e27500ba03", "refuses"),
    ("Z1-10:vfmsub231ps_my", "{evex} vfmsub231ps (%rbx), %ymm1, %ymm0", "62f27528ba03", "refuses"),
    ("Z1-10:vfmsub231ps_my_hi", "vfmsub231ps (%rbx), %ymm17, %ymm16", "62e27520ba03", "refuses"),
    ("Z1-10:vfmsub231ps_mz", "vfmsub231ps (%rbx), %zmm1, %zmm0", "62f27548ba03", "refuses"),
    ("Z1-10:vfmsub231ps_mz_hi", "vfmsub231ps (%rbx), %zmm17, %zmm16", "62e27540ba03", "refuses"),
    ("Z1-10:vfmsubadd132pd_rx", "{evex} vfmsubadd132pd %xmm2, %xmm1, %xmm0", "62f2f50897c2", "refuses"),
    ("Z1-10:vfmsubadd132pd_rx_hi", "vfmsubadd132pd %xmm18, %xmm17, %xmm16", "62a2f50097c2", "refuses"),
    ("Z1-10:vfmsubadd132pd_ry", "{evex} vfmsubadd132pd %ymm2, %ymm1, %ymm0", "62f2f52897c2", "refuses"),
    ("Z1-10:vfmsubadd132pd_ry_hi", "vfmsubadd132pd %ymm18, %ymm17, %ymm16", "62a2f52097c2", "refuses"),
    ("Z1-10:vfmsubadd132pd_rz", "vfmsubadd132pd %zmm2, %zmm1, %zmm0", "62f2f54897c2", "refuses"),
    ("Z1-10:vfmsubadd132pd_rz_hi", "vfmsubadd132pd %zmm18, %zmm17, %zmm16", "62a2f54097c2", "refuses"),
    ("Z1-10:vfmsubadd132pd_mx", "{evex} vfmsubadd132pd (%rbx), %xmm1, %xmm0", "62f2f5089703", "refuses"),
    ("Z1-10:vfmsubadd132pd_mx_hi", "vfmsubadd132pd (%rbx), %xmm17, %xmm16", "62e2f5009703", "refuses"),
    ("Z1-10:vfmsubadd132pd_my", "{evex} vfmsubadd132pd (%rbx), %ymm1, %ymm0", "62f2f5289703", "refuses"),
    ("Z1-10:vfmsubadd132pd_my_hi", "vfmsubadd132pd (%rbx), %ymm17, %ymm16", "62e2f5209703", "refuses"),
    ("Z1-10:vfmsubadd132pd_mz", "vfmsubadd132pd (%rbx), %zmm1, %zmm0", "62f2f5489703", "refuses"),
    ("Z1-10:vfmsubadd132pd_mz_hi", "vfmsubadd132pd (%rbx), %zmm17, %zmm16", "62e2f5409703", "refuses"),
    ("Z1-10:vfmsubadd132ps_rx", "{evex} vfmsubadd132ps %xmm2, %xmm1, %xmm0", "62f2750897c2", "refuses"),
    ("Z1-10:vfmsubadd132ps_rx_hi", "vfmsubadd132ps %xmm18, %xmm17, %xmm16", "62a2750097c2", "refuses"),
    ("Z1-10:vfmsubadd132ps_ry", "{evex} vfmsubadd132ps %ymm2, %ymm1, %ymm0", "62f2752897c2", "refuses"),
    ("Z1-10:vfmsubadd132ps_ry_hi", "vfmsubadd132ps %ymm18, %ymm17, %ymm16", "62a2752097c2", "refuses"),
    ("Z1-10:vfmsubadd132ps_rz", "vfmsubadd132ps %zmm2, %zmm1, %zmm0", "62f2754897c2", "refuses"),
    ("Z1-10:vfmsubadd132ps_rz_hi", "vfmsubadd132ps %zmm18, %zmm17, %zmm16", "62a2754097c2", "refuses"),
    ("Z1-10:vfmsubadd132ps_mx", "{evex} vfmsubadd132ps (%rbx), %xmm1, %xmm0", "62f275089703", "refuses"),
    ("Z1-10:vfmsubadd132ps_mx_hi", "vfmsubadd132ps (%rbx), %xmm17, %xmm16", "62e275009703", "refuses"),
    ("Z1-10:vfmsubadd132ps_my", "{evex} vfmsubadd132ps (%rbx), %ymm1, %ymm0", "62f275289703", "refuses"),
    ("Z1-10:vfmsubadd132ps_my_hi", "vfmsubadd132ps (%rbx), %ymm17, %ymm16", "62e275209703", "refuses"),
    ("Z1-10:vfmsubadd132ps_mz", "vfmsubadd132ps (%rbx), %zmm1, %zmm0", "62f275489703", "refuses"),
    ("Z1-10:vfmsubadd132ps_mz_hi", "vfmsubadd132ps (%rbx), %zmm17, %zmm16", "62e275409703", "refuses"),
    ("Z1-10:vfmsubadd213pd_rx", "{evex} vfmsubadd213pd %xmm2, %xmm1, %xmm0", "62f2f508a7c2", "refuses"),
    ("Z1-10:vfmsubadd213pd_rx_hi", "vfmsubadd213pd %xmm18, %xmm17, %xmm16", "62a2f500a7c2", "refuses"),
    ("Z1-10:vfmsubadd213pd_ry", "{evex} vfmsubadd213pd %ymm2, %ymm1, %ymm0", "62f2f528a7c2", "refuses"),
    ("Z1-10:vfmsubadd213pd_ry_hi", "vfmsubadd213pd %ymm18, %ymm17, %ymm16", "62a2f520a7c2", "refuses"),
    ("Z1-10:vfmsubadd213pd_rz", "vfmsubadd213pd %zmm2, %zmm1, %zmm0", "62f2f548a7c2", "refuses"),
    ("Z1-10:vfmsubadd213pd_rz_hi", "vfmsubadd213pd %zmm18, %zmm17, %zmm16", "62a2f540a7c2", "refuses"),
    ("Z1-10:vfmsubadd213pd_mx", "{evex} vfmsubadd213pd (%rbx), %xmm1, %xmm0", "62f2f508a703", "refuses"),
    ("Z1-10:vfmsubadd213pd_mx_hi", "vfmsubadd213pd (%rbx), %xmm17, %xmm16", "62e2f500a703", "refuses"),
    ("Z1-10:vfmsubadd213pd_my", "{evex} vfmsubadd213pd (%rbx), %ymm1, %ymm0", "62f2f528a703", "refuses"),
    ("Z1-10:vfmsubadd213pd_my_hi", "vfmsubadd213pd (%rbx), %ymm17, %ymm16", "62e2f520a703", "refuses"),
    ("Z1-10:vfmsubadd213pd_mz", "vfmsubadd213pd (%rbx), %zmm1, %zmm0", "62f2f548a703", "refuses"),
    ("Z1-10:vfmsubadd213pd_mz_hi", "vfmsubadd213pd (%rbx), %zmm17, %zmm16", "62e2f540a703", "refuses"),
    ("Z1-10:vfmsubadd213ps_rx", "{evex} vfmsubadd213ps %xmm2, %xmm1, %xmm0", "62f27508a7c2", "refuses"),
    ("Z1-10:vfmsubadd213ps_rx_hi", "vfmsubadd213ps %xmm18, %xmm17, %xmm16", "62a27500a7c2", "refuses"),
    ("Z1-10:vfmsubadd213ps_ry", "{evex} vfmsubadd213ps %ymm2, %ymm1, %ymm0", "62f27528a7c2", "refuses"),
    ("Z1-10:vfmsubadd213ps_ry_hi", "vfmsubadd213ps %ymm18, %ymm17, %ymm16", "62a27520a7c2", "refuses"),
    ("Z1-10:vfmsubadd213ps_rz", "vfmsubadd213ps %zmm2, %zmm1, %zmm0", "62f27548a7c2", "refuses"),
    ("Z1-10:vfmsubadd213ps_rz_hi", "vfmsubadd213ps %zmm18, %zmm17, %zmm16", "62a27540a7c2", "refuses"),
    ("Z1-10:vfmsubadd213ps_mx", "{evex} vfmsubadd213ps (%rbx), %xmm1, %xmm0", "62f27508a703", "refuses"),
    ("Z1-10:vfmsubadd213ps_mx_hi", "vfmsubadd213ps (%rbx), %xmm17, %xmm16", "62e27500a703", "refuses"),
    ("Z1-10:vfmsubadd213ps_my", "{evex} vfmsubadd213ps (%rbx), %ymm1, %ymm0", "62f27528a703", "refuses"),
    ("Z1-10:vfmsubadd213ps_my_hi", "vfmsubadd213ps (%rbx), %ymm17, %ymm16", "62e27520a703", "refuses"),
    ("Z1-10:vfmsubadd213ps_mz", "vfmsubadd213ps (%rbx), %zmm1, %zmm0", "62f27548a703", "refuses"),
    ("Z1-10:vfmsubadd213ps_mz_hi", "vfmsubadd213ps (%rbx), %zmm17, %zmm16", "62e27540a703", "refuses"),
    ("Z1-10:vfmsubadd231pd_rx", "{evex} vfmsubadd231pd %xmm2, %xmm1, %xmm0", "62f2f508b7c2", "refuses"),
    ("Z1-10:vfmsubadd231pd_rx_hi", "vfmsubadd231pd %xmm18, %xmm17, %xmm16", "62a2f500b7c2", "refuses"),
    ("Z1-10:vfmsubadd231pd_ry", "{evex} vfmsubadd231pd %ymm2, %ymm1, %ymm0", "62f2f528b7c2", "refuses"),
    ("Z1-10:vfmsubadd231pd_ry_hi", "vfmsubadd231pd %ymm18, %ymm17, %ymm16", "62a2f520b7c2", "refuses"),
    ("Z1-10:vfmsubadd231pd_rz", "vfmsubadd231pd %zmm2, %zmm1, %zmm0", "62f2f548b7c2", "refuses"),
    ("Z1-10:vfmsubadd231pd_rz_hi", "vfmsubadd231pd %zmm18, %zmm17, %zmm16", "62a2f540b7c2", "refuses"),
    ("Z1-10:vfmsubadd231pd_mx", "{evex} vfmsubadd231pd (%rbx), %xmm1, %xmm0", "62f2f508b703", "refuses"),
    ("Z1-10:vfmsubadd231pd_mx_hi", "vfmsubadd231pd (%rbx), %xmm17, %xmm16", "62e2f500b703", "refuses"),
    ("Z1-10:vfmsubadd231pd_my", "{evex} vfmsubadd231pd (%rbx), %ymm1, %ymm0", "62f2f528b703", "refuses"),
    ("Z1-10:vfmsubadd231pd_my_hi", "vfmsubadd231pd (%rbx), %ymm17, %ymm16", "62e2f520b703", "refuses"),
    ("Z1-10:vfmsubadd231pd_mz", "vfmsubadd231pd (%rbx), %zmm1, %zmm0", "62f2f548b703", "refuses"),
    ("Z1-10:vfmsubadd231pd_mz_hi", "vfmsubadd231pd (%rbx), %zmm17, %zmm16", "62e2f540b703", "refuses"),
    ("Z1-10:vfmsubadd231ps_rx", "{evex} vfmsubadd231ps %xmm2, %xmm1, %xmm0", "62f27508b7c2", "refuses"),
    ("Z1-10:vfmsubadd231ps_rx_hi", "vfmsubadd231ps %xmm18, %xmm17, %xmm16", "62a27500b7c2", "refuses"),
    ("Z1-10:vfmsubadd231ps_ry", "{evex} vfmsubadd231ps %ymm2, %ymm1, %ymm0", "62f27528b7c2", "refuses"),
    ("Z1-10:vfmsubadd231ps_ry_hi", "vfmsubadd231ps %ymm18, %ymm17, %ymm16", "62a27520b7c2", "refuses"),
    ("Z1-10:vfmsubadd231ps_rz", "vfmsubadd231ps %zmm2, %zmm1, %zmm0", "62f27548b7c2", "refuses"),
    ("Z1-10:vfmsubadd231ps_rz_hi", "vfmsubadd231ps %zmm18, %zmm17, %zmm16", "62a27540b7c2", "refuses"),
    ("Z1-10:vfmsubadd231ps_mx", "{evex} vfmsubadd231ps (%rbx), %xmm1, %xmm0", "62f27508b703", "refuses"),
    ("Z1-10:vfmsubadd231ps_mx_hi", "vfmsubadd231ps (%rbx), %xmm17, %xmm16", "62e27500b703", "refuses"),
    ("Z1-10:vfmsubadd231ps_my", "{evex} vfmsubadd231ps (%rbx), %ymm1, %ymm0", "62f27528b703", "refuses"),
    ("Z1-10:vfmsubadd231ps_my_hi", "vfmsubadd231ps (%rbx), %ymm17, %ymm16", "62e27520b703", "refuses"),
    ("Z1-10:vfmsubadd231ps_mz", "vfmsubadd231ps (%rbx), %zmm1, %zmm0", "62f27548b703", "refuses"),
    ("Z1-10:vfmsubadd231ps_mz_hi", "vfmsubadd231ps (%rbx), %zmm17, %zmm16", "62e27540b703", "refuses"),
    ("Z1-10:vfnmsub132pd_rx", "{evex} vfnmsub132pd %xmm2, %xmm1, %xmm0", "62f2f5089ec2", "refuses"),
    ("Z1-10:vfnmsub132pd_rx_hi", "vfnmsub132pd %xmm18, %xmm17, %xmm16", "62a2f5009ec2", "refuses"),
    ("Z1-10:vfnmsub132pd_ry", "{evex} vfnmsub132pd %ymm2, %ymm1, %ymm0", "62f2f5289ec2", "refuses"),
    ("Z1-10:vfnmsub132pd_ry_hi", "vfnmsub132pd %ymm18, %ymm17, %ymm16", "62a2f5209ec2", "refuses"),
    ("Z1-10:vfnmsub132pd_rz", "vfnmsub132pd %zmm2, %zmm1, %zmm0", "62f2f5489ec2", "refuses"),
    ("Z1-10:vfnmsub132pd_rz_hi", "vfnmsub132pd %zmm18, %zmm17, %zmm16", "62a2f5409ec2", "refuses"),
    ("Z1-10:vfnmsub132pd_mx", "{evex} vfnmsub132pd (%rbx), %xmm1, %xmm0", "62f2f5089e03", "refuses"),
    ("Z1-10:vfnmsub132pd_mx_hi", "vfnmsub132pd (%rbx), %xmm17, %xmm16", "62e2f5009e03", "refuses"),
    ("Z1-10:vfnmsub132pd_my", "{evex} vfnmsub132pd (%rbx), %ymm1, %ymm0", "62f2f5289e03", "refuses"),
    ("Z1-10:vfnmsub132pd_my_hi", "vfnmsub132pd (%rbx), %ymm17, %ymm16", "62e2f5209e03", "refuses"),
    ("Z1-10:vfnmsub132pd_mz", "vfnmsub132pd (%rbx), %zmm1, %zmm0", "62f2f5489e03", "refuses"),
    ("Z1-10:vfnmsub132pd_mz_hi", "vfnmsub132pd (%rbx), %zmm17, %zmm16", "62e2f5409e03", "refuses"),
    ("Z1-10:vfnmsub132ps_rx", "{evex} vfnmsub132ps %xmm2, %xmm1, %xmm0", "62f275089ec2", "refuses"),
    ("Z1-10:vfnmsub132ps_rx_hi", "vfnmsub132ps %xmm18, %xmm17, %xmm16", "62a275009ec2", "refuses"),
    ("Z1-10:vfnmsub132ps_ry", "{evex} vfnmsub132ps %ymm2, %ymm1, %ymm0", "62f275289ec2", "refuses"),
    ("Z1-10:vfnmsub132ps_ry_hi", "vfnmsub132ps %ymm18, %ymm17, %ymm16", "62a275209ec2", "refuses"),
    ("Z1-10:vfnmsub132ps_rz", "vfnmsub132ps %zmm2, %zmm1, %zmm0", "62f275489ec2", "refuses"),
    ("Z1-10:vfnmsub132ps_rz_hi", "vfnmsub132ps %zmm18, %zmm17, %zmm16", "62a275409ec2", "refuses"),
    ("Z1-10:vfnmsub132ps_mx", "{evex} vfnmsub132ps (%rbx), %xmm1, %xmm0", "62f275089e03", "refuses"),
    ("Z1-10:vfnmsub132ps_mx_hi", "vfnmsub132ps (%rbx), %xmm17, %xmm16", "62e275009e03", "refuses"),
    ("Z1-10:vfnmsub132ps_my", "{evex} vfnmsub132ps (%rbx), %ymm1, %ymm0", "62f275289e03", "refuses"),
    ("Z1-10:vfnmsub132ps_my_hi", "vfnmsub132ps (%rbx), %ymm17, %ymm16", "62e275209e03", "refuses"),
    ("Z1-10:vfnmsub132ps_mz", "vfnmsub132ps (%rbx), %zmm1, %zmm0", "62f275489e03", "refuses"),
    ("Z1-10:vfnmsub132ps_mz_hi", "vfnmsub132ps (%rbx), %zmm17, %zmm16", "62e275409e03", "refuses"),
    ("Z1-10:vfnmsub213pd_rx", "{evex} vfnmsub213pd %xmm2, %xmm1, %xmm0", "62f2f508aec2", "refuses"),
    ("Z1-10:vfnmsub213pd_rx_hi", "vfnmsub213pd %xmm18, %xmm17, %xmm16", "62a2f500aec2", "refuses"),
    ("Z1-10:vfnmsub213pd_ry", "{evex} vfnmsub213pd %ymm2, %ymm1, %ymm0", "62f2f528aec2", "refuses"),
    ("Z1-10:vfnmsub213pd_ry_hi", "vfnmsub213pd %ymm18, %ymm17, %ymm16", "62a2f520aec2", "refuses"),
    ("Z1-10:vfnmsub213pd_rz", "vfnmsub213pd %zmm2, %zmm1, %zmm0", "62f2f548aec2", "refuses"),
    ("Z1-10:vfnmsub213pd_rz_hi", "vfnmsub213pd %zmm18, %zmm17, %zmm16", "62a2f540aec2", "refuses"),
    ("Z1-10:vfnmsub213pd_mx", "{evex} vfnmsub213pd (%rbx), %xmm1, %xmm0", "62f2f508ae03", "refuses"),
    ("Z1-10:vfnmsub213pd_mx_hi", "vfnmsub213pd (%rbx), %xmm17, %xmm16", "62e2f500ae03", "refuses"),
    ("Z1-10:vfnmsub213pd_my", "{evex} vfnmsub213pd (%rbx), %ymm1, %ymm0", "62f2f528ae03", "refuses"),
    ("Z1-10:vfnmsub213pd_my_hi", "vfnmsub213pd (%rbx), %ymm17, %ymm16", "62e2f520ae03", "refuses"),
    ("Z1-10:vfnmsub213pd_mz", "vfnmsub213pd (%rbx), %zmm1, %zmm0", "62f2f548ae03", "refuses"),
    ("Z1-10:vfnmsub213pd_mz_hi", "vfnmsub213pd (%rbx), %zmm17, %zmm16", "62e2f540ae03", "refuses"),
    ("Z1-10:vfnmsub213ps_rx", "{evex} vfnmsub213ps %xmm2, %xmm1, %xmm0", "62f27508aec2", "refuses"),
    ("Z1-10:vfnmsub213ps_rx_hi", "vfnmsub213ps %xmm18, %xmm17, %xmm16", "62a27500aec2", "refuses"),
    ("Z1-10:vfnmsub213ps_ry", "{evex} vfnmsub213ps %ymm2, %ymm1, %ymm0", "62f27528aec2", "refuses"),
    ("Z1-10:vfnmsub213ps_ry_hi", "vfnmsub213ps %ymm18, %ymm17, %ymm16", "62a27520aec2", "refuses"),
    ("Z1-10:vfnmsub213ps_rz", "vfnmsub213ps %zmm2, %zmm1, %zmm0", "62f27548aec2", "refuses"),
    ("Z1-10:vfnmsub213ps_rz_hi", "vfnmsub213ps %zmm18, %zmm17, %zmm16", "62a27540aec2", "refuses"),
    ("Z1-10:vfnmsub213ps_mx", "{evex} vfnmsub213ps (%rbx), %xmm1, %xmm0", "62f27508ae03", "refuses"),
    ("Z1-10:vfnmsub213ps_mx_hi", "vfnmsub213ps (%rbx), %xmm17, %xmm16", "62e27500ae03", "refuses"),
    ("Z1-10:vfnmsub213ps_my", "{evex} vfnmsub213ps (%rbx), %ymm1, %ymm0", "62f27528ae03", "refuses"),
    ("Z1-10:vfnmsub213ps_my_hi", "vfnmsub213ps (%rbx), %ymm17, %ymm16", "62e27520ae03", "refuses"),
    ("Z1-10:vfnmsub213ps_mz", "vfnmsub213ps (%rbx), %zmm1, %zmm0", "62f27548ae03", "refuses"),
    ("Z1-10:vfnmsub213ps_mz_hi", "vfnmsub213ps (%rbx), %zmm17, %zmm16", "62e27540ae03", "refuses"),
    ("Z1-10:vfnmsub231pd_rx", "{evex} vfnmsub231pd %xmm2, %xmm1, %xmm0", "62f2f508bec2", "refuses"),
    ("Z1-10:vfnmsub231pd_rx_hi", "vfnmsub231pd %xmm18, %xmm17, %xmm16", "62a2f500bec2", "refuses"),
    ("Z1-10:vfnmsub231pd_ry", "{evex} vfnmsub231pd %ymm2, %ymm1, %ymm0", "62f2f528bec2", "refuses"),
    ("Z1-10:vfnmsub231pd_ry_hi", "vfnmsub231pd %ymm18, %ymm17, %ymm16", "62a2f520bec2", "refuses"),
    ("Z1-10:vfnmsub231pd_rz", "vfnmsub231pd %zmm2, %zmm1, %zmm0", "62f2f548bec2", "refuses"),
    ("Z1-10:vfnmsub231pd_rz_hi", "vfnmsub231pd %zmm18, %zmm17, %zmm16", "62a2f540bec2", "refuses"),
    ("Z1-10:vfnmsub231pd_mx", "{evex} vfnmsub231pd (%rbx), %xmm1, %xmm0", "62f2f508be03", "refuses"),
    ("Z1-10:vfnmsub231pd_mx_hi", "vfnmsub231pd (%rbx), %xmm17, %xmm16", "62e2f500be03", "refuses"),
    ("Z1-10:vfnmsub231pd_my", "{evex} vfnmsub231pd (%rbx), %ymm1, %ymm0", "62f2f528be03", "refuses"),
    ("Z1-10:vfnmsub231pd_my_hi", "vfnmsub231pd (%rbx), %ymm17, %ymm16", "62e2f520be03", "refuses"),
    ("Z1-10:vfnmsub231pd_mz", "vfnmsub231pd (%rbx), %zmm1, %zmm0", "62f2f548be03", "refuses"),
    ("Z1-10:vfnmsub231pd_mz_hi", "vfnmsub231pd (%rbx), %zmm17, %zmm16", "62e2f540be03", "refuses"),
    ("Z1-10:vfnmsub231ps_rx", "{evex} vfnmsub231ps %xmm2, %xmm1, %xmm0", "62f27508bec2", "refuses"),
    ("Z1-10:vfnmsub231ps_rx_hi", "vfnmsub231ps %xmm18, %xmm17, %xmm16", "62a27500bec2", "refuses"),
    ("Z1-10:vfnmsub231ps_ry", "{evex} vfnmsub231ps %ymm2, %ymm1, %ymm0", "62f27528bec2", "refuses"),
    ("Z1-10:vfnmsub231ps_ry_hi", "vfnmsub231ps %ymm18, %ymm17, %ymm16", "62a27520bec2", "refuses"),
    ("Z1-10:vfnmsub231ps_rz", "vfnmsub231ps %zmm2, %zmm1, %zmm0", "62f27548bec2", "refuses"),
    ("Z1-10:vfnmsub231ps_rz_hi", "vfnmsub231ps %zmm18, %zmm17, %zmm16", "62a27540bec2", "refuses"),
    ("Z1-10:vfnmsub231ps_mx", "{evex} vfnmsub231ps (%rbx), %xmm1, %xmm0", "62f27508be03", "refuses"),
    ("Z1-10:vfnmsub231ps_mx_hi", "vfnmsub231ps (%rbx), %xmm17, %xmm16", "62e27500be03", "refuses"),
    ("Z1-10:vfnmsub231ps_my", "{evex} vfnmsub231ps (%rbx), %ymm1, %ymm0", "62f27528be03", "refuses"),
    ("Z1-10:vfnmsub231ps_my_hi", "vfnmsub231ps (%rbx), %ymm17, %ymm16", "62e27520be03", "refuses"),
    ("Z1-10:vfnmsub231ps_mz", "vfnmsub231ps (%rbx), %zmm1, %zmm0", "62f27548be03", "refuses"),
    ("Z1-10:vfnmsub231ps_mz_hi", "vfnmsub231ps (%rbx), %zmm17, %zmm16", "62e27540be03", "refuses"),
    # ⭐ Z3-C4 (D522 P1): the EVEX.128 spellings of seven VEX.128-only moves (and their twins' other kinds),
    # each at a register 0-15 with `{evex}` and at 16-31; x86isa implements no EVEX encoding (D481 §1).
    ("Z3-C4:vmovd_xr", "{evex} vmovd %eax, %xmm0", "62f17d086ec0", "refuses"),
    ("Z3-C4:vmovd_xr_hi", "vmovd %eax, %xmm16", "62e17d086ec0", "refuses"),
    ("Z3-C4:vmovd_rx", "{evex} vmovd %xmm0, %eax", "62f17d087ec0", "refuses"),
    ("Z3-C4:vmovd_rx_hi", "vmovd %xmm16, %eax", "62e17d087ec0", "refuses"),
    ("Z3-C4:vmovd_xm", "{evex} vmovd (%rbx), %xmm0", "62f17d086e03", "refuses"),
    ("Z3-C4:vmovd_xm_hi", "vmovd (%rbx), %xmm16", "62e17d086e03", "refuses"),
    ("Z3-C4:vmovd_mx", "{evex} vmovd %xmm0, (%rbx)", "62f17d087e03", "refuses"),
    ("Z3-C4:vmovd_mx_hi", "vmovd %xmm16, (%rbx)", "62e17d087e03", "refuses"),
    ("Z3-C4:vmovq_xr", "{evex} vmovq %rax, %xmm0", "62f1fd086ec0", "refuses"),
    ("Z3-C4:vmovq_xr_hi", "vmovq %rax, %xmm16", "62e1fd086ec0", "refuses"),
    ("Z3-C4:vmovq_rx", "{evex} vmovq %xmm0, %rax", "62f1fd087ec0", "refuses"),
    ("Z3-C4:vmovq_rx_hi", "vmovq %xmm16, %rax", "62e1fd087ec0", "refuses"),
    ("Z3-C4:vmovq_xm", "{evex} vmovq (%rbx), %xmm0", "62f1fe087e03", "refuses"),
    ("Z3-C4:vmovq_xm_hi", "vmovq (%rbx), %xmm16", "62e1fe087e03", "refuses"),
    ("Z3-C4:vmovq_mx", "{evex} vmovq %xmm0, (%rbx)", "62f1fd08d603", "refuses"),
    ("Z3-C4:vmovq_mx_hi", "vmovq %xmm16, (%rbx)", "62e1fd08d603", "refuses"),
    # ⭐ D522 §11: GNU's encodings of the two memory forms (66 0F W1 6E load, 66 0F W1 7E store), the ones the corpus
    # runs; each derived from the clang row above by mk_evexc4_rows.gnu_bytes and written by `.byte` (clang has no text
    # for them).
    ("Z3-C4:vmovq_xm_g", ".byte 0x62,0xf1,0xfd,0x08,0x6e,0x03", "62f1fd086e03", "refuses"),
    ("Z3-C4:vmovq_xm_g_hi", ".byte 0x62,0xe1,0xfd,0x08,0x6e,0x03", "62e1fd086e03", "refuses"),
    ("Z3-C4:vmovq_mx_g", ".byte 0x62,0xf1,0xfd,0x08,0x7e,0x03", "62f1fd087e03", "refuses"),
    ("Z3-C4:vmovq_mx_g_hi", ".byte 0x62,0xe1,0xfd,0x08,0x7e,0x03", "62e1fd087e03", "refuses"),
    ("Z3-C4:vmovlps_xxm", "{evex} vmovlps (%rbx), %xmm1, %xmm0", "62f174081203", "refuses"),
    ("Z3-C4:vmovlps_xxm_hi", "vmovlps (%rbx), %xmm17, %xmm16", "62e174001203", "refuses"),
    ("Z3-C4:vmovlps_mx", "{evex} vmovlps %xmm0, (%rbx)", "62f17c081303", "refuses"),
    ("Z3-C4:vmovlps_mx_hi", "vmovlps %xmm16, (%rbx)", "62e17c081303", "refuses"),
    ("Z3-C4:vmovhps_xxm", "{evex} vmovhps (%rbx), %xmm1, %xmm0", "62f174081603", "refuses"),
    ("Z3-C4:vmovhps_xxm_hi", "vmovhps (%rbx), %xmm17, %xmm16", "62e174001603", "refuses"),
    ("Z3-C4:vmovhps_mx", "{evex} vmovhps %xmm0, (%rbx)", "62f17c081703", "refuses"),
    ("Z3-C4:vmovhps_mx_hi", "vmovhps %xmm16, (%rbx)", "62e17c081703", "refuses"),
    ("Z3-C4:vmovlpd_xxm", "{evex} vmovlpd (%rbx), %xmm1, %xmm0", "62f1f5081203", "refuses"),
    ("Z3-C4:vmovlpd_xxm_hi", "vmovlpd (%rbx), %xmm17, %xmm16", "62e1f5001203", "refuses"),
    ("Z3-C4:vmovlpd_mx", "{evex} vmovlpd %xmm0, (%rbx)", "62f1fd081303", "refuses"),
    ("Z3-C4:vmovlpd_mx_hi", "vmovlpd %xmm16, (%rbx)", "62e1fd081303", "refuses"),
    ("Z3-C4:vmovhpd_xxm", "{evex} vmovhpd (%rbx), %xmm1, %xmm0", "62f1f5081603", "refuses"),
    ("Z3-C4:vmovhpd_xxm_hi", "vmovhpd (%rbx), %xmm17, %xmm16", "62e1f5001603", "refuses"),
    ("Z3-C4:vmovhpd_mx", "{evex} vmovhpd %xmm0, (%rbx)", "62f1fd081703", "refuses"),
    ("Z3-C4:vmovhpd_mx_hi", "vmovhpd %xmm16, (%rbx)", "62e1fd081703", "refuses"),
    ("Z3-C4:vpextrb_rxi", "{evex} vpextrb $1, %xmm0, %eax", "62f37d0814c001", "refuses"),
    ("Z3-C4:vpextrb_rxi_hi", "vpextrb $1, %xmm16, %eax", "62e37d0814c001", "refuses"),
    ("Z3-C4:vpextrb_mxi", "{evex} vpextrb $1, %xmm0, (%rbx)", "62f37d08140301", "refuses"),
    ("Z3-C4:vpextrb_mxi_hi", "vpextrb $1, %xmm16, (%rbx)", "62e37d08140301", "refuses"),
    ("Z3-C4:vpextrw_rxi", "{evex} vpextrw $1, %xmm0, %eax", "62f17d08c5c001", "refuses"),
    ("Z3-C4:vpextrw_rxi_hi", "vpextrw $1, %xmm16, %eax", "62b17d08c5c001", "refuses"),
    ("Z3-C4:vpextrw_mxi", "{evex} vpextrw $1, %xmm0, (%rbx)", "62f37d08150301", "refuses"),
    ("Z3-C4:vpextrw_mxi_hi", "vpextrw $1, %xmm16, (%rbx)", "62e37d08150301", "refuses"),
    ("Z3-C4:vpextrd_rxi", "{evex} vpextrd $1, %xmm0, %eax", "62f37d0816c001", "refuses"),
    ("Z3-C4:vpextrd_rxi_hi", "vpextrd $1, %xmm16, %eax", "62e37d0816c001", "refuses"),
    ("Z3-C4:vpextrd_mxi", "{evex} vpextrd $1, %xmm0, (%rbx)", "62f37d08160301", "refuses"),
    ("Z3-C4:vpextrd_mxi_hi", "vpextrd $1, %xmm16, (%rbx)", "62e37d08160301", "refuses"),
    ("Z3-C4:vpextrq_rxi", "{evex} vpextrq $1, %xmm0, %rax", "62f3fd0816c001", "refuses"),
    ("Z3-C4:vpextrq_rxi_hi", "vpextrq $1, %xmm16, %rax", "62e3fd0816c001", "refuses"),
    ("Z3-C4:vpextrq_mxi", "{evex} vpextrq $1, %xmm0, (%rbx)", "62f3fd08160301", "refuses"),
    ("Z3-C4:vpextrq_mxi_hi", "vpextrq $1, %xmm16, (%rbx)", "62e3fd08160301", "refuses"),
    ("Z3-C4:vextractps_rxi", "{evex} vextractps $1, %xmm0, %eax", "62f37d0817c001", "refuses"),
    ("Z3-C4:vextractps_rxi_hi", "vextractps $1, %xmm16, %eax", "62e37d0817c001", "refuses"),
    ("Z3-C4:vextractps_mxi", "{evex} vextractps $1, %xmm0, (%rbx)", "62f37d08170301", "refuses"),
    ("Z3-C4:vextractps_mxi_hi", "vextractps $1, %xmm16, (%rbx)", "62e37d08170301", "refuses"),
    ("Z3-C4:vpinsrb_xxri", "{evex} vpinsrb $1, %eax, %xmm1, %xmm0", "62f3750820c001", "refuses"),
    ("Z3-C4:vpinsrb_xxri_hi", "vpinsrb $1, %eax, %xmm17, %xmm16", "62e3750020c001", "refuses"),
    ("Z3-C4:vpinsrb_xxmi", "{evex} vpinsrb $1, (%rbx), %xmm1, %xmm0", "62f37508200301", "refuses"),
    ("Z3-C4:vpinsrb_xxmi_hi", "vpinsrb $1, (%rbx), %xmm17, %xmm16", "62e37500200301", "refuses"),
    ("Z3-C4:vpinsrw_xxri", "{evex} vpinsrw $1, %eax, %xmm1, %xmm0", "62f17508c4c001", "refuses"),
    ("Z3-C4:vpinsrw_xxri_hi", "vpinsrw $1, %eax, %xmm17, %xmm16", "62e17500c4c001", "refuses"),
    ("Z3-C4:vpinsrw_xxmi", "{evex} vpinsrw $1, (%rbx), %xmm1, %xmm0", "62f17508c40301", "refuses"),
    ("Z3-C4:vpinsrw_xxmi_hi", "vpinsrw $1, (%rbx), %xmm17, %xmm16", "62e17500c40301", "refuses"),
    ("Z3-C4:vpinsrd_xxri", "{evex} vpinsrd $1, %eax, %xmm1, %xmm0", "62f3750822c001", "refuses"),
    ("Z3-C4:vpinsrd_xxri_hi", "vpinsrd $1, %eax, %xmm17, %xmm16", "62e3750022c001", "refuses"),
    ("Z3-C4:vpinsrd_xxmi", "{evex} vpinsrd $1, (%rbx), %xmm1, %xmm0", "62f37508220301", "refuses"),
    ("Z3-C4:vpinsrd_xxmi_hi", "vpinsrd $1, (%rbx), %xmm17, %xmm16", "62e37500220301", "refuses"),
    ("Z3-C4:vpinsrq_xxri", "{evex} vpinsrq $1, %rax, %xmm1, %xmm0", "62f3f50822c001", "refuses"),
    ("Z3-C4:vpinsrq_xxri_hi", "vpinsrq $1, %rax, %xmm17, %xmm16", "62e3f50022c001", "refuses"),
    ("Z3-C4:vpinsrq_xxmi", "{evex} vpinsrq $1, (%rbx), %xmm1, %xmm0", "62f3f508220301", "refuses"),
    ("Z3-C4:vpinsrq_xxmi_hi", "vpinsrq $1, (%rbx), %xmm17, %xmm16", "62e3f500220301", "refuses"),
    # ⭐ Z3-C3 (D525 P1): the 128- and 256-bit block moves and the block shuffles, every (arm, spelling, length, shape)
    # cell at registers 0-15 and at 16-31 (each mnemonic is EVEX-only, so no `{evex}` is needed); x86isa implements no
    # EVEX encoding (D481 §1).
    ("Z3-C3:vinsertf32x4_y_r", "vinsertf32x4 $1, %xmm2, %ymm1, %ymm0", "62f3752818c201", "refuses"),
    ("Z3-C3:vinsertf32x4_y_m", "vinsertf32x4 $1, (%rbx), %ymm1, %ymm0", "62f37528180301", "refuses"),
    ("Z3-C3:vextractf32x4_y_r", "vextractf32x4 $1, %ymm1, %xmm0", "62f37d2819c801", "refuses"),
    ("Z3-C3:vextractf32x4_y_m", "vextractf32x4 $1, %ymm1, (%rbx)", "62f37d28190b01", "refuses"),
    ("Z3-C3:vbroadcastf32x4_y_m", "vbroadcastf32x4 (%rbx), %ymm0", "62f27d281a03", "refuses"),
    ("Z3-C3:vinsertf32x4_y_r_hi", "vinsertf32x4 $1, %xmm18, %ymm17, %ymm16", "62a3752018c201", "refuses"),
    ("Z3-C3:vinsertf32x4_y_m_hi", "vinsertf32x4 $1, (%rbx), %ymm17, %ymm16", "62e37520180301", "refuses"),
    ("Z3-C3:vextractf32x4_y_r_hi", "vextractf32x4 $1, %ymm17, %xmm16", "62a37d2819c801", "refuses"),
    ("Z3-C3:vextractf32x4_y_m_hi", "vextractf32x4 $1, %ymm17, (%rbx)", "62e37d28190b01", "refuses"),
    ("Z3-C3:vbroadcastf32x4_y_m_hi", "vbroadcastf32x4 (%rbx), %ymm16", "62e27d281a03", "refuses"),
    ("Z3-C3:vinsertf32x4_z_r", "vinsertf32x4 $1, %xmm2, %zmm1, %zmm0", "62f3754818c201", "refuses"),
    ("Z3-C3:vinsertf32x4_z_m", "vinsertf32x4 $1, (%rbx), %zmm1, %zmm0", "62f37548180301", "refuses"),
    ("Z3-C3:vextractf32x4_z_r", "vextractf32x4 $1, %zmm1, %xmm0", "62f37d4819c801", "refuses"),
    ("Z3-C3:vextractf32x4_z_m", "vextractf32x4 $1, %zmm1, (%rbx)", "62f37d48190b01", "refuses"),
    ("Z3-C3:vbroadcastf32x4_z_m", "vbroadcastf32x4 (%rbx), %zmm0", "62f27d481a03", "refuses"),
    ("Z3-C3:vinsertf32x4_z_r_hi", "vinsertf32x4 $1, %xmm18, %zmm17, %zmm16", "62a3754018c201", "refuses"),
    ("Z3-C3:vinsertf32x4_z_m_hi", "vinsertf32x4 $1, (%rbx), %zmm17, %zmm16", "62e37540180301", "refuses"),
    ("Z3-C3:vextractf32x4_z_r_hi", "vextractf32x4 $1, %zmm17, %xmm16", "62a37d4819c801", "refuses"),
    ("Z3-C3:vextractf32x4_z_m_hi", "vextractf32x4 $1, %zmm17, (%rbx)", "62e37d48190b01", "refuses"),
    ("Z3-C3:vbroadcastf32x4_z_m_hi", "vbroadcastf32x4 (%rbx), %zmm16", "62e27d481a03", "refuses"),
    ("Z3-C3:vinserti64x2_y_r", "vinserti64x2 $1, %xmm2, %ymm1, %ymm0", "62f3f52838c201", "refuses"),
    ("Z3-C3:vinserti64x2_y_m", "vinserti64x2 $1, (%rbx), %ymm1, %ymm0", "62f3f528380301", "refuses"),
    ("Z3-C3:vextracti64x2_y_r", "vextracti64x2 $1, %ymm1, %xmm0", "62f3fd2839c801", "refuses"),
    ("Z3-C3:vextracti64x2_y_m", "vextracti64x2 $1, %ymm1, (%rbx)", "62f3fd28390b01", "refuses"),
    ("Z3-C3:vbroadcasti64x2_y_m", "vbroadcasti64x2 (%rbx), %ymm0", "62f2fd285a03", "refuses"),
    ("Z3-C3:vinserti64x2_y_r_hi", "vinserti64x2 $1, %xmm18, %ymm17, %ymm16", "62a3f52038c201", "refuses"),
    ("Z3-C3:vinserti64x2_y_m_hi", "vinserti64x2 $1, (%rbx), %ymm17, %ymm16", "62e3f520380301", "refuses"),
    ("Z3-C3:vextracti64x2_y_r_hi", "vextracti64x2 $1, %ymm17, %xmm16", "62a3fd2839c801", "refuses"),
    ("Z3-C3:vextracti64x2_y_m_hi", "vextracti64x2 $1, %ymm17, (%rbx)", "62e3fd28390b01", "refuses"),
    ("Z3-C3:vbroadcasti64x2_y_m_hi", "vbroadcasti64x2 (%rbx), %ymm16", "62e2fd285a03", "refuses"),
    ("Z3-C3:vinserti64x2_z_r", "vinserti64x2 $1, %xmm2, %zmm1, %zmm0", "62f3f54838c201", "refuses"),
    ("Z3-C3:vinserti64x2_z_m", "vinserti64x2 $1, (%rbx), %zmm1, %zmm0", "62f3f548380301", "refuses"),
    ("Z3-C3:vextracti64x2_z_r", "vextracti64x2 $1, %zmm1, %xmm0", "62f3fd4839c801", "refuses"),
    ("Z3-C3:vextracti64x2_z_m", "vextracti64x2 $1, %zmm1, (%rbx)", "62f3fd48390b01", "refuses"),
    ("Z3-C3:vbroadcasti64x2_z_m", "vbroadcasti64x2 (%rbx), %zmm0", "62f2fd485a03", "refuses"),
    ("Z3-C3:vinserti64x2_z_r_hi", "vinserti64x2 $1, %xmm18, %zmm17, %zmm16", "62a3f54038c201", "refuses"),
    ("Z3-C3:vinserti64x2_z_m_hi", "vinserti64x2 $1, (%rbx), %zmm17, %zmm16", "62e3f540380301", "refuses"),
    ("Z3-C3:vextracti64x2_z_r_hi", "vextracti64x2 $1, %zmm17, %xmm16", "62a3fd4839c801", "refuses"),
    ("Z3-C3:vextracti64x2_z_m_hi", "vextracti64x2 $1, %zmm17, (%rbx)", "62e3fd48390b01", "refuses"),
    ("Z3-C3:vbroadcasti64x2_z_m_hi", "vbroadcasti64x2 (%rbx), %zmm16", "62e2fd485a03", "refuses"),
    ("Z3-C3:vinsertf64x2_y_r", "vinsertf64x2 $1, %xmm2, %ymm1, %ymm0", "62f3f52818c201", "refuses"),
    ("Z3-C3:vinsertf64x2_y_m", "vinsertf64x2 $1, (%rbx), %ymm1, %ymm0", "62f3f528180301", "refuses"),
    ("Z3-C3:vextractf64x2_y_r", "vextractf64x2 $1, %ymm1, %xmm0", "62f3fd2819c801", "refuses"),
    ("Z3-C3:vextractf64x2_y_m", "vextractf64x2 $1, %ymm1, (%rbx)", "62f3fd28190b01", "refuses"),
    ("Z3-C3:vbroadcastf64x2_y_m", "vbroadcastf64x2 (%rbx), %ymm0", "62f2fd281a03", "refuses"),
    ("Z3-C3:vinsertf64x2_y_r_hi", "vinsertf64x2 $1, %xmm18, %ymm17, %ymm16", "62a3f52018c201", "refuses"),
    ("Z3-C3:vinsertf64x2_y_m_hi", "vinsertf64x2 $1, (%rbx), %ymm17, %ymm16", "62e3f520180301", "refuses"),
    ("Z3-C3:vextractf64x2_y_r_hi", "vextractf64x2 $1, %ymm17, %xmm16", "62a3fd2819c801", "refuses"),
    ("Z3-C3:vextractf64x2_y_m_hi", "vextractf64x2 $1, %ymm17, (%rbx)", "62e3fd28190b01", "refuses"),
    ("Z3-C3:vbroadcastf64x2_y_m_hi", "vbroadcastf64x2 (%rbx), %ymm16", "62e2fd281a03", "refuses"),
    ("Z3-C3:vinsertf64x2_z_r", "vinsertf64x2 $1, %xmm2, %zmm1, %zmm0", "62f3f54818c201", "refuses"),
    ("Z3-C3:vinsertf64x2_z_m", "vinsertf64x2 $1, (%rbx), %zmm1, %zmm0", "62f3f548180301", "refuses"),
    ("Z3-C3:vextractf64x2_z_r", "vextractf64x2 $1, %zmm1, %xmm0", "62f3fd4819c801", "refuses"),
    ("Z3-C3:vextractf64x2_z_m", "vextractf64x2 $1, %zmm1, (%rbx)", "62f3fd48190b01", "refuses"),
    ("Z3-C3:vbroadcastf64x2_z_m", "vbroadcastf64x2 (%rbx), %zmm0", "62f2fd481a03", "refuses"),
    ("Z3-C3:vinsertf64x2_z_r_hi", "vinsertf64x2 $1, %xmm18, %zmm17, %zmm16", "62a3f54018c201", "refuses"),
    ("Z3-C3:vinsertf64x2_z_m_hi", "vinsertf64x2 $1, (%rbx), %zmm17, %zmm16", "62e3f540180301", "refuses"),
    ("Z3-C3:vextractf64x2_z_r_hi", "vextractf64x2 $1, %zmm17, %xmm16", "62a3fd4819c801", "refuses"),
    ("Z3-C3:vextractf64x2_z_m_hi", "vextractf64x2 $1, %zmm17, (%rbx)", "62e3fd48190b01", "refuses"),
    ("Z3-C3:vbroadcastf64x2_z_m_hi", "vbroadcastf64x2 (%rbx), %zmm16", "62e2fd481a03", "refuses"),
    ("Z3-C3:vinserti32x8_z_r", "vinserti32x8 $1, %ymm2, %zmm1, %zmm0", "62f375483ac201", "refuses"),
    ("Z3-C3:vinserti32x8_z_m", "vinserti32x8 $1, (%rbx), %zmm1, %zmm0", "62f375483a0301", "refuses"),
    ("Z3-C3:vextracti32x8_z_r", "vextracti32x8 $1, %zmm1, %ymm0", "62f37d483bc801", "refuses"),
    ("Z3-C3:vextracti32x8_z_m", "vextracti32x8 $1, %zmm1, (%rbx)", "62f37d483b0b01", "refuses"),
    ("Z3-C3:vbroadcasti32x8_z_m", "vbroadcasti32x8 (%rbx), %zmm0", "62f27d485b03", "refuses"),
    ("Z3-C3:vinserti32x8_z_r_hi", "vinserti32x8 $1, %ymm18, %zmm17, %zmm16", "62a375403ac201", "refuses"),
    ("Z3-C3:vinserti32x8_z_m_hi", "vinserti32x8 $1, (%rbx), %zmm17, %zmm16", "62e375403a0301", "refuses"),
    ("Z3-C3:vextracti32x8_z_r_hi", "vextracti32x8 $1, %zmm17, %ymm16", "62a37d483bc801", "refuses"),
    ("Z3-C3:vextracti32x8_z_m_hi", "vextracti32x8 $1, %zmm17, (%rbx)", "62e37d483b0b01", "refuses"),
    ("Z3-C3:vbroadcasti32x8_z_m_hi", "vbroadcasti32x8 (%rbx), %zmm16", "62e27d485b03", "refuses"),
    ("Z3-C3:vinsertf32x8_z_r", "vinsertf32x8 $1, %ymm2, %zmm1, %zmm0", "62f375481ac201", "refuses"),
    ("Z3-C3:vinsertf32x8_z_m", "vinsertf32x8 $1, (%rbx), %zmm1, %zmm0", "62f375481a0301", "refuses"),
    ("Z3-C3:vextractf32x8_z_r", "vextractf32x8 $1, %zmm1, %ymm0", "62f37d481bc801", "refuses"),
    ("Z3-C3:vextractf32x8_z_m", "vextractf32x8 $1, %zmm1, (%rbx)", "62f37d481b0b01", "refuses"),
    ("Z3-C3:vbroadcastf32x8_z_m", "vbroadcastf32x8 (%rbx), %zmm0", "62f27d481b03", "refuses"),
    ("Z3-C3:vinsertf32x8_z_r_hi", "vinsertf32x8 $1, %ymm18, %zmm17, %zmm16", "62a375401ac201", "refuses"),
    ("Z3-C3:vinsertf32x8_z_m_hi", "vinsertf32x8 $1, (%rbx), %zmm17, %zmm16", "62e375401a0301", "refuses"),
    ("Z3-C3:vextractf32x8_z_r_hi", "vextractf32x8 $1, %zmm17, %ymm16", "62a37d481bc801", "refuses"),
    ("Z3-C3:vextractf32x8_z_m_hi", "vextractf32x8 $1, %zmm17, (%rbx)", "62e37d481b0b01", "refuses"),
    ("Z3-C3:vbroadcastf32x8_z_m_hi", "vbroadcastf32x8 (%rbx), %zmm16", "62e27d481b03", "refuses"),
    ("Z3-C3:vinserti64x4_z_r", "vinserti64x4 $1, %ymm2, %zmm1, %zmm0", "62f3f5483ac201", "refuses"),
    ("Z3-C3:vinserti64x4_z_m", "vinserti64x4 $1, (%rbx), %zmm1, %zmm0", "62f3f5483a0301", "refuses"),
    ("Z3-C3:vextracti64x4_z_r", "vextracti64x4 $1, %zmm1, %ymm0", "62f3fd483bc801", "refuses"),
    ("Z3-C3:vextracti64x4_z_m", "vextracti64x4 $1, %zmm1, (%rbx)", "62f3fd483b0b01", "refuses"),
    ("Z3-C3:vbroadcasti64x4_z_m", "vbroadcasti64x4 (%rbx), %zmm0", "62f2fd485b03", "refuses"),
    ("Z3-C3:vinserti64x4_z_r_hi", "vinserti64x4 $1, %ymm18, %zmm17, %zmm16", "62a3f5403ac201", "refuses"),
    ("Z3-C3:vinserti64x4_z_m_hi", "vinserti64x4 $1, (%rbx), %zmm17, %zmm16", "62e3f5403a0301", "refuses"),
    ("Z3-C3:vextracti64x4_z_r_hi", "vextracti64x4 $1, %zmm17, %ymm16", "62a3fd483bc801", "refuses"),
    ("Z3-C3:vextracti64x4_z_m_hi", "vextracti64x4 $1, %zmm17, (%rbx)", "62e3fd483b0b01", "refuses"),
    ("Z3-C3:vbroadcasti64x4_z_m_hi", "vbroadcasti64x4 (%rbx), %zmm16", "62e2fd485b03", "refuses"),
    ("Z3-C3:vinsertf64x4_z_r", "vinsertf64x4 $1, %ymm2, %zmm1, %zmm0", "62f3f5481ac201", "refuses"),
    ("Z3-C3:vinsertf64x4_z_m", "vinsertf64x4 $1, (%rbx), %zmm1, %zmm0", "62f3f5481a0301", "refuses"),
    ("Z3-C3:vextractf64x4_z_r", "vextractf64x4 $1, %zmm1, %ymm0", "62f3fd481bc801", "refuses"),
    ("Z3-C3:vextractf64x4_z_m", "vextractf64x4 $1, %zmm1, (%rbx)", "62f3fd481b0b01", "refuses"),
    ("Z3-C3:vbroadcastf64x4_z_m", "vbroadcastf64x4 (%rbx), %zmm0", "62f2fd481b03", "refuses"),
    ("Z3-C3:vinsertf64x4_z_r_hi", "vinsertf64x4 $1, %ymm18, %zmm17, %zmm16", "62a3f5401ac201", "refuses"),
    ("Z3-C3:vinsertf64x4_z_m_hi", "vinsertf64x4 $1, (%rbx), %zmm17, %zmm16", "62e3f5401a0301", "refuses"),
    ("Z3-C3:vextractf64x4_z_r_hi", "vextractf64x4 $1, %zmm17, %ymm16", "62a3fd481bc801", "refuses"),
    ("Z3-C3:vextractf64x4_z_m_hi", "vextractf64x4 $1, %zmm17, (%rbx)", "62e3fd481b0b01", "refuses"),
    ("Z3-C3:vbroadcastf64x4_z_m_hi", "vbroadcastf64x4 (%rbx), %zmm16", "62e2fd481b03", "refuses"),
    ("Z3-C3:vshufi32x4_y_r", "vshufi32x4 $1, %ymm2, %ymm1, %ymm0", "62f3752843c201", "refuses"),
    ("Z3-C3:vshufi32x4_y_m", "vshufi32x4 $1, (%rbx), %ymm1, %ymm0", "62f37528430301", "refuses"),
    ("Z3-C3:vshufi32x4_y_r_hi", "vshufi32x4 $1, %ymm18, %ymm17, %ymm16", "62a3752043c201", "refuses"),
    ("Z3-C3:vshufi32x4_y_m_hi", "vshufi32x4 $1, (%rbx), %ymm17, %ymm16", "62e37520430301", "refuses"),
    ("Z3-C3:vshufi32x4_z_r", "vshufi32x4 $1, %zmm2, %zmm1, %zmm0", "62f3754843c201", "refuses"),
    ("Z3-C3:vshufi32x4_z_m", "vshufi32x4 $1, (%rbx), %zmm1, %zmm0", "62f37548430301", "refuses"),
    ("Z3-C3:vshufi32x4_z_r_hi", "vshufi32x4 $1, %zmm18, %zmm17, %zmm16", "62a3754043c201", "refuses"),
    ("Z3-C3:vshufi32x4_z_m_hi", "vshufi32x4 $1, (%rbx), %zmm17, %zmm16", "62e37540430301", "refuses"),
    ("Z3-C3:vshuff32x4_y_r", "vshuff32x4 $1, %ymm2, %ymm1, %ymm0", "62f3752823c201", "refuses"),
    ("Z3-C3:vshuff32x4_y_m", "vshuff32x4 $1, (%rbx), %ymm1, %ymm0", "62f37528230301", "refuses"),
    ("Z3-C3:vshuff32x4_y_r_hi", "vshuff32x4 $1, %ymm18, %ymm17, %ymm16", "62a3752023c201", "refuses"),
    ("Z3-C3:vshuff32x4_y_m_hi", "vshuff32x4 $1, (%rbx), %ymm17, %ymm16", "62e37520230301", "refuses"),
    ("Z3-C3:vshuff32x4_z_r", "vshuff32x4 $1, %zmm2, %zmm1, %zmm0", "62f3754823c201", "refuses"),
    ("Z3-C3:vshuff32x4_z_m", "vshuff32x4 $1, (%rbx), %zmm1, %zmm0", "62f37548230301", "refuses"),
    ("Z3-C3:vshuff32x4_z_r_hi", "vshuff32x4 $1, %zmm18, %zmm17, %zmm16", "62a3754023c201", "refuses"),
    ("Z3-C3:vshuff32x4_z_m_hi", "vshuff32x4 $1, (%rbx), %zmm17, %zmm16", "62e37540230301", "refuses"),
    ("Z3-C3:vshufi64x2_y_r", "vshufi64x2 $1, %ymm2, %ymm1, %ymm0", "62f3f52843c201", "refuses"),
    ("Z3-C3:vshufi64x2_y_m", "vshufi64x2 $1, (%rbx), %ymm1, %ymm0", "62f3f528430301", "refuses"),
    ("Z3-C3:vshufi64x2_y_r_hi", "vshufi64x2 $1, %ymm18, %ymm17, %ymm16", "62a3f52043c201", "refuses"),
    ("Z3-C3:vshufi64x2_y_m_hi", "vshufi64x2 $1, (%rbx), %ymm17, %ymm16", "62e3f520430301", "refuses"),
    ("Z3-C3:vshufi64x2_z_r", "vshufi64x2 $1, %zmm2, %zmm1, %zmm0", "62f3f54843c201", "refuses"),
    ("Z3-C3:vshufi64x2_z_m", "vshufi64x2 $1, (%rbx), %zmm1, %zmm0", "62f3f548430301", "refuses"),
    ("Z3-C3:vshufi64x2_z_r_hi", "vshufi64x2 $1, %zmm18, %zmm17, %zmm16", "62a3f54043c201", "refuses"),
    ("Z3-C3:vshufi64x2_z_m_hi", "vshufi64x2 $1, (%rbx), %zmm17, %zmm16", "62e3f540430301", "refuses"),
    ("Z3-C3:vshuff64x2_y_r", "vshuff64x2 $1, %ymm2, %ymm1, %ymm0", "62f3f52823c201", "refuses"),
    ("Z3-C3:vshuff64x2_y_m", "vshuff64x2 $1, (%rbx), %ymm1, %ymm0", "62f3f528230301", "refuses"),
    ("Z3-C3:vshuff64x2_y_r_hi", "vshuff64x2 $1, %ymm18, %ymm17, %ymm16", "62a3f52023c201", "refuses"),
    ("Z3-C3:vshuff64x2_y_m_hi", "vshuff64x2 $1, (%rbx), %ymm17, %ymm16", "62e3f520230301", "refuses"),
    ("Z3-C3:vshuff64x2_z_r", "vshuff64x2 $1, %zmm2, %zmm1, %zmm0", "62f3f54823c201", "refuses"),
    ("Z3-C3:vshuff64x2_z_m", "vshuff64x2 $1, (%rbx), %zmm1, %zmm0", "62f3f548230301", "refuses"),
    ("Z3-C3:vshuff64x2_z_r_hi", "vshuff64x2 $1, %zmm18, %zmm17, %zmm16", "62a3f54023c201", "refuses"),
    ("Z3-C3:vshuff64x2_z_m_hi", "vshuff64x2 $1, (%rbx), %zmm17, %zmm16", "62e3f540230301", "refuses"),
    # ⭐ Z3-C1 (D526 P1): the VNNI dot products, every (kind, length, shape) cell at registers 0-15 (`{evex}` at
    # xmm/ymm, where AVX-VNNI's VEX encoding also exists) and at 16-31; x86isa implements no EVEX encoding (D481 §1).
    ("Z3-C1:vpdpwssd_x_r", "{evex} vpdpwssd %xmm2, %xmm1, %xmm0", "62f2750852c2", "refuses"),
    ("Z3-C1:vpdpwssd_x_m", "{evex} vpdpwssd (%rbx), %xmm1, %xmm0", "62f275085203", "refuses"),
    ("Z3-C1:vpdpwssd_x_r_hi", "vpdpwssd %xmm18, %xmm17, %xmm16", "62a2750052c2", "refuses"),
    ("Z3-C1:vpdpwssd_x_m_hi", "vpdpwssd (%rbx), %xmm17, %xmm16", "62e275005203", "refuses"),
    ("Z3-C1:vpdpwssd_y_r", "{evex} vpdpwssd %ymm2, %ymm1, %ymm0", "62f2752852c2", "refuses"),
    ("Z3-C1:vpdpwssd_y_m", "{evex} vpdpwssd (%rbx), %ymm1, %ymm0", "62f275285203", "refuses"),
    ("Z3-C1:vpdpwssd_y_r_hi", "vpdpwssd %ymm18, %ymm17, %ymm16", "62a2752052c2", "refuses"),
    ("Z3-C1:vpdpwssd_y_m_hi", "vpdpwssd (%rbx), %ymm17, %ymm16", "62e275205203", "refuses"),
    ("Z3-C1:vpdpwssd_z_r", "vpdpwssd %zmm2, %zmm1, %zmm0", "62f2754852c2", "refuses"),
    ("Z3-C1:vpdpwssd_z_m", "vpdpwssd (%rbx), %zmm1, %zmm0", "62f275485203", "refuses"),
    ("Z3-C1:vpdpwssd_z_r_hi", "vpdpwssd %zmm18, %zmm17, %zmm16", "62a2754052c2", "refuses"),
    ("Z3-C1:vpdpwssd_z_m_hi", "vpdpwssd (%rbx), %zmm17, %zmm16", "62e275405203", "refuses"),
    ("Z3-C1:vpdpbusd_x_r", "{evex} vpdpbusd %xmm2, %xmm1, %xmm0", "62f2750850c2", "refuses"),
    ("Z3-C1:vpdpbusd_x_m", "{evex} vpdpbusd (%rbx), %xmm1, %xmm0", "62f275085003", "refuses"),
    ("Z3-C1:vpdpbusd_x_r_hi", "vpdpbusd %xmm18, %xmm17, %xmm16", "62a2750050c2", "refuses"),
    ("Z3-C1:vpdpbusd_x_m_hi", "vpdpbusd (%rbx), %xmm17, %xmm16", "62e275005003", "refuses"),
    ("Z3-C1:vpdpbusd_y_r", "{evex} vpdpbusd %ymm2, %ymm1, %ymm0", "62f2752850c2", "refuses"),
    ("Z3-C1:vpdpbusd_y_m", "{evex} vpdpbusd (%rbx), %ymm1, %ymm0", "62f275285003", "refuses"),
    ("Z3-C1:vpdpbusd_y_r_hi", "vpdpbusd %ymm18, %ymm17, %ymm16", "62a2752050c2", "refuses"),
    ("Z3-C1:vpdpbusd_y_m_hi", "vpdpbusd (%rbx), %ymm17, %ymm16", "62e275205003", "refuses"),
    ("Z3-C1:vpdpbusd_z_r", "vpdpbusd %zmm2, %zmm1, %zmm0", "62f2754850c2", "refuses"),
    ("Z3-C1:vpdpbusd_z_m", "vpdpbusd (%rbx), %zmm1, %zmm0", "62f275485003", "refuses"),
    ("Z3-C1:vpdpbusd_z_r_hi", "vpdpbusd %zmm18, %zmm17, %zmm16", "62a2754050c2", "refuses"),
    ("Z3-C1:vpdpbusd_z_m_hi", "vpdpbusd (%rbx), %zmm17, %zmm16", "62e275405003", "refuses"),
    # ⭐ Z3-C2 (D527 P1): the full-width variable permutes, every (mnemonic, length, shape) cell at registers 0-15 and
    # 16-31 (each mnemonic is EVEX-only, so no `{evex}` is needed); x86isa implements no EVEX encoding (D481 §1).
    ("Z3-C2:vpermb_x_r", "vpermb %xmm2, %xmm1, %xmm0", "62f275088dc2", "refuses"),
    ("Z3-C2:vpermb_x_m", "vpermb (%rbx), %xmm1, %xmm0", "62f275088d03", "refuses"),
    ("Z3-C2:vpermb_x_r_hi", "vpermb %xmm18, %xmm17, %xmm16", "62a275008dc2", "refuses"),
    ("Z3-C2:vpermb_x_m_hi", "vpermb (%rbx), %xmm17, %xmm16", "62e275008d03", "refuses"),
    ("Z3-C2:vpermb_y_r", "vpermb %ymm2, %ymm1, %ymm0", "62f275288dc2", "refuses"),
    ("Z3-C2:vpermb_y_m", "vpermb (%rbx), %ymm1, %ymm0", "62f275288d03", "refuses"),
    ("Z3-C2:vpermb_y_r_hi", "vpermb %ymm18, %ymm17, %ymm16", "62a275208dc2", "refuses"),
    ("Z3-C2:vpermb_y_m_hi", "vpermb (%rbx), %ymm17, %ymm16", "62e275208d03", "refuses"),
    ("Z3-C2:vpermb_z_r", "vpermb %zmm2, %zmm1, %zmm0", "62f275488dc2", "refuses"),
    ("Z3-C2:vpermb_z_m", "vpermb (%rbx), %zmm1, %zmm0", "62f275488d03", "refuses"),
    ("Z3-C2:vpermb_z_r_hi", "vpermb %zmm18, %zmm17, %zmm16", "62a275408dc2", "refuses"),
    ("Z3-C2:vpermb_z_m_hi", "vpermb (%rbx), %zmm17, %zmm16", "62e275408d03", "refuses"),
    ("Z3-C2:vpermw_x_r", "vpermw %xmm2, %xmm1, %xmm0", "62f2f5088dc2", "refuses"),
    ("Z3-C2:vpermw_x_m", "vpermw (%rbx), %xmm1, %xmm0", "62f2f5088d03", "refuses"),
    ("Z3-C2:vpermw_x_r_hi", "vpermw %xmm18, %xmm17, %xmm16", "62a2f5008dc2", "refuses"),
    ("Z3-C2:vpermw_x_m_hi", "vpermw (%rbx), %xmm17, %xmm16", "62e2f5008d03", "refuses"),
    ("Z3-C2:vpermw_y_r", "vpermw %ymm2, %ymm1, %ymm0", "62f2f5288dc2", "refuses"),
    ("Z3-C2:vpermw_y_m", "vpermw (%rbx), %ymm1, %ymm0", "62f2f5288d03", "refuses"),
    ("Z3-C2:vpermw_y_r_hi", "vpermw %ymm18, %ymm17, %ymm16", "62a2f5208dc2", "refuses"),
    ("Z3-C2:vpermw_y_m_hi", "vpermw (%rbx), %ymm17, %ymm16", "62e2f5208d03", "refuses"),
    ("Z3-C2:vpermw_z_r", "vpermw %zmm2, %zmm1, %zmm0", "62f2f5488dc2", "refuses"),
    ("Z3-C2:vpermw_z_m", "vpermw (%rbx), %zmm1, %zmm0", "62f2f5488d03", "refuses"),
    ("Z3-C2:vpermw_z_r_hi", "vpermw %zmm18, %zmm17, %zmm16", "62a2f5408dc2", "refuses"),
    ("Z3-C2:vpermw_z_m_hi", "vpermw (%rbx), %zmm17, %zmm16", "62e2f5408d03", "refuses"),
    ("Z3-C2:vpermi2b_x_r", "vpermi2b %xmm2, %xmm1, %xmm0", "62f2750875c2", "refuses"),
    ("Z3-C2:vpermi2b_x_m", "vpermi2b (%rbx), %xmm1, %xmm0", "62f275087503", "refuses"),
    ("Z3-C2:vpermi2b_x_r_hi", "vpermi2b %xmm18, %xmm17, %xmm16", "62a2750075c2", "refuses"),
    ("Z3-C2:vpermi2b_x_m_hi", "vpermi2b (%rbx), %xmm17, %xmm16", "62e275007503", "refuses"),
    ("Z3-C2:vpermi2b_y_r", "vpermi2b %ymm2, %ymm1, %ymm0", "62f2752875c2", "refuses"),
    ("Z3-C2:vpermi2b_y_m", "vpermi2b (%rbx), %ymm1, %ymm0", "62f275287503", "refuses"),
    ("Z3-C2:vpermi2b_y_r_hi", "vpermi2b %ymm18, %ymm17, %ymm16", "62a2752075c2", "refuses"),
    ("Z3-C2:vpermi2b_y_m_hi", "vpermi2b (%rbx), %ymm17, %ymm16", "62e275207503", "refuses"),
    ("Z3-C2:vpermi2b_z_r", "vpermi2b %zmm2, %zmm1, %zmm0", "62f2754875c2", "refuses"),
    ("Z3-C2:vpermi2b_z_m", "vpermi2b (%rbx), %zmm1, %zmm0", "62f275487503", "refuses"),
    ("Z3-C2:vpermi2b_z_r_hi", "vpermi2b %zmm18, %zmm17, %zmm16", "62a2754075c2", "refuses"),
    ("Z3-C2:vpermi2b_z_m_hi", "vpermi2b (%rbx), %zmm17, %zmm16", "62e275407503", "refuses"),
    ("Z3-C2:vpermi2w_x_r", "vpermi2w %xmm2, %xmm1, %xmm0", "62f2f50875c2", "refuses"),
    ("Z3-C2:vpermi2w_x_m", "vpermi2w (%rbx), %xmm1, %xmm0", "62f2f5087503", "refuses"),
    ("Z3-C2:vpermi2w_x_r_hi", "vpermi2w %xmm18, %xmm17, %xmm16", "62a2f50075c2", "refuses"),
    ("Z3-C2:vpermi2w_x_m_hi", "vpermi2w (%rbx), %xmm17, %xmm16", "62e2f5007503", "refuses"),
    ("Z3-C2:vpermi2w_y_r", "vpermi2w %ymm2, %ymm1, %ymm0", "62f2f52875c2", "refuses"),
    ("Z3-C2:vpermi2w_y_m", "vpermi2w (%rbx), %ymm1, %ymm0", "62f2f5287503", "refuses"),
    ("Z3-C2:vpermi2w_y_r_hi", "vpermi2w %ymm18, %ymm17, %ymm16", "62a2f52075c2", "refuses"),
    ("Z3-C2:vpermi2w_y_m_hi", "vpermi2w (%rbx), %ymm17, %ymm16", "62e2f5207503", "refuses"),
    ("Z3-C2:vpermi2w_z_r", "vpermi2w %zmm2, %zmm1, %zmm0", "62f2f54875c2", "refuses"),
    ("Z3-C2:vpermi2w_z_m", "vpermi2w (%rbx), %zmm1, %zmm0", "62f2f5487503", "refuses"),
    ("Z3-C2:vpermi2w_z_r_hi", "vpermi2w %zmm18, %zmm17, %zmm16", "62a2f54075c2", "refuses"),
    ("Z3-C2:vpermi2w_z_m_hi", "vpermi2w (%rbx), %zmm17, %zmm16", "62e2f5407503", "refuses"),
    ("Z3-C2:vpermi2d_x_r", "vpermi2d %xmm2, %xmm1, %xmm0", "62f2750876c2", "refuses"),
    ("Z3-C2:vpermi2d_x_m", "vpermi2d (%rbx), %xmm1, %xmm0", "62f275087603", "refuses"),
    ("Z3-C2:vpermi2d_x_r_hi", "vpermi2d %xmm18, %xmm17, %xmm16", "62a2750076c2", "refuses"),
    ("Z3-C2:vpermi2d_x_m_hi", "vpermi2d (%rbx), %xmm17, %xmm16", "62e275007603", "refuses"),
    ("Z3-C2:vpermi2d_y_r", "vpermi2d %ymm2, %ymm1, %ymm0", "62f2752876c2", "refuses"),
    ("Z3-C2:vpermi2d_y_m", "vpermi2d (%rbx), %ymm1, %ymm0", "62f275287603", "refuses"),
    ("Z3-C2:vpermi2d_y_r_hi", "vpermi2d %ymm18, %ymm17, %ymm16", "62a2752076c2", "refuses"),
    ("Z3-C2:vpermi2d_y_m_hi", "vpermi2d (%rbx), %ymm17, %ymm16", "62e275207603", "refuses"),
    ("Z3-C2:vpermi2d_z_r", "vpermi2d %zmm2, %zmm1, %zmm0", "62f2754876c2", "refuses"),
    ("Z3-C2:vpermi2d_z_m", "vpermi2d (%rbx), %zmm1, %zmm0", "62f275487603", "refuses"),
    ("Z3-C2:vpermi2d_z_r_hi", "vpermi2d %zmm18, %zmm17, %zmm16", "62a2754076c2", "refuses"),
    ("Z3-C2:vpermi2d_z_m_hi", "vpermi2d (%rbx), %zmm17, %zmm16", "62e275407603", "refuses"),
    ("Z3-C2:vpermi2q_x_r", "vpermi2q %xmm2, %xmm1, %xmm0", "62f2f50876c2", "refuses"),
    ("Z3-C2:vpermi2q_x_m", "vpermi2q (%rbx), %xmm1, %xmm0", "62f2f5087603", "refuses"),
    ("Z3-C2:vpermi2q_x_r_hi", "vpermi2q %xmm18, %xmm17, %xmm16", "62a2f50076c2", "refuses"),
    ("Z3-C2:vpermi2q_x_m_hi", "vpermi2q (%rbx), %xmm17, %xmm16", "62e2f5007603", "refuses"),
    ("Z3-C2:vpermi2q_y_r", "vpermi2q %ymm2, %ymm1, %ymm0", "62f2f52876c2", "refuses"),
    ("Z3-C2:vpermi2q_y_m", "vpermi2q (%rbx), %ymm1, %ymm0", "62f2f5287603", "refuses"),
    ("Z3-C2:vpermi2q_y_r_hi", "vpermi2q %ymm18, %ymm17, %ymm16", "62a2f52076c2", "refuses"),
    ("Z3-C2:vpermi2q_y_m_hi", "vpermi2q (%rbx), %ymm17, %ymm16", "62e2f5207603", "refuses"),
    ("Z3-C2:vpermi2q_z_r", "vpermi2q %zmm2, %zmm1, %zmm0", "62f2f54876c2", "refuses"),
    ("Z3-C2:vpermi2q_z_m", "vpermi2q (%rbx), %zmm1, %zmm0", "62f2f5487603", "refuses"),
    ("Z3-C2:vpermi2q_z_r_hi", "vpermi2q %zmm18, %zmm17, %zmm16", "62a2f54076c2", "refuses"),
    ("Z3-C2:vpermi2q_z_m_hi", "vpermi2q (%rbx), %zmm17, %zmm16", "62e2f5407603", "refuses"),
    ("Z3-C2:vpermi2ps_x_r", "vpermi2ps %xmm2, %xmm1, %xmm0", "62f2750877c2", "refuses"),
    ("Z3-C2:vpermi2ps_x_m", "vpermi2ps (%rbx), %xmm1, %xmm0", "62f275087703", "refuses"),
    ("Z3-C2:vpermi2ps_x_r_hi", "vpermi2ps %xmm18, %xmm17, %xmm16", "62a2750077c2", "refuses"),
    ("Z3-C2:vpermi2ps_x_m_hi", "vpermi2ps (%rbx), %xmm17, %xmm16", "62e275007703", "refuses"),
    ("Z3-C2:vpermi2ps_y_r", "vpermi2ps %ymm2, %ymm1, %ymm0", "62f2752877c2", "refuses"),
    ("Z3-C2:vpermi2ps_y_m", "vpermi2ps (%rbx), %ymm1, %ymm0", "62f275287703", "refuses"),
    ("Z3-C2:vpermi2ps_y_r_hi", "vpermi2ps %ymm18, %ymm17, %ymm16", "62a2752077c2", "refuses"),
    ("Z3-C2:vpermi2ps_y_m_hi", "vpermi2ps (%rbx), %ymm17, %ymm16", "62e275207703", "refuses"),
    ("Z3-C2:vpermi2ps_z_r", "vpermi2ps %zmm2, %zmm1, %zmm0", "62f2754877c2", "refuses"),
    ("Z3-C2:vpermi2ps_z_m", "vpermi2ps (%rbx), %zmm1, %zmm0", "62f275487703", "refuses"),
    ("Z3-C2:vpermi2ps_z_r_hi", "vpermi2ps %zmm18, %zmm17, %zmm16", "62a2754077c2", "refuses"),
    ("Z3-C2:vpermi2ps_z_m_hi", "vpermi2ps (%rbx), %zmm17, %zmm16", "62e275407703", "refuses"),
    ("Z3-C2:vpermi2pd_x_r", "vpermi2pd %xmm2, %xmm1, %xmm0", "62f2f50877c2", "refuses"),
    ("Z3-C2:vpermi2pd_x_m", "vpermi2pd (%rbx), %xmm1, %xmm0", "62f2f5087703", "refuses"),
    ("Z3-C2:vpermi2pd_x_r_hi", "vpermi2pd %xmm18, %xmm17, %xmm16", "62a2f50077c2", "refuses"),
    ("Z3-C2:vpermi2pd_x_m_hi", "vpermi2pd (%rbx), %xmm17, %xmm16", "62e2f5007703", "refuses"),
    ("Z3-C2:vpermi2pd_y_r", "vpermi2pd %ymm2, %ymm1, %ymm0", "62f2f52877c2", "refuses"),
    ("Z3-C2:vpermi2pd_y_m", "vpermi2pd (%rbx), %ymm1, %ymm0", "62f2f5287703", "refuses"),
    ("Z3-C2:vpermi2pd_y_r_hi", "vpermi2pd %ymm18, %ymm17, %ymm16", "62a2f52077c2", "refuses"),
    ("Z3-C2:vpermi2pd_y_m_hi", "vpermi2pd (%rbx), %ymm17, %ymm16", "62e2f5207703", "refuses"),
    ("Z3-C2:vpermi2pd_z_r", "vpermi2pd %zmm2, %zmm1, %zmm0", "62f2f54877c2", "refuses"),
    ("Z3-C2:vpermi2pd_z_m", "vpermi2pd (%rbx), %zmm1, %zmm0", "62f2f5487703", "refuses"),
    ("Z3-C2:vpermi2pd_z_r_hi", "vpermi2pd %zmm18, %zmm17, %zmm16", "62a2f54077c2", "refuses"),
    ("Z3-C2:vpermi2pd_z_m_hi", "vpermi2pd (%rbx), %zmm17, %zmm16", "62e2f5407703", "refuses"),
    ("Z3-C2:vpermt2b_x_r", "vpermt2b %xmm2, %xmm1, %xmm0", "62f275087dc2", "refuses"),
    ("Z3-C2:vpermt2b_x_m", "vpermt2b (%rbx), %xmm1, %xmm0", "62f275087d03", "refuses"),
    ("Z3-C2:vpermt2b_x_r_hi", "vpermt2b %xmm18, %xmm17, %xmm16", "62a275007dc2", "refuses"),
    ("Z3-C2:vpermt2b_x_m_hi", "vpermt2b (%rbx), %xmm17, %xmm16", "62e275007d03", "refuses"),
    ("Z3-C2:vpermt2b_y_r", "vpermt2b %ymm2, %ymm1, %ymm0", "62f275287dc2", "refuses"),
    ("Z3-C2:vpermt2b_y_m", "vpermt2b (%rbx), %ymm1, %ymm0", "62f275287d03", "refuses"),
    ("Z3-C2:vpermt2b_y_r_hi", "vpermt2b %ymm18, %ymm17, %ymm16", "62a275207dc2", "refuses"),
    ("Z3-C2:vpermt2b_y_m_hi", "vpermt2b (%rbx), %ymm17, %ymm16", "62e275207d03", "refuses"),
    ("Z3-C2:vpermt2b_z_r", "vpermt2b %zmm2, %zmm1, %zmm0", "62f275487dc2", "refuses"),
    ("Z3-C2:vpermt2b_z_m", "vpermt2b (%rbx), %zmm1, %zmm0", "62f275487d03", "refuses"),
    ("Z3-C2:vpermt2b_z_r_hi", "vpermt2b %zmm18, %zmm17, %zmm16", "62a275407dc2", "refuses"),
    ("Z3-C2:vpermt2b_z_m_hi", "vpermt2b (%rbx), %zmm17, %zmm16", "62e275407d03", "refuses"),
    ("Z3-C2:vpermt2w_x_r", "vpermt2w %xmm2, %xmm1, %xmm0", "62f2f5087dc2", "refuses"),
    ("Z3-C2:vpermt2w_x_m", "vpermt2w (%rbx), %xmm1, %xmm0", "62f2f5087d03", "refuses"),
    ("Z3-C2:vpermt2w_x_r_hi", "vpermt2w %xmm18, %xmm17, %xmm16", "62a2f5007dc2", "refuses"),
    ("Z3-C2:vpermt2w_x_m_hi", "vpermt2w (%rbx), %xmm17, %xmm16", "62e2f5007d03", "refuses"),
    ("Z3-C2:vpermt2w_y_r", "vpermt2w %ymm2, %ymm1, %ymm0", "62f2f5287dc2", "refuses"),
    ("Z3-C2:vpermt2w_y_m", "vpermt2w (%rbx), %ymm1, %ymm0", "62f2f5287d03", "refuses"),
    ("Z3-C2:vpermt2w_y_r_hi", "vpermt2w %ymm18, %ymm17, %ymm16", "62a2f5207dc2", "refuses"),
    ("Z3-C2:vpermt2w_y_m_hi", "vpermt2w (%rbx), %ymm17, %ymm16", "62e2f5207d03", "refuses"),
    ("Z3-C2:vpermt2w_z_r", "vpermt2w %zmm2, %zmm1, %zmm0", "62f2f5487dc2", "refuses"),
    ("Z3-C2:vpermt2w_z_m", "vpermt2w (%rbx), %zmm1, %zmm0", "62f2f5487d03", "refuses"),
    ("Z3-C2:vpermt2w_z_r_hi", "vpermt2w %zmm18, %zmm17, %zmm16", "62a2f5407dc2", "refuses"),
    ("Z3-C2:vpermt2w_z_m_hi", "vpermt2w (%rbx), %zmm17, %zmm16", "62e2f5407d03", "refuses"),
    ("Z3-C2:vpermt2d_x_r", "vpermt2d %xmm2, %xmm1, %xmm0", "62f275087ec2", "refuses"),
    ("Z3-C2:vpermt2d_x_m", "vpermt2d (%rbx), %xmm1, %xmm0", "62f275087e03", "refuses"),
    ("Z3-C2:vpermt2d_x_r_hi", "vpermt2d %xmm18, %xmm17, %xmm16", "62a275007ec2", "refuses"),
    ("Z3-C2:vpermt2d_x_m_hi", "vpermt2d (%rbx), %xmm17, %xmm16", "62e275007e03", "refuses"),
    ("Z3-C2:vpermt2d_y_r", "vpermt2d %ymm2, %ymm1, %ymm0", "62f275287ec2", "refuses"),
    ("Z3-C2:vpermt2d_y_m", "vpermt2d (%rbx), %ymm1, %ymm0", "62f275287e03", "refuses"),
    ("Z3-C2:vpermt2d_y_r_hi", "vpermt2d %ymm18, %ymm17, %ymm16", "62a275207ec2", "refuses"),
    ("Z3-C2:vpermt2d_y_m_hi", "vpermt2d (%rbx), %ymm17, %ymm16", "62e275207e03", "refuses"),
    ("Z3-C2:vpermt2d_z_r", "vpermt2d %zmm2, %zmm1, %zmm0", "62f275487ec2", "refuses"),
    ("Z3-C2:vpermt2d_z_m", "vpermt2d (%rbx), %zmm1, %zmm0", "62f275487e03", "refuses"),
    ("Z3-C2:vpermt2d_z_r_hi", "vpermt2d %zmm18, %zmm17, %zmm16", "62a275407ec2", "refuses"),
    ("Z3-C2:vpermt2d_z_m_hi", "vpermt2d (%rbx), %zmm17, %zmm16", "62e275407e03", "refuses"),
    ("Z3-C2:vpermt2q_x_r", "vpermt2q %xmm2, %xmm1, %xmm0", "62f2f5087ec2", "refuses"),
    ("Z3-C2:vpermt2q_x_m", "vpermt2q (%rbx), %xmm1, %xmm0", "62f2f5087e03", "refuses"),
    ("Z3-C2:vpermt2q_x_r_hi", "vpermt2q %xmm18, %xmm17, %xmm16", "62a2f5007ec2", "refuses"),
    ("Z3-C2:vpermt2q_x_m_hi", "vpermt2q (%rbx), %xmm17, %xmm16", "62e2f5007e03", "refuses"),
    ("Z3-C2:vpermt2q_y_r", "vpermt2q %ymm2, %ymm1, %ymm0", "62f2f5287ec2", "refuses"),
    ("Z3-C2:vpermt2q_y_m", "vpermt2q (%rbx), %ymm1, %ymm0", "62f2f5287e03", "refuses"),
    ("Z3-C2:vpermt2q_y_r_hi", "vpermt2q %ymm18, %ymm17, %ymm16", "62a2f5207ec2", "refuses"),
    ("Z3-C2:vpermt2q_y_m_hi", "vpermt2q (%rbx), %ymm17, %ymm16", "62e2f5207e03", "refuses"),
    ("Z3-C2:vpermt2q_z_r", "vpermt2q %zmm2, %zmm1, %zmm0", "62f2f5487ec2", "refuses"),
    ("Z3-C2:vpermt2q_z_m", "vpermt2q (%rbx), %zmm1, %zmm0", "62f2f5487e03", "refuses"),
    ("Z3-C2:vpermt2q_z_r_hi", "vpermt2q %zmm18, %zmm17, %zmm16", "62a2f5407ec2", "refuses"),
    ("Z3-C2:vpermt2q_z_m_hi", "vpermt2q (%rbx), %zmm17, %zmm16", "62e2f5407e03", "refuses"),
    ("Z3-C2:vpermt2ps_x_r", "vpermt2ps %xmm2, %xmm1, %xmm0", "62f275087fc2", "refuses"),
    ("Z3-C2:vpermt2ps_x_m", "vpermt2ps (%rbx), %xmm1, %xmm0", "62f275087f03", "refuses"),
    ("Z3-C2:vpermt2ps_x_r_hi", "vpermt2ps %xmm18, %xmm17, %xmm16", "62a275007fc2", "refuses"),
    ("Z3-C2:vpermt2ps_x_m_hi", "vpermt2ps (%rbx), %xmm17, %xmm16", "62e275007f03", "refuses"),
    ("Z3-C2:vpermt2ps_y_r", "vpermt2ps %ymm2, %ymm1, %ymm0", "62f275287fc2", "refuses"),
    ("Z3-C2:vpermt2ps_y_m", "vpermt2ps (%rbx), %ymm1, %ymm0", "62f275287f03", "refuses"),
    ("Z3-C2:vpermt2ps_y_r_hi", "vpermt2ps %ymm18, %ymm17, %ymm16", "62a275207fc2", "refuses"),
    ("Z3-C2:vpermt2ps_y_m_hi", "vpermt2ps (%rbx), %ymm17, %ymm16", "62e275207f03", "refuses"),
    ("Z3-C2:vpermt2ps_z_r", "vpermt2ps %zmm2, %zmm1, %zmm0", "62f275487fc2", "refuses"),
    ("Z3-C2:vpermt2ps_z_m", "vpermt2ps (%rbx), %zmm1, %zmm0", "62f275487f03", "refuses"),
    ("Z3-C2:vpermt2ps_z_r_hi", "vpermt2ps %zmm18, %zmm17, %zmm16", "62a275407fc2", "refuses"),
    ("Z3-C2:vpermt2ps_z_m_hi", "vpermt2ps (%rbx), %zmm17, %zmm16", "62e275407f03", "refuses"),
    ("Z3-C2:vpermt2pd_x_r", "vpermt2pd %xmm2, %xmm1, %xmm0", "62f2f5087fc2", "refuses"),
    ("Z3-C2:vpermt2pd_x_m", "vpermt2pd (%rbx), %xmm1, %xmm0", "62f2f5087f03", "refuses"),
    ("Z3-C2:vpermt2pd_x_r_hi", "vpermt2pd %xmm18, %xmm17, %xmm16", "62a2f5007fc2", "refuses"),
    ("Z3-C2:vpermt2pd_x_m_hi", "vpermt2pd (%rbx), %xmm17, %xmm16", "62e2f5007f03", "refuses"),
    ("Z3-C2:vpermt2pd_y_r", "vpermt2pd %ymm2, %ymm1, %ymm0", "62f2f5287fc2", "refuses"),
    ("Z3-C2:vpermt2pd_y_m", "vpermt2pd (%rbx), %ymm1, %ymm0", "62f2f5287f03", "refuses"),
    ("Z3-C2:vpermt2pd_y_r_hi", "vpermt2pd %ymm18, %ymm17, %ymm16", "62a2f5207fc2", "refuses"),
    ("Z3-C2:vpermt2pd_y_m_hi", "vpermt2pd (%rbx), %ymm17, %ymm16", "62e2f5207f03", "refuses"),
    ("Z3-C2:vpermt2pd_z_r", "vpermt2pd %zmm2, %zmm1, %zmm0", "62f2f5487fc2", "refuses"),
    ("Z3-C2:vpermt2pd_z_m", "vpermt2pd (%rbx), %zmm1, %zmm0", "62f2f5487f03", "refuses"),
    ("Z3-C2:vpermt2pd_z_r_hi", "vpermt2pd %zmm18, %zmm17, %zmm16", "62a2f5407fc2", "refuses"),
    ("Z3-C2:vpermt2pd_z_m_hi", "vpermt2pd (%rbx), %zmm17, %zmm16", "62e2f5407f03", "refuses"),
    # ⭐ Z3-C5 (D529 P1): the bitwise ternary logic, every (mnemonic, length, shape) cell at registers 0-15 and 16-31,
    # one truth table (0x96) each (both mnemonics are EVEX-only, so no `{evex}` is needed); x86isa implements no EVEX
    # encoding (D481 §1).
    ("Z3-C5:vpternlogd_x_r", "vpternlogd $0x96, %xmm2, %xmm1, %xmm0", "62f3750825c296", "refuses"),
    ("Z3-C5:vpternlogd_x_m", "vpternlogd $0x96, (%rbx), %xmm1, %xmm0", "62f37508250396", "refuses"),
    ("Z3-C5:vpternlogd_x_r_hi", "vpternlogd $0x96, %xmm18, %xmm17, %xmm16", "62a3750025c296", "refuses"),
    ("Z3-C5:vpternlogd_x_m_hi", "vpternlogd $0x96, (%rbx), %xmm17, %xmm16", "62e37500250396", "refuses"),
    ("Z3-C5:vpternlogd_y_r", "vpternlogd $0x96, %ymm2, %ymm1, %ymm0", "62f3752825c296", "refuses"),
    ("Z3-C5:vpternlogd_y_m", "vpternlogd $0x96, (%rbx), %ymm1, %ymm0", "62f37528250396", "refuses"),
    ("Z3-C5:vpternlogd_y_r_hi", "vpternlogd $0x96, %ymm18, %ymm17, %ymm16", "62a3752025c296", "refuses"),
    ("Z3-C5:vpternlogd_y_m_hi", "vpternlogd $0x96, (%rbx), %ymm17, %ymm16", "62e37520250396", "refuses"),
    ("Z3-C5:vpternlogd_z_r", "vpternlogd $0x96, %zmm2, %zmm1, %zmm0", "62f3754825c296", "refuses"),
    ("Z3-C5:vpternlogd_z_m", "vpternlogd $0x96, (%rbx), %zmm1, %zmm0", "62f37548250396", "refuses"),
    ("Z3-C5:vpternlogd_z_r_hi", "vpternlogd $0x96, %zmm18, %zmm17, %zmm16", "62a3754025c296", "refuses"),
    ("Z3-C5:vpternlogd_z_m_hi", "vpternlogd $0x96, (%rbx), %zmm17, %zmm16", "62e37540250396", "refuses"),
    ("Z3-C5:vpternlogq_x_r", "vpternlogq $0x96, %xmm2, %xmm1, %xmm0", "62f3f50825c296", "refuses"),
    ("Z3-C5:vpternlogq_x_m", "vpternlogq $0x96, (%rbx), %xmm1, %xmm0", "62f3f508250396", "refuses"),
    ("Z3-C5:vpternlogq_x_r_hi", "vpternlogq $0x96, %xmm18, %xmm17, %xmm16", "62a3f50025c296", "refuses"),
    ("Z3-C5:vpternlogq_x_m_hi", "vpternlogq $0x96, (%rbx), %xmm17, %xmm16", "62e3f500250396", "refuses"),
    ("Z3-C5:vpternlogq_y_r", "vpternlogq $0x96, %ymm2, %ymm1, %ymm0", "62f3f52825c296", "refuses"),
    ("Z3-C5:vpternlogq_y_m", "vpternlogq $0x96, (%rbx), %ymm1, %ymm0", "62f3f528250396", "refuses"),
    ("Z3-C5:vpternlogq_y_r_hi", "vpternlogq $0x96, %ymm18, %ymm17, %ymm16", "62a3f52025c296", "refuses"),
    ("Z3-C5:vpternlogq_y_m_hi", "vpternlogq $0x96, (%rbx), %ymm17, %ymm16", "62e3f520250396", "refuses"),
    ("Z3-C5:vpternlogq_z_r", "vpternlogq $0x96, %zmm2, %zmm1, %zmm0", "62f3f54825c296", "refuses"),
    ("Z3-C5:vpternlogq_z_m", "vpternlogq $0x96, (%rbx), %zmm1, %zmm0", "62f3f548250396", "refuses"),
    ("Z3-C5:vpternlogq_z_r_hi", "vpternlogq $0x96, %zmm18, %zmm17, %zmm16", "62a3f54025c296", "refuses"),
    ("Z3-C5:vpternlogq_z_m_hi", "vpternlogq $0x96, (%rbx), %zmm17, %zmm16", "62e3f540250396", "refuses"),
    # ⭐ Z3-C6 (D531 P1): the VBMI2 concatenating shifts, every (mnemonic, length, shape) cell at registers 0-15 and
    # 16-31, one count (0x8) each (all six mnemonics are EVEX-only, so no `{evex}` is needed); x86isa implements no EVEX
    # encoding (D481 §1).
    ("Z3-C6:vpshldw_x_r", "vpshldw $0x8, %xmm2, %xmm1, %xmm0", "62f3f50870c208", "refuses"),
    ("Z3-C6:vpshldw_x_m", "vpshldw $0x8, (%rbx), %xmm1, %xmm0", "62f3f508700308", "refuses"),
    ("Z3-C6:vpshldw_x_r_hi", "vpshldw $0x8, %xmm18, %xmm17, %xmm16", "62a3f50070c208", "refuses"),
    ("Z3-C6:vpshldw_x_m_hi", "vpshldw $0x8, (%rbx), %xmm17, %xmm16", "62e3f500700308", "refuses"),
    ("Z3-C6:vpshldw_y_r", "vpshldw $0x8, %ymm2, %ymm1, %ymm0", "62f3f52870c208", "refuses"),
    ("Z3-C6:vpshldw_y_m", "vpshldw $0x8, (%rbx), %ymm1, %ymm0", "62f3f528700308", "refuses"),
    ("Z3-C6:vpshldw_y_r_hi", "vpshldw $0x8, %ymm18, %ymm17, %ymm16", "62a3f52070c208", "refuses"),
    ("Z3-C6:vpshldw_y_m_hi", "vpshldw $0x8, (%rbx), %ymm17, %ymm16", "62e3f520700308", "refuses"),
    ("Z3-C6:vpshldw_z_r", "vpshldw $0x8, %zmm2, %zmm1, %zmm0", "62f3f54870c208", "refuses"),
    ("Z3-C6:vpshldw_z_m", "vpshldw $0x8, (%rbx), %zmm1, %zmm0", "62f3f548700308", "refuses"),
    ("Z3-C6:vpshldw_z_r_hi", "vpshldw $0x8, %zmm18, %zmm17, %zmm16", "62a3f54070c208", "refuses"),
    ("Z3-C6:vpshldw_z_m_hi", "vpshldw $0x8, (%rbx), %zmm17, %zmm16", "62e3f540700308", "refuses"),
    ("Z3-C6:vpshldd_x_r", "vpshldd $0x8, %xmm2, %xmm1, %xmm0", "62f3750871c208", "refuses"),
    ("Z3-C6:vpshldd_x_m", "vpshldd $0x8, (%rbx), %xmm1, %xmm0", "62f37508710308", "refuses"),
    ("Z3-C6:vpshldd_x_r_hi", "vpshldd $0x8, %xmm18, %xmm17, %xmm16", "62a3750071c208", "refuses"),
    ("Z3-C6:vpshldd_x_m_hi", "vpshldd $0x8, (%rbx), %xmm17, %xmm16", "62e37500710308", "refuses"),
    ("Z3-C6:vpshldd_y_r", "vpshldd $0x8, %ymm2, %ymm1, %ymm0", "62f3752871c208", "refuses"),
    ("Z3-C6:vpshldd_y_m", "vpshldd $0x8, (%rbx), %ymm1, %ymm0", "62f37528710308", "refuses"),
    ("Z3-C6:vpshldd_y_r_hi", "vpshldd $0x8, %ymm18, %ymm17, %ymm16", "62a3752071c208", "refuses"),
    ("Z3-C6:vpshldd_y_m_hi", "vpshldd $0x8, (%rbx), %ymm17, %ymm16", "62e37520710308", "refuses"),
    ("Z3-C6:vpshldd_z_r", "vpshldd $0x8, %zmm2, %zmm1, %zmm0", "62f3754871c208", "refuses"),
    ("Z3-C6:vpshldd_z_m", "vpshldd $0x8, (%rbx), %zmm1, %zmm0", "62f37548710308", "refuses"),
    ("Z3-C6:vpshldd_z_r_hi", "vpshldd $0x8, %zmm18, %zmm17, %zmm16", "62a3754071c208", "refuses"),
    ("Z3-C6:vpshldd_z_m_hi", "vpshldd $0x8, (%rbx), %zmm17, %zmm16", "62e37540710308", "refuses"),
    ("Z3-C6:vpshldq_x_r", "vpshldq $0x8, %xmm2, %xmm1, %xmm0", "62f3f50871c208", "refuses"),
    ("Z3-C6:vpshldq_x_m", "vpshldq $0x8, (%rbx), %xmm1, %xmm0", "62f3f508710308", "refuses"),
    ("Z3-C6:vpshldq_x_r_hi", "vpshldq $0x8, %xmm18, %xmm17, %xmm16", "62a3f50071c208", "refuses"),
    ("Z3-C6:vpshldq_x_m_hi", "vpshldq $0x8, (%rbx), %xmm17, %xmm16", "62e3f500710308", "refuses"),
    ("Z3-C6:vpshldq_y_r", "vpshldq $0x8, %ymm2, %ymm1, %ymm0", "62f3f52871c208", "refuses"),
    ("Z3-C6:vpshldq_y_m", "vpshldq $0x8, (%rbx), %ymm1, %ymm0", "62f3f528710308", "refuses"),
    ("Z3-C6:vpshldq_y_r_hi", "vpshldq $0x8, %ymm18, %ymm17, %ymm16", "62a3f52071c208", "refuses"),
    ("Z3-C6:vpshldq_y_m_hi", "vpshldq $0x8, (%rbx), %ymm17, %ymm16", "62e3f520710308", "refuses"),
    ("Z3-C6:vpshldq_z_r", "vpshldq $0x8, %zmm2, %zmm1, %zmm0", "62f3f54871c208", "refuses"),
    ("Z3-C6:vpshldq_z_m", "vpshldq $0x8, (%rbx), %zmm1, %zmm0", "62f3f548710308", "refuses"),
    ("Z3-C6:vpshldq_z_r_hi", "vpshldq $0x8, %zmm18, %zmm17, %zmm16", "62a3f54071c208", "refuses"),
    ("Z3-C6:vpshldq_z_m_hi", "vpshldq $0x8, (%rbx), %zmm17, %zmm16", "62e3f540710308", "refuses"),
    ("Z3-C6:vpshrdw_x_r", "vpshrdw $0x8, %xmm2, %xmm1, %xmm0", "62f3f50872c208", "refuses"),
    ("Z3-C6:vpshrdw_x_m", "vpshrdw $0x8, (%rbx), %xmm1, %xmm0", "62f3f508720308", "refuses"),
    ("Z3-C6:vpshrdw_x_r_hi", "vpshrdw $0x8, %xmm18, %xmm17, %xmm16", "62a3f50072c208", "refuses"),
    ("Z3-C6:vpshrdw_x_m_hi", "vpshrdw $0x8, (%rbx), %xmm17, %xmm16", "62e3f500720308", "refuses"),
    ("Z3-C6:vpshrdw_y_r", "vpshrdw $0x8, %ymm2, %ymm1, %ymm0", "62f3f52872c208", "refuses"),
    ("Z3-C6:vpshrdw_y_m", "vpshrdw $0x8, (%rbx), %ymm1, %ymm0", "62f3f528720308", "refuses"),
    ("Z3-C6:vpshrdw_y_r_hi", "vpshrdw $0x8, %ymm18, %ymm17, %ymm16", "62a3f52072c208", "refuses"),
    ("Z3-C6:vpshrdw_y_m_hi", "vpshrdw $0x8, (%rbx), %ymm17, %ymm16", "62e3f520720308", "refuses"),
    ("Z3-C6:vpshrdw_z_r", "vpshrdw $0x8, %zmm2, %zmm1, %zmm0", "62f3f54872c208", "refuses"),
    ("Z3-C6:vpshrdw_z_m", "vpshrdw $0x8, (%rbx), %zmm1, %zmm0", "62f3f548720308", "refuses"),
    ("Z3-C6:vpshrdw_z_r_hi", "vpshrdw $0x8, %zmm18, %zmm17, %zmm16", "62a3f54072c208", "refuses"),
    ("Z3-C6:vpshrdw_z_m_hi", "vpshrdw $0x8, (%rbx), %zmm17, %zmm16", "62e3f540720308", "refuses"),
    ("Z3-C6:vpshrdd_x_r", "vpshrdd $0x8, %xmm2, %xmm1, %xmm0", "62f3750873c208", "refuses"),
    ("Z3-C6:vpshrdd_x_m", "vpshrdd $0x8, (%rbx), %xmm1, %xmm0", "62f37508730308", "refuses"),
    ("Z3-C6:vpshrdd_x_r_hi", "vpshrdd $0x8, %xmm18, %xmm17, %xmm16", "62a3750073c208", "refuses"),
    ("Z3-C6:vpshrdd_x_m_hi", "vpshrdd $0x8, (%rbx), %xmm17, %xmm16", "62e37500730308", "refuses"),
    ("Z3-C6:vpshrdd_y_r", "vpshrdd $0x8, %ymm2, %ymm1, %ymm0", "62f3752873c208", "refuses"),
    ("Z3-C6:vpshrdd_y_m", "vpshrdd $0x8, (%rbx), %ymm1, %ymm0", "62f37528730308", "refuses"),
    ("Z3-C6:vpshrdd_y_r_hi", "vpshrdd $0x8, %ymm18, %ymm17, %ymm16", "62a3752073c208", "refuses"),
    ("Z3-C6:vpshrdd_y_m_hi", "vpshrdd $0x8, (%rbx), %ymm17, %ymm16", "62e37520730308", "refuses"),
    ("Z3-C6:vpshrdd_z_r", "vpshrdd $0x8, %zmm2, %zmm1, %zmm0", "62f3754873c208", "refuses"),
    ("Z3-C6:vpshrdd_z_m", "vpshrdd $0x8, (%rbx), %zmm1, %zmm0", "62f37548730308", "refuses"),
    ("Z3-C6:vpshrdd_z_r_hi", "vpshrdd $0x8, %zmm18, %zmm17, %zmm16", "62a3754073c208", "refuses"),
    ("Z3-C6:vpshrdd_z_m_hi", "vpshrdd $0x8, (%rbx), %zmm17, %zmm16", "62e37540730308", "refuses"),
    ("Z3-C6:vpshrdq_x_r", "vpshrdq $0x8, %xmm2, %xmm1, %xmm0", "62f3f50873c208", "refuses"),
    ("Z3-C6:vpshrdq_x_m", "vpshrdq $0x8, (%rbx), %xmm1, %xmm0", "62f3f508730308", "refuses"),
    ("Z3-C6:vpshrdq_x_r_hi", "vpshrdq $0x8, %xmm18, %xmm17, %xmm16", "62a3f50073c208", "refuses"),
    ("Z3-C6:vpshrdq_x_m_hi", "vpshrdq $0x8, (%rbx), %xmm17, %xmm16", "62e3f500730308", "refuses"),
    ("Z3-C6:vpshrdq_y_r", "vpshrdq $0x8, %ymm2, %ymm1, %ymm0", "62f3f52873c208", "refuses"),
    ("Z3-C6:vpshrdq_y_m", "vpshrdq $0x8, (%rbx), %ymm1, %ymm0", "62f3f528730308", "refuses"),
    ("Z3-C6:vpshrdq_y_r_hi", "vpshrdq $0x8, %ymm18, %ymm17, %ymm16", "62a3f52073c208", "refuses"),
    ("Z3-C6:vpshrdq_y_m_hi", "vpshrdq $0x8, (%rbx), %ymm17, %ymm16", "62e3f520730308", "refuses"),
    ("Z3-C6:vpshrdq_z_r", "vpshrdq $0x8, %zmm2, %zmm1, %zmm0", "62f3f54873c208", "refuses"),
    ("Z3-C6:vpshrdq_z_m", "vpshrdq $0x8, (%rbx), %zmm1, %zmm0", "62f3f548730308", "refuses"),
    ("Z3-C6:vpshrdq_z_r_hi", "vpshrdq $0x8, %zmm18, %zmm17, %zmm16", "62a3f54073c208", "refuses"),
    ("Z3-C6:vpshrdq_z_m_hi", "vpshrdq $0x8, (%rbx), %zmm17, %zmm16", "62e3f540730308", "refuses"),
    # ⭐ Z3-C7 (D532 P1): the EVEX down-converts, every (spelling, length, shape) cell at registers 0-15 and 16-31, to a
    # register and as a store (all eighteen are EVEX-only, so no `{evex}` is needed); x86isa implements no EVEX encoding
    # (D481 §1).
    ("Z3-C7:vpmovwb_x_r", "vpmovwb %xmm1, %xmm0", "62f27e0830c8", "refuses"),
    ("Z3-C7:vpmovwb_x_m", "vpmovwb %xmm1, (%rbx)", "62f27e08300b", "refuses"),
    ("Z3-C7:vpmovwb_x_r_hi", "vpmovwb %xmm17, %xmm16", "62a27e0830c8", "refuses"),
    ("Z3-C7:vpmovwb_x_m_hi", "vpmovwb %xmm17, (%rbx)", "62e27e08300b", "refuses"),
    ("Z3-C7:vpmovwb_y_r", "vpmovwb %ymm1, %xmm0", "62f27e2830c8", "refuses"),
    ("Z3-C7:vpmovwb_y_m", "vpmovwb %ymm1, (%rbx)", "62f27e28300b", "refuses"),
    ("Z3-C7:vpmovwb_y_r_hi", "vpmovwb %ymm17, %xmm16", "62a27e2830c8", "refuses"),
    ("Z3-C7:vpmovwb_y_m_hi", "vpmovwb %ymm17, (%rbx)", "62e27e28300b", "refuses"),
    ("Z3-C7:vpmovwb_z_r", "vpmovwb %zmm1, %ymm0", "62f27e4830c8", "refuses"),
    ("Z3-C7:vpmovwb_z_m", "vpmovwb %zmm1, (%rbx)", "62f27e48300b", "refuses"),
    ("Z3-C7:vpmovwb_z_r_hi", "vpmovwb %zmm17, %ymm16", "62a27e4830c8", "refuses"),
    ("Z3-C7:vpmovwb_z_m_hi", "vpmovwb %zmm17, (%rbx)", "62e27e48300b", "refuses"),
    ("Z3-C7:vpmovdb_x_r", "vpmovdb %xmm1, %xmm0", "62f27e0831c8", "refuses"),
    ("Z3-C7:vpmovdb_x_m", "vpmovdb %xmm1, (%rbx)", "62f27e08310b", "refuses"),
    ("Z3-C7:vpmovdb_x_r_hi", "vpmovdb %xmm17, %xmm16", "62a27e0831c8", "refuses"),
    ("Z3-C7:vpmovdb_x_m_hi", "vpmovdb %xmm17, (%rbx)", "62e27e08310b", "refuses"),
    ("Z3-C7:vpmovdb_y_r", "vpmovdb %ymm1, %xmm0", "62f27e2831c8", "refuses"),
    ("Z3-C7:vpmovdb_y_m", "vpmovdb %ymm1, (%rbx)", "62f27e28310b", "refuses"),
    ("Z3-C7:vpmovdb_y_r_hi", "vpmovdb %ymm17, %xmm16", "62a27e2831c8", "refuses"),
    ("Z3-C7:vpmovdb_y_m_hi", "vpmovdb %ymm17, (%rbx)", "62e27e28310b", "refuses"),
    ("Z3-C7:vpmovdb_z_r", "vpmovdb %zmm1, %xmm0", "62f27e4831c8", "refuses"),
    ("Z3-C7:vpmovdb_z_m", "vpmovdb %zmm1, (%rbx)", "62f27e48310b", "refuses"),
    ("Z3-C7:vpmovdb_z_r_hi", "vpmovdb %zmm17, %xmm16", "62a27e4831c8", "refuses"),
    ("Z3-C7:vpmovdb_z_m_hi", "vpmovdb %zmm17, (%rbx)", "62e27e48310b", "refuses"),
    ("Z3-C7:vpmovqb_x_r", "vpmovqb %xmm1, %xmm0", "62f27e0832c8", "refuses"),
    ("Z3-C7:vpmovqb_x_m", "vpmovqb %xmm1, (%rbx)", "62f27e08320b", "refuses"),
    ("Z3-C7:vpmovqb_x_r_hi", "vpmovqb %xmm17, %xmm16", "62a27e0832c8", "refuses"),
    ("Z3-C7:vpmovqb_x_m_hi", "vpmovqb %xmm17, (%rbx)", "62e27e08320b", "refuses"),
    ("Z3-C7:vpmovqb_y_r", "vpmovqb %ymm1, %xmm0", "62f27e2832c8", "refuses"),
    ("Z3-C7:vpmovqb_y_m", "vpmovqb %ymm1, (%rbx)", "62f27e28320b", "refuses"),
    ("Z3-C7:vpmovqb_y_r_hi", "vpmovqb %ymm17, %xmm16", "62a27e2832c8", "refuses"),
    ("Z3-C7:vpmovqb_y_m_hi", "vpmovqb %ymm17, (%rbx)", "62e27e28320b", "refuses"),
    ("Z3-C7:vpmovqb_z_r", "vpmovqb %zmm1, %xmm0", "62f27e4832c8", "refuses"),
    ("Z3-C7:vpmovqb_z_m", "vpmovqb %zmm1, (%rbx)", "62f27e48320b", "refuses"),
    ("Z3-C7:vpmovqb_z_r_hi", "vpmovqb %zmm17, %xmm16", "62a27e4832c8", "refuses"),
    ("Z3-C7:vpmovqb_z_m_hi", "vpmovqb %zmm17, (%rbx)", "62e27e48320b", "refuses"),
    ("Z3-C7:vpmovdw_x_r", "vpmovdw %xmm1, %xmm0", "62f27e0833c8", "refuses"),
    ("Z3-C7:vpmovdw_x_m", "vpmovdw %xmm1, (%rbx)", "62f27e08330b", "refuses"),
    ("Z3-C7:vpmovdw_x_r_hi", "vpmovdw %xmm17, %xmm16", "62a27e0833c8", "refuses"),
    ("Z3-C7:vpmovdw_x_m_hi", "vpmovdw %xmm17, (%rbx)", "62e27e08330b", "refuses"),
    ("Z3-C7:vpmovdw_y_r", "vpmovdw %ymm1, %xmm0", "62f27e2833c8", "refuses"),
    ("Z3-C7:vpmovdw_y_m", "vpmovdw %ymm1, (%rbx)", "62f27e28330b", "refuses"),
    ("Z3-C7:vpmovdw_y_r_hi", "vpmovdw %ymm17, %xmm16", "62a27e2833c8", "refuses"),
    ("Z3-C7:vpmovdw_y_m_hi", "vpmovdw %ymm17, (%rbx)", "62e27e28330b", "refuses"),
    ("Z3-C7:vpmovdw_z_r", "vpmovdw %zmm1, %ymm0", "62f27e4833c8", "refuses"),
    ("Z3-C7:vpmovdw_z_m", "vpmovdw %zmm1, (%rbx)", "62f27e48330b", "refuses"),
    ("Z3-C7:vpmovdw_z_r_hi", "vpmovdw %zmm17, %ymm16", "62a27e4833c8", "refuses"),
    ("Z3-C7:vpmovdw_z_m_hi", "vpmovdw %zmm17, (%rbx)", "62e27e48330b", "refuses"),
    ("Z3-C7:vpmovqw_x_r", "vpmovqw %xmm1, %xmm0", "62f27e0834c8", "refuses"),
    ("Z3-C7:vpmovqw_x_m", "vpmovqw %xmm1, (%rbx)", "62f27e08340b", "refuses"),
    ("Z3-C7:vpmovqw_x_r_hi", "vpmovqw %xmm17, %xmm16", "62a27e0834c8", "refuses"),
    ("Z3-C7:vpmovqw_x_m_hi", "vpmovqw %xmm17, (%rbx)", "62e27e08340b", "refuses"),
    ("Z3-C7:vpmovqw_y_r", "vpmovqw %ymm1, %xmm0", "62f27e2834c8", "refuses"),
    ("Z3-C7:vpmovqw_y_m", "vpmovqw %ymm1, (%rbx)", "62f27e28340b", "refuses"),
    ("Z3-C7:vpmovqw_y_r_hi", "vpmovqw %ymm17, %xmm16", "62a27e2834c8", "refuses"),
    ("Z3-C7:vpmovqw_y_m_hi", "vpmovqw %ymm17, (%rbx)", "62e27e28340b", "refuses"),
    ("Z3-C7:vpmovqw_z_r", "vpmovqw %zmm1, %xmm0", "62f27e4834c8", "refuses"),
    ("Z3-C7:vpmovqw_z_m", "vpmovqw %zmm1, (%rbx)", "62f27e48340b", "refuses"),
    ("Z3-C7:vpmovqw_z_r_hi", "vpmovqw %zmm17, %xmm16", "62a27e4834c8", "refuses"),
    ("Z3-C7:vpmovqw_z_m_hi", "vpmovqw %zmm17, (%rbx)", "62e27e48340b", "refuses"),
    ("Z3-C7:vpmovqd_x_r", "vpmovqd %xmm1, %xmm0", "62f27e0835c8", "refuses"),
    ("Z3-C7:vpmovqd_x_m", "vpmovqd %xmm1, (%rbx)", "62f27e08350b", "refuses"),
    ("Z3-C7:vpmovqd_x_r_hi", "vpmovqd %xmm17, %xmm16", "62a27e0835c8", "refuses"),
    ("Z3-C7:vpmovqd_x_m_hi", "vpmovqd %xmm17, (%rbx)", "62e27e08350b", "refuses"),
    ("Z3-C7:vpmovqd_y_r", "vpmovqd %ymm1, %xmm0", "62f27e2835c8", "refuses"),
    ("Z3-C7:vpmovqd_y_m", "vpmovqd %ymm1, (%rbx)", "62f27e28350b", "refuses"),
    ("Z3-C7:vpmovqd_y_r_hi", "vpmovqd %ymm17, %xmm16", "62a27e2835c8", "refuses"),
    ("Z3-C7:vpmovqd_y_m_hi", "vpmovqd %ymm17, (%rbx)", "62e27e28350b", "refuses"),
    ("Z3-C7:vpmovqd_z_r", "vpmovqd %zmm1, %ymm0", "62f27e4835c8", "refuses"),
    ("Z3-C7:vpmovqd_z_m", "vpmovqd %zmm1, (%rbx)", "62f27e48350b", "refuses"),
    ("Z3-C7:vpmovqd_z_r_hi", "vpmovqd %zmm17, %ymm16", "62a27e4835c8", "refuses"),
    ("Z3-C7:vpmovqd_z_m_hi", "vpmovqd %zmm17, (%rbx)", "62e27e48350b", "refuses"),
    ("Z3-C7:vpmovswb_x_r", "vpmovswb %xmm1, %xmm0", "62f27e0820c8", "refuses"),
    ("Z3-C7:vpmovswb_x_m", "vpmovswb %xmm1, (%rbx)", "62f27e08200b", "refuses"),
    ("Z3-C7:vpmovswb_x_r_hi", "vpmovswb %xmm17, %xmm16", "62a27e0820c8", "refuses"),
    ("Z3-C7:vpmovswb_x_m_hi", "vpmovswb %xmm17, (%rbx)", "62e27e08200b", "refuses"),
    ("Z3-C7:vpmovswb_y_r", "vpmovswb %ymm1, %xmm0", "62f27e2820c8", "refuses"),
    ("Z3-C7:vpmovswb_y_m", "vpmovswb %ymm1, (%rbx)", "62f27e28200b", "refuses"),
    ("Z3-C7:vpmovswb_y_r_hi", "vpmovswb %ymm17, %xmm16", "62a27e2820c8", "refuses"),
    ("Z3-C7:vpmovswb_y_m_hi", "vpmovswb %ymm17, (%rbx)", "62e27e28200b", "refuses"),
    ("Z3-C7:vpmovswb_z_r", "vpmovswb %zmm1, %ymm0", "62f27e4820c8", "refuses"),
    ("Z3-C7:vpmovswb_z_m", "vpmovswb %zmm1, (%rbx)", "62f27e48200b", "refuses"),
    ("Z3-C7:vpmovswb_z_r_hi", "vpmovswb %zmm17, %ymm16", "62a27e4820c8", "refuses"),
    ("Z3-C7:vpmovswb_z_m_hi", "vpmovswb %zmm17, (%rbx)", "62e27e48200b", "refuses"),
    ("Z3-C7:vpmovsdb_x_r", "vpmovsdb %xmm1, %xmm0", "62f27e0821c8", "refuses"),
    ("Z3-C7:vpmovsdb_x_m", "vpmovsdb %xmm1, (%rbx)", "62f27e08210b", "refuses"),
    ("Z3-C7:vpmovsdb_x_r_hi", "vpmovsdb %xmm17, %xmm16", "62a27e0821c8", "refuses"),
    ("Z3-C7:vpmovsdb_x_m_hi", "vpmovsdb %xmm17, (%rbx)", "62e27e08210b", "refuses"),
    ("Z3-C7:vpmovsdb_y_r", "vpmovsdb %ymm1, %xmm0", "62f27e2821c8", "refuses"),
    ("Z3-C7:vpmovsdb_y_m", "vpmovsdb %ymm1, (%rbx)", "62f27e28210b", "refuses"),
    ("Z3-C7:vpmovsdb_y_r_hi", "vpmovsdb %ymm17, %xmm16", "62a27e2821c8", "refuses"),
    ("Z3-C7:vpmovsdb_y_m_hi", "vpmovsdb %ymm17, (%rbx)", "62e27e28210b", "refuses"),
    ("Z3-C7:vpmovsdb_z_r", "vpmovsdb %zmm1, %xmm0", "62f27e4821c8", "refuses"),
    ("Z3-C7:vpmovsdb_z_m", "vpmovsdb %zmm1, (%rbx)", "62f27e48210b", "refuses"),
    ("Z3-C7:vpmovsdb_z_r_hi", "vpmovsdb %zmm17, %xmm16", "62a27e4821c8", "refuses"),
    ("Z3-C7:vpmovsdb_z_m_hi", "vpmovsdb %zmm17, (%rbx)", "62e27e48210b", "refuses"),
    ("Z3-C7:vpmovsqb_x_r", "vpmovsqb %xmm1, %xmm0", "62f27e0822c8", "refuses"),
    ("Z3-C7:vpmovsqb_x_m", "vpmovsqb %xmm1, (%rbx)", "62f27e08220b", "refuses"),
    ("Z3-C7:vpmovsqb_x_r_hi", "vpmovsqb %xmm17, %xmm16", "62a27e0822c8", "refuses"),
    ("Z3-C7:vpmovsqb_x_m_hi", "vpmovsqb %xmm17, (%rbx)", "62e27e08220b", "refuses"),
    ("Z3-C7:vpmovsqb_y_r", "vpmovsqb %ymm1, %xmm0", "62f27e2822c8", "refuses"),
    ("Z3-C7:vpmovsqb_y_m", "vpmovsqb %ymm1, (%rbx)", "62f27e28220b", "refuses"),
    ("Z3-C7:vpmovsqb_y_r_hi", "vpmovsqb %ymm17, %xmm16", "62a27e2822c8", "refuses"),
    ("Z3-C7:vpmovsqb_y_m_hi", "vpmovsqb %ymm17, (%rbx)", "62e27e28220b", "refuses"),
    ("Z3-C7:vpmovsqb_z_r", "vpmovsqb %zmm1, %xmm0", "62f27e4822c8", "refuses"),
    ("Z3-C7:vpmovsqb_z_m", "vpmovsqb %zmm1, (%rbx)", "62f27e48220b", "refuses"),
    ("Z3-C7:vpmovsqb_z_r_hi", "vpmovsqb %zmm17, %xmm16", "62a27e4822c8", "refuses"),
    ("Z3-C7:vpmovsqb_z_m_hi", "vpmovsqb %zmm17, (%rbx)", "62e27e48220b", "refuses"),
    ("Z3-C7:vpmovsdw_x_r", "vpmovsdw %xmm1, %xmm0", "62f27e0823c8", "refuses"),
    ("Z3-C7:vpmovsdw_x_m", "vpmovsdw %xmm1, (%rbx)", "62f27e08230b", "refuses"),
    ("Z3-C7:vpmovsdw_x_r_hi", "vpmovsdw %xmm17, %xmm16", "62a27e0823c8", "refuses"),
    ("Z3-C7:vpmovsdw_x_m_hi", "vpmovsdw %xmm17, (%rbx)", "62e27e08230b", "refuses"),
    ("Z3-C7:vpmovsdw_y_r", "vpmovsdw %ymm1, %xmm0", "62f27e2823c8", "refuses"),
    ("Z3-C7:vpmovsdw_y_m", "vpmovsdw %ymm1, (%rbx)", "62f27e28230b", "refuses"),
    ("Z3-C7:vpmovsdw_y_r_hi", "vpmovsdw %ymm17, %xmm16", "62a27e2823c8", "refuses"),
    ("Z3-C7:vpmovsdw_y_m_hi", "vpmovsdw %ymm17, (%rbx)", "62e27e28230b", "refuses"),
    ("Z3-C7:vpmovsdw_z_r", "vpmovsdw %zmm1, %ymm0", "62f27e4823c8", "refuses"),
    ("Z3-C7:vpmovsdw_z_m", "vpmovsdw %zmm1, (%rbx)", "62f27e48230b", "refuses"),
    ("Z3-C7:vpmovsdw_z_r_hi", "vpmovsdw %zmm17, %ymm16", "62a27e4823c8", "refuses"),
    ("Z3-C7:vpmovsdw_z_m_hi", "vpmovsdw %zmm17, (%rbx)", "62e27e48230b", "refuses"),
    ("Z3-C7:vpmovsqw_x_r", "vpmovsqw %xmm1, %xmm0", "62f27e0824c8", "refuses"),
    ("Z3-C7:vpmovsqw_x_m", "vpmovsqw %xmm1, (%rbx)", "62f27e08240b", "refuses"),
    ("Z3-C7:vpmovsqw_x_r_hi", "vpmovsqw %xmm17, %xmm16", "62a27e0824c8", "refuses"),
    ("Z3-C7:vpmovsqw_x_m_hi", "vpmovsqw %xmm17, (%rbx)", "62e27e08240b", "refuses"),
    ("Z3-C7:vpmovsqw_y_r", "vpmovsqw %ymm1, %xmm0", "62f27e2824c8", "refuses"),
    ("Z3-C7:vpmovsqw_y_m", "vpmovsqw %ymm1, (%rbx)", "62f27e28240b", "refuses"),
    ("Z3-C7:vpmovsqw_y_r_hi", "vpmovsqw %ymm17, %xmm16", "62a27e2824c8", "refuses"),
    ("Z3-C7:vpmovsqw_y_m_hi", "vpmovsqw %ymm17, (%rbx)", "62e27e28240b", "refuses"),
    ("Z3-C7:vpmovsqw_z_r", "vpmovsqw %zmm1, %xmm0", "62f27e4824c8", "refuses"),
    ("Z3-C7:vpmovsqw_z_m", "vpmovsqw %zmm1, (%rbx)", "62f27e48240b", "refuses"),
    ("Z3-C7:vpmovsqw_z_r_hi", "vpmovsqw %zmm17, %xmm16", "62a27e4824c8", "refuses"),
    ("Z3-C7:vpmovsqw_z_m_hi", "vpmovsqw %zmm17, (%rbx)", "62e27e48240b", "refuses"),
    ("Z3-C7:vpmovsqd_x_r", "vpmovsqd %xmm1, %xmm0", "62f27e0825c8", "refuses"),
    ("Z3-C7:vpmovsqd_x_m", "vpmovsqd %xmm1, (%rbx)", "62f27e08250b", "refuses"),
    ("Z3-C7:vpmovsqd_x_r_hi", "vpmovsqd %xmm17, %xmm16", "62a27e0825c8", "refuses"),
    ("Z3-C7:vpmovsqd_x_m_hi", "vpmovsqd %xmm17, (%rbx)", "62e27e08250b", "refuses"),
    ("Z3-C7:vpmovsqd_y_r", "vpmovsqd %ymm1, %xmm0", "62f27e2825c8", "refuses"),
    ("Z3-C7:vpmovsqd_y_m", "vpmovsqd %ymm1, (%rbx)", "62f27e28250b", "refuses"),
    ("Z3-C7:vpmovsqd_y_r_hi", "vpmovsqd %ymm17, %xmm16", "62a27e2825c8", "refuses"),
    ("Z3-C7:vpmovsqd_y_m_hi", "vpmovsqd %ymm17, (%rbx)", "62e27e28250b", "refuses"),
    ("Z3-C7:vpmovsqd_z_r", "vpmovsqd %zmm1, %ymm0", "62f27e4825c8", "refuses"),
    ("Z3-C7:vpmovsqd_z_m", "vpmovsqd %zmm1, (%rbx)", "62f27e48250b", "refuses"),
    ("Z3-C7:vpmovsqd_z_r_hi", "vpmovsqd %zmm17, %ymm16", "62a27e4825c8", "refuses"),
    ("Z3-C7:vpmovsqd_z_m_hi", "vpmovsqd %zmm17, (%rbx)", "62e27e48250b", "refuses"),
    ("Z3-C7:vpmovuswb_x_r", "vpmovuswb %xmm1, %xmm0", "62f27e0810c8", "refuses"),
    ("Z3-C7:vpmovuswb_x_m", "vpmovuswb %xmm1, (%rbx)", "62f27e08100b", "refuses"),
    ("Z3-C7:vpmovuswb_x_r_hi", "vpmovuswb %xmm17, %xmm16", "62a27e0810c8", "refuses"),
    ("Z3-C7:vpmovuswb_x_m_hi", "vpmovuswb %xmm17, (%rbx)", "62e27e08100b", "refuses"),
    ("Z3-C7:vpmovuswb_y_r", "vpmovuswb %ymm1, %xmm0", "62f27e2810c8", "refuses"),
    ("Z3-C7:vpmovuswb_y_m", "vpmovuswb %ymm1, (%rbx)", "62f27e28100b", "refuses"),
    ("Z3-C7:vpmovuswb_y_r_hi", "vpmovuswb %ymm17, %xmm16", "62a27e2810c8", "refuses"),
    ("Z3-C7:vpmovuswb_y_m_hi", "vpmovuswb %ymm17, (%rbx)", "62e27e28100b", "refuses"),
    ("Z3-C7:vpmovuswb_z_r", "vpmovuswb %zmm1, %ymm0", "62f27e4810c8", "refuses"),
    ("Z3-C7:vpmovuswb_z_m", "vpmovuswb %zmm1, (%rbx)", "62f27e48100b", "refuses"),
    ("Z3-C7:vpmovuswb_z_r_hi", "vpmovuswb %zmm17, %ymm16", "62a27e4810c8", "refuses"),
    ("Z3-C7:vpmovuswb_z_m_hi", "vpmovuswb %zmm17, (%rbx)", "62e27e48100b", "refuses"),
    ("Z3-C7:vpmovusdb_x_r", "vpmovusdb %xmm1, %xmm0", "62f27e0811c8", "refuses"),
    ("Z3-C7:vpmovusdb_x_m", "vpmovusdb %xmm1, (%rbx)", "62f27e08110b", "refuses"),
    ("Z3-C7:vpmovusdb_x_r_hi", "vpmovusdb %xmm17, %xmm16", "62a27e0811c8", "refuses"),
    ("Z3-C7:vpmovusdb_x_m_hi", "vpmovusdb %xmm17, (%rbx)", "62e27e08110b", "refuses"),
    ("Z3-C7:vpmovusdb_y_r", "vpmovusdb %ymm1, %xmm0", "62f27e2811c8", "refuses"),
    ("Z3-C7:vpmovusdb_y_m", "vpmovusdb %ymm1, (%rbx)", "62f27e28110b", "refuses"),
    ("Z3-C7:vpmovusdb_y_r_hi", "vpmovusdb %ymm17, %xmm16", "62a27e2811c8", "refuses"),
    ("Z3-C7:vpmovusdb_y_m_hi", "vpmovusdb %ymm17, (%rbx)", "62e27e28110b", "refuses"),
    ("Z3-C7:vpmovusdb_z_r", "vpmovusdb %zmm1, %xmm0", "62f27e4811c8", "refuses"),
    ("Z3-C7:vpmovusdb_z_m", "vpmovusdb %zmm1, (%rbx)", "62f27e48110b", "refuses"),
    ("Z3-C7:vpmovusdb_z_r_hi", "vpmovusdb %zmm17, %xmm16", "62a27e4811c8", "refuses"),
    ("Z3-C7:vpmovusdb_z_m_hi", "vpmovusdb %zmm17, (%rbx)", "62e27e48110b", "refuses"),
    ("Z3-C7:vpmovusqb_x_r", "vpmovusqb %xmm1, %xmm0", "62f27e0812c8", "refuses"),
    ("Z3-C7:vpmovusqb_x_m", "vpmovusqb %xmm1, (%rbx)", "62f27e08120b", "refuses"),
    ("Z3-C7:vpmovusqb_x_r_hi", "vpmovusqb %xmm17, %xmm16", "62a27e0812c8", "refuses"),
    ("Z3-C7:vpmovusqb_x_m_hi", "vpmovusqb %xmm17, (%rbx)", "62e27e08120b", "refuses"),
    ("Z3-C7:vpmovusqb_y_r", "vpmovusqb %ymm1, %xmm0", "62f27e2812c8", "refuses"),
    ("Z3-C7:vpmovusqb_y_m", "vpmovusqb %ymm1, (%rbx)", "62f27e28120b", "refuses"),
    ("Z3-C7:vpmovusqb_y_r_hi", "vpmovusqb %ymm17, %xmm16", "62a27e2812c8", "refuses"),
    ("Z3-C7:vpmovusqb_y_m_hi", "vpmovusqb %ymm17, (%rbx)", "62e27e28120b", "refuses"),
    ("Z3-C7:vpmovusqb_z_r", "vpmovusqb %zmm1, %xmm0", "62f27e4812c8", "refuses"),
    ("Z3-C7:vpmovusqb_z_m", "vpmovusqb %zmm1, (%rbx)", "62f27e48120b", "refuses"),
    ("Z3-C7:vpmovusqb_z_r_hi", "vpmovusqb %zmm17, %xmm16", "62a27e4812c8", "refuses"),
    ("Z3-C7:vpmovusqb_z_m_hi", "vpmovusqb %zmm17, (%rbx)", "62e27e48120b", "refuses"),
    ("Z3-C7:vpmovusdw_x_r", "vpmovusdw %xmm1, %xmm0", "62f27e0813c8", "refuses"),
    ("Z3-C7:vpmovusdw_x_m", "vpmovusdw %xmm1, (%rbx)", "62f27e08130b", "refuses"),
    ("Z3-C7:vpmovusdw_x_r_hi", "vpmovusdw %xmm17, %xmm16", "62a27e0813c8", "refuses"),
    ("Z3-C7:vpmovusdw_x_m_hi", "vpmovusdw %xmm17, (%rbx)", "62e27e08130b", "refuses"),
    ("Z3-C7:vpmovusdw_y_r", "vpmovusdw %ymm1, %xmm0", "62f27e2813c8", "refuses"),
    ("Z3-C7:vpmovusdw_y_m", "vpmovusdw %ymm1, (%rbx)", "62f27e28130b", "refuses"),
    ("Z3-C7:vpmovusdw_y_r_hi", "vpmovusdw %ymm17, %xmm16", "62a27e2813c8", "refuses"),
    ("Z3-C7:vpmovusdw_y_m_hi", "vpmovusdw %ymm17, (%rbx)", "62e27e28130b", "refuses"),
    ("Z3-C7:vpmovusdw_z_r", "vpmovusdw %zmm1, %ymm0", "62f27e4813c8", "refuses"),
    ("Z3-C7:vpmovusdw_z_m", "vpmovusdw %zmm1, (%rbx)", "62f27e48130b", "refuses"),
    ("Z3-C7:vpmovusdw_z_r_hi", "vpmovusdw %zmm17, %ymm16", "62a27e4813c8", "refuses"),
    ("Z3-C7:vpmovusdw_z_m_hi", "vpmovusdw %zmm17, (%rbx)", "62e27e48130b", "refuses"),
    ("Z3-C7:vpmovusqw_x_r", "vpmovusqw %xmm1, %xmm0", "62f27e0814c8", "refuses"),
    ("Z3-C7:vpmovusqw_x_m", "vpmovusqw %xmm1, (%rbx)", "62f27e08140b", "refuses"),
    ("Z3-C7:vpmovusqw_x_r_hi", "vpmovusqw %xmm17, %xmm16", "62a27e0814c8", "refuses"),
    ("Z3-C7:vpmovusqw_x_m_hi", "vpmovusqw %xmm17, (%rbx)", "62e27e08140b", "refuses"),
    ("Z3-C7:vpmovusqw_y_r", "vpmovusqw %ymm1, %xmm0", "62f27e2814c8", "refuses"),
    ("Z3-C7:vpmovusqw_y_m", "vpmovusqw %ymm1, (%rbx)", "62f27e28140b", "refuses"),
    ("Z3-C7:vpmovusqw_y_r_hi", "vpmovusqw %ymm17, %xmm16", "62a27e2814c8", "refuses"),
    ("Z3-C7:vpmovusqw_y_m_hi", "vpmovusqw %ymm17, (%rbx)", "62e27e28140b", "refuses"),
    ("Z3-C7:vpmovusqw_z_r", "vpmovusqw %zmm1, %xmm0", "62f27e4814c8", "refuses"),
    ("Z3-C7:vpmovusqw_z_m", "vpmovusqw %zmm1, (%rbx)", "62f27e48140b", "refuses"),
    ("Z3-C7:vpmovusqw_z_r_hi", "vpmovusqw %zmm17, %xmm16", "62a27e4814c8", "refuses"),
    ("Z3-C7:vpmovusqw_z_m_hi", "vpmovusqw %zmm17, (%rbx)", "62e27e48140b", "refuses"),
    ("Z3-C7:vpmovusqd_x_r", "vpmovusqd %xmm1, %xmm0", "62f27e0815c8", "refuses"),
    ("Z3-C7:vpmovusqd_x_m", "vpmovusqd %xmm1, (%rbx)", "62f27e08150b", "refuses"),
    ("Z3-C7:vpmovusqd_x_r_hi", "vpmovusqd %xmm17, %xmm16", "62a27e0815c8", "refuses"),
    ("Z3-C7:vpmovusqd_x_m_hi", "vpmovusqd %xmm17, (%rbx)", "62e27e08150b", "refuses"),
    ("Z3-C7:vpmovusqd_y_r", "vpmovusqd %ymm1, %xmm0", "62f27e2815c8", "refuses"),
    ("Z3-C7:vpmovusqd_y_m", "vpmovusqd %ymm1, (%rbx)", "62f27e28150b", "refuses"),
    ("Z3-C7:vpmovusqd_y_r_hi", "vpmovusqd %ymm17, %xmm16", "62a27e2815c8", "refuses"),
    ("Z3-C7:vpmovusqd_y_m_hi", "vpmovusqd %ymm17, (%rbx)", "62e27e28150b", "refuses"),
    ("Z3-C7:vpmovusqd_z_r", "vpmovusqd %zmm1, %ymm0", "62f27e4815c8", "refuses"),
    ("Z3-C7:vpmovusqd_z_m", "vpmovusqd %zmm1, (%rbx)", "62f27e48150b", "refuses"),
    ("Z3-C7:vpmovusqd_z_r_hi", "vpmovusqd %zmm17, %ymm16", "62a27e4815c8", "refuses"),
    ("Z3-C7:vpmovusqd_z_m_hi", "vpmovusqd %zmm17, (%rbx)", "62e27e48150b", "refuses"),
    # ⭐ Z3-C8 (D534 P1): the EVEX variable word shifts and the immediate rotates, every (spelling, length, shape) cell
    # at registers 0-15 and 16-31, the rotates from a register and from memory (all seven are EVEX-only, so no `{evex}`
    # is needed); x86isa implements no EVEX encoding (D481 §1).
    ("Z3-C8:vpsrlvw_x_r", "vpsrlvw %xmm2, %xmm1, %xmm0", "62f2f50810c2", "refuses"),
    ("Z3-C8:vpsrlvw_x_r_hi", "vpsrlvw %xmm18, %xmm17, %xmm16", "62a2f50010c2", "refuses"),
    ("Z3-C8:vpsrlvw_y_r", "vpsrlvw %ymm2, %ymm1, %ymm0", "62f2f52810c2", "refuses"),
    ("Z3-C8:vpsrlvw_y_r_hi", "vpsrlvw %ymm18, %ymm17, %ymm16", "62a2f52010c2", "refuses"),
    ("Z3-C8:vpsrlvw_z_r", "vpsrlvw %zmm2, %zmm1, %zmm0", "62f2f54810c2", "refuses"),
    ("Z3-C8:vpsrlvw_z_r_hi", "vpsrlvw %zmm18, %zmm17, %zmm16", "62a2f54010c2", "refuses"),
    ("Z3-C8:vpsravw_x_r", "vpsravw %xmm2, %xmm1, %xmm0", "62f2f50811c2", "refuses"),
    ("Z3-C8:vpsravw_x_r_hi", "vpsravw %xmm18, %xmm17, %xmm16", "62a2f50011c2", "refuses"),
    ("Z3-C8:vpsravw_y_r", "vpsravw %ymm2, %ymm1, %ymm0", "62f2f52811c2", "refuses"),
    ("Z3-C8:vpsravw_y_r_hi", "vpsravw %ymm18, %ymm17, %ymm16", "62a2f52011c2", "refuses"),
    ("Z3-C8:vpsravw_z_r", "vpsravw %zmm2, %zmm1, %zmm0", "62f2f54811c2", "refuses"),
    ("Z3-C8:vpsravw_z_r_hi", "vpsravw %zmm18, %zmm17, %zmm16", "62a2f54011c2", "refuses"),
    ("Z3-C8:vpsllvw_x_r", "vpsllvw %xmm2, %xmm1, %xmm0", "62f2f50812c2", "refuses"),
    ("Z3-C8:vpsllvw_x_r_hi", "vpsllvw %xmm18, %xmm17, %xmm16", "62a2f50012c2", "refuses"),
    ("Z3-C8:vpsllvw_y_r", "vpsllvw %ymm2, %ymm1, %ymm0", "62f2f52812c2", "refuses"),
    ("Z3-C8:vpsllvw_y_r_hi", "vpsllvw %ymm18, %ymm17, %ymm16", "62a2f52012c2", "refuses"),
    ("Z3-C8:vpsllvw_z_r", "vpsllvw %zmm2, %zmm1, %zmm0", "62f2f54812c2", "refuses"),
    ("Z3-C8:vpsllvw_z_r_hi", "vpsllvw %zmm18, %zmm17, %zmm16", "62a2f54012c2", "refuses"),
    ("Z3-C8:vprold_x_r", "vprold $0x10, %xmm1, %xmm0", "62f17d0872c910", "refuses"),
    ("Z3-C8:vprold_x_r_hi", "vprold $0x10, %xmm17, %xmm16", "62b17d0072c910", "refuses"),
    ("Z3-C8:vprold_x_m", "vprold $0x10, (%rbx), %xmm0", "62f17d08720b10", "refuses"),
    ("Z3-C8:vprold_x_m_hi", "vprold $0x10, (%rbx), %xmm16", "62f17d00720b10", "refuses"),
    ("Z3-C8:vprold_y_r", "vprold $0x10, %ymm1, %ymm0", "62f17d2872c910", "refuses"),
    ("Z3-C8:vprold_y_r_hi", "vprold $0x10, %ymm17, %ymm16", "62b17d2072c910", "refuses"),
    ("Z3-C8:vprold_y_m", "vprold $0x10, (%rbx), %ymm0", "62f17d28720b10", "refuses"),
    ("Z3-C8:vprold_y_m_hi", "vprold $0x10, (%rbx), %ymm16", "62f17d20720b10", "refuses"),
    ("Z3-C8:vprold_z_r", "vprold $0x10, %zmm1, %zmm0", "62f17d4872c910", "refuses"),
    ("Z3-C8:vprold_z_r_hi", "vprold $0x10, %zmm17, %zmm16", "62b17d4072c910", "refuses"),
    ("Z3-C8:vprold_z_m", "vprold $0x10, (%rbx), %zmm0", "62f17d48720b10", "refuses"),
    ("Z3-C8:vprold_z_m_hi", "vprold $0x10, (%rbx), %zmm16", "62f17d40720b10", "refuses"),
    ("Z3-C8:vprord_x_r", "vprord $0x10, %xmm1, %xmm0", "62f17d0872c110", "refuses"),
    ("Z3-C8:vprord_x_r_hi", "vprord $0x10, %xmm17, %xmm16", "62b17d0072c110", "refuses"),
    ("Z3-C8:vprord_x_m", "vprord $0x10, (%rbx), %xmm0", "62f17d08720310", "refuses"),
    ("Z3-C8:vprord_x_m_hi", "vprord $0x10, (%rbx), %xmm16", "62f17d00720310", "refuses"),
    ("Z3-C8:vprord_y_r", "vprord $0x10, %ymm1, %ymm0", "62f17d2872c110", "refuses"),
    ("Z3-C8:vprord_y_r_hi", "vprord $0x10, %ymm17, %ymm16", "62b17d2072c110", "refuses"),
    ("Z3-C8:vprord_y_m", "vprord $0x10, (%rbx), %ymm0", "62f17d28720310", "refuses"),
    ("Z3-C8:vprord_y_m_hi", "vprord $0x10, (%rbx), %ymm16", "62f17d20720310", "refuses"),
    ("Z3-C8:vprord_z_r", "vprord $0x10, %zmm1, %zmm0", "62f17d4872c110", "refuses"),
    ("Z3-C8:vprord_z_r_hi", "vprord $0x10, %zmm17, %zmm16", "62b17d4072c110", "refuses"),
    ("Z3-C8:vprord_z_m", "vprord $0x10, (%rbx), %zmm0", "62f17d48720310", "refuses"),
    ("Z3-C8:vprord_z_m_hi", "vprord $0x10, (%rbx), %zmm16", "62f17d40720310", "refuses"),
    ("Z3-C8:vprolq_x_r", "vprolq $0x10, %xmm1, %xmm0", "62f1fd0872c910", "refuses"),
    ("Z3-C8:vprolq_x_r_hi", "vprolq $0x10, %xmm17, %xmm16", "62b1fd0072c910", "refuses"),
    ("Z3-C8:vprolq_x_m", "vprolq $0x10, (%rbx), %xmm0", "62f1fd08720b10", "refuses"),
    ("Z3-C8:vprolq_x_m_hi", "vprolq $0x10, (%rbx), %xmm16", "62f1fd00720b10", "refuses"),
    ("Z3-C8:vprolq_y_r", "vprolq $0x10, %ymm1, %ymm0", "62f1fd2872c910", "refuses"),
    ("Z3-C8:vprolq_y_r_hi", "vprolq $0x10, %ymm17, %ymm16", "62b1fd2072c910", "refuses"),
    ("Z3-C8:vprolq_y_m", "vprolq $0x10, (%rbx), %ymm0", "62f1fd28720b10", "refuses"),
    ("Z3-C8:vprolq_y_m_hi", "vprolq $0x10, (%rbx), %ymm16", "62f1fd20720b10", "refuses"),
    ("Z3-C8:vprolq_z_r", "vprolq $0x10, %zmm1, %zmm0", "62f1fd4872c910", "refuses"),
    ("Z3-C8:vprolq_z_r_hi", "vprolq $0x10, %zmm17, %zmm16", "62b1fd4072c910", "refuses"),
    ("Z3-C8:vprolq_z_m", "vprolq $0x10, (%rbx), %zmm0", "62f1fd48720b10", "refuses"),
    ("Z3-C8:vprolq_z_m_hi", "vprolq $0x10, (%rbx), %zmm16", "62f1fd40720b10", "refuses"),
    ("Z3-C8:vprorq_x_r", "vprorq $0x10, %xmm1, %xmm0", "62f1fd0872c110", "refuses"),
    ("Z3-C8:vprorq_x_r_hi", "vprorq $0x10, %xmm17, %xmm16", "62b1fd0072c110", "refuses"),
    ("Z3-C8:vprorq_x_m", "vprorq $0x10, (%rbx), %xmm0", "62f1fd08720310", "refuses"),
    ("Z3-C8:vprorq_x_m_hi", "vprorq $0x10, (%rbx), %xmm16", "62f1fd00720310", "refuses"),
    ("Z3-C8:vprorq_y_r", "vprorq $0x10, %ymm1, %ymm0", "62f1fd2872c110", "refuses"),
    ("Z3-C8:vprorq_y_r_hi", "vprorq $0x10, %ymm17, %ymm16", "62b1fd2072c110", "refuses"),
    ("Z3-C8:vprorq_y_m", "vprorq $0x10, (%rbx), %ymm0", "62f1fd28720310", "refuses"),
    ("Z3-C8:vprorq_y_m_hi", "vprorq $0x10, (%rbx), %ymm16", "62f1fd20720310", "refuses"),
    ("Z3-C8:vprorq_z_r", "vprorq $0x10, %zmm1, %zmm0", "62f1fd4872c110", "refuses"),
    ("Z3-C8:vprorq_z_r_hi", "vprorq $0x10, %zmm17, %zmm16", "62b1fd4072c110", "refuses"),
    ("Z3-C8:vprorq_z_m", "vprorq $0x10, (%rbx), %zmm0", "62f1fd48720310", "refuses"),
    ("Z3-C8:vprorq_z_m_hi", "vprorq $0x10, (%rbx), %zmm16", "62f1fd40720310", "refuses"),
    # ⭐ Z3-C11a (D536 P1): the quadword low multiply and the multishift, every (spelling, length, shape) cell at
    # registers 0-15 and 16-31, register and memory sources (both EVEX-only); x86isa implements no EVEX encoding.
    ("Z3-C11a:vpmullq_x_r", "vpmullq %xmm2, %xmm1, %xmm0", "62f2f50840c2", "refuses"),
    ("Z3-C11a:vpmullq_x_r_hi", "vpmullq %xmm18, %xmm17, %xmm16", "62a2f50040c2", "refuses"),
    ("Z3-C11a:vpmullq_x_m", "vpmullq (%rbx), %xmm1, %xmm0", "62f2f5084003", "refuses"),
    ("Z3-C11a:vpmullq_x_m_hi", "vpmullq (%rbx), %xmm17, %xmm16", "62e2f5004003", "refuses"),
    ("Z3-C11a:vpmullq_y_r", "vpmullq %ymm2, %ymm1, %ymm0", "62f2f52840c2", "refuses"),
    ("Z3-C11a:vpmullq_y_r_hi", "vpmullq %ymm18, %ymm17, %ymm16", "62a2f52040c2", "refuses"),
    ("Z3-C11a:vpmullq_y_m", "vpmullq (%rbx), %ymm1, %ymm0", "62f2f5284003", "refuses"),
    ("Z3-C11a:vpmullq_y_m_hi", "vpmullq (%rbx), %ymm17, %ymm16", "62e2f5204003", "refuses"),
    ("Z3-C11a:vpmullq_z_r", "vpmullq %zmm2, %zmm1, %zmm0", "62f2f54840c2", "refuses"),
    ("Z3-C11a:vpmullq_z_r_hi", "vpmullq %zmm18, %zmm17, %zmm16", "62a2f54040c2", "refuses"),
    ("Z3-C11a:vpmullq_z_m", "vpmullq (%rbx), %zmm1, %zmm0", "62f2f5484003", "refuses"),
    ("Z3-C11a:vpmullq_z_m_hi", "vpmullq (%rbx), %zmm17, %zmm16", "62e2f5404003", "refuses"),
    ("Z3-C11a:vpmultishiftqb_x_r", "vpmultishiftqb %xmm2, %xmm1, %xmm0", "62f2f50883c2", "refuses"),
    ("Z3-C11a:vpmultishiftqb_x_r_hi", "vpmultishiftqb %xmm18, %xmm17, %xmm16", "62a2f50083c2", "refuses"),
    ("Z3-C11a:vpmultishiftqb_x_m", "vpmultishiftqb (%rbx), %xmm1, %xmm0", "62f2f5088303", "refuses"),
    ("Z3-C11a:vpmultishiftqb_x_m_hi", "vpmultishiftqb (%rbx), %xmm17, %xmm16", "62e2f5008303", "refuses"),
    ("Z3-C11a:vpmultishiftqb_y_r", "vpmultishiftqb %ymm2, %ymm1, %ymm0", "62f2f52883c2", "refuses"),
    ("Z3-C11a:vpmultishiftqb_y_r_hi", "vpmultishiftqb %ymm18, %ymm17, %ymm16", "62a2f52083c2", "refuses"),
    ("Z3-C11a:vpmultishiftqb_y_m", "vpmultishiftqb (%rbx), %ymm1, %ymm0", "62f2f5288303", "refuses"),
    ("Z3-C11a:vpmultishiftqb_y_m_hi", "vpmultishiftqb (%rbx), %ymm17, %ymm16", "62e2f5208303", "refuses"),
    ("Z3-C11a:vpmultishiftqb_z_r", "vpmultishiftqb %zmm2, %zmm1, %zmm0", "62f2f54883c2", "refuses"),
    ("Z3-C11a:vpmultishiftqb_z_r_hi", "vpmultishiftqb %zmm18, %zmm17, %zmm16", "62a2f54083c2", "refuses"),
    ("Z3-C11a:vpmultishiftqb_z_m", "vpmultishiftqb (%rbx), %zmm1, %zmm0", "62f2f5488303", "refuses"),
    ("Z3-C11a:vpmultishiftqb_z_m_hi", "vpmultishiftqb (%rbx), %zmm17, %zmm16", "62e2f5408303", "refuses"),
    # ⭐ Z3-C11b (D537 P1): the GF(2) affine transform, every (length, shape) cell at registers 0-15 (`{evex}` at
    # xmm/ymm, where clang would choose VEX) and 16-31, register and memory sources, imm8 0 (the corpus's); x86isa
    # implements no EVEX encoding.
    ("Z3-C11b:vgf2p8affineqb_x_r", "{evex} vgf2p8affineqb $0x0, %xmm2, %xmm1, %xmm0", "62f3f508cec200", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_x_r_hi", "vgf2p8affineqb $0x0, %xmm18, %xmm17, %xmm16", "62a3f500cec200", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_x_m", "{evex} vgf2p8affineqb $0x0, (%rbx), %xmm1, %xmm0", "62f3f508ce0300", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_x_m_hi", "vgf2p8affineqb $0x0, (%rbx), %xmm17, %xmm16", "62e3f500ce0300", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_y_r", "{evex} vgf2p8affineqb $0x0, %ymm2, %ymm1, %ymm0", "62f3f528cec200", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_y_r_hi", "vgf2p8affineqb $0x0, %ymm18, %ymm17, %ymm16", "62a3f520cec200", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_y_m", "{evex} vgf2p8affineqb $0x0, (%rbx), %ymm1, %ymm0", "62f3f528ce0300", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_y_m_hi", "vgf2p8affineqb $0x0, (%rbx), %ymm17, %ymm16", "62e3f520ce0300", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_z_r", "vgf2p8affineqb $0x0, %zmm2, %zmm1, %zmm0", "62f3f548cec200", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_z_r_hi", "vgf2p8affineqb $0x0, %zmm18, %zmm17, %zmm16", "62a3f540cec200", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_z_m", "vgf2p8affineqb $0x0, (%rbx), %zmm1, %zmm0", "62f3f548ce0300", "refuses"),
    ("Z3-C11b:vgf2p8affineqb_z_m_hi", "vgf2p8affineqb $0x0, (%rbx), %zmm17, %zmm16", "62e3f540ce0300", "refuses"),
    # ⭐ Z3-C11c (D538 P1): the conflict detection and the leading-zero count, every (spelling, length, shape) cell at
    # registers 0-15 and 16-31, register and memory sources (both EVEX-only); x86isa implements no EVEX encoding.
    ("Z3-C11c:vpconflictd_x_r", "vpconflictd %xmm1, %xmm0", "62f27d08c4c1", "refuses"),
    ("Z3-C11c:vpconflictd_x_r_hi", "vpconflictd %xmm17, %xmm16", "62a27d08c4c1", "refuses"),
    ("Z3-C11c:vpconflictd_x_m", "vpconflictd (%rbx), %xmm0", "62f27d08c403", "refuses"),
    ("Z3-C11c:vpconflictd_x_m_hi", "vpconflictd (%rbx), %xmm16", "62e27d08c403", "refuses"),
    ("Z3-C11c:vpconflictd_y_r", "vpconflictd %ymm1, %ymm0", "62f27d28c4c1", "refuses"),
    ("Z3-C11c:vpconflictd_y_r_hi", "vpconflictd %ymm17, %ymm16", "62a27d28c4c1", "refuses"),
    ("Z3-C11c:vpconflictd_y_m", "vpconflictd (%rbx), %ymm0", "62f27d28c403", "refuses"),
    ("Z3-C11c:vpconflictd_y_m_hi", "vpconflictd (%rbx), %ymm16", "62e27d28c403", "refuses"),
    ("Z3-C11c:vpconflictd_z_r", "vpconflictd %zmm1, %zmm0", "62f27d48c4c1", "refuses"),
    ("Z3-C11c:vpconflictd_z_r_hi", "vpconflictd %zmm17, %zmm16", "62a27d48c4c1", "refuses"),
    ("Z3-C11c:vpconflictd_z_m", "vpconflictd (%rbx), %zmm0", "62f27d48c403", "refuses"),
    ("Z3-C11c:vpconflictd_z_m_hi", "vpconflictd (%rbx), %zmm16", "62e27d48c403", "refuses"),
    ("Z3-C11c:vplzcntd_x_r", "vplzcntd %xmm1, %xmm0", "62f27d0844c1", "refuses"),
    ("Z3-C11c:vplzcntd_x_r_hi", "vplzcntd %xmm17, %xmm16", "62a27d0844c1", "refuses"),
    ("Z3-C11c:vplzcntd_x_m", "vplzcntd (%rbx), %xmm0", "62f27d084403", "refuses"),
    ("Z3-C11c:vplzcntd_x_m_hi", "vplzcntd (%rbx), %xmm16", "62e27d084403", "refuses"),
    ("Z3-C11c:vplzcntd_y_r", "vplzcntd %ymm1, %ymm0", "62f27d2844c1", "refuses"),
    ("Z3-C11c:vplzcntd_y_r_hi", "vplzcntd %ymm17, %ymm16", "62a27d2844c1", "refuses"),
    ("Z3-C11c:vplzcntd_y_m", "vplzcntd (%rbx), %ymm0", "62f27d284403", "refuses"),
    ("Z3-C11c:vplzcntd_y_m_hi", "vplzcntd (%rbx), %ymm16", "62e27d284403", "refuses"),
    ("Z3-C11c:vplzcntd_z_r", "vplzcntd %zmm1, %zmm0", "62f27d4844c1", "refuses"),
    ("Z3-C11c:vplzcntd_z_r_hi", "vplzcntd %zmm17, %zmm16", "62a27d4844c1", "refuses"),
    ("Z3-C11c:vplzcntd_z_m", "vplzcntd (%rbx), %zmm0", "62f27d484403", "refuses"),
    ("Z3-C11c:vplzcntd_z_m_hi", "vplzcntd (%rbx), %zmm16", "62e27d484403", "refuses"),
    # ⭐ Z3-C9 (D540 P1): the quadword alignment, every (length, shape) cell at registers 0-15 and 16-31, register and
    # memory sources (EVEX-only, no VEX spelling), a SHIFT inside each length's field; x86isa implements no EVEX encoding.
    ("Z3-C9:valignq_x_r", "valignq $0x1, %xmm2, %xmm1, %xmm0", "62f3f50803c201", "refuses"),
    ("Z3-C9:valignq_x_r_hi", "valignq $0x1, %xmm18, %xmm17, %xmm16", "62a3f50003c201", "refuses"),
    ("Z3-C9:valignq_x_m", "valignq $0x1, (%rbx), %xmm1, %xmm0", "62f3f508030301", "refuses"),
    ("Z3-C9:valignq_x_m_hi", "valignq $0x1, (%rbx), %xmm17, %xmm16", "62e3f500030301", "refuses"),
    ("Z3-C9:valignq_y_r", "valignq $0x3, %ymm2, %ymm1, %ymm0", "62f3f52803c203", "refuses"),
    ("Z3-C9:valignq_y_r_hi", "valignq $0x3, %ymm18, %ymm17, %ymm16", "62a3f52003c203", "refuses"),
    ("Z3-C9:valignq_y_m", "valignq $0x3, (%rbx), %ymm1, %ymm0", "62f3f528030303", "refuses"),
    ("Z3-C9:valignq_y_m_hi", "valignq $0x3, (%rbx), %ymm17, %ymm16", "62e3f520030303", "refuses"),
    ("Z3-C9:valignq_z_r", "valignq $0x6, %zmm2, %zmm1, %zmm0", "62f3f54803c206", "refuses"),
    ("Z3-C9:valignq_z_r_hi", "valignq $0x6, %zmm18, %zmm17, %zmm16", "62a3f54003c206", "refuses"),
    ("Z3-C9:valignq_z_m", "valignq $0x6, (%rbx), %zmm1, %zmm0", "62f3f548030306", "refuses"),
    ("Z3-C9:valignq_z_m_hi", "valignq $0x6, (%rbx), %zmm17, %zmm16", "62e3f540030306", "refuses"),
    # ⭐ Z3-C10a (D542 P1): the round-to-scale at scale 0, every (length, shape) cell at registers 0-15 and 16-31, register
    # and memory sources (EVEX-only); x86isa implements no EVEX encoding.
    ("Z3-C10a:vrndscalepd_x_r", "vrndscalepd $0x8, %xmm1, %xmm0", "62f3fd0809c108", "refuses"),
    ("Z3-C10a:vrndscalepd_x_r_hi", "vrndscalepd $0x8, %xmm17, %xmm16", "62a3fd0809c108", "refuses"),
    ("Z3-C10a:vrndscalepd_x_m", "vrndscalepd $0x8, (%rbx), %xmm0", "62f3fd08090308", "refuses"),
    ("Z3-C10a:vrndscalepd_x_m_hi", "vrndscalepd $0x8, (%rbx), %xmm16", "62e3fd08090308", "refuses"),
    ("Z3-C10a:vrndscalepd_y_r", "vrndscalepd $0xc, %ymm1, %ymm0", "62f3fd2809c10c", "refuses"),
    ("Z3-C10a:vrndscalepd_y_r_hi", "vrndscalepd $0xc, %ymm17, %ymm16", "62a3fd2809c10c", "refuses"),
    ("Z3-C10a:vrndscalepd_y_m", "vrndscalepd $0xc, (%rbx), %ymm0", "62f3fd2809030c", "refuses"),
    ("Z3-C10a:vrndscalepd_y_m_hi", "vrndscalepd $0xc, (%rbx), %ymm16", "62e3fd2809030c", "refuses"),
    ("Z3-C10a:vrndscalepd_z_r", "vrndscalepd $0x8, %zmm1, %zmm0", "62f3fd4809c108", "refuses"),
    ("Z3-C10a:vrndscalepd_z_r_hi", "vrndscalepd $0x8, %zmm17, %zmm16", "62a3fd4809c108", "refuses"),
    ("Z3-C10a:vrndscalepd_z_m", "vrndscalepd $0x8, (%rbx), %zmm0", "62f3fd48090308", "refuses"),
    ("Z3-C10a:vrndscalepd_z_m_hi", "vrndscalepd $0x8, (%rbx), %zmm16", "62e3fd48090308", "refuses"),
    # ⭐ Z2-8 (D584): VGETEXPPS/PD, every length at registers 0-15 and 16-31, register and memory sources, and the three
    # `{sae}` spellings in demand; the bytes clang's. x86isa implements no EVEX encoding.
    ("Z2-8:vgetexpps_x_r", "vgetexpps %xmm1, %xmm0", "62f27d0842c1", "refuses"),
    ("Z2-8:vgetexpps_x_r_hi", "vgetexpps %xmm17, %xmm16", "62a27d0842c1", "refuses"),
    ("Z2-8:vgetexpps_x_m", "vgetexpps (%rbx), %xmm0", "62f27d084203", "refuses"),
    ("Z2-8:vgetexpps_x_m_hi", "vgetexpps (%rbx), %xmm16", "62e27d084203", "refuses"),
    ("Z2-8:vgetexpps_y_r", "vgetexpps %ymm1, %ymm0", "62f27d2842c1", "refuses"),
    ("Z2-8:vgetexpps_y_r_hi", "vgetexpps %ymm17, %ymm16", "62a27d2842c1", "refuses"),
    ("Z2-8:vgetexpps_y_m", "vgetexpps (%rbx), %ymm0", "62f27d284203", "refuses"),
    ("Z2-8:vgetexpps_y_m_hi", "vgetexpps (%rbx), %ymm16", "62e27d284203", "refuses"),
    ("Z2-8:vgetexpps_z_r", "vgetexpps %zmm1, %zmm0", "62f27d4842c1", "refuses"),
    ("Z2-8:vgetexpps_z_r_hi", "vgetexpps %zmm17, %zmm16", "62a27d4842c1", "refuses"),
    ("Z2-8:vgetexpps_z_m", "vgetexpps (%rbx), %zmm0", "62f27d484203", "refuses"),
    ("Z2-8:vgetexpps_z_m_hi", "vgetexpps (%rbx), %zmm16", "62e27d484203", "refuses"),
    ("Z2-8:vgetexpps_z_sae", "vgetexpps {sae}, %zmm1, %zmm0", "62f27d1842c1", "refuses"),
    ("Z2-8:vgetexppd_x_r", "vgetexppd %xmm1, %xmm0", "62f2fd0842c1", "refuses"),
    ("Z2-8:vgetexppd_x_r_hi", "vgetexppd %xmm17, %xmm16", "62a2fd0842c1", "refuses"),
    ("Z2-8:vgetexppd_x_m", "vgetexppd (%rbx), %xmm0", "62f2fd084203", "refuses"),
    ("Z2-8:vgetexppd_x_m_hi", "vgetexppd (%rbx), %xmm16", "62e2fd084203", "refuses"),
    ("Z2-8:vgetexppd_y_r", "vgetexppd %ymm1, %ymm0", "62f2fd2842c1", "refuses"),
    ("Z2-8:vgetexppd_y_r_hi", "vgetexppd %ymm17, %ymm16", "62a2fd2842c1", "refuses"),
    ("Z2-8:vgetexppd_y_m", "vgetexppd (%rbx), %ymm0", "62f2fd284203", "refuses"),
    ("Z2-8:vgetexppd_y_m_hi", "vgetexppd (%rbx), %ymm16", "62e2fd284203", "refuses"),
    ("Z2-8:vgetexppd_z_r", "vgetexppd %zmm1, %zmm0", "62f2fd4842c1", "refuses"),
    ("Z2-8:vgetexppd_z_r_hi", "vgetexppd %zmm17, %zmm16", "62a2fd4842c1", "refuses"),
    ("Z2-8:vgetexppd_z_m", "vgetexppd (%rbx), %zmm0", "62f2fd484203", "refuses"),
    ("Z2-8:vgetexppd_z_m_hi", "vgetexppd (%rbx), %zmm16", "62e2fd484203", "refuses"),
    ("Z2-8:vgetexppd_z_sae", "vgetexppd {sae}, %zmm1, %zmm0", "62f2fd1842c1", "refuses"),
    ("Z2-8:vcvtps2pd_z_sae", "vcvtps2pd {sae}, %ymm1, %zmm0", "62f17c185ac1", "refuses"),
    # ⭐ Z2-10 (D586): VMINPS/PD, VMAXPS/PD and VGETMANTPS/PD, every length at registers 0-15 and 16-31, register and memory sources, and
    # the six `{sae}` spellings in demand; the bytes clang's. x86isa implements no EVEX encoding.
    ("Z2-10:vminps_x_r", "{evex} vminps %xmm2, %xmm1, %xmm0", "62f174085dc2", "refuses"),
    ("Z2-10:vminps_x_m", "{evex} vminps (%rbx), %xmm1, %xmm0", "62f174085d03", "refuses"),
    ("Z2-10:vminps_x_r_hi", "vminps %xmm18, %xmm17, %xmm16", "62a174005dc2", "refuses"),
    ("Z2-10:vminps_x_m_hi", "vminps (%rbx), %xmm17, %xmm16", "62e174005d03", "refuses"),
    ("Z2-10:vminps_y_r", "{evex} vminps %ymm2, %ymm1, %ymm0", "62f174285dc2", "refuses"),
    ("Z2-10:vminps_y_m", "{evex} vminps (%rbx), %ymm1, %ymm0", "62f174285d03", "refuses"),
    ("Z2-10:vminps_y_r_hi", "vminps %ymm18, %ymm17, %ymm16", "62a174205dc2", "refuses"),
    ("Z2-10:vminps_y_m_hi", "vminps (%rbx), %ymm17, %ymm16", "62e174205d03", "refuses"),
    ("Z2-10:vminps_z_r", "vminps %zmm2, %zmm1, %zmm0", "62f174485dc2", "refuses"),
    ("Z2-10:vminps_z_m", "vminps (%rbx), %zmm1, %zmm0", "62f174485d03", "refuses"),
    ("Z2-10:vminps_z_r_hi", "vminps %zmm18, %zmm17, %zmm16", "62a174405dc2", "refuses"),
    ("Z2-10:vminps_z_m_hi", "vminps (%rbx), %zmm17, %zmm16", "62e174405d03", "refuses"),
    ("Z2-10:vminps_z_sae", "vminps {sae}, %zmm2, %zmm1, %zmm0", "62f174185dc2", "refuses"),
    ("Z2-10:vminpd_x_r", "{evex} vminpd %xmm2, %xmm1, %xmm0", "62f1f5085dc2", "refuses"),
    ("Z2-10:vminpd_x_m", "{evex} vminpd (%rbx), %xmm1, %xmm0", "62f1f5085d03", "refuses"),
    ("Z2-10:vminpd_x_r_hi", "vminpd %xmm18, %xmm17, %xmm16", "62a1f5005dc2", "refuses"),
    ("Z2-10:vminpd_x_m_hi", "vminpd (%rbx), %xmm17, %xmm16", "62e1f5005d03", "refuses"),
    ("Z2-10:vminpd_y_r", "{evex} vminpd %ymm2, %ymm1, %ymm0", "62f1f5285dc2", "refuses"),
    ("Z2-10:vminpd_y_m", "{evex} vminpd (%rbx), %ymm1, %ymm0", "62f1f5285d03", "refuses"),
    ("Z2-10:vminpd_y_r_hi", "vminpd %ymm18, %ymm17, %ymm16", "62a1f5205dc2", "refuses"),
    ("Z2-10:vminpd_y_m_hi", "vminpd (%rbx), %ymm17, %ymm16", "62e1f5205d03", "refuses"),
    ("Z2-10:vminpd_z_r", "vminpd %zmm2, %zmm1, %zmm0", "62f1f5485dc2", "refuses"),
    ("Z2-10:vminpd_z_m", "vminpd (%rbx), %zmm1, %zmm0", "62f1f5485d03", "refuses"),
    ("Z2-10:vminpd_z_r_hi", "vminpd %zmm18, %zmm17, %zmm16", "62a1f5405dc2", "refuses"),
    ("Z2-10:vminpd_z_m_hi", "vminpd (%rbx), %zmm17, %zmm16", "62e1f5405d03", "refuses"),
    ("Z2-10:vminpd_z_sae", "vminpd {sae}, %zmm2, %zmm1, %zmm0", "62f1f5185dc2", "refuses"),
    ("Z2-10:vmaxps_x_r", "{evex} vmaxps %xmm2, %xmm1, %xmm0", "62f174085fc2", "refuses"),
    ("Z2-10:vmaxps_x_m", "{evex} vmaxps (%rbx), %xmm1, %xmm0", "62f174085f03", "refuses"),
    ("Z2-10:vmaxps_x_r_hi", "vmaxps %xmm18, %xmm17, %xmm16", "62a174005fc2", "refuses"),
    ("Z2-10:vmaxps_x_m_hi", "vmaxps (%rbx), %xmm17, %xmm16", "62e174005f03", "refuses"),
    ("Z2-10:vmaxps_y_r", "{evex} vmaxps %ymm2, %ymm1, %ymm0", "62f174285fc2", "refuses"),
    ("Z2-10:vmaxps_y_m", "{evex} vmaxps (%rbx), %ymm1, %ymm0", "62f174285f03", "refuses"),
    ("Z2-10:vmaxps_y_r_hi", "vmaxps %ymm18, %ymm17, %ymm16", "62a174205fc2", "refuses"),
    ("Z2-10:vmaxps_y_m_hi", "vmaxps (%rbx), %ymm17, %ymm16", "62e174205f03", "refuses"),
    ("Z2-10:vmaxps_z_r", "vmaxps %zmm2, %zmm1, %zmm0", "62f174485fc2", "refuses"),
    ("Z2-10:vmaxps_z_m", "vmaxps (%rbx), %zmm1, %zmm0", "62f174485f03", "refuses"),
    ("Z2-10:vmaxps_z_r_hi", "vmaxps %zmm18, %zmm17, %zmm16", "62a174405fc2", "refuses"),
    ("Z2-10:vmaxps_z_m_hi", "vmaxps (%rbx), %zmm17, %zmm16", "62e174405f03", "refuses"),
    ("Z2-10:vmaxps_z_sae", "vmaxps {sae}, %zmm2, %zmm1, %zmm0", "62f174185fc2", "refuses"),
    ("Z2-10:vmaxpd_x_r", "{evex} vmaxpd %xmm2, %xmm1, %xmm0", "62f1f5085fc2", "refuses"),
    ("Z2-10:vmaxpd_x_m", "{evex} vmaxpd (%rbx), %xmm1, %xmm0", "62f1f5085f03", "refuses"),
    ("Z2-10:vmaxpd_x_r_hi", "vmaxpd %xmm18, %xmm17, %xmm16", "62a1f5005fc2", "refuses"),
    ("Z2-10:vmaxpd_x_m_hi", "vmaxpd (%rbx), %xmm17, %xmm16", "62e1f5005f03", "refuses"),
    ("Z2-10:vmaxpd_y_r", "{evex} vmaxpd %ymm2, %ymm1, %ymm0", "62f1f5285fc2", "refuses"),
    ("Z2-10:vmaxpd_y_m", "{evex} vmaxpd (%rbx), %ymm1, %ymm0", "62f1f5285f03", "refuses"),
    ("Z2-10:vmaxpd_y_r_hi", "vmaxpd %ymm18, %ymm17, %ymm16", "62a1f5205fc2", "refuses"),
    ("Z2-10:vmaxpd_y_m_hi", "vmaxpd (%rbx), %ymm17, %ymm16", "62e1f5205f03", "refuses"),
    ("Z2-10:vmaxpd_z_r", "vmaxpd %zmm2, %zmm1, %zmm0", "62f1f5485fc2", "refuses"),
    ("Z2-10:vmaxpd_z_m", "vmaxpd (%rbx), %zmm1, %zmm0", "62f1f5485f03", "refuses"),
    ("Z2-10:vmaxpd_z_r_hi", "vmaxpd %zmm18, %zmm17, %zmm16", "62a1f5405fc2", "refuses"),
    ("Z2-10:vmaxpd_z_m_hi", "vmaxpd (%rbx), %zmm17, %zmm16", "62e1f5405f03", "refuses"),
    ("Z2-10:vmaxpd_z_sae", "vmaxpd {sae}, %zmm2, %zmm1, %zmm0", "62f1f5185fc2", "refuses"),
    ("Z2-10:vgetmantps_x_r", "vgetmantps $11, %xmm1, %xmm0", "62f37d0826c10b", "refuses"),
    ("Z2-10:vgetmantps_x_m", "vgetmantps $11, (%rbx), %xmm0", "62f37d0826030b", "refuses"),
    ("Z2-10:vgetmantps_x_r_hi", "vgetmantps $11, %xmm17, %xmm16", "62a37d0826c10b", "refuses"),
    ("Z2-10:vgetmantps_x_m_hi", "vgetmantps $11, (%rbx), %xmm16", "62e37d0826030b", "refuses"),
    ("Z2-10:vgetmantps_y_r", "vgetmantps $11, %ymm1, %ymm0", "62f37d2826c10b", "refuses"),
    ("Z2-10:vgetmantps_y_m", "vgetmantps $11, (%rbx), %ymm0", "62f37d2826030b", "refuses"),
    ("Z2-10:vgetmantps_y_r_hi", "vgetmantps $11, %ymm17, %ymm16", "62a37d2826c10b", "refuses"),
    ("Z2-10:vgetmantps_y_m_hi", "vgetmantps $11, (%rbx), %ymm16", "62e37d2826030b", "refuses"),
    ("Z2-10:vgetmantps_z_r", "vgetmantps $11, %zmm1, %zmm0", "62f37d4826c10b", "refuses"),
    ("Z2-10:vgetmantps_z_m", "vgetmantps $11, (%rbx), %zmm0", "62f37d4826030b", "refuses"),
    ("Z2-10:vgetmantps_z_r_hi", "vgetmantps $11, %zmm17, %zmm16", "62a37d4826c10b", "refuses"),
    ("Z2-10:vgetmantps_z_m_hi", "vgetmantps $11, (%rbx), %zmm16", "62e37d4826030b", "refuses"),
    ("Z2-10:vgetmantps_z_sae", "vgetmantps $11, {sae}, %zmm1, %zmm0", "62f37d1826c10b", "refuses"),
    ("Z2-10:vgetmantpd_x_r", "vgetmantpd $11, %xmm1, %xmm0", "62f3fd0826c10b", "refuses"),
    ("Z2-10:vgetmantpd_x_m", "vgetmantpd $11, (%rbx), %xmm0", "62f3fd0826030b", "refuses"),
    ("Z2-10:vgetmantpd_x_r_hi", "vgetmantpd $11, %xmm17, %xmm16", "62a3fd0826c10b", "refuses"),
    ("Z2-10:vgetmantpd_x_m_hi", "vgetmantpd $11, (%rbx), %xmm16", "62e3fd0826030b", "refuses"),
    ("Z2-10:vgetmantpd_y_r", "vgetmantpd $11, %ymm1, %ymm0", "62f3fd2826c10b", "refuses"),
    ("Z2-10:vgetmantpd_y_m", "vgetmantpd $11, (%rbx), %ymm0", "62f3fd2826030b", "refuses"),
    ("Z2-10:vgetmantpd_y_r_hi", "vgetmantpd $11, %ymm17, %ymm16", "62a3fd2826c10b", "refuses"),
    ("Z2-10:vgetmantpd_y_m_hi", "vgetmantpd $11, (%rbx), %ymm16", "62e3fd2826030b", "refuses"),
    ("Z2-10:vgetmantpd_z_r", "vgetmantpd $11, %zmm1, %zmm0", "62f3fd4826c10b", "refuses"),
    ("Z2-10:vgetmantpd_z_m", "vgetmantpd $11, (%rbx), %zmm0", "62f3fd4826030b", "refuses"),
    ("Z2-10:vgetmantpd_z_r_hi", "vgetmantpd $11, %zmm17, %zmm16", "62a3fd4826c10b", "refuses"),
    ("Z2-10:vgetmantpd_z_m_hi", "vgetmantpd $11, (%rbx), %zmm16", "62e3fd4826030b", "refuses"),
    ("Z2-10:vgetmantpd_z_sae", "vgetmantpd $11, {sae}, %zmm1, %zmm0", "62f3fd1826c10b", "refuses"),
    # ⭐ Z3-C10b (D543 P1): VRCP14PD/PS and VRSQRT14PD/PS, every length at registers 0-15 and 16-31, register sources
    # (the 31 are `z,z`); the bytes clang's (D543 §7). x86isa implements no EVEX encoding.
    ("Z3-C10b:vrcp14pd_x_r", "vrcp14pd %xmm1, %xmm0", "62f2fd084cc1", "refuses"),
    ("Z3-C10b:vrcp14pd_x_r_hi", "vrcp14pd %xmm17, %xmm16", "62a2fd084cc1", "refuses"),
    ("Z3-C10b:vrcp14pd_y_r", "vrcp14pd %ymm1, %ymm0", "62f2fd284cc1", "refuses"),
    ("Z3-C10b:vrcp14pd_y_r_hi", "vrcp14pd %ymm17, %ymm16", "62a2fd284cc1", "refuses"),
    ("Z3-C10b:vrcp14pd_z_r", "vrcp14pd %zmm1, %zmm0", "62f2fd484cc1", "refuses"),
    ("Z3-C10b:vrcp14pd_z_r_hi", "vrcp14pd %zmm17, %zmm16", "62a2fd484cc1", "refuses"),
    ("Z3-C10b:vrcp14ps_x_r", "vrcp14ps %xmm1, %xmm0", "62f27d084cc1", "refuses"),
    ("Z3-C10b:vrcp14ps_x_r_hi", "vrcp14ps %xmm17, %xmm16", "62a27d084cc1", "refuses"),
    ("Z3-C10b:vrcp14ps_y_r", "vrcp14ps %ymm1, %ymm0", "62f27d284cc1", "refuses"),
    ("Z3-C10b:vrcp14ps_y_r_hi", "vrcp14ps %ymm17, %ymm16", "62a27d284cc1", "refuses"),
    ("Z3-C10b:vrcp14ps_z_r", "vrcp14ps %zmm1, %zmm0", "62f27d484cc1", "refuses"),
    ("Z3-C10b:vrcp14ps_z_r_hi", "vrcp14ps %zmm17, %zmm16", "62a27d484cc1", "refuses"),
    ("Z3-C10b:vrsqrt14pd_x_r", "vrsqrt14pd %xmm1, %xmm0", "62f2fd084ec1", "refuses"),
    ("Z3-C10b:vrsqrt14pd_x_r_hi", "vrsqrt14pd %xmm17, %xmm16", "62a2fd084ec1", "refuses"),
    ("Z3-C10b:vrsqrt14pd_y_r", "vrsqrt14pd %ymm1, %ymm0", "62f2fd284ec1", "refuses"),
    ("Z3-C10b:vrsqrt14pd_y_r_hi", "vrsqrt14pd %ymm17, %ymm16", "62a2fd284ec1", "refuses"),
    ("Z3-C10b:vrsqrt14pd_z_r", "vrsqrt14pd %zmm1, %zmm0", "62f2fd484ec1", "refuses"),
    ("Z3-C10b:vrsqrt14pd_z_r_hi", "vrsqrt14pd %zmm17, %zmm16", "62a2fd484ec1", "refuses"),
    ("Z3-C10b:vrsqrt14ps_x_r", "vrsqrt14ps %xmm1, %xmm0", "62f27d084ec1", "refuses"),
    ("Z3-C10b:vrsqrt14ps_x_r_hi", "vrsqrt14ps %xmm17, %xmm16", "62a27d084ec1", "refuses"),
    ("Z3-C10b:vrsqrt14ps_y_r", "vrsqrt14ps %ymm1, %ymm0", "62f27d284ec1", "refuses"),
    ("Z3-C10b:vrsqrt14ps_y_r_hi", "vrsqrt14ps %ymm17, %ymm16", "62a27d284ec1", "refuses"),
    ("Z3-C10b:vrsqrt14ps_z_r", "vrsqrt14ps %zmm1, %zmm0", "62f27d484ec1", "refuses"),
    ("Z3-C10b:vrsqrt14ps_z_r_hi", "vrsqrt14ps %zmm17, %zmm16", "62a27d484ec1", "refuses"),
    # ⛔ D61's row, and the reason this file exists.
    ("movnti",  "movntil %ecx, (%rbx)",     "0fc30b",             "refuses"),
    # ⛔⛔ P2 BATCH 37 (D170) — MOVMSKPS IS NOT AVAILABLE WORK, and it is the
    # first entry here that had to be MEASURED because a sibling suggested
    # otherwise.  `pmovmskb` is the same constructor at the same operand shape
    # and executes 88/88; `unpcklps` is also a NO-PREFIX SSE form and executes
    # 88/88 — both in the SAME differential run.  So the refusal is a fact about
    # this MNEMONIC, not about its prefix class, its feature bit or its shape.
    # ⚠️ AND IT IS SILENT: x86isa leaves RIP unadvanced with its `refused` flag
    # CLEAR — the only form in the table that does — so the differential filed
    # 464 field mismatches as `spec`, i.e. as this model being wrong about a rule
    # the oracle never evaluated.
    ("movmskps", "movmskps %xmm1, %eax",     "0f50c1",             "stalls"),
    # ⭐ THE POSITIVE CONTROL — identical shape and address to `movnti`.
    ("CONTROL:mov", "movl %ecx, (%rbx)",    "890b",               "executes"),
    # ⭐ AND A SECOND CONTROL AT THIS BATCH'S OWN FORM, so a run that has stopped
    # seeing memory-operand instructions cannot pass.
    ("CONTROL:cmpxchg8b", "cmpxchg8b (%rbx)", "0fc70b",           "executes"),
    # ⭐⭐ THE ROWS THAT USED TO BE DECLINED, STILL RECORDED AS **EXECUTES**.
    #
    # `claimed_forms.py --remaining` had a bucket called "DECLINED by a recorded
    # decision", which was only honest if each decline was a DECISION and not an
    # oracle limitation wearing a decision's name.  Measured: all of them execute
    # at every pre-state, so oracle support was never what stopped them.
    #
    # ⛔⛔ THE BUCKET IS EMPTY NOW, AND BOTH DEPARTURES ARE WORTH READING.
    #   · D25's `xchg` rows left in P2 batch 23: their implicit LOCK was an
    #     atomicity claim a model with no LOCK vocabulary could neither make nor
    #     break, and what un-declined them was the VOCABULARY (`Ea.lock`, D77), not
    #     the measurement in this table.
    #   · D23's four bit-string `m,r` rows left with D331: `step` now addresses one
    #     byte at EA + (offset SAR 3) for a register offset at a memory base.  This
    #     comment had said closing D23 was "real work in the PRE-STATES, not in
    #     `step`" — half right: the pre-states were not changed; the VECTORS chose
    #     offset registers (RDX = ~RAX) and displacements that land inside the
    #     watched window, and D331 counts the cases that do.
    # A probe that went on labelling a claimed row `DECLINED:` would be publishing
    # a decision the repository no longer holds, so they are `CLAIMED:` here and
    # stay in the run, because a row that left the residue is exactly the row
    # whose oracle support somebody will want to re-check.
    ("CLAIMED:bt m,r",    "btl %ecx,(%rbx)",   "0fa30b",          "executes"),
    ("CLAIMED:bts m,r",   "btsl %ecx,(%rbx)",  "0fab0b",          "executes"),
    ("CLAIMED:btr m,r",   "btrl %ecx,(%rbx)",  "0fb30b",          "executes"),
    ("CLAIMED:btc m,r",   "btcl %ecx,(%rbx)",  "0fbb0b",          "executes"),
    # ⭐ AND `xchg` STAYS IN THE RUN AS AN UNLABELLED FORM, because a row that
    # left the residue is exactly the row whose oracle support somebody will
    # want to re-check — and because dropping it entirely would shrink the
    # probe's subject silently.
    ("CLAIMED:xchg m,r",  "xchgl %ecx,(%rbx)", "870b",            "executes"),
]


def first_cases(lines):
    """(the case records of the first vector, whether another vector's came behind them). Nothing is read past that one's first line, so where the second
    is False the emitter was at its end, or died. A record ends where its brackets close: what stands behind the last one is the list's end and a line for
    the reader. None in place of the records: one of them does not close."""
    sel, first, depth = [], None, 0
    for l in lines:
        m = re.match(r'\s*\(:id "([^/"]+)/\d+"', l)
        more = bool(m) and first is not None and m[1] != first
        if m and (depth or more):
            return None if depth else sel, more
        if m:
            first = m[1]
            sel.append([])
        elif not depth:
            continue
        sel[-1].append(l)
        bare = re.sub(r'"[^"]*"', "", l)
        depth += bare.count("(") - bare.count(")")
    return None if depth else sel, False


def pre_states():
    """The real pre-states, taken from the emitted differential cases.  ⚠️ NOT a
    fresh set written here: a probe on states the differential does not use
    would answer a question nobody asked."""
    # ⛔⛔ P2 ITEM 2: ALWAYS RE-EMIT.  This read `if not os.path.exists(CASES)`,
    # so the probe used whatever `run/cases.lsp` happened to be on disk — an
    # artifact of a PREVIOUS run, in a possibly older record format, describing
    # pre-states the current model does not emit.  A gate that reuses a stale
    # input reports about a subject nobody chose, and says nothing about which.
    # Re-emitting costs a minute (72 s on 2026-12-25): the emitter builds every case before it writes the first.
    # D784 (row 557): a file held every case of every vector, 1.36 GB, and the first vector's were used. They are read from a pipe, which is closed behind them.
    with tempfile.TemporaryFile("w+", prefix="x86lean-oa-", encoding="utf-8") as err:
        p = subprocess.Popen(["lake", "env", ".lake/build/bin/x86lean-diff", "emit-acl2", "/dev/stdout"], stdout=subprocess.PIPE, stderr=err, text=True, encoding="utf-8")
        sel, more = first_cases(p.stdout)
        p.stdout.close()
        if more:
            p.terminate()           # it writes on for a pipe that nobody reads
        rc = p.wait()
        if sel is None or rc != 0 and not more:
            # ⛔ SAY WHAT IT SAW (G5, 2026-09-13): `check=True` with the output captured raised a bare
            # CalledProcessError, and the caller's message then blamed a stale residue — on a fresh
            # clone whose only defect was that the binary had not been built yet.
            err.seek(0)
            raise SystemExit(f"⛔ could not emit the differential cases (rc {rc}{', a record without its end' if sel is None else ''}) — is "
                             f"`lake build x86lean-diff` done?\n{err.read()[-800:]}")
    if not sel:
        print("⛔ no pre-states recovered from `x86lean-diff emit-acl2`. A probe with no subject is not "
              "a measurement.")
        sys.exit(2)
    return sel

def _case_rip(case):
    """Per-case initial RIP from `acl2Case`'s `:rip #x...` header (D653 added 0x00007fff12345678)."""
    m = re.search(r":rip #x([0-9a-f]{16})\b", case[0])
    if m is None:
        print("⛔ no `:rip` in the case record %r" % case[0][:60])
        sys.exit(2)
    return int(m.group(1), 16)


def rewrite(case, i, tag, hexbytes):
    b = [f"#x{hexbytes[k:k+2]}" for k in range(0, len(hexbytes), 2)]
    c = list(case)
    case_rip = _case_rip(c)
    m_len = re.search(r":len (\d+)\b", c[0])
    if m_len is None:
        print("⛔ no `:len` in the case record for %s" % tag)
        sys.exit(2)
    orig_len = int(m_len.group(1))
    c[0] = re.sub(r'\(:id "[^"]*"', '(:id "%s/%d"' % (tag, i), c[0], count=1)
    c[0] = re.sub(r':len \d+', ':len %d' % len(b), c[0], count=1)
    c[1] = ":bytes (%s)\n" % " ".join(b)
    # the instruction bytes live at the case's own :rip in the :mem alist; replace
    # exactly the orig_len bytes placed there (handles D653's 0x00007fff12345678 too).
    # ⛔⛔ P2 ITEM 2: THE `:mem` LINE IS FOUND BY CONTENT, NOT BY INDEX.  This
    # said `c[4]`, and `c[4]` was the `:mem` line until P2 batch 1 inserted a
    # `:fsbase`/`:gsbase` line into the record — after which `c[4]` is `:rflags`
    # and every rewrite silently placed no bytes at all.
    # ⇒ 🔑 A POSITIONAL INDEX INTO A RECORD IS A BET THAT THE RECORD WILL NOT
    # GROW, and this repository has now lost that bet twice: P2 batch 1's own
    # oracle run read twelve results off their POSITION because the labels were
    # not emitting.  Same defect, one layer up, six hours apart.
    mem_i = next((k for k, l in enumerate(c) if l.lstrip().startswith(":mem ")), None)
    if mem_i is None:
        print("⛔ no `:mem` line in the case record for %s — the emitted format "
              "changed and this rewrite cannot find its subject." % tag)
        sys.exit(2)
    pat = " ".join(r"\(#x%016x \. #x[0-9a-f]{2}\)" % (case_rip + k) for k in range(orig_len))
    rep = " ".join("(#x%016x . %s)" % (case_rip + k, b[k]) for k in range(len(b)))
    c[mem_i], nsub = re.subn(pat, rep, c[mem_i], count=1)
    if nsub != 1 or not orig_len or not re.fullmatch("(?:[0-9a-f]{2})+", hexbytes) or any(c[mem_i].count("(#x%016x ." % (case_rip + k)) != 1 for k in range(len(b))):
        print("⛔ could not place %d instruction bytes at RIP for %s" % (len(b), tag))
        sys.exit(2)
    return "".join(c)

def tag_of(mn):
    """⚠️ THE CASE ID CANNOT CARRY A SPACE.  The record format is
    `CASE id=<tag>/<n> len=<n>`, read by splitting on whitespace, so a mnemonic
    like `DECLINED:bt m,r` would emit an id the reader truncates and every one of
    its records would go missing.  It did, on the first run — and the gate
    REFUSED rather than reading the silence as a refusal, which is the whole
    reason that branch says "a missing reading is not a refusal"."""
    return re.sub(r"[^A-Za-z0-9]", "_", mn)

def _classify_post(lines, case_rips=None):
    """Score CASE/POST lines into {tag: (executed, refused, stalled, unparseable)} using each case's own entry RIP."""
    res, cur, cur_rip = {}, None, ENTRY_RIP
    for l in lines:
        if l.startswith("CASE "):
            tag, idx = re.search(r"id=(\S+)", l).group(1).rsplit("/", 1)
            cur = tag
            cur_rip = case_rips[int(idx)] if case_rips is not None else ENTRY_RIP
        elif l.startswith("POST ") and cur:
            e, r, st, un = res.get(cur, (0, 0, 0, 0))
            ref, rip = RE_REFUSED.search(l), RE_RIP.search(l)
            if ref is None or rip is None: un += 1
            elif ref.group(1) == "1": r += 1
            elif int(rip.group(1), 16) == cur_rip: st += 1
            else: e += 1
            res[cur] = (e, r, st, un)
            cur = None
    return res


# Row 557 (2026-12-25): one ACL2 that holds every case is over 4 GB. A slice of 100 forms at 93 pre-states has its peak at 3.6 GB, so three at a time are 11 GB.
SLICE, JOBS = 100, 3


def in_slices(forms, run):
    """The readings that `run` gives for each slice of `forms`, ADDED UP by tag. Two forms under one tag then have too many records, and report()
    refuses them; if a later slice took an earlier one's place they would read as one good form."""
    res = {}
    with ThreadPoolExecutor(JOBS) as pool:
        for part in pool.map(run, [forms[k:k + SLICE] for k in range(0, len(forms), SLICE)]):
            for tag, seen in part.items():
                res[tag] = tuple(map(sum, zip(res.get(tag, (0, 0, 0, 0)), seen)))
    return res


def run_slice(forms, sel, case_rips):
    """{tag: (executed, refused, stalled, unparseable)} of one ACL2 run: every one of `forms` at every pre-state of `sel`."""
    tmp = scratch.mkdtemp(prefix="x86lean-avail-")
    cases = os.path.join(tmp, "cases.lsp")
    with open(cases, "w", encoding="utf-8") as fh:
        fh.write('(in-package "X86ISA")\n(defconst *x86lean-cases*\n \'(\n')
        for mn, _asm, hexbytes, _exp in forms:
            for i, c in enumerate(sel):
                fh.write(rewrite(c, i, tag_of(mn), hexbytes))
        fh.write("))\n")
    drive = os.path.join(tmp, "drive.lsp")
    with open(drive, "w", encoding="utf-8") as fh:
        fh.write(
            '(include-book "projects/x86isa/tools/execution/init-state" :dir :system :ttags :all)\n'
            '(include-book "projects/x86isa/machine/x86" :dir :system :ttags :all)\n'
            "(set-fmt-hard-right-margin 100000 state)\n(set-fmt-soft-right-margin 99000 state)\n"
            '(ld "scripts/x86isa_driver.lisp")\n(ld "%s")\n(in-package "X86ISA")\n'
            "(x86l-run-all *x86lean-cases* x86 state)\n" % cases)
    out = os.path.join(tmp, "out.txt")
    with open(out, "w", encoding="utf-8") as fh, open(drive, encoding="utf-8") as src:
        rc = subprocess.run([ACL2], stdin=src, stdout=fh, stderr=subprocess.STDOUT).returncode
    # See D170 (three-valued classifier: refused, stalled where rip == case's entry RIP, executed),
    # 2026-09-09 sibling sweep (unparseable POST / init-error counted in `un`, never residual `executes`),
    # and D177 (RE_RIP pinned to 16 lowercase hex digits); row 557 compares against each case's own `:rip`.
    with open(out, encoding="utf-8") as fh:
        lines = fh.readlines()
    res = _classify_post(lines, case_rips)
    got, want = sum(map(sum, res.values())), len(forms) * len(sel)
    if got != want:      # report() refuses the forms; this says what the run itself said
        print(f"⛔ the slice from {forms[0][0]} to {forms[-1][0]}: {got} of {want} records, ACL2's rc {rc}; its last lines:\n{''.join(lines[-8:])[-800:]}", file=sys.stderr)
    if not scratch.KEEP:
        shutil.rmtree(tmp, ignore_errors=True)      # some 60 MB a slice: they do not wait for the end of the process
    return res


def measure(forms):
    """({tag: (executed, refused, stalled, unparseable)}, the number of pre-states) — by EXECUTING, never by reading a catalogue."""
    if not shutil.which(ACL2):      # asked first: the pre-states take a minute
        raise SystemExit(f"⛔ no ACL2 at {ACL2}. A worktree has none of its own: name one with ACL2=")
    sel = pre_states()
    case_rips = [_case_rip(c) for c in sel]
    return in_slices(forms, lambda part: run_slice(part, sel, case_rips)), len(sel)

def report(forms, res, n, quiet=False):
    bad = []
    for mn, asm, _b, exp in forms:
        tag = tag_of(mn)
        e, r, st, un = res.get(tag, (0, 0, 0, 0))
        if e + r + st + un != n:
            bad.append((mn, "produced %d records, expected %d — a missing reading "
                            "is not a refusal" % (e + r + st + un, n)))
            continue
        if un:
            bad.append((mn, "%d of %d POST records carry no parseable `refused=` / "
                            "16-hex-digit `rip=` pair (the driver's `POST init-error` "
                            "is one such line). NOT scored as an execution." % (un, n)))
            continue
        got = ("refuses" if r == n else "executes" if e == n
               else "stalls" if st == n else "MIXED")
        if got != exp:
            bad.append((mn, "declared %s, MEASURED %s (executed %d, refused %d, "
                            "stalled %d of %d)" % (exp, got, e, r, st, n)))
        if not quiet:
            mark = "✔" if got == exp else "⛔"
            print(f"  {mark} {mn:22s} {asm:26s} {got:9s} "
                  f"({e} executed, {r} refused, {st} stalled)")
    return bad


# ══════════════════════════════════════════════════════════════════════════
# ⭐⭐ P2's ORACLE-AVAILABILITY RUN (the Captain's 09/03 P2 word).
#
# The P2 roster prices its wave from K's tree, which is a CATALOGUE reading, and
# every batch in it is priced "runnable pending an oracle-availability run".
# This is that run, against the ORACLE — ACL2 x86isa, the differential partner,
# which is a different artifact from the coverage target list.
#
# ⛔⛔ THE FIRST READING WAS A FINDING ABOUT THE PRE-STATES, NOT ABOUT THE ORACLE,
# AND IT POINTED THE WRONG WAY BY 86% OF THE GAP.  Twenty of twenty vector forms
# refused — `movdqa`, `paddd`, every `v`-form — with both controls behaving.  Had
# that gone to the Captain it would have said P2's first three batches have no
# oracle at all, which would have killed the phase.  The oracle's own fault
# record said otherwise: `#UD Encountered!`, and `(ctri 4 x86)` read **0**.
# CR4.OSFXSR was never set, because P0 and P1 only ever needed scalar integer
# instructions, so x86isa raised #UD on SSE exactly as hardware would.
#
# ⇒ 🔑 A REFUSAL IS A FINDING ABOUT THE STATE UNTIL PROVED OTHERWISE, and the
# proof is an ARM THAT CHANGES THE STATE — not a reading of the model's source.
# So the discrimination lives in this gate rather than in a sentence about it:
# every form runs under BOTH CR4 settings, and both readings are declared.
#
# ⚠️ AND A REFUSE-ALWAYS CONTROL RIDES IN THE CR4-ON ARM.  Without `movnti`,
# "I set a bit and everything started executing" is indistinguishable from a
# discriminator that has stopped discriminating
# ([[feedback-a-refusing-form-needs-a-refuse-always-control]]).
#
# ⚠️⚠️ AND "EXECUTES" IS NOT "DIFFERENTIABLE".  x86isa running a form without a
# fault says the ORACLE can be asked.  It does not say the harness can SEE the
# answer.  On the day of this run `x86l-post` reported 16 GPRs, RIP, the flags and
# two memory windows, and `X86/State.lean` had no vector register file (absent at
# P0 on purpose): a P2 differential run would have executed every vector form on
# both sides and OBSERVED none of their results — which does not report "unknown",
# it positively reports agreement ([[feedback-unobserved-regions-report-agreement]]).
# THAT was P2's harness cost, and D85 paid it: both sides report the registers now.
CR4_OFF = "nil"
CR4_ON  = "'((4 . #x600))"          # OSFXSR | OSXMMEXCPT — what an OS sets

# ⭐⭐ P2 BATCH 19 — THE OPERANDS, WHICH USED TO BE ZERO AND WERE NEVER CHOSEN.
#
# `init-x86-state-64` takes no XMM argument, so until this batch EVERY verdict in
# the table below was a reading taken at xmm0 = xmm1 = 0 — one point of the value
# space, and the single most special value IEEE-754 has.  Nothing declared that;
# it was the default of a function that has no parameter for it, which is the
# quietest kind of frozen dimension ([[feedback-defects-hide-where-nothing-varies]]).
#
# ⛔ AND THE FROZEN POINT CAN INVERT A VERDICT.  `cvtss2sd` at a zero source does
# not execute and does not refuse: it violates an ACL2 guard —
#     (RTL::SSE-POST-COMP U MXCSR F), guard (AND (REAL/RATIONALP U) (NOT (= U 0)) …)
#     violated by (RTL::SSE-POST-COMP 0 8064 '(NIL 53 11))
# — and a guard violation produces NO READING, which is a THIRD verdict this
# table's two-valued model has no slot for.  At any non-zero source the same form
# executes and returns the right answer.  Read at zero it looks unavailable; it is
# available.  ⇒ 🔑 A PROBE THAT NEVER VARIES A DIMENSION REPORTS THE DEFAULT OF
# THAT DIMENSION, AND THE DEFAULT LOOKS LIKE AN ANSWER.
#
# ⚠️ WHY THESE BYTES AND NOT A RANDOM PATTERN.  The same 128 bits must be an
# ORDINARY value under every reading this table takes, because the question is
# "can the oracle run this form", not "can it run this value":
#     low 32  0x40404040 = 3.0078f      — a normal single
#     low 64  0x4040404040404040 ≈ 32.5 — a normal double
#     as packed bytes/words/dwords      — ordinary non-zero integers
# A random pattern would have been a NaN or a denormal under some reading and
# would have turned a availability probe into a value probe.
#
# ⛔ THE ZERO READING IS NOT DISCARDED — it is the SELFTEST's positive control
# (`--selftest`, the `cvtss2sd` arm).  It must still crash, or the xmm write below
# silently did nothing and every "executes" in this table is once again a reading
# at zero wearing a non-zero label ([[feedback-a-probe-must-create-its-condition]]).
XMM0_NZ = 0x40404040404040404040404040404040
XMM1_NZ = 0x40204020402040204020402040204020

# (label, asm, bytes, expect at CR4=0, expect at CR4=0x600)
#
# ⚠️ THE CR4=0 COLUMN FOR THE SSE ROWS IS A PREDICTION, NOT A SECOND READING.
# Those forms were measured only at CR4=0x600; "refuses with SSE disabled" is
# what the hardware rule says must happen, so it is DECLARED here and the gate
# measures it on every run.  A prediction a gate tests immediately is worth
# having; a prediction written into prose is not.
P2_FORMS = [
    # ── batch 1, SSE-legacy (xmm): 67.3% of the measured gap ──
    ("movdqa",     "movdqa (%rbx), %xmm0",        "660f6f03",     "refuses", "executes"),
    ("paddd",      "paddd %xmm1, %xmm0",          "660ffec1",     "refuses", "executes"),
    ("movdqu",     "movdqu (%rbx), %xmm0",        "f30f6f03",     "refuses", "executes"),
    ("movaps",     "movaps (%rbx), %xmm0",        "0f2803",       "refuses", "executes"),
    ("pxor",       "pxor %xmm1, %xmm0",           "660fefc1",     "refuses", "executes"),
    ("pshufd",     "pshufd $0x1b, %xmm1, %xmm0",  "660f70c11b",   "refuses", "executes"),
    ("paddw",      "paddw %xmm1, %xmm0",          "660ffdc1",     "refuses", "executes"),
    ("movd",       "movd %ecx, %xmm0",            "660f6ec1",     "refuses", "executes"),
    ("movss",      "movss (%rbx), %xmm0",         "f30f1003",     "refuses", "executes"),
    ("punpcklwd",  "punpcklwd %xmm1, %xmm0",      "660f61c1",     "refuses", "executes"),
    ("por",        "por %xmm1, %xmm0",            "660febc1",     "refuses", "executes"),
    ("movups",     "movups (%rbx), %xmm0",        "0f1003",       "refuses", "executes"),
    ("psrad",      "psrad $0x3, %xmm0",           "660f72e003",   "refuses", "executes"),
    ("psubw",      "psubw %xmm1, %xmm0",          "660ff9c1",     "refuses", "executes"),
    ("punpcklbw",  "punpcklbw %xmm1, %xmm0",      "660f60c1",     "refuses", "executes"),
    ("punpckhwd",  "punpckhwd %xmm1, %xmm0",      "660f69c1",     "refuses", "executes"),
    ("movsd",      "movsd (%rbx), %xmm0",         "f20f1003",     "refuses", "executes"),
    ("pand",       "pand %xmm1, %xmm0",           "660fdbc1",     "refuses", "executes"),
    ("punpckldq",  "punpckldq %xmm1, %xmm0",      "660f62c1",     "refuses", "executes"),
    ("psllw",      "psllw $0x2, %xmm0",           "660f71f002",   "refuses", "executes"),
    ("packuswb",   "packuswb %xmm1, %xmm0",       "660f67c1",     "refuses", "executes"),
    ("movq_xmm",   "movq %xmm0, %rax",            "66480f7ec0",   "refuses", "executes"),
    # ⛔⛔ AND THE ONES THE ORACLE DOES NOT HAVE, WHICH IS WHY A BATCH CANNOT BE
    # PRICED FROM A SAMPLE OF ITS OWN MEMBERS.  `pmaddwd` refuses with SSE fully
    # enabled, in the same run in which `movdqa` beside it executes: seven forms
    # had been probed and all seven executed; the eighth did not.
    # ⚠️ THE COUNT AND THE RANK ARE DELIBERATELY NOT WRITTEN HERE.  This comment
    # said "THE NINE" and "rank 4 ... 2.31% of the whole gap" from `00dd9ea` until
    # D127.  All three drifted (49, rank 1, 5.15%) and two were already false in
    # the commit that introduced them — the table beside them said REFUSES 11 and
    # ranked `pmaddwd` 5th on the day they were typed.  The live figures are
    # DERIVED into `docs/P2-ROSTER.md` from `b["joined"]` and `rf_names`; read
    # them there, where a regeneration cannot leave them behind.
    # ⇒ 🔑 a byte-for-byte derivation gate proves `file == script`, never
    #   `script == true`, so a hand-written figure is invisible to it forever —
    #   and a figure in a COMMENT is invisible to every gate there is.
    ("pmaddwd",    "pmaddwd %xmm1, %xmm0",        "660ff5c1",     "refuses", "refuses"),
    ("psubusw",    "psubusw %xmm1, %xmm0",        "660fd9c1",     "refuses", "refuses"),
    ("psadbw",     "psadbw %xmm1, %xmm0",         "660ff6c1",     "refuses", "refuses"),
    ("pmullw",     "pmullw %xmm1, %xmm0",         "660fd5c1",     "refuses", "refuses"),
    ("pmaxsw",     "pmaxsw %xmm1, %xmm0",         "660feec1",     "refuses", "refuses"),
    ("pminsw",     "pminsw %xmm1, %xmm0",         "660feac1",     "refuses", "refuses"),
    ("pshufb",     "pshufb %xmm1, %xmm0",         "660f3800c1",   "refuses", "refuses"),
    ("pmulhrsw",   "pmulhrsw %xmm1, %xmm0",       "660f380bc1",   "refuses", "refuses"),
    ("palignr",    "palignr $0x4, %xmm1, %xmm0",  "660f3a0fc104", "refuses", "refuses"),
    # ⛔⛔⛔ P2 BATCH 16 — EIGHTEEN MORE, AND THE ROSTER WAS RANKING EVERY ONE OF
    # THEM AS AVAILABLE WORK.  The P2 roster's oracle column reads `⚠️ not
    # measured` for any row this table does not name, and D65's law is that a
    # declared list inherits the direction of its DEFAULT — this one defaults to
    # AVAILABLE, so an unmeasured row does not read "unknown", it reads "go build
    # it".  Thirteen non-VEX rows carried that mark; one ACL2 run moved eighteen
    # mnemonics out of the residue.
    #
    # ⚠️ WHAT MAKES THIS WORSE THAN A GAP: the batch that found it went looking
    # for the PACK group — `packssdw`, rank 15, 5,613 instructions, `⚠️ not
    # measured` — and would have written a batch's semantics against an oracle
    # that cannot execute it.  `packuswb` beside it DOES execute, so a group
    # sampled at one member would have passed
    # ([[feedback-a-batch-cannot-be-sampled]], the law that made `pmaddwd` a
    # surprise at rank 1, paid a second time at rank 15).
    #
    # ⭐ BOTH CONTROLS RODE IN THE SAME RUN AND BOTH BEHAVED: `packuswb` and
    # `paddd` executed at all 88 pre-states, `pmaddwd` refused at all 88.
    #
    # THE WHOLE SATURATING ADD/SUBTRACT FAMILY, named as a family rather than as
    # eight rows: x86isa has no saturating packed arithmetic at all.
    ("paddsb",     "paddsb %xmm1, %xmm0",         "660fecc1",     "refuses", "refuses"),
    ("paddsw",     "paddsw %xmm1, %xmm0",         "660fedc1",     "refuses", "refuses"),
    ("paddusb",    "paddusb %xmm1, %xmm0",        "660fdcc1",     "refuses", "refuses"),
    ("paddusw",    "paddusw %xmm1, %xmm0",        "660fddc1",     "refuses", "refuses"),
    ("psubsb",     "psubsb %xmm1, %xmm0",         "660fe8c1",     "refuses", "refuses"),
    ("psubsw",     "psubsw %xmm1, %xmm0",         "660fe9c1",     "refuses", "refuses"),
    ("psubusb",    "psubusb %xmm1, %xmm0",        "660fd8c1",     "refuses", "refuses"),
    # the averages, the unsigned min/max pair, and four multiplies
    ("pavgb",      "pavgb %xmm1, %xmm0",          "660fe0c1",     "refuses", "refuses"),
    ("pavgw",      "pavgw %xmm1, %xmm0",          "660fe3c1",     "refuses", "refuses"),
    ("pmaxub",     "pmaxub %xmm1, %xmm0",         "660fdec1",     "refuses", "refuses"),
    ("pminub",     "pminub %xmm1, %xmm0",         "660fdac1",     "refuses", "refuses"),
    ("pmulhw",     "pmulhw %xmm1, %xmm0",         "660fe5c1",     "refuses", "refuses"),
    ("pmuludq",    "pmuludq %xmm1, %xmm0",        "660ff4c1",     "refuses", "refuses"),
    ("pmaddubsw",  "pmaddubsw %xmm1, %xmm0",      "660f3804c1",   "refuses", "refuses"),
    # ⛔ AND THE TWO SIGNED PACKS — `packuswb`'s own siblings.  `packssdw` is
    # roster rank 15 at 5,613 and CANNOT BE BUILT; `packsswb` is not in the
    # ranked table at all.  The UNSIGNED one executes and is declared above.
    ("packssdw",   "packssdw %xmm1, %xmm0",       "660f6bc1",     "refuses", "refuses"),
    ("packsswb",   "packsswb %xmm1, %xmm0",       "660f63c1",     "refuses", "refuses"),
    # ⭐⭐ AND THE SEVEN THAT DO EXECUTE — declared so the roster stops calling
    # them UNMEASURED and a later head can pick a batch from a MEASUREMENT.  The
    # six packed COMPARES are the next buildable group in the whole residue.
    ("pcmpeqb",    "pcmpeqb %xmm1, %xmm0",        "660f74c1",     "refuses", "executes"),
    ("pcmpeqw",    "pcmpeqw %xmm1, %xmm0",        "660f75c1",     "refuses", "executes"),
    ("pcmpeqd",    "pcmpeqd %xmm1, %xmm0",        "660f76c1",     "refuses", "executes"),
    ("pcmpgtb",    "pcmpgtb %xmm1, %xmm0",        "660f64c1",     "refuses", "executes"),
    ("pcmpgtw",    "pcmpgtw %xmm1, %xmm0",        "660f65c1",     "refuses", "executes"),
    ("pcmpgtd",    "pcmpgtd %xmm1, %xmm0",        "660f66c1",     "refuses", "executes"),
    ("pmovmskb",   "pmovmskb %xmm1, %eax",        "660fd7c1",     "refuses", "executes"),
    # ── P2 BATCH 11's CANDIDATES: the packed SHIFT group and the permute.
    #    ⛔ PROBED PER FORM, NOT PER GROUP.  `psllw` and `psrad` at an immediate
    #    were already measured executing, and seven of their siblings had never
    #    been asked — which is exactly the sample that made `pmaddwd` a surprise
    #    at rank 1 ([[feedback-a-batch-cannot-be-sampled]]).  Both COUNT SHAPES
    #    are probed, because `psrad $imm` and `psrad %xmm` are different opcodes
    #    (`66 0f 72 /4 ib` against `66 0f e2 /r`) and an oracle may have one.
    ("psrlw_i",    "psrlw $0x2, %xmm0",           "660f71d002",   "refuses", "executes"),
    ("psraw_i",    "psraw $0x2, %xmm0",           "660f71e002",   "refuses", "executes"),
    ("psrld_i",    "psrld $0x2, %xmm0",           "660f72d002",   "refuses", "executes"),
    ("pslld_i",    "pslld $0x2, %xmm0",           "660f72f002",   "refuses", "executes"),
    ("psrlq_i",    "psrlq $0x2, %xmm0",           "660f73d002",   "refuses", "executes"),
    ("psllq_i",    "psllq $0x2, %xmm0",           "660f73f002",   "refuses", "executes"),
    ("psrldq_i",   "psrldq $0x2, %xmm0",          "660f73d802",   "refuses", "executes"),
    ("pslldq_i",   "pslldq $0x2, %xmm0",          "660f73f802",   "refuses", "executes"),
    ("psrad_x",    "psrad %xmm1, %xmm0",          "660fe2c1",     "refuses", "executes"),
    ("psrlw_x",    "psrlw %xmm1, %xmm0",          "660fd1c1",     "refuses", "executes"),
    # ── ⭐⭐ batch 19, SCALAR SSE FLOATING POINT: 26,757 instructions, 6.4% of the
    #    whole P2 gap, and NEVER ASKED ABOUT until this batch.  Batch 18's bank
    #    closed with "everything larger either refuses or is VEX".  The first half
    #    of that sentence was scoped to the PROBED set and was true; the second
    #    half was a claim about the WHOLE residue and was false — these six are
    #    neither refusing nor VEX, they were simply never in the table.  ⇒ 🔑 A
    #    CATEGORY WITH NO SLOT IN THE SENTENCE READS AS ABSENT, and a bank's
    #    closing "next" line is the sentence nobody re-derives.
    #
    #    ⚠️ ALL SIX EXECUTE, and the arithmetic is RIGHT, not merely non-faulting:
    #    measured 2.0*3.0 = 6.0 (0x40C00000), 2.0+3.0 = 5.0 (0x40A00000),
    #    cvtss2sd 3.0f -> 3.0 (0x4008000000000000).  A form that faults is easy to
    #    tell from one that runs; a form that RUNS WRONG is not, so the values were
    #    checked against IEEE-754 by hand rather than assumed from a clean exit.
    #
    #    ⛔ HISTORICAL NOTE (at D118): `X86/State.lean` then had no MXCSR (D2)
    #    and Lean's own `Float` is an opaque extern type the kernel cannot reduce.
    #    Both were later built in B0 (D266, D267: `Cpu.mxcsr` in `X86/State.lean`
    #    and `X86/SoftFloat.lean`), and these forms were subsequently modelled.
    ("mulss",      "mulss %xmm1, %xmm0",          "f30f59c1",     "refuses", "executes"),
    ("mulsd",      "mulsd %xmm1, %xmm0",          "f20f59c1",     "refuses", "executes"),
    ("addss",      "addss %xmm1, %xmm0",          "f30f58c1",     "refuses", "executes"),
    ("addsd",      "addsd %xmm1, %xmm0",          "f20f58c1",     "refuses", "executes"),
    ("movhps",     "movhps (%rbx), %xmm0",        "0f1603",       "refuses", "executes"),
    # ⛔ THE ROW THAT COULD NOT BE WRITTEN BEFORE THE PROBE WAS REPAIRED.  At the
    # old zero operands this form produces NO READING (an ACL2 guard violation,
    # not a refusal), so declaring it `executes` would have FAILED the gate for a
    # reason that had nothing to do with the oracle's support for it.  The
    # measurement forced the instrument, rather than the instrument bounding the
    # measurement ([[feedback-a-gate-that-refuses-names-a-cheaper-build]]).
    ("cvtss2sd",   "cvtss2sd %xmm1, %xmm0",       "f30f5ac1",     "refuses", "executes"),
    # ── batch 2, AVX2/AVX (ymm): 11.8% ──
    ("vmovdqa_y",  "vmovdqa (%rbx), %ymm0",       "c5fd6f03",     "refuses", "executes"),
    ("vpaddd_y",   "vpaddd %ymm1, %ymm2, %ymm0",  "c5edfec1",     "refuses", "executes"),
    # ── batch 3, VEX-128: 6.8% ──
    ("vpxor_x",    "vpxor %xmm1, %xmm2, %xmm0",   "c5e9efc1",     "refuses", "executes"),
    # ── batch 4, MMX: 4.7%.  ⭐ MMX predates SSE and needs no CR4 bit — which is
    #    itself the control that says the CR4 arm is changing the right thing. ──
    ("movq_mmx",   "movq %mm1, %mm0",             "0f6fc1",       "executes", "executes"),
    ("paddw_mmx",  "paddw %mm1, %mm0",            "0ffdc1",       "executes", "executes"),
    # ── batch 5, AVX-512: 3.7%.  ⛔ REFUSES IN BOTH ARMS: this oracle answers for
    #    no form of it, and processors referee it instead (hwprobe/, since D483). ──
    ("vmovdqa32",  "vmovdqa32 (%rbx), %zmm0",     "62f17d486f03", "refuses", "refuses"),
    ("vpaddw_z",   "vpaddw %zmm1, %zmm2, %zmm0",  "62f16d48fdc1", "refuses", "refuses"),
    # ── batch 6, CET-IBT: 1.8% ──
    ("endbr64",    "endbr64",                     "f30f1efa",     "executes", "executes"),
    # ── the three additions, in the Captain's order: ALL THREE ALREADY EXECUTE ──
    ("ADD1:mov %gs:", "movq %gs:0x28, %rax",      "65488b042528000000", "executes", "executes"),
    ("ADD2:lock incl", "lock incl (%rbx)",        "f0ff03",       "executes", "executes"),
    ("ADD3:movabsq", "movabsq $0x123456789abc, %rax",
                                    "48b8bc9a785634120000", "executes", "executes"),
    # ── ⭐⭐ batch 21, THE CENSUS OF THE UNPROBED REMAINDER.  The 19:21 ruling
    #    makes arm C ripen "when the measured buildable list is EMPTY — post the
    #    census that proves it".  D118's lesson is that an ASSERTED-empty queue is
    #    exactly the thing that turns out to be wrong, so the remainder was
    #    MEASURED before anything was declared about it.
    #
    #    ⛔⛔ AND VEX IS SPLIT, WHICH NO PRIOR SENTENCE HERE ALLOWED FOR.  Batch
    #    18's bank read "everything larger either refuses or is VEX", treating VEX
    #    as a single class blocked only by OUR decoding vocabulary.  It is not one
    #    class: `vmovaps`/`vpsubw`/`vmovdqu` at ymm EXECUTE, while `vpmaddwd`,
    #    `vpsrad`, `vpshufb`, `vpbroadcastd`, `vaddps`, `vmulps` and `vshufps`
    #    REFUSE.  So the VEX residue is blocked by BOTH causes at once, in
    #    different places, and a plan that priced only the vocabulary would have
    #    been wrong about which rows it bought.
    #
    #    ⭐ AND TWO ROWS ARE BUILDABLE TODAY: `prefetchnta` and `prefetcht0` (466
    #    instructions) EXECUTE and are architecturally NO-OPS — they change no
    #    state this model observes.  ⚠️ That claim is the one to distrust
    #    ([[feedback-the-burden-is-on-the-departure]]): a "no-op" is only a no-op
    #    where the write is invisible, so it is written here as a MEASUREMENT of
    #    the oracle and NOT yet as a semantics.
    ("vmovaps",    "vmovaps (%rbx), %ymm0",       "c5fc2803",     "refuses", "executes"),
    ("vpsubw",     "vpsubw %ymm1, %ymm2, %ymm0",  "c5edf9c1",     "refuses", "executes"),
    ("vmovdqu",    "vmovdqu (%rbx), %ymm0",       "c5fe6f03",     "refuses", "executes"),
    ("vpmaddwd",   "vpmaddwd %ymm1, %ymm2, %ymm0", "c5edf5c1",    "refuses", "refuses"),
    ("vpsrad",     "vpsrad $3, %ymm1, %ymm0",     "c5fd72e103",   "refuses", "refuses"),
    ("vpshufb",    "vpshufb %ymm1, %ymm2, %ymm0", "c4e26d00c1",   "refuses", "refuses"),
    ("vpbroadcastd", "vpbroadcastd %xmm1, %ymm0", "c4e27d58c1",   "refuses", "refuses"),
    ("vaddps",     "vaddps %ymm1, %ymm2, %ymm0",  "c5ec58c1",     "refuses", "refuses"),
    ("vmulps",     "vmulps %ymm1, %ymm2, %ymm0",  "c5ec59c1",     "refuses", "refuses"),
    ("vshufps",    "vshufps $27, %ymm1, %ymm2, %ymm0", "c5ecc6c11b", "refuses", "refuses"),
    # ⚠️ The two integer->float converts JOIN THE SOFT-FLOAT COMMISSION (D118 §5):
    # they executed on the oracle and were blocked by the lack, at D118, of MXCSR and
    # of a kernel-reducible float in this model, not by the oracle.  23,085 became
    # 25,688.  Both were built in B0 (D266, D267), and the forms are modelled now.
    ("cvtsi2sd",   "cvtsi2sdl %ecx, %xmm0",       "f20f2ac1",     "refuses", "executes"),
    ("cvtsi2ss",   "cvtsi2ssl %ecx, %xmm0",       "f30f2ac1",     "refuses", "executes"),
    ("prefetchnta", "prefetchnta (%rbx)",         "0f1803",       "executes", "executes"),
    ("prefetcht0", "prefetcht0 (%rbx)",           "0f180b",       "executes", "executes"),
    # ── ⭐⭐ batch 24, THE VEX-128 BUCKET — and the reason a mnemonic already in
    #    this table could still read `not measured`.
    #
    #    ⛔⛔ THE JOIN IS PER (MNEMONIC, BUCKET), AND THAT IS NOT A TECHNICALITY.
    #    Batch 21 probed `vpsubw` at **ymm** and it EXECUTES; the roster went on
    #    printing `⚠️ not measured` for `vpsubw`, because its DEMAND is dominantly
    #    VEX-128 and `dominant_bucket` correctly refuses to carry a ymm reading
    #    across to an xmm row.  The same mnemonic is two questions.
    #    ⇒ 🔑 A CENSUS IS NOT FINISHED WHEN EVERY MNEMONIC HAS BEEN NAMED; it is
    #    finished when every (mnemonic, BUCKET) the demand actually occupies has
    #    been asked.  Eleven ranked rows and 48,525 instructions were still
    #    unmeasured after batch 21 for exactly this reason.
    #
    #    ⚠️ AND THE ANSWER DIFFERS BY WIDTH, so the caution was earned:
    #    `vpsubw` executes at BOTH widths, but `vpaddw` — rank 4, 11,682
    #    instructions — is measured here at xmm where batch 21 never reached it.
    ("vpaddw",     "vpaddw %xmm1, %xmm2, %xmm0",     "c5e9fdc1",   "refuses", "executes"),
    # ⛔ RENAMED FROM `vpsubw` BY D130, AND THE RENAME IS THE REPAIR. This row
    # and the ymm row above it shared one LABEL, so `measure_cr4` printed two
    # `P2RESULT tag=vpsubw` lines and its collector kept the LAST — one
    # reading scored against two rows in two different BUCKETS. See
    # `p2_structure_check`.
    ("vpsubw_v",   "vpsubw %xmm1, %xmm2, %xmm0",     "c5e9f9c1",   "refuses", "executes"),
    ("vpmulhrsw",  "vpmulhrsw %xmm1, %xmm2, %xmm0",  "c4e2690bc1", "refuses", "refuses"),
    ("vpunpcklwd", "vpunpcklwd %xmm1, %xmm2, %xmm0", "c5e961c1",   "refuses", "refuses"),
    ("vpunpckhwd", "vpunpckhwd %xmm1, %xmm2, %xmm0", "c5e969c1",   "refuses", "refuses"),
    ("vpmaddubsw", "vpmaddubsw %xmm1, %xmm2, %xmm0", "c4e26904c1", "refuses", "refuses"),
    ("vpackssdw",  "vpackssdw %xmm1, %xmm2, %xmm0",  "c5e96bc1",   "refuses", "refuses"),
    ("vmovq",      "vmovq %xmm1, %xmm0",             "c5fa7ec1",   "refuses", "refuses"),
    ("vsubps",     "vsubps %xmm1, %xmm2, %xmm0",     "c5e85cc1",   "refuses", "refuses"),
    # ── ⭐⭐⭐ batch 25, THE UNASKED REMAINDER, RANKED BY A TOOL RATHER THAN BY EYE.
    #
    #    `p2_roster.py --unprobed` prints every (mnemonic, BUCKET) pair the census
    #    has demand for and has never asked, with the demand each would resolve.
    #    Before it existed the rule from batch 24 was applied by hand, and eleven
    #    rows sat unasked for three batches because doing it by eye is how a list
    #    of 328 pairs gets sampled instead of worked.
    #
    #    ⛔ THE TOOL ALSO REPORTS THAT THIS DOCUMENT ANSWERS THE QUESTION TWICE.
    #    Counted by NAME — is the mnemonic anywhere in this table? — 64.5% of the
    #    gap is probed. Counted by KEY — is it asked at the bucket its demand
    #    lives in, which is what each roster row actually looks up? — 52.3%. The
    #    12.1% between them is 50,646 instructions that read as measured and are
    #    not. See D124.
    #
    #    ⚠️ ENCODINGS ASSEMBLED BY clang AND READ BACK FROM THE DISASSEMBLY, never
    #    typed: a hand-written byte string is a control for a different
    #    instruction, and this repository has already paid for one (the batch-24
    #    alignment control that dropped a `66` prefix and became MMX `pand`).
    ('vpaddw_y',        'vpaddw %ymm1, %ymm2, %ymm0',           'c5edfdc1',       "refuses", "executes"),
    ('vpmulhrsw_y',     'vpmulhrsw %ymm1, %ymm2, %ymm0',        'c4e26d0bc1',     "refuses", "refuses"),
    ('vpunpcklwd_y',    'vpunpcklwd %ymm1, %ymm2, %ymm0',       'c5ed61c1',       "refuses", "refuses"),
    ('vpunpckhwd_y',    'vpunpckhwd %ymm1, %ymm2, %ymm0',       'c5ed69c1',       "refuses", "refuses"),
    ('vpmaddubsw_y',    'vpmaddubsw %ymm1, %ymm2, %ymm0',       'c4e26d04c1',     "refuses", "refuses"),
    ('vpackssdw_y',     'vpackssdw %ymm1, %ymm2, %ymm0',        'c5ed6bc1',       "refuses", "refuses"),
    ('vsubps_y',        'vsubps %ymm1, %ymm2, %ymm0',           'c5ec5cc1',       "refuses", "refuses"),
    ('vpabsw_y',        'vpabsw %ymm1, %ymm0',                  'c4e27d1dc1',     "refuses", "refuses"),
    ('vpunpcklbw_y',    'vpunpcklbw %ymm1, %ymm2, %ymm0',       'c5ed60c1',       "refuses", "refuses"),
    ('vpmulld_y',       'vpmulld %ymm1, %ymm2, %ymm0',          'c4e26d40c1',     "refuses", "refuses"),
    ('vinserti128_y',   'vinserti128 $1, %xmm1, %ymm2, %ymm0',  'c4e36d38c101',   "refuses", "refuses"),
    ('vmovd_x',         'vmovd %xmm1, %eax',                    'c5f97ec8',       "refuses", "refuses"),
    ('vpsubd_x',        'vpsubd %xmm1, %xmm2, %xmm0',           'c5e9fac1',       "refuses", "executes"),
    ('vmovhps_x',       'vmovhps %xmm1, (%rbx)',                'c5f8170b',       "refuses", "refuses"),
    ('vpand_x',         'vpand %xmm1, %xmm2, %xmm0',            'c5e9dbc1',       "refuses", "executes"),
    ('vpor_x',          'vpor %xmm1, %xmm2, %xmm0',             'c5e9ebc1',       "refuses", "executes"),
    ('pandn',           'pandn %xmm1, %xmm0',                   '660fdfc1',       "refuses", "executes"),
    ('movapd',          'movapd %xmm1, %xmm0',                  '660f28c1',       "refuses", "executes"),
    ('subss',           'subss %xmm1, %xmm0',                   'f30f5cc1',       "refuses", "executes"),
    ('subsd',           'subsd %xmm1, %xmm0',                   'f20f5cc1',       "refuses", "executes"),
    ('movntdqa',        'movntdqa (%rbx), %xmm0',               '660f382a03',     "refuses", "refuses"),
    ('movd_mmx',        'movd %mm1, %eax',                      '0f7ec8',         "executes", "executes"),
    ('psubw_mmx',       'psubw %mm1, %mm0',                     '0ff9c1',         "executes", "executes"),
    ('punpcklbw_mmx',   'punpcklbw %mm1, %mm0',                 '0f60c1',         "executes", "executes"),
    ('pxor_mmx',        'pxor %mm1, %mm0',                      '0fefc1',         "executes", "executes"),
    # ⚠️ MMX, and DECLINED BY DESIGN rather than by the oracle — this model has no
    # MMX register file.  `emms` executes and `pshufw` refuses; both are recorded
    # so neither reads as available work.
    ("emms",       "emms",                        "0f77",         "executes", "executes"),
    ("pshufw",     "pshufw $27, %mm1, %mm0",      "0f70c11b",     "refuses", "refuses"),
    # ⭐⭐ P2 BATCH 26 — THE TOP OF `p2_roster.py --unprobed`, ASKED.
    #    Twenty-three (mnemonic, bucket) pairs, ranks 1-24 of the ranked unasked
    #    list (rank 21 `vzeroupper` is SKIPPED and the reason is D128 §5: its
    #    bucket `AVX (state)` is one `probe_bucket` cannot express, so a probe
    #    for it would be dropped from `measured_availability` and the pair would
    #    stay unasked no matter how often it was asked).
    #    ⛔ EVERY `hx` BELOW CAME FROM `clang`, none was typed, and D128's gate
    #    re-derives all of them on both disassemblers at every CI run.
    #    ⚠️ ASKED PER PAIR, NEVER PER GROUP ([[feedback-a-batch-cannot-be-sampled]]):
    #    the VEX-128 and ymm spellings of the same mnemonic are different keys and
    #    are probed separately, because that is exactly the sampling that made
    #    `pmaddwd` a surprise at rank 1.
    #    ⛔⛔ AND IT HAPPENED AGAIN, IN THIS BATCH, ON THE PREDICTION. Eighteen of
    #    the twenty-three verdicts were predicted correctly before the run; FIVE
    #    were wrong and ALL FIVE in the same direction (predicted `executes`,
    #    measured `refuses`). Four of them are the VEX-128 unpacks — and their
    #    SSE-legacy siblings `punpckldq`/`punpcklwd`/`punpcklbw`/`punpckhwd` all
    #    EXECUTE, three of them declared a few dozen lines above this comment.
    #    ⇒ 🔑 THE SAME OPERATION HAS DIFFERENT ORACLE SUPPORT AT DIFFERENT
    #      ENCODINGS, which is the whole reason the census key is (mnemonic,
    #      BUCKET) and not a mnemonic. A verdict inferred from a sibling in
    #      another bucket is not evidence about this one.
    ("vpackuswb",   "vpackuswb %ymm1, %ymm2, %ymm0",   "c5ed67c1",     "refuses", "refuses"),
    ("pmulhuw",     "pmulhuw %xmm1, %xmm0",            "660fe4c1",     "refuses", "refuses"),
    ("vpaddsw",     "vpaddsw %ymm1, %ymm2, %ymm0",     "c5ededc1",     "refuses", "refuses"),
    ("shufps",      "shufps $0x1b, %xmm1, %xmm0",      "0fc6c11b",     "refuses", "executes"),
    ("vpunpckldq",  "vpunpckldq %xmm1, %xmm2, %xmm0",  "c5e962c1",     "refuses", "refuses"),
    ("vpsraw",      "vpsraw $0x2, %ymm1, %ymm0",       "c5fd71e102",   "refuses", "refuses"),
    ("vpunpcklqdq", "vpunpcklqdq %xmm1, %xmm2, %xmm0", "c5e96cc1",     "refuses", "refuses"),
    ("vextracti128","vextracti128 $0x1, %ymm1, %xmm0", "c4e37d39c801", "refuses", "refuses"),
    ("vpmaxsw",     "vpmaxsw %ymm1, %ymm2, %ymm0",     "c5edeec1",     "refuses", "refuses"),
    ("vpunpckhqdq", "vpunpckhqdq %xmm1, %xmm2, %xmm0", "c5e96dc1",     "refuses", "refuses"),
    ("vxorps",      "vxorps %ymm1, %ymm2, %ymm0",      "c5ec57c1",     "refuses", "executes"),
    ("vpminsw",     "vpminsw %ymm1, %ymm2, %ymm0",     "c5edeac1",     "refuses", "refuses"),
    ("vpunpckhdq",  "vpunpckhdq %xmm1, %xmm2, %xmm0",  "c5e96ac1",     "refuses", "refuses"),
    ("movhlps",     "movhlps %xmm1, %xmm0",            "0f12c1",       "refuses", "executes"),
    ("vpermq",      "vpermq $0x1b, %ymm1, %ymm0",      "c4e3fd00c11b", "refuses", "refuses"),
    ("vpsubusb",    "vpsubusb %xmm1, %xmm2, %xmm0",    "c5e9d8c1",     "refuses", "refuses"),
    ("pabsw",       "pabsw %xmm1, %xmm0",              "660f381dc1",   "refuses", "refuses"),
    ("cvtsd2ss",    "cvtsd2ss %xmm1, %xmm0",           "f20f5ac1",     "refuses", "executes"),
    ("divsd",       "divsd %xmm1, %xmm0",              "f20f5ec1",     "refuses", "executes"),
    ("vpunpckhbw",  "vpunpckhbw %ymm1, %ymm2, %ymm0",  "c5ed68c1",     "refuses", "refuses"),
    ("pinsrw",      "pinsrw $0x3, %ecx, %xmm0",        "660fc4c103",   "refuses", "refuses"),
    ("packuswb_mmx","packuswb %mm1, %mm0",             "0f67c1",       "executes", "executes"),
    ("comisd",      "comisd %xmm1, %xmm0",             "660f2fc1",     "refuses", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # P2 BATCH 27 — ranks 2-24 of `p2_roster.py --unprobed`, 23 pairs.
    # Rank 1 `vzeroupper` / `AVX (state)` is SKIPPED, again and deliberately:
    # `probe_bucket` reads the bucket off the OPERANDS and that bucket has none,
    # so a probe for it runs, has its verdict DISCARDED, and leaves the pair
    # exactly as unasked as before (D128 §5).  Named here so the next head does
    # not spend a probe rediscovering it.
    # ⛔ EVERY `hx` BELOW CAME FROM `clang`, none was typed; D128's gate
    # re-derives all of them on BOTH disassemblers at every CI run.
    #
    # ⭐⭐ THE PREDICTION ROUTE CHANGED THIS BATCH, BECAUSE b26's ROUTE FAILED.
    # b26 predicted from SIBLING BASE RATES and got five wrong, all in the same
    # direction, four of them by inferring a VEX-128 verdict from an SSE-legacy
    # sibling.  So b27's declarations were read off x86isa's own instruction
    # listing instead, `machine/inst-listing.lisp`, at THE ENTRY WHOSE ENCODING
    # MATCHES THE BYTES CLANG PRODUCED (VEX/EVEX class, vector length, prefix,
    # opcode, /reg).  A `'NIL` semantic-function slot ⇒ declare refuses.
    # ⛔⛔ CORRECTED BY D132: THIS PARAGRAPH ORIGINALLY CALLED THE LISTING "A
    # SECOND SOURCE" AND IT IS NOT ONE.  `machine/dispatch-creator.lisp` includes
    # `inst-listing` and builds the opcode dispatch FROM it, so the slot read
    # here is the datum that DECIDES the running machine's behaviour.  The
    # listing and the machine are ONE source read two ways.  ⇒ the 23 of 23 below
    # is not a model of the oracle proving itself; it is this reading proving
    # FAITHFUL.  A miss would have been the finding.  See
    # `scripts/p2_oracle_support.py`, which generalises the read and scores it on
    # all 168 measured pairs.
    # ⚠️ The CR4=0 column is predicted too, and independently: MMX needs neither
    # OSFXSR nor OSXMMEXCPT, so the four MMX forms are predicted to execute in
    # BOTH arms (as the shipped `packuswb_mmx` row does), and every SSE/AVX form
    # to refuse at CR4=0.  A miss in that column is its own finding.
    #
    # ⭐⭐ THE RESULT: 23 OF 23, IN BOTH COLUMNS (46 of 46 cells), against b26's
    # 18 of 23 on the base-rate route.  ⛔ AND A GREEN THAT EASY IS A SUSPECT —
    # the pricing below is what it bought, and chasing it is what found D132's
    # correction above.  Three naive rules scored on the same 23, on the
    # published CR4=0x600 column:
    #     "always refuses"                    17 / 23
    #     "always executes"                    6 / 23
    #     "refuse iff VEX/EVEX (v-prefixed)"  20 / 23   <- the best baseline
    #     THE CATALOGUE ROUTE                 23 / 23
    # It beats the best baseline on exactly three rows, and they are the three
    # that discriminate: `pmuldq` and `movntdq` are legacy SSE forms the baseline
    # calls executes and the oracle REFUSES (no semantic function), and
    # `vpcmpeqw` is a VEX.256 form the baseline calls refuses and the oracle
    # EXECUTES.  ⚠️ The probe is also demonstrably not stuck: three distinct
    # verdict patterns came back in one run — (executes, executes) x4,
    # (refuses, executes) x2, (refuses, refuses) x17.
    # ⛔ WHAT THIS DOES NOT LICENSE: the remaining 258 pairs.  A batch cannot be
    # sampled ([[feedback-a-batch-cannot-be-sampled]]) — this is 23 asked pairs
    # across 5 buckets, not a proof about the route.  The catalogue stays a
    # SCREEN that makes a prediction scorable; `measured_availability` still
    # publishes only what ACL2 executed.
    ("vpsrlw_y",       "vpsrlw $0x2, %ymm1, %ymm0",           "c5fd71d102",   "refuses", "refuses"),
    ("pmuldq",         "pmuldq %xmm1, %xmm0",                 "660f3828c1",   "refuses", "refuses"),
    ("vpshufd_y",      "vpshufd $0x1b, %ymm1, %ymm0",         "c5fd70c11b",   "refuses", "refuses"),
    ("vpbroadcastw_y", "vpbroadcastw %xmm1, %ymm0",           "c4e27d79c1",   "refuses", "refuses"),
    ("vpminsd_y",      "vpminsd %ymm1, %ymm2, %ymm0",         "c4e26d39c1",   "refuses", "refuses"),
    ("vpmaxsd_y",      "vpmaxsd %ymm1, %ymm2, %ymm0",         "c4e26d3dc1",   "refuses", "refuses"),
    ("vpmovzxbw_y",    "vpmovzxbw %xmm1, %ymm0",              "c4e27d30c1",   "refuses", "refuses"),
    ("vpblendd_y",     "vpblendd $0x5, %ymm1, %ymm2, %ymm0",  "c4e36d02c105", "refuses", "refuses"),
    ("vpsrld_y",       "vpsrld $0x2, %ymm1, %ymm0",           "c5fd72d102",   "refuses", "refuses"),
    ("vpsubsw_z",      "vpsubsw %zmm1, %zmm2, %zmm0",         "62f16d48e9c1", "refuses", "refuses"),
    ("vpsadbw_y",      "vpsadbw %ymm1, %ymm2, %ymm0",         "c5edf6c1",     "refuses", "refuses"),
    ("vpbroadcastq_y", "vpbroadcastq %xmm1, %ymm0",           "c4e27d59c1",   "refuses", "refuses"),
    ("psraw_mmx",      "psraw %mm1, %mm0",                    "0fe1c1",       "executes", "executes"),
    ("comiss",         "comiss %xmm1, %xmm0",                 "0f2fc1",       "refuses", "executes"),
    ("vpmullw_y",      "vpmullw %ymm1, %ymm2, %ymm0",         "c5edd5c1",     "refuses", "refuses"),
    ("punpcklwd_mmx",  "punpcklwd %mm1, %mm0",                "0f61c1",       "executes", "executes"),
    ("punpckhbw_mmx",  "punpckhbw %mm1, %mm0",                "0f68c1",       "executes", "executes"),
    ("movntdq",        "movntdq %xmm0, (%rbx)",               "660fe703",     "refuses", "refuses"),
    ("vperm2f128_y",   "vperm2f128 $0x1, %ymm1, %ymm2, %ymm0","c4e36d06c101", "refuses", "refuses"),
    ("vpalignr_v",     "vpalignr $0x4, %xmm1, %xmm2, %xmm0",  "c4e3690fc104", "refuses", "refuses"),
    ("vbroadcasti128_y","vbroadcasti128 (%rbx), %ymm0",       "c4e27d5a03",   "refuses", "refuses"),
    ("psllw_mmx",      "psllw %mm1, %mm0",                    "0ff1c1",       "executes", "executes"),
    ("vpcmpeqw_y",     "vpcmpeqw %ymm1, %ymm2, %ymm0",        "c5ed75c1",     "refuses", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # P2 BATCH 28 — THE QUEUE REORDERED, AND THE FIRST BATCH THAT CAN FAIL.
    #
    # Not the top of `--unprobed` by demand: the top 23 of the 84 pairs
    # `scripts/p2_oracle_support.py` DERIVES as implemented, by demand. Same
    # census progress per pair, but every pair asked here is one that CAN BECOME
    # A DIFFERENTIAL VECTOR, which is what the project is for.
    #
    # ⛔⛔ AND THIS BATCH IS A REAL TEST WHERE BATCH 27 WAS NOT.  D132 established
    # that the listing GENERATES the dispatch, so asking a pair the listing calls
    # UNIMPLEMENTED can only confirm the read.  Asking one it calls IMPLEMENTED
    # is different: the machine can still refuse for reasons a static read cannot
    # see — bytes that do not decode to that entry, a feature-flag or CR4 gate,
    # or an ACL2 guard violation, which yields NO READING AT ALL rather than a
    # refusal (`cvtss2sd` at zero operands does exactly that, which is why it is
    # the operand control).  ⇒ every row here is a chance for the derived support
    # to be caught out, and a MISSING reading is a third outcome that is neither
    # verdict.
    #
    # ⚠️ SEVEN OF THESE MNEMONICS ARE ALREADY IN THIS TABLE AT SSE-legacy
    # (punpckhwd, pand, paddd, punpckldq, psrlq, por, psrlw) and are asked here
    # at MMX.  Distinct census keys, distinct labels, measured separately — the
    # thing b26 proved matters and D130 proved was silently broken.
    # ⛔ EVERY `hx` CAME FROM `clang`; none was typed.
    ("divss",           "divss %xmm1, %xmm0",                "f30f5ec1",      "refuses", "executes"),
    ("vpandn_v",        "vpandn %xmm1, %xmm2, %xmm0",        "c5e9dfc1",      "refuses", "executes"),
    ("movhpd",          "movhpd (%rbx), %xmm0",              "660f1603",      "refuses", "executes"),
    ("cvttsd2si",       "cvttsd2si %xmm1, %eax",             "f20f2cc1",      "refuses", "executes"),
    ("punpckhwd_mmx",   "punpckhwd %mm1, %mm0",              "0f69c1",        "executes", "executes"),
    ("pand_mmx",        "pand %mm1, %mm0",                   "0fdbc1",        "executes", "executes"),
    ("movddup",         "movddup %xmm1, %xmm0",              "f20f12c1",      "refuses", "executes"),
    ("paddd_mmx",       "paddd %mm1, %mm0",                  "0ffec1",        "executes", "executes"),
    ("mulps",           "mulps %xmm1, %xmm0",                "0f59c1",        "refuses", "executes"),
    ("punpckldq_mmx",   "punpckldq %mm1, %mm0",              "0f62c1",        "executes", "executes"),
    ("psrlq_mmx",       "psrlq %mm1, %mm0",                  "0fd3c1",        "executes", "executes"),
    ("vpcmpgtw_v",      "vpcmpgtw %xmm1, %xmm2, %xmm0",      "c5e965c1",      "refuses", "executes"),
    ("addps",           "addps %xmm1, %xmm0",                "0f58c1",        "refuses", "executes"),
    ("vpsubb_v",        "vpsubb %xmm1, %xmm2, %xmm0",        "c5e9f8c1",      "refuses", "executes"),
    ("por_mmx",         "por %mm1, %mm0",                    "0febc1",        "executes", "executes"),
    ("xorps",           "xorps %xmm1, %xmm0",                "0f57c1",        "refuses", "executes"),
    ("cvttss2si",       "cvttss2si %xmm1, %eax",             "f30f2cc1",      "refuses", "executes"),
    ("punpckhdq_mmx",   "punpckhdq %mm1, %mm0",              "0f6ac1",        "executes", "executes"),
    ("movlhps",         "movlhps %xmm1, %xmm0",              "0f16c1",        "refuses", "executes"),
    ("psrlw_mmx",       "psrlw %mm1, %mm0",                  "0fd1c1",        "executes", "executes"),
    ("andps",           "andps %xmm1, %xmm0",                "0f54c1",        "refuses", "executes"),
    ("vpcmpgtb_v",      "vpcmpgtb %xmm1, %xmm2, %xmm0",      "c5e964c1",      "refuses", "executes"),
    ("movlpd",          "movlpd (%rbx), %xmm0",              "660f1203",      "refuses", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # P2 BATCH 29 — the next 23 pairs the derived support calls IMPLEMENTED,
    # and the FP-heaviest batch yet, which is the point.  Eleven rows are
    # floating point (sqrtss, sqrtsd, cvtss2si, cvtsd2si, minss/minsd,
    # maxss/maxsd, ucomiss/ucomisd, subps), and an ACL2 GUARD VIOLATION is the
    # one divergence class that yields NO READING AT ALL rather than a verdict.
    # ⚠️ PRICED BEFORE THE RUN, NOT EXPLAINED AFTER: at xmm0=0x4040..40 and
    # xmm1=0x4020..20 every single lane is 3.0078125 / 2.5039..., every double
    # lane 32.25 / 8.2539..., all NORMAL POSITIVE — no NaN, no denormal, no zero
    # divisor, no negative root, both conversions far inside int32.  So no guard
    # violation is expected; if one fires it is the finding, and `p2_run` reports
    # a MISSING reading separately because a missing reading is not a refusal.
    # ⚠️ psllq, psrad and pcmpgtb already sit at SSE-legacy and are asked here at
    # MMX — distinct keys, distinct labels, measured separately.
    # ⛔ EVERY `hx` CAME FROM `clang`; none was typed.
    ("vpaddb_y",       "vpaddb %ymm1, %ymm2, %ymm0",      "c5edfcc1",      "refuses", "executes"),
    ("minsd",          "minsd %xmm1, %xmm0",              "f20f5dc1",      "refuses", "executes"),
    ("maxss",          "maxss %xmm1, %xmm0",              "f30f5fc1",      "refuses", "executes"),
    ("psllq_mmx",      "psllq %mm1, %mm0",                "0ff3c1",        "executes", "executes"),
    ("psrad_mmx",      "psrad %mm1, %mm0",                "0fe2c1",        "executes", "executes"),
    ("minss",          "minss %xmm1, %xmm0",              "f30f5dc1",      "refuses", "executes"),
    ("vmovddup_v",     "vmovddup %xmm1, %xmm0",           "c5fb12c1",      "refuses", "executes"),
    ("maxsd",          "maxsd %xmm1, %xmm0",              "f20f5fc1",      "refuses", "executes"),
    ("ucomiss",        "ucomiss %xmm1, %xmm0",            "0f2ec1",        "refuses", "executes"),
    ("vpcmpeqb_y",     "vpcmpeqb %ymm1, %ymm2, %ymm0",    "c5ed74c1",      "refuses", "executes"),
    ("vpcmpeqd_y",     "vpcmpeqd %ymm1, %ymm2, %ymm0",    "c5ed76c1",      "refuses", "executes"),
    ("cvtss2si",       "cvtss2si %xmm1, %eax",            "f30f2dc1",      "refuses", "executes"),
    ("andpd",          "andpd %xmm1, %xmm0",              "660f54c1",      "refuses", "executes"),
    ("subps",          "subps %xmm1, %xmm0",              "0f5cc1",        "refuses", "executes"),
    ("ucomisd",        "ucomisd %xmm1, %xmm0",            "660f2ec1",      "refuses", "executes"),
    ("sqrtss",         "sqrtss %xmm1, %xmm0",             "f30f51c1",      "refuses", "executes"),
    ("movupd",         "movupd (%rbx), %xmm0",            "660f1003",      "refuses", "executes"),
    ("movlps",         "movlps (%rbx), %xmm0",            "0f1203",        "refuses", "executes"),
    ("psubb_mmx",      "psubb %mm1, %mm0",                "0ff8c1",        "executes", "executes"),
    ("cvtsd2si",       "cvtsd2si %xmm1, %eax",            "f20f2dc1",      "refuses", "executes"),
    ("sqrtsd",         "sqrtsd %xmm1, %xmm0",             "f20f51c1",      "refuses", "executes"),
    ("pcmpgtb_mmx",    "pcmpgtb %mm1, %mm0",              "0f64c1",        "executes", "executes"),
    ("vpcmpgtd_y",     "vpcmpgtd %ymm1, %ymm2, %ymm0",    "c5ed66c1",      "refuses", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # P2 BATCH 30 — THE IMPLEMENTED REMAINDER, EXHAUSTED IN ONE BATCH.
    # Not "the next 23": ALL 38 pairs that `scripts/p2_oracle_support.py`
    # reads as IMPLEMENTED in x86isa's instruction listing, 1,317 instructions
    # of census demand.  After this batch the derived-support queue holds NO
    # implemented pair that has never been asked, and what remains unasked is
    # 158 pairs the listing says are NOT implemented plus 16 whose names it
    # does not carry.
    # ⭐ WHY ONE BATCH AND NOT TWO.  The costs that scale with BATCHES rather
    # than rows are the whole cost here: one ACL2 run (13.5 s for the table,
    # not per row), one `ci_local --job build`, one DECISIONS entry, one
    # roster regeneration, one commit.  The costs that scale with ROWS —
    # a spelling chosen, an encoding taken from clang, a verdict predicted —
    # are identical whether they are spread over one batch or two.  Splitting
    # would have bought nothing and paid the fixed cost twice
    # ([[feedback-measure-tokens-per-request]]: the unit of cost is the BATCH).
    # ⛔ AND IT DOES NOT WEAKEN THE TEST.  Each row is scored independently
    # against a declaration hashed before ACL2 ran; 38 rows that could each
    # fail is a STRICTLY STRONGER run than 23 that could, not a laxer one.
    # ⛔ EVERY `hx` CAME FROM `clang` (one assembly unit, one `objdump -d`,
    # the addresses checked CONSECUTIVE so the row/instruction zip is verified
    # rather than assumed); none was typed.
    # ⚠️ THE NINE MMX ROWS ARE DECLARED (executes, executes).  MMX does not go
    # through CR4.OSFXSR, so the CR4=0 arm is not a refusal for them — the
    # precedent is batch 29's psllq/psrad/psubb/pcmpgtb at MMX.  Ten mnemonics
    # here already sit at SSE-legacy (psrld, paddb, pcmpgtw, pslld, pcmpeqd,
    # pcmpeqb, pcmpeqw, psubd, pcmpgtd) and are asked here at MMX: DISTINCT
    # census keys, distinct labels, measured separately.
    # ⚠️ THE FP RISK, PRICED BEFORE THE RUN AND NOT EXPLAINED AFTER.  Nine rows
    # do FP ARITHMETIC (addpd, subpd, mulpd, divpd, divps, maxps, minps,
    # sqrtps, cvtpd2ps) and an ACL2 GUARD VIOLATION is the outcome that is
    # NEITHER verdict — it yields no reading at all.  At XMM0_NZ/XMM1_NZ the
    # double lanes are 32.501960784313724 and 8.125246051728084, the single
    # lanes 3.0039215087890625 and 2.5039138793945312, and EVERY result was
    # computed before the run: add 40.627207 · sub 24.376715 · mul 264.086429
    # · div 4.00012 (pd) / 1.199690 (ps) · max 3.003922 · min 2.503914 ·
    # sqrt 1.582376 · cvtpd2ps 8.125246 — all NORMAL, no NaN, no denormal, no
    # Inf, no zero divisor, no negative root, the conversion far inside float
    # range.  So none is expected; a firing is the FINDING, and `p2_run`
    # reports a MISSING reading separately because it is not a refusal.
    # ⚠️ movmskps and vmovmskps write a GPR, not a vector register (the b29
    # precedent is cvtss2si); probe_bucket reads the bucket off `%xmm`.
    # ⛔ DECLARATION SEALED BEFORE ACL2 RAN: sha256 of the 38 rows below
    # = 6e8474ff4f07771264068577b88644d49e94954752cecf2d5d1815c2609ff942,
    # 2026-09-05T20:02:18Z.
    ("psrld_mmx",       "psrld %mm1, %mm0",                  "0fd2c1",          "executes", "executes"),
    ("paddb_mmx",       "paddb %mm1, %mm0",                  "0ffcc1",          "executes", "executes"),
    ("pcmpgtw_mmx",     "pcmpgtw %mm1, %mm0",                "0f65c1",          "executes", "executes"),
    ("pslld_mmx",       "pslld %mm1, %mm0",                  "0ff2c1",          "executes", "executes"),
    ("pcmpeqd_mmx",     "pcmpeqd %mm1, %mm0",                "0f76c1",          "executes", "executes"),
    ("pcmpeqb_mmx",     "pcmpeqb %mm1, %mm0",                "0f74c1",          "executes", "executes"),
    ("pcmpeqw_mmx",     "pcmpeqw %mm1, %mm0",                "0f75c1",          "executes", "executes"),
    ("psubd_mmx",       "psubd %mm1, %mm0",                  "0ffac1",          "executes", "executes"),
    ("pcmpgtd_mmx",     "pcmpgtd %mm1, %mm0",                "0f66c1",          "executes", "executes"),
    ("shufpd",          "shufpd $0x1, %xmm1, %xmm0",         "660fc6c101",      "refuses", "executes"),
    ("xorpd",           "xorpd %xmm1, %xmm0",                "660f57c1",        "refuses", "executes"),
    ("unpcklps",        "unpcklps %xmm1, %xmm0",             "0f14c1",          "refuses", "executes"),
    ("mulpd",           "mulpd %xmm1, %xmm0",                "660f59c1",        "refuses", "executes"),
    ("addpd",           "addpd %xmm1, %xmm0",                "660f58c1",        "refuses", "executes"),
    ("andnps",          "andnps %xmm1, %xmm0",               "0f55c1",          "refuses", "executes"),
    ("movmskps",        "movmskps %xmm1, %eax",              "0f50c1",          "refuses", "executes"),
    ("andnpd",          "andnpd %xmm1, %xmm0",               "660f55c1",        "refuses", "executes"),
    ("unpcklpd",        "unpcklpd %xmm1, %xmm0",             "660f14c1",        "refuses", "executes"),
    ("orps",            "orps %xmm1, %xmm0",                 "0f56c1",          "refuses", "executes"),
    ("unpckhps",        "unpckhps %xmm1, %xmm0",             "0f15c1",          "refuses", "executes"),
    ("orpd",            "orpd %xmm1, %xmm0",                 "660f56c1",        "refuses", "executes"),
    ("subpd",           "subpd %xmm1, %xmm0",                "660f5cc1",        "refuses", "executes"),
    ("maxps",           "maxps %xmm1, %xmm0",                "0f5fc1",          "refuses", "executes"),
    ("minps",           "minps %xmm1, %xmm0",                "0f5dc1",          "refuses", "executes"),
    ("unpckhpd",        "unpckhpd %xmm1, %xmm0",             "660f15c1",        "refuses", "executes"),
    ("divps",           "divps %xmm1, %xmm0",                "0f5ec1",          "refuses", "executes"),
    ("divpd",           "divpd %xmm1, %xmm0",                "660f5ec1",        "refuses", "executes"),
    ("sqrtps",          "sqrtps %xmm1, %xmm0",               "0f51c1",          "refuses", "executes"),
    ("cvtpd2ps",        "cvtpd2ps %xmm1, %xmm0",             "660f5ac1",        "refuses", "executes"),
    ("vpaddq_v",        "vpaddq %xmm1, %xmm2, %xmm0",        "c5e9d4c1",        "refuses", "executes"),
    ("vmovupd_v",       "vmovupd %xmm1, %xmm0",              "c5f910c1",        "refuses", "executes"),
    ("vmovmskps_v",     "vmovmskps %xmm1, %eax",             "c5f850c1",        "refuses", "executes"),
    ("vandps_v",        "vandps %xmm1, %xmm2, %xmm0",        "c5e854c1",        "refuses", "executes"),
    ("vxorpd_v",        "vxorpd %xmm1, %xmm2, %xmm0",        "c5e957c1",        "refuses", "executes"),
    ("vorps_v",         "vorps %xmm1, %xmm2, %xmm0",         "c5e856c1",        "refuses", "executes"),
    ("vmovups_y",       "vmovups %ymm1, %ymm0",              "c5fc10c1",        "refuses", "executes"),
    ("vmovapd_y",       "vmovapd %ymm1, %ymm0",              "c5fd28c1",        "refuses", "executes"),
    ("vpcmpeqq_y",      "vpcmpeqq %ymm1, %ymm2, %ymm0",      "c4e26d29c1",      "refuses", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # P2 BATCH 31 — THE TWO PAIRS THE CATALOGUE READER WAS HIDING (D138).
    # After batch 30 the derived-support queue reported `x86isa IMPLEMENTS 0
    # pairs`.  That was an artifact of the READER, not a fact about x86isa:
    # the census spells these with clang's operand-size suffix (`cvtsi2sdq`)
    # and the listing spells them without it (`CVTSI2SD`), so the join missed
    # and both landed in the "absent under this name" pile.  Resolved BY
    # ENCODING in `scripts/resolve_names.py` — #xF2A with :F2 / :F3, no VEX —
    # and x86isa IMPLEMENTS both.  192 instructions of census demand.
    # ⛔ NEVER BY STRIPPING THE SUFFIX.  That rule would also have to invent
    # `pextrd -> pextrd/q`, and no edit of the string `pextrd` produces
    # `pextrd/q` — the listing's name is two widths sharing one entry.  D100
    # published a phantom row on exactly that kind of key.
    # ⚠️ THE SOURCE IS A GPR, WHICH IS A DIMENSION THIS PROBE DOES NOT VARY —
    # so it was checked rather than assumed.  `measure_cr4`'s
    # `init-x86-state-64` call sets gprs `((0 . #x400000) (3 . #x2000))`, so
    # RAX = 0x400000 = 4,194,304 = 2^22: NON-ZERO and exactly representable in
    # both float and double.  Had RAX been 0 these would convert 0 -> 0.0 and
    # risk the SSE-POST-COMP guard violation that yields NO READING — the
    # `cvtss2sd`-at-zero failure the operand control exists for.  It is not
    # zero, so no guard violation is expected and a firing is the finding.
    # ⛔ BOTH `hx` FROM `clang`; the disassembler prints `cvtsi2sd`/`cvtsi2ss`,
    # which is the name difference this batch is about, visible in the bytes.
    # ⛔ DECLARATION SEALED BEFORE ACL2 RAN: sha256 of the 2 rows below
    # = a32e3399e00d67a53c15ce9d517ea40634e41d99306a800683acdcc41198326b,
    # 2026-09-05T20:33:02Z.
    ("cvtsi2sdq",      "cvtsi2sdq %rax, %xmm0",             "f2480f2ac0",      "refuses", "executes"),
    ("cvtsi2ssq",      "cvtsi2ssq %rax, %xmm0",             "f3480f2ac0",      "refuses", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # P2 BATCH 33 — `vzeroupper`, RANK 1 OF THE UNASKED LIST SINCE BATCH 26 AND
    # SKIPPED THREE TIMES (D128 §5, D138 §3) because `probe_bucket` read the
    # bucket off the OPERANDS and this form has none, so a probe for it ran, had
    # its verdict DISCARDED, and left the pair exactly as unasked as before.
    # D143 delegated `probe_bucket` to the census's own rule, which buckets it
    # `AVX (state)` out of the table the census keeps for operand-free forms.
    # 1,241 instructions; the ONLY pair x86isa implements that had never been
    # asked.
    #
    # ⛔ `hx` FROM `clang`, NOT TYPED: `c5f877`, and BOTH disassemblers agree
    # (LLVM `objdump` and GNU `objdump` — D128's gate re-derives it every run).
    #
    # ⭐ AND THAT x86isa IMPLEMENTS IT WAS CHECKED AT THE OBJECT, not inherited
    # from D138's reading of the catalogue: `inst-listing.lisp:9040` names
    # `x86-vzeroupper` as the VEX.128 form's semantic function, and the function
    # is DEFINED at `machine/instructions/fp/non-arith.lisp:50`. A catalogue can
    # name a function that does not exist; this one does.
    # [[feedback-the-oracle-is-evidence-not-the-specification]]
    #
    # ⚠️⚠️ THE DECLARATION, AND IT IS "REFUSES" IN BOTH ARMS — which is NOT what
    # "x86isa implements it" would lead you to predict, and is the reason to write
    # it down before running. The listing's exception spec is
    # `(CHK-EXC :TYPE-8 (:AVX))`, and this probe's enabled arm sets
    # `CR4 = #x600` — OSFXSR | OSXMMEXCPT. **Bit 18, OSXSAVE, is not among them**,
    # so the AVX feature check cannot pass and the form should refuse at the very
    # CR4 the differential itself runs under. If that is right, the pair moves
    # from "implemented and never asked" to "implemented and not reachable under
    # this driver", which is a different fact about the same 1,241 instructions.
    # ⛔ DECLARATION SEALED BEFORE ACL2 RAN: sha256 of the row below
    # = 5dd51ed13de0175902fd23c41f60e8a9c285265fe1b998ded649e128c9818623,
    # 2026-09-05T23:50:22Z.
    #
    # ⛔⛔ AND THE DECLARATION WAS REFUTED BY THE RUN: measured `(refuses,
    # EXECUTES)`. The gate printed `vzeroupper: declared (refuses, refuses),
    # MEASURED (refuses, executes)` and went red, which is the seal doing its job
    # — a prediction written after the fact would have been right by construction.
    #
    # ⇒ 🔑 THE ORACLE'S CATALOGUE DECLARES AN EXCEPTION CHECK ITS EXECUTION DOES
    # NOT PERFORM. `inst-listing.lisp` gives this form `(CHK-EXC :TYPE-8 (:AVX))`,
    # and `x86-vzeroupper` executes with `CR4 = #x600`, in which OSXSAVE (bit 18)
    # is clear and AVX therefore cannot be enabled on real hardware. The reasoning
    # that produced the prediction was sound about the SPEC and wrong about the
    # MACHINE. [[feedback-the-oracle-is-evidence-not-the-specification]]
    #
    # ⚠️ AND THE CONSEQUENCE IS A NOTE FOR WHOEVER MODELS THIS FORM, not a note
    # about this probe: an x86lean `vzeroupper` that DOES gate on CR4.OSXSAVE will
    # DISAGREE with this oracle on a machine where AVX is off, and the
    # differential will call that disagreement the model's. It is the oracle's.
    # A differential is blind to nothing here — it is the shared-rule case in
    # reverse, where the oracle implements FEWER rules than the spec.
    # [[feedback-two-defects-that-cancel-survive-a-green-run]]
    ("vzeroupper",     "vzeroupper",              "c5f877",       "refuses",  "executes"),
    # ══════════════════════════════════════════════════════════════════
    # 2026-09-06 — `pandn` AT `MMX (mm)`, THE LAST IMPLEMENTED PAIR THE
    # AVAILABILITY CENSUS HAD NEVER ASKED.
    #
    # ⛔⛔ AND THE QUEUE ROW THAT SENT ME HERE WAS STALE IN BOTH HALVES.  Item 1
    # said *"what remains, and it needs the oracle: a probe row for `vzeroupper`
    # … after which the unasked remainder's implemented column goes from 1 pair /
    # 1,241 instructions to 0, and the availability census is finished"*.  The
    # `vzeroupper` row EXISTS, was run, and its sealed declaration was REFUTED by
    # the run (it is the row above).  And the column did not go to 0: it reads
    # **1 pair / 88** today, because `pandn` is covered at `xmm` (P2 batch 34) and
    # SURFACED at `mm`, which is a different key.
    # ⇒ 🔑 A PREDICTION ABOUT A TOTAL, WRITTEN BEFORE THE ACT, IS A PREDICTION
    # THAT THE SET WILL NOT MOVE UNDERNEATH IT — and the act that discharges one
    # row is exactly the kind of act that adds another.  Right in direction,
    # wrong in value, and it read as arithmetic.
    # [[feedback-a-census-is-per-key-not-per-name]]
    #
    # ⛔ `hx` FROM `clang`, NOT TYPED: `clang -target x86_64-unknown-linux-gnu`
    # over ONE assembly unit containing both `pandn %mm1, %mm0` and, as a
    # POSITIVE CONTROL ON MY OWN RECIPE, `pand %mm1, %mm0` — whose disassembly
    # came back `0fdbc1`, byte-identical to the `pand_mmx` row already shipped
    # here.  A recipe that reproduces a row already in the table is a recipe I
    # can quote the other row from.
    #
    # ⭐ AND THE PREDICTION RESTS ON THE OBJECT, not on the catalogue's word.
    # `inst-listing.lisp:11605` and `:11391` are IDENTICAL IN EVERY FIELD BUT THE
    # OPCODE — same `:PFX :NO-PREFIX`, same `:FEAT '(:MMX)`, same
    # `(ARG :OP1 '(P Q) :OP2 '(Q Q))`, same exception check
    # `(CHK-EXC :TYPE-22-7 (:MMX))`, and the SAME semantic function
    # `X86-PAND/PANDN/POR/PXOR-MMX`, which is DEFINED at
    # `machine/instructions/logical.lisp:53`.  `pand %mm1, %mm0` is a MEASURED
    # row here reading (executes, executes).
    # ⇒ so this predicts (executes, executes) from a measured sibling reached
    # through the same defined function, and what the probe actually tests is the
    # DISPATCH of `0F DF` with no prefix — the one thing the two entries do not
    # share.
    #
    # ⚠️ WHAT THIS PREDICTION IS WORTH, SAID BEFORE THE RUN: it is close to the
    # null model for this table — every shipped MMX row executes in both arms
    # EXCEPT `pshufw`, which refuses in both.  So a green here is weak evidence
    # about the ORACLE and is not claimed as more.  It is exactly the evidence the
    # CENSUS needs, whose question is not "is this surprising" but "has this pair
    # been ASKED".  [[feedback-score-the-null-model]]
    # ⚠️ AND MMX NEEDS NO CR4 BIT, so the two arms are expected to agree — which
    # is why the MMX rows are this file's control that the CR4 arm changes the
    # right thing, and why a DISAGREEMENT between the arms here would be a finding
    # about the driver rather than about `pandn`.
    #
    # ⛔ DECLARATION SEALED BEFORE ACL2 RAN: sha256 of the row below
    # = a8e42fdc011a58efee0b7624781e5a7cc3a2feba62096ca53748cca0efb8a542,
    # 2026-09-06T20:55:40Z.
    ("pandn_mmx",       "pandn %mm1, %mm0",                  "0fdfc1",        "executes", "executes"),
    # ══════════════════════════════════════════════════════════════════
    # CVTSI-MEM-PROBE (QUEUE, from D257; D298) — THE MEMORY SHAPE OF THREE WIDTH KEYS.
    # D257 pooled the register and memory shapes of `cvtsi2s[sd][lq]` under one
    # (mnemonic, bucket) key, so the register rows above were crediting ~960
    # memory-source instructions of demand that no probe had asked about. Batch 39's
    # vectors answered `cvtsi2sdl` and `cvtss2sd` at memory; these three were still
    # owed. Same key as their register rows, so `measured_availability`'s conflict
    # rule is the comparison: a disagreement is a FINDING and refuses the table.
    # ⚠️ THE SOURCE IS MEMORY AT (%rbx) = 0x2000, WHICH THIS PROBE DOES NOT WRITE, so
    # it reads 0. An INTEGER source at zero converts to +0.0 and executes (D258 §2);
    # the zero-source guard violation is `cvtss2sd`'s, a FLOAT source, and is why
    # that key is not probed here.
    # ⛔ `hx` FROM `clang`, and LLVM and GNU `objdump` agree on all three.
    # ⛔ DECLARATION SEALED BEFORE ACL2 RAN: sha256 of the 3 rows below
    # = 90cb19b494b498bcb355d29755707f8047a9b1cb196976c6cecb7f2531f57649,
    # 2026-09-24T01:09:28Z.
    ("cvtsi2sdq_m",     "cvtsi2sdq (%rbx), %xmm0",           "f2480f2a03",      "refuses", "executes"),
    ("cvtsi2ssl_m",     "cvtsi2ssl (%rbx), %xmm0",           "f30f2a03",        "refuses", "executes"),
    ("cvtsi2ssq_m",     "cvtsi2ssq (%rbx), %xmm0",           "f3480f2a03",      "refuses", "executes"),
    # ⭐⭐ D407 / D408 — THE MMX FORMS THE SILICON REFEREE TOOK, ASKED BY EXECUTION. inst-listing.lisp at the pin names no
    #    handler (`'NIL`) for their NP forms; a catalogue reading is a hypothesis (D330), so each is declared `refuses` in
    #    both arms and measured here. D407 refereed pmaxsw/psadbw/pavgb by silicon on the catalogue alone (pshufw has its
    #    own row above); D408 §1 owed this measurement before its five were refereed. Bytes from clang -arch x86_64.
    ("pmaxsw_mmx",     "pmaxsw %mm1, %mm0",       "0feec1",       "refuses",  "refuses"),
    ("psadbw_mmx",     "psadbw %mm1, %mm0",       "0ff6c1",       "refuses",  "refuses"),
    ("pavgb_mmx",      "pavgb %mm1, %mm0",        "0fe0c1",       "refuses",  "refuses"),
    ("pminsw_mmx",     "pminsw %mm1, %mm0",       "0feac1",       "refuses",  "refuses"),
    ("pavgw_mmx",      "pavgw %mm1, %mm0",        "0fe3c1",       "refuses",  "refuses"),
    ("pmulhrsw_mmx",   "pmulhrsw %mm1, %mm0",     "0f380bc1",     "refuses",  "refuses"),
    ("pmaddubsw_mmx",  "pmaddubsw %mm1, %mm0",    "0f3804c1",     "refuses",  "refuses"),
    ("pmulhuw_mmx",    "pmulhuw %mm1, %mm0",      "0fe4c1",       "refuses",  "refuses"),
    # ⭐ D411 §4 (i) — D408 §1 CLASS (iii), all ten, asked by execution in one act before any of them is refereed (part A's
    #    three first, and B–D's seven measured once). The catalogue reads `'NIL` for each NP form. Bytes from clang -arch x86_64.
    ("pabsw_mmx",      "pabsw %mm1, %mm0",        "0f381dc1",     "refuses",  "refuses"),
    ("pmovmskb_mmx",   "pmovmskb %mm1, %eax",     "0fd7c1",       "refuses",  "refuses"),
    ("movntq_mmx",     "movntq %mm0, (%rbx)",     "0fe703",       "refuses",  "refuses"),
    ("pshufb_mmx",     "pshufb %mm1, %mm0",       "0f3800c1",     "refuses",  "refuses"),
    ("palignr_mmx",    "palignr $3, %mm1, %mm0",  "0f3a0fc103",   "refuses",  "refuses"),
    ("pinsrw_mmx",     "pinsrw $1, %eax, %mm0",   "0fc4c001",     "refuses",  "refuses"),
    ("pextrw_mmx",     "pextrw $1, %mm1, %eax",   "0fc5c101",     "refuses",  "refuses"),
    ("pminub_mmx",     "pminub %mm1, %mm0",       "0fdac1",       "refuses",  "refuses"),
    ("pmaxub_mmx",     "pmaxub %mm1, %mm0",       "0fdec1",       "refuses",  "refuses"),
    ("psignw_mmx",     "psignw %mm1, %mm0",       "0f3809c1",     "refuses",  "refuses"),
    # ⭐ D414 (i) — D411 §1 PART C AS AN XMM BATCH: the 66-prefixed register forms, asked by execution before any referee is
    #    fixed: nine here, because pminub and pmaxub are rows since P2 batch 16 (above). The catalogue reads NIL for each. Bytes from clang -arch x86_64. Their m128 forms are asked in
    #    the same act by a scratch driver (one form per mnemonic here, by this table's rule).
    ("pminuw",     "pminuw %xmm1, %xmm0",         "660f383ac1",   "refuses", "refuses"),
    ("pmaxuw",     "pmaxuw %xmm1, %xmm0",         "660f383ec1",   "refuses", "refuses"),
    ("pminsd",     "pminsd %xmm1, %xmm0",         "660f3839c1",   "refuses", "refuses"),
    ("pmaxsd",     "pmaxsd %xmm1, %xmm0",         "660f383dc1",   "refuses", "refuses"),
    ("pminud",     "pminud %xmm1, %xmm0",         "660f383bc1",   "refuses", "refuses"),
    ("pmaxud",     "pmaxud %xmm1, %xmm0",         "660f383fc1",   "refuses", "refuses"),
    ("psignb",     "psignb %xmm1, %xmm0",         "660f3808c1",   "refuses", "refuses"),
    ("psignw",     "psignw %xmm1, %xmm0",         "660f3809c1",   "refuses", "refuses"),
    ("psignd",     "psignd %xmm1, %xmm0",         "660f380ac1",   "refuses", "refuses"),
    # ⭐ D415 (i) — D411 §1 PART D: the register forms not yet asked (pinsrw xmm is a row above; pinsrw/pextrw mm are D411's;
    #    pinsrd/q and pextrd/q are D336's). For the first time in this series the VEX register forms are asked too: x86isa
    #    executes some VEX forms (`vxorps` at 0x600), so a VEX catalogue NIL is the same hypothesis as a legacy one. Bytes
    #    from clang -arch x86_64. The memory forms, AND pextrw's 0F 3A 15 register encoding, are asked in the same act by a
    #    scratch driver: no assembler text produces 3A 15 at a register (it chooses C5), so a row here would fail the
    #    encoding gate, whose `asm` must assemble to the `hx` that runs (it did, at a1ef030: declared 660f3a15c803,
    #    assembler 660fc5c103). A `.byte` asm would publish the key `.byte`.
    ("pinsrb",       "pinsrb $5, %ecx, %xmm0",          "660f3a20c105",   "refuses", "refuses"),
    ("pextrb",       "pextrb $5, %xmm1, %eax",          "660f3a14c805",   "refuses", "refuses"),
    ("pextrw",       "pextrw $3, %xmm1, %eax",          "660fc5c103",     "refuses", "refuses"),
    ("vpinsrb",      "vpinsrb $5, %ecx, %xmm2, %xmm0",  "c4e36920c105",   "refuses", "refuses"),
    ("vpinsrw",      "vpinsrw $3, %ecx, %xmm2, %xmm0",  "c5e9c4c103",     "refuses", "refuses"),
    ("vpinsrd",      "vpinsrd $1, %ecx, %xmm2, %xmm0",  "c4e36922c101",   "refuses", "refuses"),
    ("vpinsrq",      "vpinsrq $1, %rcx, %xmm2, %xmm0",  "c4e3e922c101",   "refuses", "refuses"),
    ("vpextrb",      "vpextrb $5, %xmm1, %eax",         "c4e37914c805",   "refuses", "refuses"),
    ("vpextrw",      "vpextrw $3, %xmm1, %eax",         "c5f9c5c103",     "refuses", "refuses"),
    ("vpextrd",      "vpextrd $1, %xmm1, %eax",         "c4e37916c801",   "refuses", "refuses"),
    ("vpextrq",      "vpextrq $1, %xmm1, %rax",         "c4e3f916c801",   "refuses", "refuses"),
    # ⭐ THE CONTROLS, one in each direction, in BOTH arms.
    ("CONTROL:mov",    "movl %ecx, (%rbx)",       "890b",         "executes", "executes"),
    ("CONTROL:movnti", "movntil %ecx, (%rbx)",    "0fc30b",       "refuses",  "refuses"),
]


def measure_cr4(forms, ctrs):
    """One reading per form under a given CR4, taken through `init-x86-state-64`
    directly so the control-register argument is reachable.

    ⚠️ EVERY READING CARRIES ITS OWN LABEL IN THE OUTPUT LINE.  The first version
    of this probe printed unlabelled results and they were read off by POSITION,
    which is a reading no one can check and which was wrong the first time it was
    tried."""
    lines = ['(include-book "projects/x86isa/tools/execution/init-state" '
             ':dir :system :ttags :all)',
             '(include-book "projects/x86isa/machine/x86" :dir :system :ttags :all)',
             "(set-fmt-hard-right-margin 100000 state)",
             "(set-fmt-soft-right-margin 99000 state)",
             '(in-package "X86ISA")']
    for label, _asm, hx, _e0, _e1 in forms:
        mem = " ".join("(#x%016x . #x%s)" % (0x400000 + k, hx[2*k:2*k+2])
                       for k in range(len(hx) // 2))
        lines.append(
            "(b* (((mv flg x86) (init-x86-state-64 nil #x400000 "
            "'((0 . #x400000) (3 . #x2000)) %s nil nil nil nil nil #x2 '(%s) x86))"
            " (x86 (!app-view t x86))"
            # ⭐ THE OPERANDS, set AFTER init because init has no xmm argument.
            # See XMM0_NZ above for why zero was never a choice and why these
            # particular bytes are the ones that keep this an AVAILABILITY probe.
            " (x86 (!xmmi-size 16 0 #x%032x x86))"
            " (x86 (!xmmi-size 16 1 #x%032x x86))"
            " (x86 (x86-fetch-decode-execute x86)))"
            # ⛔⛔ D177 / QUEUE item 0(a) — RIP IS PRINTED **TWICE**, AND THE SECOND
            # COPY IS THE ONE THE CLASSIFIER READS.  `stalled` is computed BY ACL2
            # as a 0/1, so it means the same thing in every print-base; `rip` is the
            # raw value, kept because a gate that refuses must be able to say what it
            # saw.  They are cross-checked below and a DISAGREEMENT IS THE FINDING.
            # ⚠️ WHY NOT JUST PARSE `rip`, WHICH IS WHAT `measure` DOES.  `measure`
            # reads the DRIVER's output, and the driver prints rip through
            # `x86l-hex(...,16)` (x86isa_driver.lisp:158) — so its
            # `rip=([0-9a-f]+)` + `int(...,16)` is right THERE.  This function builds
            # a standalone drive that never loads the driver, so `~x` prints in ACL2's
            # ambient print-base, MEASURED to be 10 (`~x` of 255 came back "255", not
            # "ff").  Copying the sibling regex here would compute
            # int("4194304",16) = 68174084, miss ENTRY_RIP, fall to the residual and
            # score the stall as `executes` — D170's exact defect, re-created inside
            # the repair for D170.  [[feedback-two-readings-are-not-two-witnesses]]
            ' (prog2$ (cw "P2RESULT tag=%s flg=~x0 refused=~x1 rip=~x2 stalled=~x3~%%" flg'
            " (if (or (ms x86) (fault x86)) 1 0) (rip x86)"
            " (if (equal (rip x86) #x%06x) 1 0)) x86))"
            % (ctrs, mem, XMM0_NZ, XMM1_NZ, tag_of(label), ENTRY_RIP))
    tmp = scratch.mkdtemp(prefix="x86lean-p2-")
    drive = os.path.join(tmp, "drive.lsp")
    open(drive, "w", encoding="utf-8").write("\n".join(lines) + "\n")
    out = os.path.join(tmp, "out.txt")
    with open(out, "w", encoding="utf-8") as fh:
        subprocess.run([ACL2], stdin=open(drive, encoding="utf-8"), stdout=fh,
                       stderr=subprocess.STDOUT)
    got = {}
    text = open(out, encoding="utf-8").read()
    # ⛔ THREE-VALUED, IN D170's ORDER: refused first, then stalled, then the
    # residual.  Before D177 this line was `refuses if refused else executes` —
    # the two-valued classifier D170's own headline condemns, still live in the
    # table the availability answer is BUILT from while `FORMS` 800 lines above
    # already declared `movmskps` a stall.
    # ⭐ THE CROSS-ARM: `rip == ENTRY_RIP` (parsed here, base-dependent) and
    # `stalled` (computed in ACL2, base-independent) are two INDEPENDENT routes to
    # one fact.  They must agree.  If ACL2's print-base ever moves, the parsed
    # route silently starts answering "executes" for every stall and the computed
    # route does not — so the disagreement is what makes a base change LOUD
    # instead of turning this gate back into the thing it was built to replace.
    for m in re.finditer(r"P2RESULT tag=(\S+) flg=(\S+) refused=(\d) "
                         r"rip=(\d+) stalled=(\d)", text):
        tag, refused, rip_dec, stalled = (m.group(1), m.group(3),
                                          int(m.group(4)), m.group(5) == "1")
        if (rip_dec == ENTRY_RIP) != stalled:
            raise SystemExit(
                "⛔ measure_cr4: the two RIP routes DISAGREE for %s — parsed "
                "rip=%d (ENTRY_RIP=%d ⇒ stalled=%s) but ACL2 computed stalled=%s. "
                "The print-base almost certainly moved; a stall would now be "
                "scored as the residual `executes`. REFUSING rather than "
                "returning a table that reads fine."
                % (tag, rip_dec, ENTRY_RIP, rip_dec == ENTRY_RIP, stalled))
        got[tag] = ("refuses" if refused == "1"
                    else "stalls" if stalled
                    else "executes")
    return got


def p2_operand_control(arms=None):
    """⭐⭐ THE ARM THAT SAYS THE OPERANDS ARE REAL — P2 batch 19.

    `measure_cr4` now writes XMM0_NZ/XMM1_NZ before every reading.  If that write
    ever stopped landing — a renamed `!xmmi-size`, a reordered `b*`, an x86isa
    bump — EVERY verdict would silently go back to being a reading at zero, and
    the table would still print 77 green ticks, because the forms that agree at
    zero are exactly the ones that agree everywhere.  ⇒ 🔑 A NO-OP WRITE AND A
    CORRECT WRITE PRODUCE THE SAME TABLE; only a form whose verdict DEPENDS on the
    operand can tell them apart.

    `cvtss2sd` is that form, and it is the only one known:
        at a ZERO source     -> an ACL2 guard violation, so NO READING at all
        at a NON-ZERO source -> executes
    So this arm runs it BOTH ways in ONE run and requires the disagreement.  If
    x86isa ever repairs the guard, the zero arm starts reading and this control
    fires — which is a finding about the oracle, not a false alarm, and is the
    reason it is stated as "these two must DIFFER" rather than "zero must crash".

    ⚠️ A THIRD READING RIDES ALONG: `packuswb` at the same non-zero registers,
    whose result must be all-ones (0xff.. bytes, from saturating 0x4040/0x4020
    words).  A zeroed xmm cannot produce it, so it WITNESSES the write directly
    instead of inferring it from an absence."""
    # ⚠️ A PARAMETER so each of the three failure branches can be DRIVEN by an arm
    # rather than only read.  A control whose own failure paths are untested is a
    # gate nobody has seen run ([[feedback-probe-gates-both-ways]]).
    if arms is None:
        arms = [("CTRL:cvt_nonzero", "f30f5ac1", XMM0_NZ, XMM1_NZ),
                ("CTRL:cvt_zero",    "f30f5ac1", 0,       0),
                ("CTRL:witness",     "660f67c1", XMM0_NZ, XMM1_NZ)]
    lines = ['(include-book "projects/x86isa/tools/execution/init-state" '
             ':dir :system :ttags :all)',
             '(include-book "projects/x86isa/machine/x86" :dir :system :ttags :all)',
             "(set-fmt-hard-right-margin 100000 state)",
             "(set-fmt-soft-right-margin 99000 state)",
             '(in-package "X86ISA")']
    for label, hx, x0, x1 in arms:
        mem = " ".join("(#x%016x . #x%s)" % (0x400000 + k, hx[2*k:2*k+2])
                       for k in range(len(hx) // 2))
        lines.append(
            "(b* (((mv flg x86) (init-x86-state-64 nil #x400000 "
            "'((0 . #x400000) (3 . #x2000)) %s nil nil nil nil nil #x2 '(%s) x86))"
            " (x86 (!app-view t x86))"
            " (x86 (!xmmi-size 16 0 #x%032x x86))"
            " (x86 (!xmmi-size 16 1 #x%032x x86))"
            " (x86 (x86-fetch-decode-execute x86)))"
            ' (prog2$ (cw "CTRLRESULT tag=%s flg=~x0 refused=~x1 xmm0=~x2~%%" flg'
            " (if (or (ms x86) (fault x86)) 1 0) (xmmi-size 16 0 x86)) x86))"
            % (CR4_ON, mem, x0, x1, tag_of(label)))
    tmp = scratch.mkdtemp(prefix="x86lean-p2ctrl-")
    drive = os.path.join(tmp, "drive.lsp")
    open(drive, "w", encoding="utf-8").write("\n".join(lines) + "\n")
    out = os.path.join(tmp, "out.txt")
    with open(out, "w", encoding="utf-8") as fh:
        subprocess.run([ACL2], stdin=open(drive, encoding="utf-8"), stdout=fh,
                       stderr=subprocess.STDOUT)
    got = {m.group(1): (m.group(3), m.group(4)) for m in re.finditer(
        r"CTRLRESULT tag=(\S+) flg=(\S+) refused=(\d) xmm0=(\S+)", open(out, encoding="utf-8").read())}
    nz, zr, wt = (got.get(tag_of(a[0])) for a in arms)
    ALLONES = str((1 << 128) - 1)
    problems = []
    if nz is None:
        problems.append("cvtss2sd at NON-ZERO operands produced no reading; the "
                        "probe's own subject does not run, so nothing it says "
                        "about the other %d forms is worth reading"
                        % (len(P2_FORMS) - 1))
    if zr is not None:
        problems.append("cvtss2sd at ZERO operands now READS (%s). Either x86isa "
                        "repaired the sse-post-comp guard — a finding, and this "
                        "control must be re-pointed at whatever still varies — or "
                        "the operands are not reaching the machine" % (zr,))
    if wt is None or wt[1] != ALLONES:
        problems.append("the packuswb witness returned %s, not all-ones; a zeroed "
                        "xmm cannot produce all-ones, so the operand write did NOT "
                        "land and every verdict is a reading at zero"
                        % (wt[1] if wt else "no reading",))
    if problems:
        print("⛔ operand control: FAIL — the availability table's verdicts are "
              "NOT established at the operands it claims")
        for p in problems:
            print("    " + p)
        return 1
    # ⛔ DERIVED, NOT RESTATED.  This sentence said "the 77 verdicts" from batch
    # 19 until batch 28, by which point the table held 202 rows.  A count written
    # as a literal in a message is invisible to every gate and re-renders never
    # — the exact shape D127 paid for, and it went stale in the one place that
    # asserts the verdicts are trustworthy.  ⇒ print the number the table has.
    print("  ✔ operand control: the write LANDS (packuswb witnesses all-ones) and "
          "the verdict DEPENDS on it (cvtss2sd executes at non-zero, no reading "
          "at zero) — so the %d verdicts are readings at the declared operands"
          % len(P2_FORMS))
    return 0


def p2_structure_check(forms=None, quiet=False):
    """⛔⛔ TWO ROWS THAT SHARE A TAG SHARE A MEASUREMENT — D130.

    `measure_cr4` emits one ACL2 form per row, each printing
    `P2RESULT tag=<tag_of(label)> ...`, and collects them into a dict KEYED BY
    THAT TAG.  A dict keeps the last writer.  So two rows with the same label do
    not produce two readings that can be compared — they produce ONE reading,
    handed to BOTH rows, and `p2_run` then scores each row against it.

    ⭐ AND THIS IS WHY THE DEFECT LIVED HERE AND NOWHERE ELSE.  The other two
    measurement paths in this repository COUNT records per tag and compare the
    count to the number of pre-states: `measure` stores `res[tag] = (e, r)` and
    `report` refuses on `e + r != n`; `check_driver_cr4.verdict` does the same.
    A tag collision there shows up immediately as "2n records, expected n".
    `measure_cr4` is the one path that collapses a tag to a SINGLE verdict by
    assignment (`got[tag] = ...`), so a second record does not add to a count —
    it overwrites, leaving no trace of the first.  ⇒ the collision is undetectable
    exactly where the collector stopped counting.

    ⇒ 🔑 THE EXISTING GUARD LOOKS FOR A MISSING READING, WHICH IS THE OTHER
    DIRECTION.  `g0 is None` catches a row that got nothing; nothing at all
    caught a row that got SOMEBODY ELSE'S.  And the shared reading is not even
    detectably odd, because both rows print a ✔ against it — identical verdicts
    in identical fields, which is what confirmation looks like
    ([[feedback-two-arms-that-agree-to-the-case]]).

    THE LIVE CASE, and why it mattered.  `vpsubw` was the label of BOTH
    `vpsubw %ymm1, %ymm2, %ymm0` (AVX2/AVX (ymm)) and
    `vpsubw %xmm1, %xmm2, %xmm0` (VEX-128 (v… xmm)).  Those are two DIFFERENT
    census keys, both published in the availability table, and the ymm one had
    never been measured: its verdict was the xmm row's reading wearing the ymm
    row's name.  b26 is the reason that is not a technicality — it measured four
    VEX-128 unpacks that REFUSE where their SSE-legacy siblings EXECUTE, which
    is the whole reason the key is (mnemonic, BUCKET) and not a mnemonic.

    ⚠️ WHAT THIS DOES *NOT* FLAG, deliberately.  Two rows may legitimately share
    a (mnemonic, bucket) KEY — `psrad $0x3, %xmm0` (0F72 /4) and
    `psrad %xmm1, %xmm0` (0FE2) are different opcodes at one census key, and the
    census counts the key.  Those rows have DISTINCT labels, so they are measured
    independently, and `measured_availability` already REFUSES if they disagree.
    That is correct and is left alone.  It is only reported here, because a
    reader of the table cannot otherwise tell that two rows fold into one
    published verdict."""
    forms = P2_FORMS if forms is None else forms
    problems = []

    tags = collections.defaultdict(list)
    for label, asm, _hx, _e0, _e1 in forms:
        tags[tag_of(label)].append((label, asm))
    for tag, rows in sorted(tags.items()):
        if len(rows) > 1:
            problems.append(
                "tag %r is emitted by %d rows (%s) — ACL2 prints %d records under "
                "that one tag and the collector keeps the LAST, so these rows do "
                "not have %d readings between them, they have ONE"
                % (tag, len(rows), ", ".join("%s [%s]" % (l, a) for l, a in rows),
                   len(rows), len(rows)))

    keys = collections.defaultdict(list)
    for label, asm, _hx, _e0, _e1 in forms:
        # ⛔ THE SAME SUBJECT AS `measured_availability`, and by the same declared
        # list. This check is about the keys that TABLE publishes; scoping it with
        # a different rule would police a set nobody publishes and leave a fold in
        # the set that is published. (Until D143 both were scoped by `bucket is
        # not None`, which agreed only because one accident drove both.)
        if label in NOT_AN_AVAILABILITY_QUESTION:
            continue
        keys[(asm.split()[0], probe_bucket(asm))].append(label)
    folded = sorted((k, v) for k, v in keys.items() if len(v) > 1)

    if problems:
        # ⚠️ SILENT UNDER `quiet`, because the red arms below call it that way and
        # a planted failure printing its own ⛔ reads as a real one in the log.
        if not quiet:
            print("⛔ P2 structure gate: FAIL — a shared tag is a shared "
                  "measurement:")
            for why in problems:
                print("    " + why)
        return 1
    if not quiet:
        print("  ✔ P2 structure: %d rows, %d distinct tags — every row has its own "
              "reading" % (len(forms), len(tags)))
        for key, labels in folded:
            print("    ⚠️ %s at %s is published from %d rows (%s), measured "
                  "separately and required to agree" % (key[0], key[1],
                                                        len(labels), ", ".join(labels)))
    return 0


def p2_run():
    bad, rows, refuted_seen = [], [], []
    # ⭐ STRUCTURE BEFORE MEASUREMENT: pure string work, microseconds,
    # and if it fails every reading below is misattributed anyway.
    if p2_structure_check():
        return 1
    # ⭐ AND THE CROSS-TABLE GATE BESIDE IT, for the same reason: pure string work,
    # and if the two tables contradict each other every reading below is scored
    # against a declaration the other table already denies.
    if forms_vs_p2forms_check():
        return 1
    if p2_operand_control():
        return 1
    off = measure_cr4(P2_FORMS, CR4_OFF)
    on = measure_cr4(P2_FORMS, CR4_ON)
    for label, asm, _hx, e0, e1 in P2_FORMS:
        t = tag_of(label)
        g0, g1 = off.get(t), on.get(t)
        if g0 is None or g1 is None:
            bad.append((label, "a reading is MISSING, and a missing reading is "
                               "not a refusal"))
            continue
        # ⛔⛔ THE REFUTATION IS SCORED HERE, AND IT IS NOT A SUPPRESSION.
        # The sealed `e0`/`e1` stay exactly as sealed; a row this table names is
        # compared against the MEASURED pair instead, and the run prints it as
        # REFUTED rather than as a tick.  A refutation that rendered as ✔ would be
        # a green wearing a correction's name — the gate would stop being able to
        # tell "we measured this and wrote it down" from "this agrees".
        # ⚠️ AND IT STILL FAILS IF THE MEASUREMENT MOVES AGAIN: the comparison is
        # against the recorded measurement, not a wildcard, so a row that starts
        # executing tomorrow goes red here rather than being permanently excused
        # ([[feedback-a-justification-outlives-its-condition]]).
        if label in REFUTED_BY_MEASUREMENT:
            r0, r1 = (REFUTED_BY_MEASUREMENT[label].e0,
                      REFUTED_BY_MEASUREMENT[label].e1)
            if (g0, g1) != (r0, r1):
                bad.append((label, "REFUTED as (%s, %s) but MEASURED (%s, %s) — "
                                   "the recorded refutation is itself now stale"
                            % (r0, r1, g0, g1)))
            else:
                refuted_seen.append(label)
            continue
        if (g0, g1) != (e0, e1):
            bad.append((label, "declared (%s, %s), MEASURED (%s, %s)"
                        % (e0, e1, g0, g1)))
        rows.append((label, asm, e0, e1, g0, g1))
    print("P2 oracle availability — ACL2 x86isa, one reading per form per CR4 arm\n")
    print(f"  {'form':18s} {'asm':32s} {'CR4=0':>10s} {'CR4=0x600':>11s}")
    for label, asm, e0, e1, g0, g1 in rows:
        # ⚖ IS ITS OWN MARK.  A refuted row does not agree with its declaration
        # and must not print the character that means "agrees"; it also is not a
        # failure.  Three states, three marks.
        mark = ("⚖" if label in REFUTED_BY_MEASUREMENT
                else "✔" if (g0, g1) == (e0, e1) else "⛔")
        print(f"  {mark} {label:16s} {asm:32s} {g0:>10s} {g1:>11s}")
    # ⛔ A REFUTATION THAT NOBODY PRINTS IS A SUPPRESSION, and one that is never
    # EXERCISED is a standing excuse nothing tests.  Both are reported.
    unseen = sorted(set(REFUTED_BY_MEASUREMENT) - set(refuted_seen))
    if unseen:
        bad.append(("REFUTATION TABLE", "these labels are recorded as refuted but "
                    "produced no scored reading this run, so their entries "
                    "excused nothing and cannot be trusted: %s" % ", ".join(unseen)))
    if refuted_seen:
        print("\n⚖ SEALED DECLARATIONS REFUTED BY MEASUREMENT (%d) — the sealed "
              "rows are UNCHANGED; the refutation is recorded beside them:"
              % len(refuted_seen))
        for lb in refuted_seen:
            r0, r1, why = REFUTED_BY_MEASUREMENT[lb]  # namedtuple unpack
            d0, d1 = next((a, b) for l, _a, _h, a, b in P2_FORMS if l == lb)
            print(f"    {lb}: sealed ({d0}, {d1})  MEASURED ({r0}, {r1})")
            print(f"        {why}")
    if bad:
        print("\n⛔ P2 oracle-availability gate: FAIL")
        for mn, why in bad:
            print(f"    {mn}: {why}")
        return 1
    # ⛔ THE SENTENCE COUNTS THE REFUTATIONS INSTEAD OF CLAIMING THEY DO NOT
    # EXIST.  It read "every declaration matches the oracle's own behaviour under
    # BOTH CR4 settings" — which the three rows printed directly above it
    # contradict.  A summary line is read far more often than the table it
    # summarises, so an over-claim there is the one that travels
    # ([[feedback-ungated-prose-overclaims]], [[feedback-a-citation-is-an-ungated-claim]]).
    print("\nP2 oracle-availability gate: CLEAN — %d of %d declarations match the "
          "oracle's own behaviour under BOTH CR4 settings and %d are REFUTED and "
          "recorded above (sealed rows unchanged); the always-executes control "
          "executed in both arms, and the always-refuses control refused in both."
          % (len(rows) - len(refuted_seen), len(rows), len(refuted_seen)))
    return 0

# ⭐⭐⭐ THE COLUMN THAT RUNS AND THE COLUMN THAT NAMES IT (D128).
#
# Every row of `P2_FORMS` carries an `asm` string and an `hx` string, and they
# are used for DIFFERENT things by different code:
#   * `hx`  is written into ACL2's memory and IS THE INSTRUCTION THAT EXECUTES
#           (`measure_cr4`, the `(#x... . #x..)` pairs).
#   * `asm` is never assembled by anything — but `measured_availability()` keys
#           the whole availability table by `asm.split()[0]`, deliberately,
#           because a probe LABEL is a tag and the assembler's own text is not.
# ⇒ 🔑 THE KEY COMES FROM THE COLUMN THAT DOES NOT RUN, AND THE MEASUREMENT COMES
#   FROM THE COLUMN THAT DOES. Nothing tied them together, so one mistyped hex
#   byte would have published a verdict about `pmaddwd` that was measured on
#   whatever those bytes actually decode to — a phantom row of D100's exact
#   family, arriving through the one column no reader checks because it is
#   unreadable by eye.
#
# ⛔ AND THE PARSER IS THE HARD PART, NOT THE COMPARISON. The byte column is
# delimited differently by the two disassemblers this project meets, and neither
# delimiter is a space:
#     LLVM   `   0: 48 b8 .. 00 00<TAB>movabsq<TAB>$0x...`
#     GNU    `   0:<TAB>48 b8 .. 34 <TAB>movabs $0x...`   and WRAPPED AT SEVEN
#            `   7:<TAB>12 00 00 `                          bytes per line
# The first parser written here matched `([0-9a-f]{2} )+` and so depended on the
# PADDING objdump adds after short instructions. It dropped the last byte of the
# widest form in the table (`movabsq`, 10 bytes) — and of that form only, so 132
# of 133 rows agreed and the one disagreement read as a defect in the TABLE.
# D89 learned this on the other side (GNU wraps at seven where LLVM does not)
# and could not test it: the dev box had one disassembler. It now has both, so
# this gate runs against BOTH and requires them to agree.
# ([[feedback-a-column-parser-is-tested-by-its-widest-datum]])

_BYTES_ONLY = re.compile(r"(?:\s*[0-9a-f]{2})+\s*\Z")
_ADDR = re.compile(r"^\s*[0-9a-f]+:")
GNU_OBJDUMP = "/opt/homebrew/opt/binutils/bin/objdump"


def bytes_of(disasm):
    """The instruction bytes in an `objdump -d` listing, for BOTH tools.

    Drop the address, split the remainder on TABS, and take the leading run of
    fields that are nothing but hex byte pairs. Trailing padding is ignored
    rather than relied on."""
    out = []
    for ln in disasm.splitlines():
        if not _ADDR.match(ln):
            continue
        for field in _ADDR.sub("", ln, count=1).split("\t"):
            if field.strip() == "":
                continue
            if _BYTES_ONLY.fullmatch(field):
                out.append(re.sub(r"\s+", "", field))
            else:
                break
    return "".join(out)


_FORM_HEAD = re.compile(r"^[0-9a-f]+ <x86lean_f(\d+)>:$")


def _named(hexes, rc):
    """The bytes of a listing, or a sentence that is no hexadecimal number: "" would pass where each letter is asked whether it is a digit."""
    return hexes or "NO BYTES: the listing holds none for this form (the disassembler's exit code was %d)" % rc


def _encode_one(a, objdump, td):
    """The hex of one form, alone in its own .s, or the assembler's refusal of it."""
    src, obj = os.path.join(td, "f.s"), os.path.join(td, "f.o")
    open(src, "w", encoding="utf-8").write("    .text\n    %s\n" % a)
    r = subprocess.run(["clang", "-target", "x86_64-unknown-linux-gnu", "-c", src, "-o", obj], capture_output=True, text=True)
    if r.returncode != 0:
        return "ASSEMBLER REFUSED: " + (r.stderr.strip().splitlines() or ["?"])[-1]
    r = subprocess.run([objdump, "-d", "--section=.text", obj], capture_output=True, text=True)
    return _named(bytes_of(r.stdout), r.returncode)


def encode_forms(asms, objdump="objdump", size=400):
    """{asm: hex}. D765: up to `size` forms in one .s, each behind a label of its own, and the listing is cut at the labels, so no form in use can take or shift
    a neighbour's bytes. In use is each form that the tools here write, one whole instruction: 8,098 were asked in the batch and alone, and all agreed (row 549). NOT SUPPORTED, for it reaches
    the next form: a prefix or a cut opcode alone, alignment, `.code32`, `.macro`, `.set`, the dot, and a jump to a neighbour's label. A .s that the assembler refuses is halved until the refused form stands alone: it is NAMED, as when each form had its own .s. Where
    the labels of the listing are not the ones that were written (a form without a byte), the forms are asked one by one."""
    out = {}

    def ask(part, td):
        if len(part) > 1:
            src, obj = os.path.join(td, "b.s"), os.path.join(td, "b.o")
            with open(src, "w", encoding="utf-8") as fh:
                fh.write("    .text\n" + "".join("x86lean_f%d:\n    %s\n" % (i, a) for i, a in enumerate(part)))
            r = subprocess.run(["clang", "-target", "x86_64-unknown-linux-gnu", "-c", src, "-o", obj], capture_output=True, text=True)
            if r.returncode != 0:
                ask(part[:len(part) // 2], td)
                ask(part[len(part) // 2:], td)
                return
            heads, lines = [], {}
            for ln in subprocess.run([objdump, "-d", "--section=.text", obj], capture_output=True, text=True).stdout.splitlines():
                m = _FORM_HEAD.match(ln)
                if m:
                    heads.append(int(m.group(1)))
                    lines[heads[-1]] = []
                elif heads:
                    lines[heads[-1]].append(ln)
            if heads == list(range(len(part))):
                out.update((a, _named(bytes_of("\n".join(lines[i])), 0)) for i, a in enumerate(part))
                return
        out.update((a, _encode_one(a, objdump, td)) for a in part)

    asms = list(dict.fromkeys(asms))
    with tempfile.TemporaryDirectory(prefix="x86lean-encode-") as td:
        for k in range(0, len(asms), size):
            ask(asms[k:k + size], td)
    return out

def encode_arms():
    """D765: many forms in one .s read as each one alone. The one-by-one reading is the reference, over the widest and the first form of each length."""
    first = {}
    for r in sorted([*P2_FORMS, *FORMS], key=lambda r: (len(r[2]), r[1])):
        first.setdefault(len(r[2]), r[1])
    some = [*first.values(), *(r[1] for r in P2_FORMS[::40])]
    refused, two, empty = "movq $1, %zmm0", "nop\n    addl %eax, %ebx", "# no instruction"
    bad = 0
    for tool in ["objdump"] + [GNU_OBJDUMP] * os.path.exists(GNU_OBJDUMP):
        with tempfile.TemporaryDirectory(prefix="x86lean-encode-") as td:
            alone = {a: _encode_one(a, tool, td) for a in dict.fromkeys([*some, refused, two, empty])}
        for what, asked in (("%d forms, one of each length" % len(some), some), ("a refused form in the middle is named, and its neighbours keep their bytes", [*some[:3], refused, *some[3:]]),
                            ("a form of two lines", [*some[:3], two, *some[3:]]), ("a form without a byte, so that two labels are one", [*some[:3], empty, *some[3:]])):
            for size in (400, 5):
                got = encode_forms(asked, tool, size)
                ok = got == {a: alone[a] for a in asked} and (refused not in asked or got[refused].startswith("ASSEMBLER REFUSED: "))
                bad += not ok
                print("  %s %s, %d to a file, as one by one (%s)" % ("✔" if ok else "⛔", what, size, "GNU" if tool == GNU_OBJDUMP else "LLVM"))
    # A form without a byte, and a disassembler that fails, are NAMED: "" passed as hexadecimal digits in 39 generators (paris-gemini's item 156).
    for says, got in (("a form without a byte is named", encode_forms([empty])[empty]), ("so is one behind another form", encode_forms(["nop", empty])[empty]),
                      ("a disassembler that fails is named", encode_forms(["nop"], "false")["nop"])):
        ok = got.startswith("NO BYTES: ")
        bad += not ok
        print("  %s %s%s" % ("✔" if ok else "⛔", says, "" if ok else ": %r" % got))
    if bad or len(some) < 10:
        print("⛔ oracle-encoding gate: RED — forms read together are not read as each one alone (%d arm(s); %d forms)" % (bad, len(some)))
    return bad or len(some) < 10


def _forms5(rows):
    """`FORMS` rows (label, asm, hx, expect) in `P2_FORMS`'s 5-tuple shape, so one comparison reads both (D389)."""
    return [(r[0], r[1], r[2], r[3], r[3]) for r in rows]


def _disagreements(forms, objdump):
    enc = encode_forms([a for _l, a, _h, _e0, _e1 in forms], objdump=objdump)
    return [(l, h, enc[a]) for l, a, h, _e0, _e1 in forms if enc[a] != h]


@portable.finding_first
def encoding_check():
    """The `hx` every row EXECUTES is the assembly of the `asm` that NAMES it —
    on every disassembler this box has — driven red first."""
    # ══════════════════════════════════════════════════════════════════
    # ⭐ D130's STRUCTURE GATE RIDES HERE, and here on purpose: this is the
    # entry point CI runs (`--check-encodings`), because ACL2 is not on the
    # runner.  A gate that only fires under `--p2` is a gate the runner never
    # sees ([[feedback-a-gate-behind-a-failing-step-is-silent]]).
    if p2_structure_check():
        return 1
    # ⭐⭐ QUEUE 0(c) RIDES HERE TOO, and here ESPECIALLY: this is the entry point
    # CI runs, and the contradiction this gate exists to catch is invisible to
    # every ACL2-bearing path because those paths MEASURE rather than compare.
    if forms_vs_p2forms_check():
        return 1
    # ⭐ RED FIRST FOR THE CROSS-TABLE GATE, before its neighbour's arms.  Arm 1
    # plants the exact defect that was live on this tree until today — a P2 row
    # declaring `executes` for bytes `FORMS` calls `stalls`.  Arm 2 plants the
    # OPPOSITE direction, because a gate tested in one direction only is an
    # assertion about the half somebody happened to break
    # ([[feedback-probe-gates-both-ways]]).  Arm 3 removes the REFUTATION and
    # requires the gate to go red on the shipped tables — which is what makes the
    # green below evidence that the refutation is doing the work, and not that the
    # tables were trivially consistent all along.
    # ⚠️ EVERY ARM TARGETS `movmskps`, AND NOT BY PREFERENCE.  Measured: `FORMS`
    # and `P2_FORMS` share exactly ONE mnemonic and one encoding — 18 against 227
    # mnemonics, intersection `{movmskps}`.  An arm planted anywhere else does not
    # join, so it plants NOTHING and the gate is silent for a reason that has
    # nothing to do with the gate ([[feedback-a-probe-must-create-its-condition]]).
    # ⛔ MY FIRST TWO ARMS BOTH FAILED THIS WAY and the failure is kept here rather
    # than tidied away: arm 1 planted a P2 value the REFUTATION then overrode back
    # to agreement, and arm 2 planted into `xorpd`, which `FORMS` does not carry.
    # Both printed "RED ARM SILENT", which is the gate's arm-checker working.
    def _p2_with(rows, label, e1v):
        return [(l, a, h, e0, e1v) if l == label else (l, a, h, e0, e1)
                for l, a, h, e0, e1 in rows]

    def _forms_with(rows, mn, ev):
        return [(m, a, h, ev) if m == mn else (m, a, h, e) for m, a, h, e in rows]

    xt_arms = [
        ("the REFUTATION emptied — the shipped tree's OWN contradiction, which is "
         "what proves the refutation is load-bearing and not decorative",
         lambda f, p, r: (f, p, {})),
        ("FORMS flipped to `executes` for bytes the refuted P2 row calls `stalls` "
         "(the opposite direction to the live defect)",
         lambda f, p, r: (_forms_with(f, "movmskps", "executes"), p, r)),
        ("a direct P2/FORMS clash with NO override in play (`refuses` vs `stalls`)",
         lambda f, p, r: (f, _p2_with(p, "movmskps", "refuses"), {})),
    ]
    for why, plant in xt_arms:
        if not forms_vs_p2forms_check(*plant(list(FORMS), list(P2_FORMS),
                                             dict(REFUTED_BY_MEASUREMENT)),
                                      quiet=True):
            print("⛔ cross-table gate: RED ARM SILENT — %s was NOT caught, so "
                  "this gate is not watching what it claims to." % why)
            return 1
        print("  ✔ red arm caught: %s" % why)
    # ⚠️ AND THE VACUITY ARM, because the three above all pass on a gate that
    # refuses everything, and none of them can see an EMPTY domain.
    if not forms_vs_p2forms_check([], list(P2_FORMS), {}, quiet=True):
        print("⛔ cross-table gate: an EMPTY FORMS table passed — the gate can "
              "become vacuous without saying so.")
        return 1
    print("  ✔ red arm caught: an empty domain reports VACUOUS rather than green")
    if forms_vs_p2forms_check(quiet=True):
        print("⛔ cross-table gate: the SHIPPED tables fail their own check.")
        return 1
    print("  ✔ control: the shipped tables pass the same check unplanted")
    # ⭐ RED FIRST, AND THE SECOND ARM IS THE ONE THAT MATTERS.  Arm 1 plants two
    # rows with the SAME LABEL — the live `vpsubw` defect's own shape, and one a
    # reader could in principle spot.  Arm 2 plants two rows whose labels are
    # VISIBLY DIFFERENT and whose TAGS collide anyway, because `tag_of` squashes
    # every non-alphanumeric to `_`; this table already carries labels like
    # `CONTROL:mov` and `ADD1:mov %gs:`, so that collision is reachable and is
    # invisible in the source.  An arm drawn only from the visible half would be
    # silent on it ([[feedback-a-control-can-share-the-blind-spot]]).
    dup_arms = [
        ("two rows sharing a LABEL outright (the live `vpsubw` shape)",
         lambda rows: rows[:1] + [(rows[0][0],) + rows[1][1:]] + rows[2:]),
        ("two rows whose LABELS DIFFER but whose TAGS collide under `tag_of` "
         "(`X:y` and `X_y`)",
         lambda rows: [("X:y",) + rows[0][1:], ("X_y",) + rows[1][1:]] + rows[2:]),
    ]
    for why, plant in dup_arms:
        if not p2_structure_check(plant(list(P2_FORMS)), quiet=True):
            print("⛔ P2 structure gate: RED ARM SILENT — %s was NOT caught, so "
                  "this gate is not watching what it claims to." % why)
            return 1
        print("  ✔ red arm caught: %s" % why)
    # ⚠️ AND THE CONTROL, because a gate that refuses everything also passes both
    # arms above ([[feedback-a-probe-must-create-its-condition]]).
    if p2_structure_check(list(P2_FORMS), quiet=True):
        print("⛔ P2 structure gate: the UNPLANTED table failed its own gate.")
        return 1
    print("  ✔ control: the shipped table passes the same check unplanted")

    if encode_arms():
        return 1
    tools = [("LLVM (PATH)", "objdump")]
    if os.path.exists(GNU_OBJDUMP):
        tools.append(("GNU binutils", GNU_OBJDUMP))
    else:
        print("  ⚠️ GNU objdump is not on this box; the wrapped-column format is "
              "NOT exercised here. It is exercised on the x86-64 runner.")
    # ⭐ D389: BOTH TABLES, NOT ONLY P2_FORMS.  `FORMS` (the P0/P1 probe table) also carries an `hx` that RUNS, and
    # until D389 this gate read only `P2_FORMS`: a wrong byte planted in a `FORMS` row left it rc 0, printing
    # "CLEAN — 270 forms", a count that names its scope and never says the other table is outside it.
    tables = [("P2_FORMS", list(P2_FORMS)), ("FORMS", _forms5(FORMS))]
    for name, tool in tools:
        for tname, rows in tables:
            bad = _disagreements(rows, tool)
            if bad:
                portable.first_line("scripts/oracle_availability.py", "row `%s` of %s runs %s, and %s assembles %s" % (bad[0][0], tname, bad[0][1], name, bad[0][2]),
                                    "Correct the row's bytes or its text", len(bad) - 1)
                print("⛔ oracle-encoding gate: FAIL under %s in %s — the `asm` column and "
                      "the `hx` that RUNS are different instructions:" % (name, tname))
                for l, h, g in bad:
                    print("    %s: declared=%s  assembler=%s" % (l, h, g))
                return 1
            print("  ✔ %-14s %-8s %d forms: every `hx` is the assembly of its own `asm`"
                  % (name + ":", tname, len(rows)))

    # ⭐ RED FIRST, AND THE THIRD ARM IS THE ONE THAT MATTERS. A control drawn
    # from the same half of the space is silent: arms 1 and 3 are ordinary short
    # forms and would BOTH have passed against the padding-dependent parser this
    # gate was born from. Arm 2 perturbs the WIDEST row, in the one dimension a
    # column parser can be frozen in.
    # ([[feedback-a-control-can-share-the-blind-spot]])
    widest = max(P2_FORMS, key=lambda r: len(r[2]))
    arms = [
        ("one byte flipped in an ordinary short form",
         lambda l, h: "660f6f04" if l == "movdqa" else h),
        ("the WIDEST row (`%s`, %d bytes) truncated by its LAST byte — the "
         "padding blind spot" % (widest[0], len(widest[2]) // 2),
         lambda l, h: h[:-2] if l == widest[0] else h),
        ("a row carrying a DIFFERENT real instruction's encoding "
         "(`pxor` given `paddd`'s bytes)",
         lambda l, h: "660ffec1" if l == "pxor" else h),
    ]
    for why, mutate in arms:
        planted = [(l, a, mutate(l, h), e0, e1) for l, a, h, e0, e1 in P2_FORMS]
        if not _disagreements(planted, "objdump"):
            print("⛔ oracle-encoding gate: RED ARM SILENT — %s was NOT caught, "
                  "so this gate is not watching what it claims to." % why)
            return 1
        print("  ✔ red arm caught: %s" % why)
    # ⭐ D389's arm, on the table the three above never touch: one byte flipped in a `FORMS` row.  Red first: on the
    # shipped gate (P2_FORMS only) this plant left `--check-encodings` rc 0.
    # It reads the rows through `tables`, the list the gate loop above reads, so a gate that drops FORMS reds it too.
    rows = next((r for t, r in tables if t == "FORMS"), [])
    planted = [(l, a, ("c4e268f2c2" if l == "andn" else h), e0, e1) for l, a, h, e0, e1 in rows]
    if not rows or not _disagreements(planted, "objdump"):
        print("⛔ oracle-encoding gate: RED ARM SILENT — a byte flipped in FORMS (`andn`) was NOT caught.")
        return 1
    print("  ✔ red arm caught: one byte flipped in a FORMS row (`andn`), the table D389 adds")
    print("oracle-encoding gate: CLEAN — %d P2_FORMS + %d FORMS forms, %d disassembler(s), 4 red arms"
          % (len(P2_FORMS), len(FORMS), len(tools)))
    return 0


def parse_arms():
    """⭐ THE ARMS FOR `measure`'s PARSE, AND THEY RUN WITHOUT ACL2.

    ⛔ THEY RUN FIRST, BEFORE `measure()`, DELIBERATELY.  Every other arm in this
    selftest sits behind a full oracle run, so on any box without ACL2 the whole
    selftest is skipped and these would be skipped with it — the `claimed_forms`
    precedent from 0b(7): an arm behind an unavailable dependency is a discipline,
    not a gate ([[feedback-a-gate-whose-precondition-is-a-discipline]]).

    Returns (ok, n_arms, failures)."""
    fails, arms = [], 0
    m = re.search(r'"CASE id=~s0 len=~x1~%(POST [^~"]*)~%"',
                  open("scripts/x86isa_driver.lisp", encoding="utf-8").read())
    if not m:
        return False, 0, [("init-error plant", "could not derive the failure-POST "
                           "literal from the driver — REFUSING rather than agreeing")]

    def counts(post_line, k=3):
        text = "".join("CASE id=probe/%d len=3\n%s\n" % (i, post_line) for i in range(k))
        return _classify_post(text.splitlines()).get("probe", (0, 0, 0, 0))

    GOOD = "POST rax=0000000000000000 rip=%016x cf=0 refused=0"
    for label, line, want in (
        # ⚠️ THE TWO POSITIVE CONTROLS COME FIRST: without them "everything is
        # unparseable" reads exactly like success
        # ([[feedback-a-plant-probes-control-comes-first]]).
        ("control: an advanced rip reads `executes`", GOOD % (ENTRY_RIP + 3), (3, 0, 0, 0)),
        ("control: rip == ENTRY_RIP with refused=0 reads `stalls`", GOOD % ENTRY_RIP, (0, 0, 3, 0)),
        ("the driver's %r must be UNPARSEABLE, never `executes`" % m.group(1),
         m.group(1), (0, 0, 0, 3)),
        ("a BASE-10 rip must be UNPARSEABLE, never `executes`",
         "POST rax=0 rip=%d cf=0 refused=0" % ENTRY_RIP, (0, 0, 0, 3)),
        ("a good rip with NO `refused=` must be UNPARSEABLE",
         "POST rax=0 rip=%016x cf=0" % ENTRY_RIP, (0, 0, 0, 3)),
        ("`refused=0` with NO `rip=` must be UNPARSEABLE",
         "POST rax=0 cf=0 refused=0", (0, 0, 0, 3)),
    ):
        arms += 1
        got = counts(line)
        if got != want:
            fails.append((label, "read (e,r,st,un)=%r, expected %r" % (got, want)))

    # and `report` must turn an unparsed count into a REFUSAL THAT SAYS SO.
    # ⛔⛔ THIS ARM CHECKED ONLY THE COUNT AND A PLANT WALKED PAST IT.  Disabling
    # report()'s `if un:` branch entirely still reports every form — as `MIXED`,
    # because 3 unparsed records equal neither n executions nor n refusals — so
    # `len(bad) == len(FORMS)` held and the arm stayed green while the diagnosis
    # was gone.  ⇒ 🔑 A GATE THAT REPORTS THE RIGHT COUNT FOR THE WRONG REASON
    # IS A GATE THAT HAS STOPPED SAYING WHAT IT SAW, and `MIXED` sends the next
    # head to look for a flaky oracle rather than an unreadable record
    # ([[feedback-a-gate-that-refuses-must-say-what-it-saw]]).
    arms += 1
    v = report(FORMS, {tag_of(f[0]): (0, 0, 0, 3) for f in FORMS}, 3, quiet=True)
    if len(v) != len(FORMS):
        fails.append(("report() must refuse an all-unparsed run for EVERY form",
                      "%d of %d forms reported it" % (len(v), len(FORMS))))
    elif not all("no parseable" in why for _mn, why in v):
        fails.append(("report()'s refusal must NAME the unparseable records",
                      "reported, but %d of %d messages do not say what was seen: %r"
                      % (sum(1 for _m, w in v if "no parseable" not in w), len(v),
                         v[0][1][:90])))
    # Row 557 (D653): rewrite() and per-case stall check must follow every RIP emitted by Tests/Vectors.lean (no ACL2).
    arms += 1
    m_dec = re.search(r"def decoupleStates\b.*?\.zipIdx", open("Tests/Vectors.lean", encoding="utf-8").read(), re.S)
    d653_rips = [int(h, 16) for h in re.findall(r"0x([0-9A-Fa-f]+)\s*(?:\n\s*,|\])", m_dec.group(0))] if m_dec else []
    if ENTRY_RIP not in d653_rips or not any(r != ENTRY_RIP for r in d653_rips):
        fails.append(("derive decoupleStates RIPs from Tests/Vectors.lean", f"got {[hex(r) for r in d653_rips]}"))
    else:
        for r_i, rip_v in enumerate(d653_rips):
            syn = [
                f'  (:id "add_rr/{r_i}" :rip #x{rip_v:016x} :len 3\n',
                "   :bytes (#x48 #x01 #xc8)\n",
                "   :mem ((#x%016x . #x48) (#x%016x . #x01) (#x%016x . #xc8) (#x0000000000002000 . #x00)))\n"
                % (rip_v, rip_v + 1, rip_v + 2),
            ]
            try:
                rw = rewrite(syn, r_i, "andn", "c4e268f2c1")
            except SystemExit as ex:
                fails.append((f"rewrite() must place 5-byte andn at :rip 0x{rip_v:016x}", f"exited {ex.code}"))
            else:
                want_bytes = " ".join("(#x%016x . #x%s)" % (rip_v + k, "c4e268f2c1"[2*k:2*k+2]) for k in range(5))
                if want_bytes not in rw:
                    fails.append((f"rewrite() must write all 5 bytes at 0x{rip_v:016x}", f"missing {want_bytes}"))
        hi_i = next(i for i, r in enumerate(d653_rips) if r != ENTRY_RIP)
        hi_rip = d653_rips[hi_i]
        st_lines = [
            f"CASE id=movmskps/{hi_i} len=3\n",
            f"POST rax=0000000000000000 rip={hi_rip:016x} cf=0 refused=0\n",
            f"CASE id=adv/{hi_i} len=3\n",
            f"POST rax=0000000000000000 rip={hi_rip + 3:016x} cf=0 refused=0\n",
        ]
        got_st = _classify_post(st_lines, d653_rips)
        if got_st.get("movmskps") != (0, 0, 1, 0) or got_st.get("adv") != (1, 0, 0, 0):
            fails.append((f"per-case :rip stall check at 0x{hi_rip:016x}", f"got {got_st!r}"))
    # D784: the first vector's records alone, and nothing read behind the first line of the next one
    arms += 1
    text = ["(defconst *c*\n", " '(\n", '  (:id "a_rr/0" :len 1\n', "   :mem (1))\n", '  (:id "a_rr/1" :len 1\n', "   :mem (2))\n", '  (:id "a_rr2/0" :len 1\n', "   :mem (3))\n", "  ))\n", "emitted 3 ACL2 cases → /dev/stdout\n"]
    it, two = iter(text), [text[2:4], text[4:6]]
    for what, got, want in (("two of three", first_cases(it), (two, True)), ("what is left unread", list(it), text[7:]),
                            ("one vector, to its end", first_cases(text[:6] + text[8:]), (two, False)), ("none", first_cases(text[:2]), ([], False)),
                            ("a bracket in a name", first_cases(['  (:id "a(/0"\n', "   :mem (1))\n", "  ))\n"]), ([['  (:id "a(/0"\n', "   :mem (1))\n"]], False)),
                            ("the emitter died in a record", first_cases(text[:5]), (None, False)), ("a record that does not close, and another vector", first_cases(text[:5] + text[6:]), (None, True))):
        if got != want:
            fails.append(("the cases of the first vector: " + what, f"got {got!r}"))
    # an address of the instruction that stands twice in `:mem`, or an instruction without bytes, is refused: which byte ACL2 takes is not ours to guess
    at = "(#x%016x . #x%02x)"
    for what, n, mem in (("a byte of a longer form is there already", 1, [0, 1]), ("the old bytes stand twice", 1, [0, 9, 0]), ("no bytes", 0, [9]), ("a new instruction of no bytes", 1, [0, 9]), ("half a byte", 1, [0, 9]), ("no hexadecimal", 1, [0, 9]), ("CONTROL", 1, [0, 9])):
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                rewrite([f'  (:id "a/0" :rip #x{ENTRY_RIP:016x} :len {n}\n', "   :bytes ()\n", "   :mem (%s))\n" % " ".join(at % (ENTRY_RIP + k, 0x90) for k in mem)], 0, "a", {"a new instruction of no bytes": "", "half a byte": "90c", "no hexadecimal": "90zz"}.get(what, "90c3"))
            got = 0
        except SystemExit as ex:
            got = ex.code
        if got != (0 if what == "CONTROL" else 2):
            fails.append(("rewrite(): " + what, f"got {got!r}"))
    # row 557: the slices ask every form once; one that brings nothing, or two forms under one tag, is refused by report(); a refusal inside one ends the run
    arms += 1
    fs, asked = [("f%d" % k, "", "90", "executes") for k in range(2 * SLICE + 1)], []

    def two_records(part):
        asked.append(part)
        return {tag_of(f[0]): (2, 0, 0, 0) for f in part}

    def refused(forms, run):
        return [mn for mn, _why in report(forms, in_slices(forms, run), 2, quiet=True)]

    for what, got, want in (("CONTROL: nothing is refused", refused(fs, two_records), []),
                            ("each form once, no slice over its size", (sorted(f[0] for p in asked for f in p), max(map(len, asked))), (sorted(f[0] for f in fs), SLICE)),
                            ("a slice that brings nothing", refused(fs, lambda p: {} if fs[-1] in p else two_records(p)), [fs[-1][0]]),
                            ("one tag in the first slice and the last", refused(fs[:-1] + fs[:1], two_records), [fs[0][0]] * 2)):
        if got != want:
            fails.append(("the slices: " + what, f"got {str(got)[:90]}"))
    try:
        in_slices(fs, lambda p: sys.exit(2))
        got = 0
    except SystemExit as ex:
        got = ex.code
    if got != 2:
        fails.append(("the slices: a refusal inside one ends the run", f"got {got!r}"))
    # and a record without its RIP is refused, not read at the usual one
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            got = _case_rip(['  (:id "a/0" :len 1\n'])
    except SystemExit as ex:
        got = ex.code
    if got != 2:
        fails.append(("a record without `:rip` must be refused", f"got {got!r}"))
    return (not fails), arms, fails


def main():
    if "--check-encodings" in sys.argv:
        return encoding_check()
    if "--p2" in sys.argv:
        return p2_run()
    check = "--check" in sys.argv
    if "--selftest" in sys.argv:
        # ⭐ RED FIRST, BOTH DIRECTIONS.  A gate that has only ever been seen
        # green has not been seen at all — and this one has two failure
        # directions that need opposite handling, so both are driven.
        ok, n_pa, pf = parse_arms()
        if not ok:
            print("⛔ selftest FAILED in the PARSE arms (these run before the oracle):")
            for lab, why in pf:
                print(f"    {lab}\n      {why}")
            return 1
        print(f"  ✔ {n_pa} parse arms, build-free and run BEFORE the oracle "
              f"(2 positive controls, then `POST init-error`, a base-10 rip, "
              f"each field missing alone, and report()'s refusal)")
        res, n = measure(FORMS)
        base = report(FORMS, res, n, quiet=True)
        if base:
            print("⛔ selftest cannot run: the SHIPPED table already disagrees:")
            for mn, why in base: print(f"    {mn}: {why}")
            return 1
        arms = 0
        # ⛔⛔ ROTATE THROUGH THREE VALUES, DO NOT FLIP TWO (2026-09-09, QUEUE
        # 0b(6) sibling sweep).  These arms planted `refuses` <-> `executes` and
        # skipped any row declaring anything else — so of the 18 rows in `FORMS`
        # exactly ONE was planted by NEITHER arm, and it was **`movmskps`**: the
        # row D170 added the third value FOR.  Its declaration could have been
        # wrong in either direction and no arm here would have said a word.
        # ⇒ 🔑 D170 TAUGHT THE CLASSIFIER AND THE TABLE A THIRD VALUE AND LEFT
        # THE ARMS SPEAKING TWO, SO THE REPAIR'S OWN SUBJECT BECAME THE ONE ROW
        # ITS GATE COULD NOT TEST ([[feedback-a-control-can-share-the-blind-spot]]).
        # Rotation guarantees every row is planted with a value it does not hold.
        VALS = ("refuses", "executes", "stalls")
        ROT = {VALS[i]: VALS[(i + 1) % len(VALS)] for i in range(len(VALS))}
        for flip, direction in (("refuses", "a declared-unavailable form that starts executing"),
                                ("executes", "a declared-available form that refuses"),
                                ("stalls", "a declared-STALLING form that runs or refuses")):
            planted = [(mn, a, b, ROT[e]) if e == flip else (mn, a, b, e)
                       for mn, a, b, e in FORMS]
            bad = report(planted, res, n, quiet=True)
            want = sum(1 for f in FORMS if f[3] == flip)
            if want == 0:
                print(f"⛔ selftest arm FAILED — NO row in FORMS declares '{flip}', so "
                      f"this arm plants nothing and reports nothing. An arm with an "
                      f"empty fixture is not an arm.")
                return 1
            if len(bad) != want:
                print(f"⛔ selftest arm FAILED — planting the rotated claim on all "
                      f"{want} '{flip}' forms was reported by {len(bad)} of them. "
                      f"({direction} would go unreported.)")
                return 1
            arms += 1
            print(f"  ✔ red arm: {direction} is reported ({want} forms rotated, "
                  f"{len(bad)} reported)")
        # ⚠️ AND THE COVERAGE CLAIM IS ASSERTED, NOT ASSUMED: every row must be
        # planted by SOME arm, or a future value silently escapes all of them the
        # way `stalls` just did ([[feedback-a-declared-list-inherits-its-default]]).
        planted_rows = {f[0] for f in FORMS if f[3] in ROT}
        missed = [f[0] for f in FORMS if f[0] not in planted_rows]
        if missed:
            print(f"⛔ selftest arm FAILED — {len(missed)} row(s) are planted by NO "
                  f"arm and their declarations are unpoliced: {missed}")
            return 1
        arms += 1
        print(f"  ✔ red arm: all {len(FORMS)} rows are planted by some arm "
              f"(declarations: {sorted({f[3] for f in FORMS})})")
        # ⚠️ and the CONTROL must not be quietly satisfiable by a dead run
        empty = report(FORMS, {}, n, quiet=True)
        if len(empty) != len(FORMS):
            print("⛔ selftest arm FAILED — a run that produced NO records was not "
                  "reported as a failure by every form.")
            return 1
        print(f"  ✔ red arm: an EMPTY run is reported by all {len(FORMS)} forms, "
              f"not read as agreement")
        arms += n_pa
        print(f"oracle-availability selftest: PASS ({arms + 1} red arms over "
              f"{len(FORMS)} forms x {n} pre-states)")
        return 0
    res, n = measure(FORMS)
    print(f"oracle availability over {n} real pre-states "
          f"({len(FORMS)} forms, ACL2 x86isa):")
    bad = report(FORMS, res, n)
    if bad:
        print("⛔ oracle-availability gate FAILED:")
        for mn, why in bad: print(f"    {mn}: {why}")
        return 1
    print("oracle-availability gate: CLEAN — every declaration matches the "
          "oracle's own behaviour, and both controls executed.")
    return 0

# ══════════════════════════════════════════════════════════════════════════
# ⭐⭐ THE MEASUREMENT, MADE READABLE BY THE ROSTER — P2 batch 11.
#
# ⛔ THE P2 ROSTER RANKED `pmaddwd` FIRST AND `psubusw` THIRD WHILE THIS FILE HAD
# HELD BOTH AS REFUSED SINCE P2 BATCH 1.  The roster joins DEMAND (the census)
# against SUPPLY (K's tree) and consults no third artifact, so a form the ORACLE
# cannot execute is priced exactly like one it can — and the ranked list a fresh
# head is handed carries the omission into the next batch.  It is D100's defect
# on the other side of the join: there the demand was another instruction's, here
# the supply is one the differential cannot ask about.
#
# ⇒ 🔑 A ROSTER THAT PRICES DEMAND DOES NOT PRICE BUILDABILITY, AND THE TWO LOOK
# THE SAME IN A RANKED TABLE.
#
# ⚠️ THE MNEMONIC IS TAKEN FROM THE `asm` COLUMN'S FIRST TOKEN, NOT FROM THE
# LABEL.  The labels are probe tags — `movq_xmm`, `movq_mmx`, `paddw_mmx`,
# `ADD1:mov %gs:` — and stripping a suffix off them to recover a mnemonic is
# precisely the lossy key that made D100's phantom row.  The `asm` string is what
# an assembler accepted, so its first token IS the mnemonic, with no rule to go
# stale.
#
# ⛔ AND A MNEMONIC THIS TABLE DOES NOT NAME IS `None` — **NOT** "executes".
# A declared list inherits the direction of its default, and the default that
# invents work is the unpoliced one: an absent form must read as UNMEASURED, so
# the roster prints a question mark rather than a licence.
# ⛔⛔ AND THE KEY IS (MNEMONIC, ISA BUCKET), NOT THE MNEMONIC.  The first draft
# of this function keyed by mnemonic alone and immediately reproduced D100 in the
# opposite direction: `vpaddw` is probed here only as `vpaddw %zmm1,%zmm2,%zmm0`
# (AVX-512, which this oracle cannot execute at all), and the roster's `vpaddw`
# row is 11,682 instructions of AVX2 `%ymm` demand.  The join printed ⛔ REFUSES
# against a row whose actual encoding was never probed.
#
# ⇒ 🔑 A VERDICT MUST BE JOINED ON THE SAME KEY THE DEMAND IS COUNTED BY.  The
# census counts the gap per (mnemonic, ISA bucket) — `miss_by_ext`, D100's own
# repair — so that is the key, and the bucket NAMES ARE THE CENSUS'S, spelled the
# same way, because two vocabularies for one partition is the second source that
# goes stale.
#
# ⚠️ AND THE FAILURE WAS AN UNDER-CLAIM, WHICH IS THE DIRECTION NOBODY POLICES:
# marking a buildable row unbuildable reads as caution, not as a mistake, and it
# would have removed a rank from the next head's list with a reason that looked
# measured. It was caught by reading the OUTPUT of the fix rather than its intent.
# ⛔⛔ THE ROWS THAT ARE NOT AN AVAILABILITY QUESTION, DECLARED WITH THE REASON
# EACH ONE IS OUT (D143). Until now these fell out silently: the old
# operand-reading rule returned `None` for anything with no vector register, and
# `measured_availability` skipped it. That is a DEFAULT wearing a decision's
# clothes — the set it produced was "rows with no `%xmm`", and every member's
# exclusion inherited that accident rather than a ruling.
#
# ⚠️ THREE OF THEM ARE OUT FOR A MEASURED REASON, and the measurement is what
# stopped this file from delegating wholesale:
#   · `ADD2:lock incl (%rbx)` — `asm.split()[0]` is the PREFIX `lock`, so the key
#     would be the phantom mnemonic `("lock", …)`, which no census row can match.
#   · `ADD1:movq %gs:0x28, %rax` — the census buckets this by KIND (`segment`),
#     a datum the asm TEXT cannot carry; keyed off the text it lands in
#     `GPR/other` and joins against ordinary `movq` demand, pricing one thing
#     with another's.
#   · `ADD3:movabsq …` — its bucket is `mov imm64 / movabs (P2 addition 3)`,
#     which is NOT one of the census's MISS buckets at all, so there is no demand
#     row for it to join and `p2_roster`'s vocabulary gate would go red on it.
#
# ⚠️ THE OTHER SIX ARE OUT ONLY BECAUSE THEY WERE OUT YESTERDAY, and that is said
# rather than dressed up: `endbr64`, `prefetcht0`, `prefetchnta`, `emms` and the
# two `CONTROL:` rows all map to real census buckets under the census's own rule,
# so their verdicts ARE availability facts this table could carry. Ruling on them
# widens what `measured_availability` means and moves the roster; it is
# `docs/QUEUE.md`'s item, not a side effect of a bucket repair.
# [[feedback-a-declared-list-inherits-its-default]]
# [[feedback-a-category-is-a-hypothesis-about-its-members]]
# ⛔⛔ THE SIX "unruled" ENTRIES WERE RULED IN 2026-09-09 (QUEUE 1a), AFTER BEING
# PRICED AGAINST DEMAND FOR THE FIRST TIME.  They had been excluded, in the
# queue's own words, "ONLY because they were excluded yesterday" — and the list
# turned out to contain **`endbr64`, the largest single row in the whole demand
# census (29,689 instructions) and rank 1 of `P2-ROSTER.md`'s demand-without-
# supply** — plus **`emms`, whose verdict is `stalls`**, i.e. an UNAVAILABILITY
# the census could not see, which is the direction that INVENTS work.
# ⇒ 🔑 **AN EXCLUSION LIST IS A CLAIM ABOUT EVERY ROW ON IT, AND NOBODY PRICES A
# LIST OF THINGS THEY HAVE DECIDED NOT TO ASK ABOUT.**  Four of the six carry <=2
# instructions of demand and really were inert; the list read as UNIFORMLY inert
# because it had never once been joined to the demand side
# ([[feedback-a-category-is-a-hypothesis-about-its-members]]).
#
# ⚠️ WHAT REMAINS HERE IS EXACTLY THE ENTRIES WITH A **STRUCTURAL** REASON — a
# fact about the KEY, not a decision deferred.  `assert_no_unruled_exclusions()`
# below refuses if a fourth kind ever appears, because "unruled, see QUEUE" is
# how the last six got here and stayed for a month.
NOT_AN_AVAILABILITY_QUESTION = {
    "ADD2:lock incl":  "the key's mnemonic would be the prefix `lock`",
    "ADD1:mov %gs:":   "the census buckets it by kind=segment, which the asm text cannot carry",
    "ADD3:movabsq":    "its bucket is not one of the census's MISS buckets",
    # ⭐ THE SIXTH ROW OF QUEUE 1a, PUT BACK — AND IT IS THE ONLY ONE THAT TURNED
    # OUT TO HAVE A REAL REASON.  I ruled in all six; `p2_roster --selftest`'s
    # "every probe bucket is a census bucket" arm went RED with
    # `STRAY ['SSE2 (nt store)']`.  That is a STRUCTURAL fact about the key —
    # the same shape as `ADD3:movabsq` two lines up — and it had never been
    # written down, because all six sat under one non-reason.
    # ⇒ 🔑 **"UNRULED" IS NOT A WEAK REASON, IT IS THE ABSENCE OF ONE, AND IT HIDES
    # THE ROWS THAT DO HAVE ONE AMONG THE ROWS THAT DO NOT.** Five of six were
    # rulable on sight once priced; this one needed a gate to articulate, and the
    # gate could only speak once someone tried the ruling.
    "CONTROL:movnti":  "its bucket `SSE2 (nt store)` is not one of the census's buckets",
}

# ⚠️ THE WORD IS MATCHED, NOT THE ROWS.  A list of the six that were removed would
# be a gate against history; this is a gate against the SHAPE that produced them.
UNRULED_MARKERS = ("unruled", "see QUEUE", "for now", "TODO", "pending")


def assert_no_unruled_exclusions():
    """⛔ An exclusion whose reason is a DEFERRAL is not an exclusion, it is a
    silence with a comment on it.  Refuses rather than warning: a warning in a
    gate nobody reads is how the previous six survived
    ([[feedback-a-declared-list-inherits-its-default]])."""
    bad = [(k, v) for k, v in NOT_AN_AVAILABILITY_QUESTION.items()
           if any(m.lower() in v.lower() for m in UNRULED_MARKERS)]
    if bad:
        raise SystemExit(
            "⛔ oracle-availability: %d exclusion(s) in NOT_AN_AVAILABILITY_QUESTION give a "
            "DEFERRAL rather than a structural reason:\n%s\n"
            "  Each row excluded this way is silently reported as 'not an availability "
            "question' by `measured_availability()`. Price it against demand and RULE, or "
            "give a reason about the KEY. QUEUE 1a is the precedent: the last such list held "
            "the campaign's single largest demand row for a month."
            % (len(bad), "\n".join("    %-18s %s" % (k, v) for k, v in bad)))


def probe_bucket(asm):
    """The census ISA bucket a probe form belongs to — the CENSUS's own rule.

    ⛔ THIS IS `demand_census.isa_bucket`, CALLED, not a rule that agrees with it.
    The demand side of the join is bucketed by that function; a second function
    here would be a second definition of one partition, and the two would diverge
    on whichever table was appended to next.

    ⚠️ It is TOTAL — every form gets a bucket. Which forms are an availability
    QUESTION is a separate matter and lives in `NOT_AN_AVAILABILITY_QUESTION`,
    where each exclusion carries its reason. Conflating the two is what made the
    old `None` return a silent default."""
    toks = asm.split(None, 1)
    return _DC.isa_bucket(toks[0], toks[1] if len(toks) > 1 else "")


def forms_vs_p2forms_check(forms=None, p2forms=None, refuted=None, quiet=False):
    """⛔⛔ THE CROSS-TABLE GATE — QUEUE item 0(c), D177.

    `FORMS` and `P2_FORMS` are two tables in ONE FILE that both answer "what does
    x86isa do with these bytes", and until now nothing compared them.  D170's
    three-valued repair landed in `FORMS` (line ~95, `movmskps` -> `stalls`) and
    not in `P2_FORMS` (line ~917, the same bytes -> `executes`), and the
    availability map is built from the second.  The contradiction sat 850 lines
    apart in one file for two days and was found by reading, not by a gate.

    ⇒ 🔑 THIS IS THE GATE THAT WOULD HAVE CAUGHT IT ON THE DAY D170 LANDED, and
      it is pure string work — microseconds, no ACL2, so it runs on the CI entry
      point where the oracle is absent ([[feedback-a-gate-behind-a-failing-step-is-silent]]).

    ⚠️ THE JOIN KEY IS (mnemonic, ENCODING), NOT THE MNEMONIC ALONE, and that is a
    DEPARTURE from the QUEUE's wording ("the same mnemonic") that has to earn
    itself.  A mnemonic can legitimately hold different verdicts at different
    buckets — `pandn` executes at `xmm` and at `mm` are two separate facts, and
    `FORMS` carries one row per mnemonic.  Joining on the mnemonic alone would
    manufacture contradictions out of that, which is the lossy key this repo has
    already paid for once ([[feedback-a-join-on-a-lossy-key]]).  The BYTES are the
    exact key: the same encoding under the same CR4 must get the same verdict.

    ⛔ AND THE BLIND SPOT IS PRINTED RATHER THAN LEFT IMPLICIT.  A stricter key
    means some shared mnemonics do not join at all, and an unjoined pair is
    UNCHECKED, not agreed.  A too-narrow observation does not report "unknown" —
    it positively claims agreement about a region it never looked at
    ([[feedback-unobserved-regions-report-agreement]]), so the count of shared
    mnemonics that did NOT join is reported on every run.

    ⚠️ BOTH SIDES ARE COMPARED AT CR4_ON.  `FORMS`'s `expect` is the verdict under
    the differential's own conditions (`check_driver_cr4.py` is the gate that says
    the driver runs at CR4=0x600), which is `P2_FORMS`'s `e1` column, not `e0`."""
    forms = FORMS if forms is None else forms
    p2forms = P2_FORMS if p2forms is None else p2forms
    refuted = REFUTED_BY_MEASUREMENT if refuted is None else refuted

    p2 = {}
    for label, asm, hx, _e0, e1 in p2forms:
        v = refuted[label].e1 if label in refuted else e1
        p2.setdefault((asm.split()[0], hx.lower()), []).append((label, v))

    bad, joined = [], 0
    for mn, _asm, hx, expect in forms:
        rows = p2.get((mn, hx.lower()))
        if not rows:
            continue
        joined += 1
        for label, v in rows:
            if v != expect:
                bad.append("%s / %s [%s]: FORMS declares %r, P2_FORMS declares %r "
                           "for the SAME BYTES" % (mn, label, hx, expect, v))

    f_mn = {mn for mn, _a, _h, _e in forms}
    p_mn = {asm.split()[0] for _l, asm, _h, _e0, _e1 in p2forms}
    joined_mn = {mn for (mn, _hx) in p2 if mn in f_mn}
    unjoined = sorted((f_mn & p_mn) - joined_mn)

    # ⛔⛔ A GATE WITH AN EMPTY DOMAIN PASSES EVERYTHING, AND SILENTLY.  These two
    # tables overlap in exactly ONE encoding today (`movmskps` / `0f50c1`) — which
    # is precisely the pair that was contradictory, so the gate's whole reach is
    # its own founding case.  If a future edit drops that overlap to zero this
    # gate would go GREEN forever while checking nothing, which is the failure it
    # exists to prevent, wearing a tick ([[feedback-a-complete-count-of-a-subset]]).
    # ⚠️ Reported as a DISTINCT failure, not as a contradiction: it is a fact about
    # the gate's REACH, and a reader must not read it as two tables disagreeing.
    if joined == 0:
        bad.append("VACUOUS: FORMS and P2_FORMS share no encoding, so this gate "
                   "compared nothing. This is a finding about the gate's reach, "
                   "NOT a contradiction between the tables.")

    if not quiet:
        print(("  ✔ " if not bad else "  ⛔ ") +
              "FORMS vs P2_FORMS: %d encodings in both tables agree" % joined +
              ("" if not bad else "   %d CONTRADICTION(S)" % len(bad)))
        for b in bad:
            print("      ⛔ %s" % b)
        # ⚠️ NOT a failure — a NUMBER for the region this key cannot see.
        print("     (%d mnemonic(s) in both tables did not join on an encoding "
              "and are UNCHECKED, not agreed%s)"
              % (len(unjoined), "" if not unjoined else ": " + ", ".join(unjoined)))
    return bad


# ⛔⛔⛔ THE REFUTATION TABLE — QUEUE item 0(b), D177 (2026-09-08).
#
# `P2_FORMS`'s `e0`/`e1` are DECLARATIONS, sealed at `sha256 = 6e8474ff…`
# 2026-09-05T20:02:18Z BEFORE the runs that score them.  A seal exists to stop a
# declaration being fitted to a measurement, so when a measurement refutes one
# the honest move is to RECORD THE REFUTATION, NOT TO EDIT THE SEALED ROW.  The
# rows below are therefore left exactly as sealed and are overridden here, in the
# open, with the evidence and the date attached.
#
# ⇒ 🔑 A FUNCTION NAMED `measured_availability` THAT RETURNS A SEALED PREDICTION
#   IS A CITATION WEARING A MEASUREMENT'S NAME.  That is the actual defect item 0
#   describes; `movmskps` is one symptom of it and `vmovmskps_v` is a second that
#   nothing had looked for ([[feedback-a-citation-is-an-ungated-claim]],
#   [[feedback-naming-a-defect-is-not-finding-its-siblings]]).
#
# ⚠️ THE SEALED VALUES ARE NOT "WRONG".  Under `measure_cr4`'s pre-D177 vocabulary
# `executes` was a TRUE statement about the refusal flag and a FALSE statement
# about the world.  The defect was the classifier's VALUE SET, which is why the
# repair is (a) a third value and only then (b) this table
# ([[feedback-a-classifiers-value-set-is-a-claim]]).
# ⚠️ THE VALUE IS A NAMED RECORD, NOT A BARE TUPLE, AND THAT IS A REPAIR OF A
# DEFECT THIS TABLE ALREADY CAUSED.  It started as `(verdict, why)`; adding the
# CR4=0 arm made it `(e0, e1, why)`, and a consumer in `p2_roster.py` kept its
# positional `[0]` — which silently stopped meaning "the verdict" and started
# meaning "the CR4=0 verdict".  It did not crash: it published `refuses` for two
# refuted rows and a STALLS count of 1 where the answer is 3, which is a number a
# reader would accept.  ⇒ 🔑 A POSITIONAL INDEX IS A BET THAT THE RECORD WILL NOT
# GROW, AND THE PAYOUT IS A PLAUSIBLE WRONG NUMBER rather than an error
# ([[feedback-a-positional-index-bets-the-record-wont-grow]]).  Fields are named
# so the next arm added here cannot repeat it.
Refutation = collections.namedtuple("Refutation", "e0 e1 why")
REFUTED_BY_MEASUREMENT = {
    "movmskps": Refutation("refuses", "stalls",
        "D170 2026-09-06: 88/88 readings, RIP never advanced from ENTRY_RIP with "
        "the refusal flag CLEAR. Re-measured D177 2026-09-08 by the repaired "
        "three-valued `measure_cr4` in a run that also produced `refuses` and "
        "`executes`, so the classifier was not stuck on one value."),
    "vmovmskps_v": Refutation("refuses", "stalls",
        "D177 2026-09-08: THE SIBLING D170 NEVER RULED ON. Same movmsk shape "
        "(writes a GPR, not a vector register). Found by asking for it directly "
        "rather than by any gate."),
    "emms": Refutation("stalls", "stalls",
        "D177 2026-09-08: FOUND ONLY BY THE FULL 267-ROW SWEEP, not by the "
        "four-form probe that confirmed the other two — which is why the sweep "
        "was run. Declared (executes, executes) and stalls under BOTH CR4 arms. "
        "It sits in NOT_AN_AVAILABILITY_QUESTION, so it moves no availability "
        "answer; its DECLARATION was still false and nothing had asked."),
}


def measured_availability():
    """{(mnemonic, bucket): "executes" | "refuses" | "stalls"} — CR4-ENABLED arm.

    ⛔ THREE-VALUED SINCE D177.  It was declared two-valued here while `FORMS`
    800 lines above already carried `stalls`, and a two-valued classifier over a
    three-valued world scores the unseen state as whichever value is the
    RESIDUAL — here `executes`, i.e. AVAILABLE, in the one table whose stated
    purpose is to stop unavailable work from being invented.

    ⚠️ CR4=0x600 is the arm to read because it is the condition the differential
    itself runs under (`scripts/check_driver_cr4.py` is the gate that says so).
    The CR4=0 column measures a machine with SSE switched off, where everything
    refuses for a reason that is not about the form.

    ⚠️ THE MNEMONIC IS THE `asm` COLUMN'S FIRST TOKEN, NOT THE LABEL.  The labels
    are probe tags — `movq_xmm`, `paddw_mmx`, `ADD1:mov %gs:` — and stripping a
    suffix off one to recover a mnemonic is the lossy key that made D100's
    phantom row.  The `asm` string is what an assembler accepted, so its first
    token IS the mnemonic, with no rule to go stale.

    ⛔ REFUSES ON A CONFLICT rather than picking one: two probes at the same
    (mnemonic, bucket) with different verdicts is a finding about this table, and
    resolving it silently would bury it."""
    out, seen = {}, {}
    for label, asm, _hx, _e0, e1 in P2_FORMS:
        # ⛔ SKIPPED BY A DECLARED LABEL WITH A REASON, never by a bucket that
        # came back empty. A rule that returns nothing and a decision not to ask
        # are different facts, and only one of them can be audited.
        if label in NOT_AN_AVAILABILITY_QUESTION:
            continue
        # ⛔ THE SEALED DECLARATION IS OVERRIDDEN HERE, NOT EDITED THERE.
        if label in REFUTED_BY_MEASUREMENT:
            e1 = REFUTED_BY_MEASUREMENT[label].e1
        key = (asm.split()[0], probe_bucket(asm))
        if key in seen and seen[key][1] != e1:
            raise SystemExit(
                "⛔ oracle-availability: %r is measured %s as %r and %s as %r. "
                "One (mnemonic, bucket), two verdicts — resolve the table, do "
                "not pick." % (key, seen[key][0], seen[key][1], label, e1))
        seen[key] = (label, e1)
        out[key] = e1
    return out


# ⛔ GUARDED.  This file used to end in a bare `sys.exit(main())`, so IMPORTING
# it ran the P1 gate and took the importing process's exit with it — which is
# exactly what happened the first time the P2 probe below tried to reuse
# `measure()` rather than copy it.  A module that cannot be imported forces the
# next tool to duplicate its runner, and a duplicated runner is one that can
# disagree with itself ([[feedback-duplicate-born-in-agreement]]).
if __name__ == "__main__":
    sys.exit(main())
