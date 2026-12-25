#!/usr/bin/env bash
# preflight — the local gates AND master's LAST CI VERDICT, in one command.
#
# ⛔⛔ WHY THIS EXISTS, and it is a repair of my own release procedure.
#   2026-09-12: master's `build` was RED for THREE PUSHES and I did not know.
#   `690b0cf` and `201d346` both FAILED on a stale `n == 7` control arm; I found
#   that defect LOCALLY during an unrelated pass, and CI had already reported it
#   TWICE without my reading it. I then posted "Master 20319bf, green" — a sha
#   whose build had been CANCELLED and never reported at all.
#
#   THE MECHANISM WAS NOT CARELESSNESS. My habit was:
#       for g in check_*; do python3 scripts/$g.py; done
#   — a LOCAL sweep whose silence is a fact about my WORKTREE, read as a verdict
#   about ORIGIN/MASTER. Two different populations, and nothing in that loop ever
#   asked GitHub anything. Worse, the sweep passed *because I had already fixed
#   the defect locally* — a local green after a local fix says nothing about the
#   shas already on origin.
#   ⇒ 🔑 I SPENT THAT DAY FINDING "A NUMBER WITHOUT ITS POPULATION" IN DOCUMENTS
#     AND THEN RAN ONE AS MY RELEASE PROCEDURE.
#
# ⚖️ WHY IT IS THIS SHAPE (D211: a resolution is not a remedy).
#   "Remember to read CI" fails exactly when attention is elsewhere — which is
#   always, because the defect arrives while you are busy with its neighbour.
#   So the CI verdict is not a NEW habit: it is welded to the ONE I ALREADY HAVE.
#   The local sweep cannot be run without the remote verdict coming with it.
#   ⇒ THE TEST A REMEDY MUST PASS: does it still work when I am thinking about
#     something else? This one does, because there is nothing to remember.
#
# ⚖️ WHAT THIS ESTABLISHES (row `LB`, declared not repaired):
#   REACHABILITY for the local gates (each runs its own plants), and for the
#   remote half a REPORT rather than a gate: it states the last COMPLETED run's
#   per-job conclusions and refuses on a red or an absent verdict. It does NOT
#   establish that HEAD will pass — only what the last completed run said.
#   ⛔ An "unverified" HEAD is reported as UNVERIFIED, never as green: a sha whose
#     run was cancelled has NO verdict, and that is the exact hole that cost three
#     pushes. [[feedback-an-expected-red-hides-an-unexpected-one]]
set -uo pipefail
cd "$(dirname "$0")/.."
rc=0
ran_cmds=""   # row 81: every command a hand loop below RAN, so the ci.yml bare census can skip exactly those

echo "── local gates ──────────────────────────────────────────────"
# check_record_revision (D219) is wired into ci.yml since 2026-09-12 (it was local-only until a change that
# paid for a full CI run carried it). check_flag_strictness joined this loop the same day, after CI reddened
# on it while this loop read ok: the loop is a SUBSET of CI's static gates, and says so.
for g in check_claims check_positioning_table check_citations check_coverage_prose \
         check_readme_snapshot check_readme_lean check_ci_shards check_corpus_claims \
         check_record_revision check_flag_strictness check_source_roles check_lean_route check_encoding \
         check_mxcsr_format check_mmx_format check_align_probe_theorems check_probe_names check_stop_reasons; do
  ran_cmds="$ran_cmds|python3 scripts/$g.py|"
  if python3 "scripts/$g.py" >/dev/null 2>&1; then printf "  ok   %s\n" "$g"
  else printf "  ⛔ FAIL %s\n" "$g"; rc=1; fi
done
# D479 (row 171): the set AS Lean twin is the gate's own --emit output; CI's build job runs this beside the gate.
if python3 scripts/check_align_probe_theorems.py --check >/dev/null 2>&1; then printf "  ok   check_align_probe_theorems --check\n"
else printf "  ⛔ FAIL check_align_probe_theorems --check\n"; rc=1; fi
# B0 (D266): the kernel pins are hwprobe's rows, generated; CI's build job runs this beside the format gates.
if python3 hwprobe/mk_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_anchors --check\n"; rc=1; fi
# D330: the MULX pins, from hwprobe's integer rows.
if python3 hwprobe/mk_int_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_int_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_int_anchors --check\n"; rc=1; fi
# D340: the fast-path rule (merge on required checks when the selftest digest matches a green master).
if python3 scripts/fast_path.py --selftest >/dev/null 2>&1; then printf "  ok   fast_path --selftest\n"
else printf "  ⛔ FAIL fast_path --selftest\n"; rc=1; fi
# D336: the V1b pins, from hwprobe's shuffle rows.
if python3 hwprobe/mk_shuf_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_shuf_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_shuf_anchors --check\n"; rc=1; fi
# D335: the packed-integer arithmetic pins, from hwprobe's SIMD rows.
if python3 hwprobe/mk_simda_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_simda_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_simda_anchors --check\n"; rc=1; fi
# D373: set B's pins (Tests/AnchorsSimdB.lean).
if python3 hwprobe/mk_simda_anchors.py --set-b --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_simda_anchors --set-b --check\n"
else printf "  ⛔ FAIL hwprobe/mk_simda_anchors --set-b --check\n"; rc=1; fi
# D338: the SHA-NI pins, from hwprobe's SHA rows.
if python3 hwprobe/mk_sha_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_sha_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_sha_anchors --check\n"; rc=1; fi
# D342: the AES-NI / VPCLMULQDQ / VEX-shuffle pins, from hwprobe's AES rows.
if python3 hwprobe/mk_aes_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_aes_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_aes_anchors --check\n"; rc=1; fi
# D449: the T-bound pins, their own unit.
if python3 hwprobe/mk_bound_rows.py --anchors --check-anchors >/dev/null 2>&1; then printf "  ok   hwprobe/mk_bound_rows --check-anchors\n"
else printf "  ⛔ FAIL hwprobe/mk_bound_rows --check-anchors\n"; rc=1; fi
# D446: set AR (VPCLMULQDQ at VEX.256), its own unit.
if python3 hwprobe/mk_aes_anchors.py --set-y --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_aes_anchors --set-y --check\n"
else printf "  ⛔ FAIL hwprobe/mk_aes_anchors --set-y --check\n"; rc=1; fi
# D345: the VEX-silicon pins, from hwprobe's VEX-silicon rows.
if python3 hwprobe/mk_vexsil_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsil_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsil_anchors --check\n"; rc=1; fi
# D348: the second VEX-silicon path's pins, from hwprobe's vexsilb rows.
if python3 hwprobe/mk_vexsilb_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilb_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilb_anchors --check\n"; rc=1; fi
# D350: the VEX memory-operand pins, from hwprobe's vexsilc rows.
if python3 hwprobe/mk_vexsilc_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilc_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilc_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_vexsild_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsild_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsild_anchors --check\n"; rc=1; fi
# D361: the VEX memory pins of the silicon rows, from hwprobe's vexsile rows.
if python3 hwprobe/mk_vexsile_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsile_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsile_anchors --check\n"; rc=1; fi
# D371: the VEX movd/movq pins, from hwprobe's vexsilf rows.
if python3 hwprobe/mk_vexsilf_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilf_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilf_anchors --check\n"; rc=1; fi
# D374: the VEX twins' pins.
if python3 hwprobe/mk_vexsilg_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilg_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilg_anchors --check\n"; rc=1; fi
# D375: the lane insert/extract pins.
if python3 hwprobe/mk_vexsilh_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilh_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilh_anchors --check\n"; rc=1; fi
# D376: movntdqa and the VEX half-move pins.
if python3 hwprobe/mk_vexsili_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsili_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsili_anchors --check\n"; rc=1; fi
# D379: the pabs / pmulld pins.
if python3 hwprobe/mk_vexsilj_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilj_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilj_anchors --check\n"; rc=1; fi
# D384: wave E's pins (set C and its VEX twins, one unit).
if python3 hwprobe/mk_simda_anchors.py --set-c --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_simda_anchors --set-c --check\n"
else printf "  ⛔ FAIL hwprobe/mk_simda_anchors --set-c --check\n"; rc=1; fi
# D414: part C at xmm (set D, its own unit).
if python3 hwprobe/mk_simda_anchors.py --set-d --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_simda_anchors --set-d --check\n"
else printf "  ⛔ FAIL hwprobe/mk_simda_anchors --set-d --check\n"; rc=1; fi
# D419: D409's five at xmm (set E, its own unit).
if python3 hwprobe/mk_simda_anchors.py --set-e --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_simda_anchors --set-e --check\n"
else printf "  ⛔ FAIL hwprobe/mk_simda_anchors --set-e --check\n"; rc=1; fi
# D420: PHADDW/PHADDD at xmm (set F) and their VEX twins (set R), each its own unit.
if python3 hwprobe/mk_simda_anchors.py --set-f --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_simda_anchors --set-f --check\n"
else printf "  ⛔ FAIL hwprobe/mk_simda_anchors --set-f --check\n"; rc=1; fi
if python3 hwprobe/mk_vexsilr_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilr_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilr_anchors --check\n"; rc=1; fi
# D421: the non-temporal stores (set S, its own unit).
if python3 hwprobe/mk_vexsils_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsils_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsils_anchors --check\n"; rc=1; fi
# D422: the VEX twins of D419's five (set T, its own unit).
if python3 hwprobe/mk_vexsilt_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilt_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilt_anchors --check\n"; rc=1; fi
# D423: VPSHUFB ymm and the 0F 70 group at VEX (set U, its own unit).
if python3 hwprobe/mk_vexsilu_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilu_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilu_anchors --check\n"; rc=1; fi
# D424: VPERMQ and the immediate blends (set V, its own unit).
if python3 hwprobe/mk_vexsilv_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilv_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilv_anchors --check\n"; rc=1; fi
# D425: the AVX2 broadcasts (set W, its own unit).
if python3 hwprobe/mk_vexsilw_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilw_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilw_anchors --check\n"; rc=1; fi
# D426: VPERM2I128/VPERM2F128 (set X, its own unit).
if python3 hwprobe/mk_vexsilx_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilx_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilx_anchors --check\n"; rc=1; fi
# D427: PMOVZX/PMOVSX (set Y, its own unit).
if python3 hwprobe/mk_vexsily_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsily_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsily_anchors --check\n"; rc=1; fi
# D428: the cheap remainder (set Z, its own unit).
if python3 hwprobe/mk_vexsilz_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilz_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilz_anchors --check\n"; rc=1; fi
# D429: the variable blends (set AA, its own unit).
if python3 hwprobe/mk_vexsilaa_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilaa_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilaa_anchors --check\n"; rc=1; fi
# D430: part A (set AB, its own unit).
if python3 hwprobe/mk_vexsilab_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilab_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilab_anchors --check\n"; rc=1; fi
# D431: part B (set AC, its own unit).
if python3 hwprobe/mk_vexsilac_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilac_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilac_anchors --check\n"; rc=1; fi
# D432: part A (set AD, its own unit).
if python3 hwprobe/mk_mxcsr_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mxcsr_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mxcsr_anchors --check\n"; rc=1; fi
# D433: the movmsk family (set AE, its own unit).
if python3 hwprobe/mk_movmsk_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_movmsk_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_movmsk_anchors --check\n"; rc=1; fi
# D434: the cheap FP twins (set AF, its own unit).
if python3 hwprobe/mk_vexfp_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexfp_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexfp_anchors --check\n"; rc=1; fi
# D435: FMA3 (set AG, its own unit).
if python3 hwprobe/mk_fma_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_fma_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_fma_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_cmp_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_cmp_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_cmp_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_cvt_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_cvt_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_cvt_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_mmxmov_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxmov_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxmov_anchors --check\n"; rc=1; fi
# D437: sets AK1 and AK2's pins, each its own unit.
if python3 hwprobe/mk_resid_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_resid_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_resid_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_resfp_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_resfp_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_resfp_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_pcmp_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_pcmp_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_pcmp_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_gather_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_gather_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_gather_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_evexmov_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_evexmov_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_evexmov_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_evexb_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_evexb_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_evexb_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_tail_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_tail_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_tail_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_vexsilk_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilk_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilk_anchors --check\n"; rc=1; fi
# D393: wave F's pins (the five VEX unpacks, one unit).
if python3 hwprobe/mk_vexsill_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsill_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsill_anchors --check\n"; rc=1; fi
# D394: wave G's pins (the VEX scalar floating-point forms, one unit).
if python3 hwprobe/mk_vexsilm_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilm_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilm_anchors --check\n"; rc=1; fi
# D407/D408: the MMX silicon pins (Tests/AnchorsMmxSil.lean, set A; Tests/AnchorsMmxSilB.lean, set B). Ran nowhere until D408.
if python3 hwprobe/mk_mmxsil_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxsil_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxsil_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_mmxsil_anchors.py --set-b --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxsil_anchors --set-b --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxsil_anchors --set-b --check\n"; rc=1; fi
# D411: set C (Tests/AnchorsMmxSilC.lean).
if python3 hwprobe/mk_mmxsil_anchors.py --set-c --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxsil_anchors --set-c --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxsil_anchors --set-c --check\n"; rc=1; fi
# D412: set D (Tests/AnchorsMmxSilD.lean).
if python3 hwprobe/mk_mmxsil_anchors.py --set-d --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxsil_anchors --set-d --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxsil_anchors --set-d --check\n"; rc=1; fi
# D414: set E (part C at %mm) and set D's VEX twins, each its own unit.
if python3 hwprobe/mk_mmxsil_anchors.py --set-e --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxsil_anchors --set-e --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxsil_anchors --set-e --check\n"; rc=1; fi
if python3 hwprobe/mk_vexsiln_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsiln_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsiln_anchors --check\n"; rc=1; fi
# D415: set F (part D at %mm) and the VEX.128 vpinsr/vpextr rows, each its own unit (set N rides mk_shuf_anchors).
if python3 hwprobe/mk_mmxsil_anchors.py --set-f --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_mmxsil_anchors --set-f --check\n"
else printf "  ⛔ FAIL hwprobe/mk_mmxsil_anchors --set-f --check\n"; rc=1; fi
if python3 hwprobe/mk_vexsilo_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilo_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilo_anchors --check\n"; rc=1; fi
# D417 step (c): the VEX logical shifts, set p (register count, imm8) and set q (m128 count), each its own unit.
if python3 hwprobe/mk_vexsilp_anchors.py --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilp_anchors --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilp_anchors --check\n"; rc=1; fi
if python3 hwprobe/mk_vexsilp_anchors.py --set-q --check >/dev/null 2>&1; then printf "  ok   hwprobe/mk_vexsilp_anchors --set-q --check\n"
else printf "  ⛔ FAIL hwprobe/mk_vexsilp_anchors --set-q --check\n"; rc=1; fi
# ⛔⛔ ADDED 2026-09-20 (paris): `mk_anchors --check` proves Tests/Anchors.lean matches the
#   GENERATOR byte for byte. It proves NOTHING about whether the generator's PINNED set is still
#   CORRECT -- PINNED is DECLARED, and its reach half is measured by a command nothing ran.
#   `reach_table.py` was built (D267 §2) precisely so that declaration has a re-runnable origin,
#   and it was invoked by NOTHING in scripts/ or .github/: measured 2026-09-20, `reach_table`
#   appeared in exactly ONE tracked file, its own source, against a control of 11 for `mk_anchors`.
#   ⇒ 🔑 THE INSTRUMENT EXISTED, WAS CORRECT, AND EMITTED THE RIGHT WARNING, WHILE THE TRIGGER
#     THAT WOULD FIRE IT DID NOT EXIST. A tool nobody runs is a declared coverage claim, not coverage.
#   ARM 3 is the load-bearing half here: it derives the stream map from the vectors' CONSTRUCTORS in
#   Tests/Vectors.lean, so a vector added to a form without a STREAMS line reds instead of silently
#   changing which rows are reached. That matters more since B4 than it ever has: 20 of B4's 42
#   CARRIED rows are reached by exactly ONE pre-state pair, against ZERO of 14 in the landed sibling,
#   and `mk_anchors`'s "fails safe" holds in one direction only -- a row that STOPS being reached
#   leaves a MISSING pin, which the differential then reports as agreement rather than as a gap.
#   ⛔ IT IS `--selftest-static`, NOT `--selftest`, AND THAT IS THE WHOLE POINT: ARMS 1 and 2 need
#   `run/reach_streams.out`, which is UNTRACKED BY DESIGN, so the full selftest exits 1 on a clean
#   checkout. MEASURED before wiring, by moving the artifact aside. An arm that cannot run where it
#   is wired is not coverage, it is a red. The static mode prints what it did NOT measure beside its
#   verdict, and RED-BACKWARDS in that same condition still reds it. ~1 s, no Lean, no heavy slot.
if python3 hwprobe/reach_table.py --selftest-static >/dev/null 2>&1; then printf "  ok   hwprobe/reach_table --selftest-static\n"
else printf "  ⛔ FAIL hwprobe/reach_table --selftest-static\n"; rc=1; fi
# D778: the arms of the kernel-cost gate that profile nothing, 40 s and no Lean. CI has them in a job of their own; here nothing ran them, and three
#   files stood on a branch for a day with a red that only the next pull request would have shown.
if python3 scripts/kernel_cost.py --selftest-static >/dev/null 2>&1; then printf "  ok   kernel_cost --selftest-static\n"
else printf "  ⛔ FAIL kernel_cost --selftest-static\n"; rc=1; fi
# ⛔⛔ ADDED 2026-10-18 (paris, D345's red on #108): every `python3 <script>.py … --check…` command in
#   ci.yml, READ FROM ci.yml rather than listed here. The hand list above is a subset of CI and
#   rots: on #108 CI reddened on `p2_roster.py --check` (a derived doc V7 never regenerated) while
#   this script had never run it, nor k_roster --check, oracle_availability --check-encodings or
#   delta_band_calibration --check. A command the lines above already ran is skipped by name; the
#   count of commands read is printed, so a parse that finds nothing reads as a refusal, not as ok.
#   All of them ran on yukon in ≤ 32 s each (2026-10-18). None takes the heavy slot.
ci_checks=$(python3 - <<'PYEOF'
import re
seen = []
for line in open(".github/workflows/ci.yml", encoding="utf-8"):
    m = re.match(r"\s*(?:run:\s*)?(python3\s+\S+\.py\b.*\s--check[\w-]*)\s*$", line)
    if m and m.group(1) not in seen:
        seen.append(m.group(1))
print("\n".join(seen))
PYEOF
)
n_ci=$(printf "%s\n" "$ci_checks" | grep -c 'python3' || true)
if [ "$n_ci" -lt 1 ]; then printf "  ⛔ FAIL ci.yml --check census: 0 commands read (the parse found nothing)\n"; rc=1; fi
[ -x .lake/build/bin/x86lean-diff ] || printf "  ⚠️  no .lake/build/bin/x86lean-diff in this checkout: CI builds it before these steps, so the ones\n      that run it (p2_roster, p2_residue, claimed_forms) FAIL here until \`python3 scripts/lean_route.py build\`\n"
n_ran=0
while IFS= read -r cmd; do
  [ -n "$cmd" ] || continue
  name=${cmd#python3 }
  case "$name" in
    hwprobe/mk_anchors.py\ --check|hwprobe/mk_int_anchors.py\ --check|hwprobe/mk_shuf_anchors.py\ --check|\
    hwprobe/mk_simda_anchors.py\ --check|hwprobe/mk_sha_anchors.py\ --check|hwprobe/mk_aes_anchors.py\ --check) continue ;;
  esac
  n_ran=$((n_ran+1))
  if $cmd >/dev/null 2>&1; then printf "  ok   %s   (from ci.yml)\n" "$name"
  else printf "  ⛔ FAIL %s   (from ci.yml)\n" "$name"; rc=1; fi
done <<< "$ci_checks"
printf "  ci.yml --check census: %s command(s) read, %s run here, the rest ran above by name\n" "$n_ci" "$n_ran"
# ⛔⛔ ADDED 2026-10-25 (paris, the #132 red, STATUS row 21): the reader above sees only `python3 <x>.py … --check…`
#   lines, so a `.sh` red probe and every `--selftest` in ci.yml were invisible to it. MEASURED that day: 19 of the
#   build job's 47 `run:` steps carried a command this script never ran, and `segment_redprobe.sh` (a literal count D355
#   made stale) reddened CI with this script green. This second reader takes `./scripts/<x>.sh` lines and
#   `python3 <x>.py --selftest…` lines from ci.yml's BUILD job (the others profile, shard or need a runner), skips one this script already runs (its text appears above), and
#   SKIPS BY NAME, printing why, the ones too heavy or too external for a local gate. A parse that finds nothing refuses.
#   ⛔ CARRIED ONTO MASTER 2026-12-03 (row 21; built 10-25 and never opened): re-measured that day, the build job's
#   `--selftest` lines this script did not run had grown from 19 to about 65, nearly all hwprobe row generators added
#   since (mk_*_rows.py --selftest). Since row 81 the script keeps `ran_cmds`, so this reader records what it runs there
#   and skips what is already in it, and the check_claims/label_fit loop and the bare census below skip what it ran:
#   no command runs twice.
ci_more=$(python3 - <<'PYEOF'
import re
# (D468 b) THIS script's own commands above `ci_more=`, comment lines excluded: a ci.yml command found there is
# marked ABOVE and not run twice. The match needs a non-[\w-] character (or the end) after it, so
# `x.py --selftest` is not taken as run by a line running `x.py --selftest-static` (paper's NOTE on #231).
own = []
for ln in open("scripts/preflight.sh", encoding="utf-8"):
    if ln.startswith("ci_more="):
        break
    if not ln.lstrip().startswith("#"):
        own.append(ln)
own = "".join(own)
def above(c):
    t = c[len("python3 "):] if c.startswith("python3 ") else c
    return re.search(re.escape(t) + r"(?![\w-])", own) is not None
BARE_PY = (r"(?:^\s*(?:-\s*)?(?:run:\s*)?|[;&|]\s*)(python3\s+(?:scripts|hwprobe)/(?!check_)[\w.-]+\.py)"
           r"(?=\s*(?:$|[;&|>]))")
seen, in_build = [], False
for line in open(".github/workflows/ci.yml", encoding="utf-8"):
    j = re.match(r"^  ([a-z][\w-]*):\s*$", line)     # a job key, two spaces in under `jobs:`
    if j:
        in_build = j.group(1) == "build"
        continue
    if not in_build:
        continue                                       # the BUILD job only: the others profile or shard
    if line.lstrip().startswith("#"):
        continue
    # kent's LOW on #231 (bus 12-03 08:23): flags may come BEFORE `--selftest` (mk_simda_anchors.py --set-b --selftest),
    # and a command may sit after `;` with a redirect behind it (`rc=0; python3 scripts/demand_census.py --selftest >
    # "$RUNNER_TEMP/..." || rc=$?`). A command is taken only at a COMMAND POSITION (line start, `run:`, or after ; && ||)
    # and ends at end of line or a shell operator; its own redirect is dropped (this script discards output anyway).
    m = re.match(r"\s*(?:-\s*)?(?:run:\s*)?(\./scripts/[\w.-]+\.sh)\s*$", line)
    # D518: a `selftest` SUBCOMMAND (`python3 scripts/vacuity_census.py selftest`) is a selftest too; before D518 no
    # build-job line had that shape, and this reader neither took it nor declared it UNCOVERED.
    cmds = [m.group(1)] if m else re.findall(
        r"(?:^\s*(?:-\s*)?(?:run:\s*)?|[;&|]\s*)(python3\s+\S+\.py(?:\s+--[\w-]+)*\s+(?:--self-?test[\w-]*|selftest)(?:\s+--[\w-]+)*)"
        r"(?=\s*(?:$|[;&|>]))", line)
    # ⛔ D485 §10: a FLAGLESS `python3 scripts/<x>.py` that is not `check_*` (the bare census below owns those). No reader
    # took one, and none declared it UNCOVERED (its tokens are neither `--selftest` nor `.sh`): `census_redprobe.py`
    # (ci.yml:342, the build job's only such command, measured 12-05) reddened CI from 838dc43 on with this script green.
    cmds += re.findall(BARE_PY, line)
    for c in cmds:
        c = ("ABOVE " + c) if above(c) else c
        if c not in seen:
            seen.append(c)
    # DECLARED UNCOVERED: a build-job command line naming a selftest or a .sh probe that no shape above took is
    # printed as a number with its text, so the next new shape is visible instead of silent.
    # (D468 a) PARTIAL: a line whose selftest/probe tokens outnumber the commands taken from it is declared too, so a
    # second command in a shape the regex refuses is not silent (paper's LOW, kent's NOTE 2 on #231). (c) `--self-test`
    # counts as a selftest token.
    toks = len(re.findall(r"--self-?test|\.py\s+selftest\b|scripts/[\w.-]+\.sh", line)) + len(re.findall(BARE_PY, line))
    if toks > len(cmds):
        seen.append(("UNCOVERED " if not cmds else "UNCOVERED (partial) ") + line.strip())
    # (D468 c) a built-tree BINARY's selftest subcommand (`lake env .lake/build/bin/x86lean-diff selftest-shards 20`)
    # needs a build and lake, so it is outside a script reader: declared, never run (kent's NOTE 1 on #231).
    if re.search(r"x86lean-diff\s+\S*selftest", line):
        seen.append("OUTSIDE " + line.strip())
print("\n".join(seen))
PYEOF
)
ci_uncov=$(printf "%s\n" "$ci_more" | grep '^UNCOVERED ' || true)
ci_outside=$(printf "%s\n" "$ci_more" | grep '^OUTSIDE ' || true)
ci_more=$(printf "%s\n" "$ci_more" | grep -v -e '^UNCOVERED ' -e '^OUTSIDE ' || true)
n_more=$(printf "%s\n" "$ci_more" | grep -cE '\.sh$|--self-?test|\.py$|\.py selftest$' || true)
if [ "$n_more" -lt 1 ]; then printf "  ⛔ FAIL ci.yml probe/selftest census: 0 commands read (the parse found nothing)\n"; rc=1; fi
# "Ran above" is decided in the parser (an ABOVE line): this script's own non-comment text before `ci_more=`, with a
# boundary after the hit (D468 b).
# Two prerequisites CI provides before these lines and a checkout may lack (measured 2026-12-03 in a fresh worktree:
# 9 of 69 FAILED for exactly these, none for a code red). They are not skipped: in a built checkout they run, and here
# their FAIL arrives with the reason beside it, as the --check reader's binary warning does above.
[ -d .lake/build/lib/lean/X86 ] || printf "  ⚠️  no built library in this checkout: asm_front --selftest, the three red probes, check_readme_lean\n      --selftest and the binary readers (p2_roster, p2_residue, claimed_forms) will FAIL here for that reason, not a code red\n"
[ -d vendor/k-x86-64/semantics ] || printf "  ⚠️  no K tree (vendor/k-x86-64): k_roster --selftest will FAIL here; scripts/setup_k_roster.sh fetches it (skipped below)\n"
n_more_ran=0; n_more_skip=0; n_more_above=0; above_names=""
while IFS= read -r cmd; do
  [ -n "$cmd" ] || continue
  case "$cmd" in
    ./scripts/axiom_gate.sh|./scripts/axiom_gate_selftest.sh)
      printf "  SKIP %s   (from ci.yml: builds the whole library; run it before a release, not at every preflight)\n" "$cmd"
      n_more_skip=$((n_more_skip+1)); continue ;;
    ./scripts/setup_k_roster.sh)
      printf "  SKIP %s   (from ci.yml: fetches K's tree over the network)\n" "$cmd"
      n_more_skip=$((n_more_skip+1)); continue ;;
  esac
  case "$cmd" in ABOVE\ *) n_more_above=$((n_more_above+1)); above_names="$above_names|${cmd#ABOVE }"; continue ;; esac
  case "$ran_cmds" in *"|$cmd|"*) n_more_above=$((n_more_above+1)); above_names="$above_names|$cmd"; continue ;; esac
  ran_cmds="$ran_cmds|$cmd|"
  n_more_ran=$((n_more_ran+1))
  if $cmd >/dev/null 2>&1; then printf "  ok   %s   (from ci.yml)\n" "$cmd"
  else printf "  ⛔ FAIL %s   (from ci.yml)\n" "$cmd"; rc=1; fi
done <<< "$ci_more"
printf "  ci.yml probe/selftest census: %s command(s) read, %s run here, %s skipped by name, %s ran above\n" "$n_more" "$n_more_ran" "$n_more_skip" "$n_more_above"
# D470 (paper's NOTE 1 on #232): "ran above" is decided by TEXT, so a line that only QUOTES a command (a printf hint)
# would mark it ABOVE. Each ABOVE command is NAMED here, so a reader sees which command was not run here and why.
# D471 (paper's NOTE 1 on #233): the count has TWO arms, an ABOVE line and a `ran_cmds` hit (a command a loop above
# ran), and both name, so the count and the names cannot part; dead today (ran_cmds holds no .sh or --selftest yet).
if [ -n "$above_names" ]; then
  printf "%s\n" "$above_names" | tr '|' '\n' | sed '/^$/d; s/^/       ran above, not here: /'
fi
n_uncov=$(printf "%s\n" "$ci_uncov" | grep -c '^UNCOVERED ' || true)
if [ "$n_uncov" -gt 0 ]; then
  printf "  ⚠️  %s build-job line(s) name a selftest or a .sh probe in a shape this reader does not take (CI runs them):\n" "$n_uncov"
  printf "%s\n" "$ci_uncov" | sed 's/^UNCOVERED /       /'
fi
n_out=$(printf "%s\n" "$ci_outside" | grep -c '^OUTSIDE ' || true)
if [ "$n_out" -gt 0 ]; then
  printf "  ·    %s build-job line(s) run a built-tree binary's selftest subcommand: outside a script reader, CI runs them\n" "$n_out"
fi
# ⛔ ADDED 2026-09-12 (D215): the drift gate's selftest reads the REAL window, so a new
#   top-level directory with no exemption rule reds CI's kernel-delta job. It was not on
#   this list, and `d7dbd58` met the refusal in CI after the push. ~17 s together.
# ⛔ D225: `kernel_drift --gap` audits HEAD's first-parent chain, so it CANNOT SEE a `.lean` change that
# is staged or unstaged. On 2026-09-12 this loop printed "ok kernel_drift --gap" over a staged comment-
# only batch, the batch was committed and pushed without its ledger row, and CI's kernel-delta job went
# red on exactly that gap. A green about HEAD is not a green about the commit you are about to make.
pending_lean=$(git diff --name-only HEAD -- '*.lean' 2>/dev/null)
if [ -n "$pending_lean" ]; then
  printf "  ⛔ FAIL uncommitted .lean change(s) — --gap below reads HEAD and cannot see them:\n"
  printf "         %s\n" $pending_lean
  printf "         commit, re-run, and land through the ledger ritual (kernel_drift.py --record)\n"
  rc=1
fi
# ⛔ ADDED 2026-09-15 (D250): CI's build job runs `check_claims.py --selftest` and `label_fit.py --selftest` in the
#   same step as the manifest check, and this loop ran only the check. The selftest's prose plants anchor on the
#   PAPER's text, so rewording a sentence can break an arm while every derivation stays green: D250 reworded the
#   coverage sentence, preflight read rc 0, and CI's build went red on the plant. A paper edit is a gate edit here.
for t in check_claims label_fit; do
  case "$ran_cmds" in *"|python3 scripts/$t.py --selftest|"*) printf "  ·    %s --selftest   (ran above, from ci.yml: its verdict is that line)\n" "$t"; continue ;; esac
  ran_cmds="$ran_cmds|python3 scripts/$t.py --selftest|"
  if python3 "scripts/$t.py" --selftest >/dev/null 2>&1; then printf "  ok   %s --selftest\n" "$t"
  else printf "  ⛔ FAIL %s --selftest\n" "$t"; rc=1; fi
done
# ⛔⛔ ADDED 2026-11-21 (paris, queue row 81): the census above reads only `… --check*` commands, and CI also runs
#   `check_*` gates BARE (or with `--selftest` alone). #205 reddened at `build` on `check_listings.py`, which this script
#   never ran; measured the same day, 35 such commands are in ci.yml and the hand loop above names 15 of the bare ones.
#   ⇒ every ci.yml command of the form `python3 scripts/check_<name>.py [--selftest]`, READ FROM ci.yml, is run here
#   unless THIS script already ran that exact command above (recorded in `ran_cmds` as it ran, never a second list).
#   The `check_*` family is read-only by convention and the whole set took 125 s on yukon (2026-11-21), 98 of them
#   `check_claims --selftest`, which the loop just above runs (this census sits AFTER it, so ran_cmds holds it:
#   paper's MEDIUM on #208, where it sat before the loop and ran that selftest twice). The counts are printed, so a parse that finds
#   nothing reads as a refusal, not as ok.
bare_checks=$(BARE_CI="${PREFLIGHT_CI_YML:-.github/workflows/ci.yml}" python3 - <<'PYEOF2'
import os, re
seen = []
for line in open(os.environ["BARE_CI"], encoding="utf-8"):
    m = re.match(r"\s*(?:-\s*)?(?:run:\s*)?(python3\s+scripts/check_\w+\.py(?:\s+--selftest)?)\s*$", line)
    if m and m.group(1) not in seen:
        seen.append(m.group(1))
print("\n".join(seen))
PYEOF2
)
n_bare=$(printf "%s\n" "$bare_checks" | grep -c 'python3' || true)
if [ "$n_bare" -lt 1 ]; then printf "  ⛔ FAIL ci.yml bare check_* census: 0 commands read (the parse found nothing)\n"; rc=1; fi
n_bran=0; n_bskip=0
while IFS= read -r cmd; do
  [ -n "$cmd" ] || continue
  case "$ran_cmds" in *"|$cmd|"*) n_bskip=$((n_bskip+1)); continue ;; esac
  n_bran=$((n_bran+1))
  if $cmd >/dev/null 2>&1; then printf "  ok   %s   (from ci.yml, bare)\n" "${cmd#python3 }"
  else printf "  ⛔ FAIL %s   (from ci.yml, bare)\n" "${cmd#python3 }"; rc=1; fi
done <<< "$bare_checks"
printf "  ci.yml bare check_* census: %s command(s) read, %s run here, %s already run above\n" "$n_bare" "$n_bran" "$n_bskip"
# ⛔⛔ D587 (row 297): the three readers above each take a SHAPE, and a build-job command with any other flag was neither run nor
#   declared: 14 of them on 2026-12-18, one (`primitive_census.py --silicon-join`) red on six branches while this script was green. This
#   accounts for EVERY python command of the build job against what the readers took: the read-only cheap flags run here, the rest are named
#   with a reason, and a command no rule names FAILS. `preflight_flags.py --selftest` (read from ci.yml above) plants each case.
flag_plan=$({ printf "%s\n" "$ci_checks" "$ci_more" "$bare_checks"; printf "%s\n" "$ran_cmds" | tr '|' '\n'; } | python3 scripts/preflight_flags.py --plan) || flag_plan=""
n_flag=$(printf "%s\n" "$flag_plan" | sed -n 's/^COUNT //p')
if [ "${n_flag:-0}" -lt 1 ]; then printf "  ⛔ FAIL ci.yml build-job accounting: 0 commands read (the parse found nothing)\n"; rc=1; fi
n_frun=0; n_fskip=0
ftmp=$(mktemp -d "${TMPDIR:-/tmp}/x86lean-flags.XXXXXX")   # D591: a RUN command's temporary files go here, and go
while IFS= read -r row; do
  case "$row" in
    RUN\ *) cmd=${row#RUN }; n_frun=$((n_frun+1))
      if TMPDIR="$ftmp" $cmd </dev/null >/dev/null 2>&1; then printf "  ok   %s   (from ci.yml, by flag)\n" "${cmd#python3 }"
      else printf "  ⛔ FAIL %s   (from ci.yml, by flag)\n" "${cmd#python3 }"; rc=1; fi ;;
    SKIP\ *) n_fskip=$((n_fskip+1)); printf "  SKIP %s\n" "${row#SKIP python3 }" ;;
    UNREAD\ *) printf "  ⛔ FAIL a build-job command this script neither runs nor names: %s\n" "${row#UNREAD }"; rc=1 ;;
    STALE\ *) printf "  ⛔ FAIL a rule of preflight_flags.py that meets no command: %s\n" "${row#STALE }"; rc=1 ;;
  esac
done <<< "$flag_plan"
rm -rf "${ftmp:?}"
printf "  ci.yml build-job accounting: %s python command(s), %s run here by flag, %s skipped by name, the rest read above\n" "${n_flag:-0}" "$n_frun" "$n_fskip"
# The delta budget is DERIVED from the committed corpus (D151): ci.yml's two lines, into a temporary file (0.2 s).
kdb=$(mktemp "${TMPDIR:-/tmp}/x86lean-kdb.XXXXXX")
if python3 scripts/kernel_delta_history.py --register-budget "$kdb" --readings docs/kernel-delta-history-2026-09-04.jsonl >/dev/null 2>&1 \
   && diff -q scripts/kernel_delta_budget.txt "$kdb" >/dev/null; then printf "  ok   the delta budget re-derives byte for byte\n"
else printf "  ⛔ FAIL scripts/kernel_delta_budget.txt is not what its readings derive\n"; rc=1; fi
rm -f "${kdb:?}"
# ⛔ D476: the selftest goes through its gate, which judges a merge-shaped branch on the synthetic merge CI's
#   pull_request run checks (a branch's own landing row reads unexplained at the head), and prints the head's reds.
bash scripts/kernel_drift_selftest_gate.sh || rc=1
for a in --gap; do
  if python3 scripts/kernel_drift.py $a >/dev/null 2>&1; then printf "  ok   kernel_drift %s\n" "$a"
  else printf "  ⛔ FAIL kernel_drift %s\n" "$a"; rc=1; fi
done
# ⛔ ADDED 2026-09-16 (D264): the --gap above reads HEAD's first-parent chain, but a PR lands as a MERGE whose
#   chain is origin/master → merge. A ledger row keyed on a BRANCH-INTERNAL base is recorded on HEAD and missing
#   on the merge: this loop read ok on PR #27's head and CI's pull_request run went red on the drift gate's
#   partition arm. So the gap is ALSO read on a synthetic merge commit (an object only: never checked out, never pushed).
if git rev-parse -q --verify origin/master >/dev/null 2>&1 && ! git merge-base --is-ancestor HEAD origin/master; then
  if smtree=$(git merge-tree --write-tree origin/master HEAD 2>/dev/null) \
     && smerge=$(git commit-tree "$smtree" -p origin/master -p HEAD -m "preflight: synthetic merge" 2>/dev/null); then
    if python3 scripts/kernel_drift.py --gap --head "$smerge" >/dev/null 2>&1; then
      printf "  ok   kernel_drift --gap on the merge with origin/master (%s)\n" "${smerge:0:9}"
    else printf "  ⛔ FAIL kernel_drift --gap on the merge with origin/master: the row must be keyed on origin/master\n"; rc=1; fi
  else printf "  ⛔ FAIL could not synthesize the merge with origin/master (a conflict?): the drift gap is UNREAD\n"; rc=1; fi
fi
for a in --tree --history --messages; do
  if python3 scripts/check_private_paths.py $a >/dev/null 2>&1; then printf "  ok   private-paths %s\n" "$a"
  else printf "  ⛔ FAIL private-paths %s\n" "$a"; rc=1; fi
done
# D756 (line 287): the two gates of scrub.yml that the forge requires and no local list held. They read files alone. scrub.yml gives the
#   second one `--base` on a pull request, which asks one thing more: that a claim the request adds has its read.
for g in check_verification_claims check_prose_lean; do
  if python3 scripts/$g.py --verbose >/dev/null 2>&1; then printf "  ok   %s --verbose\n" "$g"
  else printf "  ⛔ FAIL %s --verbose\n" "$g"; rc=1; fi
done
# D794 (row 536): four more of scrub.yml's, a few seconds together. The forge requires the first two. Left to it: `check_infra_names.py --history`
#   (over a minute); `check_pr_descriptions.py --open`, which reads the forge; its self-tests and provers; and what is asked of one push alone, its
#   range and the name of its branch (`--range`, `--ref`, `gate_scan.py push`), which `.githooks/pre-push` asks where it is armed (D804).
for c in "check_commit_trailers.py --range HEAD" "check_pr_descriptions.py --history" "check_infra_names.py --tree" "check_infra_names.py --range HEAD"; do
  if python3 scripts/$c >/dev/null 2>&1; then printf "  ok   %s\n" "$c"
  else printf "  ⛔ FAIL %s\n" "$c"; rc=1; fi
done
# D773: and once more as scrub.yml asks a pull request, against the default branch: the list of accepted claims may only shrink. No push is
#   asked this, so a branch was green until its pull request. It is asked always: a clone without the ref is told so and does not skip it.
if python3 scripts/check_prose_lean.py --verbose --base refs/remotes/origin/master >/dev/null 2>&1; then printf "  ok   check_prose_lean against origin/master\n"
else printf "  ⛔ FAIL check_prose_lean --verbose --base refs/remotes/origin/master: a pull request would be red, or the ref is not here\n"; rc=1; fi
# ⛔ ADDED 2026-09-13 (D240) FOR THE REASON THE COMMENT ABOVE THIS LOOP RECORDS: ARM A′'s
#   two static arms are in CI's `cost-gate-selftests`, they take ~2 s together, and the failure
#   they catch is the one this loop exists for — a registry edit that reds CI after the
#   push. `--check-registry` in particular reds when A′'s coarse ceilings and
#   `kernel_ceilings.txt`'s tight ones are re-registered out of step, which is a FILE edit
#   and so exactly the kind of thing that lands here without a Lean build to warn anyone.
for a in --selftest --check-registry; do
  if python3 scripts/ku_delta.py $a >/dev/null 2>&1; then printf "  ok   ku_delta %s\n" "$a"
  else printf "  ⛔ FAIL ku_delta %s\n" "$a"; rc=1; fi
done
# ⚖️ D632: the per-unit window acceptance that ku_delta now calls. Its self-test sits in ci.yml's cost-gate-selftests job (D705), which the
#   build-job reader above does not read, so it is run here by name (its `--check` is read from ci.yml with the others).
if python3 scripts/delta_accept.py --selftest >/dev/null 2>&1; then printf "  ok   delta_accept --selftest\n"
else printf "  ⛔ FAIL delta_accept --selftest\n"; rc=1; fi
# D662: here and not in ci.yml, because the cure rewrites the branch, which is free only before it is read.
if python3 scripts/delta_accept.py --check-window; then printf "  ok   delta_accept --check-window\n"
else printf "  ⛔ FAIL delta_accept --check-window (a .lean commit without its decision number)\n"; rc=1; fi

echo "── master's LAST CI VERDICT (the half my loop never asked) ───"
if ! command -v gh >/dev/null 2>&1; then
  # ⛔ A MISSING TOOL IS AN UNKNOWN VERDICT, NOT A PASS.
  echo "  ⛔ REFUSED: gh unavailable — master's verdict is UNKNOWN, not green."; exit 1
fi
head_sha=$(git rev-parse HEAD)
runs=$(gh run list --workflow CI --branch master --limit 12 \
        --json databaseId,headSha,status,conclusion 2>/dev/null) || runs=""
if [ -z "$runs" ]; then
  echo "  ⛔ REFUSED: could not reach the forge — verdict UNKNOWN, not green."; exit 1
fi
# ⛔⛔ THE DISTINCTION THAT COST THREE PUSHES: cancelled is NOT red and NOT green.
# It is NO VERDICT. A `grep` for `failure` treats it as clean, which is precisely
# how `20319bf` — whose build was cancelled — got reported by me as "green".
# ⇒ So walk back to the last run where `build` actually REACHED A CONCLUSION, and
#   report THAT, with how many shas ago it was. The useful question is not "what
#   did the newest run say" but "WHEN WAS MASTER LAST ACTUALLY CHECKED".
last_id=""; last_sha=""; last_concl=""; skipped=0
# ⛔⛔ DO NOT FILTER BY RUN STATUS. A run is `in_progress` until its SLOWEST job
# ends, while `build` may have concluded long before — so a run-level filter hides
# the freshest verdict behind an unrelated job. That is "a run's status is an OR
# over its jobs" committed inside the very script written to repair it; measured
# here when `fae2121`'s build was green while its run still showed in_progress.
# ⇒ Ask each run for the BUILD JOB's own conclusion, newest first.
for row in $(echo "$runs" | jq -r '.[]|"\(.databaseId):\(.headSha)"'); do
  id="${row%%:*}"; sha="${row##*:}"
  c=$(gh run view "$id" --json jobs --jq '[.jobs[]|select(.name=="build")][0].conclusion // empty' 2>/dev/null)
  if [ "$c" = "success" ] || [ "$c" = "failure" ]; then
    last_id="$id"; last_sha="$sha"; last_concl="$c"; break
  fi
  skipped=$((skipped+1))
done
if [ -z "$last_id" ]; then
  echo "  ⛔ REFUSED: no run in the last 12 has a CONCLUDED build — master has NO VERDICT."; exit 1
fi
echo "  last CONCLUDED build: run $last_id @ ${last_sha:0:8} ⇒ $last_concl"
[ "$skipped" -gt 0 ] && echo "  ⚠️  $skipped newer run(s) gave NO verdict (cancelled/in-flight). Not green — silent."
# A job still running has an EMPTY conclusion, which printed as `selftest (2)=` and read as nothing at all;
# it now prints its status, so an in-flight job is visibly in flight rather than silently blank.
gh run view "$last_id" --json jobs --jq '.jobs[]|"    \(.name)=\(if (.conclusion // "") == "" then .status else .conclusion end)"' 2>/dev/null
if [ "$last_concl" = "failure" ]; then
  echo "  ⛔ MASTER'S LAST REAL VERDICT IS RED."; rc=1
fi
# ⛔⛔ ADDED 2026-09-12 (D215): the verdict above is the `build` job's ALONE. On `d7dbd58`
#   build and the gate were green while `kernel-delta` FAILED, and the job list printed
#   it without this script refusing. A run's verdict is an OR over its jobs.
red_jobs=$(gh run view "$last_id" --json jobs \
             --jq '[.jobs[]|select(.conclusion=="failure")|.name]|join(",")' 2>/dev/null)
if [ -n "$red_jobs" ]; then
  echo "  ⛔ A JOB IN THAT RUN IS RED: $red_jobs"; rc=1
fi
# ⚖️ D224 part 3: redfirst's verdict is a CHECK RUN with a third value, because its job goes green on
# UNMEASURED. Reading job conclusions alone would report an untrusted measurement as a pass.
verdict=$(gh api "repos/{owner}/{repo}/commits/$last_sha/check-runs?check_name=kernel-delta-redfirst%20verdict" \
            --jq '.check_runs[0].conclusion // empty' 2>/dev/null)
case "$verdict" in
  success) echo "  redfirst verdict: PASS" ;;
  neutral) echo "  ⚠️  redfirst verdict: UNMEASURED — arm 1 rejected identical trees (D224), or arm 2 could not"
           echo "      decide its plant (D511 §3): that run's measurement is untrusted. Not green, and not a miss." ;;
  failure) echo "  ⛔ redfirst verdict: FAIL — arm 1 was clean, so this is a real miss."; rc=1 ;;
  *)       echo "  ⚠️  redfirst verdict: none published at ${last_sha:0:8} (still running, cancelled, or before"
           echo "      D224) — UNKNOWN, not green." ;;
esac
if [ "$last_sha" != "$head_sha" ]; then
  n=$(git rev-list --count "$last_sha..$head_sha" 2>/dev/null || echo "?")
  echo "  ⚠️  HEAD (${head_sha:0:8}) is $n commit(s) PAST the last verdict — UNVERIFIED, not green."
fi
exit $rc
