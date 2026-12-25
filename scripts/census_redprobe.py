#!/usr/bin/env python3
"""⭐⭐ THE RED PROBE FOR THE CENSUS SELFTEST.

A selftest that has never been seen to FAIL is a selftest whose arms may be
testing nothing.  This probe breaks each rule the assembly column class rests on
— one at a time, in memory — and REQUIRES the selftest to go red.  A mutation
that leaves it green is a finding about the ARM, not about the mutation
([[feedback-probe-silence-has-two-causes]]).

⛔ IT WRITES NOTHING INTO THE REPOSITORY TREE.  The mutated source is executed
from a string with `__file__` pointed at the real script, so `root` still
resolves to the repo and `docs/COVERAGE.md` is still the model — but no mutated
file ever exists on disk, so an interrupted probe cannot leave one behind
(the P1 seal paid for that lesson with an EXIT trap that SIGKILL does not run).

⚠️ AND IT CARRIES A CONTROL: the unmutated source must go GREEN in the same
harness, or a red proves only that the harness is broken
([[feedback-a-probe-must-create-its-condition]]).
"""
import ast, io, json, os, re, subprocess, sys, contextlib

# ⛔ REFUSE AN UNKNOWN FLAG BEFORE ANY WORK HAPPENS — see portable.strict_flags.
# A script that declares no flags is the SHARPEST case: it ignores anything and
# runs its main path, so a mistyped flag produced a confident green about a
# subject nobody asked about (measured: check_encodings.py --self-test -> rc 0,
# "synonym collapse: CLEAN", having never run its self-test).
if __name__ == "__main__":
    import os as _os, sys as _sys
    _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
    from portable import strict_flags as _strict_flags
    _strict_flags(__file__)

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "demand_census.py")

# (label, needle, replacement) — each breaks exactly one rule
MUTATIONS = [
    # ⭐⭐ D405: the twin NAME removed, so an `%mm` form of a siliconTable mnemonic keys by the bare name and
    # every set test in `report` files it silicon (the census half's defect, as it stood at record 48).
    ("an MMX twin of a processor-refereed row keys by its bare name and is filed silicon (the D405 name removed)",
     "        if mm_twin(m) in mmx_twins_of(model):\n            return mm_twin(m)\n",  # ⭐ D411: re-anchored
     ""),
    ("MMX is no longer excluded (the over-claim this class found)",
     r'%[xyz]mm|%mm[0-7]\b|%k[0-7]\b|%st', r'%[xyz]mm|%k[0-7]\b|%st'),
    ("a shipped symlink counts as a second binary",
     "if os.path.islink(p) or not is_elf_x86_64(p):",
     "if not is_elf_x86_64(p):"),
    ("scalar floating point counts as packed SIMD",
     'SCALAR_FP = re.compile(r"(ss|sd)$")',
     'SCALAR_FP = re.compile(r"(?!x)x")'),
    ("the body route calls everything hand-written",
     'return "A" if n_packed / n_insns >= BODY_PACKED_FRACTION else "C"',
     'return "A"'),
    ("the body route's instruction floor is removed",
     "if n_insns < BODY_MIN_INSNS:", "if n_insns < 0:"),
    ("the name route claims every symbol",
     "        if ISA_COMPONENT.match(comp):\n            return \"A\"\n    return \"C\"",
     "        if ISA_COMPONENT.match(comp):\n            return \"A\"\n    return \"A\""),
    ("the name route matches a SUBSTRING instead of a component",
     "    for comp in re.split(r\"[._@]\", sym):\n        if ISA_COMPONENT.match(comp):",
     "    for comp in re.split(r\"[._@]\", sym):\n        if ISA_COMPONENT.search(comp) or \"sse\" in sym:"),
    ("an address no symbol covers is attributed to the previous function",
     "        return syms[i] if a <= addr < e else None",
     "        return syms[i]"),
    ("a column with NO symbol map reads as compiler output",
     '        if syms is None:\n            return "-"',
     '        if syms is None:\n            return "CC"'),
    ("a LOCK-prefixed instruction is priced as a vector gap, not as the P2 item",
     'if kind == "lock":\n        return LOCK_BUCKET',
     'if kind == "lock" and False:\n        return LOCK_BUCKET'),
    # ⭐ D367: the LOCK credit widened to every locked form of a modelled mnemonic, ignoring the derived list.
    ("a LOCK-prefixed form is credited by mnemonic alone, ignoring the derived lockable list (D367)",
     '    if ext == LOCK_BUCKET and r in lockable_of(model) and r in model:',
     '    if ext == LOCK_BUCKET and r in model:'),
    ("a segment-prefixed instruction is priced as a vector gap",
     'if kind == "segment":\n        return "segment base %fs:/%gs: (P2 addition 1)"',
     'if kind == "segment" and False:\n        return "segment base %fs:/%gs: (P2 addition 1)"'),
    # ⭐ D599: the 32-bit address size, three ways it could be lost.
    ("a 32-bit address size is asked after the prefixes and the register files, so a locked or a vector one keeps their bucket (D599)",
     '    if ADDR32_RE.search(text):      # ⭐ D599: before every other bucket, because the address is what no model form can say\n        return ADDR32\n    if SYSREG_RE.search(text):      # ⭐ D606: before every register file, for the operand is in none of them\n        return SYSREG\n    if kind == "lock":\n        return LOCK_BUCKET\n',
     '    if SYSREG_RE.search(text):      # ⭐ D606: before every register file, for the operand is in none of them\n        return SYSREG\n    if kind == "lock":\n        return LOCK_BUCKET\n    if ADDR32_RE.search(text):\n        return ADDR32\n'),
    ("a 32-bit index with no base is not seen (D599)",
     'r"\\(\\s*(?:%s|(?:%%\\w+)?\\s*,\\s*%s)" % (_R32, _R32)', 'r"\\(\\s*(?:%s)" % _R32'),
    ("an annotation's parentheses are read as an address (D599)",
     'if ADDR32_RE.search(text):', 'if ADDR32_RE.search(ops):'),
    ("a branch's symbol is read as an address (D618)", r'#.*|<[^>]*>', r'#.*'),
    # ⭐ D606: a system register as an operand, four ways it could be lost.
    ("a system register is asked after the prefixes, so a locked or a segment one keeps their bucket (D606)",
     '    if SYSREG_RE.search(text):      # ⭐ D606: before every register file, for the operand is in none of them\n        return SYSREG\n', ''),
    ("a segment override is read as a system register (D606)", r'd[br]\d+)\b(?!:)")', r'd[br]\d+)\b")'),
    ("a control register is not seen (D606)", r'[cdefgs]s|cr\d+|', r'[cdefgs]s|'),
    ("a system register is ruled in scope, so it is credited by mnemonic (D606)",
     '    SYSREG:                                   False,', '    SYSREG:                                   True,'),
    ("the 32-bit address size is ruled in scope, so it is credited by mnemonic (D599)",
     '    ADDR32:                                   False,', '    ADDR32:                                   True,'),
    ("the ISA bucket default is a silent \"other\"",
     'return GPR_EXT.get(base, "GPR/other (unclassified)")',
     'return GPR_EXT.get(base, "other")'),
    ("the %fs:/%gs: narrowing is widened back to all six segments",
     'SEGMENT_RE = re.compile(r"%(?:fs|gs):")',
     'SEGMENT_RE = re.compile(r"%(?:cs|ds|es|ss|fs|gs):")'),
    ("a run of int3 is counted as code again",
     "        if run >= 2:", "        if run >= 999999999:"),

    # ⭐⭐ D98'S OWN DEFECT AND ITS TWO FAILURE DIRECTIONS.  The repair widened
    # what counts as covered, and widening is the direction nobody audits: an
    # over-claim looks like a mistake, an under-claim looks like modesty
    # ([[feedback-under-claims-are-unpoliced]]).  So both directions are planted
    # here, and each must go RED.
    #
    # THE UNDER-CLAIM — this is D98 exactly: the mapping's vector half is a
    # second list that does not grow with the roster, so a batch that adds
    # `movdqa` moves the headline by +0.0%.  It went unseen for twenty-two
    # batches because a stale number is silent.
    ("the identity rule is removed — the mapping stops seeing the model (D98)",
     "    if model is not None and m in names_of(model):\n        return m\n    return None",
     "    return None"),
    ("the vector spelling no longer wins — `movq %xmm0,%rax` resolves as `mov`",
     "    if model is not None and ext in XMM_EXT and (m in names_of(model) or m in vex_of(model)):\n        return m",
     "    if False:\n        return m"),
    ("`movabsq` stops mapping to the `mov` P2 batch 3 landed",
     '    "movabsq":"mov", "movabs":"mov",', '    "movabsq":None, "movabs":None,'),

    # THE OVER-CLAIM — the direction the repair could newly fail in, one
    # register file at a time.  A model with no MMX, no AVX and no VEX
    # encoding must not be credited with them because the MNEMONIC matches.
    # ⭐ D402: MMX IS in scope now (the model has the file and its moves), so the over-claim to catch moved: an `%mm`
    # spelling credited to ANY name the model has, so that `paddw %mm0,%mm1` lands on the XMM `paddw` row.
    ("the MMX mapping credits every implemented name — `paddq %mm0,%mm1` counts as covered",
     "        if m not in mmx_of(model):\n            return None",
     "        if m not in names_of(model):\n            return None"),
    # ⭐⭐ D416: the count-form bucket maps by the rows' SHAPES. Three ways to lose that: map every MMX row (an immediate-only
    # row then claims its count forms), map nothing again (D406's None), or a no-pooling referee that does not read the shapes.
    ("the MMX count-form bucket maps every MMX row, not only rows with both count shapes (D416)",
     '        return m if m in getattr(model, "mmx_shift_count", ()) else None\n',
     '        return m if m in mmx_of(model) else None\n'),
    ("the MMX count-form bucket maps nothing again, as before D416",
     '        return m if m in getattr(model, "mmx_shift_count", ()) else None\n',
     '        return None\n'),
    ("the no-pooling referee does not read the MMX count shapes (D416)",
     "                 mmx_shift_count=mmx_shift_count_rows(cov))",
     ")"),
    ("AVX2 is admitted into scope — a `%ymm` operand counts as covered",
     '    "AVX2/AVX (ymm)":                         False,',
     '    "AVX2/AVX (ymm)":                         True,'),
    ("the VEX encoding is admitted into scope",
     '    "VEX-128 (v… xmm)":                       False,',
     '    "VEX-128 (v… xmm)":                       True,'),
    ("x87 is admitted into scope",
     '    "x87 (st)":                               False,',
     '    "x87 (st)":                               True,'),
    ("the LOCK refusal is quietly lifted, claiming forms that are #UD",
     '    "LOCK prefix (P2 addition 2)":            False,',
     '    "LOCK prefix (P2 addition 2)":            True,'),
    # ⛔ AND THE PARTITION'S OWN FAILURE MODE: a bucket nobody ruled on must
    # STOP the census.  A default there is invisible by construction, so it gets
    # a mutation in EACH direction rather than a comment — an allow-list would
    # over-claim it and a deny-list would under-claim it, and the arm has to
    # distinguish REFUSING from both.
    #
    # ⚠️ THESE TWO REPLACE A PAIR THAT DID NOT WORK, AND THE PROBE SAID SO.  The
    # first attempt mutated `return EXT_SCOPE[ext]` into `.get(ext, False)` —
    # unreachable, because the refusal above it has already fired, so the
    # mutation was INERT and the probe reported "THE ARM IS BLIND" about an arm
    # that was fine.  ⇒ 🔑 A MUTATION THAT CHANGES NO BEHAVIOUR ACCUSES THE ARM,
    # and the accusation reads exactly like a real finding
    # ([[feedback-probe-silence-has-two-causes]]).  The anchor is the REFUSAL
    # itself, which is the only line that can express either direction.
    ("an unruled ISA bucket falls to COVERED instead of refusing",
     """f"number for a model nobody described. Add it to EXT_SCOPE.")
        sys.exit(2)""",
     """f"number for a model nobody described. Add it to EXT_SCOPE.")
        return True"""),
    ("an unruled ISA bucket falls to NOT COVERED instead of refusing",
     """f"number for a model nobody described. Add it to EXT_SCOPE.")
        sys.exit(2)""",
     """f"number for a model nobody described. Add it to EXT_SCOPE.")
        return False"""),

    # ⭐ AND THE STAMP THAT COULD NOT SEE ANY OF THE ABOVE.  With the rules half
    # welded to the model half, every mutation on this list becomes invisible to
    # the gate that is supposed to notice the document has gone stale.
    ("the stamp hashes only the model again, as it did through D98",
     '    rh = hashlib.sha256("\\n".join(rows).encode()).hexdigest()[:16]',
     "    rh = h"),
    # ⛔ and the DUPLICATE the repair deleted: `ext_table` carried its own copy
    # of the covered test for twenty-two batches and agreed the whole time.
    ("`ext_table` grows a second copy of the covered/not-covered test",
     "        _r, covered, _cls = _decide(m, ext, model)",
     '        _r = to_roster(m, ext, model)\n'
     '        covered = (_r is not None and _kind == "plain" and _r in model)\n'
     # ⭐ D634: `ext_table` reads the class too (the labelled split), so the copy keeps it from `_decide`; what this
     # mutant duplicates is the COVERED test, and without the class it died of a NameError before any verdict.
     '        _cls = _decide(m, ext, model)[2]'),

    # ⚖️⚖️ D337 — COUNT MECHANISMS, NOT VOICES.  The silicon-refereed class must
    # never reach the differential headline, and each way it could is planted.
    ("`_decide` POOLS a silicon-refereed mnemonic into covered (the census from D335 to D337)",
     '    if r in silicon_of(model):\n        return r, False, "silicon"',
     '    if r in silicon_of(model):\n        return r, True, "silicon"'),
    ("the no-pooling check is switched off",
     "    ref = ref if isinstance(ref, Model) and not silicon_of(ref) else frozenset(ref)",
     "    return None"),
    ("the no-pooling reference is the model under test, so a pooled model referees itself",
     "    return Model(frozenset(names_of(model)) - _si - (_ms - _split) - bound_mnemonics(), lockable=lockable_mnemonics(),\n"
     "                 mmx=_mx, mmx_twins={mm_twin(m) for m in ((_mx & _si) - _ms) | _mo}, mmx_only=_mo, mmx_split=_split,\n"
     "                 mmx_shift_count=mmx_shift_count_rows(cov))",  # ⭐ D405, D407, D409, D411, D416, D449: re-anchored
     "    return frozenset(model)"),
    ("the silicon split is dropped — every implemented mnemonic reads as differential",
     "    built = Model(ms, sil, vex, s256, lockable, mmx_line(text), mmx_silicon=msil, mmx_only=mmx_only_rows(text),",  # ⭐ D407, D409, D410, D411, D485, D556: re-anchored
     "    built = Model(ms, (), vex, s256, lockable, mmx_line(text), mmx_silicon=msil, mmx_only=mmx_only_rows(text),"),
    # ⭐ D407 (paper's LOW 1 on #214): the no-pooling reference forgets the processor-refereed MMX section.
    ("the no-pooling reference credits the processor-refereed MMX forms (D407)",
     "    return Model(frozenset(names_of(model)) - _si - (_ms - _split) - bound_mnemonics(), lockable=lockable_mnemonics(),",  # ⭐ D411, D449: re-anchored
     "    return Model(frozenset(names_of(model)) - _si - bound_mnemonics(), lockable=lockable_mnemonics(),"),
    # ⭐ D407: a processor-refereed MMX form made a D405 twin — the twin set ignores `mmx_silicon`.
    ("a processor-refereed MMX form is made a differential twin (D407)",
     "        twins = (frozenset(mm_twin(m) for m in ((frozenset(mmx) & sil) - msil_all) | mo) if mmx_twins is None",  # D409, D411: re-anchored
     "        twins = (frozenset(mm_twin(m) for m in (frozenset(mmx) & sil) | mo) if mmx_twins is None"),
    # ⭐ D409 (A): an MMX-only mnemonic keeps its BARE name in the differential set, so its XMM form reads as covered.
    ("an MMX-only mnemonic keeps its bare name, crediting its XMM form (D409)",
     "        self = super().__new__(cls, (frozenset(names) - sil - mo - bnd - sevx) | twins)",  # ⭐ D449, D483: re-anchored
     "        self = super().__new__(cls, (frozenset(names) - sil - bnd - sevx) | twins)"),
    # ⭐ D449: the T-bound class, four ways. Each must red the selftest: the class dropped from `_decide`; the class pooled
    # into covered; the rows left in the differential set; the no-pooling reference not taught them (red-backwards measured:
    # the census code before D449 credited legacy rcpps/rcpss/rsqrtps, 78 instructions, as covered, and so did its referee).
    ("the T-bound class is dropped from `_decide`, so a T-bound row is filed by the old rules (D449)",
     '    if ext in BOUND_EXT and r in bound_of(model):\n        return r, False, "bound"',
     '    if False:\n        return r, False, "bound"'),
    ("the T-bound class is pooled into covered (D449)",
     '    if ext in BOUND_EXT and r in bound_of(model):\n        return r, False, "bound"',
     '    if ext in BOUND_EXT and r in bound_of(model):\n        return r, True, "bound"'),
    ("the T-bound rows stay in the differential set (D449)",
     "        self = super().__new__(cls, (frozenset(names) - sil - mo - bnd - sevx) | twins)",  # ⭐ D483: re-anchored
     "        self = super().__new__(cls, (frozenset(names) - sil - mo - sevx) | twins)"),
    ("the no-pooling reference is not taught the T-bound rows, so it credits them (D449)",
     "    return Model(frozenset(names_of(model)) - _si - (_ms - _split) - bound_mnemonics(), lockable=lockable_mnemonics(),",
     "    return Model(frozenset(names_of(model)) - _si - (_ms - _split), lockable=lockable_mnemonics(),"),
    # ⭐ Z1-2 (D483) and Z1-4 (D485): the AVX-512 credits, which reached this probe with NO arm (D485 §10: the probe lost
    # three anchors at D483 and D485 and read FAIL on CI from 838dc43 on; nobody read the build job, its red sat behind
    # the expected kernel-delta reds). Each breaks one rule the EVEX line rests on.
    ("the EVEX siliconTable rows stay in the differential set (D483)",
     "        self = super().__new__(cls, (frozenset(names) - sil - mo - bnd - sevx) | twins)",
     "        self = super().__new__(cls, (frozenset(names) - sil - mo - bnd) | twins)"),
    ("the EVEX siliconTable rows stay in the silicon set as well (D483)",
     "        sil = sil - sevx\n",
     ""),
    ("an EVEX siliconTable row is pooled into covered (D483)",
     '        if ext == AVX512_REG and r in silicon_evex_of(model):\n            return r, False, "silicon-evex"',
     '        if ext == AVX512_REG and r in silicon_evex_of(model):\n            return r, True, "silicon-evex"'),
    # ⭐ Z3-C4 (D522 §14): D522 added a SECOND `return evex_name(r), False, "silicon-evex"` (its evex128Table rule) and
    # widened the report set, so the next three D485 anchors read 2, 2 and 0 hits and this probe read FAIL on CI (run
    # 48497909420, z3-c11b): D485 §10's defect a second time. Each `_decide` anchor now carries its own `if` line, so a
    # third sibling rule cannot make it ambiguous, and the D522 class has its own three arms below.
    ("an evexLaneTable row is pooled into covered (D485)",
     '        if ext == AVX512_REG and r in evex_lane_of(model):\n            return evex_name(r), False, "silicon-evex"',
     '        if ext == AVX512_REG and r in evex_lane_of(model):\n            return evex_name(r), True, "silicon-evex"'),
    ("an evexLaneTable row is credited under its BARE name, onto its VEX credit's key (D485)",
     '        if ext == AVX512_REG and r in evex_lane_of(model):\n            return evex_name(r), False, "silicon-evex"',
     '        if ext == AVX512_REG and r in evex_lane_of(model):\n            return r, False, "silicon-evex"'),
    ("an evexLaneTable row's own map rule at the register-file bucket is dropped (D485)",
     "    if model is not None and ext == AVX512_REG and m in evex_lane_of(model):\n        return m\n",
     ""),
    ("the EVEX line's report set drops the `evex:<m>` names (D485; since D576 the derivation skips every `evex:` key)",
     '                     if cls == "silicon-evex")\n',
     '                     if cls == "silicon-evex" and not r.startswith(EVEX_LANE))\n'),
    ("an evex128Table row is pooled into covered (D522)",
     '        if ext == AVX512_REG and r in evex128_of(model):\n            return evex_name(r), False, "silicon-evex"',
     '        if ext == AVX512_REG and r in evex128_of(model):\n            return evex_name(r), True, "silicon-evex"'),
    ("an evex128Table row is credited under its BARE name, onto its silicon credit's key (D522)",
     '        if ext == AVX512_REG and r in evex128_of(model):\n            return evex_name(r), False, "silicon-evex"',
     '        if ext == AVX512_REG and r in evex128_of(model):\n            return r, False, "silicon-evex"'),
    ("the EVEX line's report set drops the evex128Table rows' `evex:<m>` names only (D522; since D576 in the derivation)",
     '                     if cls == "silicon-evex")\n',
     '                     if cls == "silicon-evex" and roster_mnemonic(r) not in evex128_of(model))\n'),
    # ⭐ Z4-B (D556 §6): the broadcast bucket and its credit, six ways: the split dropped; the mask tested after the
    # broadcast (a masked broadcast credited); the credit pooled into covered; the credit taken under the bare name without
    # asking the register-file decision; the table's own map rule dropped; the load refusal that asks `_decide` emptied.
    ("an unmasked broadcast is not split out of the opmask/broadcast/rounding bucket (D556)",
     '    if "{1to" in ops:\n        return AVX512_BCST\n',
     ""),
    ("the broadcast is tested before the mask, so a masked broadcast joins the unmasked bucket (D556)",  # ⭐ D557: re-anchored
     '    if "%k" in ops:\n        return AVX512_FEAT\n',
     '    if "{1to" in ops:\n        return AVX512_BCST\n    if "%k" in ops:\n        return AVX512_FEAT\n'),
    # ⭐ Z4-R (D557 §7): the rounding bucket and its credit, two ways: the split dropped; the credit dropped from `_decide`.
    # A third, the table's own map rule dropped, read BLIND: the rule was dead code (all 20 rows map by identity) and is
    # removed, as D345's was.
    ("an unmasked embedded rounding is not split out of the opmask/broadcast/rounding bucket (D557)",
     "    if _AVX512_ER.search(ops):\n        return AVX512_RND\n",
     ""),
    ("an evexRndTable row is not credited in the rounding bucket (D557)",
     "(ext == AVX512_BCST and r in evex_bcst_of(model)) or (ext == AVX512_RND and r in evex_rnd_of(model)) \\\n",
     "(ext == AVX512_BCST and r in evex_bcst_of(model)) \\\n"),
    # ⭐ Z2-8 (D584): the `{sae}` bucket and its credit, three ways: the split dropped; the credit dropped from `_decide`; the
    # refusal's halting-immediate clause emptied (a string compare would be credited for uses the model halts on).
    ("an unmasked {sae} is not split out of the opmask/broadcast/rounding bucket (D584)",
     '    if "sae}" in ops:\n        return AVX512_SAE\n',
     '    if "sae}" in ops:\n        return AVX512_FEAT\n'),
    ("an evexSaeTable row is not credited in the {sae} bucket (D584)",
     "                or (ext == AVX512_SAE and r in evex_sae_of(model)):",
     "                or False:"),
    # ⭐ Z2-12 (D589): the masked modifiers, seven ways: the split dropped; each modifier read as another; the destination test dropped (a
    # write-masked broadcast compare would be credited); the comment read as operands; the decision not routed to the unmasked bucket; and
    # routed to the register file's (a form credited there and in no modifier table would gain its masked modifier).
    ("the masked-modifier split is dropped (D589)",
     "    _mod = avx512_masked_mod(ops)\n    if _mod is not None:\n        return _mod\n",
     ""),
    ("a masked {er} is read as a masked {sae} (D589)",
     "    return (AVX512_RNDK if _AVX512_ER.search(body) else AVX512_SAEK if",
     "    return (AVX512_SAEK if"),
    ("a masked broadcast is left in FEAT (D589)",
     'AVX512_SAEK if "sae}" in body else AVX512_BCSTK if "{1to" in body else None)',
     'AVX512_SAEK if "sae}" in body else None)'),
    ("a masked modifier into a MASK is taken for one into a vector (D589)",
     "    if not _AVX512_KMASK.search(body) or _AVX512_VREG.fullmatch(re.sub(r\"\\{[^}]*\\}\", \"\", body.rsplit(\",\", 1)[-1]).strip()) is None:\n        return None\n    return (AVX512_RNDK",
     "    if not _AVX512_KMASK.search(body):\n        return None\n    return (AVX512_RNDK"),
    ("a masked modifier is not decided as its unmasked spelling (D589)",
     "    if ext in AVX512_MODK:\n        return _decide(m, AVX512_MODK[ext], model)\n",
     ""),
    ("a masked modifier is decided as the register-file form (D589)",
     "        return _decide(m, AVX512_MODK[ext], model)\n",
     "        return _decide(m, AVX512_REG, model)\n"),
    ("the stamp's probes carry no masked modifier (D589)",
     '                     "{rn-sae}, %zmm1, %zmm2, %zmm3 {%k1}", "{sae}, %zmm1, %zmm2 {%k1}", "(%rbx){1to16}, %zmm2, %zmm3 {%k1}",\n',
     ""),
    # ⭐ Z2-13 (D592, D593): a broadcast into a mask, eight ways: the split dropped; its destination test and its comment clause dropped; the row not credited;
    # credited at every width; a blend not credited with a broadcast; a byte blend credited with one; the stamp's probe gone; and the compressions unfiled.
    ("the broadcast-into-a-mask split is dropped (D592)",
     "    if avx512_kresult_bcst(ops, mn):\n        return AVX512_KRESB\n",
     ""),
    ("the broadcast-into-a-mask bucket takes any destination (D592)",
     '    return (not mn.startswith("k") and "{1to" in body\n            and _AVX512_KDST.fullmatch(',
     '    return (not mn.startswith("k") and "{1to" in body\n            or _AVX512_KDST.fullmatch('),
    ("the broadcast-into-a-mask bucket reads objdump's comment as operands (D592)",
     '    body = ops.split("#", 1)[0]\n    return (not mn.startswith("k")',
     '    body = ops\n    return (not mn.startswith("k")'),
    ("a kcmpTable row is not credited with a broadcast (D592)",
     "        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n",
     "        if ext == AVX512_KRES and r in kcmp_of(model):\n"),
    ("a kcmpTable row of any width is credited with a broadcast (D592)",
     "        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n",
     "        if ext in (AVX512_KRES, AVX512_KRESB) and r in kcmp_of(model):\n"),
    ("a blend is not credited with a broadcast (D592)",
     " and (ext == ksel_bucket(m) or (ext == AVX512_BCST and takes_bcst(m))):\n",
     " and ext == ksel_bucket(m):\n"),
    ("a blend of any width is credited with a broadcast (D592)",
     " and (ext == ksel_bucket(m) or (ext == AVX512_BCST and takes_bcst(m))):\n",
     " and (ext == ksel_bucket(m) or ext == AVX512_BCST):\n"),
    ("a class test is taken for a compare with a broadcast (D592)",
     '    return re.fullmatch(r"vpcmp\\w+[dq]|',
     '    return re.fullmatch(r"vfpclassp[sd]|vpcmp\\w+[dq]|'),
    ("the stamp's probes carry no broadcast into a mask (D592)",
     ',\n                     # ⭐ Z2-13 (D592): a broadcast into a mask, for the broadcast result bucket\'s predicate\n                     "(%rbx){1to16}, %zmm1, %k1",\n',
     ",\n"),
    ("the masked FP arithmetic's population is not read (D594)",
     '    return pop_literal(EVEX_MASK_POP, "D571", path) | pop_literal(EVEX_FPMASK_POP, "D594", path) | pop_literal(EVEX_MAXMASK_POP, "D595", path)\n',
     '    return pop_literal(EVEX_MASK_POP, "D571", path) | pop_literal(EVEX_MAXMASK_POP, "D595", path)\n'),
    ("the masked integer population is not read (D594)",
     '    return pop_literal(EVEX_MASK_POP, "D571", path) | pop_literal(EVEX_FPMASK_POP, "D594", path) | pop_literal(EVEX_MAXMASK_POP, "D595", path)\n',
     '    return pop_literal(EVEX_FPMASK_POP, "D594", path) | pop_literal(EVEX_MAXMASK_POP, "D595", path)\n'),
    ("the later integer's masked population is not read (D595)",
     '    return pop_literal(EVEX_MASK_POP, "D571", path) | pop_literal(EVEX_FPMASK_POP, "D594", path) | pop_literal(EVEX_MAXMASK_POP, "D595", path)\n',
     '    return pop_literal(EVEX_MASK_POP, "D571", path) | pop_literal(EVEX_FPMASK_POP, "D594", path)\n'),
    ("a compression has no bucket (D593)",
     '    return AVX512_MASK if "blendm" in m or "compress" in m else',
     '    return AVX512_MASK if "blendm" in m else'),
    ("model load does not read evexMinMaxTable (D586)",
     '    for name, d in (("evexLaneTable", "D485"), ("evexMinMaxTable", "D586")):\n',
     '    for name, d in (("evexLaneTable", "D485"),):\n'),
    ("a row that halts at some immediate is accepted in evexSaeTable (D584)",
     "    halting = sorted(set(sae) & set(HALT_GUARDS))\n",
     "    halting = []\n"),
    # ⭐ Z2-1 (D567 §7): the opmask bucket and the kmov credit, six ways: the split dropped; the table's map rule dropped (NOT
    # dead code here: no kmov is in `names_of`); the credit dropped from `_decide`; the credit pooled into covered; the EVEX
    # line not counting it; and `kmov_refusal`'s clash clause emptied.
    ("an opmask register instruction is not split out of the opmask/broadcast/rounding bucket (D567)",
     '    if mn.startswith("k") and _AVX512_K.search(ops):\n        return AVX512_KREG\n',
     ""),
    ("a kmovTable row does not map to itself in the opmask bucket (D567)",
     "    if model is not None and ext == AVX512_KREG and m in kmov_of(model):\n        return m\n",
     ""),
    ("a kmovTable row is not credited in the opmask bucket (D567)",
     '        if ext == AVX512_KREG and r in kmov_of(model):\n            return r, False, "silicon-evex"\n',
     ""),
    ("a kmovTable row's credit is pooled into covered (D567)",
     '        if ext == AVX512_KREG and r in kmov_of(model):\n            return r, False, "silicon-evex"\n',
     '        if ext == AVX512_KREG and r in kmov_of(model):\n            return r, True, "silicon-evex"\n'),
    # ⭐ Row 282 (D576): the EVEX line's keys are derived (`evex_line_keys`), so the three "does not count" mutants that dropped a
    # term from the listed keys now drop the term's bucket from the derivation, and a fourth puts the D574 list back.
    ("the EVEX line does not count the kmovTable rows (D567; since D576 the derivation skips the opmask bucket)",
     '                     if cls == "silicon-evex")\n',
     '                     if cls == "silicon-evex" and ext != AVX512_KREG)\n'),
    ("kmov_refusal never sees a row the model credits elsewhere (D567)",
     "    clash = sorted(kmov & elsewhere)\n",
     "    clash = []\n"),
    # ⭐ Z2-3a (D571 §10): the masked bucket and its credit, eleven ways: the split dropped; its four predicate clauses each
    # weakened (a masked broadcast, a masked rounding or `{sae}`, the comment read as operands, no destination test); the
    # bucket's map rule dropped (NOT dead code: its lane members are not in `names_of`); the credit dropped from `_decide`;
    # pooled into covered; taken under the bare name without asking the register-file decision; and `evex_mask_refusal`'s
    # two clauses emptied.
    ("a masked register-destination form is not split out of the opmask/broadcast/rounding bucket (D571)",
     "    if avx512_masked_reg(ops):\n        return AVX512_MASK\n",
     ""),
    ("the masked bucket keeps a masked broadcast (D571)",
     ' or "{1to" in body or "sae}" in body:\n',
     ' or "sae}" in body:\n'),
    ("the masked bucket keeps a masked rounding or {sae} (D571)",
     ' or "{1to" in body or "sae}" in body:\n',
     ' or "{1to" in body:\n'),
    ("the masked bucket reads objdump's comment as operands (D571)",
     '    body = ops.split("#", 1)[0]\n    if not _AVX512_KMASK.search(body) or "{1to" in body',
     '    body = ops\n    if not _AVX512_KMASK.search(body) or "{1to" in body'),
    ("the masked-modifier split reads objdump's comment as operands (D589)",
     '    body = ops.split("#", 1)[0]\n    if not _AVX512_KMASK.search(body) or _AVX512_VREG',
     '    body = ops\n    if not _AVX512_KMASK.search(body) or _AVX512_VREG'),
    ("the masked bucket takes a masked store (no destination test) (D571)",
     '    return body is not None and _AVX512_VREG.fullmatch(\n'
     '        re.sub(r"\\{[^}]*\\}", "", body.rsplit(",", 1)[-1]).strip()) is not None\n',
     "    return body is not None\n"),
    ("a set BW-W row does not map to itself in the masked bucket (D571)",
     "    if model is not None and ext == AVX512_MASK and m in evex_mask_of(model):\n        return m\n",
     ""),
    ("a set BW-W row is not credited in the masked bucket (D571)",
     "        if (ext == AVX512_MASK and r in evex_mask_of(model)) or (ext == AVX512_MSTORE",  # D579: one test, two buckets
     "        if (ext == AVX512_MSTORE"),
    ("a set BW-W row's masked credit is pooled into covered (D571)",
     "                return _rm, False, _km\n",
     "                return _rm, True, _km\n"),
    ("a set BW-W row's masked credit is taken under its bare name, never asking the register-file decision (D571)",
     "            _rm, _cm, _km = _decide(m, AVX512_REG, model)\n",
     '            _rm, _cm, _km = r, False, "silicon-evex"\n'),
    # ⭐ Z2-3b (D579 §6): the masked-store bucket and its credit, six ways: the split dropped; its destination test dropped (its
    # other clauses are `avx512_masked_body`'s, which D571's mutants above weaken for both buckets); the map rule dropped
    # (its lane members are not in `names_of`); the credit dropped; model load no longer asking the refusal of this
    # population; and the stamp's probe for the bucket removed.
    ("a masked store is not split out of the opmask/broadcast/rounding bucket (D579)",
     "    if avx512_masked_mem(ops):\n        return AVX512_MSTORE\n",
     ""),
    ("the masked-store bucket takes any masked form (no destination test) (D579)",
     '    return body is not None and re.sub(r"\\{[^}]*\\}", "", body).rstrip().endswith(")")\n',
     "    return body is not None\n"),
    ("a set CA row does not map to itself in the masked-store bucket (D579)",
     "    if model is not None and ext == AVX512_MSTORE and m in evex_mstore_of(model):\n        return m\n",
     ""),
    ("a set CA row is not credited in the masked-store bucket (D579)",
     " or (ext == AVX512_MSTORE and r in evex_mstore_of(model)) \\\n",
     " \\\n"),
    # ⭐ Row 288 (D580 §3): the credit at registers 0-15, five ways: the credit dropped; the map rule dropped (its lane members
    # are not in `names_of`); the reader's bucket test dropped, so a high or a masked function counts; the register-file
    # filter dropped, so a T-bound row is a member; and the population not read at model load.
    ("a form at registers 0-15 is not credited (D580)",
     "                or (ext == AVX512_NONEW and r in evex_low_of(model)):\n",
     "                or False:\n"),
    ("a mnemonic credited at registers 0-15 does not map to itself there (D580)",
     "    if model is not None and ext == AVX512_NONEW and m in evex_low_of(model):\n        return m\n",
     ""),
    ("the low-register reader takes any EVEX function (D580)",
     "            if m and avx512_bucket(m.group(2), m.group(1)) == AVX512_NONEW:\n",
     "            if m:\n"),
    ("the low-register credit keeps a row that is not on the EVEX line (D580)",
     '    return frozenset(m for m in functions if _decide(m, AVX512_REG, model)[2] == "silicon-evex")\n',
     "    return frozenset(functions)\n"),
    ("model load does not read the low-register population (D580)",
     "    built.evex_low = evex_low_credit(built, evex_low_functions())\n",
     ""),
    ("model load does not ask the refusal of set CA's population (D579)",
     "    _why = evex_mask_refusal(evex_mstore_of(built), built)\n",
     "    _why = None\n"),
    ("no stamp probe reaches the masked-store bucket (D579)",
     ',\n                     # ⭐ Z2-3b (D579 §6): a write-masked memory destination, for the masked-store bucket\'s predicate\n'
     '                     "%zmm1, (%rbx) {%k1}",\n',
     ",\n"),
    ("evex_mask_refusal accepts a k mnemonic (D571)",
     '    notv = sorted(m for m in mask if m.startswith("k"))\n',
     "    notv = []\n"),
    ("evex_mask_refusal accepts a row with no unmasked EVEX credit (D571)",
     '    off = {m: c for m, c in off.items() if c != "silicon-evex"}\n',
     "    off = {}\n"),
    # ⭐ Z2-4a (D573 §10): the result bucket and its credit, fifteen ways: the split dropped; its three predicate clauses each
    # weakened (a broadcast kept, a `{sae}` kept until D585, the comment read as operands) and its destination test dropped; the
    # bucket's map rule dropped (NOT dead code: most rows are in no other table); the credit dropped, pooled into covered,
    # taken under the bare name; the EVEX line not counting it; `kcmp_refusal`'s three clauses emptied; and the stamp's two
    # new inputs (the table in the domain, the k-destination probe) removed, which only the stamp can see.
    ("a result into a mask is not split out of the opmask/broadcast/rounding bucket (D573)",
     "    if avx512_kresult(ops, mn):\n        return AVX512_KRES\n",
     ""),
    ("the result bucket keeps a broadcast compare (D573)",
     '    if "{1to" in body or (mn.startswith("vcmp") and _AVX512_KMASK.search(body)):\n        return False\n',
     '    if mn.startswith("vcmp") and _AVX512_KMASK.search(body):\n        return False\n'),
    # ⭐ Z2-9 (D585): the predicate's `{sae}` clause went (a `{sae}` compare is credited) and an FP compare's write mask came (the
    # model halts on one): the clause back, the new one gone, the new one read for every mnemonic, and the table unread.
    ("a {sae} compare is dropped from the result bucket again (D585; its D573 mutant was the reverse)",
     '    if "{1to" in body or (mn.startswith("vcmp") and _AVX512_KMASK.search(body)):\n        return False\n',
     '    if "{1to" in body or "sae}" in body or (mn.startswith("vcmp") and _AVX512_KMASK.search(body)):\n        return False\n'),
    ("the result bucket keeps a write-masked FP compare, which the model halts on (D585)",
     '    if "{1to" in body or (mn.startswith("vcmp") and _AVX512_KMASK.search(body)):\n        return False\n',
     '    if "{1to" in body:\n        return False\n'),
    ("a write mask drops every compare, not only an FP one, from the result bucket (D585)",
     '    if "{1to" in body or (mn.startswith("vcmp") and _AVX512_KMASK.search(body)):\n        return False\n',
     '    if "{1to" in body or _AVX512_KMASK.search(body):\n        return False\n'),
    ("model load does not read kfcmpTable (D585)",
     '    return (evex_attr_mnemonics("kcmpTable", "D573") | evex_attr_mnemonics("kfcmpTable", "D585")\n',
     '    return (evex_attr_mnemonics("kcmpTable", "D573")\n'),
    ("model load does not read kbitTable (D588)",
     '            | evex_attr_mnemonics("kbitTable", "D588"))\n',
     '            )\n'),
    ("the result bucket reads objdump's comment as operands (D573)",
     '    body = ops.split("#", 1)[0]\n    if "{1to" in body or (mn.startswith("vcmp")',
     '    body = ops\n    if "{1to" in body or (mn.startswith("vcmp")'),
    ("the result bucket takes any destination (no k test) (D573)",
     '    return _AVX512_KDST.fullmatch(re.sub(r"\\{[^}]*\\}", "", body.rsplit(",", 1)[-1]).strip()) is not None\n',
     "    return True\n"),
    ("a kcmpTable row does not map to itself in the result bucket (D573)",
     "    if model is not None and (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(m))) and m in kcmp_of(model):\n        return m\n",
     ""),
    ("a kcmpTable row is not credited in the result bucket (D573)",
     '        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n            return evex_name(r), False, "silicon-evex"\n',
     ""),
    ("a kcmpTable row's credit is pooled into covered (D573)",
     '        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n            return evex_name(r), False, "silicon-evex"\n',
     '        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n            return evex_name(r), True, "silicon-evex"\n'),
    ("a kcmpTable row is credited under its bare name (D573)",
     '        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n            return evex_name(r), False, "silicon-evex"\n',
     '        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):\n            return r, False, "silicon-evex"\n'),
    ("the EVEX line does not count the kcmpTable rows (D573; since D576 the derivation skips the result bucket)",
     '                     if cls == "silicon-evex")\n',
     '                     if cls == "silicon-evex" and ext != AVX512_KRES)\n'),
    ("kcmp_refusal never compares the table with its COVERAGE.md line (D573)",
     "    if md != kcmp:\n",
     "    if False:\n"),
    ("kcmp_refusal accepts a k mnemonic (D573)",
     '    isk = sorted(m for m in kcmp if m.startswith("k"))\n',
     "    isk = []\n"),
    ("kcmp_refusal accepts a row another EVEX credit keys (D573)",
     "    clash = sorted(kcmp & evex_keyed_elsewhere(model, \"kcmp\"))\n",  # D577: the listed tables became a derivation
     "    clash = []\n"),
    # ⭐ Row 280 (D575): D573's and D574's per-table domain lines became one introspected loop (`credit_sets`), so their two
    # mutants are one here (it drops the loop: the kcmp, ksel and D575 arms each red) and one that skips a single set.
    ("the rules stamp's domain drops the Model's credit sets (D575; was D573's kcmpTable line and D574's kselTable line)",
     "    for v in credit_sets(model).values():\n        d |= v\n",
     ""),
    ("credit_sets skips one Model set, the kmovTable rows, so a kmov rule moves no stamp again (D575)",
     "            if isinstance(v, frozenset)} if hasattr(model, \"__dict__\") else {}",
     "            if isinstance(v, frozenset) and k != \"kmov\"} if hasattr(model, \"__dict__\") else {}"),
    ("the rules stamp's bucket probe drops the k destination (D573)",
     '"%zmm1, %zmm2, %k1", "%zmm1, %zmm2, %zmm3 {%k1}",',
     '"%zmm1, %zmm2, %zmm3 {%k1}",'),  # D574: the tuple gained a probe after these two
    # ⭐ Z2-5a (D574 §8): the mask-into-a-vector bucket and the select credit, every way it can fail: the split dropped; its three
    # predicate clauses each weakened (a broadcast kept, a `{sae}` kept), the comment read as operands,
    # its source test and its destination test each dropped; the map rule dropped; the credit dropped, read in only one of
    # its two buckets (each way), pooled into covered, taken under the bare name; the EVEX line not counting it;
    # `ksel_refusal`'s three clauses emptied; and the stamp's two new inputs removed, which only the stamp can see.
    ("a mask into a vector is not split out of the opmask/broadcast/rounding bucket (D574)",
     "    if avx512_ksource(ops, mn):\n        return AVX512_KSRC\n",
     ""),
    ("the mask-into-a-vector bucket keeps a broadcast (D574)",
     '    if "{1to" in body or "sae}" in body:\n        return False\n    return (_AVX512_KDST',
     '    if "sae}" in body:\n        return False\n    return (_AVX512_KDST'),
    ("the mask-into-a-vector bucket keeps a {sae} (D574)",
     '    if "{1to" in body or "sae}" in body:\n        return False\n    return (_AVX512_KDST',
     '    if "{1to" in body:\n        return False\n    return (_AVX512_KDST'),
    ("the mask-into-a-vector bucket reads objdump's comment as operands (D574)",
     '    body = ops.split("#", 1)[0]\n    if "{1to" in body or "sae}" in body:\n        return False\n    return (_AVX512_KDST',
     '    body = ops\n    if "{1to" in body or "sae}" in body:\n        return False\n    return (_AVX512_KDST'),
    ("the mask-into-a-vector bucket takes any source (no k test) (D574)",
     '    return (_AVX512_KDST.fullmatch(body.split(",", 1)[0].strip()) is not None\n            and ',
     '    return (True\n            and '),
    ("the mask-into-a-vector bucket takes any destination (no vector test) (D574)",
     '            and _AVX512_VREG.fullmatch(re.sub(r"\\{[^}]*\\}", "", body.rsplit(",", 1)[-1]).strip()) is not None)\n',
     '            and True)\n'),
    ("a kselTable row does not map to itself in its bucket (D574)",
     "    if model is not None and m in ksel_of(model) and (ext == ksel_bucket(m) or (ext == AVX512_BCST and takes_bcst(m))):\n        return m\n",
     ""),
    ("a kselTable row is not credited (D574)",
     '        if r in ksel_of(model):\n            return evex_name(r), False, "silicon-evex"\n',
     ""),
    ("a kselTable row maps in either of its two buckets (an F7 form under a write mask credited) (D574)",
     '    if model is not None and m in ksel_of(model) and (ext == ksel_bucket(m) or (ext == AVX512_BCST and takes_bcst(m))):\n        return m\n',
     '    if model is not None and m in ksel_of(model) and (ext in (AVX512_MASK, AVX512_KSRC) or (ext == AVX512_BCST and takes_bcst(m))):\n        return m\n'),
    ("the select credit's buckets swapped (D574)",
     '    return AVX512_MASK if "blendm" in m or "compress" in m else AVX512_KSRC if m.startswith(("vpmovm2", "vpbroadcastm")) else None\n',
     '    return AVX512_KSRC if "blendm" in m or "compress" in m else AVX512_MASK if m.startswith(("vpmovm2", "vpbroadcastm")) else None\n'),
    ("a kselTable row's credit is pooled into covered (D574)",
     '        if r in ksel_of(model):\n            return evex_name(r), False, "silicon-evex"\n',
     '        if r in ksel_of(model):\n            return evex_name(r), True, "silicon-evex"\n'),
    ("a kselTable row is credited under its bare name (D574)",
     '        if r in ksel_of(model):\n            return evex_name(r), False, "silicon-evex"\n',
     '        if r in ksel_of(model):\n            return r, False, "silicon-evex"\n'),
    ("the EVEX line does not count the kselTable rows (D574; since D576 the derivation skips the mask-into-a-vector bucket)",
     '                     if cls == "silicon-evex")\n',
     '                     if cls == "silicon-evex" and ext != AVX512_KSRC)\n'),
    # ⭐ Rows 283 and 284 (D577): the refusals' clash sets listed again (kcmp's and kmov's: a planted later table is then not
    # refused); the derivation keeping the table's own keys (the shipped table refuses itself, so the census refuses at
    # load); and an arm that prints a failure and names nothing, which PASSED until the arms were counted where they print.
    ("kcmp_refusal's clash set is a list of tables again (D577)",
     "    clash = sorted(kcmp & evex_keyed_elsewhere(model, \"kcmp\"))\n",
     "    clash = sorted(kcmp & (silicon_evex_of(model) | evex_lane_of(model) | evex128_of(model)))\n"),
    ("kmov_refusal's clash set is a list of tables again (D577)",
     "    elsewhere = frozenset(names_of(model)).union(*(v for k, v in credit_sets(model).items() if k != \"kmov\"))\n",
     "    elsewhere = (frozenset(names_of(model)) | silicon_of(model) | vex_of(model) | bound_of(model)\n"
     "                 | silicon_evex_of(model) | evex_lane_of(model) | evex128_of(model))\n"),
    ("evex_keyed_elsewhere keeps the table's own keys (D577)",
     "        setattr(m, attr, frozenset())\n",
     "        pass\n"),
    ("an arm prints a failure and names nothing (D577)",
     '    bad += [] if ok else ["stamp-ksrc-probe"]\n',
     '    bad += [] if ok else ["stamp-ksrc-probe"]\n    print("  ⛔ a planted failure that names nothing")\n'),
    ("the EVEX line's keys are a list of tables again, D574's (D576)",
     "    evx_set = evex_line_keys(model)\n",
     "    evx_set = (silicon_evex_of(model) | frozenset(evex_name(m) for m in evex_lane_of(model) | evex128_of(model))\n"
     "               | kmov_of(model) | frozenset(evex_name(m) for m in kcmp_of(model) | ksel_of(model)))\n"),
    ("the EVEX line's keys take every credited class, the T-bound rows' `bound` too (D576)",
     '                     if cls == "silicon-evex")\n',
     '                     if cls != "outscope")\n'),
    # ⭐ Z2-7 (D581 §6): the gather and scatter credit, every way it can fail: the map rule dropped; the credit dropped, read in
    # any bucket, pooled into covered, taken under the bare name; the two buckets swapped; model load not reading the
    # table; and `vsib_refusal`'s three clauses emptied.
    ("a vsibTable row does not map to itself in its bucket (D581)",
     "    if model is not None and m in vsib_of(model) and ext == vsib_bucket(m):\n        return m\n",
     ""),
    ("a vsibTable row is not credited (D581)",
     '        if r in vsib_of(model) and ext == vsib_bucket(r):\n            return evex_name(r), False, "silicon-evex"\n',
     ""),
    ("a vsibTable row is credited in any AVX-512 bucket its name maps in (D581)",
     "        if r in vsib_of(model) and ext == vsib_bucket(r):\n",
     "        if r in vsib_of(model):\n"),
    ("a vsibTable row's credit is pooled into covered (D581)",
     '        if r in vsib_of(model) and ext == vsib_bucket(r):\n            return evex_name(r), False, "silicon-evex"\n',
     '        if r in vsib_of(model) and ext == vsib_bucket(r):\n            return evex_name(r), True, "silicon-evex"\n'),
    ("a vsibTable row is credited under its bare name (D581)",
     '        if r in vsib_of(model) and ext == vsib_bucket(r):\n            return evex_name(r), False, "silicon-evex"\n',
     '        if r in vsib_of(model) and ext == vsib_bucket(r):\n            return r, False, "silicon-evex"\n'),
    ("the gather and scatter buckets swapped (D581)",
     '{"gather": AVX512_MASK, "scatter": AVX512_MSTORE}',
     '{"gather": AVX512_MSTORE, "scatter": AVX512_MASK}'),
    ("model load does not read vsibTable (D581)",
     "evex_mstore=evex_mstore_mnemonics(), vsib=vsb, evex_sae=esa)",        # re-anchored at D584
     "evex_mstore=evex_mstore_mnemonics(), evex_sae=esa)"),
    ("model load does not read evexSaeTable (D584)",
     "evex_mstore=evex_mstore_mnemonics(), vsib=vsb, evex_sae=esa)",
     "evex_mstore=evex_mstore_mnemonics(), vsib=vsb)"),
    ("vsib_refusal never compares the table with its COVERAGE.md line (D581)",
     "    if md != vsib:\n",
     "    if False:\n"),
    ("vsib_refusal accepts a row that is neither a gather nor a scatter (D581)",
     "    other = sorted(m for m in vsib if vsib_bucket(m) is None)\n",
     "    other = []\n"),
    ("vsib_refusal accepts a row another EVEX credit keys (D581)",
     '    clash = sorted(vsib & evex_keyed_elsewhere(model, "vsib"))\n',
     "    clash = []\n"),
    # ⭐ Row 292 (D582): the residue section, five ways: each identity dropped, each class misread, `--check` not comparing.
    ("the residue's classes are not held to the bucket tables (D582)",
     "    if sum(by.values()) != want:\n",
     "    if False:\n"),
    ("the residue is not held to the published EVEX lines (D582)",
     '    elif by["silicon-evex"] != line:\n',
     "    elif False:\n"),
    ("the residue lists a T-bound instance as uncredited (D582)",
     '                    if k not in ("silicon-evex", "bound"):\n',
     '                    if k not in ("silicon-evex",):\n'),
    ("the residue reads an out-of-scope instance as credited (D582)",
     '                    if k not in ("silicon-evex", "bound"):\n',
     '                    if k not in ("silicon-evex", "bound", "outscope"):\n'),
    ("the residue section is never compared with its JSON (D582)",
     "    if got == want:\n        return None\n    a, b = got",
     "    if True:\n        return None\n    a, b = got"),
    ("ksel_refusal never compares the table with its COVERAGE.md line (D574)",
     "    if md != ksel:\n",
     "    if False:\n"),
    ("ksel_refusal accepts a k mnemonic or a row of neither family (D574)",
     '    isk = sorted(m for m in ksel if m.startswith("k") or ksel_bucket(m) is None)\n',
     "    isk = []\n"),
    ("ksel_refusal accepts a row another EVEX credit keys (D574)",
     "    clash = sorted(ksel & evex_keyed_elsewhere(model, \"ksel\"))\n",  # D577: the listed tables became a derivation
     "    clash = []\n"),
    ("the rules stamp's bucket probe drops the k source (D574)",
     '                     "%k1, %zmm1",\n',
     ''),
    # ⭐ Row 268 (D558 §3): the halting-immediate guard, three ways: no immediate is read as halting; the census line's
    # tally is dropped; a credited halting key is not reported. (The tripwire's own mutant is in the selftest's driver.)
    ("no guarded immediate is read as halting, so a credited instance at one passes (row 268)",
     "    return g[1] if g[0](int(m.group(1), 16) % 256) else None\n",
     "    return None\n"),
    ("the census line feeds no halting-immediate tally (row 268)",
     "                halt_sink[(width_key(mn, ops), isa_bucket(mn, ops, kind, ev), _h)] += 1\n",
     "                pass\n"),
    ("a credited key at a halting immediate is not reported (row 268)",
     '        if d is not None and (d[1] or d[2] not in ("unmapped", "outscope")):\n',
     "        if False:\n"),

    ("an evexBcstTable row's broadcast is pooled into covered (D556)",
     "                return _rb, False, _kb\n",
     "                return _rb, True, _kb\n"),
    ("an evexBcstTable row's broadcast is credited under its bare name, never asking the register-file decision (D556)",
     "            _rb, _cb, _kb = _decide(m, AVX512_REG, model)\n",
     '            _rb, _cb, _kb = r, False, "silicon-evex"\n'),
    ("an evexBcstTable row's own map rule at the broadcast bucket is dropped (D556)",
     "    if model is not None and ext == AVX512_BCST and m in evex_bcst_of(model):\n        return m\n",
     ""),
    ("the load refusal accepts an evexBcstTable row with no EVEX credit unbroadcast (D556)",
     '    bad = {m: c for m, c in bad.items() if c != "silicon-evex"}\n',
     "    bad = {}\n"),
    # ⭐ D342 (a): the VEX-table class pooled into (a) — `_decide` files a VEX-table instruction as COVERED.
    ("the VEX-table class is pooled into covered (D342)",
     '        if ext == VEX128 and r in vex_of(model):\n            return r, False, "vex"',
     '        if ext == VEX128 and r in vex_of(model):\n            return r, True, "vex"'),
    # ⭐ D344 (V6): the same class at VEX.256 pooled into (a), and the stamp's rule domain losing the VEX table.
    ("the VEX-table class at ymm is pooled into covered (D344)",
     '        if ext == YMM and r in vex_of(model):\n            return r, False, "vex"',
     '        if ext == YMM and r in vex_of(model):\n            return r, True, "vex"'),
    # ⭐ D345 (V7): the silicon rows modelled at VEX.256 — their ymm class pooled into (a), and their ymm mapping lost.
    ("the silicon class at ymm is pooled into covered (D345)",
     '        if ext == YMM and r in silicon256_of(model):\n            return r, False, "silicon-vex"',
     '        if ext == YMM and r in silicon256_of(model):\n            return r, True, "silicon-vex"'),
    ("the stamp's rule domain drops the VEX table (D344; since D575 it arrives through credit_sets, which skips it here)",
     "            if isinstance(v, frozenset)} if hasattr(model, \"__dict__\") else {}",
     "            if isinstance(v, frozenset) and k != \"vex\"} if hasattr(model, \"__dict__\") else {}"),
    ("the l/q-suffixed BMI/ADX/MOVNTI spellings stop mapping (their demand reads as unmapped)",
     '            "adcx","adox","mulx","andn","bextr","blsmsk","blsr","bzhi","pdep",\n'
     '            "pext","rorx","movnti"}',
     '            }'),
    ("`miss_by_ext` keys a mapped residue by the printed mnemonic again (`andnl`, not `andn`)",
     "        key = roster_mnemonic(_r) if (_r is not None and form_in_scope(ext)) else m",  # ⭐ D411: re-anchored
     "        key = m"),
    # ⭐⭐ D411: the SPLIT (a processor-refereed MMX row whose mnemonic has a differential XMM row), three ways back.
    ("the split is dropped: pmovmskb's XMM row is refiled processor-refereed (D411)",
     "        split = frozenset(mmx_split or ()) & msil_all if msil_all else frozenset(mmx_split or ())",
     "        split = frozenset()"),
    ("a split member's %mm spelling maps to its bare name and is credited as the XMM row's (D411)",
     "        return mm_twin(m) if m in getattr(model, \"mmx_split\", ()) else m",
     "        return m"),
    ("the no-pooling reference is not taught the split, so it loses the XMM row (D411)",
     "    _split = mmx_split_rows(cov) - _si",
     "    _split = frozenset()"),
    # ⭐ Z3-C10b (D543 §2): the EVEX T-bound credit, five ways back; each `_decide` anchor carries its rule's own `if` line
    # (D522 §14), so a sibling rule cannot make it ambiguous.
    ("an EVEX boundTable row is pooled into covered (D543)",
     '    if ext == AVX512_REG and r in bound_evex_of(model):\n        return r, False, "bound"',
     '    if ext == AVX512_REG and r in bound_evex_of(model):\n        return r, True, "bound"'),
    ("the EVEX T-bound rule credits every boundTable row's register-file spelling, not only the EVEX rows' (D543)",
     '    if ext == AVX512_REG and r in bound_evex_of(model):\n        return r, False, "bound"',
     '    if ext == AVX512_REG and r in bound_of(model):\n        return r, False, "bound"'),
    ("the EVEX T-bound rule is dropped, so the C10b rows' register-file instances fall out of scope (D543)",
     '    if ext == AVX512_REG and r in bound_evex_of(model):\n        return r, False, "bound"\n',
     ""),
    ("the EVEX T-bound rule credits every AVX-512 bucket, not the register file only (D543)",
     "    if ext == AVX512_REG and r in bound_evex_of(model):\n",
     "    if ext in AVX512_BUCKETS and r in bound_evex_of(model):\n"),
    ("the EVEX T-bound reader ignores the note token and reads every boundTable row (D543)",
     "    return frozenset(mn for mn, note in rows if EVEX_NOTE in note)\n\n\ndef bound_section_rows",
     "    return frozenset(mn for mn, note in rows)\n\n\ndef bound_section_rows"),
]


# ⭐ D485 §10: THE STALENESS STAMP'S ARMS. The rules stamp hashes `_decide`'s BEHAVIOUR over a closed domain, so ANY mutant
# that changes behaviour reds them, right or wrong. A mutant caught ONLY by these was caught by "the document was not
# regenerated", never by an arm that knows the rule, and that rule's arm is BLIND. Measured at 1648c40: 54 of 58 mutants
# caught semantically, 2 by the stamp alone (x87's scope ruling; an `evex:<m>` credit under its bare name), and 1 by nothing.
STAMP_TAGS = ("stamp-control", "stamp-stale", "stamp-missing", "stamp-parse", "stamp-restore")
FAIL_RE = re.compile(r"^demand-census selftest: FAIL \((\d+) arms: (.*)\)$", re.M)


def classify(code, out):
    """(verdict, tags): 'caught' (a semantic arm failed), 'refused' (the census exited before its summary line, as its
    unruled-bucket refusal does), 'stamp-only' (BLIND), 'blind' (green), or 'unreadable' (the FAIL line's names are not a
    JSON list of its own count, so they cannot be trusted and the mutant is not credited)."""
    if code == 0:
        return "blind", []
    m = FAIL_RE.search(out)
    if m is None:
        return "refused", []
    try:
        tags = json.loads(m.group(2))
    except ValueError:
        return "unreadable", []
    if not isinstance(tags, list) or len(tags) != int(m.group(1)):
        return "unreadable", tags if isinstance(tags, list) else []
    return ("caught" if any(t not in STAMP_TAGS for t in tags) else "stamp-only"), tags


def classifier_selfcheck(target_src):
    """The classifier on outputs whose verdict is known, and the stamp's tag names read from the census itself (a rename
    there would turn every stamp-only catch into 'caught' without a word)."""
    cases = ((0, "demand-census selftest: PASS (1 arms)", "blind"),
             (1, 'demand-census selftest: FAIL (2 arms: ["stamp-control", "stamp-stale"])', "stamp-only"),
             (1, 'demand-census selftest: FAIL (2 arms: ["d337:class:vpaddw", "stamp-stale"])', "caught"),
             (2, "  ⛔ `other` is an ISA bucket no one has ruled on.", "refused"),
             # a tag carrying the old separator is still ONE name
             (1, 'demand-census selftest: FAIL (2 arms: ["packed:addps%xmm1, %xmm0", "stamp-stale"])', "caught"),
             (1, 'demand-census selftest: FAIL (3 arms: ["stamp-control", "stamp-stale"])', "unreadable"),
             (1, "demand-census selftest: FAIL (2 arms: stamp-control, stamp-stale)", "unreadable"))
    bad = [(c, o, w, classify(c, o)[0]) for c, o, w in cases if classify(c, o)[0] != w]
    missing = [t for t in STAMP_TAGS if f'"{t}"' not in target_src]
    return bad + stop_selfcheck(target_src), missing


def stop_selfcheck(target_src):
    """The early stop (D768) on lists whose answer is known, and `hooked` on sources that it must refuse."""
    def ends(fill):
        try:
            fill(FailedArms())
        except Caught as e:
            return str(e)
        return None

    def add(b, tags):
        b += tags
    stamp = list(STAMP_TAGS)
    bad = [("stop", what, want, got) for what, want, got in (
        ("append, a name of the stamp's", None, ends(lambda b: b.append(stamp[0]))),
        ("append, another name", "x", ends(lambda b: b.append("x"))),
        ("+=, nothing", None, ends(lambda b: add(b, []))),
        ("+=, the stamp's names", None, ends(lambda b: add(b, stamp))),
        ("+=, another name behind one of the stamp's", "x", ends(lambda b: add(b, [stamp[0], "x"]))),
        ("a name that only begins as the stamp's do", "stamp-kres-probe", ends(lambda b: b.append("stamp-kres-probe"))),
    ) if want != got]
    if hooked(target_src) is None:
        return bad + [("hook", "the census itself", "hooked", None)]
    line = "\n    model = model_mnemonics()\n    for must in "
    for what, plant in (("a second list", HOOK), ("extend", "\n    bad.extend(['x'])\n"), ("insert", "\n    bad.insert(0, 'x')\n"),
                        ("a new list by +", "\n    bad = bad + ['x']\n"), ("a slice", "\n    bad[:] = ['x']\n")):
        planted = target_src.replace(line, plant + line, 1)
        if planted == target_src or hooked(planted) is not None:
            bad.append(("hook", what, "refused", "hooked"))
    asked = "\n    if bad:\n"                 # D786: the end of the self-test, turned over in ways that no list of forbidden words had
    for what, new in (("a part of the list asked", '\n    if [t for t in bad if t != "symlink"]:\n'), ("another condition beside it", "\n    if bad and tally.ok:\n"),
                      ("the list emptied by `*=`", "\n    bad *= 0" + asked), ("a `return 0` before it", "\n    if tally.ok:\n        return 0" + asked),
                      ("a new list further in", "\n    if tally.ok:\n        bad = []" + asked), ("the list under another name", "\n    same = bad\n    same.clear()" + asked),
                      ("the list handed to a function", "\n    list.clear(bad)" + asked), ("an end by `sys.exit`", "\n    sys.exit(0)" + asked), ("and by a raise", "\n    raise SystemExit(0)" + asked),
                      ("a function inside that takes it", "\n    def f():\n        nonlocal bad\n        bad = 0\n    f()" + asked), ("a loop's name", "\n    for bad in ([],):\n        pass" + asked),
                      ("a second question", "\n    if bad:\n        return 1" + asked), ("another answer before it", asked + "        return 0\n"), ("another answer in its place", None)):
        head, sep, arms = target_src.partition("\ndef _selftest_arms(tally):\n")        # other functions of the census ask a `bad` of their own
        arms, end, rest = arms.partition("\nDOC_PREAMBLE = ")
        old, new = (asked, new) if new else ("\n        return 1\n", "\n        return 0\n")
        if arms.count(old) != 1 or hooked(head + sep + arms.replace(old, new) + end + rest) is not None:
            bad.append(("hook", what, "refused", "hooked"))
    if hooked(target_src.replace("\ndef _selftest_arms(tally):\n", "\ndef _arms(tally):\n")) is not None:
        bad.append(("hook", "no such function", "refused", "hooked"))
    return bad


class Caught(BaseException):
    """An arm that is not the stamp's has failed. No handler of the selftest takes a BaseException, and each patch it makes on a
    shared module or on a file is undone by a `finally`, so the raise leaves nothing behind."""


class FailedArms(list):
    """The selftest's own list of failed arms. It ends the run at the first name that is not one of the stamp's: what comes
    after it can not change the verdict, which asks whether there is such a name."""

    def _ask(self, tags):
        for t in tags:
            if t not in STAMP_TAGS:
                raise Caught(t)

    def append(self, tag):
        super().append(tag)
        self._ask([tag])

    def __iadd__(self, tags):
        super().extend(tags)
        self._ask(tags)
        return self


HOOK = "\n    bad = []\n"
STOP_AGREES = "and the whole run agree"


def one_verdict(body):
    """Whether one name in `bad` is enough for a red self-test: `bad` is made once, grows by `append` and `+=` alone, and is asked once, by a plain
    `if bad:` at the end that returns 1; and there is no other way out. Each use of the name must be one of these, or the word of `len(bad)` and
    `json.dumps(bad)`; a list of forbidden ways had four gaps (D786)."""
    try:
        fn = ast.parse("def _selftest_arms(tally):\n" + body).body[0]
    except SyntaxError:
        return False
    is_bad = lambda n: isinstance(n, ast.Name) and n.id == "bad"
    own, todo = [], list(fn.body)        # the nodes of the function itself, without those of a function inside it
    while todo:
        own.append(todo.pop())
        if not isinstance(own[-1], (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            todo += ast.iter_child_nodes(own[-1])
    known, made = set(), 0
    for n in own:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and is_bad(n.targets[0]) and isinstance(n.value, ast.List) and not n.value.elts:
            known.add(n.targets[0])
            made += 1
        elif isinstance(n, ast.AugAssign) and is_bad(n.target) and isinstance(n.op, ast.Add):
            known.add(n.target)
    for n in ast.walk(fn):               # an arm's own function may call these too; a name that it gives anew is none of these
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and is_bad(n.func.value) and n.func.attr == "append":
            known.add(n.func.value)
        elif isinstance(n, ast.Call) and ast.unparse(n.func) in ("len", "json.dumps") and len(n.args) == 1 and is_bad(n.args[0]):
            known.add(n.args[0])
    asks = [n for n in fn.body if isinstance(n, ast.If) and is_bad(n.test) and ast.unparse(n.body[-1]) == "return 1"]
    if not asks:
        return False
    known.add(asks[0].test)
    others = [n for n in ast.walk(fn) if is_bad(n) and n not in known or isinstance(n, (ast.Global, ast.Nonlocal)) and "bad" in n.names or isinstance(n, ast.arg) and n.arg == "bad"
              or isinstance(n, ast.Name) and n.id in ("exit", "quit") or isinstance(n, ast.Attribute) and n.attr in ("exit", "_exit")
              or isinstance(n, ast.Raise) and n.exc and "SystemExit" in ast.unparse(n.exc)]
    outs = {n for n in own if isinstance(n, ast.Return)}
    return made == 1 and not others and outs == {asks[0].body[-1], fn.body[-1]}


def hooked(src):
    """`src` with the selftest's list of failed arms replaced by a FailedArms, or None where the first failed arm might not decide the
    verdict (`one_verdict`). Then what the early stop skips could have turned it over unseen."""
    head, sep, body = src.partition("\ndef _selftest_arms(tally):\n")
    body, end, rest = body.partition("\nDOC_PREAMBLE = ")
    if not end or body.count(HOOK) != 1 or not one_verdict(body):
        return None
    return head + sep + body.replace(HOOK, "\n    bad = _FAILED_ARMS()\n") + end + rest


def run(src, whole=True):
    """Execute a source string as the census script with --selftest.
    Returns (exit_code, output). Not `whole`: up to the first failed arm that is not the stamp's, with a FAIL line of that name."""
    g = {"__name__": "__main__", "__file__": TARGET, "_FAILED_ARMS": FailedArms}
    src = src if whole else hooked(src) or src
    buf = io.StringIO()
    argv = sys.argv
    sys.argv = ["demand_census.py", "--selftest"]
    try:
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            try:
                exec(compile(src, TARGET, "exec"), g)
                code = 0
            except SystemExit as e:
                code = e.code if isinstance(e.code, int) else 1
            except Caught as e:
                code = 1
                print(f"demand-census selftest: FAIL (1 arms: {json.dumps([str(e)])})")
    finally:
        sys.argv = argv
    return code, buf.getvalue()


def in_slices(n):
    """⭐ D607: the same mutants, `n` slices side by side, each in its own copy of the tree (the selftest writes a stamp into docs/ and puts it back).
    Every slice runs the control and the classifier's check itself. The lines come back in the list's order, and a mutant no slice answered for is a FAIL."""
    import preflight_pool
    import scratch
    tmp, root = scratch.mkdtemp("x86lean-censusred-"), os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    procs = []
    for k in range(n):
        preflight_pool.copy_tree(root, os.path.join(tmp, str(k)), skip=(".lake", "run", "vendor", ".git"))
        procs.append(subprocess.Popen([sys.executable, os.path.join(tmp, str(k), "scripts", "census_redprobe.py"), "--slice", f"{k + 1}/{n}"],
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, cwd=os.path.join(tmp, str(k))))
    got, heads, bad = {}, [], 0
    for k, q in enumerate(procs):
        out, _ = q.communicate()
        for ln in out.split("\n"):
            m = re.match(r"@(\d+) (.*)", ln)
            if m:
                got[int(m.group(1))] = m.group(2)
            elif k == 0 and ("CONTROL" in ln or "CLASSIFIER" in ln):
                heads.append(ln)
        if q.returncode not in (0, 1) or not re.search(r"(?m)^census red probe: (PASS|FAIL)", out):
            print(f"  ⛔ slice {k + 1}/{n} ended without a verdict, exit {q.returncode}:\n" + out[-800:])
            bad += 1
        elif "⛔ CONTROL" in out or "⛔ CLASSIFIER" in out or (k == 0 and STOP_AGREES not in out):
            print(f"  ⛔ slice {k + 1}/{n}: its harness is not green:\n" + out[-800:])
            bad += 1
    print("\n".join(heads + [got[i] for i in sorted(got)]))
    lost = sorted(set(range(len(MUTATIONS))) - set(got))
    for i in lost:
        print(f"  ⛔ NO SLICE ANSWERED: {MUTATIONS[i][0]}")
    red = sum("⛔" in x.split(" -> ")[0] or "BLIND" in x or "NOT CREDITED" in x for x in got.values())
    if bad or lost or red:
        print(f"census red probe: FAIL ({red} of {len(MUTATIONS)} mutations were not caught, {len(lost)} not read, {bad} slice(s) broken)")
        return 1
    print(f"census red probe: PASS (control + {len(MUTATIONS)} mutations, every one of them caught; {n} slices)")
    return 0


def main():
    arg = sys.argv[sys.argv.index("--slice") + 1] if "--slice" in sys.argv[1:-1] else None
    if arg is None:
        return in_slices(max(1, min(6, (os.cpu_count() or 1))))
    k, n = map(int, arg.split("/"))
    mine = [i for i in range(len(MUTATIONS)) if i % n == k - 1]
    src = open(TARGET, encoding="utf-8").read()
    bad = []
    wrong, missing = classifier_selfcheck(src)
    print(("  ✔ " if not (wrong or missing) else "  ⛔ ") + "CLASSIFIER: known outputs classed as known"
          + (f"; WRONG {wrong}" if wrong else "") + (f"; stamp tags absent from the census: {missing}" if missing else ""))
    if wrong or missing:
        print("census red probe: FAIL — the classifier cannot tell a semantic catch from the stamp's.")
        return 1
    code, out = run(src, whole=False)
    ok = code == 0
    print(("  ✔ " if ok else "  ⛔ ") +
          "CONTROL: the UNMUTATED selftest is GREEN in this harness"
          + ("" if ok else f" (exit {code})\n" + out[-1500:]))
    if not ok:
        print("census red probe: FAIL — the harness cannot report green, so no "
              "red below means anything.")
        return 1
    asked = k != 1
    for i in mine:
        label, needle, repl = MUTATIONS[i]
        if src.count(needle) != 1:
            print(f"@{i}   ⛔ ANCHOR MISSING ({src.count(needle)} hits): {label}")
            bad.append(label)
            continue
        code, out = run(src.replace(needle, repl), whole=False)
        verdict, tags = classify(code, out)
        if verdict == "caught" and not asked:
            # The stop is asked about on one mutant a run: the whole selftest gives the same verdict, and its FAIL line has the
            # name. A whole run that ends in a refusal has no such line, so the next mutant is asked then.
            whole = classify(*run(src.replace(needle, repl)))
            asked = whole[0] != "refused"
            same = whole[0] == verdict and len(tags) == 1 and tags[0] in whole[1]
            if asked:
                print(("  ✔ " if same else "  ⛔ ") + f"CLASSIFIER: the run that stops at {tags} {STOP_AGREES if same else f'DIFFERS from the whole run: {whole}'}",
                      flush=True)
            if asked and not same:
                bad.append("the early stop")
        red = verdict in ("caught", "refused")
        said = {"caught": "FAILS (caught)",
                "refused": f"REFUSES before its summary, exit {code} (caught)",
                "stamp-only": f"FAILS ONLY ON THE STALENESS STAMP ({', '.join(tags)}) — THE ARM IS BLIND",
                "blind": "still PASSES — THE ARM IS BLIND",
                "unreadable": f"FAILS, but its FAIL line cannot be read ({len(tags)} names) — NOT CREDITED"}[verdict]
        print(f"@{i} " + ("  ✔ " if red else "  ⛔ ") + f"{label} -> selftest {said}", flush=True)
        if not red:
            bad.append(label)
    if not asked:
        print("  ⛔ CLASSIFIER: no mutant of the first slice was caught, so the early stop was compared with nothing")
        bad.append("the early stop")
    if bad:
        print(f"census red probe: FAIL ({len(bad)} of {len(MUTATIONS)} mutations "
              f"were not caught)")
        return 1
    print(f"census red probe: PASS (control + {len(MUTATIONS)} mutations, every "
          f"one of them caught)")
    return 0



# ⛔ GUARDED (D151's sweep).  An unguarded `sys.exit(main())` means `import <this
# module>` RUNS the tool and then exits the importer — `kernel_cost.py` cost a
# two-minute profiling pass and a killed probe before this was noticed, and
# `kernel_delta.py` had already been given the same guard by D148.  Two prior
# namings and the siblings were never swept for.
# [[feedback-naming-a-defect-is-not-finding-its-siblings]]
if __name__ == "__main__":
    sys.exit(main())
