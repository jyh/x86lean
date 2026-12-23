#!/usr/bin/env python3
"""⭐⭐ THE DEMAND-SIDE CENSUS (desk ES, council 09/03).

WHAT THIS ANSWERS.  Every coverage number this repository publishes is
SUPPLY-side: how much of a roster the model implements.  The roster is K's
grammar of encodable forms, and an instruction set's grammar is not its usage —
a mnemonic nothing emits and a mnemonic in every function count the same there.
This tool measures the other side: **what fraction of the instructions in real
x86-64 binaries does the model already cover**, and which mnemonics it does not
cover are worth having, ranked by how often they actually occur.

THE CORPUS.  Public binaries only, downloaded from Debian and never vendored:
coreutils (small C programs), glibc (hand-written assembly and hot library
code), and a compiler's own binary, cc1 (large, machine-generated-looking C++).
⛔ **A kernel is counted in its OWN COLUMN and never pooled with them.**  vmlinux
is privileged code — its `mov %cr3`, `wrmsr`, `iret` and `swapgs` are not
absent from the model by oversight, they are outside its stated scope — so
pooling it would report a coverage number for a corpus the model never claimed,
in the direction that makes the model look worse and the census look thorough.
The kernel's own column is the input to a separate question: whether to open a
system-mode fork at all.

⚠️ THE MAPPING FAILS CLOSED, AND ITS RESIDUE IS PRINTED.  Going from an
objdump mnemonic to a roster name is where a census inflates itself: strip
suffixes too eagerly and `movsbl` becomes `movs`, which is a different
instruction the model DOES have, and the coverage number goes up for a form
nobody executed.  So every mapping rule is explicit, anything unmapped counts as
NOT COVERED, and the unmapped bucket is printed with its top entries — because
"conservative" is a direction, not a margin, and a reader has to be able to see
what is in it ([[feedback-conservative-is-a-direction-not-a-margin]]).

LANE.  Personal lane.  The binaries are public; GPL code is COUNTED, never
copied, and nothing from them enters this repository.

Usage:  demand_census.py --corpus DIR [--out docs/DEMAND-CENSUS.md]
        demand_census.py --selftest
"""
import os, re, io, sys, glob, json, shutil, contextlib, subprocess, collections, argparse

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ── the model's roster, read from the model, never restated ────────────────
# ⚖️⚖️ D337 — COUNT MECHANISMS, NOT VOICES (the helm's D332 ruling, extended to
# this census by paris, 2026-10-10).  Since D330 the model also implements
# mnemonics that NO differential vector can test — x86isa refuses them — and that
# a PROCESSOR referees instead (`hwprobe/`, rows derived from the SDM's rules, run
# on two vendors' silicon; the model pinned to the same rows by `decide`).  They
# are the rows of `siliconTable` in `X86/Coverage.lean`, and `docs/COVERAGE.md`
# prints them in their own section.  Reading every mnemonic row of that file, this
# census pooled them into "covered" from D335 on — 70,115 instructions of the
# assembly class credited on a processor's word, and P2-ROSTER dropped the eleven
# from its ranking as a result.
# ⇒ THREE CLASSES: (a) covered by a DIFFERENTIALLY tested mnemonic — the headline,
# alone; (b) implemented and SILICON-refereed only — its own labelled line, never
# summed into (a); (c) not modelled.  `Model` below is the differential set AS A
# SET, so every `r in model` in this file means (a) without anyone remembering to
# subtract; `.names` is every implemented mnemonic and is what the MAPPING uses, so
# a silicon instruction is classified (b) rather than mis-filed as "unmapped".
# ⛔ And it is CHECKED, not asserted: `check_no_pooling` recomputes (a) with a model
# that cannot even name a silicon mnemonic and the run exits 3 if anything moved.
SILICON_REFEREES = (
    ("D334", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    ("D335", ("AMD EPYC 9V45", "Intel Core i7-8700B")),
    # D342 (V4): AES-NI / VPCLMULQDQ / the VEX shuffles (hwprobe runs 38814323211, 38814623311).
    ("D342", ("AMD EPYC 7763", "AMD EPYC 9V45", "Intel Core i7-8700B")),
    # D345 (V7): the VEX-silicon path (hwprobe runs 38995460544, 39014709807); the AMD legs by CPUID signature only.
    ("D345", ("AMD CPUID feda3203", "Intel Core i7-8700B")),
    # D348 (V8b): the second VEX-silicon path (hwprobe run 39368903666); the AMD leg NAMED by /proc/cpuinfo.
    ("D348", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    # D350 (V8c): the VEX memory-operand path (hwprobe run 39464224033); the AMD leg named by /proc/cpuinfo.
    ("D350", ("AMD EPYC 9V74", "Intel Core i7-8700B")),
    # D361 (V10): the VEX memory forms of the silicon rows (hwprobe runs 40190842502, 40191605877); every leg NAMED by its
    # processor: Intel Core i7-8700B on both runs, Intel Xeon Platinum 8573C (the first), AMD EPYC 7763 (the second).
    ("D361", ("AMD EPYC 7763", "Intel Xeon Platinum 8573C", "Intel Core i7-8700B")),
    # D371: VEX vmovd/vmovq (hwprobe run 41041988507); both legs NAMED by their processor.
    ("D371", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    # D373: pminsw/pmulhw/pmulhuw/pavgb, set B of the packed-integer path (hwprobe run 41144876498); both legs NAMED.
    ("D373", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    # D374: the VEX twins of eleven modelled kinds (hwprobe run 41147377467); both legs NAMED by their processor.
    ("D374", ("AMD EPYC 9V74", "Intel Core i7-8700B")),
    # D375: the VEX.256 lane insert/extract (hwprobe run 41148735460); both legs NAMED by their processor.
    ("D375", ("AMD EPYC 9V74", "Intel Core i7-8700B")),
    # D376: movntdqa and the VEX.128 half-moves (hwprobe run 41150000436); both legs NAMED by their processor.
    ("D376", ("AMD EPYC 9V74", "Intel Core i7-8700B")),
    # D379: pabs and pmulld, legacy and VEX (hwprobe runs 41270561289, Intel i7-8700B + Xeon 8573C, and 41270709768,
    # AMD EPYC 9V45 + Intel i7-8700B); both vendors NAMED by their processor.
    ("D379", ("AMD EPYC 9V45", "Intel Core i7-8700B")),
    # D384: wave E, legacy and VEX (hwprobe run 41338494131, AMD EPYC 7763 + Intel i7-8700B); both NAMED by processor.
    ("D384", ("AMD EPYC 7763", "Intel Core i7-8700B")),
    # D393: wave F, the five VEX unpacks (hwprobe runs 42389772285 and 42390014629, Intel i7-8700B + Xeon 8573C, and
    # 42390234925, AMD EPYC 9V45 + Intel i7-8700B); both vendors NAMED by their processor.
    ("D393", ("AMD EPYC 9V45", "Intel Core i7-8700B")),
    # D394: wave G, VEX scalar floating point (hwprobe runs 42670416049 and 42677501619, AMD EPYC 7763 + Intel i7-8700B);
    # both vendors NAMED by their processor.
    ("D394", ("AMD EPYC 7763", "Intel Core i7-8700B")),
)
SILICON_PAIRS = "; ".join(" + ".join(rs) + " (" + d + ")" for d, rs in SILICON_REFEREES)
SILICON_LABEL = ("silicon-refereed only (AMD + Intel hwprobe: " + SILICON_PAIRS
                 + ") — NOT a semantic oracle")
VEX_LABEL = ("Implemented in the VEX table only (VEX.128 and, since D344, VEX.256, differentially tested against "
             "x86isa — D341; NOT in the published main-table figures)")


class Model(frozenset):
    """The DIFFERENTIAL mnemonics, as the set itself (class (a)); `.names` is
    every mnemonic the model implements (the mapping's vocabulary) and
    `.silicon` the `siliconTable` mnemonics (class (b)).  ⛔ A plain set passed
    where a `Model` is expected behaves as a model with no silicon rows, which
    is exactly the reference pass `check_no_pooling` needs."""
    def __new__(cls, names, silicon=(), vex=(), silicon256=(), lockable=(), mmx=(), mmx_twins=None, mmx_silicon=(), mmx_only=(),
                mmx_split=None, mmx_shift_count=(), bound=(), silicon_evex=(), evex_lane=(), evex_128=(), bound_evex=(),
                evex_bcst=(), evex_rnd=(), kmov=(), evex_mask=(), kcmp=(), ksel=(), evex_mstore=(), evex_low=(), vsib=(), evex_sae=()):
        # ⭐ D407: the MMX forms refereed by a PROCESSOR (x86isa names no handler for them) join the silicon set under their
        # bare names, whether or not an XMM row of the mnemonic is a `siliconTable` row (pshufw has no XMM row at all), and
        # are never D405 twins: so they are class (b). Their COVERAGE.md section is the authority, not `siliconTable`.
        msil_all = frozenset(mmx_silicon)
        # ⭐⭐ D411: a section member whose mnemonic ALSO has a differential row (XMM, never MMX: the reader refuses that) is
        # SPLIT. The bare name stays the differential row's, and the MMX row joins the silicon set as `mm:<m>`, with
        # `to_roster` mapping a `%mm` spelling there. First member: pmovmskb (XMM differential, P2 batch 23; MMX silicon,
        # D411). Before D411 the bare-name join refused this case (D407's guard), and that refusal was the red.
        # The no-pooling reference passes `mmx_split` itself and NO section: it must stay silicon-free (`check_no_pooling`
        # demotes a reference with any silicon set to a plain set), so there `mm:<m>` maps but is credited nowhere.
        # The split is READ (`mmx_split_rows`: a section member with a row OUTSIDE the section), never derived from `names`,
        # which carries the section's own rows: derived that way, pshufw/movntq/emms read as split and D409's MMX-only rule
        # then made them twins (ffmpeg +205 credited, rc 3).
        split = frozenset(mmx_split or ()) & msil_all if msil_all else frozenset(mmx_split or ())
        msil = msil_all - split
        sil = frozenset(silicon) | msil | frozenset(mm_twin(m) for m in (split & msil_all))
        # ⭐⭐ D409 (A): a mnemonic whose every row is an MMX row (no XMM row anywhere) and that is not processor-refereed is a
        # TWIN BY NAME: `mm:<m>` enters the differential set and the bare name does not, so its XMM form (which the model
        # refuses) cannot read as covered. D405's twins are the special case whose XMM row is a `siliconTable` row.
        mo = frozenset(mmx_only) - sil
        # ⭐⭐ D405 (the census half): an MMX row whose mnemonic is a `siliconTable` row is a TWIN, and it gets its own
        # roster name `mm:<m>` (`mm_twin`). The name is IN the differential set, so every `r in model` / `r in sil_set`
        # test in `report`, `shape_split` and `modelled_mem` classes it (a) without a second class decision: before
        # this, `_decide` said (a) and `report` keyed by the bare name said (b), so the twins landed in silicon.
        # Derived from `mmx & silicon` unless given: the D337 reference has no silicon and passes them read fresh.
        twins = (frozenset(mm_twin(m) for m in ((frozenset(mmx) & sil) - msil_all) | mo) if mmx_twins is None
                 else frozenset(mmx_twins))
        # ⭐ D449: the T-BOUND rows (COVERAGE.md's T-bound section, `boundTable`) are implemented and refereed by a processor
        # to a BOUND, not exactly: they leave the differential set as the silicon rows do, and are credited on their own
        # labelled line (`_decide`'s "bound" class), never in (a), (b) or the VEX line.
        bnd = frozenset(bound)
        # ⭐ Z1-2 (D483 §2.6): the `siliconTable` rows whose note declares `EVEX.128/256/512` are carved out of the silicon
        # set as D449 carves the T-bound rows: credited in `AVX-512 (register file)` only (`_decide`), on their own line,
        # never in (a), the silicon line (b) or the VEX line.
        sevx = frozenset(silicon_evex)
        sil = sil - sevx
        self = super().__new__(cls, (frozenset(names) - sil - mo - bnd - sevx) | twins)
        self.bound = bnd
        # ⭐ Z3-C10b (D543 §2): the `boundTable` rows whose note declares `EVEX.128/256/512`, an ATTRIBUTE of T-bound rows
        # (carved out of nothing): their `AVX-512 (register file)` instances are credited on the T-bound line (`_decide`).
        self.bound_evex = frozenset(bound_evex) & bnd
        self.silicon_evex = sevx
        # ⭐ Z1-4 (D485 §3.3): the `evexLaneTable` rows, an ATTRIBUTE of mnemonics the model already implements at VEX.256
        # (carved out of nothing, as `silicon256` is). Their AVX-512 instances are credited as `evex:<m>` (`_decide`).
        self.evex_lane = frozenset(evex_lane)
        # ⭐ Z3-C4 (D522 §1): the `evex128Table` rows, an ATTRIBUTE of VEX.128-only silicon rows the model also computes at
        # EVEX.128 (carved out of nothing: their legacy and VEX.128 instances stay on the silicon line). Credited as the lane
        # rows are, `evex:<m>` in the register-file bucket (`_decide`).
        self.evex_128 = frozenset(evex_128)
        # ⭐ Z4-B (D556 §6): the `evexBcstTable` rows, an ATTRIBUTE of mnemonics already credited at EVEX unbroadcast (carved
        # out of nothing). Their unmasked `{1toN}` instances are credited exactly as their register-file ones (`_decide`).
        self.evex_bcst = frozenset(evex_bcst)
        # ⭐ Z4-R (D557 §7): the `evexRndTable` rows, the same kind of attribute, credited the same way in the rounding bucket.
        self.evex_rnd = frozenset(evex_rnd)
        # ⭐ Z2-8 (D584): the `evexSaeTable` rows, the same kind of attribute, credited the same way in the `{sae}` bucket.
        self.evex_sae = frozenset(evex_sae)
        # ⭐ Z2-1 (D567 §7): the `kmovTable` rows, the opmask moves. Not an attribute of another credit: kmov has no
        # register-file form, so its `AVX-512 (opmask register instruction)` instances are credited under its own
        # mnemonic on the EVEX line (`_decide`), and model load refuses a row credited anywhere else (`kmov_refusal`).
        self.kmov = frozenset(kmov)
        # ⭐ Z2-3a (D571 §10): set BW-W's population, an ATTRIBUTE of mnemonics already credited at EVEX unmasked (carved out
        # of nothing). Their masked instances with a vector-register destination are credited as their register-file ones
        # (`_decide`), and model load refuses a member with no such credit (`evex_mask_refusal`).
        self.evex_mask = frozenset(evex_mask)
        # ⭐ Z2-3b (D579 §6): set CA's population, the moves whose masked STORE the model steps: the same kind of attribute,
        # credited the same way in the masked-store bucket, and refused at model load by the same function.
        self.evex_mstore = frozenset(evex_mstore)
        # ⭐ Row 288 (D580 §3): the mnemonics credited at the register file that a committed silicon function also runs at
        # registers 0-15 (`AVX-512 (EVEX, no new state)`): their instances there are credited as their register-file ones.
        # Derived at model load, after the other sets (`evex_low_credit`), because it asks `_decide` about them.
        self.evex_low = frozenset(evex_low)
        # ⭐ Z2-4a (D573 §9): the `kcmpTable` rows, the results into a mask. Not an attribute of another credit: a compare into
        # a mask has no register-file form, so its `AVX-512 (result into a mask)` instances are credited under `evex:<m>` on
        # the EVEX line (`_decide`), the named compares' VEX twins keeping the bare names, and model load refuses a row that
        # another EVEX credit already keys (`kcmp_refusal`).
        self.kcmp = frozenset(kcmp)
        # ⭐ Z2-5a (D574 §8): the `kselTable` rows, the blends selected by a mask and the masks into a vector. Not an attribute
        # of another credit: none of the twelve has a credited form elsewhere, so their instances in `AVX-512 (masked,
        # register destination)` (the blends) and `AVX-512 (mask into a vector)` (F7) are credited under `evex:<m>` on the
        # EVEX line (`_decide`), and model load refuses a row another EVEX credit already keys (`ksel_refusal`).
        self.ksel = frozenset(ksel)
        # ⭐ Z2-7 (D581 §6): the `vsibTable` rows, the EVEX gathers and the scatters. Not an attribute of another credit: a gather
        # exists at EVEX only under an opmask and a scatter nowhere else, so neither has a register-file form to ask. Credited
        # under `evex:<m>` in one masked bucket each (`vsib_bucket`); the VEX gathers keep the bare names.
        self.vsib = frozenset(vsib)
        self.mmx_only = mo
        self.mmx_twins = twins
        self.names = frozenset(names)
        self.silicon = sil
        # ⭐ D342 (a): the VEX table's mnemonics (COVERAGE.md's VEX section, D341) — a THIRD population,
        # differentially tested but outside the published figures, credited on its own line (never in (a)).
        self.vex = frozenset(vex)
        # ⭐ D345 (V7): the `siliconTable` rows modelled at VEX.256 too (their note declares it), so a `%ymm`
        # spelling of one maps to itself and lands in the silicon line (b), never in (a).
        self.silicon256 = frozenset(silicon256) & sil
        # ⭐ D367: the mnemonics `x86lean-diff coverage` DERIVES from `Op.lockable` over the vectors
        # (COVERAGE.md's "Lockable" line). Only a differential mnemonic can be credited, so it is cut to (a).
        self.lockable = frozenset(lockable) & (frozenset(names) - sil)
        # ⭐ D402: the mnemonics with an MMX (`mm`) shape in COVERAGE.md. ONLY these map an `%mm` spelling to
        # themselves; `paddw` has an XMM row and no MMX one, so `paddw %mm1, %mm0` is NOT credited to it.
        # ⭐ D405: NOT cut to `names`. The MMX set is read from COVERAGE.md's rows, so every member is implemented by
        # construction, and the D337 reference's `names` EXCLUDE the silicon mnemonics: a cut there would drop an MMX
        # twin of a processor-refereed row from the reference, and the reference would read every credited one as pooled.
        self.mmx = frozenset(mmx)
        self.mmx_silicon = msil_all
        self.mmx_split = split
        # ⭐ D416: the MMX shift rows modelled at BOTH count shapes (`mm,mm` and `mm,m`), read from COVERAGE.md by
        # `mmx_shift_count_rows`. Only these map a `MMX_SHIFT_COUNT` instruction, to the bare name (differential, D416 §7).
        self.mmx_shift_count = frozenset(mmx_shift_count) & frozenset(mmx)
        return self


def names_of(model):
    """Every mnemonic a model can be MAPPED to (its `.names`, or the set itself)."""
    return getattr(model, "names", model)


def mmx_of(model):
    """⭐ D402: the mnemonics modelled with an MMX operand, or nothing for a plain set."""
    return getattr(model, "mmx", frozenset())


MM_TWIN = "mm:"


def mm_twin(m):
    """⭐ D405: the roster name of the MMX twin of a processor-refereed mnemonic (`pmullw` -> `mm:pmullw`)."""
    return MM_TWIN + m


def roster_mnemonic(r):
    """⭐ D411: the MNEMONIC a roster name stands for (`mm:pmovmskb` -> `pmovmskb`). The residue (`miss_all`,
    `miss_by_ext`) is keyed by mnemonic, and its bucket says MMX. A `mm:` name is internal to the classification. Twins
    are covered and never reach the residue, but a SPLIT member's MMX row (silicon) does. Keyed by `mm:pmovmskb`, it read
    to p2_roster as a mnemonic K has no semantics for, and the pair left REFUSES for "not asked" (−40)."""
    if r.startswith(EVEX_LANE):
        return r[len(EVEX_LANE):]
    return r[len(MM_TWIN):] if r.startswith(MM_TWIN) else r


# ⭐ Z1-4 (D485 §3.3, as amended in §7): the roster name of a class-A mnemonic's AVX-512 (register file) instance. The bare
# name already carries the mnemonic's VEX.128/VEX.256 credit, and `_split`'s `mapped` is keyed by roster name ALONE, so an
# EVEX credit under the bare name would land on the VEX or silicon line. D405's `mm:<m>` is the precedent.
EVEX_LANE = "evex:"


def evex_name(m):
    """⭐ Z1-4 (D485): `vpaddw` -> `evex:vpaddw`."""
    return EVEX_LANE + m


def credit_sets(model):
    """⭐ Row 280 (D575): every population a `Model` carries, {attribute: frozenset of MNEMONICS} (`roster_mnemonic` drops
    the `mm:`/`evex:` prefixes), read BY INTROSPECTION, never as a list of tables. Each credit since D449 arrived as a new
    `Model` attribute, and each reader that listed them by name went blind to the next one: the stamp's rule domain never
    gained D567's 34 `kmovTable` rows (a plant dropping one moved neither stamp half), and `check_evex_elem`'s A4 read green
    over D574's `kselTable`. A set added to `Model` is here by construction. A plain set (the no-pooling reference) has
    none. ⚠️ LIMIT: a population kept OFF the instance (a module-level set `_decide` reads) is not seen."""
    return {k: frozenset(roster_mnemonic(x) for x in v) for k, v in sorted(vars(model).items())
            if isinstance(v, frozenset)} if hasattr(model, "__dict__") else {}


def mmx_twins_of(model):
    """⭐ D405: the twin roster names a model carries in its differential set, or nothing for a plain set."""
    return getattr(model, "mmx_twins", frozenset())


def mmx_rows(text):
    """⭐ D402: the COVERAGE.md rows whose SHAPES cell (before the ` — ` note) names an `mm` operand.
    Read from the generated table, never a hand list: a row that gains an MMX shape joins by regeneration."""
    out = set()
    for m, cell in re.findall(COVROW_CELL, text, re.M):
        shapes = cell.split(" — ", 1)[0]
        for shp in shapes.split("·"):
            if "mm" in [o.strip() for o in shp.strip().split(",")]:
                out.add(m)
    return out


def mmx_line(text):
    """⭐ D410: the model's MMX line, the set `to_roster` maps a `MMX (mm)` instruction through: every row whose shapes name an
    `mm` operand (D402), PLUS every row of the processor-refereed MMX section, because its operandless `emms` names none
    (the census buckets `emms` as MMX by name). Every other member of that section names `mm` already, so the union adds
    exactly the operandless rows. RED FIRST (D410): with `mmx_rows` alone, `emms` at `%mm` read (None, False, 'unmapped')."""
    return mmx_rows(text) | mmx_silicon_rows(text)


def mmx_only_rows(text):
    """⭐ D409 (A): the mnemonics EVERY one of whose COVERAGE.md rows is an MMX row (each shape names an `mm` operand), read from
    the generated table, never a hand list. A mnemonic with any non-MMX row (an XMM main-table, silicon or VEX row) is not
    one: its bare name is the XMM form's, and stays the model's word for it."""
    rows = {}
    for m, cell in re.findall(COVROW_CELL, text, re.M):
        shapes = [shp.strip() for shp in cell.split(" — ", 1)[0].split("·") if shp.strip()]
        only = bool(shapes) and all("mm" in [o.strip() for o in shp.split(",")] for shp in shapes)
        rows[m] = rows.get(m, True) and only
    return {m for m, only in rows.items() if only}


def mmx_shift_count_rows(text):
    """⭐ D416: the MMX shift mnemonics (`_MMX_SHIFT_RE`) whose COVERAGE.md MMX row lists BOTH count shapes, `mm,mm` (a register
    count) and `mm,m` (an m64 count). Read from the generated table, never a hand list. ⛔ A row listing exactly ONE of the two
    REFUSES: the `MMX_SHIFT_COUNT` bucket does not split register from memory counts, so a half-modelled row could read neither
    as covered nor, silently, as not (D416 §7)."""
    out, half = set(), set()
    for m, cell in re.findall(COVROW_CELL, text, re.M):
        if not _MMX_SHIFT_RE.fullmatch(m):
            continue
        shapes = {shp.strip().replace(" ", "") for shp in cell.split(" — ", 1)[0].split("·")}
        has = ("mm,mm" in shapes, "mm,m" in shapes)
        if all(has):
            out.add(m)
        elif any(has):
            half.add(m)
    if half:
        print(f"⛔ D416: {sorted(half)} list exactly one MMX count shape (mm,mm or mm,m); the count-form bucket cannot split them. "
              "Refusing.")
        sys.exit(2)
    return out


def mmx_silicon_rows(text):
    """⭐ D407: the mnemonics of COVERAGE.md's processor-refereed MMX section (to the next heading). Absent until the table
    exists, which reads as the empty set; a section with no rows REFUSES. One reader, for the model AND the no-pooling
    reference, so the two cannot disagree about which forms are processor-refereed."""
    j = text.find(MMX_SILICON_SECTION)
    if j < 0:
        return set()
    nxt = text.find("\n## ", j + 1)
    out = set(re.findall(COVROW, text[j:nxt if nxt >= 0 else len(text)], re.M))
    if not out:
        print("⛔ D407: docs/COVERAGE.md has the processor-refereed MMX section and no rows in it — refusing, not reading zero")
        sys.exit(2)
    return out


def mmx_split_rows(text):
    """⭐ D411: the members of the processor-refereed MMX section that ALSO have a row outside it (an XMM row: `model_of`
    refuses one with an MMX row outside). Their MMX row is filed `mm:<m>` and their bare name stays the outside row's."""
    j = text.find(MMX_SILICON_SECTION)
    if j < 0:
        return set()
    nxt = text.find("\n## ", j + 1)
    outside = text[:j] + (text[nxt:] if nxt >= 0 else "")
    return mmx_silicon_rows(text) & set(re.findall(COVROW, outside, re.M))


def silicon_of(model):
    return getattr(model, "silicon", frozenset())


def bound_of(model):
    """⭐ D449: the T-bound mnemonics, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "bound", frozenset())


def bound_evex_of(model):
    """⭐ Z3-C10b (D543): the EVEX `boundTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "bound_evex", frozenset())


def silicon_evex_of(model):
    """⭐ Z1-2 (D483): the EVEX silicon rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "silicon_evex", frozenset())


def evex_lane_of(model):
    """⭐ Z1-4 (D485): the `evexLaneTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_lane", frozenset())


def evex128_of(model):
    """⭐ Z3-C4 (D522): the `evex128Table` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_128", frozenset())


def evex_bcst_of(model):
    """⭐ Z4-B (D556 §6): the `evexBcstTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_bcst", frozenset())


def evex_rnd_of(model):
    """⭐ Z4-R (D557 §7): the `evexRndTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_rnd", frozenset())


def evex_sae_of(model):
    """⭐ Z2-8 (D584): the `evexSaeTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_sae", frozenset())


def kmov_of(model):
    """⭐ Z2-1 (D567 §7): the `kmovTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "kmov", frozenset())


def evex_mask_of(model):
    """⭐ Z2-3a (D571 §10): set BW-W's population, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_mask", frozenset())


def evex_mstore_of(model):
    """⭐ Z2-3b (D579 §6): set CA's population, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "evex_mstore", frozenset())


def evex_low_of(model):
    """⭐ Row 288 (D580 §3): the mnemonics credited at registers 0-15, or nothing for a plain set."""
    return getattr(model, "evex_low", frozenset())


def kcmp_of(model):
    """⭐ Z2-4a (D573 §9): the `kcmpTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "kcmp", frozenset())


def ksel_of(model):
    """⭐ Z2-5a (D574 §8): the `kselTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "ksel", frozenset())


def silicon256_of(model):
    """⭐ D345: the silicon rows modelled at VEX.256, or nothing for a plain set."""
    return getattr(model, "silicon256", frozenset())


def lockable_of(model):
    """⭐ D367: the derived lockable mnemonics, or nothing for a plain set (LOCK stays refused there)."""
    return getattr(model, "lockable", frozenset())


def vex_of(model):
    """⭐ D342 (a): the VEX table's mnemonics, or nothing for a plain set (the no-pooling reference)."""
    return getattr(model, "vex", frozenset())


def silicon_mnemonics():
    """The `mnemonic := "…"` strings of `def siliconTable` (X86/Coverage.lean),
    read from the tree by `primitive_census.silicon_mnemonics`'s rule (the
    definition runs to its first blank line, and its list closes there) — never
    a hand list.  ⛔ This file imports nothing local (oracle_availability and
    p2_roster import IT), so the rule is restated here and `--selftest` checks it
    agrees with primitive_census's reader on the tree."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def siliconTable\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m or not m.group(0).rstrip().endswith("]"):
        print("⛔ silicon: `def siliconTable` not found in X86/Coverage.lean")
        sys.exit(2)
    mn = re.findall(r'mnemonic := "([^"]+)"', m.group(0))
    if not mn:
        print("⛔ silicon: `siliconTable` has no rows — refusing, not reading zero")
        sys.exit(2)
    return frozenset(mn)


def silicon256_mnemonics():
    """⭐ D345 (V7): the `siliconTable` rows whose `note` declares `VEX.256` — the rows the model implements at
    both lengths — read row by row from the same definition `silicon_mnemonics` reads, never a hand list.  A
    row whose note does not name VEX.256 is not credited at `%ymm`, which is the conservative direction."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def siliconTable\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m:
        print("⛔ silicon: `def siliconTable` not found in X86/Coverage.lean")
        sys.exit(2)
    rows = re.findall(r'mnemonic := "([^"]+)", shapes := "[^"]*", note := "([^"]*)"', m.group(0))
    return frozenset(mn for mn, note in rows if declares_vex256(note))


def declares_vex256(note):
    """⭐ Z3-C3 (D525 §6): a note declares VEX.256 when it names `VEX.256` OUTSIDE the word `EVEX.256`. The reader was a
    SUBSTRING test until D525, so class B's `vinserti32x4` and `vextracti32x4`, whose notes say "(EVEX.256)", read as
    VEX.256 rows (masked in every figure: `Model` cuts the EVEX rows out of the silicon set before it intersects), and C3's
    notes would have added ten more."""
    return re.search(r"(?<![A-Za-z])VEX\.256", note) is not None


def silicon_evex_mnemonics():
    """⭐ Z1-2 (D483 §2.6): the `siliconTable` rows whose `note` declares `EVEX.128/256/512` (the rows the model implements
    at every EVEX length and registers 0-31, unmasked), read row by row by `silicon256_mnemonics`' rule, never a hand list.
    A row whose note does not name it is not credited at AVX-512, which is the conservative direction."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def siliconTable\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m:
        print("⛔ silicon: `def siliconTable` not found in X86/Coverage.lean")
        sys.exit(2)
    rows = re.findall(r'mnemonic := "([^"]+)", shapes := "[^"]*", note := "([^"]*)"', m.group(0))
    return frozenset(mn for mn, note in rows if EVEX_NOTE in note)


def evex_lane_mnemonics():
    """⭐ Z1-4 (D485 §3.3): the `mnemonic := "…"` strings of `def evexLaneTable` (X86/Coverage.lean), by
    `silicon_mnemonics`' rule (the definition runs to its first blank line). Absent or empty REFUSES: the class is read,
    never assumed empty. ⭐ Z2-10 (D586): and of `evexMinMaxTable`, the same attribute on the same COVERAGE.md line."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    out = []
    for name, d in (("evexLaneTable", "D485"), ("evexMinMaxTable", "D586")):
        m = re.search(r'^def %s\b.*?(?=\n[ \t]*\n)' % name, src, re.M | re.S)
        if not m or not m.group(0).rstrip().endswith("]"):
            print(f"⛔ {d}: `def {name}` not found in X86/Coverage.lean")
            sys.exit(2)
        mn = re.findall(r'mnemonic := "([^"]+)"', m.group(0))
        if not mn:
            print(f"⛔ {d}: `{name}` has no rows — refusing, not reading zero")
            sys.exit(2)
        out += mn
    return frozenset(out)


def evex128_mnemonics():
    """⭐ Z3-C4 (D522 §1): the `mnemonic := "…"` strings of `def evex128Table` (X86/Coverage.lean), by `evex_lane_mnemonics`'
    rule. Absent or empty REFUSES: the class is read, never assumed empty."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def evex128Table\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m or not m.group(0).rstrip().endswith("]"):
        print("⛔ D522: `def evex128Table` not found in X86/Coverage.lean")
        sys.exit(2)
    mn = re.findall(r'mnemonic := "([^"]+)"', m.group(0))
    if not mn:
        print("⛔ D522: `evex128Table` has no rows — refusing, not reading zero")
        sys.exit(2)
    return frozenset(mn)


def evex128_refusal(e128, md, sil, s256, sevx, evl, vex):
    """⭐ Z3-C4 (D522 §1): why the `evex128Table` rows cannot be credited, or None. A row must be a VEX.128-only silicon row
    (`silicon` ∖ `silicon256`, D495 §2), never a VEX-table row, an EVEX `siliconTable` row or an `evexLaneTable` row (two
    credits for one AVX-512 instance), and the GENERATED COVERAGE.md's `EVEX 128:` line must name exactly the table. A
    function, not an inline block, so the selftest drives each refusal."""
    if md != e128:
        return (f"docs/COVERAGE.md's `EVEX 128:` line and `evex128Table` disagree — only in COVERAGE.md: {sorted(md - e128)}; "
                f"only in the table: {sorted(e128 - md)}. Regenerate COVERAGE.md.")
    bad = {"not a siliconTable row": e128 - set(sil), "a VEX.256 silicon row": e128 & set(s256),
           "a VEX-table row": e128 & set(vex), "an EVEX siliconTable row": e128 & set(sevx),
           "an evexLaneTable row": e128 & set(evl)}
    bad = {k: v for k, v in bad.items() if v}
    if bad:
        return "evex128Table rows that are " + "; ".join(f"{k}: {sorted(v)}" for k, v in bad.items()) + ". Refusing."
    return None


def evex_attr_mnemonics(table, tag):
    """⭐ Z4-B (D556 §6), widened by Z4-R (D557 §7): the `mnemonic := "…"` strings of `def <table>` (X86/Coverage.lean), by
    `evex_lane_mnemonics`' rule. Absent or empty REFUSES: the class is read, never assumed empty."""
    return frozenset(evex_attr_order(table, tag))


def evex_attr_order(table, tag):
    """⭐ Z2-2 (D569 §9): `evex_attr_mnemonics`' reader, the rows IN TABLE ORDER (the generators check that a table's
    blocks are their sets' mnemonics in demand order). Absent or empty REFUSES, as there."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def %s\b.*?(?=\n[ \t]*\n)' % table, src, re.M | re.S)
    if not m or not m.group(0).rstrip().endswith("]"):
        print(f"⛔ {tag}: `def {table}` not found in X86/Coverage.lean")
        sys.exit(2)
    mn = re.findall(r'mnemonic := "([^"]+)"', m.group(0))
    if not mn:
        print(f"⛔ {tag}: `{table}` has no rows — refusing, not reading zero")
        sys.exit(2)
    return mn


def evex_bcst_mnemonics():
    """⭐ Z4-B (D556 §6): `evexBcstTable`'s rows."""
    return evex_attr_mnemonics("evexBcstTable", "D556")


def evex_rnd_mnemonics():
    """⭐ Z4-R (D557 §7): `evexRndTable`'s rows."""
    return evex_attr_mnemonics("evexRndTable", "D557")


def evex_rnd_refusal(rnd, md, model):
    """⭐ Z4-R (D557 §7): `evex_bcst_refusal`'s rule for `evexRndTable` and COVERAGE.md's `EVEX er:` line."""
    return evex_attr_refusal("evexRndTable", "EVEX er:", rnd, md, model)


def evex_sae_mnemonics():
    """⭐ Z2-8 (D584): `evexSaeTable`'s rows."""
    return evex_attr_mnemonics("evexSaeTable", "D584")


def evex_sae_refusal(sae, md, model):
    """⭐ Z2-8 (D584): `evex_rnd_refusal`'s rule for `evexSaeTable` and COVERAGE.md's `EVEX sae:` line, and one more: a member
    the model HALTS at some immediate (`HALT_GUARDS`) is refused, because the census credits a mnemonic and never an immediate
    (D558 §2: 4 of VRNDSCALEPD's 5 `{sae}` uses halted until D596)."""
    halting = sorted(set(sae) & set(HALT_GUARDS))
    if halting:
        return f"evexSaeTable rows that halt at some immediate: {halting}. Refusing."
    return evex_attr_refusal("evexSaeTable", "EVEX sae:", sae, md, model)


def kmov_mnemonics():
    """⭐ Z2-1 (D567 §7): `kmovTable`'s rows, by `evex_attr_mnemonics`' reader (absent or empty REFUSES)."""
    return evex_attr_mnemonics("kmovTable", "D567")


def kmov_refusal(kmov, md, model):
    """⭐ Z2-1 (D567 §7): why the `kmovTable` rows cannot be credited, or None. NOT `evex_attr_refusal`'s rule: that rule asks
    each row's REGISTER-FILE decision, and kmov has no register-file form (every instance names a `%k`). So three checks:
    the GENERATED COVERAGE.md's `Opmask:` line names exactly the table; every row is a k mnemonic, the only names the
    opmask bucket holds (any other row is a credit no instance can reach); and no row is a name the model already credits
    (a main-table, VEX-table, silicon, T-bound or EVEX-line name), because the credit is keyed by the bare mnemonic and one
    key would then sit on two lines. A function, not an inline block, so the selftest drives each refusal."""
    if md != kmov:
        return (f"docs/COVERAGE.md's `Opmask:` line and `kmovTable` disagree — only in COVERAGE.md: "
                f"{sorted(md - kmov)}; only in the table: {sorted(kmov - md)}. Regenerate COVERAGE.md.")
    notk = sorted(m for m in kmov if not m.startswith("k"))
    if notk:
        return f"kmovTable rows that are not k mnemonics (the opmask bucket never holds them): {notk}. Refusing."
    # ⭐ Row 284 (D577): every `Model` set but kmov's own (`credit_sets`), and the names. It listed seven tables, so a later
    # credit keyed by a bare k name was not refused here.
    elsewhere = frozenset(names_of(model)).union(*(v for k, v in credit_sets(model).items() if k != "kmov"))
    clash = sorted(kmov & elsewhere)
    if clash:
        return f"kmovTable rows the model already credits under the same name: {clash}. Refusing."
    return None


def evex_bcst_refusal(bcst, md, model):
    """⭐ Z4-B (D556 §6): the refusal for `evexBcstTable` and COVERAGE.md's `EVEX bcst:` line (`evex_attr_refusal`)."""
    return evex_attr_refusal("evexBcstTable", "EVEX bcst:", bcst, md, model)


def evex_attr_refusal(table, line, bcst, md, model):
    """⭐ Z4-B (D556 §6): why the `evexBcstTable` rows cannot be credited, or None. A broadcast is credited exactly where its
    unbroadcast EVEX form is, so every row's `AVX-512 (register file)` decision, by `_decide` itself on `model`, must be
    the EVEX line's class (`silicon-evex`); a T-bound EVEX row's broadcast is not a class yet, and a row with no EVEX credit
    would be a credit for a form nobody refereed unbroadcast. The GENERATED COVERAGE.md's `EVEX bcst:` line must name
    exactly the table. A function, not an inline block, so the selftest drives each refusal."""
    if md != bcst:
        return (f"docs/COVERAGE.md's `{line}` line and `{table}` disagree — only in COVERAGE.md: "
                f"{sorted(md - bcst)}; only in the table: {sorted(bcst - md)}. Regenerate COVERAGE.md.")
    bad = {m: _decide(m, AVX512_REG, model)[2] for m in sorted(bcst)}
    bad = {m: c for m, c in bad.items() if c != "silicon-evex"}
    if bad:
        return (f"{table} rows whose unbroadcast EVEX form is not on the EVEX line: "
                + ", ".join(f"{m} ({c})" for m, c in bad.items()) + ". Refusing.")
    return None


# ⭐ Z1-2 (D483): the token a `siliconTable` note carries to be credited in `AVX-512 (register file)`.
EVEX_NOTE = "EVEX.128/256/512"
EVEX_LABEL = ("implemented at EVEX.128/256/512 and registers 0-31, unmasked, refereed by a processor (set AT, D483; "
              "x86isa refuses every EVEX encoding) — credited in `AVX-512 (register file)` only")

SILICON_SECTION = "## Implemented, refereed by a processor, NOT differentially tested"
# ⭐ D449: the T-bound section's title, a CONTRACT with Main.lean's `bound` string; its rows are `boundTable`'s.
BOUND_SECTION = "## Implemented to a BOUND, refereed by a processor (T-bound, D449)"
BOUND_LABEL = ("implemented to a BOUND (T-bound, D449: the SDM bounds the result and does not define it; set AP's and set BQ's "
               "processors referee the bound, the special cases and the frame) — a processor's bits are NOT claimed")
# ⭐ D449: the buckets a T-bound row is credited in (legacy xmm, VEX.128, VEX.256). Any other spelling of its mnemonic (an
# AVX-512 `%zmm` one) keeps its bucket's ruling, except a row whose note declares EVEX.128/256/512 (D543), which is credited
# in `AVX-512 (register file)` too (`_decide`).
BOUND_EXT = frozenset({"SSE-legacy (xmm)", "VEX-128 (v… xmm)", "AVX2/AVX (ymm)"})


def bound_mnemonics():
    """⭐ D449: the `mnemonic := "…"` strings of `def boundTable` (X86/Coverage.lean), by `silicon_mnemonics`' rule (the
    definition runs to its first blank line). Absent or empty REFUSES: the T-bound class is read, never assumed empty."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def boundTable\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m or not m.group(0).rstrip().endswith("]"):
        print("⛔ D449: `def boundTable` not found in X86/Coverage.lean")
        sys.exit(2)
    mn = re.findall(r'mnemonic := "([^"]+)"', m.group(0))
    if not mn:
        print("⛔ D449: `boundTable` has no rows — refusing, not reading zero")
        sys.exit(2)
    return frozenset(mn)


def bound_evex_mnemonics():
    """⭐ Z3-C10b (D543 §2): the `boundTable` rows whose `note` declares `EVEX.128/256/512` (the 2^-14 approximations the
    model implements at every EVEX length and registers 0-31, unmasked), read row by row by `silicon_evex_mnemonics`' rule,
    never a hand list. A row whose note does not name it is not credited at AVX-512, the conservative direction."""
    src = open(os.path.join(root, "X86", "Coverage.lean"), encoding="utf-8").read()
    m = re.search(r'^def boundTable\b.*?(?=\n[ \t]*\n)', src, re.M | re.S)
    if not m:
        print("⛔ D543: `def boundTable` not found in X86/Coverage.lean")
        sys.exit(2)
    rows = re.findall(r'mnemonic := "([^"]+)", shapes := "[^"]*", note := "([^"]*)"', m.group(0))
    return frozenset(mn for mn, note in rows if EVEX_NOTE in note)


def bound_section_rows(text):
    """⭐ D449: the mnemonics of COVERAGE.md's T-bound section (to the next heading); absent reads as the empty set, a
    section with no rows REFUSES."""
    j = text.find(BOUND_SECTION)
    if j < 0:
        return set()
    nxt = text.find("\n## ", j + 1)
    out = set(re.findall(COVROW, text[j:nxt if nxt >= 0 else len(text)], re.M))
    if not out:
        print("⛔ D449: docs/COVERAGE.md has the T-bound section and no rows in it — refusing, not reading zero")
        sys.exit(2)
    return out

def lockable_mnemonics(text=None):
    """⭐ D367: the `Lockable:` line of the GENERATED COVERAGE.md (derived from `Op.lockable` over the vectors).
    ⛔ A COVERAGE.md without it is stale, and a census that read its absence as "nothing is lockable" would
    report the old residue as a measurement, so it REFUSES."""
    if text is None:
        text = open(os.path.join(root, "docs", "COVERAGE.md"), encoding="utf-8").read()
    lk = re.findall(r'^Lockable: (.*)$', text, re.M)
    lockable = re.findall(r'`([a-z0-9_]+)`', lk[0]) if len(lk) == 1 else []
    if not lockable:
        print("⛔ LOCK: docs/COVERAGE.md has no (or more than one) `Lockable:` line, or it names nothing — "
              "refusing, not reading zero. Regenerate: lake exe x86lean-diff coverage docs/COVERAGE.md")
        sys.exit(2)
    return lockable


def evex_lane_line(text):
    """⭐ Z1-4 (D485 §7): the `EVEX lane:` line of the GENERATED COVERAGE.md (`evexLaneTable`, one line, so no table-row
    reader takes its mnemonics as names). Absent, duplicated or empty REFUSES: a stale COVERAGE.md is never read as a class."""
    ln = re.findall(r'^EVEX lane: (.*)$', text, re.M)
    names = re.findall(r'`([a-z0-9_]+)`', ln[0]) if len(ln) == 1 else []
    if not names:
        print("⛔ D485: docs/COVERAGE.md has no (or more than one) `EVEX lane:` line, or it names nothing — refusing. "
              "Regenerate: lake exe x86lean-diff coverage docs/COVERAGE.md")
        sys.exit(2)
    return frozenset(names)


def evex128_line(text):
    """⭐ Z3-C4 (D522): the `EVEX 128:` line of the GENERATED COVERAGE.md (`evex128Table`, one line, `evex_lane_line`'s
    contract). Absent, duplicated or empty REFUSES."""
    ln = re.findall(r'^EVEX 128: (.*)$', text, re.M)
    names = re.findall(r'`([a-z0-9_]+)`', ln[0]) if len(ln) == 1 else []
    if not names:
        print("⛔ D522: docs/COVERAGE.md has no (or more than one) `EVEX 128:` line, or it names nothing — refusing. "
              "Regenerate: lake exe x86lean-diff coverage docs/COVERAGE.md")
        sys.exit(2)
    return frozenset(names)


def evex_attr_line(text, prefix, tag):
    """⭐ Z4-B (D556 §6), widened by Z4-R (D557 §7): the `<prefix>` line of the GENERATED COVERAGE.md (one line,
    `evex_lane_line`'s contract). Absent, duplicated or empty REFUSES."""
    ln = re.findall(r'^%s (.*)$' % re.escape(prefix), text, re.M)
    names = re.findall(r'`([a-z0-9_]+)`', ln[0]) if len(ln) == 1 else []
    if not names:
        print(f"⛔ {tag}: docs/COVERAGE.md has no (or more than one) `{prefix}` line, or it names nothing — refusing. "
              "Regenerate: lake exe x86lean-diff coverage docs/COVERAGE.md")
        sys.exit(2)
    return frozenset(names)


def evex_bcst_line(text):
    """⭐ Z4-B (D556 §6): the `EVEX bcst:` line (`evexBcstTable`)."""
    return evex_attr_line(text, "EVEX bcst:", "D556")


def evex_rnd_line(text):
    """⭐ Z4-R (D557 §7): the `EVEX er:` line (`evexRndTable`)."""
    return evex_attr_line(text, "EVEX er:", "D557")


def evex_sae_line(text):
    """⭐ Z2-8 (D584): the `EVEX sae:` line (`evexSaeTable`)."""
    return evex_attr_line(text, "EVEX sae:", "D584")


EVEX_MASK_POP = os.path.join("hwprobe", "mk_evexkw_rows.py")
EVEX_FPMASK_POP = os.path.join("hwprobe", "mk_evexfk_rows.py")     # Z2-13 (D594): add, subtract and multiply, which write MXCSR's flags
EVEX_MAXMASK_POP = os.path.join("hwprobe", "mk_evexmd_rows.py")    # D595: vpmaxud, credited after set BW-W was sealed


def evex_mask_mnemonics(path=None):
    """⭐ Z2-3a (D571 §10): the masked credit's mnemonics, read as the `POP = {…}` literal of set BW-W's generator
    (`hwprobe/mk_evexkw_rows.py`): the census-credited mnemonics whose `EvexOp` arm has a register destination, no MXCSR
    arithmetic and a mask width, written by its `--population` from the model and re-derived by `--check-population` in
    ci.yml. So the credit is exactly the population silicon refereed masked, and no list is typed here. Parsed as a
    literal (`ast`), never imported: the generator reads the probe sources at import. Absent or empty REFUSES.
    ⭐ Z2-13 (D594 §2): and the `POP` of set CL's generator (`hwprobe/mk_evexfk_rows.py`), read the same way: the six FP mnemonics the model steps under a mask
    (`stepEvexFpMask`), which set BW-W's rule leaves out because they write flags.
    ⭐ D595 (§2): and the `POP` of set CM's generator (`hwprobe/mk_evexmd_rows.py`): vpmaxud, whose EVEX credit came after set BW-W was sealed."""
    return pop_literal(EVEX_MASK_POP, "D571", path) | pop_literal(EVEX_FPMASK_POP, "D594", path) | pop_literal(EVEX_MAXMASK_POP, "D595", path)


EVEX_MSTORE_POP = os.path.join("hwprobe", "mk_evexkst_rows.py")


def evex_mstore_mnemonics(path=None):
    """⭐ Z2-3b (D579 §6): the masked stores' mnemonics, `POP` of set CA's generator (`hwprobe/mk_evexkst_rows.py`): the
    `EvexOp.store` kinds with a mask width that the census credits unmasked, re-derived from the model by its
    `--check-population` in ci.yml. Read as `evex_mask_mnemonics` reads its own."""
    return pop_literal(EVEX_MSTORE_POP, "D579", path)


_EVEX_FN = re.compile(r"\s+(?:\{evex\} )?(v\w+) ([^/]*?)\s+/\* (62 [0-9a-f ]+) \*/")


def evex_low_functions(exclude=(), folder=None):
    """⭐ Row 288 (D580 §3): the mnemonics some committed `hwprobe/*_ops.S` function runs in `AVX-512 (EVEX, no new state)`: the
    function's own text and its declared bytes (`62`, so EVEX) through `avx512_bucket`, the census's one rule for that
    bucket. The probe refuses a run unless a function's bytes are the declared ones, so a name here is a form a processor
    read. No function at all REFUSES: an empty reading would credit nothing and say nothing."""
    import glob
    folder = folder or os.path.join(root, "hwprobe")
    out = set()
    for f in sorted(glob.glob(os.path.join(folder, "*_ops.S"))):
        if os.path.basename(f) in exclude:
            continue
        for line in open(f, encoding="utf-8"):
            m = _EVEX_FN.match(line)
            if m and avx512_bucket(m.group(2), m.group(1)) == AVX512_NONEW:
                out.add(m.group(1))
    if not out:
        print(f"⛔ D580: no committed silicon function runs an EVEX form at registers 0-15 under {folder}: refusing, not reading zero")
        sys.exit(2)
    return frozenset(out)


def evex_low_credit(model, functions):
    """The members of `functions` whose register-file form is on the EVEX line (`_decide`, the same question `evex_mask_refusal`
    asks): a T-bound row keeps its own line, and a name credited nowhere is not credited here."""
    return frozenset(m for m in functions if _decide(m, AVX512_REG, model)[2] == "silicon-evex")


def pop_literal(rel, tag, path=None):
    """A generator's `POP = {…}` literal as a set of mnemonics; absent or empty REFUSES (one reader for both, D579)."""
    import ast
    path = path or os.path.join(root, rel)
    src = open(path, encoding="utf-8").read() if os.path.isfile(path) else ""
    m = re.search(r"^POP = (\{.*?^\})", src, re.M | re.S)
    if not m:
        print(f"⛔ {tag}: no `POP = {{…}}` in {rel}")
        sys.exit(2)
    pop = ast.literal_eval(m.group(1))
    if not pop:
        print(f"⛔ {tag}: {rel}'s POP has no rows — refusing, not reading zero")
        sys.exit(2)
    return frozenset(pop)


def evex_mask_refusal(mask, model):
    """⭐ Z2-3a (D571 §10): why set BW-W's population cannot be credited masked, or None; and, the same question of the same
    kind of population, why set CA's masked stores cannot (Z2-3b, D579 §6). A masked form is credited exactly
    where its unmasked EVEX form is, so every member's `AVX-512 (register file)` decision, by `_decide` itself on `model`,
    must be the EVEX line's class (`silicon-evex`): a member with none would be a credit for a form nobody credited
    unmasked. And no member is a k mnemonic: the opmask bucket holds those, and the masked bucket never does. A function,
    not an inline block, so the selftest drives each refusal."""
    notv = sorted(m for m in mask if m.startswith("k"))
    if notv:
        return f"masked-credit rows that are k mnemonics (the masked bucket never holds them): {notv}. Refusing."
    off = {m: _decide(m, AVX512_REG, model)[2] for m in sorted(mask)}
    off = {m: c for m, c in off.items() if c != "silicon-evex"}
    if off:
        return ("masked-credit rows whose unmasked EVEX form is not on the EVEX line: "
                + ", ".join(f"{m} ({c})" for m, c in off.items()) + ". Refusing.")
    return None


def kcmp_mnemonics():
    """⭐ Z2-4a (D573 §9), Z2-9 (D585), Z2-11 (D588): the rows of `kcmpTable` (set BX), `kfcmpTable` (the FP compares, set CE) and `kbitTable`
    (the bit shuffle and the FP classes, set CG), one credit on one COVERAGE.md line, by `evex_attr_mnemonics`' reader (any one
    absent or empty REFUSES)."""
    return (evex_attr_mnemonics("kcmpTable", "D573") | evex_attr_mnemonics("kfcmpTable", "D585")
            | evex_attr_mnemonics("kbitTable", "D588"))


def kcmp_refusal(kcmp, md, model):
    """⭐ Z2-4a (D573 §9): why the `kcmpTable` rows cannot be credited, or None. kmov's shape of rule, not `evex_attr_refusal`'s
    (a compare into a mask has no register-file form to ask). Three checks: the GENERATED COVERAGE.md's `Opmask result:` line
    names exactly the table; no row is a k mnemonic (the result bucket never holds one: any such row is a credit no
    instance can reach); and no row is a name another EVEX credit already keys (`evex_keyed_elsewhere`: an EVEX
    `siliconTable`, `evexLaneTable` or `evex128Table` row, or a later table's), because the credit is `evex:<m>` and one key
    would then hold two credits. A bare name the model
    credits elsewhere (`vpcmpeqb`, a VEX-table row) is NOT refused: its key there is the bare name. A function, not an
    inline block, so the selftest drives each refusal."""
    if md != kcmp:
        return (f"docs/COVERAGE.md's `Opmask result:` line and `kcmpTable` disagree — only in COVERAGE.md: "
                f"{sorted(md - kcmp)}; only in the table: {sorted(kcmp - md)}. Regenerate COVERAGE.md.")
    isk = sorted(m for m in kcmp if m.startswith("k"))
    if isk:
        return f"kcmpTable rows that are k mnemonics (the result bucket never holds them): {isk}. Refusing."
    clash = sorted(kcmp & evex_keyed_elsewhere(model, "kcmp"))
    if clash:
        return f"kcmpTable rows another EVEX credit already keys (evex:<m> would hold two): {clash}. Refusing."
    return None


def kcmp_line(text):
    """⭐ Z2-4a (D573 §9): the `Opmask result:` line (`kcmpTable`)."""
    return evex_attr_line(text, "Opmask result:", "D573")


def vsib_of(model):
    """⭐ Z2-7 (D581 §6): the `vsibTable` rows, or nothing for a plain set (the no-pooling reference credits none)."""
    return getattr(model, "vsib", frozenset())


def vsib_bucket(m):
    """⭐ Z2-7 (D581 §6): the one bucket a `vsibTable` row is credited in: a gather writes a register, a scatter memory. None for
    any other name, which model load refuses (`vsib_refusal`)."""
    g = re.fullmatch(r"vp?(gather|scatter)[dq](?:p[sd]|[dq])", m)
    return {"gather": AVX512_MASK, "scatter": AVX512_MSTORE}[g.group(1)] if g else None


def vsib_mnemonics():
    """⭐ Z2-7 (D581 §6): `vsibTable`'s rows, by `evex_attr_mnemonics`' reader (absent or empty REFUSES)."""
    return evex_attr_mnemonics("vsibTable", "D581")


def vsib_refusal(vsib, md, model):
    """⭐ Z2-7 (D581 §6): why the `vsibTable` rows cannot be credited, or None. `ksel_refusal`'s three checks: the GENERATED
    COVERAGE.md's `Gathers and scatters:` line names exactly the table; every row is a gather or a scatter (`vsib_bucket`);
    no row is a name another EVEX credit already keys (`evex_keyed_elsewhere`)."""
    if md != vsib:
        return (f"docs/COVERAGE.md's `Gathers and scatters:` line and `vsibTable` disagree — only in COVERAGE.md: "
                f"{sorted(md - vsib)}; only in the table: {sorted(vsib - md)}. Regenerate COVERAGE.md.")
    other = sorted(m for m in vsib if vsib_bucket(m) is None)
    if other:
        return f"vsibTable rows that are neither a gather nor a scatter (no credited bucket holds them): {other}. Refusing."
    clash = sorted(vsib & evex_keyed_elsewhere(model, "vsib"))
    if clash:
        return f"vsibTable rows another EVEX credit already keys (evex:<m> would hold two): {clash}. Refusing."
    return None


def vsib_line(text):
    """⭐ Z2-7 (D581 §6): the `Gathers and scatters:` line (`vsibTable`)."""
    return evex_attr_line(text, "Gathers and scatters:", "D581")


def takes_bcst(m):
    """⭐ Z2-13 (D592 §2): does a `kcmpTable` or `kselTable` row take `{1toN}` in the model? An integer compare or test, and a blend, of a doubleword or a
    quadword (`KCmp.bcst?`, `KSel.bcst?`): the names alone, so the mask moves (`vpmovd2m`), the compressions, the FP compares and the class tests
    (`vfpclasspd`) are out. The selftest holds it to set CJ's own mnemonics."""
    return re.fullmatch(r"vpcmp\w+[dq]|vptestn?m[dq]|vpblendm[dq]|vblendmp[sd]", m) is not None


def ksel_bucket(m):
    """⭐ Z2-5a (D574 §8): the one bucket a `kselTable` row is credited in (a blend with a broadcast has its own besides, `takes_bcst`): a blend (`vpblendm*`,
    `vblendmp*`) and, since Z2-13 (D593), a compression (`vpcompress*`, `vcompressp*`) in the masked
    bucket, a mask into a vector (`vpmovm2*`, `vpbroadcastm*`) in its own. An F7 form under a write mask is filed in the
    masked bucket (that test runs first) and is #UD in the model, so it must not be credited there; a row of neither
    family is refused at model load (`ksel_refusal`)."""
    return AVX512_MASK if "blendm" in m or "compress" in m else AVX512_KSRC if m.startswith(("vpmovm2", "vpbroadcastm")) else None


def ksel_mnemonics():
    """⭐ Z2-5a (D574 §8): `kselTable`'s rows, by `evex_attr_mnemonics`' reader (absent or empty REFUSES)."""
    return evex_attr_mnemonics("kselTable", "D574")


def ksel_refusal(ksel, md, model):
    """⭐ Z2-5a (D574 §8): why the `kselTable` rows cannot be credited, or None. `kcmp_refusal`'s shape (a blend and a mask
    into a vector have no credited form elsewhere to ask). Three checks: the GENERATED COVERAGE.md's `Opmask select:` line
    names exactly the table; every row is a blend or a mask into a vector (`ksel_bucket`), so no row is a k mnemonic or a
    credit no instance can reach; and no row is a name
    another EVEX credit already keys (`evex_keyed_elsewhere`: an EVEX `siliconTable`, `evexLaneTable` or `evex128Table` row, a
    `kcmpTable` row, or a later table's), because the credit is `evex:<m>` and one key would then hold two credits. Set BW-W's population needs no clause of its
    own: `evex_mask_refusal` already requires each member to be credited at EVEX unmasked, so every member is one of the
    three EVEX tables' rows (a clause for it would be dead code). A function, not an inline block, so the selftest drives
    each refusal."""
    if md != ksel:
        return (f"docs/COVERAGE.md's `Opmask select:` line and `kselTable` disagree — only in COVERAGE.md: "
                f"{sorted(md - ksel)}; only in the table: {sorted(ksel - md)}. Regenerate COVERAGE.md.")
    isk = sorted(m for m in ksel if m.startswith("k") or ksel_bucket(m) is None)
    if isk:
        return (f"kselTable rows that are k mnemonics, or of neither family (no credited bucket holds them): {isk}. "
                f"Refusing.")
    clash = sorted(ksel & evex_keyed_elsewhere(model, "ksel"))
    if clash:
        return f"kselTable rows another EVEX credit already keys (evex:<m> would hold two): {clash}. Refusing."
    return None


def ksel_line(text):
    """⭐ Z2-5a (D574 §8): the `Opmask select:` line (`kselTable`)."""
    return evex_attr_line(text, "Opmask select:", "D574")


def kmov_line(text):
    """⭐ Z2-1 (D567 §7): the `Opmask:` line (`kmovTable`; it read `Opmask mov:` until Z2-2 added the logic and flags,
    D569 §10)."""
    return evex_attr_line(text, "Opmask:", "D567")


def model_mnemonics():
    """The mnemonics the model implements, as a `Model` (D337).  ⚠️ Read from
    the GENERATED coverage table, which CI already fails on if it is stale —
    not from a list here, which would be a copy that drifts.  The silicon split
    is read from `siliconTable`, and the run REFUSES if COVERAGE.md's processor
    section names a different set: two artifacts that must agree are compared,
    never assumed to."""
    path = os.path.join(root, "docs", "COVERAGE.md")
    text = open(path, encoding="utf-8").read()
    lockable = lockable_mnemonics(text)
    # ⭐ V3 (D341): the VEX.128 twins are a THIRD population, published in a section of their
    # own and NOT counted in this census's model. ⭐ D342 (a): they are now read — into the
    # Model's `.vex`, credited on a separately labelled line beside the silicon one, never in (a).
    text, _sep, vtext = text.partition("\n## VEX.128 register twins")
    vex = re.findall(COVROW, vtext, re.M)
    if _sep and not vex:
        print("⛔ VEX: docs/COVERAGE.md has a VEX section and no mnemonic rows in it — refusing, not reading zero")
        sys.exit(2)
    ms = re.findall(COVROW, text, re.M)
    if not ms:
        print("⛔ no mnemonics read from docs/COVERAGE.md; a census with no "
              "model to compare against is not a measurement.")
        sys.exit(2)
    sil = silicon_mnemonics()
    i = text.find(SILICON_SECTION)
    # ⛔ D407: the processor section ENDS at the next heading. This read `text[i:]`, to the end of the file, so every later
    # section's rows were counted as processor rows; D405's twin rows passed only because their mnemonics are siliconTable
    # members, and the D407 section's pshufw (no XMM row) made the check refuse a correct COVERAGE.md.
    _k = text.find("\n## ", i + 1) if i >= 0 else -1
    sect = set(re.findall(COVROW, text[i:_k if _k >= 0 else len(text)], re.M)) if i >= 0 else set()
    if sect != set(sil) or not sil <= set(ms):
        print("⛔ silicon: docs/COVERAGE.md's processor section and `siliconTable` "
              f"disagree — only in COVERAGE.md: {sorted(sect - sil)}; only in "
              f"siliconTable: {sorted(set(sil) - sect)}. Regenerate COVERAGE.md.")
        sys.exit(2)
    msil = mmx_silicon_rows(text)
    # ⛔ D407 (paper's LOW 2 on #214): the section joined the silicon set by BARE name, so a member with a DIFFERENTIAL row
    # elsewhere in COVERAGE.md would have dropped that differential form to (b) silently, and this refused it.
    # ⭐ D411: such a member is now SPLIT (`Model`): its MMX row joins as `mm:<m>` and its bare name stays the differential
    # row's. What still has no meaning is a member with a differential row that is itself an MMX row: two referees for one
    # (mnemonic, %mm) pair. That is what is refused now.
    _j = text.find(MMX_SILICON_SECTION)
    _outside = text if _j < 0 else text[:_j] + text[(text.find("\n## ", _j + 1) if text.find("\n## ", _j + 1) >= 0 else len(text)):]
    _bad = msil & mmx_rows(_outside)
    if _bad:
        print(f"⛔ D407/D411: {sorted(_bad)} are in the processor-refereed MMX section AND have an MMX row elsewhere: two "
              "referees for one (mnemonic, %mm) pair. Refusing.")
        sys.exit(2)
    # ⭐ D449: the T-bound section must be exactly `boundTable`, and no T-bound mnemonic may be a row of any other referee.
    bnd = bound_mnemonics()
    bsect = bound_section_rows(text)
    if bsect != set(bnd) or not bnd <= set(ms):
        print("⛔ D449: docs/COVERAGE.md's T-bound section and `boundTable` disagree — only in COVERAGE.md: "
              f"{sorted(bsect - bnd)}; only in boundTable: {sorted(set(bnd) - bsect)}. Regenerate COVERAGE.md.")
        sys.exit(2)
    _j = text.find(BOUND_SECTION)
    _k = text.find("\n## ", _j + 1)
    _rest = re.findall(COVROW, text[:_j] + text[_k:], re.M)
    _dup = bnd & (set(_rest) | set(sil) | set(vex))
    if _dup:
        print(f"⛔ D449: {sorted(_dup)} are T-bound rows AND rows of another table: two referees for one form. Refusing.")
        sys.exit(2)
    # ⭐ Z1-4 (D485 §3.3): an `evexLaneTable` row must be a VEX.256 row of the model (class A's definition), and never also an
    # EVEX `siliconTable` row (two credits for one AVX-512 instance).
    s256, sevx, evl = silicon256_mnemonics(), silicon_evex_mnemonics(), evex_lane_mnemonics()
    _evl_md = evex_lane_line(open(path, encoding="utf-8").read())
    if _evl_md != evl:
        print(f"⛔ D485: docs/COVERAGE.md's `EVEX lane:` line and `evexLaneTable` disagree — only in COVERAGE.md: "
              f"{sorted(_evl_md - evl)}; only in the table: {sorted(evl - _evl_md)}. Regenerate COVERAGE.md.")
        sys.exit(2)
    _no256 = evl - (set(s256) | set(vex))
    if _no256 or (evl & sevx):
        print(f"⛔ D485: evexLaneTable rows with no VEX.256 row: {sorted(_no256)}; also EVEX siliconTable rows: "
              f"{sorted(evl & sevx)}. Refusing.")
        sys.exit(2)
    # ⭐ Z3-C3 (D525 §1): an EVEX `siliconTable` row has no VEX spelling (class B's and C3's are EVEX-only names), so one
    # that is also a VEX.256 silicon row or a VEX-table row is two referees for one name.
    _evx2 = sevx & (set(s256) | set(vex))
    if _evx2:
        print(f"⛔ D525: EVEX siliconTable rows that are also VEX.256 silicon or VEX-table rows: {sorted(_evx2)}. Refusing.")
        sys.exit(2)
    e128 = evex128_mnemonics()
    _why = evex128_refusal(e128, evex128_line(open(path, encoding="utf-8").read()), sil, s256, sevx, evl, vex)
    if _why:
        print("⛔ D522: " + _why)
        sys.exit(2)
    ebc, erd, kmv, kcm = evex_bcst_mnemonics(), evex_rnd_mnemonics(), kmov_mnemonics(), kcmp_mnemonics()
    ksl, vsb, esa = ksel_mnemonics(), vsib_mnemonics(), evex_sae_mnemonics()
    built = Model(ms, sil, vex, s256, lockable, mmx_line(text), mmx_silicon=msil, mmx_only=mmx_only_rows(text),
                  mmx_split=mmx_split_rows(text) - set(sil), mmx_shift_count=mmx_shift_count_rows(text), bound=bnd,
                  silicon_evex=sevx, evex_lane=evl, evex_128=e128, bound_evex=bound_evex_mnemonics(), evex_bcst=ebc,
                  evex_rnd=erd, kmov=kmv, evex_mask=evex_mask_mnemonics(), kcmp=kcm, ksel=ksl,
                  evex_mstore=evex_mstore_mnemonics(), vsib=vsb, evex_sae=esa)
    _cov = open(path, encoding="utf-8").read()
    _why = evex_bcst_refusal(ebc, evex_bcst_line(_cov), built)
    if _why:
        print("⛔ D556: " + _why)
        sys.exit(2)
    _why = evex_rnd_refusal(erd, evex_rnd_line(_cov), built)
    if _why:
        print("⛔ D557: " + _why)
        sys.exit(2)
    _why = evex_sae_refusal(esa, evex_sae_line(_cov), built)
    if _why:
        print("⛔ D584: " + _why)
        sys.exit(2)
    _why = kmov_refusal(kmv, kmov_line(_cov), built)
    if _why:
        print("⛔ D567: " + _why)
        sys.exit(2)
    _why = evex_mask_refusal(evex_mask_of(built), built)
    if _why:
        print("⛔ D571: " + _why)
        sys.exit(2)
    _why = evex_mask_refusal(evex_mstore_of(built), built)
    if _why:
        print("⛔ D579: " + _why)
        sys.exit(2)
    _why = kcmp_refusal(kcm, kcmp_line(_cov), built)
    if _why:
        print("⛔ D573: " + _why)
        sys.exit(2)
    _why = ksel_refusal(ksl, ksel_line(_cov), built)
    if _why:
        print("⛔ D574: " + _why)
        sys.exit(2)
    _why = vsib_refusal(vsb, vsib_line(_cov), built)
    if _why:
        print("⛔ D581: " + _why)
        sys.exit(2)
    built.evex_low = evex_low_credit(built, evex_low_functions())
    return built

def load_refusals():
    """⭐ Row 328 (D610): [(ok, label, tag)]: `model_mnemonics` itself, run on a copy of the two files it reads: unchanged (the
    control: the same model), then with one plant for each way the two can disagree or one form can have two referees. Every
    plant must be REFUSED (exit 2) in that refusal's own words. On each line and section that must name exactly a table's
    rows, a name is taken off AND one is put on, because a comparison that asks one direction alone passes the other's."""
    import tempfile
    global root
    real, out = root, []
    cov = open(os.path.join(real, "docs", "COVERAGE.md"), encoding="utf-8").read()
    lean = open(os.path.join(real, "X86", "Coverage.lean"), encoding="utf-8").read()
    row1 = re.compile(COVROW + r".*\n", re.M)

    def line(prefix, new):
        m = re.search(r'^%s .*\n' % re.escape(prefix), cov, re.M)
        return cov[:m.start()] + new(m.group(0)) + cov[m.end():]

    def rows(start, stop, new):
        """COVERAGE.md with `new(row)` for each table row between two offsets."""
        return cov[:start] + row1.sub(lambda m: new(m.group(0)), cov[start:stop]) + cov[stop:]

    def first(title):
        return row1.search(cov, cov.index(title))

    def also_main(m, stays):
        """`m`'s row put in the main table too; taken out of its own section unless it `stays`."""
        i = row1.search(cov).start()
        return cov[:i] + m.group(0) + cov[i:m.start()] + (m.group(0) if stays else "") + cov[m.end():]

    def table(name, mn):
        h = f"def {name} : List Row :=\n  [ "
        return lean.replace(h, h + '{ mnemonic := "%s", shapes := "", note := "" }\n  , ' % mn, 1)

    plants = []                                                  # (what, the refusal's words, COVERAGE.md, Coverage.lean)
    for p, tag, tab in (("EVEX lane:", "D485", "evexLaneTable"), ("EVEX 128:", "D522", "evex128Table"),
                        ("EVEX bcst:", "D556", "evexBcstTable"), ("EVEX er:", "D557", "evexRndTable"),
                        ("Opmask:", "D567", "kmovTable"), ("EVEX sae:", "D584", "evexSaeTable"), ("Opmask result:", "D573", "kcmpTable"),
                        ("Opmask select:", "D574", "kselTable"), ("Gathers and scatters:", "D581", "vsibTable")):
        said = f"⛔ {tag}: docs/COVERAGE.md's `{p}` line and `{tab}` disagree"
        none = f"⛔ {tag}: docs/COVERAGE.md has no (or more than one) `{p}` line"
        plants += [(f"a name taken off `{p}`", said, line(p, lambda s: re.sub(r' `[a-z0-9_]+`', "", s, count=1)), lean),
                   (f"a name put on `{p}`", said, line(p, lambda s: s.rstrip("\n") + " `kfoo`\n"), lean),
                   (f"a row put in `{tab}`", said, cov, table(tab, "kfoo")),
                   (f"no `{p}` line", none, line(p, lambda s: ""), lean), (f"two `{p}` lines", none, line(p, lambda s: s + s), lean)]
    for title, what, said in ((SILICON_SECTION, "the processor section", "⛔ silicon: docs/COVERAGE.md's processor section and"),
                              (BOUND_SECTION, "the T-bound section", "⛔ D449: docs/COVERAGE.md's T-bound section and")):
        m = first(title)
        plants += [(f"a row taken off {what}", said, cov[:m.start()] + cov[m.end():], lean),
                   (f"a row moved from {what} to the main table", said, also_main(m, False), lean),
                   (f"a row put in {what}", said, cov[:m.end()] + m.group(0).replace(m.group(1), "kfoo", 1) + cov[m.end():], lean)]
    vex = cov.index("\n## VEX.128 register twins")
    h = "def siliconTable"
    i = lean.index('note := "EVEX.128/256/512', lean.index(h)) + len('note := "')
    plants += [("no table row before the VEX section", "⛔ no mnemonics read", rows(0, vex, lambda s: ""), lean),
               ("no row in the VEX section", "⛔ VEX: ", rows(vex, len(cov), lambda s: ""), lean),
               ("a T-bound row in the main table too", "are T-bound rows AND rows of another table", also_main(first(BOUND_SECTION), True), lean),
               ("a processor-refereed MMX row in the main table too", "⛔ D407/D411: ", also_main(first(MMX_SILICON_SECTION), True), lean),
               ("a lane row with no VEX.256 row", "⛔ D485: evexLaneTable rows with no VEX.256 row: ['kfoo']",
                line("EVEX lane:", lambda s: s.rstrip("\n") + " `kfoo`\n"), table("evexLaneTable", "kfoo")),
               ("an EVEX processor row that is a VEX.256 one too", "⛔ D525: ", cov, lean[:i] + "VEX.256 · " + lean[i:])]

    with tempfile.TemporaryDirectory(prefix="x86lean-census-load-") as tmp:
        at = {"cov": os.path.join(tmp, "docs", "COVERAGE.md"), "lean": os.path.join(tmp, "X86", "Coverage.lean")}
        for f in at.values():
            os.mkdir(os.path.dirname(f))
        # since D571 the load reads the mask sets' generators too: they are here as they stand
        os.mkdir(os.path.join(tmp, "hwprobe"))
        for f in glob.glob(os.path.join(real, "hwprobe", "*.py")) + glob.glob(os.path.join(real, "hwprobe", "*_ops.S")):
            shutil.copy(f, os.path.join(tmp, "hwprobe"))

        def load(c, l):
            for k, x in (("cov", c), ("lean", l)):
                with open(at[k], "w", encoding="utf-8") as fh:
                    fh.write(x)
            buf = io.StringIO()
            try:
                with contextlib.redirect_stdout(buf):
                    return model_mnemonics(), buf.getvalue()
            except SystemExit as e:
                return e.code, buf.getvalue()
        shipped = model_mnemonics()
        try:
            root = tmp
            got, said = load(cov, lean)
            out.append((isinstance(got, Model) and got == shipped and vars(got) == vars(shipped),
                        f"the load of an unchanged copy is the shipped model ({said[:60] or 'nothing printed'})", "load:control"))
            for what, want, c, l in plants:
                got, said = load(c, l)
                out.append(((c, l) != (cov, lean) and got == 2 and want in said,
                            f"the load with {what} -> {got if isinstance(got, int) else 'LOADED'} {said[:60].strip()}", "load:" + what))
        finally:
            root = real
    return out


# ── objdump mnemonic -> roster name ────────────────────────────────────────
CC = ("o no b c nae ae nb nc e z ne nz be na a nbe s ns p pe np po l nge "
      "ge nl le ng g nle").split()
SUFFIXED = {"mov","add","sub","and","or","xor","cmp","test","shl","shr","sar",
            "lea","inc","dec","neg","not","push","pop","adc","sbb","rol","ror",
            "rcl","rcr","bt","bts","btr","btc","xchg","bswap","mul","imul",
            "div","idiv","cmpxchg","xadd","shld","shrd","popcnt","lzcnt",
            "tzcnt","bsf","bsr","blsi","movbe","sarx","shlx","shrx","nop",
            "cmpxchg8b",
            # ⭐ D337: objdump prints these GPR forms with an l/q suffix
            # (`andnl`, `rorxq`, `movntiq`, `adcxq`) and nothing here named
            # them, so their demand read as "not mapped at all" while the model
            # implemented every one.  adcx/adox are differential rows; the rest
            # are `siliconTable` rows and land in the silicon line, not "covered".
            "adcx","adox","mulx","andn","bextr","blsmsk","blsr","bzhi","pdep",
            "pext","rorx","movnti"}
STRING  = {"movs","stos","lods","cmps","scas"}
REPS    = {"rep","repe","repz","repne","repnz"}
EXACT = {
    "retq":"retq", "ret":"retq", "leaveq":"leaveq", "leave":"leaveq",
    "ud2":"ud2", "int3":"int3", "ud1l":"ud1", "ud1q":"ud1", "ud1w":"ud1", "ud1":"ud1", "nop":"nop", "nopw":"nop", "nopl":"nop", "nopq":"nop",
    "cltq":"cltq", "cwtl":"cwtl", "cbtw":"cbtw", "cqto":"cqto",
    "cltd":"cltd", "cwtd":"cwtd",
    "clc":"clc", "stc":"stc", "cmc":"cmc", "cld":"cld", "std":"std", "pushfq":"pushfq", "popfq":"popfq", "cli":"cli", "sti":"sti",
    "rdtsc":"rdtsc", "cpuid":"cpuid", "rdrand":"rdrand", "rdrandw":"rdrand", "rdrandl":"rdrand", "rdrandq":"rdrand", "rdseedw":"rdseed", "rdseedl":"rdseed", "rdseedq":"rdseed",
    "jmp":"jmp", "jmpq":"jmp", "call":"call", "callq":"call",
    "loop":"loop", "loope":"loope", "loopz":"loope",
    "loopne":"loopne", "loopnz":"loopne",
    "jrcxz":"jrcxz", "jecxz":"jecxz",
    "cmpxchg8b":"cmpxchg8b", "cmpxchg16b":None,
    # ⭐ `movabsq $imm64, %r64` IS `mov` IN THE ROSTER.  P2 batch 3 landed it and
    # changed no semantics: `Operand.imm` has carried a full `BitVec 64` since
    # P0, so the form reaches `step` as the shape `movq $imm32, %r64` already
    # did.  Nothing here mapped the mnemonic, so 20,053 instructions of this
    # corpus were counted as a gap the model had already closed.
    "movabsq":"mov", "movabs":"mov",
}

def to_roster(m, ext=None, model=None):
    """objdump mnemonic -> roster name, or None if this tool will not claim it.

    ⭐⭐ `model` IS NOT OPTIONAL POLISH — IT IS THE FIX FOR D98.  Before it, the
    vector half of this mapping was a SECOND HAND-MAINTAINED LIST that had to
    grow every time the roster did, and it never did: `to_roster` returned
    `None` for `movdqa`, `paddd`, `pxor` and nineteen more mnemonics the model
    HAD, so the census reported +0.0% after a batch that added them and went on
    ranking them as the top items of "what the model does NOT cover".  The
    identity rule below is that list, DERIVED: a mnemonic the model names maps
    to itself, and the list cannot go stale because there is no list.

    ⚠️ ORDER MATTERS AND THE DANGEROUS RULE IS LAST.  `movsbl`, `movswq`,
    `movzbl` are the width-changing moves (`movsx`/`movzx`); `movsb`/`movsq` are
    the STRING move.  Stripping a trailing size letter first would turn
    `movsbl` into `movsb` and then into the string `movs` — a different
    instruction the model has, so the census would silently claim it.  The
    width-changing forms are matched BEFORE any suffix stripping.

    ⛔ AND `ext` DECIDES THE ONE COLLISION.  `movq` is TWO instructions: the
    64-bit GPR move (roster `mov`, via the suffix rule below) and the SSE2
    move between an XMM register and a GPR or memory (roster `movq`, a P2
    batch-5 row).  Resolving it by mnemonic alone must pick one and be wrong
    about the other, so the operand's register file — already classified once,
    by `isa_bucket`, and passed in here as `ext` rather than re-read from the
    operand string — settles it.  A second reading of the operands would be a
    second rule that can disagree with the first.

    ⚠️ ORDER MATTERS AND THE DANGEROUS RULE IS LAST.  `movsbl`, `movswq`,
    `movzbl` are the width-changing moves (`movsx`/`movzx`); `movsb`/`movsq` are
    the STRING move.  Stripping a trailing size letter first would turn
    `movsbl` into `movsb` and then into the string `movs` — a different
    instruction the model has, so the census would silently claim it.  The
    """
    # ⭐ the vector spelling wins where the operands ARE vector: see `ext` above.
    # ⚖️ D337: the MAPPING's vocabulary is every implemented mnemonic
    # (`names_of`), silicon-refereed ones included; whether the mapped name is
    # COVERED is `_decide`'s question, and it asks the differential set alone.
    if model is not None and ext in XMM_EXT and (m in names_of(model) or m in vex_of(model)):
        return m
    # ⭐ D402: the MMX register file joined the model, so an `%mm` spelling of a name the model has maps to
    # itself. Without this rule `movq %mm1, %mm0` fell to the suffix rule below and mapped to `mov`, the GPR
    # move: the docstring's two-instruction `movq` collision, with a third member.
    # ⛔ AND ONLY these: for an `%mm` spelling the MMX set is the WHOLE answer. The identity rule further down
    # would map `paddw %mm1, %mm0` to the XMM `paddw` row, which has no MMX form; it is unclaimed (None), so it
    # is counted in scope and NOT covered.
    # ⭐ D405: and a TWIN (an MMX row of a `siliconTable` mnemonic) maps to its own name, never the bare one.
    # ⭐ D406: no roster row had a register- or memory-count MMX shift, so nothing mapped here.
    # ⭐ D416: a row modelled at BOTH count shapes maps to its bare name (differential: x86isa dispatches these, D416 §6);
    # every other member of the bucket stays unmapped. A plain set (no attribute) maps nothing, as before.
    if ext == MMX_SHIFT_COUNT:
        return m if m in getattr(model, "mmx_shift_count", ()) else None
    if model is not None and ext == "MMX (mm)":
        if m not in mmx_of(model):
            return None
        if mm_twin(m) in mmx_twins_of(model):
            return mm_twin(m)
        # ⭐ D411: a SPLIT member's MMX row is processor-refereed under its own name; its bare name is the XMM row's.
        return mm_twin(m) if m in getattr(model, "mmx_split", ()) else m
    # ⭐ D344 (V6): every VEX-table row is also modelled at VEX.256, so a `%ymm` spelling that IS a VEX-table
    # row maps to itself. A legacy name never does: no legacy SSE form names a YMM register.
    if model is not None and ext == YMM and m in vex_of(model):
        return m
    # ⭐ D369: D342's rule at `AVX (state)`: `vzeroupper` is a VEX-table row (a VEX-only one), so it maps to itself there.
    if model is not None and ext == AVX_STATE and m in vex_of(model):
        return m
    # ⭐ Z1-4 (D485): an `evexLaneTable` row at `AVX-512 (register file)` maps to itself, as a VEX-table row does at YMM
    # (D344). Its siliconTable members already map there through the identity rule below; its 16 VEX-table members are not
    # in `names_of`, so without this rule they read UNMAPPED and `_decide` never reaches its EVEX rule (selftest, red first).
    if model is not None and ext == AVX512_REG and m in evex_lane_of(model):
        return m
    # ⭐ Z4-B (D556 §6): an `evexBcstTable` row at `AVX-512 (broadcast, unmasked)` maps to itself, for the same reason: its
    # five lane members (vandpd, vandps, vpaddd, vpaddq, vpsubd) are VEX-table rows, not in `names_of`, and would read
    # UNMAPPED there. ⛔ D557 §7: this comment said "nine" until a census of `names_of` read five.
    if model is not None and ext == AVX512_BCST and m in evex_bcst_of(model):
        return m
    # ⭐ Z2-1 (D567 §7): a `kmovTable` row at `AVX-512 (opmask register instruction)` maps to itself. No kmov is in
    # `names_of` (it has no main-table row), so without this rule every one reads UNMAPPED, and the suffix rule below
    # must never see one (`kmovw` would strip to `kmov`).
    if model is not None and ext == AVX512_KREG and m in kmov_of(model):
        return m
    # ⭐ Z2-3a (D571 §10): a set BW-W mnemonic at `AVX-512 (masked, register destination)` maps to itself, for Z4-B's reason:
    # its lane members (vpaddb, vpsubb, vpshufb, …) are VEX-table rows, not in `names_of`, and would read UNMAPPED there.
    if model is not None and ext == AVX512_MASK and m in evex_mask_of(model):
        return m
    # ⭐ Z2-3b (D579 §6): a set CA mnemonic at `AVX-512 (masked, memory destination)` maps to itself, for the same reason: its
    # lane members (vmovaps, vmovups) are VEX-table rows, not in `names_of`.
    if model is not None and ext == AVX512_MSTORE and m in evex_mstore_of(model):
        return m
    # ⭐ Row 288 (D580 §3): and a mnemonic credited at registers 0-15 maps to itself there, for the same reason: vpaddb and its
    # kin are VEX-table rows, not in `names_of`. None of the bucket's demand today needs this rule (all 20 mnemonics are names
    # the model has); the red probe showed the first arms could not see it go, and `class:vpaddb` is the one that can.
    if model is not None and ext == AVX512_NONEW and m in evex_low_of(model):
        return m
    # ⭐ Z2-4a (D573 §9): a `kcmpTable` row at `AVX-512 (result into a mask)` maps to itself: most rows (vptestnmb, vpcmpltub,
    # vpmovb2m, …) are in no table but this one, so without this rule they read UNMAPPED there.
    if model is not None and (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(m))) and m in kcmp_of(model):
        return m
    # ⭐ Z2-5a (D574 §8): a `kselTable` row at the masked bucket (a blend) or the mask-into-a-vector bucket (F7) maps to itself:
    # no row is in any other table, so without this rule every one reads UNMAPPED there.
    if model is not None and m in ksel_of(model) and (ext == ksel_bucket(m) or (ext == AVX512_BCST and takes_bcst(m))):
        return m
    # ⭐ Z2-7 (D581 §6): a `vsibTable` row in its one bucket maps to itself: the scatters and three gathers are in no other table,
    # so without this rule they read UNMAPPED there.
    if model is not None and m in vsib_of(model) and ext == vsib_bucket(m):
        return m
    # ⚠️ Z4-R (D557 §7) needs no rule here: all 20 `evexRndTable` rows are `siliconTable` rows, so the identity rule below
    # maps them. A rule added here was DEAD CODE, found by `census_redprobe.py` (its mutation changed nothing), and removed,
    # as D345's was. A future member outside `names_of` reads UNMAPPED, and model load REFUSES it (`evex_rnd_refusal`).
    # ⚠️ D345 (V7) needs no rule here: a `%ymm` spelling of a siliconTable mnemonic already maps to itself through
    # the identity rule below (a name the model has), and `_decide` decides its class. A branch added here was
    # dead code, found by `census_redprobe.py` (its mutation changed nothing), and removed.
    if m in EXACT:
        return EXACT[m]
    # the width-changing moves: movs/movz + src width + dst width
    g = re.fullmatch(r"mov([sz])([bwl])([wlq])", m)
    if g:
        return "movsx" if g.group(1) == "s" else "movzx"
    if m == "movslq":
        return "movsx"
    # jcc / setcc / cmovcc families
    for pre, name in (("j","jcc"), ("set","setcc"), ("cmov","cmovcc")):
        if m.startswith(pre):
            rest = m[len(pre):]
            if rest in CC:
                return name
            if name != "jcc" and rest[:-1] in CC and rest[-1] in "bwlq":
                return name
    # the string group, with or without a size letter
    g = re.fullmatch(r"(movs|stos|lods|cmps|scas)([bwlq])?", m)
    if g and g.group(1) in STRING:
        return g.group(1)
    if m in REPS:
        return {"repz":"repe","repnz":"repne"}.get(m, m)
    # ordinary size suffixes, only onto a base the roster actually names
    if m[:-1] in SUFFIXED and m[-1] in "bwlq":
        return m[:-1]
    if m in SUFFIXED:
        return m
    # ⭐⭐ THE IDENTITY RULE, LAST AND DERIVED FROM THE MODEL (D98).  Every rule
    # above is a REWRITE — objdump's spelling differs from the roster's — and
    # each is written out because getting one wrong claims a form nobody
    # executed.  What was missing was the case where the two spellings AGREE,
    # which is every SSE mnemonic the model has ever gained.  It fires last, so
    # no rewrite above can be overridden by it, and it claims nothing the model
    # does not name.
    if model is not None and m in names_of(model):
        return m
    return None

# ⭐ D386: `_` is part of a mnemonic. AVX's compare pseudo-ops are spelled `vcmplt_oqpd`, `vcmpnle_uqps`, …, and with
# `[a-z0-9.]*` the key stopped at the `_` (`vcmplt`) and the rest of the mnemonic became an operand (158 in glibc).
# ⭐ D528 (row 232): LLVM objdump prints a PSEUDO-PREFIX field (`{vex}`, and the `{…}` family: `{evex}`, `{vex3}`, `{disp32}`,
# …) before the mnemonic where two encodings share one (AVX-VNNI's VEX `vpdpwssd` prints `{vex}`, its EVEX twin bare). The
# mnemonic used to have to start [a-z], so such a line matched nothing and was DROPPED from every bucket and from `total`,
# silently. The field is SKIPPED, never keyed: the BYTES decide the encoding (`raw_split`, D385), as for every line.
INSN_RE = re.compile(r"^\s*([0-9a-f]+):\s+(?:\{[a-z0-9]+\}\s+)*([a-z][a-z0-9._]*)\s*(.*)")
# ⛔⛔ TWO WAYS A MNEMONIC-LEVEL CENSUS OVER-CLAIMS, BOTH MEASURED RATHER THAN
# FOOTNOTED.  This tool maps an objdump MNEMONIC to a roster name, but the model
# covers FORMS -- so an instruction whose mnemonic the model has can still be
# one the model cannot execute:
#   * `movq %xmm0, %rax` is spelled `movq` and moves a VECTOR register.  Measured
#     before this rule existed: 0.636% of cc1 and 0.121% of glibc, every one of
#     them `movq`.
#   * `mov %fs:0x28, %rax` -- the stack-protector load in most compiled
#     functions -- carries a SEGMENT PREFIX, and `Ea` had no segment field
#     because segmentation was out of scope by declaration.  Measured: 0.244% of
#     cc1, 2.655% of glibc, 0.802% of the kernel.
#
# ⛔⛔ AND BOTH OF THOSE SENTENCES ARE NOW HISTORY, WHICH IS THE OTHER HALF OF
# D98.  This paragraph read "Both now count as NOT COVERED" for twenty-two
# batches after both stopped being true: P2 batch 1 put the FS/GS base on `Ea`
# and P2 batch 5 gave the model `movq` between an XMM register and a GPR.  The
# rules those sentences describe went on excluding both forms — 76,591 and
# 33,839 instructions of this corpus — and the prose went on explaining why
# that was rigorous.  ⇒ 🔑 A JUSTIFICATION OUTLIVES THE CONDITION IT WAS TRUE
# OF, and it reads as a reason not to look.  What is true now is decided by
# `EXT_SCOPE`, which is a partition rather than a paragraph, and by the rules
# half of the staleness stamp, which moves when it moves.
#
# ⚠️ THEY DO NOT MAKE THE NUMBER EXACT, AND THE LIMIT IS STATED IN THE
# GENERATED DOCUMENT: an addressing mode or operand shape the model lacks is
# still counted as covered if the mnemonic matches.  What is claimed here is an
# UPPER BOUND on form-level coverage, and these two rules move it toward the
# truth rather than to it.
# ⛔⛔ AND `%mm0`-`%mm7` WERE MISSING FROM THIS PATTERN UNTIL THE ASSEMBLY
# COLUMN CLASS ARRIVED (the Captain's 09/03 16:5x word).  `%[xyz]mm` does not
# match `%mm0` — the `%` must be followed by `x`, `y` or `z` — so every MMX
# instruction whose objdump mnemonic happens to map to a roster name was counted
# as COVERED.  `movq %mm0, %mm3` is spelled `movq`, maps to `mov`, and this model
# has no MMX register file at all.
# ⚠️ IT WAS SILENT ON THE OLD CORPUS AND LOUD ON THE NEW ONE: `%mm[0-7]` occurs
# 0 times in glibc and 0 times in cc1 (x86-64 compilers do not emit MMX), and
# 15 690 times in libx264 and 421 in libvpx.  A gap in a declared exclusion list
# is invisible in a corpus that does not exercise it, and the direction it falls
# is the flattering one ([[feedback-a-declared-list-inherits-its-default]]).
VECTOR_RE  = re.compile(r"%[xyz]mm|%mm[0-7]\b|%k[0-7]\b|%st")
# ⛔ ONLY `%fs:` AND `%gs:` ARE SEGMENT OVERRIDES IN 64-BIT MODE.  The first
# version of this rule matched all six, and the output said so: `nop (segment
# operand)` was the 2nd-ranked "uncovered" mnemonic in three of the four
# columns, and `rep (segment operand)` the 7th in the kernel.  Neither is a
# segment access.  The canonical multi-byte NOP is spelled `nopw %cs:0x0(...)`,
# and a string op's destination is architecturally `%es:(%rdi)` -- notation, not
# an override.  In long mode CS/DS/ES/SS are ignored for address computation;
# FS and GS are the two that are not.
# ⇒ 🔑 AN OVER-BROAD EXCLUSION IS AN UNDER-CLAIM, AND AN UNDER-CLAIM IN A
# COVERAGE NUMBER LOOKS LIKE RIGOUR.  It was found by READING the ranked list
# the tool prints, which is the only reason the list is printed.
SEGMENT_RE = re.compile(r"%(?:fs|gs):")
# ⛔⛔ AND `int3` IN A RUN IS PADDING, NOT CODE.  The first kernel column read
# "covered 40.7%" -- and `int3` was 58.19% of it, 3.88 million of them.  0xCC is
# the inter-function padding byte, and a disassembler reports a run of them as
# instructions because that is what the bytes decode to.  A number that would
# have gone into a fork decision for the Captain was, in the majority, filler.
# ⇒ 🔑 A DISASSEMBLER HAS NO CONCEPT OF "NOT CODE", so a static census must
# supply one, and the one it supplies has to be stated.  A run of two or more
# consecutive `int3` is counted as PADDING and excluded from the denominator; a
# LONE `int3` is a real breakpoint and is counted.
#
# ⛔⛔ AND `lock` IS PRINTED ON ITS OWN LINE, which was costing the census twice
# over.  objdump renders a LOCK-prefixed instruction as two lines --
# `lock` at one address and `incl 0x34(%rcx)` at the next -- so a naive counter
# scores the prefix as an instruction (it is not) AND scores the instruction it
# prefixes as COVERED (it is not: this model has no LOCK, which is exactly why
# D25 declines `xchg` at memory).  9 029 of them in the kernel, 0.32%, in the
# direction that flatters.  A `lock` line now marks the NEXT instruction
# out-of-scope and is not itself counted.

# ══════════════════════════════════════════════════════════════════════════
# ⭐⭐ THE HAND-WRITTEN-ASSEMBLY COLUMN CLASS (the Captain, 09/03 16:5x).
#
# His words: *"we should look at code that is written in assembly, I believe
# VLC has a lot of it."*  Compiler output and hand-written assembly are TWO
# DEMANDS, and pooling them hides the second: hand-written codec kernels are
# SIMD in forms no compiler emits, so a census that averages them into cc1 and
# coreutils reports a coverage number for a corpus nobody writes.
#
# ⛔⛔ THE ATTRIBUTION IS PER FUNCTION AND IT GETS TWO INDEPENDENT ROUTES,
# because a single route here is a declared list whose every gap falls the same
# way ([[feedback-a-declared-list-inherits-its-default]]):
#
#   THE NAME ROUTE — the symbol carries an ISA token as a `_`-delimited
#   component (`_sse2`, `_ssse3`, `_avx2`, `_avx512icl`, `_mmxext`, `_xop`,
#   `_fma3`).  This is the convention ffmpeg, x264, dav1d and libvpx all use for
#   their nasm entry points.  Its blind spot is a nasm function with NO ISA
#   suffix, which reads as compiler output.
#
#   THE BODY ROUTE — the function's own instructions: PACKED-SIMD density at or
#   above 50% over at least 8 instructions.  Its blind spot is hand-written
#   GPR-only assembly (`rep movsb` variants), and its false positive is a C
#   function doing nothing but scalar double arithmetic — which is why the
#   packed test EXCLUDES the scalar `…ss`/`…sd` forms and the GPR↔xmm transfers.
#
# ⇒ 🔑 THE TWO ROUTES ARE PUBLISHED AS A CONFUSION MATRIX, NOT COLLAPSED INTO A
# NUMBER.  The agreement cells are the split; the two disagreement cells are the
# measurement of what each route's blind spot costs, and they are printed with
# their top symbols so a reader can look ([[feedback-two-readings-are-not-two-witnesses]]).
#
# ⛔ AND THE CONTROLS RIDE IN THE SAME RUN, PRE-REGISTERED BEFORE THE CORPUS WAS
# DOWNLOADED: `cc1` must read ~0% hand-written (a C++ compiler's own binary) and
# `glibc` must read substantially hand-written (its ifunc string/memory variants
# are exactly this pattern).  A codec column's number means nothing if those two
# do not come out that way ([[feedback-a-probe-must-create-its-condition]]).
#
# ⛔⛔ THE DISTRO BINARIES ARE STRIPPED, AND THAT NEARLY KILLED THE NAME ROUTE
# SILENTLY.  `objdump -d` prints `<sym>:` headers from `.dynsym`, which holds
# only EXPORTED symbols: measured on this corpus, ISA-suffixed names among them
# = 0 in every column, glibc and dav1d included, while libdav1d's `.symtab` (via
# its dbgsym package) carries 2 780 function symbols of which 1 808 are
# ISA-suffixed.  Shipping the name route against `.dynsym` would have printed
# "0% hand-written" for every codec column — a green that is an instrument
# failure wearing a result's clothes.  So symbols come from the DEBUG files,
# matched to each binary BY BUILD-ID, and a column whose binaries have no
# symbol map is reported as UNATTRIBUTED rather than counted as compiler output.
# ⇒ 🔑 A ROUTE THAT CANNOT SEE ITS SUBJECT REPORTS THE DEFAULT, AND THE DEFAULT
# LOOKS LIKE AN ANSWER.

ISA_COMPONENT = re.compile(
    r"^(mmx[a-z0-9]*|sse[0-9]*[ab]?|ssse3|avx512[a-z0-9]*|avx2|avx|xop|"
    r"fma[34]?|3dnow[a-z]*|aes|pclmul)$")

def name_route(sym):
    """symbol name -> 'A' (hand-written) or 'C'.  Component-EXACT, never a
    substring: `sse` must be its own `_`-delimited component, so a C function
    with `assert` in its name cannot be captured by it."""
    for comp in re.split(r"[._@]", sym):
        if ISA_COMPONENT.match(comp):
            return "A"
    return "C"

SCALAR_FP = re.compile(r"(ss|sd)$")
# ⛔ D260 (QUEUE PACKED-SCALAR-CONV): `(ss|sd)$` is a rule about SPELLING, and a
# scalar conversion's spelling ends wherever its SUFFIX puts it — `cvtsi2sdl`,
# `cvttsd2si`, `cvtss2si`.  Only the bare `cvtsi2sd` matched, and it was the
# only spelling an arm tested.  Every other one counted as packed SIMD and
# pulled its function body toward the hand-written route.  This names the
# scalar conversions by MEANING: a scalar source or destination on each side.
SCALAR_CONV = re.compile(r"v?(cvtt?s[sd]2si|cvtsi2s[sd])[lq]?")
XFER = {"movd", "movq", "movl", "vmovd", "vmovq"}

def is_packed(mn, ops):
    """PACKED SIMD, as distinct from 'touches a vector register'.

    ⚠️ THE DISTINCTION IS THE WHOLE POINT.  A C function doing double-precision
    arithmetic is 100% `%xmm` and 0% packed — `addsd`, `mulsd`, `cvtsi2sd` are
    SCALAR floating point in a vector register.  Counting those as SIMD would
    make every math-heavy C function read as hand-written assembly."""
    if re.search(r"%zmm|%ymm|%mm[0-7]\b|%k[0-7]\b", ops):
        return True
    if "%xmm" not in ops:
        return False
    if SCALAR_FP.search(mn) or SCALAR_CONV.fullmatch(mn) or mn in XFER:
        return False
    return True

BODY_MIN_INSNS = 8
BODY_PACKED_FRACTION = 0.5

def body_route(n_insns, n_packed):
    if n_insns < BODY_MIN_INSNS:
        return "C"
    return "A" if n_packed / n_insns >= BODY_PACKED_FRACTION else "C"

# ── ISA-extension buckets for the uncovered mnemonics ──────────────────────
# ⛔ THE VECTOR BUCKETS ARE COMPUTED FROM THE OPERANDS, NOT DECLARED.  Register
# width is what a Lean model has to pay for, and it is readable off every line,
# so those buckets have no list to fall out of.  Only the GPR extensions need a
# table — and that table's default is a PRINTED `unclassified` bucket with its
# top entries, never a silent fold into "other".
GPR_EXT = {
    "popcnt": "POPCNT", "lzcnt": "LZCNT", "tzcnt": "BMI1",
    "andn": "BMI1", "bextr": "BMI1", "blsi": "BMI1", "blsmsk": "BMI1",
    "blsr": "BMI1",
    "bzhi": "BMI2", "mulx": "BMI2", "pdep": "BMI2", "pext": "BMI2",
    "rorx": "BMI2", "sarx": "BMI2", "shlx": "BMI2", "shrx": "BMI2",
    "crc32": "SSE4.2",
    "endbr64": "CET-IBT", "endbr32": "CET-IBT",
    "movbe": "MOVBE", "adcx": "ADX", "adox": "ADX",
    "rdtsc": "TSC", "rdtscp": "TSC", "xgetbv": "XSAVE", "xsave": "XSAVE",
    "xrstor": "XSAVE", "cmpxchg16b": "CMPXCHG16B", "pause": "SSE2 (pause)",
    "prefetcht0": "PREFETCH", "prefetcht1": "PREFETCH",
    "prefetcht2": "PREFETCH", "prefetchnta": "PREFETCH",
    "sfence": "SSE (fence)", "lfence": "SSE2 (fence)", "mfence": "SSE2 (fence)",
    "movnti": "SSE2 (nt store)", "rdrand": "RDRAND", "rdseed": "RDSEED",
    "bswap": "486", "cpuid": "CPUID", "syscall": "SYSCALL",
    # ⚠️ operand-free AVX state instructions: the width rules cannot see them,
    # because there are no operands to read a width off.
    "vzeroupper": "AVX (state)", "vzeroall": "AVX (state)",
    "vzeroupperq": "AVX (state)",
    # ⚠️ D259: the MXCSR load/store names only a MEMORY operand, so the width
    # rules file it under "GPR/other" too.  It is SSE STATE, the same shape as the
    # AVX state row above; since B0 (D267) `Cpu` holds that state, so it is in scope.
    "ldmxcsr": "SSE (MXCSR state)", "stmxcsr": "SSE (MXCSR state)",
    "vldmxcsr": "SSE (MXCSR state)", "vstmxcsr": "SSE (MXCSR state)",
}

# ── operand-silent instructions: the register file is in the MNEMONIC ─────
# ⛔⛔ D259 (QUEUE CENSUS-SILENT-OPERANDS).  `isa_bucket` reads the register file
# off the operand TEXT, and three families name none there: `emms` (no
# operands), x87 forms that load from or store to MEMORY or take no operands
# (`fldl (%rax)`, `fnstsw %ax`, `fld1`), and a float->int conversion whose
# source is MEMORY (`cvttsd2si (%rbx),%eax`).  All of them fell to "GPR/other".
# Measured on the committed census at 35c5c15: that bucket's uncovered demand
# was 218 instructions over 16 mnemonics, and NOT ONE was a GPR form; the 32
# `cvtts*` among them were the reason sub-group A′ was priced at 898 and not 930.
# ⚠️ WHAT IT MOVED WAS ATTRIBUTION, NOT COVERAGE: every one of the 218 reads
# `unmapped` in `_decide`, so the scope flag was never consulted for them.
# ✅ THE RULE BELOW RUNS ONLY WHERE THE OPERAND RULE HAS NOTHING TO READ — it is
# consulted after every register test, so an instruction that names `%st`,
# `%mm`, `%xmm` or wider is bucketed exactly as before.
# ⛔ THE x87 SET IS AN EXPLICIT LIST (SDM Vol. 1 ch. 8, the x87 FPU instruction
# set), NEVER AN `f` PREFIX: `fxsave` saves x87 AND SSE state and is not a stack
# form, and a prefix rule would also capture any future `f…` GPR mnemonic.
# ⚠️ WHAT STAYS IN "GPR/other", DECLARED: the whole-state saves (`fxsave`,
# `fxrstor`, `xsavec`, `xrstors64` …) name no single register file, and the
# system and CET forms (`hlt`, `rdsspq`, `rdpkru`, `xtest` …) are not a register
# file this census partitions by.  The MXCSR load/store is a `GPR_EXT` row.
X87_BARE = frozenset("""
    f2xm1 fabs fchs fclex fnclex fcos fdecstp fincstp finit fninit fld1 fldl2t
    fldl2e fldlg2 fldln2 fldpi fldz fnop fpatan fprem fprem1 fptan frndint fscale fsin
    fsincos fsqrt ftst fxam fxtract fyl2x fyl2xp1 fcompp fucompp wait fwait
    ffree ffreep fxch fucom fucomp fucomi fucomip fcomi fcomip
    fcmovb fcmove fcmovbe fcmovu fcmovnb fcmovne fcmovnbe fcmovnu
    fldcw fldenv fnstcw fstcw fnstenv fstenv fnstsw fstsw fnsave fsave frstor
    fbld fbstp faddp fsubp fsubrp fmulp fdivp fdivrp
""".split())
# the forms that take a SIZED memory operand, which AT&T spells with a suffix:
# `s` (float32 / int16), `l` (float64 / int32), `t` (float80), `ll` (int64)
X87_SIZED = frozenset("""
    fld fst fstp fadd fsub fsubr fmul fdiv fdivr fcom fcomp
    fild fist fistp fisttp fiadd fisub fisubr fimul fidiv fidivr ficom ficomp
""".split())
X87_SUFFIXES = ("ll", "s", "l", "t")
MMX_SILENT = frozenset({"emms"})
_SILENT_CVT_RE = re.compile(r"(v?)cvtt?s[sd]2si[lq]?")

def silent_operand_bucket(mn):
    """The bucket an instruction's MNEMONIC names, for the families whose
    operands may name no register file; `None` for everything else."""
    if mn in MMX_SILENT:
        return "MMX (mm)"
    m = _SILENT_CVT_RE.fullmatch(mn)
    if m:
        return "VEX-128 (v… xmm)" if m.group(1) else "SSE-legacy (xmm)"
    if mn in X87_BARE or mn in X87_SIZED:
        return "x87 (st)"
    for suf in X87_SUFFIXES:
        if mn.endswith(suf) and mn[:-len(suf)] in X87_SIZED:
            return "x87 (st)"
    return None

# the closed domain the staleness stamp hashes the bucket rule over (see
# `model_stamp`): every silent spelling, plus operand shapes of every register
# file, so a change to ANY branch of `isa_bucket` over these names moves it
_SILENT_DOMAIN = (MMX_SILENT | X87_BARE | X87_SIZED
                  | {b + s for b in X87_SIZED for s in X87_SUFFIXES}
                  | {v + "cvt" + t + "s" + f + "2si" + w
                     for v in ("", "v") for t in ("", "t") for f in "sd"
                     for w in ("", "l", "q")})
# D260: every spelling `SCALAR_CONV` names, so the stamp sees the packed rule on each
_SCALAR_CONV_DOMAIN = {v + c + w for v in ("", "v")
                       for c in ("cvtss2si", "cvtsd2si", "cvttss2si", "cvttsd2si",
                                 "cvtsi2ss", "cvtsi2sd")
                       for w in ("", "l", "q")}
_BUCKET_PROBE_OPS = ("", "(%rbx)", "(%rbx),%eax", "%ax", "%rax, %rbx",
                     "%xmm0,%eax", "%mm1, %mm0", "%st(1)", "%ymm0, %ymm1",
                     "%zmm0, %zmm1", "%fs:0x28, %rax",
                     # ⭐ Z2-4a (D573 §10): a k destination and a write-masked vector destination, so a change to the result
                     # or the masked bucket's predicate moves `rules=` (no probe ended in `%k` or carried `{%k1}` before)
                     "%zmm1, %zmm2, %k1", "%zmm1, %zmm2, %zmm3 {%k1}",
                     # ⭐ Z2-5a (D574 §8): a k source into a vector destination, so a change to the mask-into-a-vector
                     # bucket's predicate moves `rules=` (no probe began with a k register before)
                     "%k1, %zmm1",
                     # ⭐ Z2-3b (D579 §6): a write-masked memory destination, for the masked-store bucket's predicate
                     "%zmm1, (%rbx) {%k1}",
                     # ⭐ Z2-12 (D589): each modifier under a write mask, for the three masked-modifier buckets' predicate
                     "{rn-sae}, %zmm1, %zmm2, %zmm3 {%k1}", "{sae}, %zmm1, %zmm2 {%k1}", "(%rbx){1to16}, %zmm2, %zmm3 {%k1}",
                     # ⭐ Z2-13 (D592): a broadcast into a mask, for the broadcast result bucket's predicate
                     "(%rbx){1to16}, %zmm1, %k1",
                     "(%eax,%ecx)",        # ⭐ D599: and an address of 32-bit registers
                     "%cr3, %rax")        # ⭐ D606: and a move of a control register

# ⭐ D367: the LOCK bucket's name, ONE spelling, so `_decide` and `isa_bucket` cannot drift apart.
LOCK_BUCKET = "LOCK prefix (P2 addition 2)"
# ⭐ D599: an address computed at 32 bits (the `67` prefix). `Ea` (X86/Syntax.lean) holds 64-bit registers and `Ea.offset` never cuts its sum, so no model form says it, whatever the
# mnemonic. Read from the operand text: a 32-bit register as the base, or as the index, inside the parentheses. LLVM's annotation (` # …`) is not an operand.
ADDR32 = "32-bit address size (67)"
_R32 = r"%(?:e(?:[abcd]x|[sd]i|[bs]p|ip|iz)|r(?:[89]|1[0-5])d)\b"
# ⭐ D606: an operand that IS a segment, control or debug register. `Operand` (X86/Syntax.lean) has none of them, whatever the mnemonic; `%fs:` before an address is an override and not an operand.
SYSREG = "system register operand"
SYSREG_RE = re.compile(r"%(?:[cdefgs]s|cr\d+|d[br]\d+)\b(?!:)")
OPERAND_TEXT = re.compile(r"#.*|<[^>]*>")      # what objdump adds to the operands: LLVM's annotation, and a branch's `<symbol>` (D618)
ADDR32_RE = re.compile(r"\(\s*(?:%s|(?:%%\w+)?\s*,\s*%s)" % (_R32, _R32))
MMX_SILICON_SECTION = "## MMX forms refereed by a processor (D407)"

# ⭐ D406: the MMX shifts are modelled by IMMEDIATE count only (`0F 71/72/73 ib`). Their register and memory count forms
# (`0F D1-D3 / E1-E2 / F1-F3`) are NOT modelled, so they must NOT be credited by the `%mm` identity rule.
# ⛔ D406 §1 also said x86isa has no handler for them ("no opcode dispatches it"). FALSE (D416 §6): the listing at the pin
# wires all eight to `X86-PS{RL,RA,LL}-MM/M64-MMX`, so they are a DIFFERENTIAL item. Under the `MMX (mm)` bucket they were:
# the D406 census read +2,822 covered where +2,671 was predicted, the difference being exactly these 151.
MMX_SHIFT_COUNT = "MMX shift, register/memory count (D406)"
_MMX_SHIFT_RE = re.compile(r"ps(ll|rl|ra)[wdq]")

# ⭐ Z1-1 (D482): THE AVX-512 BUCKET IS SPLIT BY WHAT THE INSTRUCTION NEEDS, because `_decide` rules on a (mnemonic,
# bucket) PAIR and never sees an operand: one bucket made a masked `vmovdqa32 … {%k1}` and an unmasked one the same
# cell, so crediting wave Z1's forms by mnemonic would have credited their masked spellings (wave Z2's) too. Every name
# begins `AVX-512 (`, so a consumer that tests the prefix keeps working. The predicates are D450 §3's scan's, unchanged.
AVX512_REG = "AVX-512 (register file)"
AVX512_NONEW = "AVX-512 (EVEX, no new state)"
AVX512_FEAT = "AVX-512 (opmask, broadcast or rounding)"
# ⭐ Z4-B (D556 §6): an UNMASKED embedded broadcast (`{1toN}`, no `%k`, no `sae}`) is split out of AVX512_FEAT, for the
# reason Z1-1 split the bucket: `_decide` rules on a (mnemonic, bucket) pair, so crediting set BR's broadcast forms in
# AVX512_FEAT would have credited their masked spellings (Z2's) too. FEAT keeps its name: every member still has an opmask,
# a broadcast (a masked one) or a rounding/SAE token. The predicate is D450 §3's unmasked-broadcast count's (679).
AVX512_BCST = "AVX-512 (broadcast, unmasked)"
# ⭐ Z4-R (D557 §7): and an UNMASKED embedded rounding (`{rn-sae}`, `{rd-sae}`, `{ru-sae}`, `{rz-sae}`; no `%k`), for the same
# reason. A masked rounding stays in FEAT.
AVX512_RND = "AVX-512 (embedded rounding, unmasked)"
# ⭐ Z2-8 (D584): and an UNMASKED `{sae}` ALONE (no rounding control, no `%k`), for the same reason: in FEAT its credit would have
# credited a masked `{sae}` and a masked broadcast of the same mnemonic. A `{sae}` compare into a mask is in the result bucket
# (D585). The predicate is D558 §1's scan's (71 uses over 14 mnemonics, every one glibc's and a register form).
AVX512_SAE = "AVX-512 (suppress all exceptions, unmasked)"
_AVX512_ER = re.compile(r"\{r[nduz]-sae\}")
# ⭐ Z2-1 (D567 §7): and the OPMASK REGISTER INSTRUCTIONS (a `k` mnemonic with a `%k` operand: kmov, kand, kortest, kshift,
# …), split out BEFORE the mask test, for the same reason: `_decide` rules on a (mnemonic, bucket) pair, and crediting kmov in
# AVX512_FEAT would have put a k-register instruction and a masked vector instruction in one cell. The predicate is AKV
# F1's and D567 §1's scan's (1,553 instructions over 34 mnemonics). It needs the MNEMONIC: `vpcmpeqd …,%k1` names a `%k`
# and is a vector compare, which stays in FEAT.
AVX512_KREG = "AVX-512 (opmask register instruction)"
_AVX512_K = re.compile(r"%k[0-7]")
# ⭐ Z2-3a (D571 §10): and the MASKED forms whose destination is a vector register (merge or zero), split out of AVX512_FEAT
# for the same reason: `_decide` rules on a (mnemonic, bucket) pair, so crediting set BW's masked forms in AVX512_FEAT would
# have credited the masked stores, broadcasts and roundings in the same cell. FEAT keeps every other member: a masked
# broadcast or rounding, a `{sae}` (a masked store left for its own bucket at D579, a compare into a mask at D573, `vpmovm2*`
# at D574). The predicate is D571 §1's scan's cut.
AVX512_MASK = "AVX-512 (masked, register destination)"
_AVX512_KMASK = re.compile(r"\{%k[1-7]\}")
_AVX512_VREG = re.compile(r"%[xyz]mm([0-9]|[12][0-9]|3[01])")
# ⭐ Z2-4a (D573 §9): and the RESULTS INTO A MASK, a non-k mnemonic whose destination (its last operand) is a k register
# (vpcmp[u]*, vpcmpeq*/gt*, vptestm*/vptestnm*, vpmov*2m, the FP compares, vfpclass, vpshufbitqmb), split out of
# AVX512_FEAT for the same reason: `_decide` rules on a (mnemonic, bucket) pair, so crediting set BX's compares in
# AVX512_FEAT would have credited a broadcast compare or a masked store in the same cell. FEAT keeps a compare with a
# broadcast. The predicate is D573 §9's scan's (1,489 instructions over 44 mnemonics). ⭐ Z2-9 (D585): a `{sae}` compare is here
# too, and a WRITE-MASKED FP compare is not: the model halts on one, so this bucket's credit must never reach it (none is in
# the corpus).
AVX512_KRES = "AVX-512 (result into a mask)"
_AVX512_KDST = re.compile(r"%k[0-7]")
# ⭐ Z2-5a (D574 §8): and a MASK INTO A VECTOR, a non-k mnemonic whose source (its first operand) is a k register and whose
# destination (its last) is a vector register, with no write mask (vpmovm2*, vpbroadcastm*), split out of AVX512_FEAT for
# the same reason as the result bucket. The predicate is D574 §8's scan's (18 instructions over 2 mnemonics).
AVX512_KSRC = "AVX-512 (mask into a vector)"
# ⭐ Z2-3b (D579 §6): and the MASKED forms whose destination is MEMORY (merge only: `{z}` is #UD there), split out of AVX512_FEAT
# for the same reason: a masked store's credit in AVX512_FEAT would have credited its mnemonic's masked broadcasts and
# roundings. It holds the scatters too, which no row credits. The predicate is D579 §1's scan's (77 over 9 mnemonics).
AVX512_MSTORE = "AVX-512 (masked, memory destination)"
# ⭐ Z2-12 (D589 §2): and the three MODIFIERS UNDER A WRITE MASK (a vector-register destination): `{er}`, `{sae}` alone and `{1toN}`, split out of
# AVX512_FEAT for the same reason. Each is decided as its UNMASKED bucket (`AVX512_MODK`), so a mnemonic is credited under a mask exactly
# where it is credited without one: set CH reads every mnemonic of the three tables, merge and zero, and the model's select is the
# same for all. FEAT keeps a compare into a mask with a broadcast, and a write-masked FP compare.
AVX512_RNDK = "AVX-512 (embedded rounding, masked)"
AVX512_SAEK = "AVX-512 (suppress all exceptions, masked)"
AVX512_BCSTK = "AVX-512 (broadcast, masked)"
AVX512_MODK = {AVX512_RNDK: AVX512_RND, AVX512_SAEK: AVX512_SAE, AVX512_BCSTK: AVX512_BCST}
# ⭐ Z2-13 (D592 §2): and a BROADCAST WHOSE DESTINATION IS A MASK (a compare or a test with `{1toN}`, write-masked or not), split out of AVX512_FEAT for the
# same reason. A `kcmpTable` row at a doubleword or quadword is credited there (`takes_bcst`: set CJ reads every one); an FP compare or a
# class test with a broadcast is filed there and credited by no row (the model halts on it, named).
AVX512_KRESB = "AVX-512 (broadcast, result into a mask)"
AVX512_BUCKETS = (AVX512_REG, AVX512_NONEW, AVX512_FEAT, AVX512_BCST, AVX512_RND, AVX512_KREG, AVX512_MASK, AVX512_KRES,
                  AVX512_KSRC, AVX512_MSTORE, AVX512_SAE, AVX512_RNDK, AVX512_SAEK, AVX512_BCSTK, AVX512_KRESB)
_AVX512_HI = re.compile(r"%[xyz]mm(1[6-9]|2[0-9]|3[01])\b")


def avx512_masked_body(ops):
    """⭐ Z2-3a (D571 §10): the operands of a write-masked form with no embedded broadcast or rounding: `{%k1}`-`{%k7}`, no
    `{1toN}` and no `sae}`, objdump's `# …` comment dropped (it can repeat `{%k1} {z}`: D571 §1's first parser lesson);
    else None. One reader for the two masked buckets (Z2-3b, D579), so their shared clauses cannot drift apart."""
    body = ops.split("#", 1)[0]
    if not _AVX512_KMASK.search(body) or "{1to" in body or "sae}" in body:
        return None
    return body


def avx512_masked_reg(ops):
    """⭐ Z2-3a (D571 §10): `avx512_masked_body`, and the LAST operand an %xmm/%ymm/%zmm register. The last operand is the
    text after the last comma: a register destination holds no comma, and a memory one's tail (`%rcx)`, `4)`) is never a
    register, so §1's second lesson (split outside parentheses) cannot change this answer."""
    body = avx512_masked_body(ops)
    return body is not None and _AVX512_VREG.fullmatch(
        re.sub(r"\{[^}]*\}", "", body.rsplit(",", 1)[-1]).strip()) is not None


def avx512_masked_mod(ops):
    """⭐ Z2-12 (D589 §2): the masked-modifier bucket of a write-masked form with a vector-register destination and an `{er}`, a `{sae}` or a
    `{1toN}`, objdump's `# …` comment dropped; else None. No instruction carries two of them (EVEX.b is one bit)."""
    body = ops.split("#", 1)[0]
    if not _AVX512_KMASK.search(body) or _AVX512_VREG.fullmatch(re.sub(r"\{[^}]*\}", "", body.rsplit(",", 1)[-1]).strip()) is None:
        return None
    return (AVX512_RNDK if _AVX512_ER.search(body) else AVX512_SAEK if "sae}" in body else AVX512_BCSTK if "{1to" in body else None)


def avx512_masked_mem(ops):
    """⭐ Z2-3b (D579 §6): `avx512_masked_body`, and the LAST operand a memory reference: with the `{…}` decorations dropped the
    text ends in `)`, which a register or an immediate never does. An absolute address (no parenthesis) is not read as
    one: the corpus has none under a mask."""
    body = avx512_masked_body(ops)
    return body is not None and re.sub(r"\{[^}]*\}", "", body).rstrip().endswith(")")


def avx512_kresult(ops, mn):
    """⭐ Z2-4a (D573 §9): a non-k mnemonic whose LAST operand is `%k0`-`%k7`, with no `{1toN}` and, for an FP compare (`vcmp…`),
    no write mask (Z2-9, D585: the model halts on one; only an FP compare takes `{sae}`, which stays here), read after
    objdump's `# …` comment is dropped. The last operand is the text after the last comma with its `{…}` decorations
    dropped (`%k1 {%k2}` is a k destination under a write mask); a memory operand is never last here (a compare's memory
    source is its second-to-last), so splitting outside parentheses cannot change this answer."""
    if mn.startswith("k"):
        return False
    body = ops.split("#", 1)[0]
    if "{1to" in body or (mn.startswith("vcmp") and _AVX512_KMASK.search(body)):
        return False
    return _AVX512_KDST.fullmatch(re.sub(r"\{[^}]*\}", "", body.rsplit(",", 1)[-1]).strip()) is not None


def avx512_kresult_bcst(ops, mn):
    """⭐ Z2-13 (D592 §2): a non-k mnemonic with a `{1toN}` whose LAST operand is `%k0`-`%k7`, under a write mask or none; `avx512_kresult`'s reading of the
    last operand, objdump's `# …` comment dropped."""
    body = ops.split("#", 1)[0]
    return (not mn.startswith("k") and "{1to" in body
            and _AVX512_KDST.fullmatch(re.sub(r"\{[^}]*\}", "", body.rsplit(",", 1)[-1]).strip()) is not None)


def avx512_ksource(ops, mn):
    """⭐ Z2-5a (D574 §8): a mnemonic whose FIRST operand (the text before the first comma) is `%k0`-`%k7` and whose LAST (the
    text after the last comma, its `{…}` decorations dropped) is a vector register, with no `{1toN}` and no `sae}`, read
    after objdump's `# …` comment is dropped. Three clauses of §8's wording need no test here, and a test for any of them
    would be dead code (`census_redprobe.py` found the first, D574 §9): a write-masked form (`{%kN}` with a vector
    destination) is filed in AVX512_MASK before this test runs; a k mnemonic is filed in AVX512_KREG before it; and a
    body with no comma has the k register as its last operand too, which is not a vector register. `mn` is unused, kept
    for the caller's shape."""
    body = ops.split("#", 1)[0]
    if "{1to" in body or "sae}" in body:
        return False
    return (_AVX512_KDST.fullmatch(body.split(",", 1)[0].strip()) is not None
            and _AVX512_VREG.fullmatch(re.sub(r"\{[^}]*\}", "", body.rsplit(",", 1)[-1]).strip()) is not None)


def avx512_bucket(ops, mn):
    """An AVX-512 instruction's bucket: an opmask register instruction first (Z2-1, D567); then a mask or embedded
    rounding/SAE (waves Z2 and Z4-R/S), a masked form with a vector-register destination (Z2-3a, D571) or a memory one
    (Z2-3b, D579) and a result into a mask (Z2-4a, D573) split out first; else an unmasked broadcast (Z4-B, D556); else the 512-bit or 16-31 register file
    (wave Z1); else EVEX at xmm/ymm 0-15 with nothing new. `mn` is REQUIRED: the first test reads it, and a default would let a
    caller that forgot it file every kmov in FEAT."""
    if mn.startswith("k") and _AVX512_K.search(ops):
        return AVX512_KREG
    if avx512_masked_reg(ops):
        return AVX512_MASK
    if avx512_masked_mem(ops):
        return AVX512_MSTORE
    _mod = avx512_masked_mod(ops)
    if _mod is not None:
        return _mod
    if avx512_kresult(ops, mn):
        return AVX512_KRES
    if avx512_kresult_bcst(ops, mn):
        return AVX512_KRESB
    if avx512_ksource(ops, mn):
        return AVX512_KSRC
    if "%k" in ops:
        return AVX512_FEAT
    if _AVX512_ER.search(ops):
        return AVX512_RND
    if "sae}" in ops:
        return AVX512_SAE
    if "{1to" in ops:
        return AVX512_BCST
    if "%zmm" in ops or _AVX512_HI.search(ops):
        return AVX512_REG
    return AVX512_NONEW


def isa_bucket(mn, ops, kind="plain", evex=False):
    """⛔ THE BUCKET IS THE REASON THE MODEL CANNOT EXECUTE IT, not just the
    register file it touches.  `movq %gs:0x28, %rax` is a `mov` the model has;
    what it lacks is the SEGMENT BASE — and a table that files that under
    "GPR/other" prices a vector gap that is not there and hides a P2 item that
    is.  The three additions the Captain ordered into P2 (a segment base in
    `Ea`, a LOCK vocabulary, and the `movabs` mov form) are therefore each a
    NAMED ROW here, so the roster can be priced off this table directly."""
    text = OPERAND_TEXT.sub("", ops)
    if ADDR32_RE.search(text):      # ⭐ D599: before every other bucket, because the address is what no model form can say
        return ADDR32
    if SYSREG_RE.search(text):      # ⭐ D606: before every register file, for the operand is in none of them
        return SYSREG
    if kind == "lock":
        return LOCK_BUCKET
    if kind == "segment":
        return "segment base %fs:/%gs: (P2 addition 1)"
    if mn == "movabsq" or mn == "movabs":
        return "mov imm64 / movabs (P2 addition 3)"
    # ⭐ D385: an instruction whose own bytes are EVEX (`62` after any legacy prefix) is AVX-512 whatever its text says.
    # Its TEXT can be a VEX form's (dav1d's `vpmulhrsw 0x3c0(%rdx),%xmm7,%xmm1` is `62 f2 45 08 0b 4a 3c`, the EVEX
    # encoding the assembler chose for disp8*N), so no rule over the text can see it.  `evex` comes from `_classify`.
    if evex:
        return avx512_bucket(ops, mn)
    # ⭐ D380: %xmm16-31 / %ymm16-31 exist only under EVEX, so a form naming one is AVX-512 with or without a mask.
    if re.search(r"%zmm|%k[0-7]\b|%[xy]mm(1[6-9]|2[0-9]|3[01])\b", ops):
        return avx512_bucket(ops, mn)
    if "%ymm" in ops:
        return "AVX2/AVX (ymm)"
    if "%xmm" in ops:
        return "VEX-128 (v… xmm)" if mn.startswith("v") else "SSE-legacy (xmm)"
    if re.search(r"%mm[0-7]\b", ops):
        if _MMX_SHIFT_RE.fullmatch(mn) and not ops.lstrip().startswith("$"):
            return MMX_SHIFT_COUNT
        return "MMX (mm)"
    if "%st" in ops:
        return "x87 (st)"
    silent = silent_operand_bucket(mn)
    if silent is not None:
        return silent
    base = mn[:-1] if (mn[:-1] in GPR_EXT and mn[-1] in "bwlq") else mn
    return GPR_EXT.get(base, "GPR/other (unclassified)")


# ── which of those buckets the model's STATE can represent at all ──────────
# ⭐⭐ THE SECOND HALF OF D98, AND THE HALF THAT POINTS THE OTHER WAY.  Whether
# the model covers an instruction is decided by THREE things and only the first
# was ever coupled to the model: the roster name (`to_roster`, fixed above), the
# REGISTER FILE the operands name, and the PREFIX.  The old rule was one line —
# `kind != "plain"` is not covered — and it was written when the model had no
# vector registers, no segment base and no LOCK vocabulary.  All three have
# since landed, and the rule did not move.
#
# ⛔ IT IS A TOTAL PARTITION AND `form_in_scope` REFUSES ON A BUCKET IT DOES NOT
# KNOW.  An allow-list would send every unclassified bucket to COVERED (an
# over-claim) and a deny-list would send it to NOT COVERED (an under-claim);
# both are a default, and a default is how this document came to say +0.0 after
# a batch that moved it ([[feedback-a-declared-list-inherits-its-default]]).  A
# new bucket added to `isa_bucket` STOPS THE CENSUS until someone rules on it.
#
# ⚠️ THE GPR EXTENSION BUCKETS ARE DERIVED FROM `GPR_EXT`, not restated: they
# name a REASON, not a register file, so whether the model has `popcnt` or
# `endbr64` is decided where every other mnemonic's is — by `r in model`.
EXT_SCOPE = {v: True for v in GPR_EXT.values()}
EXT_SCOPE.update({
    # ⛔ operand-free AVX state instructions are NOT a GPR form; they are in
    # `GPR_EXT` only because there are no operands to read a width off.
    "AVX (state)":                            False,
    # ⛔ D259 ruled this False because MXCSR was ABSENT from `Cpu` (D2), so its load/store
    # could not be held.  ⭐ B0 (D266, D267) put MXCSR in `Cpu`, so the state exists and the
    # load/store is IN SCOPE and NOT COVERED — a batch of its own, never implied by B0.
    "SSE (MXCSR state)":                      True,
    # register files this model does not have
    # ⭐ Z1-1 (D482): the three AVX-512 buckets, each ruled out of scope as the one bucket was. Z1-2's credit hook is a
    # `siliconTable` row whose note declares EVEX.512, credited in AVX512_REG only (`_decide`).
    AVX512_REG:                               False,
    AVX512_NONEW:                             False,
    AVX512_FEAT:                              False,
    # ⭐ Z4-B (D556 §6): out of scope as its parent was; `_decide` credits an `evexBcstTable` row there on the EVEX line.
    AVX512_BCST:                              False,
    # ⭐ Z4-R (D557 §7): out of scope as its parent; `_decide` credits an `evexRndTable` row there on the EVEX line.
    AVX512_RND:                               False,
    # ⭐ Z2-8 (D584): out of scope as its parent; `_decide` credits an `evexSaeTable` row there on the EVEX line.
    AVX512_SAE:                               False,
    # ⭐ Z2-12 (D589): out of scope as their parent; `_decide` asks about the unmasked spelling (`AVX512_MODK`).
    AVX512_RNDK:                              False,
    AVX512_SAEK:                              False,
    AVX512_BCSTK:                             False,
    # ⭐ Z2-13 (D592): out of scope as its parent; `_decide` credits a `kcmpTable` doubleword or quadword row there on the EVEX line.
    AVX512_KRESB:                             False,
    # ⭐ Z2-1 (D567 §7): out of scope as its parent; `_decide` credits a `kmovTable` row there on the EVEX line.
    AVX512_KREG:                              False,
    # ⭐ Z2-3a (D571 §10): out of scope as its parent; `_decide` credits a set BW-W mnemonic there on the EVEX line.
    AVX512_MASK:                              False,
    # ⭐ Z2-3b (D579 §6): out of scope as its parent; `_decide` credits a set CA mnemonic there on the EVEX line.
    AVX512_MSTORE:                            False,
    # ⭐ Z2-4a (D573 §9): out of scope as its parent; `_decide` credits a `kcmpTable` row there on the EVEX line.
    AVX512_KRES:                              False,
    # ⭐ Z2-5a (D574 §8): out of scope as its parent; `_decide` credits a `kselTable` row there on the EVEX line.
    AVX512_KSRC:                              False,
    "AVX2/AVX (ymm)":                         False,
    "VEX-128 (v… xmm)":                       False,
    # ⭐ D402: IN SCOPE since the MMX file joined `Cpu` (D400) and its moves joined the model. The other MMX
    # forms are in scope and NOT covered, which is the honest denominator for the wave that follows.
    "MMX (mm)":                               True,
    MMX_SHIFT_COUNT:                          True,
    "x87 (st)":                               False,
    # ⭐ the one vector register file it DOES have (P2 batches 4-9)
    "SSE-legacy (xmm)":                       True,
    # ⭐ P2 addition 1 LANDED (batch 1): the FS/GS base is a field on `Ea`, so a
    # segment override is a prefix on rows already claimed — 76,591 instructions
    # of this corpus, the commonest of them the stack-protector load.
    "segment base %fs:/%gs: (P2 addition 1)": True,
    # ⭐ P2 addition 3 LANDED (batch 3): see the `movabsq` entry in EXACT.
    "mov imm64 / movabs (P2 addition 3)":     True,
    # ⛔ P2 addition 2 LANDED (batch 2) AND THIS STAYS FALSE, DELIBERATELY.  The
    # model's LOCK coverage is PER FORM — `Op.lockIllegal` over the SDM's
    # nineteen-mnemonic list — and this tool has no model-derived route to that
    # predicate: `docs/COVERAGE.md` publishes mnemonics, not the list.  Copying
    # the nineteen names here would be a fourth hand-maintained list, of exactly
    # the kind D98 is about, and claiming a locked form by MNEMONIC would
    # over-claim `lock movq %rax,(%rbx)` — #UD on silicon, and the form a reader
    # most expects to be lockable.  So it is refused, at a MEASURED cost of
    # 9,945 instructions (0.07% of this corpus), and the refusal names the
    # cheaper build: export `Op.lockIllegal` into a generated artifact and this
    # line becomes derivable ([[feedback-a-gate-that-refuses-names-a-cheaper-build]]).
    # ⭐ D367 BUILT THAT: `x86lean-diff coverage` derives the lockable mnemonics from `Op.lockable` over the
    # vectors, and `_decide` credits a locked form whose roster name is on that line. The ruling below stays
    # False, so a locked form the model does not derive as lockable is still refused.
    "LOCK prefix (P2 addition 2)":            False,
    # ⭐ D599: no form of the model has a 32-bit address size. Until it did have a bucket, 327 such instances were credited by mnemonic.
    ADDR32:                                   False,
    # ⭐ D606: nor one whose operand is a segment, control or debug register. 345 of the kernel's were credited as `mov`.
    SYSREG:                                   False,
    "GPR/other (unclassified)":               True,
})
# the buckets whose operands name an XMM register — the input to `to_roster`'s
# one operand-dependent rule.  ⚠️ `VEX-128` is xmm too, and is here for the same
# reason: `vmovq %xmm0,%rax` must resolve its spelling the same way even though
# `EXT_SCOPE` then refuses it for the ENCODING.
XMM_EXT = frozenset({"SSE-legacy (xmm)", "VEX-128 (v… xmm)"})
VEX128 = "VEX-128 (v… xmm)"
# ⭐ D344 (V6): the VEX.256 bucket, where a VEX-table mnemonic is credited in the same VEX class.
YMM = "AVX2/AVX (ymm)"
# ⭐ D369: the bucket `vzeroupper` lives in. `EXT_SCOPE` keeps it out of (a); a VEX-table row in it is credited on the VEX line.
AVX_STATE = "AVX (state)"

def form_in_scope(ext):
    """⛔ REFUSES rather than defaulting. See EXT_SCOPE."""
    if ext not in EXT_SCOPE:
        print(f"⛔ `{ext}` is an ISA bucket no one has ruled on. A census that "
              f"guesses whether a register file is in scope reports a coverage "
              f"number for a model nobody described. Add it to EXT_SCOPE.")
        sys.exit(2)
    return EXT_SCOPE[ext]


# ── the symbol map: build-id -> debug file -> sorted (addr, end, name) ─────
BUILD_ID_NOTE = ".note.gnu.build-id"
SYMTAB_RE = re.compile(
    r"^([0-9a-f]{8,16})\s.*\sF\s+\S+\s+([0-9a-f]{8,16})\s+(\S.*?)\s*$")

def build_id(path):
    """The GNU build-id of an ELF, read through objdump so this tool keeps its
    one external dependency and does not grow an ELF parser."""
    try:
        out = subprocess.run([OBJDUMP_DISASM[0], "-s", "-j", BUILD_ID_NOTE, path],
                             capture_output=True, text=True).stdout
    except OSError:
        return None
    hexes = []
    for line in out.splitlines():
        m = re.match(r"^\s*[0-9a-f]+\s((?:[0-9a-f]{2,8}\s){1,4})", line)
        if m:
            hexes.append(m.group(1).replace(" ", ""))
    blob = "".join(hexes)
    # namesz(4) descsz(4) type(4) "GNU\0"(4) = 16 bytes of header
    if len(blob) < 32 + 40:
        return None
    return blob[32:32 + 40]

def symbols(path):
    """FUNC symbols from a file's `.symtab`, as sorted (addr, end, name).

    ⚠️ A NASM SYMBOL HAS SIZE 0 — nasm emits no `.size` directive, so every
    hand-written entry point in this corpus reports size 0 while every C
    function reports a real one.  The end of a function is therefore
    `min(addr+size, next addr)` when the size is known and the next symbol's
    address when it is not; anything past a sized function's end and before the
    next symbol is UNATTRIBUTED and printed as such."""
    try:
        out = subprocess.run([OBJDUMP_DISASM[0], "-t", path],
                             capture_output=True, text=True).stdout
    except OSError:
        return []
    syms = []
    for line in out.splitlines():
        m = SYMTAB_RE.match(line)
        if m:
            a, sz, nm = int(m.group(1), 16), int(m.group(2), 16), m.group(3)
            if a:
                syms.append((a, sz, nm))
    syms.sort()
    out2 = []
    for i, (a, sz, nm) in enumerate(syms):
        nxt = syms[i + 1][0] if i + 1 < len(syms) else a + max(sz, 1)
        end = min(a + sz, nxt) if sz else nxt
        out2.append((a, end, nm))
    return out2

def debug_index(debug_dir):
    """build-id -> debug file, over a tree of unpacked `-dbgsym` packages."""
    idx = {}
    if not debug_dir:
        return idx
    for r, _, fs in os.walk(debug_dir):
        for f in fs:
            if f.endswith(".debug"):
                p = os.path.join(r, f)
                # the dbgsym layout names the file BY the build-id, and the
                # note is read back as a cross-check rather than trusted.
                bid = (os.path.basename(os.path.dirname(p)) +
                       f[:-len(".debug")])
                idx[bid] = p
    return idx


import bisect

# ⛔⛔ THE WIDTH A MNEMONIC DOES NOT CARRY (D257, the `cvtsi2s*` key fix).  objdump
# prints a REGISTER-source `cvtsi2sd`/`cvtsi2ss` with NO operand-size suffix
# whatever the source width, and the MEMORY-source forms WITH one:
#     cvtsi2sd %eax,%xmm0      int32  source   (f2 0f 2a c0)
#     cvtsi2sd %rax,%xmm0      int64  source   (f2 48 0f 2a c0)  <- the SAME spelling
#     cvtsi2sdl (%rbx),%xmm0   int32  source
#     cvtsi2sdq (%rbx),%xmm0   int64  source
# Keyed by the printed mnemonic, 2,603 register-source instructions had a key no
# other tool joins on, and one key held both an EXACT conversion (int32 ->
# binary64) and an INEXACT one (int64 -> binary64).  The rule that decides a
# conversion's semantics is (source WIDTH, target format), never the source's
# SHAPE, so the register form is keyed by clang's suffixed spelling — the spelling
# `oracle_availability` already probes it under — and pools with the memory form
# of the same width.
# ⚠️ ONLY THE KEY MOVES.  `is_packed` and `isa_bucket` still read the PRINTED
# mnemonic, so function-origin attribution cannot change through this rule.
# ⛔ FAILS CLOSED: a source this does not recognise keeps the bare, unjoined name.
# ⭐ D436 F6 (A): and their VEX spellings, whose AT&T source is the first operand too, so `vcvtsi2sd` no longer pools an
# exact int32 conversion (18) with an inexact int64 one (3). Red first: the four VEX arms of the selftest failed alone.
WIDTH_KEYED = ("cvtsi2sd", "cvtsi2ss", "vcvtsi2sd", "vcvtsi2ss")

# ⭐ D436: a COVERAGE.md row's mnemonic, as every reader below reads it. It carries `_` since D436 (LLVM's predicate
# spellings, `vcmplt_oqpd`); each reader matched `[a-z0-9]+` until then, so the first such row made the processor-section
# check refuse a CORRECT COVERAGE.md (rc 2, the underscored names "only in siliconTable"). One constant, so they move together.
COVROW = r'^\| `([a-z0-9_]+)` \|'
COVROW_CELL = r'^\| `([a-z0-9_]+)` \| ([^|]*)\|'
_GPR32_RE = re.compile(r"%(?:e(?:ax|bx|cx|dx|si|di|bp|sp)|r(?:[89]|1[0-5])d)")
_GPR64_RE = re.compile(r"%(?:r(?:ax|bx|cx|dx|si|di|bp|sp)|r(?:[89]|1[0-5]))")

def width_key(mn, ops):
    """The census key for one instruction line: the printed mnemonic, except a
    bare `cvtsi2sd`/`cvtsi2ss` (and, since D436, `vcvtsi2sd`/`vcvtsi2ss`) takes `l`/`q` from its REGISTER source."""
    if mn not in WIDTH_KEYED:
        return mn
    src = ops.split(",", 1)[0].strip()
    if _GPR32_RE.fullmatch(src):
        return mn + "l"
    if _GPR64_RE.fullmatch(src):
        return mn + "q"
    return mn

# the closed domain the staleness stamp hashes this rule over (see `model_stamp`)
_WIDTH_PROBE_SRCS = ("%eax", "%r8d", "%r15d", "%esp", "%rax", "%r8", "%r15",
                     "%rsp", "%ax", "%al", "(%rbx)", "0x8(%rsp,%rcx,4)", "%xmm1")

def is_mem_form(ops):
    """⭐ STATUS 7c — True when an instruction's operands carry an ADDRESSING MODE: a parenthesised base/index
    (`(%rbx)`, `0x8(%rip)`) or a segment-relative address (`%fs:0x28`). That is the operand SHAPE `m` in this
    repository's coverage rows. It says nothing about whether memory is touched (`lea` names an address and reads
    none); it classifies the FORM, which is what a credited figure claims.
    ⭐ D435: the operands END at LLVM's annotation (` # …`). An FMA line carries `# xmm1 = (xmm1 * xmm3) + xmm2`, whose
    parenthesis is not an addressing mode; read with it, every FMA register form was filed as a memory form."""
    ops = ops.split("#", 1)[0]
    return "(" in ops or bool(SEGMENT_RE.search(ops))


# ⭐ D385: the raw-bytes line of LLVM objdump, "addr: bytes<pad>\tmnemonic\toperands". The TAB is the boundary between
# the bytes and the mnemonic; a byte pattern is never used to find it (a scratch parser that did read `c1` as a
# mnemonic, and lost 948 instructions, before this was written).
RAW_HEAD_RE = re.compile(r"^(\s*[0-9a-f]+:)\s+((?:[0-9a-f]{2} ?)+)\s*$")
LEGACY_PREFIXES = {"66", "67", "f2", "f3", "2e", "36", "3e", "26", "64", "65", "f0"}


def raw_split(line):
    """(the line without its bytes, is-EVEX). A line with no bytes is returned unchanged, not EVEX, so the
    `--no-show-raw-insn` lines the selftests drive still classify as before.  ⛔ A line holding ONLY bytes is GNU
    objdump's wrap of a long instruction onto a continuation line (card `a-parsed-column-belongs-to-the-tool`): the
    census would count the instruction once and read its prefix from the wrong line, so it REFUSES."""
    parts = line.rstrip("\n").split("\t")
    m = RAW_HEAD_RE.match(parts[0])
    if not m:
        # ⛔ GNU objdump's raw format puts the TAB after the ADDRESS ("0:\t62 f2 …\tvpmulhrsw\t…"), so the head above
        # never matches and the line would fall to `INSN_RE`, which drops it (a hex byte is not a mnemonic). Refused
        # rather than dropped: it is the format whose 7-byte wrap D385 cannot read (paper's LOW 1 at 1430d65).
        if len(parts) >= 2 and re.match(r"^\s*[0-9a-f]+:\s*$", parts[0]) \
                and re.match(r"^\s*(?:[0-9a-f]{2} )+\s*$", parts[1]):   # each byte FOLLOWED by a space, so `fadd` is not bytes
            raise SystemExit("⛔ demand_census: a GNU-objdump raw line (bytes after the address's TAB); D385 reads "
                             "only LLVM objdump's one-line format: " + line.strip()[:80])
        return line, False
    if len(parts) < 2 or not "".join(parts[1:]).strip():
        raise SystemExit("⛔ demand_census: a line of instruction bytes with no mnemonic (an objdump that wraps long "
                         "instructions, as GNU's does after 7 bytes): " + line.strip()[:80])
    first = next((b for b in m.group(2).split() if b not in LEGACY_PREFIXES), None)
    return m.group(1) + "\t" + "\t".join(parts[1:]), first == "62"


def require_llvm_objdump():
    """⛔ D385: the census reads instruction bytes, and only LLVM's objdump is measured to print them on one line
    (the corpus's longest instruction, 13 bytes, on one line; 0 continuation lines, 2026-11-01)."""
    v = subprocess.run([OBJDUMP_DISASM[0], "--version"], capture_output=True, text=True).stdout
    if "LLVM" not in v:
        raise SystemExit("⛔ demand_census: objdump is not LLVM's (" + (v.splitlines() or ["?"])[0] + "); D385 reads "
                         "raw instruction bytes and is measured only against LLVM objdump's one-line format")


def _classify(lines, syms=None, fn_sink=None, mem_sink=None, halt_sink=None):
    """objdump lines -> Counter keyed by (mnemonic, kind, origin, ext).

    ⚠️ SPLIT OUT OF `disassemble` SO IT CAN BE DRIVEN ON SYNTHETIC INPUT.  The
    three rules that moved this census most — padding runs, the `%fs:`/`%gs:`
    narrowing, and LOCK attribution — are all LINE-level, and a rule that can
    only be exercised by disassembling a 63 MB kernel does not get exercised.

    ⚠️ ORIGIN IS A CELL OF THE CONFUSION MATRIX, not a verdict: `AA` is both
    routes saying hand-written, `CC` both saying compiler, `AC` and `CA` the two
    disagreements, `U` an address no function symbol covers, and `-` a column
    with no symbol map at all.  Nothing collapses them here; `report` does the
    collapsing where a reader can see the cells it collapsed.

    ⭐ STATUS 7c (the helm, 10-19 21:09, O88: claims match what is modelled): `mem_sink`, when given, receives
    EXACTLY the keys `c` does, for the instructions whose operands carry an ADDRESSING MODE (`is_mem_form`) and
    no others. `report` runs the same `_split` over it, so every credited figure can print its register/memory
    split under the one rule that produced the figure, never a second one."""
    c = collections.Counter()
    run = 0
    pending_lock = False
    starts = [a for a, _, _ in syms] if syms else []
    # the current function's buffer: (mn, kind, ext) rows plus a packed tally
    buf, n_packed, cur = [], 0, None

    def flush_padding(run):
        if run >= 2:
            c[("int3", "padding", "-", "-")] += run
        elif run == 1:
            c[("int3", "plain", cell(), bucket_of("int3", "", "plain"))] += 1

    def cell():
        if syms is None:
            return "-"
        if cur is None:
            return "U"
        return name_route(cur[2]) + body_route(len(buf), n_packed)

    def bucket_of(mn, ops, kind):
        return isa_bucket(mn, ops, kind)

    def flush_fn():
        nonlocal buf, n_packed
        if buf:
            k = cell()
            for mn, kind, ext, mem in buf:
                c[(mn, kind, k, ext)] += 1
                if mem and mem_sink is not None:
                    mem_sink[(mn, kind, k, ext)] += 1
            # ⚠️ THE RESIDUE IS KEPT BY NAME, not just counted.  A disagreement
            # cell that cannot be read is a number nobody can check.
            if fn_sink is not None and cur is not None:
                fn_sink.setdefault(k, collections.Counter())[cur[2]] += len(buf)
        buf, n_packed = [], 0

    def locate(addr):
        if not starts:
            return None
        i = bisect.bisect_right(starts, addr) - 1
        if i < 0:
            return None
        a, e, nm = syms[i]
        return syms[i] if a <= addr < e else None

    for line in lines:
        line, ev = raw_split(line)
        mm = INSN_RE.match(line)
        if not mm:
            continue
        addr, mn, ops = int(mm.group(1), 16), mm.group(2), mm.group(3)
        if mn == "int3":
            run += 1
            continue
        flush_padding(run); run = 0
        if mn == "lock" and not ops.strip():
            pending_lock = True
            continue
        if syms is not None:
            here = locate(addr)
            if here is not cur:
                flush_fn()
                cur = here
        # ⚠️ `nop` keeps its CS prefix and is still a NOP; the exclusion is
        # about a segment-relative ADDRESS, which a multi-byte nop's operand
        # is not.
        seg = SEGMENT_RE.search(ops) and to_roster(mn) != "nop"
        kind = ("lock" if pending_lock else
                "vector" if VECTOR_RE.search(ops) else
                "segment" if seg else "plain")
        pending_lock = False
        # ⭐ Row 268 (D558 §3): an instruction whose mnemonic's arm halts at some IMMEDIATES (`HALT_GUARDS`) and whose
        # immediate is one of them is tallied ONCE here, before the symbol branch, so both paths feed it by one statement.
        if halt_sink is not None:
            _h = halt_imm(mn, ops)
            if _h is not None:
                halt_sink[(width_key(mn, ops), isa_bucket(mn, ops, kind, ev), _h)] += 1
        if syms is None:
            # ⚠️ THROUGH `cell()`, NOT PAST IT.  This branch used to write the
            # `-` literal itself, which made `cell()`'s own `syms is None` case
            # reachable ONLY by a lone `int3` — so the rule had two statements
            # and the arm that tested it could only see one of them.  The red
            # probe found it: mutating `cell()` to return "CC" left the selftest
            # GREEN.  ⇒ 🔑 A RULE WRITTEN TWICE IS A RULE ONE ARM CAN ONLY
            # HALF-TEST, and the half nobody exercises is the half that moves.
            key = (width_key(mn, ops), kind, cell(), isa_bucket(mn, ops, kind, ev))
            c[key] += 1
            if mem_sink is not None and is_mem_form(ops):
                mem_sink[key] += 1
        else:
            buf.append((width_key(mn, ops), kind, isa_bucket(mn, ops, kind, ev), is_mem_form(ops)))
            if is_packed(mn, ops):
                n_packed += 1
    flush_padding(run)
    flush_fn()
    return c


def classify_lines(lines):
    """The (mnemonic, kind) PROJECTION of `_classify`, kept because the
    line-level rules are what the proven arms drive and they are orthogonal to
    attribution.  ⚠️ It is a projection, not a second implementation: there is
    one loop, and these arms test it too."""
    c = collections.Counter()
    for (mn, kind, _o, _e), k in _classify(lines).items():
        c[(mn, kind)] += k
    return c


# ⭐ D388 (paper's LOW at 5ae0e68): ONE disassembly command for the corpus AND the model's own forms, WITH the raw bytes
# (D385), so the two sides of the join cannot drift apart by an argv; the selftest asserts `model_forms` runs exactly this.
# ⭐ D618: and ONE choice of the program. `objdump` is whatever PATH has: LLVM's on a Mac, GNU's on ubuntu, where each CI step had to put
# LLVM's first by itself, and the third step that needed it did not (#283). The reader picks its own now.
def llvm_objdump(path=None):
    """`objdump` where that is LLVM's; else the newest `llvm-objdump[-N]` of PATH; else `objdump`, which `raw_split` refuses by its lines."""
    path = os.environ.get("PATH", "") if path is None else path
    plain = shutil.which("objdump", path=path)
    if plain:
        try:
            if "LLVM" in subprocess.run([plain, "--version"], capture_output=True, text=True).stdout:
                return "objdump"
        except OSError:
            pass
    found = {}
    for d in path.split(os.pathsep):
        try:
            names = os.listdir(d or ".")
        except OSError:
            continue
        for n in names:
            m = re.fullmatch(r"llvm-objdump(?:-(\d+))?", n)
            if m and os.access(os.path.join(d, n), os.X_OK):
                found.setdefault(int(m.group(1)) if m.group(1) else 10 ** 6, os.path.join(d, n))
    return found[max(found)] if found else "objdump"


OBJDUMP_DISASM = [llvm_objdump(), "-d"]


def disassemble(path, syms=None, fn_sink=None, mem_sink=None, halt_sink=None):
    """⚠️ STREAMED, not captured.  vmlinux is 63 MB of ELF and disassembles to
    well over a gigabyte of text; `capture_output` would hold all of it in
    memory at once for a job whose whole output is a counter."""
    # ⭐ D385: WITH the raw bytes, so `_classify` can read EVEX from the instruction itself.
    with subprocess.Popen(OBJDUMP_DISASM + [path],
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                          text=True, bufsize=1 << 20) as pr:
        c = _classify(pr.stdout, syms, fn_sink, mem_sink, halt_sink)
        rc = pr.wait()
    return c if rc == 0 else None


def is_elf_x86_64(p):
    try:
        h = open(p, "rb").read(20)
    except OSError:
        return False
    return h[:4] == b"\x7fELF" and h[4] == 2 and h[18:20] == b"\x3e\x00"

def elf_targets(paths):
    """The ELF x86-64 files to disassemble, ONE ENTRY PER BINARY.

    ⛔⛔ A SYMLINK IS NOT A SECOND BINARY, AND COUNTING IT AS ONE DOUBLES A
    COLUMN IN A WAY THAT LOOKS LIKE DATA.  Debian ships `libdav1d.so.7`
    alongside `libdav1d.so.7.0.0`, `libavcodec.so.61` alongside
    `libavcodec.so.61.19.101`, and `os.walk` lists both — the link resolves, the
    ELF check passes, and every count in the column comes out exactly twice.
    ⚠️ IT WAS FOUND BY THE SHAPE OF THE NUMBERS, NOT BY A GATE: a smoke run of
    the dav1d column read 74,034 · 36,578 · 27,536 · 23,124 — thirty ranked rows
    and every one of them even, against a column of ONE binary.  The
    percentages were all correct, because a doubled numerator over a doubled
    denominator is the same ratio ([[feedback-two-defects-that-cancel]]), so
    nothing in the published shape of the document could have shown it."""
    seen, out = set(), []
    for p in sorted(paths):
        if os.path.islink(p) or not is_elf_x86_64(p):
            continue
        try:
            key = os.stat(p).st_ino
        except OSError:
            continue
        if key in seen:          # a hard link is not a second binary either
            continue
        seen.add(key)
        out.append(p)
    return out


def census(paths, dbg=None, mem_sink=None, halt_sink=None):
    """⚠️ RETURNS THE SYMBOL COVERAGE TOO, because "how many of this column's
    binaries had a symbol map" is the condition under which every attribution
    number below it is true, and a column measured with no symbols reports the
    default silently."""
    require_llvm_objdump()
    total = collections.Counter()
    fns = {}
    n = n_sym = 0
    for p in elf_targets(paths):
        syms = None
        if dbg is not None:
            bid = build_id(p)
            d = dbg.get(bid) if bid else None
            syms = symbols(d) if d else symbols(p)
            if not syms:
                syms = None
        mem = collections.Counter()
        halt = collections.Counter()
        c = disassemble(p, syms, fns, mem, halt)
        if c is None:
            continue
        total += c
        if mem_sink is not None:
            mem_sink.update(mem)    # only for a file whose counts were kept, as `total` is
        if halt_sink is not None:
            halt_sink.update(halt)  # Row 268 (D558 §3): the same rule as `mem`
        n += 1
        n_sym += 1 if syms else 0
    return total, n, n_sym, fns

# ⭐⭐ THE STALENESS STAMP (P1 seal, D69).
#
# `docs/COVERAGE.md` is GENERATED and CI fails if it is stale, because the
# generator can be re-run on any machine.  This document cannot: it needs a
# corpus of downloaded binaries, so CI can gate the INSTRUMENT (the 45 mapping
# arms) and not the READING.  That leaves a published document whose headline —
# "the model covers 84 mnemonics", and every percentage under it — is a claim
# about a model that can change underneath it, with nothing to notice.
#
# ⇒ 🔑 A FIGURE NOT RE-COMPUTED AT THE MOMENT OF WRITING IS A FIGURE OF AN
# EARLIER TREE.  So the document STAMPS the exact model it was generated
# against, and `--check` — which needs no corpus and does run in CI — recomputes
# that identity and refuses if it has moved.  The census does not become correct
# again; it becomes LOUD.
#
# ⚠️ The identity is a hash of the SORTED MNEMONIC LIST, not of the file: the
# census depends on precisely that set and on nothing else in the coverage
# table, so a reworded row must not fail this gate and a NEW MNEMONIC must.
# ⭐⭐ AND THE STAMP HASHED ONLY ONE OF THE TWO COUPLED ARTIFACTS (D98).  The
# paragraph above is true and was not enough.  A census percentage is a function
# of TWO inputs — the model, and the MAPPING that decides which of a binary's
# instructions the model covers — and this stamp hashed the first.  So when the
# model gained `movdqa`, `paddd`, `pxor` and twenty more, the stamp moved, the
# gate went red, the document was regenerated on its word, and every percentage
# came back BIT-IDENTICAL: the mapping had not grown with the roster and could
# not see the new rows.
#
# ⇒ 🔑 AN ANTI-STALENESS GATE OVER TWO COUPLED ARTIFACTS REPORTS ONLY ABOUT THE
# ONE IT HASHES — AND A FORCED REGENERATION CAN THEN MAKE A STALE NUMBER LOOK
# FRESHLY COMPUTED, which is worse than no stamp at all, because the
# regeneration reads as diligence.
#
# So the stamp carries a SECOND sha over the MAPPING'S BEHAVIOUR: every decision
# `_decide` makes over a domain that needs no corpus — every mnemonic any table
# here names, crossed with every ISA bucket `EXT_SCOPE` rules on.  ⚠️ BEHAVIOUR,
# not source text: a reworded comment must not fail this gate and a changed
# ANSWER must ([[feedback-a-staleness-stamp-hashes-only-one-half]]).  The domain
# is closed under the tables, so a new mapping rule cannot hide outside it — any
# rule that starts claiming a mnemonic must name that mnemonic somewhere here.
STAMP_RE = re.compile(r"<!-- census-model: mnemonics=(\d+) sha=([0-9a-f]{16}) "
                      r"rules=([0-9a-f]{16}) -->")
FORMS_STAMP_RE = re.compile(r"<!-- census-forms: vectors=(\d+) probes=(\d+) sha=([0-9a-f]+) -->")

def _rule_domain(model):
    """Every mnemonic this file's mapping tables can possibly rewrite, plus the
    model's own names.  ⛔ NOT read from the census's output: a gate whose
    domain came from the document it checks could only agree with it."""
    # ⛔ D344: the VEX table's rows too. `names_of` excludes them, so until D344 no VEX-table mnemonic was in the domain and
    # the stamp could not see a rule that moved one: the VEX.256 rule (ymm → the VEX class) left `rules=` byte-identical,
    # and V5's document read CLEAN against V6's mapping. Since D575 they arrive through `credit_sets` (`Model.vex`), below,
    # with every other set: the term D344 added here became a duplicate, and the red probe read its mutant BLIND.
    d = set(names_of(model)) | set(EXACT) | set(SUFFIXED) | set(STRING) | set(REPS) | set(GPR_EXT)
    for base in list(SUFFIXED) + list(STRING):
        d |= {base + c for c in "bwlq"}
    for pre in ("j", "set", "cmov"):
        d |= {pre + c for c in CC}
    d |= {f"mov{a}{b}{c}" for a in "sz" for b in "bwl" for c in "wlq"}
    d |= set(WIDTH_KEYED) | {b + c for b in WIDTH_KEYED for c in "lq"}
    # ⭐ Row 280 (D575): and every population the `Model` carries, by introspection (`credit_sets`), so a table edit moves
    # `rules=` whatever table it is. This replaced two lines that added `kcmpTable` (D573 §10) and `kselTable` (D574 §8) by
    # name, written because their rows are in no other table; `kmovTable`'s 34 (D567) are in none either and never had a
    # line, so a kmov rule or row could move with the stamp unmoved (D575 §2's plant).
    for v in credit_sets(model).values():
        d |= v
    return d


def evex_credits(model):
    """⭐ Row 280 (D575): {mnemonic: {(bucket, class, roster key)}} for every (mnemonic, AVX-512 bucket) pair `_decide` CREDITS
    (any class but `unmapped` and `outscope`), over the stamp's rule domain. What the census credits at AVX-512, asked of
    the one function that decides it, so a reader of the credit (`check_evex_elem`'s A4) needs no list of tables: a credit
    added to `_decide` and to `Model` is in this result by construction. Keyed by `roster_mnemonic`, so `evex:vpaddw` is
    `vpaddw`. ⚠️ LIMIT: a credited spelling outside the domain (an objdump alias no table names) is not asked."""
    out = collections.defaultdict(set)
    for m in sorted(_rule_domain(model)):
        for ext in AVX512_BUCKETS:
            r, _cov, cls = _decide(m, ext, model)
            if cls not in ("unmapped", "outscope"):
                out[roster_mnemonic(r)].add((ext, cls, r))
    return dict(out)


def evex_line_keys(model):
    """⭐ Row 282 (D576): the EVEX line's roster KEYS, every key `_decide` credits `silicon-evex` (`evex_credits`' reading), so
    `report()` sums the line over the census's one decision and not over a list of tables. The list it replaced gained a
    term at each credit's own decision (D483, D485, D522, D567, D573, D574); a credit whose term was forgotten would have
    left the line silently, its instances read as mapped and not credited. Measured equal to that list at D576 (393 keys).
    ⚠️ LIMIT: a key is on the line wherever its instances are, so an instance of a key in a bucket where `_decide` reads it
    another class would count here too; the EVEX-only names that have such a bucket in the domain have no non-EVEX encoding."""
    return frozenset(r for v in evex_credits(model).values() for ext, cls, r in v
                     if cls == "silicon-evex")


def evex_keyed_elsewhere(model, attr):
    """⭐ Row 284 (D577): the MNEMONICS every EVEX credit but one table's keys: `evex_line_keys` on a copy of the model with
    that table's `Model` set (`attr`) emptied. `kcmp_refusal` and `ksel_refusal` each listed the earlier tables by name, so a
    later credit that keyed one of their mnemonics was in neither list and neither refused it. Equal to each list at D577
    but for the k names, which both refusals reject first."""
    import copy
    m = copy.copy(model)
    if isinstance(getattr(m, attr, None), frozenset):
        setattr(m, attr, frozenset())
    return frozenset(roster_mnemonic(r) for r in evex_line_keys(m))

def model_stamp(model):
    import hashlib
    # ⚖️ D337: the identity is the implemented set AND its silicon split — moving
    # a mnemonic between (a) and (b) moves every figure, so it must move the stamp
    h = hashlib.sha256((" ".join(sorted(names_of(model))) + " | silicon: "
                        + " ".join(sorted(silicon_of(model)))
                        + (" | vex: " + " ".join(sorted(vex_of(model))) if vex_of(model) else "")
                        + (" | lock: " + " ".join(sorted(lockable_of(model))) if lockable_of(model) else "")
                        ).encode()).hexdigest()[:16]
    rows = []
    for m in sorted(_rule_domain(model)):
        for ext in sorted(EXT_SCOPE):
            r, cov, cls = _decide(m, ext, model)
            rows.append(f"{m}\t{ext}\t{r}\t{int(cov)}\t{cls}")
    # ⛔ D257: a rule that renames the KEY before `_decide` ever sees it is part of
    # the mapping, and a stamp that hashed only `_decide` could not see it move —
    # D98's blindness, one function earlier.  Its behaviour over a closed domain
    # goes into the same hash.
    for m in WIDTH_KEYED:
        for src in _WIDTH_PROBE_SRCS:
            rows.append(f"KEY\t{m}\t{src}\t{width_key(m, src + ',%xmm0')}")
    # ⛔ D259: and so does `isa_bucket`, which also runs before `_decide` and
    # hands it the bucket.  A bucket rule that moved an instruction between
    # register files left this stamp unmoved, so the census read as fresh.
    for m in sorted(_rule_domain(model) | _SILENT_DOMAIN | _SCALAR_CONV_DOMAIN):
        for ops in _BUCKET_PROBE_OPS:
            rows.append(f"BUCKET\t{m}\t{ops}\t{isa_bucket(m, ops)}")
            # ⛔ D260: and `is_packed`, which decides every ORIGIN cell the same
            # document publishes; a packed-rule change left the stamp unmoved too
            rows.append(f"PACKED\t{m}\t{ops}\t{int(is_packed(m, ops))}")
    rh = hashlib.sha256("\n".join(rows).encode()).hexdigest()[:16]
    return len(names_of(model)), h, rh

RESIDUE_HEAD = "## AVX-512: what no row credits"


def avx512_residue(results, model):
    """⭐ Row 292 (D582): ({(bucket, mnemonic): {column: n}}, {class: n}, why) over every column's `miss_by_ext`, in the AVX-512
    buckets: the instances `_decide` classes neither `silicon-evex` nor `bound`. `why` is None, or the identity that failed:
    all classes must sum to the bucket tables' AVX-512 instances, and `silicon-evex` to the published EVEX lines, so a
    partial reading is refused and never printed as a short list."""
    rows, by = collections.defaultdict(dict), collections.Counter()
    cols = {g: c for g, c in results.items() if isinstance(c, dict) and "miss_by_ext" in c}
    for g in sorted(cols):
        for m, exts in cols[g]["miss_by_ext"].items():
            mn = m.replace(" (vector operand)", "")
            for e, n in exts.items():
                if e in AVX512_BUCKETS:
                    k = _decide(mn, e, model)[2]
                    by[k] += n
                    if k not in ("silicon-evex", "bound"):
                        rows[(e, mn)][g] = rows[(e, mn)].get(g, 0) + n
    want = sum(n for c in cols.values() for e, n in c["ext"].items() if e in AVX512_BUCKETS)
    line = sum(c.get("silicon_evex", 0) for c in cols.values())
    why = None
    if sum(by.values()) != want:
        why = f"the classes sum to {sum(by.values()):,}, the bucket tables to {want:,}"
    elif by["silicon-evex"] != line:
        why = f"`silicon-evex` sums to {by['silicon-evex']:,}, the published EVEX lines to {line:,}"
    return dict(rows), dict(by), why


def residue_section(results, model):
    """⭐ Row 292 (D582): (the section's text, why it is refused or None). One function writes it and `--check` re-derives it."""
    rows, by, why = avx512_residue(results, model)
    if why:
        return "", why
    left = sum(sum(c.values()) for c in rows.values())
    out = [RESIDUE_HEAD, "",
           f"{left:,} of {sum(by.values()):,} AVX-512 instances are credited by no row: neither on an EVEX line "
           f"({by.get('silicon-evex', 0):,}) nor to a bound ({by.get('bound', 0):,}). This table ORDERS WORK. Its counts are summed over "
           f"columns of different classes, so no percentage is taken of them (the rule above stands). An instance here "
           f"is one the census does not credit; some the model may still step (an under-claim is listed, never hidden).", "",
           "| instances | mnemonic | bucket | columns |", "|---:|---|---|---|"]
    for (e, m), c in sorted(rows.items(), key=lambda x: (-sum(x[1].values()), x[0])):
        out.append(f"| {sum(c.values()):,} | `{m}` | {e} | " + ", ".join(f"{g} {n:,}" for g, n in sorted(c.items())) + " |")
    return "\n".join(out) + "\n", None


def residue_drift(text, results, model):
    """⭐ Row 292 (D582): why the document's section is not the one its own JSON derives, or None."""
    want, why = residue_section(results, model)
    if why:
        return why
    i = text.find("\n" + RESIDUE_HEAD + "\n")
    if i < 0:
        return f"the document has no `{RESIDUE_HEAD}` section"
    j = text.find("\n## ", i + 2)
    got = text[i + 1:j if j >= 0 else len(text)].rstrip("\n") + "\n"
    if got == want:
        return None
    a, b = got.split("\n"), want.split("\n")
    k = next((k for k in range(max(len(a), len(b))) if k >= len(a) or k >= len(b) or a[k] != b[k]), 0)
    return f"the section differs from its JSON, first at its line {k + 1}: {(a[k] if k < len(a) else '(absent)')[:80]!r}"


def check_residue(out_path):
    """⭐ Row 292 (D582): `--check`'s second half: the section re-derived from the committed JSON (no corpus needed)."""
    import json
    try:
        text = open(os.path.join(root, out_path), encoding="utf-8").read()
        results = json.load(open(os.path.join(root, out_path + ".json"), encoding="utf-8"))
    except (OSError, ValueError) as e:
        print(f"⛔ D582: {out_path} or its JSON cannot be read ({e}).")
        return 2
    why = residue_drift(text, results, model_mnemonics())
    if why:
        print(f"⛔ D582: {out_path}'s AVX-512 residue: {why}. Regenerate: demand_census.py --corpus <dir>.")
        return 1
    print(f"AVX-512 residue: CLEAN — `{RESIDUE_HEAD}` is what {out_path}.json and `_decide` derive.")
    return 0


def check_stale(out_path):
    model = model_mnemonics()
    n, h, rh = model_stamp(model)
    try:
        text = open(os.path.join(root, out_path), encoding="utf-8").read()
    except OSError:
        print(f"⛔ {out_path} does not exist. Generate it with "
              f"`demand_census.py --corpus <dir>`.")
        return 2
    m = STAMP_RE.search(text)
    if not m:
        print(f"⛔ {out_path} carries no `census-model` stamp, so nothing can "
              f"tell which model its percentages are about. Regenerate it.")
        return 2
    sn, sh, srh = int(m.group(1)), m.group(2), m.group(3)
    # ⛔ WHICH HALF MOVED IS PART OF THE MESSAGE.  D98 was a red that said "the
    # model moved" about a document whose numbers could not move; a reader who
    # cannot tell the halves apart regenerates and believes the result.
    if (sn, sh) != (n, h) or srh != rh:
        which = ("the MODEL and the MAPPING have both moved"
                 if (sn, sh) != (n, h) and srh != rh else
                 "the MODEL has moved" if (sn, sh) != (n, h) else
                 "the MAPPING has moved (the model is unchanged)")
        print(f"⛔ THE CENSUS IS STALE — {which}. {out_path} was generated "
              f"against a model of {sn} mnemonics (sha {sh}, rules {srh}); it "
              f"is now {n} (sha {h}, rules {rh}). Every coverage percentage in "
              f"that document is against the older pair.\n"
              f"   Regenerate: demand_census.py --corpus <dir>  "
              f"(the recipe is in the document).")
        return 1
    # ⭐ D352: the modelled figure reads the model's FORMS, which the mnemonic stamp above cannot see — a new
    # memory-form vector moves no mnemonic. Its INPUTS are hashed (text only, so this runs on any runner).
    fm = FORMS_STAMP_RE.search(text)
    fv, fp, fd = forms_digest(root)
    unread = forms_unread(root)
    if unread:
        print(f"⛔ {len(unread)} probe file(s) yield ZERO forms to the census's model side (D360): {', '.join(unread)}. "
              f"Their forms read as unmodelled in every \"of which the model executes a memory form\" figure, and the "
              f"forms stamp cannot see it, because it hashes what was READ. Teach `forms_inputs` that file's idiom.")
        return 1
    if not fm:
        print(f"⛔ {out_path} carries no `census-forms` stamp, so nothing can tell which of the model's forms its "
              f"modelled figures are about (D352). Regenerate it.")
        return 1
    if (int(fm.group(1)), int(fm.group(2)), fm.group(3)) != (fv, fp, fd):
        print(f"⛔ THE CENSUS IS STALE — the model's FORMS have moved (D352): generated against {fm.group(1)} vectors "
              f"+ {fm.group(2)} probe forms (sha {fm.group(3)}); now {fv} + {fp} (sha {fd}). Every \"of which the model "
              f"executes a memory form\" figure is against the older forms.\n"
              f"   Regenerate: demand_census.py --corpus <dir>.")
        return 1
    print(f"demand-census staleness gate: CLEAN — the document was generated "
          f"against this exact model ({n} mnemonics, sha {h}) AND this exact "
          f"mapping (rules {rh}).")
    return 0

CELL_LABEL = {
    "AA": "both routes say HAND-WRITTEN",
    "CC": "both routes say compiler-emitted",
    "AC": "ISA-suffixed name, but the body is not packed SIMD",
    "CA": "packed-SIMD body, but no ISA suffix in the name",
    "U":  "no function symbol covers this address",
    "-":  "this column has no symbol map",
}

def _decide(m, ext, model):
    """⛔⛔ THE ONE PLACE the covered/not-covered decision is made — (roster,
    covered, class) for a single (mnemonic, ISA-bucket) pair.

    ⚠️ IT IS A FUNCTION BECAUSE IT USED NOT TO BE.  `_split`'s docstring has
    claimed since D66 that it is "the one place", and `ext_table` re-implemented
    the same three-conjunct test forty lines below it — a duplicate born in
    agreement, which diverges on the next ordinary edit and would have diverged
    on THIS one, silently leaving the P2 candidate list computed by the old rule
    while the headline moved ([[feedback-duplicate-born-in-agreement]]).  The
    conservation arm in `--selftest` fails if any second implementation appears:
    covered + the ext buckets must equal the column total, exactly."""
    # ⭐ Z2-12 (D589 §2): a modifier under a write mask is decided EXACTLY as its unmasked spelling is (the same key, the same class), so the
    # masked credit cannot drift from the table that gives the unmasked one.
    if ext in AVX512_MODK:
        return _decide(m, AVX512_MODK[ext], model)
    r = to_roster(m, ext, model)
    if r is None:
        return None, False, "unmapped"
    # ⭐ D367: a LOCK-prefixed form is covered when the model DERIVES its mnemonic as lockable (and runs it
    # differentially); the bucket's own ruling stays False, so every other locked form is still refused.
    if ext == LOCK_BUCKET and r in lockable_of(model) and r in model:
        return r, True, "mapped"
    # ⭐ D449: a T-bound row is its own class in each bucket its table names (legacy xmm, VEX.128, VEX.256), before the
    # scope ruling: credited on its own labelled line, never in (a), the silicon line (b) or the VEX line.
    if ext in BOUND_EXT and r in bound_of(model):
        return r, False, "bound"
    # ⭐ Z3-C10b (D543 §2): and a `boundTable` row whose note declares EVEX.128/256/512 is that class in `AVX-512 (register
    # file)` ONLY, as D483 §2.6 rules for an EVEX silicon row: its masked, broadcast or rounding spellings and its EVEX
    # spellings at registers 0-15 (the other two AVX-512 buckets) stay out of scope, and every other T-bound row's AVX-512
    # spelling keeps its bucket's ruling (D449 §13).
    if ext == AVX512_REG and r in bound_evex_of(model):
        return r, False, "bound"
    if not form_in_scope(ext):
        # ⭐ D342 (a): a VEX.128 instruction is outside (a)'s scope (the model's VEX forms are not in the
        # published figures), but one whose mnemonic is a VEX-table row or a siliconTable row is credited
        # in that row's OWN labelled class rather than filed as unrepresentable.
        if ext == VEX128 and r in vex_of(model):
            return r, False, "vex"
        # ⭐ D344 (V6): the same class at VEX.256 — credited by mnemonic within the bucket, as VEX.128 is.
        if ext == YMM and r in vex_of(model):
            return r, False, "vex"
        # ⭐ D369: and at `AVX (state)`, for the VEX-only rows (`vzeroupper`); the bucket's own scope ruling is unchanged.
        if ext == AVX_STATE and r in vex_of(model):
            return r, False, "vex"
        # ⭐ D437: and a siliconTable row there (`vzeroall`, VEX.256 and operand-less) in the silicon class. Without it,
        # VZEROALL's 46 glibc instructions read out-of-scope beside a row that models them (D437 §13).
        if ext == AVX_STATE and r in silicon_of(model):
            return r, False, "silicon-vex"
        if ext == VEX128 and r in silicon_of(model):
            return r, False, "silicon-vex"
        # ⭐ Z1-2 (D483 §2.6): an EVEX silicon row, in `AVX-512 (register file)` ONLY. Its masked, broadcast or rounding
        # spellings (the other AVX-512 buckets) have rules of their own below, and so do its EVEX spellings at registers
        # 0-15 (D580).
        if ext == AVX512_REG and r in silicon_evex_of(model):
            return r, False, "silicon-evex"
        # ⭐ Z1-4 (D485): a class-A row computed at EVEX by lane reuse, in the same bucket and on the same line, under its
        # own roster name so its VEX credit (the bare name) is untouched.
        if ext == AVX512_REG and r in evex_lane_of(model):
            return evex_name(r), False, "silicon-evex"
        # ⭐ Z3-C4 (D522): a VEX.128-only silicon row computed at EVEX.128, the same way: its silicon credit (the bare
        # name, legacy and VEX.128) is untouched.
        if ext == AVX512_REG and r in evex128_of(model):
            return evex_name(r), False, "silicon-evex"
        # ⭐ Z4-B (D556 §6): an `evexBcstTable` row's unmasked broadcast is credited EXACTLY as its register-file form is (the
        # same key, the same class): `_decide` is asked about that form, so the two cannot drift. Model load refuses a row
        # whose register-file class is not `silicon-evex` (`evex_bcst_refusal`).
        if (ext == AVX512_BCST and r in evex_bcst_of(model)) or (ext == AVX512_RND and r in evex_rnd_of(model)) \
                or (ext == AVX512_SAE and r in evex_sae_of(model)):                  # Z4-R (D557), Z2-8 (D584)
            _rb, _cb, _kb = _decide(m, AVX512_REG, model)
            if _kb == "silicon-evex":
                return _rb, False, _kb
        # ⭐ Z2-1 (D567 §7): a `kmovTable` row in the opmask bucket, credited under its own mnemonic on the EVEX line. The
        # class is DECIDED here, not asked of a register-file form as Z4's are (kmov has none): `silicon-evex`, the class
        # D483 §2.6 gave an EVEX silicon row, because its referee is a processor alone (set BU; x86isa implements no K
        # entry, D566 §2), its instances are in the AVX-512 denominator (AVX512F/BW/DQ), and its state, k0-7, is AVX-512
        # state (XCR0 bit 5). Its VEX encoding does not make it the VEX class: that line is the VEX-table rows, refereed
        # differentially by x86isa (D342), and x86isa runs no kmov.
        if ext == AVX512_KREG and r in kmov_of(model):
            return r, False, "silicon-evex"
        # ⭐ Z2-3a (D571 §10): a masked form (merge or zero, a vector-register destination) of a set BW-W mnemonic, credited
        # EXACTLY as its register-file form is (the same key, the same class), Z4-B's rule: `_decide` is asked about that
        # form, so the two cannot drift. Model load refuses a member whose register-file class is not `silicon-evex`.
        # ⭐ Z2-3b (D579 §6): and a masked STORE of a set CA mnemonic, by the same rule in its own bucket; and, by the same
        # rule again, an UNMASKED form at registers 0-15 (row 288, D580 §3: the register halves are one function, set CB).
        if (ext == AVX512_MASK and r in evex_mask_of(model)) or (ext == AVX512_MSTORE and r in evex_mstore_of(model)) \
                or (ext == AVX512_NONEW and r in evex_low_of(model)):
            _rm, _cm, _km = _decide(m, AVX512_REG, model)
            if _km == "silicon-evex":
                return _rm, False, _km
        # ⭐ Z2-4a (D573 §9): a `kcmpTable` row in the result bucket, credited under `evex:<m>` on the EVEX line. The class is
        # DECIDED here, kmov's way (a compare into a mask has no register-file form to ask): `silicon-evex`, because its
        # referee is a processor alone (set BX; x86isa refuses every EVEX encoding, D481 §1). The key is `evex:<m>`, not
        # the bare name: `vpcmpeqb` is a VEX-table row, and its bare name is that line's key (D573 §2.4).
        # ⭐ Z2-13 (D592): and a doubleword or quadword row with a broadcast, under the same key (set CJ). ⛔ `takes_bcst` is tested HERE too: `vcmpltpd` is a
        # `siliconTable` name, so `to_roster` maps it in every AVX-512 bucket, and it is in `kcmp_of` (`kfcmpTable`).
        if (ext == AVX512_KRES or (ext == AVX512_KRESB and takes_bcst(r))) and r in kcmp_of(model):
            return evex_name(r), False, "silicon-evex"
        # ⭐ Z2-5a (D574 §8): a `kselTable` row in its one bucket (`ksel_bucket`: a blend in the masked bucket, F7 in the
        # mask-into-a-vector bucket), credited under `evex:<m>` on the EVEX line, kcmp's way: the class is decided here,
        # `silicon-evex` (set BY; x86isa refuses every EVEX encoding, D481 §1). The bucket is tested in ONE place,
        # `to_roster`, which maps a row nowhere else; a second test here was dead code (D574 §9's red probe).
        if r in ksel_of(model):
            return evex_name(r), False, "silicon-evex"
        # ⭐ Z2-7 (D581 §6): a `vsibTable` row in its one bucket, credited under `evex:<m>`, kcmp's way (set CC). ⛔ The bucket is
        # tested HERE too, unlike ksel's: five gathers are VEX rows, so `to_roster` maps them in every AVX-512 bucket.
        if r in vsib_of(model) and ext == vsib_bucket(r):
            return evex_name(r), False, "silicon-evex"
        # ⭐ D345 (V7): a silicon row the model implements at VEX.256 too, in the same labelled class.
        if ext == YMM and r in silicon256_of(model):
            return r, False, "silicon-vex"
        # ⭐ D643 (row 309): an x87 `siliconTable` row in `"x87 (st)"`, credited on the silicon line while keeping
        # `EXT_SCOPE["x87 (st)"] = False` so non-x87 differential mnemonics (e.g., `add`) are never over-claimed.
        if ext == "x87 (st)" and r in silicon_of(model):
            return r, False, "silicon"
        return r, False, "outscope"
    # ⭐⭐ D405: an `%mm` form of a `siliconTable` mnemonic with an MMX row is DIFFERENTIAL, class (a): x86isa implements
    # the MMX def-insts it refuses at XMM. No rule here decides it: `to_roster` names it `mm:<m>`, which is in the
    # model and in no silicon set, so the last line covers it and the XMM twin (the bare name) stays (b). The rule
    # that used to sit here decided (a) for `_decide` alone, while `report` keyed by the bare name filed it (b).
    # ⚖️ D337: (b) is NOT covered — it is its own class, counted beside (a)
    if r in silicon_of(model):
        return r, False, "silicon"
    return r, (r in model), "mapped"

def _split(counts, model):
    """(mapped, unmapped, outscope, padding, counts-without-padding), bucketed
    by `_decide` so the whole-column figures and the per-cell figures cannot
    drift apart."""
    mapped = collections.Counter()
    unmapped = collections.Counter()
    outscope = collections.Counter()
    padding = sum(k for key, k in counts.items() if key[1] == "padding")
    rest = {key: k for key, k in counts.items() if key[1] != "padding"}
    for (m, kind, _o, ext), k in rest.items():
        r, _cov, cls = _decide(m, ext, model)
        if cls == "unmapped":
            unmapped[m] += k
        elif cls == "outscope":
            # ⛔ KEYED BY THE MNEMONIC objdump PRINTED, not by the roster name
            # it maps to.  `movq %xmm0, %rax` maps to the roster's `mov`, and
            # writing it `mov (vector operand)` DESTROYS the only word that
            # could be joined against another source: the P2 roster looks these
            # up in K's tree, where the rule is called `movq`, and the folded
            # spelling put 28,019 instructions in "K has no rule for this"
            # while putting `movq` in "K has a rule nobody executes" — the same
            # instructions counted as two opposite residues at once.
            outscope[f"{m} ({kind} operand)"] += k
        else:
            mapped[r] += k
    return mapped, unmapped, outscope, padding, rest

def _covered(counts, model):
    mapped, unmapped, outscope, _pad, rest = _split(counts, model)
    tot = sum(rest.values())
    cov = sum(k for r, k in mapped.items() if r in model)
    return tot, cov

def attribution(name, counts, model, fns, n, n_sym, fh):
    """⛔ PRINTED EVEN WHEN IT IS EMPTY.  A column with no symbol map does not
    silently read as compiler output; it says so, and its cells are `-`."""
    rest = {key: k for key, k in counts.items() if key[1] != "padding"}
    per_cell = collections.Counter()
    per_cell_cov = collections.Counter()
    for (_m, _k, o, _e), k in rest.items():
        per_cell[o] += k
    tot = sum(per_cell.values()) or 1
    fh.write(f"\n#### Hand-written vs compiler-emitted — the confusion matrix\n\n")
    fh.write(f"Symbol maps were found for **{n_sym} of {n}** objects in this column. ")
    if not n_sym:
        fh.write("⛔ **No symbol map: this column is NOT attributed**, and every "
                 "instruction below sits in the `-` cell rather than being "
                 "counted as compiler output.\n\n")
    else:
        fh.write("Rows are the two routes; a cell is a count of INSTRUCTIONS.\n\n")
    fh.write("| cell | what it means | instructions | share | covered by the model |\n")
    fh.write("|---|---|---|---|---|\n")
    for cellk in ("AA", "CA", "AC", "CC", "U", "-"):
        v = per_cell.get(cellk, 0)
        if not v:
            continue
        sub = {key: k for key, k in rest.items() if key[2] == cellk}
        st, sc = _covered(sub, model)
        per_cell_cov[cellk] = sc
        fh.write(f"| `{cellk}` | {CELL_LABEL[cellk]} | {v:,} | "
                 f"{100.0*v/tot:.2f}% | {100.0*sc/st:.1f}% |\n")
    A_name = per_cell.get("AA", 0) + per_cell.get("AC", 0)
    A_body = per_cell.get("AA", 0) + per_cell.get("CA", 0)
    if n_sym:
        fh.write(f"\n- **Hand-written by the NAME route: {A_name:,} "
                 f"({100.0*A_name/tot:.1f}%).** By the BODY route: {A_body:,} "
                 f"({100.0*A_body/tot:.1f}%). The two routes disagree on "
                 f"{per_cell.get('AC',0)+per_cell.get('CA',0):,} instructions "
                 f"({100.0*(per_cell.get('AC',0)+per_cell.get('CA',0))/tot:.1f}%), "
                 f"and that disagreement is the honest width of this split.\n")
        for cellk in ("CA", "AC"):
            top = fns.get(cellk)
            if top:
                names = ", ".join(f"`{nm}`" for nm, _ in top.most_common(6))
                fh.write(f"- The `{cellk}` cell's largest functions: {names}\n")
    return dict(cells={k: v for k, v in per_cell.items()},
                cells_covered={k: v for k, v in per_cell_cov.items()},
                name_route_asm=A_name, body_route_asm=A_body, total=tot)

# ⭐ Row 362 (D634): the `_decide` classes a LABELLED line credits (silicon, VEX table, bound, EVEX). Every other class
# (`unmapped`, `outscope`, `mapped` with no model row) is credited by no row. `report` refuses (exit 3) when the
# labelled part of the bucket table does not sum to those four lines, so this set and the lines cannot drift apart.
LABELLED_CLASSES = frozenset({"silicon", "silicon-vex", "vex", "bound", "silicon-evex"})


def ext_table(name, counts, model, fh):
    """⛔ THE UNCOVERED WORK, BUCKETED BY ISA EXTENSION — the number P2 has to
    price.  The vector buckets are read off the operands; only the GPR bucket
    consults a table, and that table's default is PRINTED.

    ⭐ Row 362 (D634): "NOT covered" here is the complement of the DIFFERENTIAL figure (D337), so a bucket holds
    instructions a labelled line credits as well as those no row credits. glibc's VEX-128 bucket read 9,827 with
    `vmulsd` at its head, and its own author read that as unmodelled: 9,326 of them are credited on a labelled line
    and the 501 no row credits are FMA4. Each row now prints the two parts, and the mnemonics of the second."""
    mapped, unmapped, outscope, _pad, rest = _split(counts, model)
    tot = sum(rest.values()) or 1
    buckets = collections.Counter()
    covered_buckets = collections.Counter()
    labelled_buckets = collections.Counter()
    detail, bare, by_mn = {}, {}, {}
    for (m, _kind, _o, ext), k in rest.items():
        # ⛔ THROUGH `_decide`, NOT PAST IT — this loop used to carry its own
        # copy of the three-conjunct test.
        _r, covered, _cls = _decide(m, ext, model)
        if covered:
            # ⭐ RECORDED, NOT DISCARDED.  A bucket that leaves this table
            # because the model GAINED it reads identically to a bucket that was
            # never there — zero occurrences either way — and the tool that
            # prices P2's remaining work cannot tell "delivered" from "no
            # demand" ([[feedback-unobserved-regions-report-agreement]]).
            covered_buckets[ext] += k
            continue
        buckets[ext] += k
        detail.setdefault(ext, collections.Counter())[m] += k
        if _cls in LABELLED_CLASSES:
            labelled_buckets[ext] += k
        else:
            bare.setdefault(ext, collections.Counter())[m] += k
        # ⭐⭐ AND THE SAME RESIDUE KEYED THE OTHER WAY ROUND.  `miss_all` keys a
        # vector residue as `movq (vector operand)`, which ERASES the register
        # file — so the tool that prices P2 sees one number for a mnemonic and
        # cannot tell MMX demand from XMM demand.  It priced `movq` at rank 9 on
        # 11,109 instructions that are **100% `%mm`**, which no XMM or GPR form
        # in K's tree would close.  The mnemonic and the bucket are both facts
        # this loop already has; only the JOIN was lossy.
        # ⛔ D337: KEYED AS `miss_all` KEYS IT — the roster name for a mapped,
        # in-scope instruction (`andnl` -> `andn`), the printed mnemonic
        # otherwise.  Until D337 no mapped instruction was ever uncovered, so the
        # two keyings agreed by accident; the first silicon GPR rows split them
        # and p2_roster's shared-denominator check refused (`rorx`: 398 by
        # mnemonic, 0 by bucket).
        key = roster_mnemonic(_r) if (_r is not None and form_in_scope(ext)) else m
        by_mn.setdefault(key, collections.Counter())[ext] += k
    fh.write("\n#### What is NOT covered, bucketed by ISA extension\n\n")
    fh.write("NOT covered means outside the differential figure (D337). Part of each bucket is credited on a "
             "labelled line above (silicon, VEX table, bound or EVEX); the rest is credited by no row, and its "
             "mnemonics are the last column (D634).\n\n")
    fh.write("| bucket | occurrences | share of column | on a labelled line | by no row | the mnemonics in it "
             "| the mnemonics no row credits |\n")
    fh.write("|---|---|---|---|---|---|---|\n")
    for ext, k in buckets.most_common():
        top = ", ".join(f"`{m}`" for m, _ in detail[ext].most_common(6))
        none = ", ".join(f"`{m}`" for m, _ in bare[ext].most_common(6)) if ext in bare else "—"
        lab = labelled_buckets.get(ext, 0)
        fh.write(f"| {ext} | {k:,} | {100.0*k/tot:.2f}% | {lab:,} | {k - lab:,} | {top} | {none} |\n")
    return ({e: k for e, k in buckets.items()},
            {e: k for e, k in covered_buckets.items()},
            {m: dict(c) for m, c in by_mn.items()},
            {e: k for e, k in labelled_buckets.items()})

def shape_split(mem, model):
    """⭐ STATUS 7c — (differential, silicon, VEX) MEMORY-FORM counts, by the SAME `_split` and the same three set
    tests `report` uses for the credited figures, over the memory-form tally `_classify` kept beside them."""
    mapped, _u, _o, _p, _r = _split(mem, model)
    sil_set, vex_set = silicon_of(model), vex_of(model)
    return (sum(k for r, k in mapped.items() if r in model),
            sum(k for r, k in mapped.items() if r in sil_set),
            sum(k for r, k in mapped.items() if r in vex_set and r not in sil_set))


def _shape(credited, mem_n):
    """The split printed beside a credited figure: register-form, memory-form."""
    return f" (register-form {credited - mem_n:,} · memory-form {mem_n:,})"


# ── ⭐ D352 (STATUS 7d): the MODELLED part of each memory-form figure ─────────
# The model's forms are classified by the SAME `_classify` and keyed by the SAME
# `to_roster`, so demand and model meet under one rule, never a second one.  The
# population is what the model EXECUTES: every differential vector's bytes, and
# the instruction under test in every `hwprobe/*_ops.S` (the line after an
# `AT(...)` label, or after `LOAD` in `sse_ops.S`, the oldest probe).  A form the
# AST can express and no row runs is not counted, so the figure can only
# under-count.  ⚠️ NOT the `_ops.S` files whole: their PRE/POST loads
# (`vmovdqu`, `movq`, …) would read as modelled forms.

def forms_inputs(root_dir):
    """(vector rows [(id, mnemonic, bytes)], probe lines [(file, line)]) — the
    model side's INPUTS, as text.  Pure parsing: runs on any box, so the staleness
    stamp below can be checked where no x86 assembler exists.
    ⭐ D581: a `UDAT(…)` label is the fourth idiom, and yields NO form: its bytes are an encoding that does not exist (a gather
    with `{z}`, with EVEX.aaa = 0 or with EVEX.b), carried so that a processor can refuse it. Excluded by the label's name
    alone; an `AT(…)` function that does not decode still makes `model_forms` refuse."""
    import glob
    src = open(os.path.join(root_dir, "Tests", "Vectors.lean"), encoding="utf-8").read()
    vecs = []
    for part in re.split(r'\{\s*id := "', src)[1:]:
        rec = part.split('id := "')[0]
        vid = part.split('"', 1)[0]
        mm = re.search(r'mnemonic := "([^"]+)"', rec)
        bb = re.search(r'bytes := "([0-9a-fA-F]+)"', rec)
        if mm and bb:
            vecs.append((vid, mm.group(1), bb.group(1).lower()))
    probes = []
    for f in sorted(glob.glob(os.path.join(root_dir, "hwprobe", "*_ops.S"))):
        lines = open(f, encoding="utf-8").read().split("\n")
        for i, line in enumerate(lines):
            t = line.strip()
            # three idioms (D360): an `AT(…)` label, or a `LOAD`/`LOAD4` load macro, then the form on the next
            # line; or `OP(name, form)` inline (`shuf_ops.S`), whose form is everything after the first comma
            if t.startswith("AT(") or re.fullmatch(r"LOAD[0-9]*", t):
                j = i + 1
                while j < len(lines) and not lines[j].strip():
                    j += 1
                ins = lines[j].split("/*")[0].strip() if j < len(lines) else ""
                probes.append((os.path.basename(f), ins))
            elif t.startswith("OP("):
                body = t[len("OP("):].split("/*")[0].strip()
                ins = body.split(",", 1)[1].strip() if "," in body else ""
                if ins.endswith(")") and ins.count(")") > ins.count("("):
                    ins = ins[:-1].rstrip()      # the macro call's own closing parenthesis
                probes.append((os.path.basename(f), ins))
    return vecs, probes


def forms_unread(root_dir, probes=None):
    """The `hwprobe/*_ops.S` files from which `forms_inputs` read ZERO forms (D360).  A file written in an idiom the
    parser does not know is not a file with no forms — it is a file the census cannot read, and its forms would be
    reported as unmodelled.  `shuf_ops.S` (41 inline `OP(…)` forms) sat here from D352 to D360.  ⚠️ LIMIT: a file
    that MIXES a known idiom with an unknown one yields some forms and passes this check (`sse_ops.S`'s `LOAD4`, D360)."""
    import glob
    if probes is None:
        probes = forms_inputs(root_dir)[1]
    seen = {f for f, _l in probes}
    return sorted(os.path.basename(f) for f in glob.glob(os.path.join(root_dir, "hwprobe", "*_ops.S"))
                  if os.path.basename(f) not in seen)


def forms_digest(root_dir):
    import hashlib
    vecs, probes = forms_inputs(root_dir)
    blob = "\n".join(f"V\t{v}\t{m}\t{b}" for v, m, b in vecs) + "\n" + \
           "\n".join(f"P\t{f}\t{l}" for f, l in probes)
    return len(vecs), len(probes), hashlib.sha256(blob.encode()).hexdigest()[:16]


# objdump's spellings of a PREFIX in the mnemonic column; a vector whose disassembly is one of these is
# exempted from the mnemonic check, by name, and counted where the run reports
FORMS_PREFIX_SPELLINGS = frozenset({"rep", "repne", "addr32", "data16", "lock"})


def forms_from_lines(lines, model):
    """objdump lines of the model's own forms -> ({(roster, bucket)} with a
    register form, {(roster, bucket)} with a memory form).  `_classify` and
    `to_roster`, nothing else, so a rule change moves both sides at once."""
    mem = collections.Counter()
    c = _classify(lines, None, None, mem)
    reg, msk = set(), set()
    for key, k in c.items():
        m, kind, _o, ext = key
        if kind == "padding":
            continue
        r = to_roster(m, ext, model)
        if r is None:
            continue
        if mem[key] > 0:
            msk.add((r, ext))
        if k - mem[key] > 0:
            reg.add((r, ext))
    return reg, msk


def model_forms(root_dir, model, tmp):
    """Assemble the model's forms into one x86-64 object, disassemble it with the
    census's own objdump command, and classify it.  Returns (reg, mem, note) or
    (None, None, why) — a REFUSAL, never an empty set read as 'nothing modelled'."""
    vecs, probes = forms_inputs(root_dir)
    if not vecs or not probes:
        return None, None, f"the model side parsed EMPTY (vectors {len(vecs)}, probe lines {len(probes)})"
    unread = forms_unread(root_dir, probes)
    if unread:
        return None, None, (f"{len(unread)} probe file(s) yield ZERO forms, so their forms would read as unmodelled "
                            f"(D360): {', '.join(unread)} — teach `forms_inputs` that file's idiom")
    if any(not l for _f, l in probes):
        return None, None, "a probe label is followed by no instruction"
    asm = [".text"]
    for i, (_v, _m, b) in enumerate(vecs):
        asm.append(f".globl _v{i}\n_v{i}:\n  .byte " + ",".join("0x" + b[k:k+2] for k in range(0, len(b), 2)))
    for i, (_f, l) in enumerate(probes):
        asm.append(f".globl _p{i}\n_p{i}:\n  {l}")
    S, O = os.path.join(tmp, "forms.S"), os.path.join(tmp, "forms.o")
    open(S, "w", encoding="utf-8").write("\n".join(asm) + "\n")
    r = subprocess.run(["clang", "-target", "x86_64-apple-macos11", "-c", S, "-o", O],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None, None, f"the assembler refused the model's forms (rc {r.returncode}): {r.stderr[:300]}"
    # ⭐ D388 (paper's LOW 2 on D385): WITH the raw bytes, so the model's own forms are bucketed by `raw_split` exactly
    # as the corpus is. Bucketing them by text alone would put an EVEX model form on one side of the join and its corpus
    # instance on the other, with no red.
    d = subprocess.run(OBJDUMP_DISASM + [O], capture_output=True, text=True)
    lines = d.stdout.split("\n")
    # one instruction per symbol, or the population is not what it claims to be
    per, cur, bad = collections.Counter(), None, []
    for ln in lines:
        mm = re.match(r'^[0-9a-f]+ <(_[vp]\d+)>:', ln)
        if mm:
            cur = mm.group(1)
        elif cur and re.match(r'^\s+[0-9a-f]+:\s', ln) and raw_split(ln)[0].split(":", 1)[1].strip() != "lock":
            # ⭐ D388: through `raw_split`, so the bytes (`f0`) are not read as the text after the address
            # a LOCK prefix is printed on its own line; `_classify` attributes it to the next one
            per[cur] += 1
    want = len(vecs) + len(probes)
    bad = [k for k, n in per.items() if n != 1]
    if len(per) != want or bad:
        return None, None, (f"the disassembly does not have one instruction per form: {len(per)} symbols of "
                            f"{want}, {len(bad)} with a count other than 1 (e.g. {bad[:5]})")
    # each vector's declared mnemonic must be what its bytes disassemble to, under `to_roster` — except where
    # objdump prints a PREFIX as the mnemonic (`repe` as `rep`, a 32-bit-address `loop` as `addr32`), which is
    # exempted BY NAME and counted in the note, never silently
    syms, cur = {}, None
    for ln in lines:
        mm = re.match(r'^[0-9a-f]+ <(_[vp]\d+)>:', ln)
        if mm:
            cur = mm.group(1); syms[cur] = []
        elif cur:
            syms[cur].append(ln)
    exempt, wrong = collections.Counter(), []
    for i, (vid, mn, _b) in enumerate(vecs):
        keys = _classify(syms[f"_v{i}"], None, None, collections.Counter())
        # ⭐ D405: a twin vector declares the bare mnemonic (`pmullw`) and its `%mm` bytes map to the twin name
        if any(to_roster(k[0], k[3], model) in (mn, mm_twin(mn)) for k in keys):
            continue
        objm = {k[0] for k in keys}
        if objm and objm <= FORMS_PREFIX_SPELLINGS:
            exempt[mn] += 1
        else:
            wrong.append((vid, mn, sorted(objm)))
    if wrong:
        return None, None, (f"{len(wrong)} vector(s) whose bytes disassemble to another mnemonic: {wrong[:5]}")
    reg, msk = forms_from_lines(lines, model)
    ex = ", ".join(f"{m} {k}" for m, k in sorted(exempt.items())) or "none"
    return reg, msk, (f"{len(vecs)} vectors + {len(probes)} probe forms; {sum(exempt.values())} vector(s) whose "
                      f"disassembly names a prefix, exempted from the mnemonic check by name ({ex})")


def modelled_mem(mem, model, msk):
    """(differential, silicon, VEX) memory-form demand for which the model EXECUTES
    a memory form at the same (roster name, bucket) — the same keys and the same
    `_decide` classes as `shape_split`, filtered by `msk`."""
    sil_set, vex_set = silicon_of(model), vex_of(model)
    cov = sil = vex = 0
    for (m, kind, _o, ext), k in mem.items():
        if kind == "padding":
            continue
        r, _c, cls = _decide(m, ext, model)
        if cls in ("unmapped", "outscope") or (r, ext) not in msk:
            continue
        if r in sil_set:
            sil += k
        elif r in vex_set:
            vex += k
        elif r in model:
            cov += k
    return cov, sil, vex


def _shape_modelled(credited, mem_n, mod_n):
    return (f" (register-form {credited - mem_n:,} · memory-form {mem_n:,}, of which the model "
            f"executes a memory form for {mod_n:,})")


def report(name, counts, model, fh, fns=None, n=0, n_sym=0, mem=None, msk=None):
    mapped, unmapped, outscope, padding, rest = _split(counts, model)
    counts = rest
    tot = sum(counts.values())
    covered = sum(k for r, k in mapped.items() if r in model)
    # ⚖️ D337: (b) is carved out of "mapped to a name the model does not
    # differentially cover" and printed on its own line — never added to (a)
    sil_set = silicon_of(model)
    silicon = sum(k for r, k in mapped.items() if r in sil_set)
    # ⭐ D342 (a): the VEX table's line, carved out the same way and never added to (a)
    vex_set = vex_of(model)
    vexn = sum(k for r, k in mapped.items() if r in vex_set and r not in sil_set)
    # ⭐ D449: the T-bound line, carved out the same way and never added to any exact figure
    bnd_set = bound_of(model)
    boundn = sum(k for r, k in mapped.items() if r in bnd_set)
    # ⭐ Z1-2 (D483): the EVEX line, carved out the same way and never added to any other figure
    # ⭐ Row 282 (D576): its keys are DERIVED (`evex_line_keys`: every key `_decide` credits `silicon-evex`). They were a list
    # of tables, one term per credit (the silicon rows D483, the lane rows D485, the 128 rows D522, kmov D567, kcmp D573, ksel
    # D574), added at each credit's own decision.
    evx_set = evex_line_keys(model)
    evexn = sum(k for r, k in mapped.items() if r in evx_set)
    out_of  = sum(k for r, k in mapped.items() if r not in model) - silicon - vexn - boundn - evexn
    unk     = sum(unmapped.values())
    oos     = sum(outscope.values())
    # ⭐ STATUS 7c: the operand-shape split of each credited figure, or nothing when no tally was kept
    cov_m, sil_m, vex_m = shape_split(mem, model) if mem is not None else (None, None, None)
    # ⭐ D352 (STATUS 7d): the modelled part of each memory-form figure, when the model's forms were read
    cov_x, sil_x, vex_x = modelled_mem(mem, model, msk) if (mem is not None and msk is not None) else (None, None, None)
    _sp = (lambda cred, m: "" if m is None else _shape(cred, m))
    def sp(cred, m, x=None):
        return _sp(cred, m) if (m is None or x is None) else _shape_modelled(cred, m, x)
    fh.write(f"\n### {name}\n\n")
    fh.write(f"- **{tot:,} instructions** over "
             f"{len(set(m for m, _k, _o, _e in counts))} "
             f"distinct objdump mnemonics.\n")
    if padding:
        fh.write(f"- ⛔ **{padding:,} `int3` in runs of two or more were counted as "
                 f"PADDING and excluded** from the line above and from every "
                 f"percentage below. Before this exclusion they were "
                 f"{100.0*padding/(tot+padding):.1f}% of this column.\n")
    fh.write(f"- **Covered by the model (differentially tested mnemonics): "
             f"{covered:,} ({100.0*covered/tot:.1f}%).**{sp(covered, cov_m, cov_x)}\n")
    if sil_set:
        fh.write(f"- ⚙ **Implemented, {SILICON_LABEL}: {silicon:,} "
                 f"({100.0*silicon/tot:.2f}%)**{sp(silicon, sil_m, sil_x)} — counted as NOT covered above, "
                 f"printed beside the differential figure and never summed into it "
                 f"(D337).\n")
    if vex_set:
        fh.write(f"- ⚙ **{VEX_LABEL}: {vexn:,} ({100.0*vexn/tot:.2f}%)**{sp(vexn, vex_m, vex_x)} — VEX.128 and VEX.256 instructions whose "
                 f"mnemonic is a VEX-table row, credited by mnemonic within the bucket (memory forms included, "
                 f"modelled or not: the 'of which' figure is the modelled part, D352); counted as NOT covered above, printed beside it and "
                 f"never summed into it (D342, D344).\n")
    if bnd_set:
        fh.write(f"- ⚙ **Implemented to a BOUND (T-bound, D449): {boundn:,} ({100.0*boundn/tot:.2f}%)** — legacy, VEX.128 and "
                 f"VEX.256 instructions whose mnemonic is a `boundTable` row, and the `{AVX512_REG}` instructions of its "
                 f"EVEX rows (D543) ({BOUND_LABEL}); counted as NOT covered above, "
                 f"printed beside it and never summed into it or into the silicon or VEX line.\n")
    if evx_set:
        fh.write(f"- ⚙ **Implemented at EVEX (Z1-2, D483): {evexn:,} ({100.0*evexn/tot:.2f}%)** — AVX-512 instructions in "
                 f"`{AVX512_REG}` whose mnemonic is a `siliconTable` row whose note declares `{EVEX_NOTE}` ({EVEX_LABEL}), or an "
                 f"`evexLaneTable` row (class A, computed by lane reuse, set AV, D485), or an `evex128Table` row (class C's "
                 f"family C4, a VEX.128-only row at EVEX.128, set BD, D522); and, in `{AVX512_BCST}`, an `evexBcstTable` row's "
                 f"unmasked `{{1toN}}` instructions, under its register-file key (Z4-B, set BR, D556), and in `{AVX512_RND}` an `evexRndTable` row's unmasked "
                 f"`{{er}}` instructions, the same way (Z4-R, set BS, D557), and in `{AVX512_SAE}` an `evexSaeTable` row's unmasked "
                 f"`{{sae}}` instructions (Z2-8, set CD, D584), and each of the three under a write mask too, in `{AVX512_RNDK}`, "
                 f"`{AVX512_SAEK}` and `{AVX512_BCSTK}` (Z2-12, set CH, D589); and in `{AVX512_KREG}` a `kmovTable` row's "
                 f"instructions, under its own mnemonic, an opmask instruction having no register-file form (Z2-1 and "
                 f"Z2-2, sets BU and BV, D567 and D569); and in `{AVX512_MASK}` a masked instruction, merge or zero, "
                 f"of a mnemonic of set BW-W's population (credited unmasked, a register destination, no MXCSR "
                 f"arithmetic: `{EVEX_MASK_POP}`) or of set CL's (a packed add, subtract or multiply: `{EVEX_FPMASK_POP}`, Z2-13, D594), under "
                 f"its register-file key (Z2-3a, set BW, D571); and in "
                 f"`{AVX512_KRES}` a `kcmpTable`, `kfcmpTable` or `kbitTable` row's instructions, under `evex:<m>`, a result into a mask having no "
                 f"register-file form (Z2-4a, set BX, D573), and in `{AVX512_KRESB}` a `kcmpTable` doubleword or quadword row's, under the same key "
                 f"(Z2-13, set CJ, D592); and in `{AVX512_MASK}` and `{AVX512_KSRC}` a `kselTable` "
                 f"row's instructions, under `evex:<m>`, a blend selected by a mask, a compression (Z2-13, set CK, D593) or a mask into a vector having no "
                 f"credited form elsewhere (Z2-5a, set BY, D574), a doubleword or quadword blend with a broadcast too, in `{AVX512_BCSTK}` "
                 f"and `{AVX512_BCST}` (set CJ, D592); and in `{AVX512_MSTORE}` a masked store of a mnemonic of "
                 f"set CA's population (`{EVEX_MSTORE_POP}`), under its register-file key (Z2-3b, D579); and in "
                 f"`{AVX512_NONEW}` an instruction at registers 0-15 whose mnemonic a committed silicon function runs in "
                 f"that bucket, under its register-file key (sets AT to CB, D580); and in `{AVX512_MASK}` and "
                 f"`{AVX512_MSTORE}` a `vsibTable` row's instructions, a gather and a scatter, under `evex:<m>`, neither "
                 f"having an unmasked form (Z2-7, set CC, D581); "
                 f"counted as NOT covered above, printed beside it and never summed into it or into any other line.\n")
    if mem is not None:
        fh.write("- ⚠️ **The shape split beside each credited figure is MEASURED, not modelled** (STATUS 7c): a "
                 "mnemonic is credited within its bucket WHATEVER its operand form, so a memory-form count beside a "
                 "figure is credited whether or not the model has that form. `is_mem_form` = an addressing mode in the "
                 "operands.\n")
    if msk is not None:
        fh.write("- ⭐ **D352 (STATUS 7d): \"of which the model executes a memory form for\" is the MODELLED part** — "
                 "memory-form demand whose (roster name, bucket) the model runs a memory form of, in a differential "
                 "vector or a processor probe, classified by the same `_classify`. One memory form stands for every "
                 "addressing mode at that (name, bucket); a form the AST has and no row runs is not counted, so it "
                 "can only under-count.\n")
    fh.write(f"- Mapped to a roster name the model does not have: {out_of:,} "
             f"({100.0*out_of/tot:.1f}%).\n")
    fh.write(f"- Mapped to a roster name the model HAS, but in a form its state "
             f"cannot represent — an MMX, `%ymm`, `%zmm`, `%k` or x87 register, "
             f"a VEX encoding, or a `lock` prefix on a form the model does not "
             f"list as lockable (`Lockable:` in docs/COVERAGE.md): {oos:,} ({100.0*oos/tot:.2f}%) — "
             f"counted as NOT covered.\n")
    fh.write(f"- Not mapped at all, and therefore counted as NOT covered: "
             f"{unk:,} ({100.0*unk/tot:.1f}%).\n\n")
    fh.write("| rank | mnemonic | occurrences | share | in the model? |\n")
    fh.write("|---|---|---|---|---|\n")
    merged = collections.Counter()
    for r, k in mapped.items():
        merged[r] += k
    for m, k in unmapped.items():
        merged["`" + m + "`  *(unmapped)*"] += k
    for m, k in outscope.items():
        merged[m] += k
    for i, (m, k) in enumerate(merged.most_common(30), 1):
        plain = m.strip("`").split("`")[0]
        # ⛔ D344: an UNMAPPED key names a spelling no roster row took (e.g. `vpaddd` at zmm), so it is never in
        # the model whatever its bare name matches. Until D344 such a row printed "⚙ VEX table only": V5's dav1d
        # table showed `vpaddd` 4,078 (ymm 2,975 + zmm 1,103, all unmapped) under that label.
        yes = ("—" if m.endswith("*(unmapped)*")
               else "✅" if plain in model else "⚙ silicon only" if plain in sil_set
               else "⚙ T-bound only" if plain in bnd_set
               else "⚙ VEX table only" if plain in vex_set else "—")
        fh.write(f"| {i} | `{plain}` | {k:,} | {100.0*k/tot:.2f}% | {yes} |\n")
    fh.write(f"\n**The ranked list of mnemonics the model does NOT cover** "
             f"(the P2 roster candidates, by demand):\n\n")
    fh.write("| rank | mnemonic | occurrences | share | referee |\n|---|---|---|---|---|\n")
    miss = collections.Counter()
    for r, k in mapped.items():
        if r not in model:
            miss[roster_mnemonic(r)] += k
    for m, k in unmapped.items():
        miss[m] += k
    for m, k in outscope.items():
        miss[m] += k
    for i, (m, k) in enumerate(miss.most_common(25), 1):
        ref = ("⚙ silicon (hwprobe), implemented" if (m in sil_set or mm_twin(m) in sil_set)
               else "⚙ T-bound (hwprobe, to a bound, D449), implemented" if m in bnd_set
               else "⚙ VEX table (differential, D341), implemented" if m in vex_set else "—")
        fh.write(f"| {i} | `{m}` | {k:,} | {100.0*k/tot:.2f}% | {ref} |\n")
    att = attribution(name, counts, model, fns or {}, n, n_sym, fh)
    ext, ext_covered, miss_by_ext, ext_labelled = ext_table(name, counts, model, fh)
    # ⛔ Row 362 (D634): the bucket table's labelled part is decided by CLASS and the four lines above by SET, so the
    # two are compared on every run, and a difference refuses rather than prints a table that disagrees with its lines.
    _lines = silicon + vexn + boundn + evexn
    if sum(ext_labelled.values()) != _lines:
        print(f"⛔ D634: {name}: the bucket table credits {sum(ext_labelled.values()):,} on a labelled line, the four "
              f"lines {_lines:,} (silicon {silicon:,}, VEX {vexn:,}, bound {boundn:,}, EVEX {evexn:,}); "
              f"LABELLED_CLASSES and the lines' sets disagree. Nothing written.")
        sys.exit(3)
    # ⚠️ THE FULL uncovered map rides in the JSON, not just the top 40.  The P2
    # roster is priced by JOINING K's SIMD forms against this demand, and a
    # truncated list would price the tail at zero — which is the direction that
    # makes a roster look cheaper than it is.
    return dict(total=tot, covered=covered, pct=100.0*covered/tot,
                silicon=silicon, silicon_pct=100.0*silicon/tot,
                silicon_all={r: k for r, k in mapped.items() if r in sil_set},
                vex=vexn, vex_pct=100.0*vexn/tot,
                vex_all={r: k for r, k in mapped.items() if r in vex_set and r not in sil_set},
                bound=boundn, bound_pct=100.0*boundn/tot,
                bound_all={r: k for r, k in mapped.items() if r in bnd_set},
                silicon_evex=evexn, silicon_evex_pct=100.0*evexn/tot,
                silicon_evex_all={r: k for r, k in mapped.items() if r in evx_set},
                miss=miss.most_common(40), miss_all=dict(miss),
                attribution=att, ext=ext, ext_covered=ext_covered,
                miss_by_ext=miss_by_ext, ext_labelled=ext_labelled,
                # ⭐ STATUS 7c: the memory-form part of each credited figure (None when no tally was kept)
                covered_mem=cov_m, silicon_mem=sil_m, vex_mem=vex_m,
                # ⭐ D352 (STATUS 7d): the modelled part of each memory-form figure (None when not read)
                covered_mem_modelled=cov_x, silicon_mem_modelled=sil_x, vex_mem_modelled=vex_x)

def differential_reference(model):
    """The reference model for `check_no_pooling`: every implemented mnemonic
    minus `siliconTable` READ FRESH FROM THE TREE, as a plain set.  ⛔ Never the
    `Model` the report used: a model that pooled would then be its own referee.
    ⭐ D367: it carries the lockable line (read fresh, like the silicon list), because a LOCK credit is class
    (a), differential, and a reference without it would read every credited locked form as pooled silicon."""
    # ⭐ D402: and the MMX line, read fresh from COVERAGE.md by D367's rule. An MMX move is class (a), differential;
    # a reference without the line read every credited `%mm` form as pooled (ffmpeg 6,797 on the first run).
    # ⭐ D405: and the twin names, read fresh (COVERAGE.md's MMX rows ∩ `siliconTable`), never the model's own set.
    cov = open(os.path.join(root, "docs", "COVERAGE.md"), encoding="utf-8").read()
    # ⭐ D407: and the processor-refereed MMX forms, read fresh by the model's own reader: they are class (b), neither in
    # the differential set nor D405 twins. Without this the reference credited pshufw and the three twins (ffmpeg +922).
    # ⭐ D409 (A): and the MMX-ONLY twins (every COVERAGE.md row an MMX row, read fresh by the model's reader), which are
    # twins BY NAME. Step (i) taught the model this and not this referee, so the referee credited bare `paddusb` (its XMM
    # form, which the model refuses) and read the model's correct figure as pooled: dav1d 195,838 against 196,088, rc 3.
    # ⭐ D411: and the SPLIT members (a section member whose XMM row is differential), read fresh by the model's rule. Their
    # bare name stays in the differential set, so the XMM form is credited, and they are passed as `mmx_split` (never as a
    # section: this reference stays silicon-free), so a `%mm` spelling maps to `mm:<m>`, which this referee never credits.
    # Before this, the referee dropped bare `pmovmskb` with the rest of the section. That lost its XMM form (cc1: 5,379,794
    # with the silicon rows against 5,379,793 without, rc 3): the subject taught and the referee not, D409 (A)'s shape
    # again. ⚠️ Passing the split as `mmx_silicon` gave the reference a silicon set, and check_no_pooling then demoted it to a
    # plain set and lost its MMX line (5,379,712, rc 3).
    _mx, _si, _ms = mmx_rows(cov), silicon_mnemonics(), mmx_silicon_rows(cov)
    _mo = mmx_only_rows(cov) - _si - _ms
    _split = mmx_split_rows(cov) - _si
    # ⭐ D416: and the MMX shifts modelled at both count shapes, read fresh by the model's own reader: a referee without them
    # would read every credited count-form shift as pooled.
    # ⭐ D449: and the T-bound rows, read FRESH from `boundTable` (never the model's own set): they are no differential form, so
    # a referee that kept them would credit them in (a) and read the model's correct figure as pooled (D409 (A)'s shape).
    return Model(frozenset(names_of(model)) - _si - (_ms - _split) - bound_mnemonics(), lockable=lockable_mnemonics(),
                 mmx=_mx, mmx_twins={mm_twin(m) for m in ((_mx & _si) - _ms) | _mo}, mmx_only=_mo, mmx_split=_split,
                 mmx_shift_count=mmx_shift_count_rows(cov))


# ⭐⭐ Row 268 (D558 §3): THE HALTING-IMMEDIATE GUARD. `_decide` credits a (mnemonic, bucket) pair, never an
# immediate, and a credited arm of the model can HALT at some immediates: the string compares outside `pcmpstrRule`'s set (byte formats, aggregation
# equal-any or equal-each, index output: D438 F3 (A)), and VRNDSCALEPD at a nonzero scale until D596 modelled them all. Both credits were honest only because the corpus held no such
# immediate (D558 §3 measured it: 0 credited instances at one), and nothing checked it, so a credit table crossing
# one (Z4-S's would have: 4 vrndscalepd at scale 4 and 5) raised the EVEX line with every arm green. Each guard says
# when its arm halts and names the Lean message that halt prints; the census REFUSES a column with a credited
# instance at a halting immediate (`check_halt_guard`), before anything is written.
# ⚠️ LIMIT, printed with the verdict: each predicate is a COPY of a Lean arm's condition, and a new imm-dependent halt
# is seen only by the selftest's tripwire, which reads every `.unimplemented` message in X86/ that names an imm8.
_HALT_IMM8 = re.compile(r"^\s*\$0x([0-9a-fA-F]+)\s*,")


def _pcmpstr_halts(i):
    """D438 F3 (A): `pcmpstrRule` answers `none` (the arm halts) unless imm8[1:0] is 0 or 2, imm8[3:2] is 0 or 2 and
    imm8[6] is 0."""
    return not (i % 4 in (0, 2) and i // 4 % 4 in (0, 2) and i // 64 % 2 == 0)


_PCMPSTR_WHY = ("imm8 outside `pcmpstrRule`'s set (D438 F3 (A))", "outside D438 F3 (A)'s demanded subset")
HALT_GUARDS = {
    # mnemonic: (halts(imm8), why, the substring of the Lean `.unimplemented` message that halt prints)
    "pcmpistri": (_pcmpstr_halts,) + _PCMPSTR_WHY,
    "pcmpestri": (_pcmpstr_halts,) + _PCMPSTR_WHY,
    "pcmpistrm": (_pcmpstr_halts,) + _PCMPSTR_WHY,
}


def halt_imm(mn, ops):
    """Row 268: why `mn` with these operands halts in the model, or None. A guarded mnemonic whose imm8 cannot be read
    is reported (never assumed to execute): a refusal names it, a silent credit would not."""
    g = HALT_GUARDS.get(mn)
    if g is None:
        return None
    m = _HALT_IMM8.match(ops)
    if m is None:
        return "no imm8 operand read"
    return g[1] if g[0](int(m.group(1), 16) % 256) else None


def check_halt_guard(halt, model):
    """Row 268: the (mnemonic, bucket, why, n, `_decide`) of every halting-immediate key the census CREDITS in any
    class (covered, or a labelled class: silicon, VEX, bound). Empty is the only passing answer."""
    out = []
    for (m, b, why), n in sorted(halt.items()):
        d = _decide(m, b, model)
        if d is not None and (d[1] or d[2] not in ("unmapped", "outscope")):
            out.append((m, b, why, n, d))
    return out


def halt_guard_tripwire(texts):
    """Row 268: every `.unimplemented` message in the given Lean sources that names an imm8 must be one a
    `HALT_GUARDS` row names, and every such row's message must be present. Returns (found markers, unguarded messages,
    the occurrences read as no message at all), so the reader sees what the tripwire did not read."""
    marks = {g[2] for g in HALT_GUARDS.values()}
    found, unguarded, unread = set(), [], 0
    for t in texts:
        # ⚠️ An occurrence followed by no string literal is NOT read: prose, or `Serialize`'s pattern (3 of 30 at D558).
        unread += len(re.findall(r"\.unimplemented", t)) - len(re.findall(r"\.unimplemented\s*(?:s!)?\"", t))
        for mm in re.finditer(r"\.unimplemented\s*(?:s!)?\"([^\"]*)\"", t):
            msg = mm.group(1)
            if "imm8" not in msg:
                continue
            hit = [k for k in marks if k in msg]
            if hit:
                found.update(hit)
            else:
                unguarded.append(msg)
    return found, unguarded, unread


def check_no_pooling(counts, ref, reported):
    """⚖️ D337 — None when the reported differential figure is the figure a
    model WITHOUT `siliconTable` produces, in total, in every attribution cell
    and in every covered bucket; else the first difference.  The reference model
    is a PLAIN set of the differential mnemonics, so its mapping cannot even name
    a silicon mnemonic: if (a) moved when the silicon rows were loaded,
    something pooled them."""
    # a PLAIN set (no `.names`, no `.silicon`), or a silicon-free `Model` carrying only D367's lockable line
    ref = ref if isinstance(ref, Model) and not silicon_of(ref) else frozenset(ref)
    tot, cov = _covered(counts, ref)
    if cov != reported["covered"] or tot != reported["total"]:
        return (f"covered {reported['covered']:,} of {reported['total']:,} with the "
                f"silicon rows loaded, {cov:,} of {tot:,} without them")
    rest = {key: k for key, k in counts.items() if key[1] != "padding"}
    for cell, got in (reported.get("attribution", {}).get("cells_covered") or {}).items():
        sub = {key: k for key, k in rest.items() if key[2] == cell}
        _t, want = _covered(sub, ref)
        if want != got:
            return f"attribution cell `{cell}`: {got:,} with the silicon rows, {want:,} without"
    for ext, got in (reported.get("ext_covered") or {}).items():
        want = sum(k for (m, _kd, _o, e), k in rest.items()
                   if e == ext and _decide(m, e, ref)[1])
        if want != got:
            return f"bucket `{ext}`: {got:,} covered with the silicon rows, {want:,} without"
    return None


class _ArmTally(io.TextIOBase):
    """⭐ Row 283 (D577): stdout, with the selftest's ARM LINES counted as they print (`  ✔ ` and `  ⛔ ` at column 2; a
    refusal text printed by the code under test starts at column 0 and is not an arm). The PASS line read a hand-kept sum of
    lengths and literals, 519 beside 549 printed arms at D576, so its label claimed the whole and named a subset."""

    def __init__(self, out):
        self.out, self.ok, self.failed, self._part = out, 0, 0, ""

    def writable(self):
        return True

    def write(self, text):
        *lines, self._part = (self._part + text).split("\n")
        for x in lines:
            self.ok += x.startswith("  ✔ ")
            self.failed += x.startswith("  ⛔ ")
        return self.out.write(text)

    def flush(self):
        self.out.flush()


def selftest():
    tally = _ArmTally(sys.stdout)
    with contextlib.redirect_stdout(tally):
        return _selftest_arms(tally)


def _selftest_arms(tally):
    """⛔ THE MAPPING IS WHERE A CENSUS INFLATES ITSELF, so it is driven on the
    cases that would inflate it."""
    arms = [
        # the trap this tool exists to avoid: a width-changing move must NOT
        # become the string move.
        ("movsbl", "movsx"), ("movswq", "movsx"), ("movzbl", "movzx"),
        ("movzwl", "movzx"), ("movslq", "movsx"),
        # …while the real string move still maps.
        ("movsb", "movs"), ("movsq", "movs"), ("movs", "movs"),
        ("stosq", "stos"), ("scasb", "scas"),
        # families
        ("je", "jcc"), ("jne", "jcc"), ("jg", "jcc"),
        ("sete", "setcc"), ("cmovne", "cmovcc"),
        # ⚠️ `jmp` is NOT a jcc and must not be swallowed by the `j` prefix rule
        ("jmp", "jmp"), ("jmpq", "jmp"),
        # ordinary suffixes
        ("movq", "mov"), ("addl", "add"), ("cmpb", "cmp"), ("shrq", "shr"),
        ("retq", "retq"), ("nopw", "nop"), ("cltq", "cltq"),
        # ⛔ things this tool must REFUSE to claim
        ("vmovdqa", None), ("xorps", None), ("wrmsr", None), ("swapgs", None),
        ("syscall", None), ("iretq", None), ("lock", None),
        ("cmpxchg16b", None), ("endbr64", None),
        # `cpuid` was refused here until D637 (T2) modelled it as a frame row, with the names it draws beside it; the
        # arm kept the old answer and was red from that commit until the whole list was run.
        ("cpuid", "cpuid"), ("rdseedl", "rdseed"), ("rdrandq", "rdrand"),
        # ⚠️ `pxor` USED TO BE ON THAT LIST and is not any more: with no model
        # passed it is still None (the rewrite tables do not name it), and the
        # model-aware arms below are where its answer now lives.  It sat here
        # as a REFUSAL for the twenty-two batches in which the model had it.
        ("pxor", None),
    ]
    bad = []
    for m, want in arms:
        got = to_roster(m)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"{m:12s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append(m)
    # ⭐⭐ THE MODEL-AWARE MAPPING AND THE SCOPE PARTITION (D98).  Every arm above
    # runs `to_roster` with NO model, which is the half that was never wrong.
    _M = model_mnemonics()
    map_arms = [
        # the identity rule: a mnemonic the model names maps to itself
        ("movdqa", None,                 "movdqa"),
        ("pxor",   "SSE-legacy (xmm)",   "pxor"),
        ("punpcklqdq", "SSE-legacy (xmm)", "punpcklqdq"),
        # ⭐ THE ONE COLLISION, RESOLVED BY THE OPERANDS AND NOT BY A GUESS
        ("movq",   "SSE-legacy (xmm)",   "movq"),
        ("movq",   "GPR/other (unclassified)", "mov"),
        ("movd",   "SSE-legacy (xmm)",   "movd"),
        # ⭐ D402: an MMX spelling maps to itself ONLY for a mnemonic with an MMX row; `paddw` has an XMM row and no
        # MMX one, so its `%mm` spelling is unclaimed (it was credited to the XMM row on this tool's first D402 run)
        ("movq",   "MMX (mm)",           "movq"),
        ("movd",   "MMX (mm)",           "movd"),
        # ⭐ D404 gave paddw/pxor (d1) and punpckhbw/packuswb (d2) MMX rows; the example of a mnemonic with an XMM row and
        # no MMX row is now paddq/psubq (SSE2's MMX forms), which no batch of the MMX wave plans
        ("paddq",  "MMX (mm)",           None),
        ("psubq",  "MMX (mm)",           None),
        # ⭐ the form P2 batch 3 landed and nothing mapped
        ("movabsq", "mov imm64 / movabs (P2 addition 3)", "mov"),
        # ⛔ a VEX spelling the model does not name is still not a roster name.  ⚠️ D433 §10: this read `vpshufd` until a stack
        # batch gave vpshufd a siliconTable row and the arm reddened unrun; the example is now `vdpps`, which no table names
        ("vdpps",   "VEX-128 (v… xmm)",  None),
        # ⭐ D344 (V6): a VEX-table spelling at ymm maps to itself; a ymm spelling of no VEX-table row does not
        ("vpaddd",  "AVX2/AVX (ymm)",    "vpaddd"),
        # ⚠️ D433 §10: `vpermq` until a stack batch implemented it; then `vpgatherdd`, until D438 gave it a siliconTable row
        # (the fourth fixture named by "no table names it" that a batch falsified); it is now `vpgatherqd`, a gather the
        # corpus does not read (D438 §0), which no table names
        ("vpgatherqd", "AVX2/AVX (ymm)", None),
        # ⭐ D345 (V7): a silicon row the model implements at VEX.256 maps to itself at ymm; a silicon row that is
        # VEX.128 only (`vaesenc`) maps by name but is NOT the silicon class there (the class arm below)
        ("vshufps", "AVX2/AVX (ymm)",    "vshufps"),
        ("vpmovmskb", "AVX2/AVX (ymm)",  "vpmovmskb"),
        # ⭐ D342 (a): a VEX-128 spelling that IS a VEX-table row maps to itself (and `_decide` files it
        # in the VEX class, never covered); since D344 the same spelling at ymm maps to itself too
        ("vmovdqa", "VEX-128 (v… xmm)",  "vmovdqa"),
        ("vmovdqa", "AVX2/AVX (ymm)",    "vmovdqa"),
        # ⛔ and the rewrite rules still win over the identity rule
        ("movsbl",  None,                "movsx"),
        ("nopw",    None,                "nop"),
    ]
    for m, ext, want in map_arms:
        got = to_roster(m, ext, _M)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") +
              f"map[{ext}] {m:10s} -> {got}" + ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("map:" + m)
    # ⛔⛔ THE OVER-CLAIM ARMS.  D98's repair widens what counts as covered, and
    # widening is the direction nobody audits: an under-claim looks like modesty
    # ([[feedback-under-claims-are-unpoliced]]).  Every register file and prefix
    # the model does NOT have gets an arm here, each on a mnemonic the model DOES
    # have — because that is the only shape in which the over-claim can occur.
    scope_arms = [
        ("paddw",   "SSE-legacy (xmm)",                       True),
        ("paddq",   "MMX (mm)",                               False),
        ("paddd",   "AVX2/AVX (ymm)",                         False),
        ("movdqa",  AVX512_REG,                             False),
        ("movq",    "VEX-128 (v… xmm)",                       False),
        ("fstp",    "x87 (st)",                               False),
        # ⭐ D485 §10: `fstp` is not a model mnemonic, so it reads not-covered whatever x87's ruling says, and the red probe's
        # x87 mutant was caught by the staleness stamp alone. This row is the shape the paragraph above asks for.
        ("add",     "x87 (st)",                               False),
        ("vzeroupper", "AVX (state)",                         False),
        # ⭐ the two P2 additions that LANDED and are therefore in scope
        ("movq",    "segment base %fs:/%gs: (P2 addition 1)", True),
        ("movabsq", "mov imm64 / movabs (P2 addition 3)",     True),
        ("movq",    SYSREG,                                   False),      # ⭐ D606: MOV is modelled, and a system register is not
        ("leal",    ADDR32,                                   False),      # ⭐ D599: LEA is modelled, and its 32-bit address is not
        # ⭐ D367: the LOCK bucket's ruling stays False, but a mnemonic the model DERIVES as lockable is
        # credited — and a form `lockable` refuses is still refused, which is the over-claim this arm exists for.
        ("addq",    "LOCK prefix (P2 addition 2)",            True),
        ("movq",    "LOCK prefix (P2 addition 2)",            False),
        ("cmpq",    "LOCK prefix (P2 addition 2)",            False),
        # a form the model does not have is refused by `r in model`, not by the
        # partition — the partition says its FORM is representable.  ⭐ D347 (V8a)
        # MODELLED `endbr64`, so this arm moved to `endbr32` (same bucket, still
        # absent), and `endbr64` now asserts the other direction: landed ⇒ covered.
        ("endbr32", "CET-IBT",                                False),
        ("endbr64", "CET-IBT",                                True),
        ("popcntq", "POPCNT",                                 True),
    ]
    for m, ext, want in scope_arms:
        _r, got, _c = _decide(m, ext, _M)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") +
              f"scope {m:11s} in {ext:38s} -> covered={got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("scope:" + m + "/" + ext)
    # ⛔ AND THE PARTITION IS TOTAL: an ISA bucket nobody has ruled on must STOP
    # the census, not fall to either answer.  Driven in-process by catching the
    # exit, because a default here is invisible by construction.
    try:
        form_in_scope("Doubleplus-SIMD (nonexistent)")
        ok = False
    except SystemExit:
        ok = True
    print(("  ✔ " if ok else "  ⛔ ") +
          "an ISA bucket with no scope ruling REFUSES, it does not default")
    bad += [] if ok else ["scope-default"]
    # ⛔ every bucket `isa_bucket` can actually return has a ruling
    for ext in set(GPR_EXT.values()) | {
            "GPR/other (unclassified)", AVX512_REG, AVX512_NONEW, AVX512_FEAT, AVX512_BCST, AVX512_RND, AVX512_KREG,
            AVX512_MSTORE, AVX512_SAE, AVX512_RNDK, AVX512_SAEK, AVX512_BCSTK, AVX512_KRESB, "AVX2/AVX (ymm)",
            "VEX-128 (v… xmm)", "SSE-legacy (xmm)", "MMX (mm)", MMX_SHIFT_COUNT, "x87 (st)",
            "LOCK prefix (P2 addition 2)", ADDR32, SYSREG,
            "segment base %fs:/%gs: (P2 addition 1)",
            "mov imm64 / movabs (P2 addition 3)"}:
        if ext not in EXT_SCOPE:
            print(f"  ⛔ `{ext}` is returnable by isa_bucket and unruled")
            bad.append("unruled:" + ext)
    # ⭐⭐ CONSERVATION: covered + the ext buckets == the column total, EXACTLY.
    # This is what makes a second implementation of the covered/not-covered test
    # observable: `ext_table` carried one for twenty-two batches and agreed with
    # `_split` the whole time, which is precisely why nobody looked at it.
    synth = collections.Counter()
    for key, k in [(("movdqa", "vector", "CC", "SSE-legacy (xmm)"), 100),
                   (("paddq",  "vector", "CC", "MMX (mm)"),          40),
                   (("vpaddd", "vector", "AA", "AVX2/AVX (ymm)"),    25),
                   (("movq",   "segment","CC", "segment base %fs:/%gs: (P2 addition 1)"), 7),
                   (("addq",   "lock",   "CC", "LOCK prefix (P2 addition 2)"), 3),
                   (("int3",   "padding","-",  "-"),                 11),
                   (("movq",   "plain",  "CC", "GPR/other (unclassified)"), 60)]:
        synth[key] += k
    _mp, _um, _os, _pad, _rest = _split(synth, _M)
    c_tot = sum(_rest.values())
    c_cov = sum(k for r, k in _mp.items() if r in _M)
    buckets, cov_buckets, by_ext, _lab = ext_table("conservation", synth, _M,
                                                   io.StringIO())
    ok = (c_cov + sum(buckets.values()) == c_tot and c_tot == 235
          and c_cov == 170 and sum(cov_buckets.values()) == c_cov
          # ⛔ the per-mnemonic keying is the SAME residue, not a second count
          and sum(sum(v.values()) for v in by_ext.values())
              == sum(buckets.values())
          and by_ext.get("paddq", {}).get("MMX (mm)") == 40)
    print(("  ✔ " if ok else "  ⛔ ") +
          f"conservation: covered {c_cov} + uncovered {sum(buckets.values())} "
          f"== total {c_tot} (padding {_pad} excluded)" +
          ("" if ok else "   EXPECTED 170 + 65 == 235 (D367: the 3 `lock addq` are credited)"))
    bad += [] if ok else ["conservation"]
    # ⭐ Row 362 (D634): the bucket table's two parts. `vmulsd` at VEX.128 is a silicon row's (D337), `vfmaddsd` (FMA4)
    # maps to nothing, so the VEX-128 row reads 13 = 9 on a labelled line + 4 by no row, and the printed row says so.
    _s2 = collections.Counter({("vmulsd", "vector", "CC", "VEX-128 (v… xmm)"): 9,
                               ("vfmaddsd", "vector", "CC", "VEX-128 (v… xmm)"): 4,
                               ("movdqa", "vector", "CC", "SSE-legacy (xmm)"): 5})
    _fh2 = io.StringIO()
    _b2, _c2, _x2, _l2 = ext_table("labelled", _s2, _M, _fh2)
    _row = [ln for ln in _fh2.getvalue().splitlines() if ln.startswith("| VEX-128")]
    ok = (_b2 == {"VEX-128 (v… xmm)": 13} and _l2 == {"VEX-128 (v… xmm)": 9} and _c2 == {"SSE-legacy (xmm)": 5}
          and _row == ["| VEX-128 (v… xmm) | 13 | 72.22% | 9 | 4 | `vmulsd`, `vfmaddsd` | `vfmaddsd` |"])
    print(("  ✔ " if ok else "  ⛔ ") + f"D634 labelled split: VEX-128 {_b2} = labelled {_l2} + by no row; row {_row}"
          + ("" if ok else "   EXPECTED 13 = 9 + 4, and only `vfmaddsd` in the last column"))
    bad += [] if ok else ["d634:labelled"]
    # ⭐ D634 §5 (reader-gemini on #292, LOW 1): a bucket that a labelled line credits whole prints a dash in the last column.
    _fh3 = io.StringIO()
    ext_table("whole", collections.Counter({("vmulsd", "vector", "CC", "VEX-128 (v… xmm)"): 9}), _M, _fh3)
    _row = [ln for ln in _fh3.getvalue().splitlines() if ln.startswith("| VEX-128")]
    ok = _row == ["| VEX-128 (v… xmm) | 9 | 100.00% | 9 | 0 | `vmulsd` | — |"]
    print(("  ✔ " if ok else "  ⛔ ") + f"D634 §5: a bucket credited whole names no mnemonic as uncredited; row {_row}")
    bad += [] if ok else ["d634:whole"]

    # ── ⚖️ D337: the silicon class, the mapping it needed, and NO POOLING ──────
    d337 = 0
    def arm(ok, label, tag):
        print(("  ✔ " if ok else "  ⛔ ") + label)
        if not ok:
            bad.append("d337:" + tag)
    # the l/q-suffixed GPR spellings objdump prints, which nothing used to map
    for m, want in (("andnl", "andn"), ("bzhiq", "bzhi"), ("rorxq", "rorx"),
                    ("blsmskl", "blsmsk"), ("blsrq", "blsr"), ("bextrl", "bextr"),
                    ("pdepq", "pdep"), ("pextl", "pext"), ("mulxq", "mulx"),
                    ("movntiq", "movnti"), ("adcxq", "adcx"), ("adoxl", "adox"),
                    # ⛔ and the vector extract that SHARES a prefix must not follow it
                    ("pextrw", None), ("pextrd", None)):
        got = to_roster(m)
        arm(got == want, f"map {m:8s} -> {got}" + ("" if got == want else f"   EXPECTED {want}"),
            "map:" + m)
        d337 += 1
    # the split is read from the tree, and agrees with primitive_census's reader
    _sil = silicon_mnemonics()
    try:
        import primitive_census as _PC
        _pc = frozenset(_PC.silicon_mnemonics())
    except Exception as e:                     # noqa: BLE001 — an arm, not a crash
        _pc = f"unreadable: {e}"
    arm(_pc == _sil, f"siliconTable read here ({len(_sil)}) == primitive_census's reader", "reader")
    arm({"mulx", "pmaddwd", "andn"} <= _sil and not ({"paddd", "adcx", "mov"} & _sil),
        "siliconTable holds mulx/pmaddwd/andn and no differential row (paddd, adcx, mov)", "content")
    # ⭐ D449: the T-bound class, read from `boundTable` and COVERAGE.md's section alike, is in no other set of the model and
    # not in the no-pooling referee's differential set.
    _bnd = bound_mnemonics()
    _cov_t = open(os.path.join(root, "docs", "COVERAGE.md"), encoding="utf-8").read()
    arm(_bnd == frozenset({"rcpps", "rcpss", "rsqrtps", "vrcpps", "vrsqrtps", "vrcp14pd", "vrcp14ps", "vrsqrt14pd",
                           "vrsqrt14ps"}) and bound_section_rows(_cov_t) == set(_bnd)
        and bound_of(_M) == _bnd, f"boundTable read ({len(_bnd)}) == COVERAGE.md's T-bound section == the model's", "bound-reader")
    # ⭐ Z3-C10b (D543 §2): the EVEX T-bound rows, READ FRESH by their note token, are exactly class C's family C10b, a part
    # of the T-bound set, and the model's attribute; no legacy or VEX T-bound row carries the token.
    _bev = bound_evex_mnemonics()
    arm(_bev == frozenset({"vrcp14pd", "vrcp14ps", "vrsqrt14pd", "vrsqrt14ps"}) and _bev <= _bnd
        and bound_evex_of(_M) == _bev, f"boundTable rows whose note declares {EVEX_NOTE}: {sorted(_bev)} (C10b's 4), "
        "inside the T-bound set and the model's", "bound-evex-reader")
    arm(not (_bnd & _M) and not (_bnd & _sil) and not (_bnd & vex_of(_M)) and not (_bnd & differential_reference(_M)),
        "no T-bound mnemonic is differential, silicon, VEX, or in the no-pooling referee's set", "bound-disjoint")
    _tw = mmx_twins_of(_M)
    # ⭐ D407: the silicon set is siliconTable PLUS the processor-refereed MMX section (pshufw has no siliconTable row), and
    # no twin is named for a mnemonic in that section.
    _msi = getattr(_M, "mmx_silicon", frozenset())
    # ⭐ D411: the SPLIT members, READ FRESH from COVERAGE.md (never the model's own attribute, or a model that stopped
    # splitting would set its own expectation): their MMX row is silicon as `mm:<m>`, and their bare name is differential.
    _spl = frozenset(mmx_split_rows(open(os.path.join(root, "docs", "COVERAGE.md"), encoding="utf-8").read()) - _sil)
    _spn = frozenset(mm_twin(m) for m in _spl)
    # ⭐ Z1-2 (D483): the EVEX rows, READ FRESH by their note token, are a FIFTH part: carved out of the silicon set.
    _sev = silicon_evex_mnemonics()
    _sl = (_sil - _sev) | (_msi - _spl) | _spn
    # ⭐ D409 (A): an MMX-ONLY mnemonic is implemented, is neither a bare differential name nor silicon, and is a twin by name.
    _mo = frozenset(getattr(_M, "mmx_only", frozenset()))
    # ⭐ D449: and the T-bound rows, a fourth part of the implemented set, disjoint from the other three.
    arm(_M.silicon == _sl and not (_M & _sl) and not (_mo & _sl) and not (_bnd & (_sl | _mo))
        and not (_sev & (set(_M) | _sl | _mo | _bnd)) and silicon_evex_of(_M) == _sev
        and (set(_M) - _tw) | (_sl - _spn) | _mo | _bnd | _sev == set(_M.names)
        and _spl <= set(_M) and _tw == {mm_twin(m) for m in ((mmx_of(_M) & _sil) - _msi) | _mo},
        f"Model: {len(_M) - len(_tw)} differential + {len(_tw)} MMX twins ({len(_mo)} of them MMX-only, D409) + "
        f"{len(_sl)} silicon ({len(_msi)} of them D407's MMX section, {len(_spl)} split as mm:<m>, D411) + "
        f"{len(_bnd)} T-bound (D449) + {len(_sev)} EVEX (D483); {len(_M.names)} implemented, disjoint", "model-split")
    # ⭐ Z1-2/Z1-3 (D483, D484): the EVEX reader reads exactly class B's fifteen rows (D450 §9's declared list as it was
    # credited), and no other siliconTable note carries its token.
    # ⭐ Z3-C3 (D525): and class C's family C3, the 25 spellings of set BE.
    _c3 = frozenset({"vinsert" + t for t in ("f32x4", "i64x2", "f64x2", "i32x8", "f32x8", "i64x4", "f64x4")}
                    | {"vextract" + t for t in ("f32x4", "i64x2", "f64x2", "i32x8", "f32x8", "i64x4", "f64x4")}
                    | {"vbroadcast" + t for t in ("f32x4", "i64x2", "f64x2", "i32x8", "f32x8", "i64x4", "f64x4")}
                    | {"vshuf" + t for t in ("i32x4", "f32x4", "i64x2", "f64x2")})
    # ⭐ Z3-C1 (D526): and class C's family C1, set BF's two VNNI dot products.
    _c1 = frozenset({"vpdpwssd", "vpdpbusd"})
    # ⭐ Z3-C2 (D527): and class C's family C2, set BG's fourteen variable permutes.
    _c2 = frozenset({"vpermb", "vpermw"} | {"vperm%s2%s" % (t, k) for t in "it" for k in ("b", "w", "d", "q", "ps", "pd")})
    # ⭐ Z3-C5 (D529): and class C's family C5, set BH's two ternary-logic spellings.
    _c5 = frozenset({"vpternlogd", "vpternlogq"})
    # ⭐ Z3-C6 (D531): and class C's family C6, set BI's six concatenating shifts.
    _c6 = frozenset({"vpsh%s%s" % (d, k) for d in ("ld", "rd") for k in "wdq"})
    # ⭐ Z3-C7 (D532): and class C's family C7, set BJ's eighteen down-converts.
    _c7 = frozenset({"vpmov%s%s" % (s, k) for s in ("", "s", "us") for k in ("wb", "db", "qb", "dw", "qw", "qd")})
    # ⭐ Z3-C8 (D534): and class C's family C8, set BK's three word shifts and four rotates.
    _c8 = frozenset({"vpsrlvw", "vpsravw", "vpsllvw", "vprold", "vprord", "vprolq", "vprorq"})
    # ⭐ Z3-C11a (D536): and class C's family C11a, set BL's quadword multiply and multishift.
    _c11a = frozenset({"vpmullq", "vpmultishiftqb"})
    # ⭐ Z3-C11b (D537): and class C's family C11b, set BM's GF(2) affine transform.
    _c11b = frozenset({"vgf2p8affineqb"})
    # ⭐ Z3-C11c (D538): and class C's family C11c, set BN's conflict detection and leading-zero count.
    _c11c = frozenset({"vpconflictd", "vplzcntd"})
    # ⭐ Z3-C9 (D540): and class C's family C9, set BO's quadword alignment.
    _c9 = frozenset({"valignq"})
    # ⭐ Z3-C10a (D542): and class C's family C10a, set BP's round-to-scale.
    _c10a = frozenset({"vrndscalepd"})
    # ⭐ Z2-5b (D578): and the byte and word moves, set BZ's.
    _z25b = frozenset({"vmovdqu8", "vmovdqu16"})
    # ⭐ Z2-8 (D584): and the exponent extracts, set CD's.
    _z28 = frozenset({"vgetexpps", "vgetexppd"})
    # ⭐ Z2-10 (D586): and the mantissas, set CF's.
    _z210 = frozenset({"vgetmantps", "vgetmantpd"})
    # ⭐ D596: and the round to scale in single precision, the reductions and the ranges, set CN's.
    _d596 = frozenset({"vrndscaleps", "vreducepd", "vreduceps", "vrangepd", "vrangeps"})
    # ⭐ D597: and the scaling by a power of two, set CO's.
    _d597 = frozenset({"vscalefpd", "vscalefps"})
    arm(_sev == frozenset({"vmovdqa32", "vmovdqa64", "vmovdqu32", "vmovdqu64", "vpxord", "vpxorq", "vpord", "vporq",
                           "vpandd", "vpandq", "vpandnd", "vpandnq", "vinserti32x4", "vextracti32x4", "vbroadcasti32x4"})
        | _c3 | _c1 | _c2 | _c5 | _c6 | _c7 | _c8 | _c11a | _c11b | _c11c | _c9 | _c10a | _z25b | _z28 | _z210 | _d596 | _d597 and len(_c3) == 25
        and len(_c1) == 2 and len(_c2) == 14 and len(_c5) == 2 and len(_c6) == 6 and len(_c7) == 18 and len(_c8) == 7
        and len(_c11a) == 2 and len(_c11b) == 1 and len(_c11c) == 2 and len(_c9) == 1 and len(_c10a) == 1 and len(_z25b) == 2,
        f"siliconTable rows whose note declares {EVEX_NOTE}: {len(_sev)} (class B's 15, C3's 25, C1's 2, C2's 14, C5's 2, "
        f"C6's 6, C7's 18, C8's 7, C11a's 2, C11b's 1, C11c's 2, C9's 1, C10a's 1, Z2-5b's 2, Z2-8's 2 and Z2-10's 2)",
        "evex-reader")
    # ⭐ Z3-C3 (D525 §6): the VEX.256 reader reads the WORD, never the substring of `EVEX.256`: no EVEX row is a VEX.256 row
    # on the shipped table, and the two fixture notes decide each way. Red first: the substring reader read 12 EVEX rows
    # (class B's vinserti32x4 and vextracti32x4, and ten of C3's) as VEX.256.
    _s256x = silicon256_mnemonics()
    arm(not (_s256x & _sev) and declares_vex256("VEX.128 and VEX.256 at registers 0-15")
        and not declares_vex256("lane imm8[0] (EVEX.256) or imm8[1:0] (EVEX.512)")
        and not declares_vex256("EVEX.128/256/512 at registers 0-31"),
        f"the VEX.256 reader reads the word, not EVEX.256's substring: EVEX rows read as VEX.256 "
        f"{sorted(_s256x & _sev)} (want none)", "vex256-word")
    d337 += 3
    # three classes, one decision each
    for m, ext, want in (("paddd",   "SSE-legacy (xmm)", (True,  "mapped")),
                         ("pmaddwd", "SSE-legacy (xmm)", (False, "silicon")),
                         # ⭐ D402: MMX is IN SCOPE. ⭐ D405: `pmaddwd %mm` is a shipped TWIN, so it is (a) under its
                         # own name; a silicon mnemonic with no MMX row (`pshufb`, below) stays unmapped at `%mm`.
                         # ⚠️ D408 moved `pmulhuw` from this arm's example into the processor-refereed MMX section; the
                         # example is now `pshufb`, a siliconTable row whose MMX form is NOT a reuse (3-bit indices,
                         # D408 §1 class iii), so the next lane-wise wave cannot map it by accident
                         # ⚠️ D412 mapped `pshufb %mm` (a definition of its own), so the example is now `pabsd`: a
                         # siliconTable row whose MMX form has no model row (D411 took the word form only)
                         ("pmaddwd", "MMX (mm)",         (True,  "mapped")),
                         ("pabsd",   "MMX (mm)",         (False, "unmapped")),
                         # ⭐ D411: the first SPLIT member, one decision per row: its XMM row stays differential (a) under
                         # the bare name, and its MMX row is processor-refereed (b) as `mm:pmovmskb`
                         ("pmovmskb", "SSE-legacy (xmm)", (True,  "mapped")),
                         ("pmovmskb", "MMX (mm)",         (False, "silicon")),
                         ("pmaddwd", AVX512_REG,  (False, "outscope")),
                         ("andnl",   "BMI1",             (False, "silicon")),
                         ("adcxq",   "ADX",              (True,  "mapped")),
                         # ⭐ D643: x87 X1+X2 siliconTable rows credit on the silicon line (`covered = False`);
                         # unmodelled x87 arithmetic stays unmapped, and differential mnemonics stay out of scope.
                         ("fstp",    "x87 (st)",         (False, "silicon")),
                         ("fldcw",   "x87 (st)",         (False, "silicon")),
                         ("fadd",    "x87 (st)",         (False, "unmapped")),
                         ("add",     "x87 (st)",         (False, "outscope")),
                         # ⚠️ D379 moved `pmulld` from this arm's "unmapped" example into the silicon class; the
                         # unmapped example became `phaddw`, and a stack batch then gave phaddw a siliconTable row, so the arm
                         # reddened unrun (D433 §10); it is now `dpps`, an FP dot product no table names
                         ("dpps",    "SSE-legacy (xmm)", (False, "unmapped")),
                         # D342 (a): a VEX-table mnemonic at VEX-128 is its own class; a VEX siliconTable
                         # mnemonic is silicon; a VEX spelling of neither is still out of scope
                         ("vpxor",   "VEX-128 (v… xmm)", (False, "vex")),
                         ("vaesenc", "VEX-128 (v… xmm)", (False, "silicon-vex")),
                         # ⚠️ D345 moved `vmulps` from this arm's "unmapped" example into the silicon class; the
                         # unmapped example was `vdivps` until D437 gave it a siliconTable row (this arm reddened, the
                         # third time a fixture named by "no table names it" did); it was `vrcpps` until D449 gave it a
                         # boundTable row (the fourth time); it is now `vdpps`, an FP dot product no table names
                         ("vmulps",  "VEX-128 (v… xmm)", (False, "silicon-vex")),
                         ("vdpps",   "VEX-128 (v… xmm)", (False, "unmapped")),
                         # ⭐ D449: a boundTable row is the T-bound class in each bucket its table names (legacy xmm,
                         # VEX.128, VEX.256), and an AVX-512 spelling of it keeps that bucket's ruling
                         ("rcpps",   "SSE-legacy (xmm)", (False, "bound")),
                         ("rcpss",   "SSE-legacy (xmm)", (False, "bound")),
                         ("vrcpps",  "VEX-128 (v… xmm)", (False, "bound")),
                         ("vrsqrtps", "AVX2/AVX (ymm)",  (False, "bound")),
                         ("vrcpps",  AVX512_REG,  (False, "outscope")),
                         # ⭐ Z3-C10b (D543 §2): an EVEX boundTable row is the T-bound class in the register-file bucket,
                         # and only there: its masked spelling and its EVEX spelling at registers 0-15 stay out of scope
                         ("vrcp14pd", AVX512_REG,  (False, "bound")),
                         ("vrsqrt14ps", AVX512_REG, (False, "bound")),
                         ("vrcp14pd", AVX512_FEAT, (False, "outscope")),
                         ("vrsqrt14ps", AVX512_NONEW, (False, "outscope")),
                         # ⭐ D437: a siliconTable row in `AVX (state)` (VZEROALL, VEX.256 and operand-less) is the
                         # silicon class there, as D369 made the VEX-table row `vzeroupper` the VEX class
                         ("vzeroall", "AVX (state)",     (False, "silicon-vex")),
                         # D344: a VEX-table mnemonic at ymm is the same VEX class; a ymm spelling of none is not
                         ("vpxor",   "AVX2/AVX (ymm)",   (False, "vex")),
                         # D433 §10: was vpermq, then vpgatherdd (D438 gave it a row): `vpgatherqd`, no demand, no row
                         ("vpgatherqd", "AVX2/AVX (ymm)", (False, "unmapped")),
                         # ⭐ D438: a gather the model implements at VEX.256 is the silicon class at ymm
                         ("vpgatherdd", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         # D345: a silicon row modelled at VEX.256 is the silicon class at ymm; a VEX.128-only one
                         # stays "a name the model has, in a form it cannot represent"
                         ("vmulps",  "AVX2/AVX (ymm)",   (False, "silicon-vex")),
                         ("vaesenc", "AVX2/AVX (ymm)",   (False, "outscope")),
                         # ⭐ Z1-2 (D483): an EVEX row is credited in the register-file bucket ONLY; its masked and its
                         # registers-0-15 spellings stay out of scope, and an EVEX mnemonic with no row stays unmapped
                         ("vmovdqa32", AVX512_REG,   (False, "silicon-evex")),
                         ("vmovdqa32", AVX512_FEAT,  (False, "outscope")),
                         ("vmovdqa32", AVX512_NONEW, (False, "silicon-evex")),  # ⭐ D580: read outscope until then
                         ("vpermb", AVX512_NONEW, (False, "silicon-evex")),
                         ("vpaddb", AVX512_NONEW, (False, "silicon-evex")),  # mapped by the bucket's own rule alone
                         ("vinserti64x4", AVX512_NONEW, (False, "outscope")),  # EVEX.512 only: no function there, no credit
                         # D484: class B is whole, so the unmapped probe is a class-A EVEX mnemonic with no row
                         ("vinserti32x4", AVX512_REG, (False, "silicon-evex")),
                         # ⭐ Z1-4 (D485): a class-A row is credited in the register-file bucket, and its VEX credit
                         # stays its own (a VEX-table row and a siliconTable VEX.256 row, one of each)
                         ("vpaddw", AVX512_REG, (False, "silicon-evex")),
                         ("vpaddw", "AVX2/AVX (ymm)", (False, "vex")),
                         ("vpmulhrsw", AVX512_REG, (False, "silicon-evex")),
                         ("vpmulhrsw", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vpmulhrsw", AVX512_NONEW, (False, "silicon-evex")),
                         # ⭐ Z1-5 (D487): family A2, one shift per arm kind (imm/count, variable, byte), each credited in
                         # the register-file bucket while its VEX.256 silicon credit stays its own
                         ("vpsrad", AVX512_REG, (False, "silicon-evex")),
                         ("vpsrad", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vpsravd", AVX512_REG, (False, "silicon-evex")),
                         ("vpsravd", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vpsrldq", AVX512_REG, (False, "silicon-evex")),
                         ("vpsrldq", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vpsrad", AVX512_NONEW, (False, "silicon-evex")),
                         ("vpsrlw", AVX512_FEAT, (False, "outscope")),  # D487 §9: the 45 masked instances stay out
                         # ⭐ Z1-6 (D488): family A3, one move per source table (a VEX-table row, a siliconTable row),
                         # credited in the register-file bucket while its VEX credit stays its own
                         ("vmovups", AVX512_REG, (False, "silicon-evex")),
                         ("vmovups", "AVX2/AVX (ymm)", (False, "vex")),
                         ("vmovntdq", AVX512_REG, (False, "silicon-evex")),
                         ("vmovntdq", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         # ⭐ Z1-7 (D489): family A4, a broadcast with a GPR spelling and one without
                         ("vpbroadcastw", AVX512_REG, (False, "silicon-evex")),
                         ("vpbroadcastw", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vbroadcastsd", AVX512_REG, (False, "silicon-evex")),
                         ("vbroadcastsd", AVX512_FEAT, (False, "outscope")),
                         # ⭐ Z1-8 (D490): family A5, a siliconTable row (`outscope` before) and the VEX-table row vmovddup
                         # (`unmapped` before, `vex` at ymm); a masked or broadcast spelling stays out of the credit
                         ("vpabsw", AVX512_REG, (False, "silicon-evex")),
                         ("vpabsw", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vmovddup", AVX512_REG, (False, "silicon-evex")),
                         ("vmovddup", "AVX2/AVX (ymm)", (False, "vex")),
                         ("vmovddup", AVX512_FEAT, (False, "unmapped")),
                         # ⭐ Z1-9 (D492): family A6, siliconTable rows (`outscope` before); the imm8-only VEX row vpermpd
                         # and the VEX row vpermd, each in the register file and at ymm
                         ("vpermq", AVX512_REG, (False, "silicon-evex")),
                         ("vpermq", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vpermd", AVX512_REG, (False, "silicon-evex")),
                         ("vpermpd", AVX512_REG, (False, "silicon-evex")),
                         # ⭐ Z1-9 (D493): family A7, siliconTable rows (`outscope` before), one with demand and one without
                         ("vpmovzxbw", AVX512_REG, (False, "silicon-evex")),
                         ("vpmovzxbw", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vpmovsxwq", AVX512_REG, (False, "silicon-evex")),
                         # ⭐ Z1-10 (D494): family A8, siliconTable rows (`outscope` before), one with demand and one without;
                         # VDIVPS was not taken (D494 §2.1) until D597; VHADDPS has no EVEX form, so it stays `outscope`
                         ("vfmadd213pd", AVX512_REG, (False, "silicon-evex")),
                         ("vfmadd213pd", "AVX2/AVX (ymm)", (False, "silicon-vex")),
                         ("vfmsubadd132ps", AVX512_REG, (False, "silicon-evex")),
                         ("vdivps", AVX512_REG, (False, "silicon-evex")),
                         ("vscalefps", AVX512_REG, (False, "silicon-evex")),
                         ("vhaddps", AVX512_REG, (False, "outscope")),
                         # ⭐ Z3-C4 (D522): family C4, VEX.128-only silicon rows (`outscope` in the register file before),
                         # one with demand and one without; their legacy and VEX.128 classes stay their own, and their
                         # other two AVX-512 buckets stay out of the credit
                         ("vmovq", AVX512_REG, (False, "silicon-evex")),
                         ("vmovq", "VEX-128 (v… xmm)", (False, "silicon-vex")),
                         ("vmovq", "SSE-legacy (xmm)", (False, "silicon")),
                         ("vmovq", AVX512_NONEW, (False, "silicon-evex")),
                         ("vpextrq", AVX512_REG, (False, "silicon-evex")),
                         # ⭐ Z3-C2 (D527 §8): vpermb WAS this arm's unmapped example; C2 models it, so it is now
                         # credited (silicon-evex), and the unmapped example is vrcp28pd, AVX512ER, declared never
                         # built (D495 §2): a fixture drawn from the backlog is disarmed by clearing the backlog.
                         ("vpermb", AVX512_REG, (False, "silicon-evex")),
                         ("vrcp28pd", AVX512_REG, (False, "unmapped")),
                         # ⭐ Z4-B (D556 §6): a silicon EVEX row (vpdpwssd) and a lane row (vpaddd) credited in the broadcast
                         # bucket; vpsignd (a VEX row with no EVEX form at all) and a credited row's masked broadcast stay out (D595 credited
                         # vpmaxud, this arm's example until then). A lane
                         # row is a VEX-table row, mapped in an AVX-512 bucket only where a table credits it, so its masked
                         # spelling reads `unmapped` (as before D556); a siliconTable row maps by identity, so `outscope`.
                         ("vpdpwssd", AVX512_BCST, (False, "silicon-evex")),
                         ("vpaddd", AVX512_BCST, (False, "silicon-evex")),
                         ("vpsignd", AVX512_BCST, (False, "outscope")),
                         # ⭐ D595: vpmaxud in its four buckets, and not in FEAT.
                         ("vpmaxud", AVX512_REG, (False, "silicon-evex")),
                         ("vpmaxud", AVX512_MASK, (False, "silicon-evex")),
                         ("vpmaxud", AVX512_BCST, (False, "silicon-evex")),
                         ("vpmaxud", AVX512_BCSTK, (False, "silicon-evex")),
                         ("vpmaxud", AVX512_FEAT, (False, "outscope")),
                         ("vpdpwssd", AVX512_FEAT, (False, "outscope")),
                         ("vpaddd", AVX512_FEAT, (False, "unmapped")),
                         ("vpermb", AVX512_BCST, (False, "outscope")),
                         # ⭐ Z4-R (D557 §7): a lane row credited in the rounding bucket; vminpd (it takes no `{er}`) and
                         # vfixupimmpd (no row) stay out. ⭐ D597: vdivpd and vscalefpd are in
                         ("vfmadd213pd", AVX512_RND, (False, "silicon-evex")),
                         ("vcvtpd2ps", AVX512_RND, (False, "silicon-evex")),
                         ("vdivpd", AVX512_RND, (False, "silicon-evex")),
                         ("vscalefpd", AVX512_RND, (False, "silicon-evex")),
                         ("vminpd", AVX512_RND, (False, "outscope")),
                         ("vfixupimmpd", AVX512_RND, (False, "unmapped")),
                         # ⭐ Z2-8 (D584): the three evexSaeTable rows credited in the `{sae}` bucket, and not in FEAT (a masked
                         # `{sae}`); vfixupimmpd (no row at all) stays out. ⭐ D596: and set CN's, at every scale.
                         ("vgetexpps", AVX512_SAE, (False, "silicon-evex")),
                         ("vgetexppd", AVX512_SAE, (False, "silicon-evex")),
                         ("vcvtps2pd", AVX512_SAE, (False, "silicon-evex")),
                         ("vgetexppd", AVX512_FEAT, (False, "outscope")),
                         ("vrndscalepd", AVX512_SAE, (False, "silicon-evex")),
                         ("vrndscaleps", AVX512_SAE, (False, "silicon-evex")),
                         ("vreducepd", AVX512_SAE, (False, "silicon-evex")),
                         ("vrangeps", AVX512_SAE, (False, "silicon-evex")),
                         ("vrangeps", AVX512_REG, (False, "silicon-evex")),
                         ("vfixupimmpd", AVX512_SAE, (False, "unmapped")),
                         # ⭐ Z2-10 (D586): min, max (evexMinMaxTable rows) and getmant (siliconTable rows) there and in the register
                         # file; a masked one, in FEAT, and a masked plain one stay out (the model halts: `EvexOp.mxcsr`).
                         # ⭐ Z2-12 (D589): the three modifiers under a write mask, decided as their unmasked spelling: a row of each table;
                         # one with no row (vminpd's `{er}`, vmaxps' broadcast, vpmaxsd's); and nothing of it leaks into FEAT.
                         ("vaddpd", AVX512_RNDK, (False, "silicon-evex")),
                         ("vsubps", AVX512_RNDK, (False, "silicon-evex")),
                         ("vdivpd", AVX512_RNDK, (False, "silicon-evex")),
                         ("vminpd", AVX512_RNDK, (False, "outscope")),
                         ("vminps", AVX512_SAEK, (False, "silicon-evex")),
                         ("vgetexppd", AVX512_SAEK, (False, "silicon-evex")),
                         ("vreducepd", AVX512_SAEK, (False, "silicon-evex")),
                         ("vfixupimmpd", AVX512_SAEK, (False, "unmapped")),
                         ("vpunpcklqdq", AVX512_BCSTK, (False, "silicon-evex")),
                         ("vpdpwssd", AVX512_BCSTK, (False, "silicon-evex")),
                         ("vpmaxsd", AVX512_BCSTK, (False, "outscope")),
                         ("vmaxps", AVX512_BCSTK, (False, "outscope")),
                         ("vpunpcklqdq", AVX512_FEAT, (False, "outscope")),
                         # ⭐ Z2-13 (D592): a broadcast into a mask: the integer compares and tests of a doubleword or quadword; a byte compare, an FP
                         # compare (a `siliconTable` name, so it maps there and is refused by `takes_bcst`) and a class test are credited by no row; nor is FEAT. A blend in the two broadcast
                         # buckets, a byte one in neither. D593: a compression in the masked bucket, not in the masked-store one.
                         ("vptestmd", AVX512_KRESB, (False, "silicon-evex")),
                         ("vpcmpnleud", AVX512_KRESB, (False, "silicon-evex")),
                         ("vpcmpeqq", AVX512_KRESB, (False, "silicon-evex")),
                         ("vpcmpeqb", AVX512_KRESB, (False, "unmapped")),
                         ("vptestmb", AVX512_KRESB, (False, "unmapped")),
                         ("vcmpltpd", AVX512_KRESB, (False, "outscope")),
                         ("vfpclasspd", AVX512_KRESB, (False, "unmapped")),
                         ("vpmovd2m", AVX512_KRESB, (False, "unmapped")),
                         ("vptestmd", AVX512_FEAT, (False, "unmapped")),
                         ("vpblendmd", AVX512_BCSTK, (False, "silicon-evex")),
                         ("vblendmpd", AVX512_BCST, (False, "silicon-evex")),
                         ("vpblendmb", AVX512_BCSTK, (False, "unmapped")),
                         ("vpcompressd", AVX512_MASK, (False, "silicon-evex")),
                         ("vcompresspd", AVX512_MASK, (False, "silicon-evex")),
                         ("vpexpandd", AVX512_MSTORE, (False, "unmapped")),
                         ("vpcompressd", AVX512_BCSTK, (False, "unmapped")),
                         ("vminpd", AVX512_SAE, (False, "silicon-evex")),
                         ("vmaxps", AVX512_SAE, (False, "silicon-evex")),
                         ("vgetmantpd", AVX512_SAE, (False, "silicon-evex")),
                         ("vminps", AVX512_REG, (False, "silicon-evex")),
                         ("vgetmantps", AVX512_REG, (False, "silicon-evex")),
                         ("vminpd", AVX512_FEAT, (False, "outscope")),
                         ("vmaxpd", AVX512_MASK, (False, "outscope")),
                         # ⭐ Z2-1 (D567 §7): a kmovTable row credited in the opmask bucket under its own name (no register-
                         # file form to ask); a k mnemonic with no row (kandd: the model steps it, set BV reads it, and no
                         # compiled code in the corpus uses it, so D569 §9 gives it no row) maps nowhere, and so does kmov
                         # in FEAT, a bucket that never holds it. ⭐ Z2-2 (D569 §9): a logic row (kandw) is credited too.
                         ("kmovw", AVX512_KREG, (False, "silicon-evex")),
                         ("kmovq", AVX512_KREG, (False, "silicon-evex")),
                         ("kandw", AVX512_KREG, (False, "silicon-evex")),
                         ("kandd", AVX512_KREG, (False, "unmapped")),
                         ("kmovw", AVX512_FEAT, (False, "unmapped")),
                         # ⭐ Z2-3a (D571 §10): set BW-W's mnemonics credited in the masked bucket, a lane row (vpaddb,
                         # a VEX-table row, mapped only by the bucket's own rule) and a siliconTable EVEX row (identity);
                         # vfmadd213ps (credited unmasked, but an MXCSR arm, so not in POP; vmulps stood here until D594 gave it a masked step, set CL) and vpexpandd (no unmasked credit; vpcompressd until D593;
                         # vmovdqu8 stood here until D578 gave it one: it is credited below, its masked STORE in FEAT is not)
                         # stay out, and each credited row's other masked spellings, in FEAT, stay where they were.
                         ("vpaddb", AVX512_MASK, (False, "silicon-evex")),
                         ("vpmultishiftqb", AVX512_MASK, (False, "silicon-evex")),
                         ("vfmadd213ps", AVX512_MASK, (False, "outscope")),
                         ("vminps", AVX512_MASK, (False, "outscope")),
                         ("vmulps", AVX512_MASK, (False, "silicon-evex")),  # ⭐ Z2-13 (D594), and its neighbours
                         ("vsubpd", AVX512_MASK, (False, "silicon-evex")),
                         ("vdivps", AVX512_MASK, (False, "outscope")),
                         ("vmulps", AVX512_FEAT, (False, "outscope")),
                         ("vpexpandd", AVX512_MASK, (False, "unmapped")),
                         ("vmovdqu8", AVX512_MASK, (False, "silicon-evex")),
                         ("vmovdqu16", AVX512_MASK, (False, "silicon-evex")),
                         ("vmovdqu8", AVX512_FEAT, (False, "outscope")),
                         # ⭐ Z2-3b (D579 §6): a masked store of set CA's mnemonics credited in its own bucket, a siliconTable
                         # EVEX row (identity) and a lane row (vmovaps, mapped only by the bucket's own rule); a scatter (no
                         # name) and vmovntdq (a name the model has, credited unmasked, but it takes no opmask, so it is
                         # not in POP) stay out.
                         ("vmovdqu8", AVX512_MSTORE, (False, "silicon-evex")),
                         ("vmovdqa32", AVX512_MSTORE, (False, "silicon-evex")),
                         ("vmovaps", AVX512_MSTORE, (False, "silicon-evex")),
                         ("vpexpandd", AVX512_MSTORE, (False, "unmapped")),
                         # ⭐ Z2-7 (D581 §6): the gathers in the masked register bucket, one a VEX row's name (vpgatherdd), one in no
                         # other table (vpgatherqq); the scatters in the masked memory bucket; and each in the OTHER
                         # bucket, or in FEAT, stays out.
                         ("vpgatherdd", AVX512_MASK, (False, "silicon-evex")),
                         ("vpgatherqq", AVX512_MASK, (False, "silicon-evex")),
                         ("vgatherqpd", AVX512_MASK, (False, "silicon-evex")),
                         ("vpscatterdd", AVX512_MSTORE, (False, "silicon-evex")),
                         ("vscatterdps", AVX512_MSTORE, (False, "silicon-evex")),
                         ("vpgatherdd", AVX512_MSTORE, (False, "outscope")),
                         ("vpgatherdd", AVX512_FEAT, (False, "outscope")),
                         ("vpscatterdd", AVX512_MASK, (False, "unmapped")),
                         ("vpgatherqq", AVX512_REG, (False, "unmapped")),
                         ("vmovntdq", AVX512_MSTORE, (False, "outscope")),
                         ("vpaddb", AVX512_MSTORE, (False, "unmapped")),
                         ("vmovaps", AVX512_FEAT, (False, "unmapped")),
                         ("vpaddb", AVX512_FEAT, (False, "unmapped")),
                         ("vpmultishiftqb", AVX512_FEAT, (False, "outscope")),
                         # ⭐ Z2-4a (D573 §10): kcmpTable rows credited in the result bucket, one a VEX-table row (vpcmpeqb),
                         # one a VEX.256 silicon row (vpcmpgtq), one in no other table (vptestnmb); vfpclasssd (a scalar: no
                         # row, no name) stays out, and a credited row's broadcast spelling, in FEAT, stays where it was.
                         # ⭐ Z2-9 (D585): kfcmpTable rows there too (both widths; out of scope until then); not in FEAT (a
                         # write-masked or broadcast one), and a scalar FP compare (no row) stays out.
                         ("vpcmpeqb", AVX512_KRES, (False, "silicon-evex")),
                         ("vpcmpgtq", AVX512_KRES, (False, "silicon-evex")),
                         ("vptestnmb", AVX512_KRES, (False, "silicon-evex")),
                         # ⭐ Z2-11 (D588): kbitTable rows there too (unmapped until then); a broadcast class test, in FEAT, stays out.
                         ("vpshufbitqmb", AVX512_KRES, (False, "silicon-evex")),
                         ("vfpclasspd", AVX512_KRES, (False, "silicon-evex")),
                         ("vfpclassps", AVX512_FEAT, (False, "unmapped")),
                         ("vfpclasssd", AVX512_KRES, (False, "unmapped")),
                         ("vcmple_oqpd", AVX512_KRES, (False, "silicon-evex")),
                         ("vcmpnlt_uqps", AVX512_KRES, (False, "silicon-evex")),
                         ("vcmple_oqpd", AVX512_FEAT, (False, "outscope")),
                         ("vcmple_oqsd", AVX512_KRES, (False, "outscope")),
                         ("vptestnmb", AVX512_FEAT, (False, "unmapped")),
                         # ⭐ Z2-5a (D574 §8): kselTable rows credited in the masked bucket (an integer and an FP blend) and
                         # in the mask-into-a-vector bucket (both F7 families); a blend's broadcast, in FEAT, and its
                         # unmasked form, in the register file, stay out (the latter an under-claim, D574 §2.4).
                         ("vpblendmb", AVX512_MASK, (False, "silicon-evex")),
                         ("vblendmpd", AVX512_MASK, (False, "silicon-evex")),
                         ("vpmovm2d", AVX512_KSRC, (False, "silicon-evex")),
                         ("vpbroadcastmw2d", AVX512_KSRC, (False, "silicon-evex")),
                         ("vpblendmd", AVX512_FEAT, (False, "unmapped")),
                         ("vpblendmb", AVX512_REG, (False, "unmapped")),
                         # an F7 form under a write mask is filed in the masked bucket and is #UD in the model: no credit
                         ("vpmovm2d", AVX512_MASK, (False, "unmapped"))):
        _r, cov, cls = _decide(m, ext, _M)
        arm((cov, cls) == want, f"class {m:8s} in {ext:18s} -> covered={cov} {cls}"
            + ("" if (cov, cls) == want else f"   EXPECTED {want}"), "class:" + m)
        d337 += 1
    # ⭐ D485 §10: the ROSTER NAME each AVX-512 credit lands under. `mapped` is keyed by name alone, so a lane row credited
    # under its bare name lands on its VEX credit's key; the class arms above compare (covered, class) and never saw it
    # (the red probe's bare-name mutant was caught by the staleness stamp alone).
    for m, ext, want_r in (("vpaddw", AVX512_REG, "evex:vpaddw"), ("vpaddw", "AVX2/AVX (ymm)", "vpaddw"),
                           ("vpcmpeqb", AVX512_KRES, "evex:vpcmpeqb"), ("vpcmpeqb", "AVX2/AVX (ymm)", "vpcmpeqb"),  # D573
                           ("vptestnmb", AVX512_KRES, "evex:vptestnmb"),  # D573
                           ("vpblendmb", AVX512_MASK, "evex:vpblendmb"), ("vpmovm2d", AVX512_KSRC, "evex:vpmovm2d"),  # D574
                           ("vpmulhrsw", AVX512_REG, "evex:vpmulhrsw"), ("vpmulhrsw", "AVX2/AVX (ymm)", "vpmulhrsw"),
                           ("vpsrad", AVX512_REG, "evex:vpsrad"), ("vpsrad", "AVX2/AVX (ymm)", "vpsrad"),  # D487
                           ("vmovups", AVX512_REG, "evex:vmovups"), ("vmovntdq", AVX512_REG, "evex:vmovntdq"),  # D488
                           ("vpbroadcastw", AVX512_REG, "evex:vpbroadcastw"),  # D489
                           ("vpabsw", AVX512_REG, "evex:vpabsw"), ("vmovddup", AVX512_REG, "evex:vmovddup"),  # D490
                           ("vpermq", AVX512_REG, "evex:vpermq"), ("vpermps", AVX512_REG, "evex:vpermps"),  # D492
                           ("vpmovzxwd", AVX512_REG, "evex:vpmovzxwd"),  # D493
                           ("vmulpd", AVX512_REG, "evex:vmulpd"),  # D494
                           ("vmovq", AVX512_REG, "evex:vmovq"), ("vmovq", "VEX-128 (v… xmm)", "vmovq"),  # D522
                           ("vmovhps", AVX512_REG, "evex:vmovhps"),  # D522
                           ("vmovdqa32", AVX512_REG, "vmovdqa32"),
                           ("vpaddd", AVX512_BCST, "evex:vpaddd"), ("vpdpwssd", AVX512_BCST, "vpdpwssd"),  # D556
                           ("vpsllq", AVX512_BCST, "evex:vpsllq"),  # D556
                           ("vfmadd213pd", AVX512_RND, "evex:vfmadd213pd"), ("vmulps", AVX512_RND, "evex:vmulps"),  # D557
                           ("vgetexpps", AVX512_SAE, "vgetexpps"), ("vcvtps2pd", AVX512_SAE, "evex:vcvtps2pd"),  # D584
                           ("kmovd", AVX512_KREG, "kmovd"), ("kmovb", AVX512_KREG, "kmovb"),  # D567: the bare name
                           ("vpaddb", AVX512_MASK, "evex:vpaddb"), ("vpabsb", AVX512_MASK, "evex:vpabsb"),  # D571
                           ("vmovaps", AVX512_MSTORE, "evex:vmovaps"), ("vmovdqu8", AVX512_MSTORE, "vmovdqu8"),  # D579
                           ("vpmulhrsw", AVX512_NONEW, "evex:vpmulhrsw"), ("vmovdqa32", AVX512_NONEW, "vmovdqa32"),  # D580
                           ("vpgatherdd", AVX512_MASK, "evex:vpgatherdd"), ("vpgatherdd", "AVX2/AVX (ymm)", "vpgatherdd"),  # D581
                           ("vpscatterdq", AVX512_MSTORE, "evex:vpscatterdq"),  # D581
                           ("vminpd", AVX512_SAE, "evex:vminpd"), ("vgetmantpd", AVX512_SAE, "vgetmantpd"),  # D586
                           ("vminpd", AVX512_SAEK, "evex:vminpd"), ("vmulps", AVX512_RNDK, "evex:vmulps"),  # D589: the unmasked key
                           ("vpaddd", AVX512_BCSTK, "evex:vpaddd"), ("vpdpwssd", AVX512_BCSTK, "vpdpwssd"),  # D589
                           ("vpcmpeqd", AVX512_KRESB, "evex:vpcmpeqd"), ("vpblendmd", AVX512_BCSTK, "evex:vpblendmd"),  # D592: the key the form has
                           ("vpcompressd", AVX512_MASK, "evex:vpcompressd"),  # D593
                           ("vmulps", AVX512_MASK, "evex:vmulps"),  # D594
                           ("vpmultishiftqb", AVX512_MASK, "vpmultishiftqb")):  # D571: the register-file key
        _r = _decide(m, ext, _M)[0]
        arm(_r == want_r, f"key   {m:9s} in {ext:23s} -> {_r}" + ("" if _r == want_r else f"   EXPECTED {want_r}"),
            "evex-key:" + m + "/" + ext)
        d337 += 1
    # ⭐ D485 §10: and the EVEX line in report()'s OWN figures (D405 §4: an arm on the function missed the figure). Nothing
    # pinned the line's set: a report that dropped the `evex:<m>` names moved D485's 16,720 to "not differentially covered"
    # with every arm green. One instance per class, each beside the line it must not reach.
    _fxe = collections.Counter({("vmovdqa32", "vector", "AA", AVX512_REG): 3,        # D483: an EVEX siliconTable row
                                ("vpaddw",    "vector", "AA", AVX512_REG): 5,        # D485: a lane row, VEX-table twin
                                ("vpaddw",    "vector", "AA", "AVX2/AVX (ymm)"): 7,  # its VEX credit, on the VEX line
                                ("vpmulhrsw", "vector", "AA", AVX512_REG): 2,        # D485: a lane row, silicon twin
                                ("vpmulhrsw", "vector", "AA", "AVX2/AVX (ymm)"): 11})  # its silicon credit
    with contextlib.redirect_stdout(io.StringIO()):
        _re = report("fixture-evex", _fxe, _M, io.StringIO(), {}, 1, 1)
    _want_e = {"vmovdqa32": 3, "evex:vpaddw": 5, "evex:vpmulhrsw": 2}
    arm(_re["silicon_evex"] == 10 and _re["silicon_evex_all"] == _want_e and _re["vex_all"] == {"vpaddw": 7}
        and _re["silicon_all"] == {"vpmulhrsw": 11} and _re["covered"] == 0 and _re["total"] == 28
        # `miss_all` is everything not in (a), the credited lines included (the honest arm's 41 carries its 35 silicon)
        and sum(_re["miss_all"].values()) == 28,
        f"D485: report()'s EVEX line {_re['silicon_evex']} = {_re['silicon_evex_all']} (want 10 = {_want_e}); VEX line "
        f"{_re['vex_all']}, silicon {_re['silicon_all']}, covered {_re['covered']}, not in (a) "
        f"{sum(_re['miss_all'].values())} of {_re['total']}", "evex-line")
    d337 += 1
    # ⭐ D634 §5 (reader-gemini on #292, MED 1): report()'s own refusal when the bucket table and the four lines disagree.
    # The fixture has one instance of every class, found through `_decide` and not typed, and it reports (the control);
    # with one class out of LABELLED_CLASSES the same fixture must stop with rc 3.
    global LABELLED_CLASSES
    _classes, _one = LABELLED_CLASSES, {}
    for _m in sorted(silicon_of(_M) | vex_of(_M) | bound_of(_M) | {"vmovdqa32"}):
        for _e in ("SSE-legacy (xmm)", "MMX (mm)", "VEX-128 (v… xmm)", "AVX2/AVX (ymm)", AVX512_REG):
            _one.setdefault(_decide(_m, _e, _M)[2], (_m, "vector", "AA", _e))
    _fxd = collections.Counter({_one[_c]: 3 + _i for _i, _c in enumerate(sorted(_classes & set(_one)))})
    with contextlib.redirect_stdout(io.StringIO()):
        _rd = report("fixture-d634", _fxd, _M, io.StringIO(), {}, 1, 1)
    arm(_classes <= set(_one) and sum(_rd["ext_labelled"].values()) == sum(_fxd.values()),
        f"D634 §5: CONTROL: one instance of each of the {len(_classes)} classes, and report() credits all "
        f"{sum(_fxd.values())} on a labelled line; no instance found for {sorted(_classes - set(_one)) or 'none'}",
        "d634:guard:control")
    d337 += 1
    for _drop in sorted(_classes):
        LABELLED_CLASSES, _out, _rc = _classes - {_drop}, io.StringIO(), 0
        try:
            with contextlib.redirect_stdout(_out):
                report("fixture-d634", _fxd, _M, io.StringIO(), {}, 1, 1)
        except SystemExit as e:
            _rc = e.code
        finally:
            LABELLED_CLASSES = _classes
        arm(_rc == 3 and "D634: fixture-d634" in _out.getvalue(),
            f"D634 §5: report() refuses (rc {_rc}, wanted 3) when the bucket table leaves out the class `{_drop}`",
            "d634:guard:" + _drop)
        d337 += 1
    # ⭐ Z3-C4 (D522 §1): a C4 row's register-file instances land on the EVEX line under `evex:<m>`, and its VEX.128 and
    # legacy instances stay on the SILICON line under the bare name: the census choice §1 made (no silicon line moves).
    _fxc = collections.Counter({("vmovq", "vector", "AA", AVX512_REG): 4,
                                ("vmovq", "vector", "AA", "VEX-128 (v… xmm)"): 6,
                                ("vmovq", "vector", "AA", "SSE-legacy (xmm)"): 9,
                                ("vpinsrw", "vector", "AA", AVX512_REG): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rc = report("fixture-evex128", _fxc, _M, io.StringIO(), {}, 1, 1)
    arm(_rc["silicon_evex"] == 5 and _rc["silicon_evex_all"] == {"evex:vmovq": 4, "evex:vpinsrw": 1}
        and _rc["silicon_all"] == {"vmovq": 15} and _rc["covered"] == 0 and _rc["total"] == 20,
        f"D522: report()'s EVEX line {_rc['silicon_evex']} = {_rc['silicon_evex_all']} (want 5); silicon line "
        f"{_rc['silicon_all']} (want vmovq 15); covered {_rc['covered']} of {_rc['total']}", "evex128-line")
    d337 += 1
    # ⭐ Z3-C4 (D522 §1): `evex128_refusal`, each refusal driven, beside the shipped tree's own reading (None).
    _e128, _sil = evex128_mnemonics(), silicon_mnemonics()
    _s256, _sevx, _evl, _vex = silicon256_mnemonics(), silicon_evex_mnemonics(), evex_lane_mnemonics(), _M.vex
    for _lbl, _t, _md, _want in (
            ("the shipped table", _e128, _e128, None),
            ("a row missing from the COVERAGE.md line", _e128, _e128 - {"vmovq"}, "disagree"),
            ("a VEX.256 silicon row", _e128 | {"vpmulhrsw"}, _e128 | {"vpmulhrsw"}, "a VEX.256 silicon row"),
            ("a VEX-table row", _e128 | {"vpaddw"}, _e128 | {"vpaddw"}, "a VEX-table row"),
            ("an EVEX siliconTable row", _e128 | {"vmovdqa32"}, _e128 | {"vmovdqa32"}, "an EVEX siliconTable row"),
            # Z3-C2 (D527 §8): vrcp28pd, not vpermb, which C2 made a siliconTable row (the arm then read the wrong refusal).
            ("a name with no row at all", _e128 | {"vrcp28pd"}, _e128 | {"vrcp28pd"}, "not a siliconTable row")):
        _why = evex128_refusal(_t, _md, _sil, _s256, _sevx, _evl, _vex)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D522: evex128_refusal on {_lbl} -> {(_why or 'None')[:90]}", "evex128-refusal:" + _lbl)
        d337 += 1
    # ⭐ Z4-B (D556 §6): a broadcast row's instances land on the EVEX line under its register-file key (bare for a silicon
    # EVEX row, `evex:<m>` for a lane row), beside its register-file instances; vpsignd's and a masked one's do not.
    _fxb = collections.Counter({("vpdpwssd", "vector", "AA", AVX512_BCST): 3, ("vpdpwssd", "vector", "AA", AVX512_REG): 2,
                                ("vpaddd", "vector", "AA", AVX512_BCST): 5, ("vpsignd", "vector", "AA", AVX512_BCST): 7,
                                ("vpaddd", "vector", "AA", AVX512_FEAT): 11})
    with contextlib.redirect_stdout(io.StringIO()):
        _rb = report("fixture-evexbcst", _fxb, _M, io.StringIO(), {}, 1, 1)
    arm(_rb["silicon_evex"] == 10 and _rb["silicon_evex_all"] == {"vpdpwssd": 5, "evex:vpaddd": 5}
        and _rb["covered"] == 0 and _rb["total"] == 28,
        f"D556: report()'s EVEX line {_rb['silicon_evex']} = {_rb['silicon_evex_all']} (want 10: vpdpwssd 5, evex:vpaddd 5); "
        f"covered {_rb['covered']} of {_rb['total']}", "evexbcst-line")
    d337 += 1
    # ⭐ Z4-B (D556 §6): `evex_bcst_refusal`, each refusal driven, beside the shipped tree's own reading (None).
    _ebc = evex_bcst_mnemonics()
    for _lbl, _t, _md, _want in (
            ("the shipped table", _ebc, _ebc, None),
            ("a row missing from the COVERAGE.md line", _ebc, _ebc - {"vpaddd"}, "disagree"),
            ("a name on the COVERAGE.md line alone", _ebc, _ebc | {"vpaddb"}, "only in COVERAGE.md: ['vpaddb']"),
            ("a row with no EVEX credit unbroadcast (vpsignd)", _ebc | {"vpsignd"}, _ebc | {"vpsignd"},
             "vpsignd (outscope)"),
            ("a name with no row at all", _ebc | {"vrcp28pd"}, _ebc | {"vrcp28pd"}, "vrcp28pd (unmapped)")):
        _why = evex_bcst_refusal(_t, _md, _M)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D556: evex_bcst_refusal on {_lbl} -> {(_why or 'None')[:90]}", "evexbcst-refusal:" + _lbl)
        d337 += 1
    # ⭐ Z4-R (D557 §7): `evex_rnd_refusal`, each refusal driven, and a report fixture on the rounding bucket.
    _erd = evex_rnd_mnemonics()
    for _lbl, _t, _md, _want in (
            ("the shipped table", _erd, _erd, None),
            ("a row missing from the COVERAGE.md line", _erd, _erd - {"vmulpd"}, "disagree"),
            ("a name on the COVERAGE.md line alone", _erd, _erd | {"vpaddb"}, "only in COVERAGE.md: ['vpaddb']"),
            ("a row with no EVEX form (vhaddps)", _erd | {"vhaddps"}, _erd | {"vhaddps"}, "vhaddps (outscope)"),
            ("a name with no row at all (vfixupimmpd)", _erd | {"vfixupimmpd"}, _erd | {"vfixupimmpd"}, "vfixupimmpd (unmapped)")):
        _why = evex_rnd_refusal(_t, _md, _M)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D557: evex_rnd_refusal on {_lbl} -> {(_why or 'None')[:90]}", "evexrnd-refusal:" + _lbl)
        d337 += 1
    _fxr = collections.Counter({("vfmadd213pd", "vector", "AA", AVX512_RND): 4, ("vfmadd213pd", "vector", "AA", AVX512_REG): 1,
                                ("vminpd", "vector", "AA", AVX512_RND): 2, ("vminpd", "vector", "AA", AVX512_FEAT): 3})
    with contextlib.redirect_stdout(io.StringIO()):
        _rr = report("fixture-evexrnd", _fxr, _M, io.StringIO(), {}, 1, 1)
    arm(_rr["silicon_evex"] == 5 and _rr["silicon_evex_all"] == {"evex:vfmadd213pd": 5} and _rr["covered"] == 0
        and _rr["total"] == 10,
        f"D557: report()'s EVEX line {_rr['silicon_evex']} = {_rr['silicon_evex_all']} (want 5: evex:vfmadd213pd); "
        f"covered {_rr['covered']} of {_rr['total']}", "evexrnd-line")
    d337 += 1
    # ⭐ Z2-8 (D584): `evex_sae_refusal`, each refusal driven, and a report fixture on the `{sae}` bucket.
    _esa = evex_sae_mnemonics()
    for _lbl, _t, _md, _want in (
            ("the shipped table", _esa, _esa, None),
            ("a row missing from the COVERAGE.md line", _esa, _esa - {"vgetexppd"}, "disagree"),
            ("a row that halts at some immediate (pcmpistri)", _esa | {"pcmpistri"}, _esa | {"pcmpistri"}, "halt at some immediate"),
            ("a name with no EVEX row (vfixupimmpd)", _esa | {"vfixupimmpd"}, _esa | {"vfixupimmpd"}, "vfixupimmpd (unmapped)")):
        _why = evex_sae_refusal(_t, _md, _M)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D584: evex_sae_refusal on {_lbl} -> {(_why or 'None')[:90]}", "evexsae-refusal:" + _lbl)
        d337 += 1
    _fxs = collections.Counter({("vgetexppd", "vector", "AA", AVX512_SAE): 4, ("vcvtps2pd", "vector", "AA", AVX512_SAE): 2,
                                ("vfixupimmpd", "vector", "AA", AVX512_SAE): 5, ("vgetexppd", "vector", "AA", AVX512_FEAT): 3})
    with contextlib.redirect_stdout(io.StringIO()):
        _rs = report("fixture-evexsae", _fxs, _M, io.StringIO(), {}, 1, 1)
    arm(_rs["silicon_evex"] == 6 and _rs["silicon_evex_all"] == {"vgetexppd": 4, "evex:vcvtps2pd": 2} and _rs["covered"] == 0
        and _rs["total"] == 14,
        f"D584: report()'s EVEX line {_rs['silicon_evex']} = {_rs['silicon_evex_all']} (want 6: vgetexppd 4, evex:vcvtps2pd 2); "
        f"covered {_rs['covered']} of {_rs['total']}", "evexsae-line")
    d337 += 1
    # ⭐ Z2-4a (D573 §10): `kcmp_refusal`, each refusal driven beside the shipped reading (None); the model's credit is the
    # table; and a report fixture on the result bucket (credited rows, an uncredited scalar FP compare, a broadcast in FEAT).
    _kcm = kcmp_mnemonics()
    arm(len(_kcm) == 147 and kcmp_of(_M) == _kcm, f"D573, D585, D588: the model's result credit is kcmpTable, kfcmpTable and kbitTable ({len(_kcm)} rows)",
        "kcmp-read")
    d337 += 1
    for _lbl, _t, _md, _want in (
            ("the shipped table", _kcm, _kcm, None),
            ("a row missing from the COVERAGE.md line", _kcm, _kcm - {"vptestnmb"}, "disagree"),
            ("a k mnemonic (kandw)", _kcm | {"kandw"}, _kcm | {"kandw"}, "k mnemonics"),
            ("a row an EVEX lane credit keys (vpaddw)", _kcm | {"vpaddw"}, _kcm | {"vpaddw"}, "already keys")):
        _why = kcmp_refusal(_t, _md, _M)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D573: kcmp_refusal on {_lbl} -> {(_why or 'None')[:90]}", "kcmp-refusal:" + _lbl)
        d337 += 1
    # ⭐ Z2-13 (D592): `takes_bcst` is a rule over names; over the two tables it is exactly set CJ's mnemonics, every one of which silicon read.
    sys.path.insert(0, os.path.join(root, "hwprobe"))
    import mk_evexkb_rows as _cj
    _tb = {m for m in evex_attr_mnemonics("kcmpTable", "D573") | ksel_mnemonics() if takes_bcst(m)}
    arm(_tb == {o.mn for o in _cj.OPS} and len(_tb) == 42 and not any(takes_bcst(m) for m in evex_attr_mnemonics("kfcmpTable", "D585")
                                                                      | evex_attr_mnemonics("kbitTable", "D588")),
        f"D592: the rows credited with a broadcast are set CJ's mnemonics ({len(_tb)}), and no FP compare, class test or bit shuffle", "kcmp-bcst")
    d337 += 1
    _fxk = collections.Counter({("vptestnmb", "vector", "AA", AVX512_KRES): 4, ("vpcmpeqb", "vector", "AA", AVX512_KRES): 2,
                                ("vcmple_oqsd", "vector", "AA", AVX512_KRES): 1, ("vpcmpeqb", "vector", "AA", AVX512_FEAT): 3})
    with contextlib.redirect_stdout(io.StringIO()):
        _rkc = report("fixture-kcmp", _fxk, _M, io.StringIO(), {}, 1, 1)
    arm(_rkc["silicon_evex"] == 6 and _rkc["silicon_evex_all"] == {"evex:vptestnmb": 4, "evex:vpcmpeqb": 2}
        and _rkc["covered"] == 0 and _rkc["total"] == 10,
        f"D573: report()'s EVEX line {_rkc['silicon_evex']} = {_rkc['silicon_evex_all']} (want 6: evex:vptestnmb 4, "
        f"evex:vpcmpeqb 2); covered {_rkc['covered']} of {_rkc['total']}", "kcmp-line")
    d337 += 1
    # ⭐ Z2-5a (D574 §8): `ksel_refusal`, each refusal driven beside the shipped reading (None); the model's credit is the
    # table; and a report fixture over both credited buckets (a blend, an F7 form, a broadcast blend in FEAT).
    _ksl = ksel_mnemonics()
    arm(len(_ksl) == 16 and ksel_of(_M) == _ksl, f"D574: the model's select credit is kselTable ({len(_ksl)} rows)",
        "ksel-read")
    d337 += 1
    # The clash clause can refuse only a blend or F7 name that another table also credits (the family clause refuses every
    # other name first), and no shipped table does, so its two arms read stand-in models that credit one elsewhere.

    def _mwith(**kw):  # the census's own model with members added to named sets (row 284: the clash asks `_decide`)
        import copy
        _c = copy.copy(_M)
        for _k, _v in kw.items():
            setattr(_c, _k, getattr(_M, _k) | frozenset(_v))
        return _c
    for _lbl, _t, _md, _mm, _want in (
            ("the shipped table", _ksl, _ksl, _M, None),
            ("a row missing from the COVERAGE.md line", _ksl, _ksl - {"vpmovm2d"}, _M, "disagree"),
            ("a k mnemonic (kandw)", _ksl | {"kandw"}, _ksl | {"kandw"}, _M, "k mnemonics"),
            ("a row of neither family (vpexpandd)", _ksl | {"vpexpandd"}, _ksl | {"vpexpandd"}, _M, "neither family"),
            ("a row an EVEX silicon credit also keys (a model crediting vpblendmb there)", _ksl, _ksl,
             _mwith(names={"vpblendmb"}, silicon_evex={"vpblendmb"}), "already keys"),
            ("a row a kcmpTable credit also keys (a model crediting vpmovm2d there)", _ksl, _ksl, _mwith(kcmp={"vpmovm2d"}),
             "already keys")):
        _why = ksel_refusal(_t, _md, _mm)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D574: ksel_refusal on {_lbl} -> {(_why or 'None')[:90]}", "ksel-refusal:" + _lbl)
        d337 += 1
    _fxs = collections.Counter({("vpblendmb", "vector", "AA", AVX512_MASK): 3, ("vpmovm2d", "vector", "AA", AVX512_KSRC): 2,
                                ("vpblendmd", "vector", "AA", AVX512_FEAT): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rks = report("fixture-ksel", _fxs, _M, io.StringIO(), {}, 1, 1)
    arm(_rks["silicon_evex"] == 5 and _rks["silicon_evex_all"] == {"evex:vpblendmb": 3, "evex:vpmovm2d": 2}
        and _rks["covered"] == 0 and _rks["total"] == 6,
        f"D574: report()'s EVEX line {_rks['silicon_evex']} = {_rks['silicon_evex_all']} (want 5: evex:vpblendmb 3, "
        f"evex:vpmovm2d 2); covered {_rks['covered']} of {_rks['total']}", "ksel-line")
    d337 += 1
    # ⭐ Z2-1 (D567 §7): `kmov_refusal`, each refusal driven (the clash on a plain set whose names hold `kmovw`, because no
    # shipped table can hold a k name), and a report fixture on the opmask bucket.
    _kmv = kmov_mnemonics()
    for _lbl, _t, _md, _mod, _want in (
            ("the shipped table", _kmv, _kmv, _M, None),
            ("a row missing from the COVERAGE.md line", _kmv, _kmv - {"kmovw"}, _M, "disagree"),
            ("a name on the COVERAGE.md line alone", _kmv, _kmv | {"kfoo"}, _M, "only in COVERAGE.md: ['kfoo']"),
            ("a row that is not a k mnemonic (vmovdqa32)", _kmv | {"vmovdqa32"}, _kmv | {"vmovdqa32"}, _M,
             "not k mnemonics"),
            ("a row the model also names (kmovw in names)", _kmv, _kmv, frozenset(names_of(_M)) | {"kmovw"},
             "already credits under the same name: ['kmovw']")):
        _why = kmov_refusal(_t, _md, _mod)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D567: kmov_refusal on {_lbl} -> {(_why or 'None')[:90]}", "kmov-refusal:" + _lbl)
        d337 += 1
    _fxk = collections.Counter({("kmovw", "vector", "AA", AVX512_KREG): 4, ("kmovq", "vector", "AA", AVX512_KREG): 2,
                                ("kandd", "vector", "AA", AVX512_KREG): 3, ("vpaddd", "vector", "AA", AVX512_FEAT): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rk = report("fixture-kmov", _fxk, _M, io.StringIO(), {}, 1, 1)
    arm(_rk["silicon_evex"] == 6 and _rk["silicon_evex_all"] == {"kmovw": 4, "kmovq": 2} and _rk["covered"] == 0
        and _rk["total"] == 10,
        f"D567: report()'s EVEX line {_rk['silicon_evex']} = {_rk['silicon_evex_all']} (want 6: kmovw 4, kmovq 2); "
        f"covered {_rk['covered']} of {_rk['total']}", "kmov-line")
    d337 += 1
    # ⭐ Row 284 (D577): a NEW credit table (a `Model` set `kfake` and a `_decide` clause, in no refusal's list) that keys a
    # mnemonic another table already credits is REFUSED by that table's refusal: `evex:vpcmpeqb` beside kcmp's, `evex:vpmovm2d`
    # beside ksel's, and the bare `kmovw` beside kmov's. Until D577 each refusal listed the earlier tables by name.
    # ⭐ Z2-7 (D581 §6): `vsib_refusal`, each refusal driven beside the shipped reading (None); the model's credit is the table;
    # and a report fixture over both credited buckets, with the same gather name at VEX beside it on its own line.
    _vsb = vsib_mnemonics()
    arm(len(_vsb) == 16 and vsib_of(_M) == _vsb, f"D581: the model's gather and scatter credit is vsibTable ({len(_vsb)} rows)",
        "vsib-read")
    d337 += 1
    for _lbl, _t, _md, _mm, _want in (
            ("the shipped table", _vsb, _vsb, _M, None),
            ("a row missing from the COVERAGE.md line", _vsb, _vsb - {"vpscatterdd"}, _M, "disagree"),
            ("a row of neither family (vpcompressd)", _vsb | {"vpcompressd"}, _vsb | {"vpcompressd"}, _M, "neither a gather"),
            ("a row an EVEX silicon credit also keys (a model crediting vpgatherdd there)", _vsb, _vsb,
             _mwith(silicon_evex={"vpgatherdd"}), "already keys")):
        _why = vsib_refusal(_t, _md, _mm)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D581: vsib_refusal on {_lbl} -> {(_why or 'None')[:90]}", "vsib-refusal:" + _lbl)
        d337 += 1
    _fxv = collections.Counter({("vpgatherdd", "vector", "AA", AVX512_MASK): 4, ("vpscatterdq", "vector", "AA", AVX512_MSTORE): 3,
                                ("vpgatherdd", "vector", "AA", "AVX2/AVX (ymm)"): 2, ("vpcompressd", "vector", "AA", AVX512_MSTORE): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rv = report("fixture-vsib", _fxv, _M, io.StringIO(), {}, 1, 1)
    arm(_rv["silicon_evex"] == 7 and _rv["silicon_evex_all"] == {"evex:vpgatherdd": 4, "evex:vpscatterdq": 3}
        and _rv["covered"] == 0 and _rv["total"] == 10,
        f"D581: report()'s EVEX line {_rv['silicon_evex']} = {_rv['silicon_evex_all']} (want 7: evex:vpgatherdd 4, "
        f"evex:vpscatterdq 3; the VEX gather is another line's); covered {_rv['covered']} of {_rv['total']}", "vsib-line")
    d337 += 1
    # ⭐ Row 292 (D582): the residue over a fixture of two columns: what is credited (silicon-evex, bound) is left out, what is not
    # (unmapped, outscope) is listed by column; each identity refuses a column that breaks it; `--check`'s comparison reds an
    # edited count, a dropped row and an absent section, beside the section the fixture derives.
    _col = lambda miss, ext, evx: dict(miss_by_ext=miss, ext=ext, silicon_evex=evx)
    _R = {"a": _col({"vpaddb (vector operand)": {AVX512_MASK: 5}, "vgetexppd": {AVX512_FEAT: 3}, "vrcp14pd": {AVX512_REG: 2},
                     "addps": {"SSE-legacy (xmm)": 9}}, {AVX512_MASK: 5, AVX512_FEAT: 3, AVX512_REG: 2, "SSE-legacy (xmm)": 9}, 5),
          "b": _col({"vgetexppd": {AVX512_FEAT: 1}, "vaddpd": {AVX512_FEAT: 4}}, {AVX512_FEAT: 5}, 0), "_asm_pooled": {"total": 1}}
    _rw, _by, _why = avx512_residue(_R, _M)
    arm(_why is None and _rw == {(AVX512_FEAT, "vgetexppd"): {"a": 3, "b": 1}, (AVX512_FEAT, "vaddpd"): {"b": 4}}
        and _by.get("silicon-evex") == 5 and _by.get("bound") == 2,
        f"D582: the residue lists what no row credits, by column ({ {m: c for (_e, m), c in _rw.items()} }); credited {_by}", "residue-rows")
    _bad1 = dict(_R, b=dict(_R["b"], ext={AVX512_FEAT: 6}))
    arm("bucket tables" in (avx512_residue(_bad1, _M)[2] or ""), "D582: a column whose classes do not sum to its bucket table is refused",
        "residue-total")
    _bad2 = dict(_R, a=dict(_R["a"], silicon_evex=4))
    arm("EVEX lines" in (avx512_residue(_bad2, _M)[2] or ""), "D582: a residue that disagrees with the published EVEX line is refused",
        "residue-line")
    _doc = "# x\n\n" + residue_section(_R, _M)[0] + "\n## The controls\n"
    arm(residue_drift(_doc, _R, _M) is None and residue_drift(_doc.replace("| 4 | `vaddpd`", "| 5 | `vaddpd`"), _R, _M) is not None
        and "no `" in residue_drift(_doc.replace(RESIDUE_HEAD, "## y"), _R, _M)
        and residue_drift("\n".join(x for x in _doc.split("\n") if "vgetexppd" not in x), _R, _M) is not None,
        "D582: --check's comparison accepts the derived section, and reds an edited count, a dropped row and an absent section", "residue-drift")
    with contextlib.redirect_stdout(io.StringIO()):
        _rc = check_residue("docs/DEMAND-CENSUS.md")
    arm(_rc == 0, "D582: the shipped document's section is what its JSON derives", "residue-shipped")
    d337 += 5
    _real_decide = _decide
    for _lbl, _m, _x, _f in (("kcmp_refusal", "vpcmpeqb", AVX512_KSRC, lambda: kcmp_refusal(_kcm, _kcm, _M)),
                             ("ksel_refusal", "vpmovm2d", AVX512_KREG, lambda: ksel_refusal(_ksl, _ksl, _M)),
                             ("kmov_refusal", "kmovw", AVX512_KREG, lambda: kmov_refusal(_kmv, _kmv, _M)),
                             ("vsib_refusal", "vpscatterdd", AVX512_KREG, lambda: vsib_refusal(_vsb, _vsb, _M))):
        def _collide(m, ext, model, _m=_m, _x=_x):
            if m == _m and ext == _x and _m in getattr(model, "kfake", ()):
                return (evex_name(m) if not m.startswith("k") else m), False, "silicon-evex"
            return _real_decide(m, ext, model)
        _M.kfake = frozenset({_m})
        globals()["_decide"] = _collide
        try:
            _why = _f()
        finally:
            globals()["_decide"] = _real_decide
            del _M.kfake
        arm(_why is not None and _m in _why, f"D577: {_lbl} refuses a collision with a credit in no list ({_m}) -> "
            f"{(_why or 'None')[:90]}", "collide:" + _lbl)
        d337 += 1
    # ⭐ Row 282 (D576): the EVEX line's keys are what `_decide` credits `silicon-evex`, so a NEW credit table, in the shape every
    # one since D483 arrived in (a `Model` set and a `_decide` clause crediting its rows under a key of its own), counts on
    # the line with no term in `report()`. `_decide` is replaced for this fixture only, and restored.
    _real_decide = _decide

    def _planted_decide(m, ext, model):
        if m == "vfakeop" and ext == AVX512_KRES and "vfakeop" in getattr(model, "kfake", ()):
            return evex_name(m), False, "silicon-evex"
        return _real_decide(m, ext, model)
    _fxf = collections.Counter({("vfakeop", "vector", "AA", AVX512_KRES): 3, ("vpaddd", "vector", "AA", AVX512_FEAT): 1})
    _M.kfake = frozenset({"vfakeop"})
    globals()["_decide"] = _planted_decide
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            _rf = report("fixture-new-credit", _fxf, _M, io.StringIO(), {}, 1, 1)
    finally:
        globals()["_decide"] = _real_decide
        del _M.kfake
    arm(_rf["silicon_evex"] == 3 and _rf["silicon_evex_all"] == {"evex:vfakeop": 3} and _rf["covered"] == 0
        and _rf["total"] == 4,
        f"D576: a new credit table counts on report()'s EVEX line with no term of its own: {_rf['silicon_evex']} = "
        f"{_rf['silicon_evex_all']} (want 3: evex:vfakeop 3); covered {_rf['covered']} of {_rf['total']}", "evex-line-derived")
    d337 += 1
    # ⭐ Row 282 (D576): and the line takes the EVEX class ONLY. An EVEX T-bound row (D543) is credited in the register-file
    # bucket too, class `bound`, on the T-bound line: it must not be counted on the EVEX line as well. No fixture asked this
    # until D576's red probe read the mutant that takes every credited class BLIND.
    _bev = sorted(bound_evex_of(_M))[0]
    _fxt = collections.Counter({(_bev, "vector", "AA", AVX512_REG): 3, ("vpaddd", "vector", "AA", AVX512_FEAT): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rt = report("fixture-bound-evex", _fxt, _M, io.StringIO(), {}, 1, 1)
    arm(_rt["bound"] == 3 and _rt["bound_all"] == {_bev: 3} and _rt["silicon_evex"] == 0 and _rt["covered"] == 0
        and _rt["total"] == 4,
        f"D576: an EVEX T-bound row ({_bev}) at the register file is on the T-bound line ({_rt['bound']} = {_rt['bound_all']}) "
        f"and not the EVEX line ({_rt['silicon_evex']}); covered {_rt['covered']} of {_rt['total']}", "bound-evex-line")
    d337 += 1
    # ⭐ Z2-3a (D571 §10): `evex_mask_refusal`, each refusal driven beside the shipped reading (None); the reader refuses
    # a POP that is absent or empty (never reads zero); and a report fixture on the masked bucket.
    _emk = evex_mask_of(_M)
    arm(len(_emk) > 0 and _emk == evex_mask_mnemonics(), f"D571: the model's masked credit is the generator's POP "
        f"({len(_emk)} mnemonics)", "evexmask-read")
    d337 += 1
    for _lbl, _t, _want in (("the shipped population", _emk, None),
                            ("a k mnemonic (kandw)", _emk | {"kandw"}, "k mnemonics"),
                            ("a row with no unmasked EVEX credit (vpexpandd)", _emk | {"vpexpandd"}, "vpexpandd (unmapped)")):
        _why = evex_mask_refusal(_t, _M)
        arm((_why is None) if _want is None else (_why is not None and _want in _why),
            f"D571: evex_mask_refusal on {_lbl} -> {(_why or 'None')[:90]}", "evexmask-refusal:" + _lbl)
        d337 += 1
    # ⭐ Z2-13 (D594): both populations are in the credit, each whole, and they share no mnemonic (one MXCSR arm in set BW-W's would be a select after a flag).
    # ⭐ D595: and set CM's one.
    _bw, _cl, _cm = pop_literal(EVEX_MASK_POP, "D571"), pop_literal(EVEX_FPMASK_POP, "D594"), pop_literal(EVEX_MAXMASK_POP, "D595")
    arm(_emk == _bw | _cl | _cm and len(_emk) == len(_bw) + len(_cl) + len(_cm) and len(_cl) == 6 and _cm == {"vpmaxud"},
        f"D594, D595: the masked credit is set BW-W's population ({len(_bw)}), set CL's ({len(_cl)}) and set CM's ({len(_cm)}), disjoint", "evexfpmask-read")
    d337 += 1
    import tempfile as _tf
    with _tf.TemporaryDirectory(prefix="x86lean-census-pop-") as _td:
        for _lbl, _body in (("an empty POP", "POP = {\n}\n"), ("no POP at all", "OTHER = {\n}\n")):
            _pp = os.path.join(_td, "gen.py")
            open(_pp, "w", encoding="utf-8").write(_body)
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    evex_mask_mnemonics(_pp)
                _rc = 0
            except SystemExit as _e:
                _rc = _e.code
            arm(_rc == 2, f"D571: the POP reader on {_lbl} refuses rc {_rc} (want 2)", "evexmask-reader:" + _lbl)
            d337 += 1
    _fxm = collections.Counter({("vpaddb", "vector", "AA", AVX512_MASK): 4, ("vpmultishiftqb", "vector", "AA", AVX512_MASK): 2,
                                ("vfmadd213ps", "vector", "AA", AVX512_MASK): 3, ("vpaddb", "vector", "AA", AVX512_FEAT): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rm = report("fixture-evexmask", _fxm, _M, io.StringIO(), {}, 1, 1)
    arm(_rm["silicon_evex"] == 6 and _rm["silicon_evex_all"] == {"evex:vpaddb": 4, "vpmultishiftqb": 2}
        and _rm["covered"] == 0 and _rm["total"] == 10,
        f"D571: report()'s EVEX line {_rm['silicon_evex']} = {_rm['silicon_evex_all']} (want 6: evex:vpaddb 4, "
        f"vpmultishiftqb 2); covered {_rm['covered']} of {_rm['total']}", "evexmask-line")
    d337 += 1
    # ⭐ Z2-3b (D579 §6): the masked stores' population is its generator's POP, judged by the same refusal function; model load
    # asks that function of THIS population too (a planted Model with a member nobody credits unmasked is refused, rc 2);
    # and a report fixture on the masked-store bucket.
    _ems = evex_mstore_of(_M)
    arm(len(_ems) > 0 and _ems == evex_mstore_mnemonics() and evex_mask_refusal(_ems, _M) is None,
        f"D579: the model's masked-store credit is set CA's POP ({len(_ems)} mnemonics), and the refusal accepts it", "evexmstore-read")
    d337 += 1
    _real = globals()["evex_mstore_mnemonics"]
    globals()["evex_mstore_mnemonics"] = lambda path=None: _ems | {"vpexpandd"}
    try:
        with contextlib.redirect_stdout(io.StringIO()) as _so:
            model_mnemonics()
        _rc = 0
    except SystemExit as _e:
        _rc = _e.code
    finally:
        globals()["evex_mstore_mnemonics"] = _real
    arm(_rc == 2 and "D579" in _so.getvalue() and "vpexpandd (unmapped)" in _so.getvalue(),
        f"D579: model load refuses a masked-store row nobody credits unmasked (vpexpandd), rc {_rc} (want 2)", "evexmstore-load")
    d337 += 1
    _fxs2 = collections.Counter({("vmovaps", "vector", "AA", AVX512_MSTORE): 4, ("vmovdqu8", "vector", "AA", AVX512_MSTORE): 2,
                                 ("vpcompressd", "vector", "AA", AVX512_MSTORE): 3, ("vmovdqu8", "vector", "AA", AVX512_FEAT): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rs2 = report("fixture-evexmstore", _fxs2, _M, io.StringIO(), {}, 1, 1)
    arm(_rs2["silicon_evex"] == 6 and _rs2["silicon_evex_all"] == {"evex:vmovaps": 4, "vmovdqu8": 2}
        and _rs2["covered"] == 0 and _rs2["total"] == 10,
        f"D579: report()'s EVEX line {_rs2['silicon_evex']} = {_rs2['silicon_evex_all']} (want 6: evex:vmovaps 4, vmovdqu8 2; "
        f"a compress and a FEAT instance stay out); covered {_rs2['covered']} of {_rs2['total']}", "evexmstore-line")
    d337 += 1
    # ⭐ Row 288 (D580 §3): the population at registers 0-15 is what the committed functions run, filtered by the register-file
    # decision: every member has both, and the functions' T-bound and uncredited names stay out; the reader refuses a folder
    # with no such function; and a report fixture on the bucket.
    _elf, _elw = evex_low_functions(), evex_low_of(_M)
    _out = sorted(_elf - _elw)
    arm(len(_elw) > 0 and _elw < _elf and all(_decide(m, AVX512_REG, _M)[2] == "silicon-evex" for m in _elw)
        and all(_decide(m, AVX512_REG, _M)[2] != "silicon-evex" for m in _out) and "vrcp14pd" in _out,
        f"D580: {len(_elw)} of the {len(_elf)} mnemonics run at registers 0-15 are credited there; kept out: {' '.join(_out)}", "evexlow-read")
    d337 += 1
    with _tf.TemporaryDirectory(prefix="x86lean-census-low-") as _td:
        open(os.path.join(_td, "hi_ops.S"), "w", encoding="utf-8").write(
            "        vpaddb %xmm19, %xmm17, %xmm18               /* 62 a1 75 00 fc d3 */\n"
            "        vpaddb %xmm3, %xmm1, %xmm2                  /* c5 f1 fc d3 */\n")
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                evex_low_functions(folder=_td)
            _rc = 0
        except SystemExit as _e:
            _rc = _e.code
        open(os.path.join(_td, "lo_ops.S"), "w", encoding="utf-8").write(
            "        {evex} vpaddb %xmm3, %xmm1, %xmm2           /* 62 f1 75 08 fc d3 */\n"
            "        vpaddw %xmm3, %xmm1, %xmm2 {%k1}            /* 62 f1 75 09 fd d3 */\n")
        _got = evex_low_functions(folder=_td)
    arm(_rc == 2 and _got == {"vpaddb"}, f"D580: the reader refuses a folder whose functions are high or VEX (rc {_rc}, want 2), and "
        f"reads a low EVEX one and not a masked one ({sorted(_got)})", "evexlow-reader")
    d337 += 1
    _fxl = collections.Counter({("vpmulhrsw", "vector", "AA", AVX512_NONEW): 3, ("vmovdqa32", "vector", "AA", AVX512_NONEW): 2,
                                ("vrcp14pd", "vector", "AA", AVX512_NONEW): 1, ("vinserti64x4", "vector", "AA", AVX512_NONEW): 1})
    with contextlib.redirect_stdout(io.StringIO()):
        _rl = report("fixture-evexlow", _fxl, _M, io.StringIO(), {}, 1, 1)
    arm(_rl["silicon_evex"] == 5 and _rl["silicon_evex_all"] == {"evex:vpmulhrsw": 3, "vmovdqa32": 2} and _rl["bound"] == 0
        and _rl["covered"] == 0 and _rl["total"] == 7,
        f"D580: report()'s EVEX line {_rl['silicon_evex']} = {_rl['silicon_evex_all']} (want 5); a T-bound row and a form with no "
        f"function stay out; covered {_rl['covered']} of {_rl['total']}", "evexlow-line")
    d337 += 1
    # ⭐ Row 328 (D610): the arms above drive each refusal as a FUNCTION, and nothing drove the LOAD that asks it: with the one
    # call in `model_mnemonics` replaced by `None` every arm stayed green. `load_refusals` loads the whole model from a copy
    # of the two files, once for each way they can disagree.
    for _ok, _lbl, _tag in load_refusals():
        arm(_ok, "D610: " + _lbl, _tag)
        d337 += 1
    # ⭐ Row 328 (D610): the opmask bucket, over each of the eight mask registers as the ONLY one an instruction names (a
    # pattern that began at k1 filed `kortestw %k0, %k0` as a masked vector form, and no arm had ever asked about k0 alone).
    for _ops, _mn, _want in ([(f"%k{i}, %k{i}", "kortestw", AVX512_KREG) for i in range(8)]
                             + [("%eax, %k0", "kmovw", AVX512_KREG), ("%k0, (%rdi)", "kmovw", AVX512_KREG),
                                ("%zmm1, %zmm2, %k0", "vpcmpeqd", AVX512_KRES)]):
        _g = avx512_bucket(_ops, _mn)
        arm(_g == _want, f"D610: avx512_bucket({_mn} {_ops}) -> {_g}", f"kreg-bucket:{_mn}:{_ops}")
        d337 += 1
    # ⭐⭐ Row 268 (D558 §3): the halting-immediate guard. (1) `halt_imm` on each side of each guard, D558's own instances
    # among them; (2) `_classify` feeds the sink on BOTH paths (no symbols, and a symbol map), by its one statement;
    # (3) `check_halt_guard` credits exactly what `_decide` credits; (4) the tripwire over X86/ and over a plant.
    for _mn, _ops, _want in (("vrndscalepd", "$0x48, {sae}, %zmm13, %zmm15", None),          # D596 models every scale
                             ("pcmpistri", "$0x1a, %xmm1, %xmm0", None),
                             ("pcmpistri", "$0xc, %xmm1, %xmm0", "pcmpstrRule"),      # aggregation 3: ranges
                             ("pcmpestri", "$0x41, (%rdi), %xmm0", "pcmpstrRule"),     # word format, index output 1
                             ("pcmpistrm", "$0x2, %xmm1, %xmm0", None),
                             ("pcmpistri", "%xmm1, %xmm0", "no imm8"),                 # unreadable: reported, never credited
                             ("vaddpd", "$0x48, %zmm1, %zmm0", None)):                 # no guard: never asked
        _g = halt_imm(_mn, _ops)
        arm((_g is None) if _want is None else (_g is not None and _want in _g),
            f"Row 268: halt_imm({_mn}, {_ops!r}) -> {_g}", "halt-imm:" + _mn + ":" + _ops)
        d337 += 1
    _hl = ["  2000:\tpcmpestri\t$0x41, %xmm1, %xmm0", "  2007:\tvrndscalepd\t$0x48, {sae}, %zmm13, %zmm15",
           "  200e:\tpcmpistri\t$0xc, %xmm1, %xmm0"]
    for _lbl, _sy in (("no symbol map", None), ("a symbol map", [(0x2000, 0x2020, "f")])):
        _hs = collections.Counter()
        _classify(_hl, _sy, None, None, _hs)
        _hk = {(m, w.split(" ")[0]) for (m, _b, w) in _hs}
        arm(sum(_hs.values()) == 2 and _hk == {("pcmpestri", "imm8"), ("pcmpistri", "imm8")},
            f"Row 268: _classify ({_lbl}) tallies exactly the 2 halting instances of 3: {dict(_hs)}", "halt-sink:" + _lbl)
        d337 += 1
    for _lbl, _hc, _want in (
            ("a guarded name in FEAT (outscope)", {("pcmpistri", AVX512_FEAT, "x"): 4}, 0),
            ("pcmpistri outside the set at SSE-legacy (credited silicon)", {("pcmpistri", "SSE-legacy (xmm)", "x"): 2}, 1),
            ("nothing", {}, 0)):
        _hx = check_halt_guard(collections.Counter(_hc), _M)
        arm(len(_hx) == _want, f"Row 268: check_halt_guard on {_lbl} -> {len(_hx)} credited key(s) (want {_want})",
            "halt-guard:" + _lbl[:40])
        d337 += 1
    _lt = [open(_f, encoding="utf-8").read() for _f in sorted(glob.glob(os.path.join(root, "X86", "**", "*.lean"),
                                                                       recursive=True))]
    _tf, _tu, _tn = halt_guard_tripwire(_lt)
    arm(_tf == {g[2] for g in HALT_GUARDS.values()} and not _tu and len(_lt) > 0,
        f"Row 268: the tripwire over {len(_lt)} X86/ file(s): {len(_tf)} guarded message(s) found, {len(_tu)} unguarded "
        f"imm8 halt(s), {_tn} occurrence(s) with no message read", "halt-tripwire")
    d337 += 1
    _pf, _pu, _pn = halt_guard_tripwire(_lt + ['  else s.halt (.unimplemented s!"vfoo imm8 {imm.toNat}: not modelled")'])
    arm(_pu == ["vfoo imm8 {imm.toNat}: not modelled"],
        f"Row 268: the tripwire over X86/ plus a planted imm8 halt names it as unguarded: {_pu}", "halt-tripwire-plant")
    d337 += 1
    # ⭐⭐ D405: an MMX twin of a processor-refereed row is class (a), and its XMM form stays (b). A synthetic model whose
    # MMX set also holds `pmullw` (a siliconTable mnemonic), because the shipped tree may not have the twin yet.
    # ⭐⭐ D409 (A): a mnemonic whose ONLY rows are MMX rows (no XMM row at all: paddusb) is a TWIN by name, so its bare name
    # never enters the differential set and its XMM form stays unmapped. A synthetic model, because the shipped tree may not
    # have such a row yet. RED FIRST, measured: before (A) the bare name was in the set, and `paddusb %xmm` read
    # ('paddusb', True, 'mapped'): COVERED.
    # ⚠️ D433 §10: a stack batch (D419) then gave paddusb an XMM siliconTable row, so the shipped model is no longer
    # MMX-only in it and this arm reddened unrun. The fixture stays paddusb and becomes synthetic in the silicon set too:
    # its XMM silicon row is REMOVED here, which is the condition the arm describes.
    _Mo = Model(_M.names | {"paddusb"}, _M.silicon - {"paddusb"}, _M.vex, _M.silicon256, _M.lockable,
                set(mmx_of(_M)) | {"paddusb"},
                mmx_silicon=getattr(_M, "mmx_silicon", ()),
                mmx_only={"paddusb"})
    _om, _ox = _decide("paddusb", "MMX (mm)", _Mo), _decide("paddusb", "SSE-legacy (xmm)", _Mo)
    # The XMM half's class stays "mapped" (a name the model has: `_decide`'s last line); the property is covered=False.
    arm(_om == ("mm:paddusb", True, "mapped") and _ox == ("paddusb", False, "mapped"),
        f"D409 (A): an MMX-ONLY mnemonic is a twin by name: paddusb at %mm -> {_om}, at %xmm -> {_ox} "
        f"(want mm:paddusb covered, and paddusb NOT covered)", "mmx-only-twin")
    d337 += 1
    # ⭐ D410: an OPERANDLESS processor-refereed MMX row (emms) is on the MMX line, so `emms` in the MMX bucket is filed (b),
    # silicon. A synthetic table, because the arm must not depend on the shipped one. RED FIRST, measured below.
    _t10 = ("| `paddw` | xmm,xmm · mm,mm — x |\n" + MMX_SILICON_SECTION + "\n\n| `pshufw` | mm,mm,i — y |\n"
            "| `emms` | none — z |\n\n## next\n")
    _ml = mmx_line(_t10)
    _Me = Model(_M.names | {"pshufw", "emms"}, _M.silicon, _M.vex, _M.silicon256, _M.lockable, set(mmx_of(_M)) | _ml,
                mmx_silicon={"pshufw", "emms"})
    _de = _decide("emms", "MMX (mm)", _Me)
    arm("emms" in _ml and "emms" not in mmx_rows(_t10) and "paddw" in _ml and _de == ("emms", False, "silicon"),
        f"D410: an operandless MMX row of the processor section is on the MMX line (mmx_line {sorted(_ml)}), and emms at %mm "
        f"-> {_de} (want ('emms', False, 'silicon'))", "mmx-operandless")
    d337 += 1
    _Mx = Model(_M.names, _M.silicon, _M.vex, _M.silicon256, _M.lockable, set(mmx_of(_M)) | {"pmullw"})
    _dm, _dx = _decide("pmullw", "MMX (mm)", _Mx), _decide("pmullw", "SSE-legacy (xmm)", _Mx)
    arm(_dm == ("mm:pmullw", True, "mapped") and _dx == ("pmullw", False, "silicon"),
        f"D405: an MMX twin of a silicon row is (a) as {_dm} while its XMM form stays (b) as {_dx}", "D405:twin")
    d337 += 1
    # ⭐⭐ D407: an MMX form refereed by a PROCESSOR (x86isa names no handler) is class (b) under its bare name, never a twin;
    # a D405 twin beside it in the same model stays (a). A synthetic model, because the shipped tree has no such row yet.
    _Ms = Model(_M.names | {"pmaxsw", "pshufw"}, _M.silicon | {"pmaxsw"}, _M.vex, _M.silicon256, _M.lockable,
                set(mmx_of(_M)) | {"pmullw", "pmaxsw", "pshufw"}, mmx_silicon={"pmaxsw", "pshufw"})
    _ds, _dt = _decide("pmaxsw", "MMX (mm)", _Ms), _decide("pmullw", "MMX (mm)", _Ms)
    _dp = _decide("pshufw", "MMX (mm)", _Ms)
    arm(_ds == ("pmaxsw", False, "silicon") and _dp == ("pshufw", False, "silicon")
        and _dt == ("mm:pmullw", True, "mapped") and "mm:pmaxsw" not in _Ms and "pshufw" not in _Ms,
        f"D407: processor-refereed MMX forms are (b) as {_ds} and {_dp} (pshufw has no XMM row), "
        f"while a D405 twin stays (a) as {_dt}", "D407:silicon-twin")
    d337 += 1
    # ⭐ D407 (paper's LOW 1 on #214): the SHIPPED no-pooling reference holds no processor-refereed MMX name and no D405 twin
    # of one; without this arm, dropping `- _ms` from `differential_reference` survived the selftest.
    _cov = open(os.path.join(root, "docs", "COVERAGE.md"), encoding="utf-8").read()
    _msr = mmx_silicon_rows(_cov)
    _ref = differential_reference(_M)
    # ⭐ D411: except a SPLIT member's bare name (read fresh), which the reference HOLDS, because it is the XMM row's.
    _rsp = mmx_split_rows(_cov) - silicon_mnemonics()
    arm(bool(_msr) and not ((_msr - _rsp) & set(_ref)) and _rsp <= set(_ref)
        and not ({mm_twin(m) for m in _msr} & set(_ref)),
        f"D407/D411: the no-pooling reference holds none of the {len(_msr - _rsp)} unsplit processor-refereed MMX names "
        f"({', '.join(sorted(_msr - _rsp))}) and no `mm:` name of any, and holds the split ({', '.join(sorted(_rsp)) or 'none'})"
        f" by its bare name", "D407:reference")
    d337 += 1
    # ⭐⭐ D416 — the MMX shifts by a register or m64 count are DIFFERENTIAL (x86isa dispatches them, D416 §6) and map by the rows'
    # SHAPES: a row listing both `mm,mm` and `mm,m` maps the `MMX_SHIFT_COUNT` bucket to its bare name; any other MMX row does not.
    # (1) the reader, on a synthetic table: both shapes read, one shape REFUSES, the immediate-only row is not read.
    _t16 = ("| `psrad` | mm,i · mm,mm · mm,m — x |\n| `psraw` | mm,i — y |\n| `psrad` | xmm,xmm · xmm,m · xmm,i — z |\n")
    _r16 = mmx_shift_count_rows(_t16)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            mmx_shift_count_rows("| `psrlq` | mm,i · mm,mm — half |\n")
        _h16 = "read"
    except SystemExit as _e:
        _h16 = f"rc {_e.code}"
    arm(_r16 == {"psrad"} and _h16 == "rc 2",
        f"D416: the count-shape reader reads {sorted(_r16)} (want ['psrad']: psraw is immediate-only, the XMM row is not MMX) and a "
        f"row with one count shape -> {_h16} (want rc 2)", "D416:reader")
    # (2) the mapping, on a synthetic model: psrad modelled at the count shapes maps at the bucket; psraw, an MMX row WITHOUT them,
    # does not. The mutant "map whenever m is an MMX row" reds the second half.
    _M16 = Model(_M.names, _M.silicon, _M.vex, _M.silicon256, _M.lockable, set(mmx_of(_M)) | {"psrad", "psraw"},
                 mmx_silicon=getattr(_M, "mmx_silicon", ()), mmx_only=getattr(_M, "mmx_only", ()),
                 mmx_split=getattr(_M, "mmx_split", ()), mmx_shift_count={"psrad"})
    _c16, _w16 = _decide("psrad", MMX_SHIFT_COUNT, _M16), _decide("psraw", MMX_SHIFT_COUNT, _M16)
    _i16 = _decide("psraw", "MMX (mm)", _M16)
    arm(_c16[:2] == ("psrad", True) and not _w16[1] and _w16[0] is None and _i16[:2] == ("psraw", True),
        f"D416: at the count-form bucket psrad (both count shapes) -> {_c16}, psraw (immediate only) -> {_w16}; psraw by "
        f"immediate stays {_i16}", "D416:map")
    d337 += 2
    # (3) the SHIPPED tree: every MMX shift row is modelled at both count shapes, the model carries them, and the no-pooling
    # referee reads the same set FRESH (a referee without it reads every credited count-form shift as pooled).
    _cov16 = open(os.path.join(root, "docs", "COVERAGE.md"), encoding="utf-8").read()
    _s16 = mmx_shift_count_rows(_cov16)
    _ref16 = differential_reference(_M)
    _eight = {"psllw", "pslld", "psllq", "psrlw", "psrld", "psrlq", "psraw", "psrad"}
    arm(_s16 == _eight and getattr(_M, "mmx_shift_count", None) == _s16 and getattr(_ref16, "mmx_shift_count", None) == _s16,
        f"D416: the shipped MMX shift rows at both count shapes {sorted(_s16)}; the model carries {len(getattr(_M, 'mmx_shift_count', ()))}, "
        f"the referee {len(getattr(_ref16, 'mmx_shift_count', ()))} (want the eight, in both)", "D416:shipped")
    # (4) the FIGURE, in report()'s own counts (D405 §4: an arm on the function missed the figure): 3 count-form and 2 immediate
    # psrad land covered 5, silicon 0; the referee agrees (no pooling). Without the count set the 3 are not covered.
    _fx16 = collections.Counter({("psrad", "vector", "AA", MMX_SHIFT_COUNT): 3, ("psrad", "vector", "AA", "MMX (mm)"): 2})
    _M0 = Model(_M.names, _M.silicon, _M.vex, _M.silicon256, _M.lockable, set(mmx_of(_M)),
                mmx_silicon=getattr(_M, "mmx_silicon", ()), mmx_only=getattr(_M, "mmx_only", ()),
                mmx_split=getattr(_M, "mmx_split", ()))
    with contextlib.redirect_stdout(io.StringIO()):
        _h16r = report("fixture16", _fx16, _M, io.StringIO(), {}, 1, 1)
        _z16r = report("fixture16", _fx16, _M0, io.StringIO(), {}, 1, 1)
    _why16 = check_no_pooling(_fx16, _ref16, _h16r)
    arm(_why16 is None and _h16r["covered"] == 5 and _h16r["silicon"] == 0 and _z16r["covered"] == 2,
        f"D416: report() covers {_h16r['covered']} of 5 psrad (3 by count, 2 by immediate; want 5), silicon {_h16r['silicon']}, "
        f"no-pooling {_why16}; without the count set {_z16r['covered']} (want 2)", "D416:figure")
    d337 += 2
    # ⭐ STATUS 7c — the operand-shape split, derived from synthetic objdump lines by the one loop and the one rule:
    # two silicon-VEX ymm forms (one register, one memory), three differential `mov`s (register, base+disp, and a
    # `%fs:` address with no parenthesis), and a `lea` (an addressing mode that reads no memory: SHAPE m, by design)
    _lines = ["  1000:\tvpmaddwd\t%ymm1, %ymm2, %ymm0", "  1004:\tvpmaddwd\t0x20(%rbx), %ymm2, %ymm0",
              "  1009:\tmovl\t%ecx, %eax", "  100b:\tmovl\t0x8(%rbx), %eax", "  100e:\tmovq\t%fs:0x28, %rax",
              "  1017:\tleaq\t0x10(%rip), %rax"]
    _mem = collections.Counter()
    _cnt = _classify(_lines, None, None, _mem)
    _cm, _sm, _vm = shape_split(_mem, _M)
    _rep = report("fixture", _cnt, _M, io.StringIO(), {}, 1, 1, _mem)
    arm(all(_mem[k] <= _cnt[k] for k in _mem) and set(_mem) <= set(_cnt),
        "7c: the memory-form tally is a SUB-counter of the main one, key by key", "7c:sub")
    arm(_sm == 1 and _rep["silicon"] == 2 and _rep["silicon_mem"] == 1,
        f"7c: silicon vpmaddwd at ymm credited 2, of which memory-form 1 (got {_rep['silicon']} / {_sm})", "7c:silicon")
    arm(_rep["covered_mem"] == _cm and _cm == 3,
        f"7c: differential memory-form = 3 (0x8(%rbx), %fs:0x28, lea's 0x10(%rip)); got {_cm}", "7c:diff")
    arm(is_mem_form("%fs:0x28, %rax") and not is_mem_form("%ecx, %eax") and is_mem_form("0x10(%rip), %rax"),
        "7c: is_mem_form reads a segment address and a base/disp as memory-form, two registers as not", "7c:rule")
    # ⭐ D435: LLVM objdump ANNOTATES an FMA line (`# xmm1 = (xmm1 * xmm3) + xmm2`), and the annotation's parenthesis is not
    # an addressing mode. Reading the operands WITH it filed every FMA register form as a memory form (glibc 1,501 of
    # 1,501, where its operands give 850), found when D435's silicon_mem read +2,753 against a predicted +921.
    arm(not is_mem_form("%xmm3, %xmm2, %xmm1 # xmm1 = (xmm1 * xmm3) + xmm2")
        and is_mem_form("0x4f4b0(%rip), %xmm2, %xmm1 # xmm1 = (xmm1 * mem) + xmm2"),
        "D435: an FMA register form's annotation `# … = (… * …) + …` is not memory-form; its memory form still is",
        "D435:annot")
    # red arm: a rule that never sees memory-form must change the reading, or the arms above prove nothing
    _orig = is_mem_form
    try:
        globals()["is_mem_form"] = lambda ops: False
        _mem2 = collections.Counter()
        _classify(_lines, None, None, _mem2)
        arm(shape_split(_mem2, _M) != (_cm, _sm, _vm),
            "7c red arm: a blind is_mem_form changes the split (the arms above can fail)", "7c:red")
    finally:
        globals()["is_mem_form"] = _orig
    d337 += 5          # the five 7c arms above
    # ⭐ D352 (STATUS 7d) — the MODELLED part, from synthetic lines for BOTH sides through the one `_classify`.
    # The model "executes" a register vpmaddwd at ymm, `movl 0x8(%rbx)` and `leaq 0x10(%rip)`: so of the fixture's
    # differential memory-form demand (3: base+disp, %fs:, rip-relative lea) it models 2 — the `%fs:` one is in
    # ANOTHER BUCKET (segment base), and the same mnemonic in another bucket must not count — and of the silicon
    # memory-form demand (1) it models 0, because it has vpmaddwd's REGISTER form only.
    _mlines = ["  2000:\tvpmaddwd\t%ymm1, %ymm2, %ymm0", "  2004:\tmovl\t0x8(%rbx), %eax",
               "  2007:\tleaq\t0x10(%rip), %rax"]
    _freg, _fmem = forms_from_lines(_mlines, _M)
    _x = modelled_mem(_mem, _M, _fmem)
    arm(_x == (2, 0, 0), f"7d: modelled memory-form (diff, silicon, vex) = (2, 0, 0); got {_x}", "7d:modelled")
    arm(any(r == "vpmaddwd" for r, _e in _freg) and not any(r == "vpmaddwd" for r, _e in _fmem),
        "7d: a register-only form is in the register set and NOT the memory set", "7d:sides")
    _buf = io.StringIO()
    _rep2 = report("fixture", _cnt, _M, _buf, {}, 1, 1, _mem, _fmem)
    arm(_rep2["covered_mem_modelled"] == 2 and _rep2["silicon_mem_modelled"] == 0
        and "of which the model executes a memory form for 2)" in _buf.getvalue()
        and _rep["covered_mem_modelled"] is None,
        "7d: report prints the modelled part when forms are given, and None (7c's text) when not", "7d:report")
    # red arms, both directions: no forms models nothing; every demand form modelled equals the memory-form figure
    _all = {(_decide(m, e, _M)[0], e) for (m, _k, _o, e) in _mem}
    arm(modelled_mem(_mem, _M, set()) == (0, 0, 0) and modelled_mem(_mem, _M, _all) == (_cm, _sm, _vm),
        "7d red arms: an empty model reads 0; a model with every demanded form reads the 7c memory-form figure", "7d:red")
    # the staleness half: the stamp hashes the model side's INPUTS, and a planted vector must move it
    import tempfile
    with tempfile.TemporaryDirectory(prefix="x86lean-census-stale-") as _td:
        os.makedirs(os.path.join(_td, "Tests")); os.makedirs(os.path.join(_td, "hwprobe"))
        _vf = os.path.join(_td, "Tests", "Vectors.lean")
        open(_vf, "w", encoding="utf-8").write('[ { id := "a", mnemonic := "mov", asm := "movl %ecx, %eax", bytes := "89c8" }\n')
        open(os.path.join(_td, "hwprobe", "x_ops.S"), "w", encoding="utf-8").write(
            "FN(x)\n  PRE\nAT(x_at)\n  vpxor (%rbx), %xmm1, %xmm3\n  POST\nSYM(p):\n  LOAD\n  mulsd %xmm1, %xmm0 /* f2 */\n")
        _d1 = forms_digest(_td)
        _vi, _pi = forms_inputs(_td)
        open(_vf, "a", encoding="utf-8").write(', { id := "b", mnemonic := "mov", asm := "movl 0x8(%rbx), %eax", bytes := "8b4308" }\n')
        _d2 = forms_digest(_td)
    arm(_d1[:2] == (1, 2) and _d2[:2] == (2, 2) and _d1[2] != _d2[2]
        and [l for _f, l in _pi] == ["vpxor (%rbx), %xmm1, %xmm3", "mulsd %xmm1, %xmm0"],
        f"7d: the forms stamp reads both probe conventions (AT, LOAD) and moves on a planted vector ({_d1} -> {_d2})",
        "7d:stamp")
    arm({"rep", "addr32", "lock"} <= FORMS_PREFIX_SPELLINGS and "mov" not in FORMS_PREFIX_SPELLINGS,
        "7d: the prefix exemption names prefixes only", "7d:prefix")
    d337 += 6          # the six 7d arms above
    # ⭐ D360: the third idiom (`OP(name, form)` inline) and `LOAD4`, and a file in an UNKNOWN idiom is REFUSED by
    # name — never read as a file with no forms.  The red arm is the shape that hid shuf_ops.S's 41 forms.
    with tempfile.TemporaryDirectory(prefix="x86lean-census-idiom-") as _td:
        os.makedirs(os.path.join(_td, "Tests")); os.makedirs(os.path.join(_td, "hwprobe"))
        open(os.path.join(_td, "Tests", "Vectors.lean"), "w", encoding="utf-8").write(
            '[ { id := "a", mnemonic := "mov", asm := "movl %ecx, %eax", bytes := "89c8" }\n')
        open(os.path.join(_td, "hwprobe", "o_ops.S"), "w", encoding="utf-8").write(
            "#define OP(name, ...) FN(name) PRE; FN(name##_at) __VA_ARGS__; POST\n"
            "OP(s_a, pshufb (%rbx), %xmm0)\nOP(s_b, palignr $5, (%rbx), %xmm0)   /* rm */\n"
            "SYM(p):\n  LOAD4\n  mulps %xmm1, %xmm0 /* 0f 59 c1 */\n  RET128\n")
        _pi3 = [l for _f, l in forms_inputs(_td)[1]]
        _u0 = forms_unread(_td)
        open(os.path.join(_td, "hwprobe", "z_ops.S"), "w", encoding="utf-8").write(
            "TEST(s_c)\n  pshufb %xmm1, %xmm0\n  DONE\n")
        _u1 = forms_unread(_td)
        with contextlib.redirect_stdout(io.StringIO()):
            _mf = model_forms(_td, _M, _td)
    arm(_pi3 == ["pshufb (%rbx), %xmm0", "palignr $5, (%rbx), %xmm0", "mulps %xmm1, %xmm0"] and _u0 == [],
        f"D360: OP(name, form) inline and LOAD4 are read, the macro's own ')' and a comment stripped ({_pi3})", "D360:idiom")
    arm(_u1 == ["z_ops.S"] and _mf[0] is None and "z_ops.S" in _mf[2],
        f"D360 red arm: a probe file in an unknown idiom is REFUSED by name ({_u1}), never counted as having no forms",
        "D360:unread")
    arm(forms_unread(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) == [],
        "D360: every hwprobe/*_ops.S in this tree yields at least one form", "D360:tree")
    d337 += 3
    # ⭐ D581: a `UDAT` label's bytes are no form; the same bytes under `AT` are refused, so the exclusion is the label's alone.
    with tempfile.TemporaryDirectory(prefix="x86lean-census-udat-") as _td:
        os.makedirs(os.path.join(_td, "Tests")); os.makedirs(os.path.join(_td, "hwprobe"))
        open(os.path.join(_td, "Tests", "Vectors.lean"), "w", encoding="utf-8").write(
            '[ { id := "a", mnemonic := "mov", asm := "movl %ecx, %eax", bytes := "89c8" }\n')
        _uf = os.path.join(_td, "hwprobe", "u_ops.S")
        _ub = "AT(a_at)\n  vpaddd %zmm1, %zmm2, %zmm3\nLBL(b_at)\n  .byte 0x62, 0xe2, 0x7d, 0xca, 0x90, 0x0c, 0x0b  /* z */\n"
        open(_uf, "w", encoding="utf-8").write(_ub.replace("LBL", "UDAT"))
        _pu = [l for _f, l in forms_inputs(_td)[1]]
        _mu = model_forms(_td, _M, _td)
        open(_uf, "w", encoding="utf-8").write(_ub.replace("LBL", "AT"))
        _ma = model_forms(_td, _M, _td)
    arm(_pu == ["vpaddd %zmm1, %zmm2, %zmm3"] and _mu[0] is not None and _ma[0] is None and "one instruction per form" in _ma[2],
        f"D581: a UDAT label yields no form ({_pu}); the same undecodable bytes under AT are REFUSED", "D581:udat")
    d337 += 1
    # ⛔⛔ THE NO-POOLING ARM, with its plants.  One fixture: 50 differential, 30 +
    # 5 silicon-refereed, 4 out of scope, 2 unmapped.
    fx = collections.Counter({("paddd",   "vector", "CC", "SSE-legacy (xmm)"): 50,
                              ("pmaddwd", "vector", "AA", "SSE-legacy (xmm)"): 30,
                              ("andnl",   "plain",  "CC", "BMI1"):             5,
                              ("paddq",   "vector", "AA", "MMX (mm)"):         4,
                              ("dpps",    "vector", "AA", "SSE-legacy (xmm)"): 2,  # D433 §10: was phaddw (D379: was pmulld)
                              # ⭐ D405: a shipped MMX twin, (a) in report()'s OWN figures, not only in `_decide`'s
                              ("pmaddwd", "vector", "AA", "MMX (mm)"):         7})
    ref = differential_reference(_M)
    with contextlib.redirect_stdout(io.StringIO()):
        honest = report("fixture", fx, _M, io.StringIO(), {}, 1, 1)
        # PLANT 1: a classifier that POOLS — a model whose covered set includes
        # the silicon rows (the census as it stood from D335 to D337)
        pooled = report("fixture", fx, Model(_M.names, ()), io.StringIO(), {}, 1, 1)
    why_h = check_no_pooling(fx, ref, honest)
    arm(why_h is None and honest["covered"] == 57 and honest["silicon"] == 35
        and honest["total"] == 98 and sum(honest["miss_all"].values()) == 41,
        f"honest: covered 57 (the 7 MMX twins in it), silicon 35 beside it, not-covered 41 of 98 — "
        f"no-pooling passes ({why_h}; got covered {honest['covered']}, silicon {honest['silicon']})",
        "honest")
    why_p = check_no_pooling(fx, ref, pooled)
    arm(why_p is not None and pooled["covered"] == 85,
        f"PLANT pooling classifier (covered {pooled['covered']}) is REFUSED: {why_p}", "plant-pool")
    # the two keyings of the residue agree (p2_roster joins them on a shared denominator)
    _strip = collections.Counter()
    for _k, _v in honest["miss_all"].items():
        _strip[re.sub(r" \((vector|segment|lock) operand\)$", "", _k)] += _v
    _byx = {_k: sum(_v.values()) for _k, _v in honest["miss_by_ext"].items()}
    arm(dict(_strip) == _byx and _byx.get("andn") == 5,
        f"miss_all and miss_by_ext key the residue alike (andnl -> andn): {_byx}", "keying")
    d337 += 1
    # PLANT 2: the honest classification, with (b) SUMMED into the headline
    summed = dict(honest, covered=honest["covered"] + honest["silicon"])
    why_s = check_no_pooling(fx, ref, summed)
    arm(why_s is not None, f"PLANT (a)+(b) summed into one figure is REFUSED: {why_s}", "plant-sum")
    # PLANT 3: a reference that is the pooled model's own set must NOT be what
    # `differential_reference` returns — it reads siliconTable from the tree
    arm(not (differential_reference(Model(_M.names, ())) & _sil),
        "the reference reads siliconTable from the tree, never the model under test", "plant-ref")
    # and the stamp sees a mnemonic move between (a) and (b) with the set unchanged
    _sa, _sb = model_stamp(_M), model_stamp(Model(_M.names, ()))
    arm(_sa[0] == _sb[0] and _sa[1] != _sb[1],
        "the stamp's model half moves when the silicon split moves and the implemented set does not",
        "stamp-split")
    d337 += 5
    # ⭐ THE STAMP'S SECOND HALF MOVES WHEN THE MAPPING DOES AND THE MODEL DOES NOT
    _n0, _h0, _r0 = model_stamp(_M)
    _saved = EXT_SCOPE["MMX (mm)"]
    # ⭐ D402: the mutation is the OPPOSITE of the shipped value. It read `= True` until MMX went in scope, and then
    # it mutated nothing: an arm whose fixture had become the default.
    EXT_SCOPE["MMX (mm)"] = not _saved
    _n1, _h1, _r1 = model_stamp(_M)
    EXT_SCOPE["MMX (mm)"] = _saved
    _n2, _h2, _r2 = model_stamp(_M)
    ok = (_h0 == _h1) and (_r0 != _r1) and (_r0 == _r2)
    print(("  ✔ " if ok else "  ⛔ ") +
          "the stamp's `rules` half moves when the MAPPING moves and the model "
          "does not — the exact blindness D98 was" +
          ("" if ok else f"   model {_h0}/{_h1}  rules {_r0}/{_r1}/{_r2}"))
    bad += [] if ok else ["stamp-rules-half"]
    # ⛔ D344: the `rules` half must see a rule that moves a VEX-table mnemonic. Its domain once held none, so the
    # VEX.256 rule left the stamp byte-identical. The arm asks the precondition directly (every VEX-table mnemonic is
    # in the domain); `census_redprobe.py` drives the mutation that removes them and sees this arm fail.
    ok = bool(vex_of(_M)) and vex_of(_M) <= _rule_domain(_M)
    print(("  ✔ " if ok else "  ⛔ ") + "every VEX-table mnemonic is in the stamp's rule domain (D344)")
    bad += [] if ok else ["stamp-vex-domain"]
    # ⭐ Z2-4a (D573 §10): the same precondition for the `kcmpTable` rows (most are in no other table), and the bucket
    # probes must REACH the result and the masked buckets: until D573 no probe ended in `%k` or carried `{%k1}`, so a
    # change to either predicate left `rules=` unmoved. Both asked directly; `census_redprobe.py` drives each removal.
    ok = len(kcmp_of(_M)) == 147 and kcmp_of(_M) <= _rule_domain(_M)
    print(("  ✔ " if ok else "  ⛔ ") + "every kcmpTable, kfcmpTable and kbitTable row is in the stamp's rule domain (D573, D585, D588)")
    bad += [] if ok else ["stamp-kcmp-domain"]
    _reach = {isa_bucket(m, o) for m in sorted(_rule_domain(_M)) for o in _BUCKET_PROBE_OPS}
    _wantb = {AVX512_KRES, AVX512_KRESB, AVX512_MASK, AVX512_MSTORE, *AVX512_MODK}
    ok = _wantb <= _reach
    print(("  ✔ " if ok else "  ⛔ ") + "the stamp's bucket probes reach the two result, the two masked and the three masked-modifier buckets (D573, D579, D589, D592)"
          + ("" if ok else f"   missing {sorted(_wantb - _reach)}"))
    bad += [] if ok else ["stamp-kres-probe"]
    # ⭐ Z2-5a (D574 §8): the same two preconditions for the `kselTable` rows (in no other table) and the mask-into-a-vector
    # bucket (no probe began with a k register before D574), each asked directly (z66's lesson: a stamp-only catch is BLIND).
    ok = len(ksel_of(_M)) == 16 and ksel_of(_M) <= _rule_domain(_M)
    print(("  ✔ " if ok else "  ⛔ ") + "every kselTable row is in the stamp's rule domain (D574)")
    bad += [] if ok else ["stamp-ksel-domain"]
    ok = AVX512_KSRC in _reach
    print(("  ✔ " if ok else "  ⛔ ") + "the stamp's bucket probes reach the mask-into-a-vector bucket (D574)")
    bad += [] if ok else ["stamp-ksrc-probe"]
    # ⭐ Row 280 (D575): the general form of the three arms above. Every population the `Model` carries (`credit_sets`, by
    # introspection) is in the stamp's rule domain, so a credit table added as a new attribute is seen without a line of its
    # own. Until D575 the 34 `kmovTable` rows were in no other table and no line added them: dropping one moved no stamp.
    _cs = credit_sets(_M)
    _out = {k: sorted(v - _rule_domain(_M)) for k, v in _cs.items() if v - _rule_domain(_M)}
    ok = bool(_cs) and {"kmov", "kcmp", "ksel", "vsib"} <= set(_cs) and not _out
    print(("  ✔ " if ok else "  ⛔ ") + f"every population the Model carries ({len(_cs)} sets) is in the stamp's rule domain "
          "(D575)" + ("" if ok else "   outside it: " + "; ".join(f"{k} {len(v)}: {' '.join(v[:6])}…" for k, v in _out.items())))
    bad += [] if ok else ["stamp-credit-domain"]

    # ── the LINE-LEVEL rules, each driven on the shape that moved the number ──
    def L(*rows):
        return [f"  ffffffff81000{i:03x}:      \t{r}" for i, r in enumerate(rows)]
    line_arms = [
        ("a run of int3 is PADDING, not code",
         L("int3", "int3", "int3", "movq %rax, %rbx"),
         {("int3", "padding"): 3, ("movq", "plain"): 1}),
        ("a LONE int3 is a real breakpoint and is counted",
         L("movq %rax, %rbx", "int3", "movq %rax, %rbx"),
         {("int3", "plain"): 1, ("movq", "plain"): 2}),
        ("a lock line marks the NEXT instruction and is not itself counted",
         L("lock", "incl 0x34(%rcx)"),
         {("incl", "lock"): 1}),
        ("%gs: is a real override",
         L("movq %gs:0x28, %rax"), {("movq", "segment"): 1}),
        ("%cs: on a multi-byte nop is NOT",
         L("nopw %cs:0x0(%rax,%rax,1)"), {("nopw", "plain"): 1}),
        ("%es: on a string op is NOT",
         L("rep stos %al, %es:(%rdi)"), {("rep", "plain"): 1}),
        ("a vector register is out of scope",
         L("movq %xmm0, %rax"), {("movq", "vector"): 1}),
    ]
    for name, lines, want in line_arms:
        got = dict(classify_lines(lines))
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + name +
              ("" if ok else f"\n      got {got}\n      want {want}"))
        if not ok:
            bad.append(name)

    # ══ THE ASSEMBLY COLUMN CLASS, every rule driven in BOTH directions ══
    # ⛔ THE ARM THAT WOULD HAVE CAUGHT THE MMX OVER-CLAIM.  Before `%mm[0-7]`
    # entered VECTOR_RE this line classified as `plain` and `movq` -> `mov`
    # counted as COVERED.
    mmx_arms = [
        ("an MMX register is out of scope, like any other vector register",
         L("movq %mm0, %mm3"), {("movq", "vector"): 1}),
        ("...and a GPR `movq` beside it is still plain",
         L("movq %rax, %rbx"), {("movq", "plain"): 1}),
    ]
    for name, lines, want in mmx_arms:
        got = dict(classify_lines(lines))
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + name +
              ("" if ok else f"\n      got {got}\n      want {want}"))
        if not ok:
            bad.append(name)

    name_arms = [
        ("dav1d_ipred_dc_8bpc_avx2", "A"), ("dav1d_inv_txfm_add_16x4_avx512icl", "A"),
        ("ff_h264_idct_add_8_ssse3", "A"), ("x264_pixel_sad_16x16_mmxext", "A"),
        ("__memcpy_avx_unaligned_erms", "A"), ("vpx_sad16x16_sse2", "A"),
        # ...and the C side, including a name that merely CONTAINS a token
        ("cdef_find_dir_c", "C"), ("generate_grain_y_c", "C"),
        ("blessed_helper", "C"), ("assert_failed", "C"), ("process_stream", "C"),
    ]
    for nm, want in name_arms:
        got = name_route(nm)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"name route {nm:36s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("name:" + nm)

    packed_arms = [
        # ⛔ scalar floating point in a vector register is NOT packed SIMD, and
        # calling it packed would make every math-heavy C function read as asm.
        (("addsd", "%xmm1, %xmm0"), False), (("mulss", "%xmm1, %xmm0"), False),
        (("cvtsi2sd", "%rax, %xmm0"), False), (("movsd", "%xmm1, %xmm0"), False),
        (("movq", "%xmm0, %rax"), False), (("movd", "%eax, %xmm0"), False),
        (("movq", "%rax, %rbx"), False),
        # ...and the packed forms, at each width
        (("paddw", "%xmm1, %xmm0"), True), (("pshufb", "%xmm1, %xmm0"), True),
        (("vpaddd", "%ymm2, %ymm1, %ymm0"), True),
        (("vpmulhrsw", "%zmm2, %zmm1, %zmm0"), True),
        (("movq", "%mm0, %mm3"), True), (("movaps", "%xmm1, %xmm0"), True),
        # ⭐ D260: every SUFFIXED scalar conversion is scalar too — `(ss|sd)$` saw
        # only the bare `cvtsi2sd`, which is the one spelling the arm above tests
        (("cvtsi2sdl", "(%rbx), %xmm0"), False), (("cvtsi2ssq", "0x8(%rsp), %xmm1"), False),
        (("cvttsd2si", "%xmm0, %eax"), False), (("cvttss2si", "%xmm1, %rax"), False),
        (("cvtsd2si", "%xmm0, %eax"), False), (("cvtss2si", "%xmm0, %rax"), False),
        (("vcvttsd2si", "%xmm0, %eax"), False),
        (("vcvtsi2sdl", "(%rbx), %xmm1, %xmm0"), False),
        # ...and a PACKED conversion is still packed: the rule is by meaning
        (("cvtdq2ps", "%xmm1, %xmm0"), True), (("cvttps2dq", "%xmm1, %xmm0"), True),
        (("cvtpi2ps", "%mm0, %xmm0"), True), (("vcvtps2pd", "%xmm1, %ymm0"), True),
    ]
    for (mn, ops), want in packed_arms:
        got = is_packed(mn, ops)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"packed? {mn:10s} {ops:24s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("packed:" + mn + ops)

    body_arms = [((4, 4), "C"), ((7, 7), "C"), ((8, 8), "A"),
                 ((100, 60), "A"), ((100, 50), "A"), ((100, 49), "C"),
                 ((100, 0), "C")]
    for (n_i, n_p), want in body_arms:
        got = body_route(n_i, n_p)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") +
              f"body route {n_p}/{n_i} packed -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append(f"body:{n_p}/{n_i}")

    ext_arms = [
        (("vpaddd", "%zmm2, %zmm1, %zmm0"), AVX512_REG),
        (("vpcmpeqb", "%zmm1, %zmm0, %k1"), AVX512_KRES),  # ⭐ Z2-4a (D573 §10): read FEAT until D573
        # ⭐ Z4-B (D556 §6): an unmasked broadcast is its own bucket; a masked one, a rounding one and a broadcast compare
        # into a mask register stay in FEAT; a plain 512-bit form stays in the register file.
        (("vpaddd", "(%rbx){1to16},%zmm17,%zmm18"), AVX512_BCST),
        (("vpdpwssd", "0x40(%rax){1to16},%zmm1,%zmm2"), AVX512_BCST),
        (("vpaddd", "(%rbx){1to16},%zmm17,%zmm18{%k1}"), AVX512_BCSTK),  # ⭐ Z2-12 (D589): these five read FEAT until then
        (("vpaddd", "(%rbx){1to16},%zmm17,%zmm18{%k1}{z}"), AVX512_BCSTK),
        (("vpcmpeqd", "(%rbx){1to16},%zmm1,%k1"), AVX512_KRESB),  # ⭐ Z2-13 (D592): read FEAT until then, as the write-masked one below did
        (("vptestmd", "(%rbx){1to8}, %ymm18, %k1 # {%k2}"), AVX512_KRESB),
        (("vcmpltpd", "(%rbx){1to8}, %zmm18, %k1"), AVX512_KRESB),
        (("vpaddd", "(%rbx){1to16}, %zmm1, %zmm2 # %k1"), AVX512_FEAT),
        (("vpcmpeqd", "(%rbx), %zmm1, %k1 # {1to16}"), AVX512_KRES),
        # ⭐ Z4-R (D557 §7): an unmasked embedded rounding is its own bucket (this arm read FEAT at D556); a masked rounding
        # stays in FEAT. Z2-8 (D584): so is `{sae}` alone (the vminpd arm read FEAT until then), and a masked one stays.
        (("vaddpd", "{rn-sae},%zmm2,%zmm1,%zmm0"), AVX512_RND),
        (("vfmadd213pd", "{rz-sae},%zmm5,%zmm8,%zmm8"), AVX512_RND),
        (("vmulpd", "{rn-sae},%zmm8,%zmm12,%zmm6{%k2}"), AVX512_RNDK),
        (("vminpd", "{sae},%zmm8,%zmm9,%zmm3"), AVX512_SAE),
        (("vgetexppd", "{sae}, %zmm8, %zmm4"), AVX512_SAE),
        (("vgetexppd", "{sae}, %zmm8, %zmm4 {%k1}"), AVX512_SAEK),
        # ⭐ Z2-1 (D567 §7): an opmask register instruction is its own bucket, whatever its other operand (a GPR, memory or
        # another k); a vector instruction that writes or reads a mask stays in FEAT (the test reads the MNEMONIC).
        (("kmovw", "%k1,%eax"), AVX512_KREG),
        (("kmovw", "(%rbx),%k1"), AVX512_KREG),
        (("kmovq", "%k7,%k0"), AVX512_KREG),
        (("kandw", "%k2,%k1,%k3"), AVX512_KREG),
        (("vpcmpeqd", "%zmm1,%zmm0,%k1"), AVX512_KRES),  # ⭐ Z2-4a (D573 §10): read FEAT until D573
        # ⭐ Z2-3a (D571 §10): a masked form with a vector-register destination is its own bucket (this arm read FEAT
        # until D571), merge or zero, with a memory source, and in objdump's spaced spelling; its comment may repeat the
        # mask. A masked STORE is its own bucket since D579 (below); a masked broadcast, rounding or `{sae}`, a compare
        # into a mask under a write mask, `vpmovm2*`, and a `{%k1}` only in the comment stay where they were.
        (("vmovdqa32", "%zmm1,%zmm2{%k1}"), AVX512_MASK),
        (("vpaddb", "%ymm16, %ymm30, %ymm16 {%k5}"), AVX512_MASK),
        (("vpabsb", "%zmm6, %zmm0 {%k1} {z}"), AVX512_MASK),
        (("vpaddw", "%xmm1, %xmm2, %xmm3 {%k7}"), AVX512_MASK),
        (("vorpd", "0xa3295(%rip), %zmm0, %zmm0 {%k3} # 0xb6740"), AVX512_MASK),
        (("vmovdqu32", "(%rdx,%r8), %zmm16 {%k1} {z}"), AVX512_MASK),
        (("vpternlogd", "$0x1, %ymm2, %ymm3, %ymm4 {%k1} {z} # ymm4 {%k1} {z} = ~(ymm4 | ymm3 | ymm2)"), AVX512_MASK),
        # ⭐ Z2-3b (D579 §6): a masked form with a memory destination: both read FEAT until D579, the second with an index
        # inside the parentheses; a scaled index, a scatter's vector index and a comment after the mask. Synthetic, so each
        # clause of the predicate is read (the SDM has no such form): a store with a broadcast or a `{sae}` token.
        (("vmovdqu8", "%ymm16, (%rax) {%k1}"), AVX512_MSTORE),
        (("vmovdqu8", "%xmm16, (%rdi,%rcx) {%k2}"), AVX512_MSTORE),
        (("vmovaps", "%zmm17, 0x40(%rdi,%rdx,4) {%k2}"), AVX512_MSTORE),
        (("vpscatterdd", "%ymm16, (%rdi,%ymm21) {%k2}"), AVX512_MSTORE),
        (("vmovdqu8", "%zmm8, 0x10(%rip) {%k4} # 0xb6740 <t>"), AVX512_MSTORE),
        (("vmovdqu8", "%zmm8, (%rax){1to16} {%k4}"), AVX512_FEAT),
        (("vmovdqu8", "{sae}, %zmm8, (%rax) {%k4}"), AVX512_FEAT),
        (("vmovdqu8", "%zmm8, (%rax) # {%k4}"), AVX512_FEAT),
        (("vmovdqu8", "%zmm8, (%rax)"), AVX512_REG),
        (("vmaxpd", "{sae}, %zmm1, %zmm2, %zmm3 {%k1}"), AVX512_SAEK),
        # ⭐ Z2-12 (D589): a write-masked broadcast COMPARE is no masked modifier (its destination is a mask), and a modifier whose `{%k1}` is
        # in the comment only stays in FEAT.
        (("vpcmpnleud", "(%rax){1to16}, %zmm1, %k1 {%k2}"), AVX512_KRESB),
        (("vpaddd", "(%rax){1to16}, %zmm1, %zmm2 # {%k1}"), AVX512_FEAT),
        (("vaddpd", "{rn-sae}, %zmm1, %zmm2, %zmm3 {%k1} # 0x40"), AVX512_RNDK),
        (("vpcmpnequb", "(%rdi), %ymm18, %k1 {%k2}"), AVX512_KRES),  # ⭐ Z2-4a (D573 §10): read FEAT until D573
        # ⭐ Z2-4a (D573 §10): a result into a mask is its own bucket, a test, a sign extraction, an FP compare and a
        # `vpshufbitqmb` among them, a k destination under a write mask and one followed by a comment; a broadcast
        # compare, a k mnemonic and `vpmovm2d` (a k SOURCE) stay, and a `%k1` only in the comment stays in FEAT.
        (("vptestnmb", "%ymm1, %ymm1, %k0"), AVX512_KRES),
        (("vpmovb2m", "%zmm0, %k1"), AVX512_KRES),
        (("vcmpps", "$0x4, %zmm1, %zmm2, %k1"), AVX512_KRES),
        (("vpshufbitqmb", "%zmm1, %zmm2, %k3"), AVX512_KRES),
        (("vpcmpeqd", "%zmm1, %zmm2, %k1 {%k4} # comment"), AVX512_KRES),
        (("vpcmpd", "$0x1, 0x10(%rax){1to16}, %zmm1, %k2"), AVX512_KRESB),
        # ⭐ Z2-9 (D585): a `{sae}` compare joins its plain form (it read FEAT until then); a write-masked FP compare, plain or
        # `{sae}`, and a broadcast one stay in FEAT, which nothing credits; an integer compare under a write mask does not move.
        (("vcmppd", "$0x0, {sae}, %zmm1, %zmm2, %k1"), AVX512_KRES),
        (("vcmpnlt_uqpd", "{sae}, %zmm17, %zmm0, %k0"), AVX512_KRES),
        (("vcmpnlt_uqpd", "0x1c0(%rip), %zmm8, %k1 # 0x40 {%k1}"), AVX512_KRES),
        (("vcmplt_oqps", "%zmm1, %zmm2, %k1 {%k2}"), AVX512_FEAT),
        (("vcmplt_oqps", "{sae}, %zmm1, %zmm2, %k1 {%k2}"), AVX512_FEAT),
        (("vcmplt_oqps", "(%rax){1to16}, %zmm2, %k1"), AVX512_KRESB),
        # ⭐ Z2-11 (D588): a WRITE-MASKED bit shuffle or class test stays in the result bucket, whose credit may reach it (no flag to select);
        # a broadcast class test is FEAT's.
        (("vpshufbitqmb", "%zmm1, %zmm2, %k3 {%k1}"), AVX512_KRES),
        (("vfpclasspd", "$0x5e, %zmm7, %k0"), AVX512_KRES),
        (("vfpclassps", "$0x5e, %zmm7, %k2 {%k4}"), AVX512_KRES),
        (("vfpclasspd", "$0x5e, (%rax){1to8}, %k1"), AVX512_KRESB),
        (("kandw", "%k1, %k2, %k3"), AVX512_KREG),
        (("vpmovm2d", "%k5, %zmm23"), AVX512_KSRC),  # ⭐ Z2-5a (D574 §8): read FEAT until D574
        (("vpaddd", "%zmm1, %zmm2, %zmm3 # %k1"), AVX512_FEAT),  # the `%k` test reads the comment too, as `# {%k1}`'s arm
        (("vpmovm2d", "%k5, %zmm23"), AVX512_KSRC),  # ⭐ Z2-5a (D574 §8): read FEAT until D574
        (("vpaddd", "%zmm1, %zmm2, %zmm3 # {%k1}"), AVX512_FEAT),
        # ⭐ Z2-5a (D574 §8): the mask-into-a-vector bucket: each F7 family, k0 as a SOURCE, a comment after the destination;
        # refused: an F7 form under a write mask (#UD in the model), a k mnemonic's GPR destination, a masked blend
        (("vpbroadcastmw2d", "%k1, %zmm17"), AVX512_KSRC),
        (("vpmovm2b", "%k0, %xmm17"), AVX512_KSRC),
        (("vpmovm2q", "%k1, %ymm31 # c"), AVX512_KSRC),
        (("vpmovm2d", "%k5, %zmm23 {%k1}"), AVX512_MASK),  # filed by the masked test, which runs first; never credited
        (("vpmovm2d", "%k5, %zmm23 {1to16}"), AVX512_FEAT),  # synthetic: no ISA form has these two, so the clauses are
        (("vpmovm2d", "%k5, {sae}, %zmm23"), AVX512_FEAT),   # read here or not at all
        (("vpmovm2d", "%k5, %eax"), AVX512_FEAT),  # synthetic too: a k source into a GPR is not this bucket (D574 §9)
        (("kmovw", "%k1, %eax"), AVX512_KREG),
        (("vpblendmb", "%zmm1, %zmm2, %zmm3 {%k1}"), AVX512_MASK),
        (("vpaddd", "(%rbx),%zmm17,%zmm18"), AVX512_REG),
        (("vpaddd", "%ymm2, %ymm1, %ymm0"), "AVX2/AVX (ymm)"),
        (("vpaddd", "%xmm2, %xmm1, %xmm0"), "VEX-128 (v… xmm)"),
        (("paddd", "%xmm1, %xmm0"), "SSE-legacy (xmm)"),
        (("paddd", "%mm1, %mm0"), "MMX (mm)"),
        # ⭐ D406: an MMX shift by immediate stays MMX; by register or memory count it is its own (unmodelled) bucket.
        (("psllw", "$0x3,%mm0"), "MMX (mm)"),
        (("psraw", "%mm1,%mm0"), MMX_SHIFT_COUNT),
        (("psrlq", "0x8(%rsp),%mm2"), MMX_SHIFT_COUNT),
        # ⛔ D259 FLIPPED THIS ARM ON PURPOSE.  Until then it expected
        # "GPR/other": an x87 load from memory names no `%st`, and the arm pinned
        # the operand rule's blind spot as the right answer.
        (("fldt", "0x10(%rsp)"), "x87 (st)"),
        (("fstp", "%st(1)"), "x87 (st)"),
        # ⭐ D259: the register file is in the MNEMONIC when the operands name none
        (("emms", ""), "MMX (mm)"),
        (("fnstsw", "%ax"), "x87 (st)"),
        (("wait", ""), "x87 (st)"),
        (("fld1", ""), "x87 (st)"),
        (("fcos", ""), "x87 (st)"),
        (("fildll", "0x8(%rsp)"), "x87 (st)"),
        (("fstpl", "-0x8(%rbp)"), "x87 (st)"),
        (("cvttsd2si", "(%rbx),%eax"), "SSE-legacy (xmm)"),
        (("cvttss2si", "0x10(%rsp),%rax"), "SSE-legacy (xmm)"),
        (("cvtss2si", "(%rbx),%eax"), "SSE-legacy (xmm)"),
        (("vcvttsd2si", "(%rbx),%eax"), "VEX-128 (v… xmm)"),
        # ...and the controls: the operand rule still decides where it can, and a
        # name that merely LOOKS like the families is not captured by them
        (("cvttsd2si", "%xmm0,%eax"), "SSE-legacy (xmm)"),
        (("cvtsi2sdl", "(%rbx),%xmm0"), "SSE-legacy (xmm)"),
        (("fldl2e", ""), "x87 (st)"),
        (("ldmxcsr", "0x4(%rsp)"), "SSE (MXCSR state)"),
        (("vstmxcsr", "(%rax)"), "SSE (MXCSR state)"),
        (("fxsave", "(%rax)"), "GPR/other (unclassified)"),
        (("frobnicates", "(%rax)"), "GPR/other (unclassified)"),
        (("fstpq", "(%rax)"), "GPR/other (unclassified)"),
        (("addl", "(%rbx),%eax"), "GPR/other (unclassified)"),
        (("popcntq", "%rax, %rbx"), "POPCNT"),
        (("endbr64", ""), "CET-IBT"),
        (("shlx", "%rax, %rbx, %rcx"), "BMI2"),
        (("vzeroupper", ""), "AVX (state)"),
        # ⛔ the DEFAULT is a named, printed bucket — never a silent "other"
        (("frobnicate", "%rax"), "GPR/other (unclassified)"),
        # ⭐ D380: registers 16-31 exist only under EVEX, so they are AVX-512 even with no %zmm and no mask (an
        # unmasked `vpmulld %ymm17,…` was bucketed ymm and CREDITED as VEX.256). The 15s and the low registers stay.
        (("vpmulld", "%ymm17,%ymm1,%ymm3"), AVX512_REG),
        (("vpaddd", "%xmm16,%xmm1,%xmm0"), AVX512_REG),
        (("vmovdqu64", "(%rax),%ymm31"), AVX512_REG),
        (("vpaddd", "%ymm15,%ymm1,%ymm0"), "AVX2/AVX (ymm)"),
        (("paddd", "%xmm15,%xmm0"), "SSE-legacy (xmm)"),
        (("vpaddd", "%xmm1,%xmm2,%xmm0"), "VEX-128 (v… xmm)"),
    ]
    for (mn, ops), want in ext_arms:
        got = isa_bucket(mn, ops)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"bucket {mn:12s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("ext:" + mn)
    # ⛔ THE THREE P2 ADDITIONS ARE NAMED ROWS, NOT "GPR/other".  A `mov` the
    # model has, refused for its PREFIX, must not be priced as a vector gap.
    prefix_arms = [
        (("movq", "%gs:0x28, %rax", "segment"),
         "segment base %fs:/%gs: (P2 addition 1)"),
        (("incl", "0x34(%rcx)", "lock"), "LOCK prefix (P2 addition 2)"),
        (("movabsq", "$0x123456789, %rax", "plain"),
         "mov imm64 / movabs (P2 addition 3)"),
        # ...and a plain instruction is unaffected by the new rows
        (("paddd", "%xmm1, %xmm0", "plain"), "SSE-legacy (xmm)"),
        (("movq", "%rax, %rbx", "plain"), "GPR/other (unclassified)"),
        # ⭐ D599: a 32-bit address size, whatever the base, the index, the register file or the prefix...
        (("leal", "(%ecx,%edx), %eax", "plain"), "32-bit address size (67)"),
        (("leaq", "(,%ecx,4), %rax", "plain"), "32-bit address size (67)"),
        (("movl", "-0x8(%r13d), %eax", "plain"), "32-bit address size (67)"),
        (("movaps", "0x10(%eip), %xmm1", "vector"), "32-bit address size (67)"),
        (("incl", "(%eax)", "lock"), "32-bit address size (67)"),
        (("movl", "%fs:(%eax), %ecx", "segment"), "32-bit address size (67)"),
        # ⭐ D606: a system register as an operand, whatever the mnemonic or the prefix; an override is an address, not an operand
        (("movl", "%ds, %eax", "plain"), "system register operand"),
        (("movw", "%ax, %es", "plain"), "system register operand"),
        (("movq", "%cr3, %rax", "plain"), "system register operand"),
        (("movq", "%rax, %cr8", "plain"), "system register operand"),
        (("movq", "%db7, %rax", "plain"), "system register operand"),
        (("movw", "%gs, (%rbx)", "plain"), "system register operand"),
        (("movq", "%fs:0x28, %rax", "segment"), "segment base %fs:/%gs: (P2 addition 1)"),
        (("stosb", "%al, %es:(%rdi)", "plain"), "GPR/other (unclassified)"),
        (("movl", "%edx, %esi", "plain"), "GPR/other (unclassified)"),
        # ...and never a 32-bit register that is no address, a 64-bit address, LLVM's annotation, or a branch's symbol
        (("leal", "(%rcx,%rdx), %eax", "plain"), "GPR/other (unclassified)"),
        (("xchgl", "%eax, (%r13)", "plain"), "GPR/other (unclassified)"),
        (("vpgatherdd", "%ymm3, (%rax,%ymm1,4), %ymm2", "vector"), "AVX2/AVX (ymm)"),
        (("movaps", "(%rax), %xmm1    # xmm1 = (%eax)", "vector"), "SSE-legacy (xmm)"),
        (("jmp", "0x10 <foo(%eax)>", "plain"), "GPR/other (unclassified)"),
        (("callq", "0x10 <foo(%eax)+0x3>", "plain"), "GPR/other (unclassified)"),
        (("jmp", "0x10 <foo%ds>", "plain"), "GPR/other (unclassified)"),
    ]
    for (mn, ops, kind), want in prefix_arms:
        got = isa_bucket(mn, ops, kind)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"bucket[{kind}] {mn:10s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("pfx:" + mn)

    # ⭐ D385: EVEX is read from the BYTES. Red-first: the EVEX line and its VEX twin have IDENTICAL text, so any rule
    # over the text gives them one bucket; only the bytes separate them. Lines in LLVM objdump's raw format.
    raw_arms = [
        ("   24041: 62 f2 45 08 0b 4a 3c         \tvpmulhrsw\t0x3c0(%rdx), %xmm7, %xmm1", AVX512_NONEW),
        ("   24041: c4 e2 41 0b 8a c0 03 00 00   \tvpmulhrsw\t0x3c0(%rdx), %xmm7, %xmm1", "VEX-128 (v… xmm)"),
        ("   24056: 62 f2 45 28 0b 52 0a         \tvpmulhrsw\t0x140(%rdx), %ymm7, %ymm2", AVX512_NONEW),
        # a legacy prefix before the 62 is still EVEX; a 66-prefixed SSE form is not
        ("   10: 64 62 f1 7d 08 6f 01            \tvmovdqa32\t%fs:(%rcx), %xmm0", AVX512_NONEW),
        # ⭐ D599: this arm's prefix was 67 until that prefix got a bucket of its own, EVEX or not
        ("   10: 67 62 f1 7d 08 6f 01            \tvmovdqa32\t(%ecx), %xmm0", ADDR32),
        ("   20: 66 0f 6f c1                     \tmovdqa\t%xmm1, %xmm0", "SSE-legacy (xmm)"),
        # the no-bytes format the other arms drive is unchanged
        ("   30:\tvpmulhrsw\t0x3c0(%rdx), %xmm7, %xmm1", "VEX-128 (v… xmm)"),
    ]
    for line, want in raw_arms:
        got = [e for (_m, _k, _o, e) in _classify([line])]
        ok = got == [want]
        print(("  ✔ " if ok else "  ⛔ ") + f"raw bucket {line.split(chr(9))[0].strip()[:28]:28s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("raw:" + line[:20])
    # ⭐ D528 (row 232): LLVM objdump prints a PSEUDO-PREFIX field before the mnemonic of an encoding whose mnemonic it
    # shares with another (`{vex}` on AVX-VNNI's VEX forms, whose EVEX twins print bare), and `INSN_RE` required the
    # mnemonic to start [a-z], so the line landed in no bucket and not in `total`: SILENTLY. Red first: these five lines
    # are clang's (`-mavxvnni -mavx512vnni -mavx512vl`) through this box's LLVM objdump, copied whole; at 0762b23 the
    # count read 2 of 5 (all three `{vex}` lines dropped). The field is skipped, never keyed: the BYTES decide the encoding, as for every line (D385).
    pseudo = [
        ("       0: c4 e2 71 52 c2               \t{vex}\tvpdpwssd\t%xmm2, %xmm1, %xmm0", "vpdpwssd", "VEX-128 (v… xmm)"),
        ("       5: 62 f2 75 08 52 c2            \tvpdpwssd\t%xmm2, %xmm1, %xmm0", "vpdpwssd", AVX512_NONEW),
        ("      11: c4 e2 75 50 03               \t{vex}\tvpdpbusd\t(%rbx), %ymm1, %ymm0", "vpdpbusd", "AVX2/AVX (ymm)"),
        ("      16: 62 f2 75 48 52 c2            \tvpdpwssd\t%zmm2, %zmm1, %zmm0", "vpdpwssd", AVX512_REG),
        # the no-bytes format: the field is skipped there too (no bytes, so the text's own rule buckets it)
        ("      30:\t{vex}\tvpdpwssd\t%xmm2, %xmm1, %xmm0", "vpdpwssd", "VEX-128 (v… xmm)"),
    ]
    _pc = _classify([l for l, _m, _b in pseudo])
    _n = sum(_pc.values())
    ok = _n == len(pseudo)
    print(("  ✔ " if ok else "  ⛔ ") + f"a pseudo-prefixed line ({{vex}}) is COUNTED: {_n} of {len(pseudo)} lines in")
    if not ok:
        bad.append("raw:pseudo-count")
    for line, mn, want in pseudo:
        got = [(m, e) for (m, _k, _o, e) in _classify([line])]
        ok = got == [(mn, want)]
        print(("  ✔ " if ok else "  ⛔ ") + f"pseudo bucket {line.split(chr(9))[0].strip()[:24]:24s} -> {got}" +
              ("" if ok else f"   EXPECTED {[(mn, want)]}"))
        if not ok:
            bad.append("raw:pseudo:" + line.strip()[:12])
    try:
        _classify(["   40: 62 f2 45 08 0b 4a 3c 11 22 33 44 55"])
        ok = False
    except SystemExit:
        ok = True
    print(("  ✔ " if ok else "  ⛔ ") + "a bytes-only line (a wrapped instruction's continuation) REFUSES rather than miscounting")
    if not ok:
        bad.append("raw:continuation")
    # paper's LOW 1: the arm above is LLVM-shaped; GNU's own raw line (TAB after the address) must refuse too, and
    # its continuation line ("  7:\t44 55") with it.
    # ...and a no-bytes line whose mnemonic is spelled in hex letters is NOT taken for bytes
    got = sorted(m for (m, _k) in classify_lines(["   60:\tfadd\t%st(1), %st", "   62:\tfaddp\t%st, %st(1)"]))
    ok = got == ["fadd", "faddp"]
    print(("  ✔ " if ok else "  ⛔ ") + f"a hex-lettered mnemonic in a no-bytes line is a mnemonic: {got}")
    if not ok:
        bad.append("raw:hexmn")
    for gl in ["   0:\t62 f2 45 08 0b 4a 3c \tvpmulhrsw 0x3c0(%rdx),%xmm7,%xmm1", "   7:\t44 55 "]:
        try:
            _classify([gl])
            ok = False
        except SystemExit:
            ok = True
        print(("  ✔ " if ok else "  ⛔ ") + f"a GNU-objdump raw line REFUSES: {gl.strip()[:40]!r}")
        if not ok:
            bad.append("raw:gnu")
    # ⭐ D388: the model's own forms go through the SAME bucket rule as the corpus: a raw EVEX line is AVX-512 on the
    # model side too, and its VEX twin is not (paper's LOW 2 on D385). Memory forms, so the SECOND set holds them.
    try:
        _m = model_mnemonics()
        _, _ev = forms_from_lines(["   0: 62 f2 45 08 0b 4a 3c         \tvpmulhrsw\t0x3c0(%rdx), %xmm7, %xmm1"], _m)
        _, _vx = forms_from_lines(["   0: c4 e2 41 0b 8a c0 03 00 00   \tvpmulhrsw\t0x3c0(%rdx), %xmm7, %xmm1"], _m)
        _evb = {b for (_r, b) in _ev}; _vxb = {b for (_r, b) in _vx}
        ok = _evb == {AVX512_NONEW} and _vxb == {"VEX-128 (v… xmm)"}
    except SystemExit as e:
        ok, _evb, _vxb = False, str(e)[:60], "-"
    print(("  ✔ " if ok else "  ⛔ ") + f"model forms bucket by bytes: EVEX -> {_evb}, VEX twin -> {_vxb}")
    if not ok:
        bad.append("model:evex")
    # ⭐ D618: the program itself, over planted PATHs: GNU's with two numbered LLVM ones beside it, LLVM's as `objdump`, GNU's alone, and none.
    import tempfile as _tf
    with _tf.TemporaryDirectory(prefix="x86lean-census-objdump-") as _pd:
        def _fake(d, name, says):
            os.makedirs(os.path.join(_pd, d), exist_ok=True)
            with open(os.path.join(_pd, d, name), "w", encoding="utf-8") as _fh:
                _fh.write("#!/bin/sh\necho '%s'\n" % says)
            os.chmod(os.path.join(_pd, d, name), 0o755)
        _fake("gnu", "objdump", "GNU objdump (GNU Binutils) 2.47")
        _fake("llvm", "objdump", "Ubuntu LLVM version 22.1.2")
        for _n in ("llvm-objdump-9", "llvm-objdump-22", "llvm-objdump-99.bak"):
            _fake("num", _n, "LLVM version")
        _fake("bare", "llvm-objdump", "LLVM version")
        _p = lambda *ds: os.pathsep.join(os.path.join(_pd, d) for d in ds)
        for _ds, _w in ((("gnu", "num"), "num/llvm-objdump-22"), (("gnu", "num", "bare"), "bare/llvm-objdump"), (("llvm", "num"), "objdump"), (("gnu",), "objdump"), (("none",), "objdump")):
            _g = llvm_objdump(_p(*_ds))
            _g = os.path.relpath(_g, _pd) if os.sep in _g else _g
            print(("  ✔ " if _g == _w else "  ⛔ ") + "objdump is picked from PATH %s: %s" % (":".join(_ds), _g) + ("" if _g == _w else "   EXPECTED " + _w))
            if _g != _w:
                bad.append("objdump:" + ":".join(_ds))
    # ⭐ D388's guard (paper's LOW at 5ae0e68: the arm above never reached the line D388 changes). Run the REAL
    # `model_forms` with `subprocess.run` recorded, and require its objdump argv to be the corpus's OBJDUMP_DISASM,
    # with the bytes. Reverting `model_forms` to `--no-show-raw-insn`, or to any argv of its own, reds this.
    import tempfile
    # paper's NIT 1 at 6ab8264: the CORPUS side too: `disassemble` (Popen) is driven on the same object and recorded.
    # ⚠️ `subprocess.run` is built on `Popen`, so a Popen made INSIDE a run call is not recorded twice.
    _seen, _pseen, _real, _realp, _in_run = [], [], subprocess.run, subprocess.Popen, [0]

    def _rec(argv, *a, **k):
        if argv and argv[0] == OBJDUMP_DISASM[0]:
            _seen.append(list(argv))
        _in_run[0] += 1
        try:
            return _real(argv, *a, **k)
        finally:
            _in_run[0] -= 1

    def _recp(argv, *a, **k):
        if argv and argv[0] == OBJDUMP_DISASM[0] and not _in_run[0]:
            _pseen.append(list(argv))
        return _realp(argv, *a, **k)
    # ⛔ D388 POST-MERGE RED (22050cd6, CI run 41587035787): on a box whose `objdump` is GNU's (ubuntu CI), the forms half
    # CANNOT run: CI's binutils printed nothing the forms reader could use ("0 symbols of 1764"), and GNU 2.47 prints raw
    # lines that D385's parser refuses by design (paper, reproduced on yukon). The census itself refuses that box
    # (`require_llvm_objdump`, D385). So the ARGV half — the regression
    # this arm guards — is required on EVERY box; the forms-READ half is required where the census runs (an LLVM
    # objdump) and, elsewhere, is printed NOT RUN with the reason, beside the verdict.
    _ver = subprocess.run([OBJDUMP_DISASM[0], "--version"], capture_output=True, text=True).stdout
    _llvm = "LLVM" in _ver
    _dc = None
    try:
        subprocess.run, subprocess.Popen = _rec, _recp
        with tempfile.TemporaryDirectory(prefix="x86lean-census-argv-") as _td:
            # GNU objdump's raw lines are REFUSED by D385's parser (SystemExit at `raw_split`), AFTER the argv is
            # recorded, so the refusal is caught here and carried as the reason; it fails the arm only on an LLVM box.
            try:
                _r, _mk, _why = model_forms(root, model_mnemonics(), _td)
            except SystemExit as _e:
                _mk, _why = None, "refused: " + str(_e)[:90]
            if os.path.exists(os.path.join(_td, "forms.o")):
                try:
                    _dc = disassemble(os.path.join(_td, "forms.o"))
                except SystemExit:
                    _dc = None
    finally:
        subprocess.run, subprocess.Popen = _real, _realp
    _raw = lambda v: v[:-1] == OBJDUMP_DISASM and "--no-show-raw-insn" not in v
    _argv_ok = (len(_seen) == 1 and _raw(_seen[0]) and len(_pseen) == 1 and _raw(_pseen[0])
                and OBJDUMP_DISASM[1:] == ["-d"])
    ok = _argv_ok and (not _llvm or (_mk is not None and _dc is not None))
    _read = ("yes" if _mk is not None else _why) if _llvm else (
        "NOT RUN here: objdump is not LLVM's (" + ((_ver.splitlines() or ["?"])[0])[:60] + "), whose output the forms "
        "reader cannot use; the census refuses this box too (require_llvm_objdump). The argv half above WAS checked")
    print(("  ✔ " if ok else "  ⛔ ") + f"model_forms AND disassemble run the one command with bytes: "
          f"run {[v[:-1] for v in _seen]} · Popen {[v[:-1] for v in _pseen]} "
          f"(forms read: {_read})")
    if not ok:
        bad.append("model:argv")
    # ⭐ D386: the whole compare pseudo-op is the key, never its prefix up to the `_`.
    got = sorted(m for (m, _k) in classify_lines(["   50:\tvcmplt_oqpd\t%ymm1, %ymm2, %ymm3"]))
    ok = got == ["vcmplt_oqpd"]
    print(("  ✔ " if ok else "  ⛔ ") + f"mnemonic key vcmplt_oqpd -> {got}")
    if not ok:
        bad.append("key:vcmp_oq")

    # ── attribution by ADDRESS, with the unattributed gap printed as `U` ──
    def LA(base, *rows):
        return [f"  {base+i*4:016x}:      \t{r}" for i, r in enumerate(rows)]
    syms = [(0x1000, 0x1020, "ff_idct_add_avx2"),
            (0x2000, 0x2020, "decode_frame_c")]
    lines = (LA(0x1000, *["vpaddd %ymm1, %ymm2, %ymm0"] * 8) +
             LA(0x2000, *["movq %rax, %rbx"] * 8) +
             LA(0x3000, "movq %rax, %rbx"))
    got = collections.Counter()
    for (mn, kind, o, ext), k in _classify(lines, syms).items():
        got[o] += k
    want = {"AA": 8, "CC": 8, "U": 1}
    ok = dict(got) == want
    print(("  ✔ " if ok else "  ⛔ ") +
          "attribution by address: AA / CC / and an address no symbol covers is `U`" +
          ("" if ok else f"\n      got {dict(got)}\n      want {want}"))
    bad += [] if ok else ["attr-cells"]
    # ...and with NO symbol map every instruction sits in `-`, never in `CC`
    got2 = collections.Counter()
    for (mn, kind, o, ext), k in _classify(lines, None).items():
        got2[o] += k
    ok = dict(got2) == {"-": 17}
    print(("  ✔ " if ok else "  ⛔ ") +
          "no symbol map => every instruction is `-`, NOT counted as compiler output" +
          ("" if ok else f"\n      got {dict(got2)}"))
    bad += [] if ok else ["attr-nosym"]
    # ...and the two disagreement cells are reachable, not decorative
    syms2 = [(0x1000, 0x1020, "ff_idct_add_avx2"), (0x2000, 0x2020, "dav1d_msac_decode")]
    lines2 = (LA(0x1000, *["movq %rax, %rbx"] * 8) +
              LA(0x2000, *["vpaddd %ymm1, %ymm2, %ymm0"] * 8))
    got3 = collections.Counter()
    for (mn, kind, o, ext), k in _classify(lines2, syms2).items():
        got3[o] += k
    ok = dict(got3) == {"AC": 8, "CA": 8}
    print(("  ✔ " if ok else "  ⛔ ") +
          "both DISAGREEMENT cells are reachable (AC: suffixed name, scalar body; "
          "CA: packed body, unsuffixed name)" +
          ("" if ok else f"\n      got {dict(got3)}"))
    bad += [] if ok else ["attr-disagree"]

    # ── D257: the WIDTH key, on every source shape, in both directions ──
    width_arms = [
        (("cvtsi2sd", "%eax,%xmm0"), "cvtsi2sdl"), (("cvtsi2sd", "%r8d, %xmm0"), "cvtsi2sdl"),
        (("cvtsi2sd", "%rax,%xmm0"), "cvtsi2sdq"), (("cvtsi2sd", "%r15,%xmm0"), "cvtsi2sdq"),
        (("cvtsi2ss", "%esp,%xmm1"), "cvtsi2ssl"), (("cvtsi2ss", "%rsp,%xmm1"), "cvtsi2ssq"),
        # the memory forms arrive suffixed and pass through untouched
        (("cvtsi2sdl", "(%rbx),%xmm0"), "cvtsi2sdl"),
        (("cvtsi2ssq", "0x8(%rsp,%rcx,4),%xmm0"), "cvtsi2ssq"),
        # ⛔ FAILS CLOSED: a source it does not recognise keeps the bare name
        (("cvtsi2sd", "(%rbx),%xmm0"), "cvtsi2sd"), (("cvtsi2sd", "%ax,%xmm0"), "cvtsi2sd"),
        (("cvtsi2sd", "%r1,%xmm0"), "cvtsi2sd"), (("cvtsi2sd", "%r16,%xmm0"), "cvtsi2sd"),
        # ⭐ D436 F6 (A): the VEX spellings are width-keyed too (the AT&T source is the first operand at VEX as well), so
        # an exact int32 -> binary64 conversion is not pooled with an inexact int64 one (D257's defect, again)
        (("vcvtsi2sd", "%eax,%xmm1,%xmm0"), "vcvtsi2sdl"), (("vcvtsi2sd", "%rax,%xmm1,%xmm0"), "vcvtsi2sdq"),
        (("vcvtsi2ss", "%ecx,%xmm1,%xmm0"), "vcvtsi2ssl"), (("vcvtsi2ss", "%r9,%xmm1,%xmm0"), "vcvtsi2ssq"),
        (("vcvtsi2sdl", "(%rbx),%xmm1,%xmm0"), "vcvtsi2sdl"), (("vcvtsi2sd", "(%rbx),%xmm1,%xmm0"), "vcvtsi2sd"),
        # ⛔ and nothing else is renamed
        (("vcvtsd2ss", "%xmm2,%xmm1,%xmm0"), "vcvtsd2ss"), (("movq", "%rax,%rbx"), "movq"),
    ]
    # ── D436: the COVERAGE.md row reader reads an underscored mnemonic, and the old needle does not ──
    _rows = "| `vcmplt_oqpd` | x,x,x |\n| `vcmpltps` | x,x,x |\n"
    got_rows = re.findall(COVROW, _rows, re.M)
    ok = got_rows == ["vcmplt_oqpd", "vcmpltps"] and re.findall(r'^\| `([a-z0-9]+)` \|', _rows, re.M) == ["vcmpltps"]
    print(("  ✔ " if ok else "  ⛔ ") + f"COVERAGE.md rows: an underscored mnemonic is read ({got_rows}); the pre-D436 needle drops it")
    bad += [] if ok else ["covrow-underscore"]
    for (mn, ops), want in width_arms:
        got = width_key(mn, ops)
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"width key {mn:10s} {ops:26s} -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("width:" + mn + ops)
    # ...the key moves and the ORIGIN does not: eight int32 conversions are a scalar
    # body.  Renamed BEFORE `is_packed`, `cvtsi2sdl` fails `SCALAR_FP` and the body
    # would route `A` — this arm is the plant for that ordering.
    lines3 = LA(0x2000, *["cvtsi2sd %eax,%xmm0"] * 6, *["cvtsi2sd %rax,%xmm0"] * 2)
    got4 = collections.Counter()
    for (mn, kind, o, ext), k in _classify(lines3, [(0x2000, 0x2020, "decode_frame_c")]).items():
        got4[(mn, o)] += k
    want4 = {("cvtsi2sdl", "CC"): 6, ("cvtsi2sdq", "CC"): 2}
    ok = dict(got4) == want4
    print(("  ✔ " if ok else "  ⛔ ") +
          "a register-source conversion is keyed by WIDTH and its body still routes CC" +
          ("" if ok else f"\n      got {dict(got4)}\n      want {want4}"))
    bad += [] if ok else ["width-origin"]
    # ⭐ D260: a body of scalar float→int truncations and suffixed int→float
    # conversions is SCALAR code, and routes CC
    lines5 = LA(0x3000, *["cvttsd2si %xmm0,%eax"] * 6, *["cvtsi2sdl (%rbx),%xmm0"] * 2)
    got5 = collections.Counter()
    for (mn, kind, o, ext), k in _classify(lines5, [(0x3000, 0x3020, "scale_frame_c")]).items():
        got5[(mn, o)] += k
    want5 = {("cvttsd2si", "CC"): 6, ("cvtsi2sdl", "CC"): 2}
    ok = dict(got5) == want5
    print(("  ✔ " if ok else "  ⛔ ") +
          "a body of suffixed scalar conversions routes CC, not packed-SIMD A" +
          ("" if ok else f"\n      got {dict(got5)}\n      want {want5}"))
    bad += [] if ok else ["scalar-conv-origin"]
    # ...and the stamp SEES the rule: an identity key must move the `rules` half
    _saved_wk = globals()["width_key"]
    globals()["width_key"] = lambda mn, ops: mn
    try:
        _n3, _h3, _r3 = model_stamp(_M)
    finally:
        globals()["width_key"] = _saved_wk
    _n4, _h4, _r4 = model_stamp(_M)
    ok = (_h3 == _h0) and (_r3 != _r0) and (_r4 == _r0)
    print(("  ✔ " if ok else "  ⛔ ") +
          "the stamp's `rules` half moves when the WIDTH KEY moves (D257: a rename "
          "before `_decide` is part of the mapping)" +
          ("" if ok else f"   rules {_r0}/{_r3}/{_r4}"))
    bad += [] if ok else ["stamp-width-key"]
    # ...and it SEES THE BUCKET RULE (D259): `isa_bucket` runs before `_decide`
    # too, and an unhashed bucket change leaves a census reading as fresh.
    _saved_ib = globals()["isa_bucket"]
    globals()["isa_bucket"] = lambda mn, ops, kind="plain": (
        "GPR/other (unclassified)" if mn == "emms" else _saved_ib(mn, ops, kind))
    try:
        _n5, _h5, _r5 = model_stamp(_M)
    finally:
        globals()["isa_bucket"] = _saved_ib
    _n6, _h6, _r6 = model_stamp(_M)
    ok = (_h5 == _h0) and (_r5 != _r0) and (_r6 == _r0)
    print(("  ✔ " if ok else "  ⛔ ") +
          "the stamp's `rules` half moves when ONE BUCKET moves (D259: `isa_bucket` "
          "is part of the mapping)" +
          ("" if ok else f"   rules {_r0}/{_r5}/{_r6}"))
    bad += [] if ok else ["stamp-bucket"]
    # ...and it SEES THE PACKED RULE (D260), which decides every origin cell
    _saved_ip = globals()["is_packed"]
    globals()["is_packed"] = lambda mn, ops: (
        True if mn == "cvttsd2si" else _saved_ip(mn, ops))
    try:
        _n7, _h7, _r7 = model_stamp(_M)
    finally:
        globals()["is_packed"] = _saved_ip
    _n8, _h8, _r8 = model_stamp(_M)
    ok = (_h7 == _h0) and (_r7 != _r0) and (_r8 == _r0)
    print(("  ✔ " if ok else "  ⛔ ") +
          "the stamp's `rules` half moves when ONE PACKED VERDICT moves (D260: the "
          "origin split is in the same document)" +
          ("" if ok else f"   rules {_r0}/{_r7}/{_r8}"))
    bad += [] if ok else ["stamp-packed"]

    # ── the `objdump -t` line shapes this tool must parse ──
    sym_arms = [
        ("000000000011f2c0 l     F .text\t0000000000000417 cdef_find_dir_c",
         (0x11f2c0, 0x417, "cdef_find_dir_c")),
        # ⚠️ a nasm symbol has SIZE 0 — this is the shape the split depends on
        ("0000000000064fa0 l     F .text\t0000000000000000 dav1d_generate_grain_y_8bpc_avx2",
         (0x64fa0, 0, "dav1d_generate_grain_y_8bpc_avx2")),
        ("0000000000028000 g     F .text\t00000000000000a0 memcpy@@GLIBC_2.14",
         (0x28000, 0xa0, "memcpy@@GLIBC_2.14")),
    ]
    for line, want in sym_arms:
        m = SYMTAB_RE.match(line)
        got = (int(m.group(1), 16), int(m.group(2), 16), m.group(3)) if m else None
        ok = got == want
        print(("  ✔ " if ok else "  ⛔ ") + f"symtab line -> {got}" +
              ("" if ok else f"   EXPECTED {want}"))
        if not ok:
            bad.append("symtab")
    # a NON-function line must not be read as a symbol
    ok = SYMTAB_RE.match("0000000000200000 l    d  .data\t0000000000000000 .data") is None
    print(("  ✔ " if ok else "  ⛔ ") + "a section/data line is NOT read as a function symbol")
    bad += [] if ok else ["symtab-neg"]

    # ── a symlink is not a second binary ──
    import tempfile
    with tempfile.TemporaryDirectory(prefix="x86lean-census-") as td:
        real = os.path.join(td, "libx.so.1.2.3")
        open(real, "wb").write(b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8 +
                               b"\x03\x00\x3e\x00" + b"\x00" * 40)
        os.symlink(real, os.path.join(td, "libx.so.1"))
        paths = [os.path.join(td, f) for f in os.listdir(td)]
        got = elf_targets(paths)
        ok = got == [real]
        print(("  ✔ " if ok else "  ⛔ ") +
              "a shipped symlink (libx.so.1 -> libx.so.1.2.3) is ONE binary, not two" +
              ("" if ok else f"\n      got {got}"))
        bad += [] if ok else ["symlink"]

    # and the model set must be non-empty and must contain a form we know it has
    model = model_mnemonics()
    for must in ("mov", "add", "cmpxchg8b"):
        ok = must in model
        print(("  ✔ " if ok else "  ⛔ ") + f"model set contains `{must}`")
        if not ok:
            bad.append("model:" + must)
    # ── the staleness stamp, driven BOTH ways ───────────────────────────────
    import shutil, tempfile
    doc = os.path.join(root, "docs", "DEMAND-CENSUS.md")
    if os.path.exists(doc):
        saved = open(doc, encoding="utf-8").read()
        try:
            ok = check_stale("docs/DEMAND-CENSUS.md") == 0
            print(("  ✔ " if ok else "  ⛔ ") +
                  "the SHIPPED census matches the model it was generated against")
            bad += [] if ok else ["stamp-control"]
            # ⛔ THE PLANT IS DERIVED FROM THE SHIPPED STAMP, NEVER WRITTEN AS A
            # LITERAL.  It was a literal until D98, in the old two-field format;
            # when the stamp grew a third field the plant stopped matching
            # `STAMP_RE`, the substitution wrote nothing, and the arm that
            # proves this gate can go red was itself testing a document with no
            # stamp at all — the anti-staleness gate carrying a stale literal in
            # its own selftest ([[feedback-a-gate-is-not-exempt-from-its-own-defect]]).
            m0 = STAMP_RE.search(saved)
            def _flip(h):
                return h[:-1] + ("0" if h[-1] != "0" else "1")
            def _plant(n=None, sha=None, rules=None):
                return STAMP_RE.sub(
                    f"<!-- census-model: mnemonics={n or m0.group(1)} "
                    f"sha={sha or m0.group(2)} "
                    f"rules={rules or m0.group(3)} -->", saved)
            ok = m0 is not None
            print(("  ✔ " if ok else "  ⛔ ") +
                  "the shipped stamp PARSES, so the plants below are real edits")
            bad += [] if ok else ["stamp-parse"]
            if ok:
                for label, text, want_half in (
                        ("a census generated against a DIFFERENT MODEL is "
                         "reported STALE",
                         _plant(sha=_flip(m0.group(2))), "the MODEL has moved"),
                        # ⭐⭐ D98 ITSELF, AS AN ARM: the model is byte-identical
                        # and the MAPPING has moved.  This is the case the old
                        # stamp could not see, and seeing it is the whole repair.
                        ("a census generated against a DIFFERENT MAPPING is "
                         "reported STALE, with the model unchanged",
                         _plant(rules=_flip(m0.group(3))),
                         "the MAPPING has moved (the model is unchanged)")):
                    open(doc, "w", encoding="utf-8").write(text)
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        r = check_stale("docs/DEMAND-CENSUS.md")
                    said = want_half in buf.getvalue()
                    good = (r == 1) and said
                    print(("  ✔ " if good else "  ⛔ ") + label +
                          ("" if good else f"   rc={r} names-the-half={said}"))
                    bad += [] if good else ["stamp-stale"]
            # and no stamp at all must refuse, not pass
            open(doc, "w", encoding="utf-8").write(STAMP_RE.sub("", saved))
            r = check_stale("docs/DEMAND-CENSUS.md")
            print(("  ✔ " if r == 2 else "  ⛔ ") +
                  "a census with NO stamp is refused, not read as fresh")
            bad += [] if r == 2 else ["stamp-missing"]
        finally:
            open(doc, "w", encoding="utf-8").write(saved)
        ok = open(doc, encoding="utf-8").read() == saved
        print(("  ✔ " if ok else "  ⛔ ") + "the document is byte-restored")
        bad += [] if ok else ["stamp-restore"]
    # ⭐ Row 283 (D577): and every printed failure has a NAME in `bad`, or the run could print `  ⛔ ` and still PASS.
    ok = tally.failed == len(bad)
    print(("  ✔ " if ok else "  ⛔ ") + f"every printed failure is named, and every named one printed ({tally.failed} and "
          f"{len(bad)}) (D577)")
    bad += [] if ok else ["arm-tally"]
    if bad:
        # ⭐ D485 §10: the failed arms are NAMED, so `census_redprobe.py` can tell a mutant caught by a semantic arm from one
        # caught only by the staleness stamp (which moves on ANY behaviour change, right or wrong). As JSON: a tag may carry
        # any separator (`packed:` and `raw:` tags carry operand text), and a joined list then cannot be split back.
        print(f"demand-census selftest: FAIL ({len(bad)} arms: {json.dumps(bad)})")
        return 1
    print(f"demand-census selftest: PASS ({tally.ok} arms; "
          f"the width-changing/string-move trap in both directions, every "
          f"line-level rule that moved the number, and both routes of the "
          f"hand-written/compiler split in both directions)")
    return 0

DOC_PREAMBLE = """## The corpus, and how to rebuild it

Public Debian `amd64` binaries, downloaded and never vendored. The recipe, so
the number can be re-derived rather than believed:

```bash
# one subdir of $CORPUS per column, named as COLUMN_CLASS names it
for u in main/c/coreutils/coreutils_9.10-1_amd64.deb \\
         main/g/glibc/libc6_2.44-1_amd64.deb \\
         main/g/gcc-14/cpp-14-x86-64-linux-gnu_14.4.0-2_amd64.deb \\
         main/l/linux/linux-image-6.1.0-50-amd64-unsigned_6.1.176-1_amd64.deb \\
         main/f/ffmpeg/libavcodec61_7.1.5-0+deb13u1_amd64.deb \\
         main/f/ffmpeg/libavutil59_7.1.5-0+deb13u1_amd64.deb \\
         main/x/x264/libx264-164_0.164.3108+git31e19f9-2+b1_amd64.deb \\
         main/d/dav1d/libdav1d7_1.5.1-1_amd64.deb \\
         main/libv/libvpx/libvpx9_1.15.0-2.1+deb13u1_amd64.deb \\
         main/v/vlc/vlc-plugin-base_3.0.23-0+deb13u1_amd64.deb; do
  curl -O "https://deb.debian.org/debian/pool/$u"
done                       # then `ar x` + `tar xf data.tar.*` each one
# vmlinux is the xz payload inside vmlinuz: find the `fd 37 7a 58 5a 00` magic
# and decompress from it; the result starts with \\x7fELF.
# vlc-plugin-base is split at unpack: plugins/codec/ -> vlc-codec,
# plugins/video_chroma/ -> vlc-video_chroma (VLC delegates decoding to
# libavcodec, so its OWN hand-written SIMD is in the chroma converters).

# ⛔ AND THE SYMBOLS, WITHOUT WHICH THE ATTRIBUTION SILENTLY REPORTS ITS DEFAULT.
# The shipped .so files are STRIPPED: `.dynsym` holds only exported names and
# carries ZERO ISA-suffixed symbols in every column of this corpus.  The
# per-function split needs `.symtab`, which lives in the debug packages.
for u in d/dav1d/libdav1d7-dbgsym_1.5.1-1_amd64.deb \\
         x/x264/libx264-164-dbgsym_0.164.3108+git31e19f9-2+b1_amd64.deb \\
         libv/libvpx/libvpx9-dbgsym_1.15.0-2.1+deb13u1_amd64.deb \\
         f/ffmpeg/libavcodec61-dbgsym_7.1.5-0+deb13u1_amd64.deb \\
         f/ffmpeg/libavutil59-dbgsym_7.1.5-0+deb13u1_amd64.deb \\
         v/vlc/vlc-plugin-base-dbgsym_3.0.23-0+deb13u1_amd64.deb \\
         c/coreutils/coreutils-dbgsym_9.10-1_amd64.deb \\
         g/gcc-14/cpp-14-x86-64-linux-gnu-dbgsym_14.4.0-2_amd64.deb; do
  curl -O "https://deb.debian.org/debian-debug/pool/main/$u"
done
curl -O https://deb.debian.org/debian/pool/main/g/glibc/libc6-dbg_2.44-1_amd64.deb

scripts/demand_census.py --corpus $CORPUS --debug $DEBUG
```

⚠️ **GPL code is COUNTED, never copied.** Nothing from these binaries enters
this repository; the disassembly is read, tallied, and discarded.

⛔ **THE KERNEL IS ITS OWN COLUMN AND IS NEVER POOLED** with the user-space
ones. Its privileged instructions are outside the model's stated scope rather
than missing from it, so a pooled number would report coverage for a corpus the
model never claimed.

⛔ **AND HAND-WRITTEN ASSEMBLY IS ITS OWN COLUMN CLASS**, never pooled with
compiler output. They are two demands: a compiler emits a narrow, predictable
vocabulary, while a codec's hand-written kernels are packed SIMD in forms no
compiler produces. Averaging them reports a number for a corpus nobody writes.

## What this number is, and what it is not

It is a **STATIC** count of instruction occurrences in a disassembly: what a
binary CONTAINS, which is the right question for deciding what to model next and
the wrong one for deciding what is hot at run time.

⚠️ It is an **UPPER BOUND on form-level coverage.** This tool maps a MNEMONIC to
a roster name; the model covers FORMS. An addressing mode or operand shape the
model lacks is still counted as covered if the mnemonic matches, so the
remaining error is in the flattering direction. ⭐ D599 measured it: the one
address the model cannot say (32-bit) has its own bucket below, and
`docs/FORM-COVERAGE.md` counts the covered instances whose operand shape or
address no differential vector has run.

**What decides whether a form is in scope at all** is the register file its
operands name and the prefix it carries, and every bucket is ruled on
explicitly — there is no default:

| the operands name… | in scope? | why |
|---|---|---|
| GPRs only | ✅ | the model's whole P0/P1 roster |
| an `%fs:`/`%gs:` segment base | ✅ | **P2 addition 1** put the base on `Ea` |
| a 64-bit immediate (`movabsq`) | ✅ | **P2 addition 3**; `Operand.imm` was always 64-bit |
| an `%xmm` register, SSE-legacy encoding | ✅ | **P2 batches 4–9** |
| an `%mm0`–`%mm7` MMX register | ✅ per form | the registers are state since D401; a form counts only if the model has its MMX row (D405) |
| a `%ymm`, `%zmm` or `%k` register | ⛔ | not in this figure: the forms the model has are counted on the labelled lines (VEX, EVEX, silicon) |
| a VEX-encoded `%xmm` form (`v…`) | ⛔ | a different encoding, not a different name; counted on the same labelled lines |
| an x87 `%st` register | ⛔ | not in this figure: the forms `siliconTable` names are on the silicon line (D643); no x87 arithmetic is modelled |
| a `lock` prefix | ✅ per form | see below |

⭐ **The `lock` prefix is credited PER FORM, through a published predicate (D367).** P2
addition 2 landed a LOCK vocabulary, and `docs/COVERAGE.md` now publishes a `Lockable:`
line: every mnemonic with a vector whose form `Op.lockable` accepts. A locked instruction
is covered when its roster name is in the model AND on that line; any other locked form
is refused and counted as NOT covered. Claiming a locked instruction by MNEMONIC alone
would credit the model with `lock movq %rax,(%rbx)`, which is `#UD` on silicon and the
form a reader most expects to be lockable; the line is what prevents that.
⚠️ **The limit, declared:** a name is on the line when a vector's FORM is lockable, which
need not be a vector that carries the `lock` byte. Some credited names (`and`, `sub`,
`btr`, `xor` among them) are credited from an unlocked memory-destination vector plus
the predicate, not from a differentially run locked instruction.

⛔ **The MMX exclusion was a real over-claim.** `%[xyz]mm` does not match
`%mm0`, so until the assembly class arrived every MMX instruction whose mnemonic
maps to a roster name — `movq %mm0, %mm3` is spelled `movq` — was counted as
covered. `%mm` occurs **0 times in glibc and 0 times in cc1**, and **15,690
times in libx264**: the gap was invisible in the corpus that existed and
material in the one that did not.

⛔ **And the opposite error ran for twenty-two batches in the other direction.**
The rule that excluded vector operands was written when the model had no vector
registers, and it did not move when the model gained twenty-two SSE mnemonics,
an `%fs:`/`%gs:` base and a 64-bit immediate move: the mapping from an objdump
mnemonic to a roster name kept a hand-maintained vector half that returned
"unknown" for every one of them. Regenerating this document after those batches
changed **every percentage by +0.0**, and the ranked list below went on offering
`movdqa` — which the model HAS — as the second-largest gap to close. That half
is now DERIVED from the model rather than listed, and the staleness stamp at the
top of this file hashes the mapping's behaviour as well as the model, because a
stamp over two coupled artifacts that hashes one of them reports only about the
one it hashes.

"""

ASM_CLASS_PREAMBLE = """
Each column is split **per function** into hand-written and compiler-emitted by
**two independent routes** — the symbol NAME (an ISA token as a `_`-delimited
component: `_sse2`, `_ssse3`, `_avx2`, `_avx512icl`, `_mmxext`, `_xop`, `_fma3`)
and the function BODY (packed-SIMD density ≥ 50% over ≥ 8 instructions). The
**confusion matrix** is published rather than a single number, because each
route has a blind spot the other one sees: the name route misses a nasm function
with no ISA suffix, and the body route misses hand-written GPR-only assembly.
The disagreement cells are printed with their largest functions so they can be
read rather than believed.

⚠️ Packed SIMD is not "touches a vector register": the scalar floating-point
forms (`addsd`, `mulss`, `cvtsi2sd`) and the GPR↔xmm transfers (`movd`, `movq`)
are excluded, or every math-heavy C function would read as hand-written.
"""


CONTROL_VERDICT = """
⛔ **THE `cc1` CONTROL FIRED ON THE NAME ROUTE, AND IT NAMED ITS OWN CAUSE.**
A C++ compiler's own binary should contain no hand-written assembly, and the
body route agrees — 0.0%. The name route reads 2.5%, and the `AC` cell says why:
`ix86_expand_int_sse_cmp`, `gen_avx_haddv8sf3`, `ix86_expand_sse_movcc`,
`pass_remove_partial_avx_dependency`. These are compiler functions **about** SSE
and AVX, and `sse` and `avx` are `_`-delimited components of their names.

⇒ 🔑 **THE NAME ROUTE IS A CONVENTION, NOT A FACT.** It over-claims in a program
whose SUBJECT is the instruction set, and it under-claims wherever the
convention is not followed — `vlc-video_chroma` reads **0.0% by name and 53.1%
by body**, because VLC's chroma converters are hand-written SIMD with ordinary C
names. The two failures point in opposite directions, which is the entire reason
there are two routes and the entire reason the matrix is published instead of a
number.

⚠️ **THE THRESHOLD IS NOT WIDENED TO MAKE THIS PASS.** Deriving a control's new
allowance from the thing it is checking would leave a gate that can only agree
with its subject. The reading stands as ⛔ and the split is quoted as a RANGE —
the `AA` cell is the floor, the wider of the two routes is the ceiling.

"""

# ⛔ THE COLUMN CLASS IS DECLARED, AND AN UNDECLARED COLUMN IS AN ERROR.
# A default here would be the whole defect this class exists to fix: an
# unrecognised codec column silently pooled into "compiler output" would report
# a coverage number for a demand nobody has.
COLUMN_CLASS = {
    "cc1": "compiler", "coreutils": "compiler", "glibc": "compiler",
    "vmlinux-kernel": "kernel",
    "ffmpeg": "asm", "x264": "asm", "dav1d": "asm", "vpx": "asm",
    "vlc-codec": "asm", "vlc-video_chroma": "asm",
}
CONTROLS = {"cc1": "must read ~0% hand-written",
            "glibc": "must read substantially hand-written"}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus")
    ap.add_argument("--debug", help="tree of unpacked -dbgsym packages; symbols "
                                    "are matched to binaries by build-id")
    ap.add_argument("--kernel")
    ap.add_argument("--out", default="docs/DEMAND-CENSUS.md")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    if args.check:
        return check_stale(args.out) or check_residue(args.out)
    if not args.corpus:
        print("⛔ --corpus is required")
        return 2
    model = model_mnemonics()
    # ⭐ D352 (STATUS 7d): the model's executed forms, read once; a refusal stops the run (never an empty set)
    import tempfile
    with tempfile.TemporaryDirectory(prefix="x86lean-census-forms-") as _td:
        _reg, msk, _fnote = model_forms(root, model, _td)
    if msk is None:
        print(f"⛔ D352: the model's forms could not be read — {_fnote}. Nothing written.")
        return 2
    print(f"D352: model forms read — {_fnote}; {len(_reg)} (name, bucket) with a register form, "
          f"{len(msk)} with a memory form")
    dbg = debug_index(args.debug)
    groups = {}
    for g in sorted(os.listdir(args.corpus)):
        d = os.path.join(args.corpus, g)
        if not os.path.isdir(d):
            continue
        if g not in COLUMN_CLASS:
            print(f"⛔ column `{g}` has no declared class. Add it to "
                  f"COLUMN_CLASS as 'compiler', 'asm' or 'kernel' — a census "
                  f"that guesses a column's class is a census that pools.")
            return 2
        groups[g] = [os.path.join(r, f) for r, _, fs in os.walk(d) for f in fs]
    # ⛔ D337: written to a sibling `.partial` and moved into place only at the
    # end, so a run the no-pooling check refuses (exit 3) leaves the shipped
    # document untouched — a half-written census still carries a fresh stamp.
    out_final = os.path.join(root, args.out)
    out_part = out_final + ".partial"
    with open(out_part, "w", encoding="utf-8") as fh:
        fh.write("# THE DEMAND-SIDE CENSUS — what real binaries actually execute\n\n")
        fh.write("*Generated by `scripts/demand_census.py`. Do not edit.*\n\n")
        n_m, h_m, rh_m = model_stamp(model)
        fh.write(f"<!-- census-model: mnemonics={n_m} sha={h_m} "
                 f"rules={rh_m} -->\n")
        _nv, _np, _fd = forms_digest(root)
        fh.write(f"<!-- census-forms: vectors={_nv} probes={_np} sha={_fd} -->\n\n")
        fh.write(DOC_PREAMBLE)
        fh.write(f"The model implements **{len(names_of(model))} mnemonics**: "
                 f"**{len(model)} differentially tested** (refereed by ACL2 x86isa "
                 f"over the swept pre-states) and **{len(silicon_of(model))} "
                 f"{SILICON_LABEL}** (the rows of `siliconTable`). ⚖️ **Count "
                 f"mechanisms, not voices (D332, D337):** every \"covered\" figure "
                 f"below is the DIFFERENTIAL one alone, and equals what a model "
                 f"without `siliconTable` would read — the run recomputes it that "
                 f"way and refuses (exit 3) if it differs. The silicon-refereed "
                 f"demand is printed on its own line beside it and is never summed "
                 f"into it; a reader may cite the two side by side.\n\n")
        if vex_of(model):
            fh.write(f"⭐ **D342 (a): a third population, {len(vex_of(model))} VEX-table mnemonics** (VEX.128, "
                     f"differentially tested against x86isa in the VEX table of `docs/COVERAGE.md`, D341, and NOT "
                     f"in the main table's mnemonic figure). A VEX.128 instruction is outside the differential figure's scope, "
                     f"so one whose mnemonic is a VEX-table row is printed on a third labelled line, and one whose "
                     f"mnemonic is a `siliconTable` row on the silicon line; neither is summed into \"covered\".\n\n")
        fh.write(f"Every number below "
                 f"is a STATIC count of instruction occurrences in a disassembly, "
                 f"not a dynamic profile: it measures what a binary CONTAINS, which "
                 f"is the right question for deciding what to model next and the "
                 f"wrong one for deciding what is hot.\n")
        results = {}
        for klass, title in (("compiler", "COMPILER OUTPUT"),
                             ("asm", "HAND-WRITTEN ASSEMBLY (codec libraries)"),
                             ("kernel", "THE KERNEL — its own column, never pooled")):
            cols = [g for g in groups if COLUMN_CLASS[g] == klass]
            if not cols:
                continue
            fh.write(f"\n## {title}\n")
            if klass == "asm":
                fh.write(ASM_CLASS_PREAMBLE)
            for g in sorted(cols):
                mem = collections.Counter()
                halt = collections.Counter()
                counts, n, n_sym, fns = census(groups[g], dbg, mem, halt)
                if not counts:
                    continue
                # ⛔ Row 268 (D558 §3): no credited instance at an immediate where the model's arm halts.
                _hx = check_halt_guard(halt, model)
                print(f"   HALT GUARD ({g}): {sum(halt.values())} instance(s) at a halting immediate, "
                      f"{sum(x[3] for x in _hx)} of them credited" + ("" if not halt else
                      " [" + "; ".join(f"{m} {b} x{k}: {w}" for (m, b, w), k in sorted(halt.items())) + "]"))
                if _hx:
                    print(f"⛔ HALT GUARD ({g}): the census would credit instructions the model halts on: "
                          + "; ".join(f"{m} in {b!r} x{k} ({w}; _decide {d})" for m, b, w, k, d in _hx)
                          + f"\n   Nothing written; the partial output is {out_part}. LIMIT: each guard copies a Lean "
                          f"arm's condition (HALT_GUARDS).")
                    return 3
                results[g] = report(f"{g} — {n} ELF x86-64 objects", counts,
                                    model, fh, fns, n, n_sym, mem, msk)
                results[g]["class"] = klass
                # ⛔ D337 NO-POOLING: checked per column, before the document is
                # finished, so a pooled figure never reaches a reader
                why = check_no_pooling(counts, differential_reference(model), results[g])
                if why:
                    print(f"⛔ D337 NO-POOLING ({g}): {why}\n   Nothing written; "
                          f"the partial output is {out_part}.")
                    return 3
            # ⛔ POOLED WITHIN A CLASS AND NEVER ACROSS ONE.
            if klass == "asm" and len(cols) > 1:
                ext_pool = collections.Counter()
                for g in cols:
                    for e, k in results.get(g, {}).get("ext", {}).items():
                        ext_pool[e] += k
                tot = sum(results[g]["total"] for g in cols if g in results)
                cov = sum(results[g]["covered"] for g in cols if g in results)
                sil_n = sum(results[g]["silicon"] for g in cols if g in results)
                vex_n = sum(results[g].get("vex", 0) for g in cols if g in results)
                bnd_n = sum(results[g].get("bound", 0) for g in cols if g in results)
                fh.write(f"\n### The assembly class, pooled\n\n")
                fh.write(f"- **{tot:,} instructions**, covered by the model "
                         f"(differentially tested mnemonics) "
                         f"**{cov:,} ({100.0*cov/tot:.1f}%)**.\n")
                if silicon_of(model):
                    fh.write(f"- ⚙ **Implemented, {SILICON_LABEL}: {sil_n:,} "
                             f"({100.0*sil_n/tot:.2f}%)** — inside the not-covered "
                             f"figure below, never added to the line above (D337).\n")
                if vex_of(model):
                    fh.write(f"- ⚙ **{VEX_LABEL}: {vex_n:,} ({100.0*vex_n/tot:.2f}%)** — inside the "
                             f"not-covered figure below, never added to the line above (D342).\n")
                if bound_of(model):
                    fh.write(f"- ⚙ **Implemented to a BOUND (T-bound, D449): {bnd_n:,} ({100.0*bnd_n/tot:.2f}%)** — inside the "
                             f"not-covered figure below, never added to the line above or to the silicon or VEX line.\n")
                fh.write(f"- ⛔ Pooled ACROSS the codec columns and never with "
                         f"compiler output: the two are different demands, which "
                         f"is why this class exists.\n\n")
                unc = sum(ext_pool.values()) or 1
                fh.write(f"- **Not covered: {unc:,} instructions "
                         f"({100.0*unc/tot:.1f}% of the class)** — this is the "
                         f"P2 demand, and the table below is it, per extension.\n\n")
                fh.write("| bucket | occurrences | share of the class | "
                         "share of the UNCOVERED work |\n|---|---|---|---|\n")
                for e, k in ext_pool.most_common():
                    fh.write(f"| {e} | {k:,} | {100.0*k/tot:.2f}% | "
                             f"{100.0*k/unc:.1f}% |\n")
                results["_asm_pooled"] = dict(total=tot, covered=cov,
                                              pct=100.0*cov/tot,
                                              silicon=sil_n,
                                              silicon_pct=100.0*sil_n/tot,
                                              vex=vex_n, vex_pct=100.0*vex_n/tot,
                                              ext=dict(ext_pool))
        # ── the pre-registered controls, checked in the generated document ──
        # ⭐ Row 292 (D582): the AVX-512 residue, from the same results; a failed identity refuses the run.
        _sec, why = residue_section(results, model)
        if why:
            print(f"⛔ D582 RESIDUE: {why}\n   Nothing written; the partial output is {out_part}.")
            return 3
        fh.write("\n" + _sec)
        fh.write("\n## The controls, and the one that fired\n\n")
        fh.write("Pre-registered before the corpus was downloaded, and riding in "
                 "the same run as the result they license — because a split "
                 "measured with no control is a number with no condition.\n\n")
        fh.write("| column | pre-registered | NAME route | BODY route | verdict |\n")
        fh.write("|---|---|---|---|---|\n")
        ctl = {}
        for g, want in CONTROLS.items():
            r = results.get(g)
            if not r:
                continue
            a = r["attribution"]
            nm = 100.0 * a["name_route_asm"] / (a["total"] or 1)
            bd = 100.0 * a["body_route_asm"] / (a["total"] or 1)
            ok_n = (nm < 1.0) if g == "cc1" else (nm > 5.0)
            ok_b = (bd < 1.0) if g == "cc1" else (bd > 5.0)
            v = ("✅ both routes as pre-registered" if ok_n and ok_b else
                 "⛔ the NAME route is NOT as pre-registered" if ok_b else
                 "⛔ the BODY route is NOT as pre-registered" if ok_n else
                 "⛔ NEITHER route is as pre-registered")
            ctl[g] = dict(name=nm, body=bd, ok_name=ok_n, ok_body=ok_b)
            fh.write(f"| `{g}` | {want} | {nm:.1f}% | {bd:.1f}% | {v} |\n")
        fh.write(CONTROL_VERDICT)
        results["_controls"] = ctl
        json.dump(results, open(out_final + ".json.partial", "w", encoding="utf-8"),
                  indent=1, default=str)
    os.replace(out_part, out_final)
    os.replace(out_final + ".json.partial", out_final + ".json")
    print(f"wrote {args.out}")
    for g, r in results.items():
        if g.startswith("_"):
            continue
        a = r["attribution"]
        print(f"  {g:18s} {r['total']:>12,} insns  covered {r['covered']:>10,} "
              f"{r['pct']:5.1f}%  silicon {r['silicon']:>7,}  "
              f"hand-written(name) {100.0*a['name_route_asm']/(a['total'] or 1):5.1f}%  "
              f"(body) {100.0*a['body_route_asm']/(a['total'] or 1):5.1f}%")
    return 0

# ⛔ GUARDED SO THIS FILE CAN BE IMPORTED.  `EXT_SCOPE` — which of the ISA
# buckets the model's state can represent — is read by `p2_roster.py`, and the
# alternative to importing it is a second copy of the partition in the tool that
# prices the gap: the two would agree on the day they were written and diverge
# on the next batch, which is the shape D98 itself was.
if __name__ == "__main__":
    sys.exit(main())
