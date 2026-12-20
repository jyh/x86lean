"""hwprobe/evex_later.py — D595: a mnemonic credited AFTER a silicon set was sealed, and the set that reads it instead.

Sets AV, BW-W, BR, BS, CD and CH take their populations from the census's credit tables, so a new row would join them unasked and change a set that processors have already read (D563).
The sealed sets leave these names out BY THIS TABLE, and each named generator's selftest holds it: a name here is read there, plain, under its modifier and under a mask, or that
selftest is red. A name that no table credits any more is red there too, so the list cannot go stale in silence.

Keys: a Coverage.lean table, or `mask` for the masked register forms with no modifier (set BW-W's population). Values: {mnemonic: the generator that reads it}."""
LATER = {
    "evexBcstTable": {"vpmaxud": "mk_evexmd_rows"},
    "evexSaeTable": {m: "mk_evexrs_rows" for m in ("vreducepd", "vreduceps", "vrndscalepd", "vrndscaleps", "vrangepd", "vrangeps")},
    "evexRndTable": {m: "mk_evexsd_rows" for m in ("vscalefpd", "vscalefps", "vdivps", "vdivpd")},
    "mask": {"vpmaxud": "mk_evexmd_rows"},
}

# ⭐ D596 §6: credited in the register file AFTER set CB was sealed, and run by no committed function plain from xmm or ymm registers 0-15 (set CN drew 17-19 for them). Set CB does not
# grow by these names, and the census, which credits that bucket by set CB's population, does not credit them there. Set CB's selftest holds the list: a name here that a function runs there,
# that nothing credits any more, or that set CB reads, is red.
UNREAD_LOW = {"vrangepd": "no corpus instance in any bucket"}


def later(table):
    """The names a set sealed before them leaves out of `table`."""
    return set(LATER.get(table, {}))


def read_by(generator, table):
    """The names `generator` owes rows for, in `table`."""
    return {m for m, g in LATER.get(table, {}).items() if g == generator}


if __name__ == "__main__":
    import os
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))
    from portable import strict_flags
    strict_flags(__file__)
    print(__doc__)      # a library: each set's own selftest holds its names
