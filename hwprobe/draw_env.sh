# hwprobe/draw_env.sh — D617 (row 332): the probe workflow at another DRAW of every set's random values, without an edit to its steps.
#
# hwprobe.yml names this file in BASH_ENV when it is dispatched with a draw that is not 0, so the bash of every later step reads it first. From then on
# `python3 mk_<set>_rows.py ...` is `python3 redraw.py $DRAW mk_<set>_rows.py ...` wherever the call asks for ROWS. What asks for something else is left as it is:
# a self-test, the assembly, the byte list, the pins, a population, a summary. At draw 0 the workflow does not name this file, and nothing is different.
python3() {
  local f="${1##*/}" a
  case "$f" in
    mk_*_rows.py) ;;
    *) command python3 "$@"; return ;;
  esac
  case "${2-}" in --asm|--bytes|--anchors|--population|--check-population|--summary) command python3 "$@"; return ;; esac
  for a in "$@"; do
    if [ "$a" = --selftest ]; then command python3 "$@"; return; fi
  done
  shift
  command python3 "$(dirname "$BASH_ENV")/redraw.py" "${DRAW:?draw_env.sh is named and no DRAW is set}" "$f" "$@"
}
