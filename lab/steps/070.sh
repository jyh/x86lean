set -e
for s in vexfp fma evexk; do
  if [ $s = evexk ] && [ "$EVEXMOV" != present ]; then echo "designed $s: NOT RUN, no AVX-512 on this processor"; continue; fi
  for v in "" _plant; do
    python3 redesign.py $s ${v:+--plant} > designed_$s$v.h
    sed "s/\"${s}_rows.h\"/\"designed_$s$v.h\"/" ${s}_probe.c > designed_$s$v.c
    grep -q "\"designed_$s$v.h\"" designed_$s$v.c
    gcc -O1 -Wall -o designed_$s$v designed_$s$v.c ${s}_ops.S
  done
  n=$(python3 redesign.py $s --rows)
  p=$(python3 redesign.py $s | grep -oE '"[a-z0-9_]+_d0"' | head -1 | tr -d '"')
  set +e
  ./designed_$s > designed_$s.out; rc=$?
  ./designed_${s}_plant > designed_${s}_plant.out; rp=$?
  set -e
  grep -E '^DIFF|^REFUSED' designed_$s.out || true
  echo "designed $s rc=$rc (want 0) · rows the tool derives: ${n:-NONE} · $(tail -1 designed_$s.out) · plant ($p) rc=$rp (want 1)"
  test "$rc" = 0
  test -n "$n"
  grep -q "^rows $n disagreements 0" designed_$s.out
  test "$rp" = 1
  test "$(grep -c '^DIFF' designed_${s}_plant.out)" = 1
  grep -q "^DIFF $p " designed_${s}_plant.out
done

