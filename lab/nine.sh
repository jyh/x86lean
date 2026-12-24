#!/bin/bash
# The nine probe programs of hwprobe.yml that runs 51433381598 and 51437563220 left out, each static, beside its plant. The build lines are the workflow's, with -static.
set -eu
cd hwprobe; mkdir -p ../programs
for s in "" b c d e f; do
  o=mmxsil_probe${s:+_$s}; d=${s:+-DSET$(echo $s | tr a-f A-F)}; h=mmxsil_rows${s:+_$s}
  python3 mk_mmxsil_rows.py ${s:+--set-$s} > $h.h; python3 mk_mmxsil_rows.py ${s:+--set-$s} --plant > ${h}_plant.h
  cc -static -O1 -Wall $d -o ../programs/$o mmxsil_probe.c; cc -static -O1 -Wall $d -DPLANT -o ../programs/${o}_plant mmxsil_probe.c
done
for s in vexfp fma evexk; do
  for v in "" _plant; do
    python3 redesign.py $s ${v:+--plant} > designed_$s$v.h
    sed "s/\"${s}_rows.h\"/\"designed_$s$v.h\"/" ${s}_probe.c > designed_$s$v.c; grep -q "\"designed_$s$v.h\"" designed_$s$v.c
    gcc -static -O1 -Wall -o ../programs/designed_$s$v designed_$s$v.c ${s}_ops.S
  done
  echo "designed_$s $(python3 redesign.py $s --rows)" >> ../programs/ROWS
done
file ../programs/* | grep -c 'statically linked'; ls ../programs
