set -e
for v in "" plant plant-k plant-order plant-op; do
  python3 mk_evexvs_rows.py ${v:+--$v} > evexvs_rows${v:+_$v}.h
  sed "s/\"evexvs_rows.h\"/\"evexvs_rows${v:+_$v}.h\"/" evexvs_probe.c > evexvs_build${v:+_$v}.c
  gcc -O1 -Wall -o evexvs_probe${v:+_$v} evexvs_build${v:+_$v}.c evexvs_ops.S
done

