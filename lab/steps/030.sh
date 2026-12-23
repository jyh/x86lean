set -e
for v in "" plant plant-op; do
  python3 mk_evexs_rows.py ${v:+--$v} > evexs_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexs_rows${v:+_$v}.h\"/" evexmov_probe.c > evexs_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexs_probe${v:+_$v} evexs_probe${v:+_$v}.c evexs_ops.S
done

