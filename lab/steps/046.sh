set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexgf_rows.py ${v:+--$v} > evexgf_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexgf_rows${v:+_$v}.h\"/" evexmov_probe.c > evexgf_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexgf_probe${v:+_$v} evexgf_probe${v:+_$v}.c evexgf_ops.S
done

