set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexqmul_rows.py ${v:+--$v} > evexqmul_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexqmul_rows${v:+_$v}.h\"/" evexmov_probe.c > evexqmul_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexqmul_probe${v:+_$v} evexqmul_probe${v:+_$v}.c evexqmul_ops.S
done

