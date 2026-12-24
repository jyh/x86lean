set -e
for v in "" plant plant-op; do
  python3 mk_evexpmovx_rows.py ${v:+--$v} > evexpmovx_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexpmovx_rows${v:+_$v}.h\"/" evexmov_probe.c > evexpmovx_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexpmovx_probe${v:+_$v} evexpmovx_probe${v:+_$v}.c evexpmovx_ops.S
done

