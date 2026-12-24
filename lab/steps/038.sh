set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexblk_rows.py ${v:+--$v} > evexblk_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexblk_rows${v:+_$v}.h\"/" evexmov_probe.c > evexblk_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexblk_probe${v:+_$v} evexblk_probe${v:+_$v}.c evexblk_ops.S
done

