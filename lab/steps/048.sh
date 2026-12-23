set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexalign_rows.py ${v:+--$v} > evexalign_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexalign_rows${v:+_$v}.h\"/" evexmov_probe.c > evexalign_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexalign_probe${v:+_$v} evexalign_probe${v:+_$v}.c evexalign_ops.S
done

