set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexdown_rows.py ${v:+--$v} > evexdown_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexdown_rows${v:+_$v}.h\"/" evexmov_probe.c > evexdown_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexdown_probe${v:+_$v} evexdown_probe${v:+_$v}.c evexdown_ops.S
done

