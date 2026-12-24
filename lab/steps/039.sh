set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexvnni_rows.py ${v:+--$v} > evexvnni_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexvnni_rows${v:+_$v}.h\"/" evexmov_probe.c > evexvnni_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexvnni_probe${v:+_$v} evexvnni_probe${v:+_$v}.c evexvnni_ops.S
done

