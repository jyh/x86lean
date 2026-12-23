set -e
for v in "" plant plant-fault plant-op; do
  python3 mk_evexmova_rows.py ${v:+--$v} > evexmova_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexmova_rows${v:+_$v}.h\"/" evexmov_probe.c > evexmova_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexmova_probe${v:+_$v} evexmova_probe${v:+_$v}.c evexmova_ops.S
done

