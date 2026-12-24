set -e
for v in "" plant plant-fault plant-op; do
  python3 mk_evexmov_rows.py ${v:+--$v} > evexmov_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexmov_rows${v:+_$v}.h\"/" evexmov_probe.c > evexmov_build${v:+_$v}.c
  gcc -O1 -Wall -o evexmov_probe${v:+_$v} evexmov_build${v:+_$v}.c evexmov_ops.S
done

