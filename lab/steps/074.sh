set -e
for v in "" plant plant-fault plant-op; do
  python3 mk_evexmovb_rows.py ${v:+--$v} > evexmovb_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexmovb_rows${v:+_$v}.h\"/" evexmov_probe.c > evexmovb_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexmovb_probe${v:+_$v} evexmovb_probe${v:+_$v}.c evexmovb_ops.S
done

