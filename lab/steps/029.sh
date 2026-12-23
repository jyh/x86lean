set -e
for v in "" plant plant-op; do
  python3 mk_evexa_rows.py ${v:+--$v} > evexa_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexa_rows${v:+_$v}.h\"/" evexmov_probe.c > evexa_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexa_probe${v:+_$v} evexa_probe${v:+_$v}.c evexa_ops.S
done

