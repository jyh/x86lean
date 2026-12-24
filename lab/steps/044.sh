set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexshrot_rows.py ${v:+--$v} > evexshrot_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexshrot_rows${v:+_$v}.h\"/" evexmov_probe.c > evexshrot_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexshrot_probe${v:+_$v} evexshrot_probe${v:+_$v}.c evexshrot_ops.S
done

