set -e
for v in "" plant plant-op; do
  python3 mk_evexsh_rows.py ${v:+--$v} > evexsh_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexsh_rows${v:+_$v}.h\"/" evexmov_probe.c > evexsh_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexsh_probe${v:+_$v} evexsh_probe${v:+_$v}.c evexsh_ops.S
done

