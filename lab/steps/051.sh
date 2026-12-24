set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexbcst_rows.py ${v:+--$v} > evexbcst_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexbcst_rows${v:+_$v}.h\"/" evexmov_probe.c > evexbcst_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexbcst_probe${v:+_$v} evexbcst_probe${v:+_$v}.c evexbcst_ops.S
done

