set -e
for v in "" plant plant-op; do
  python3 mk_kcmp_rows.py ${v:+--$v} > kcmp_rows${v:+_$v}.h
  sed "s/\"kcmp_rows.h\"/\"kcmp_rows${v:+_$v}.h\"/" kcmp_probe.c > kcmp_build${v:+_$v}.c
  gcc -O1 -Wall -o kcmp_probe${v:+_$v} kcmp_build${v:+_$v}.c kcmp_ops.S
done

