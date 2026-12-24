set -e
for v in "" plant plant-op; do
  python3 mk_ksel_rows.py ${v:+--$v} > ksel_rows${v:+_$v}.h
  sed "s/\"ksel_rows.h\"/\"ksel_rows${v:+_$v}.h\"/" ksel_probe.c > ksel_build${v:+_$v}.c
  gcc -O1 -Wall -o ksel_probe${v:+_$v} ksel_build${v:+_$v}.c ksel_ops.S
done

