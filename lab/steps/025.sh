set -e
for v in "" plant plant-op; do
  python3 mk_gather_rows.py ${v:+--$v} > gather_rows${v:+_$v}.h
  # ⛔ the template IS gather_probe.c, so its renamed copy must not be: `> gather_probe.c` truncates the input
  # before sed reads it (the first run linked an empty file: "undefined reference to `main'").
  sed "s/\"gather_rows.h\"/\"gather_rows${v:+_$v}.h\"/" gather_probe.c > gather_build${v:+_$v}.c
  gcc -O1 -Wall -o gather_probe${v:+_$v} gather_build${v:+_$v}.c gather_ops.S
done

