set -e
for v in "" plant plant-fault plant-op; do
  python3 mk_evexkst_rows.py ${v:+--$v} > evexkst_rows${v:+_$v}.h
  sed "s/\"evexkst_rows.h\"/\"evexkst_rows${v:+_$v}.h\"/" evexkst_probe.c > evexkst_build${v:+_$v}.c
  gcc -O1 -Wall -o evexkst_probe${v:+_$v} evexkst_build${v:+_$v}.c evexkst_ops.S
done

