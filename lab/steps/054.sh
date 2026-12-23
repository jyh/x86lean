set -e
for v in "" plant plant-op; do
  python3 mk_evexkf_rows.py ${v:+--$v} > evexkf_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexkf_rows${v:+_$v}.h\"/" evexkf_probe.c > evexkf_build${v:+_$v}.c
  gcc -O1 -Wall -o evexkf_probe${v:+_$v} evexkf_build${v:+_$v}.c evexkf_ops.S
done

