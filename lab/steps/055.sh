set -e
for v in "" plant plant-op; do
  python3 mk_evexkc_rows.py ${v:+--$v} > evexkc_rows${v:+_$v}.h
  sed "s/\"evexkf_rows.h\"/\"evexkc_rows${v:+_$v}.h\"/" evexkf_probe.c > evexkc_build${v:+_$v}.c
  gcc -O1 -Wall -DKF_ECX7 -o evexkc_probe${v:+_$v} evexkc_build${v:+_$v}.c evexkc_ops.S
done

