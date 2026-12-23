set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexrnd_rows.py ${v:+--$v} > evexrnd_rows${v:+_$v}.h
  sed "s/\"evexfp_rows.h\"/\"evexrnd_rows${v:+_$v}.h\"/" evexfp_probe.c > evexrnd_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexrnd_probe${v:+_$v} evexrnd_probe${v:+_$v}.c evexrnd_ops.S
done

