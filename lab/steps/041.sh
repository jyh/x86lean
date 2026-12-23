set -e
for v in "" plant plant-mem plant-op; do
  python3 mk_evexternlog_rows.py ${v:+--$v} > evexternlog_rows${v:+_$v}.h
  sed "s/\"evexmov_rows.h\"/\"evexternlog_rows${v:+_$v}.h\"/" evexmov_probe.c > evexternlog_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexternlog_probe${v:+_$v} evexternlog_probe${v:+_$v}.c evexternlog_ops.S
done

