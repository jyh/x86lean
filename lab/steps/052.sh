set -e
for v in "" plant plant-op; do
  python3 mk_evexer_rows.py ${v:+--$v} > evexer_rows${v:+_$v}.h
  sed -e "s/\"evexfp_rows.h\"/\"evexer_rows${v:+_$v}.h\"/" \
      -e "s/sigaction(SIGILL, &sa, 0) != 0)/sigaction(SIGILL, \&sa, 0) != 0 || sigaction(SIGFPE, \&sa, 0) != 0)/" \
      evexfp_probe.c > evexer_probe${v:+_$v}.c
  grep -q 'sigaction(SIGFPE' evexer_probe${v:+_$v}.c
  gcc -O1 -Wall -o evexer_probe${v:+_$v} evexer_probe${v:+_$v}.c evexer_ops.S
done

