set -e
python3 mk_evexbound_rows.py > evexbound_rows.h
python3 mk_evexbound_rows.py --plant-op > evexbound_rows_plant-op.h
gcc -O1 -Wall -o evexbound_probe evexbound_probe.c evexbound_ops.S
sed 's/"evexbound_rows.h"/"evexbound_rows_plant-op.h"/' evexbound_probe.c > evexbound_probe_plant-op.c
gcc -O1 -Wall -o evexbound_probe_plant-op evexbound_probe_plant-op.c evexbound_ops.S

