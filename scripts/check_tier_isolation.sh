#!/usr/bin/env bash
# NOTHING IN THE MODEL LIBRARY MAY IMPORT THE NATIVE TIER (plan v1 §3.3). The reading is scripts/tier_isolation.py: it reads
# each file's import header and follows it (D760). The prose and CI name this file. --selftest goes through.
set -euo pipefail
exec python3 "$(dirname "$0")/tier_isolation.py" "$@"
