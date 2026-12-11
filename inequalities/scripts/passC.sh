#!/usr/bin/env bash
# pass C: replay all 812 final files from the certificate cache with the CPU checker only (no GPU check, no search).
# usage: passC.sh [JOBS] [TIMEOUT]
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
bash "$SCRIPTS/final.sh"
CHECK=cpu SRC=$W/final CACHE=$W/cache/all bash "$SCRIPTS/run.sh" C "${2:-7200}" "${1:-4}" "$W/all.list" > "$W/passC.log" 2>&1
tail -1 "$W/passC.log"
echo "proved: $(grep -c ' rc=0 ' "$W/passC.log")"; grep ' rc=' "$W/passC.log" | grep -v ' rc=0 '
C=$W/out/C
echo "logs with sorry: $(grep -l sorry "$C"/*.log | wc -l); with error: $(grep -l error "$C"/*.log | wc -l); with gpu_check_trusted: $(grep -l gpu_check_trusted "$C"/*.log | wc -l); axioms printed: $(grep -l 'depends on axioms' "$C"/*.log | wc -l)"
