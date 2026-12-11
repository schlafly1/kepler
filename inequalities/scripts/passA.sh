#!/usr/bin/env bash
# pass A: all 812 records, 4 at a time, 600 s limit, CPU probe of 5e7 boxes before the GPU search.
# usage: passA.sh [JOBS] [TIMEOUT]
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
(cd "$REALFP" && git log --oneline -1) > "$W/realfp_version.txt"
RFG_FAST_PROBE=50000000 bash "$SCRIPTS/run.sh" A "${2:-600}" "${1:-4}" "$W/all.list" > "$W/passA.log" 2>&1
tail -2 "$W/passA.log"
echo "proved: $(grep -c ' rc=0 ' "$W/passA.log")"; grep ' rc=' "$W/passA.log" | grep -v ' rc=0 ' | cut -c1-120
