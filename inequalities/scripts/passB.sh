#!/usr/bin/env bash
# pass B: the timeouts of pass A (rc=124), one at a time, 3600 s limit.
# usage: passB.sh [JOBS] [TIMEOUT]
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
grep -h ' rc=124 ' "$W"/out/A/*.status | awk '{print $1}' > "$W/B.list"
echo "$(wc -l < "$W/B.list") records"
RFG_FAST_PROBE=50000000 bash "$SCRIPTS/run.sh" B "${2:-3600}" "${1:-1}" "$W/B.list" > "$W/passB.log" 2>&1
tail -1 "$W/passB.log"
echo "proved: $(grep -c ' rc=0 ' "$W/passB.log")"; grep ' rc=' "$W/passB.log" | grep -v ' rc=0 '
