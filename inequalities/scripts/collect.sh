#!/usr/bin/env bash
# collect.sh [TAG...]: per-record table $KEPLER_WORK/results.csv and a summary (default passes: A B fix sharp)
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
python3 "$SCRIPTS/collect.py" "$@" && python3 "$SCRIPTS/stats.py" "$W/results.csv"
