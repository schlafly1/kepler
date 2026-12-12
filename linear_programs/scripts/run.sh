#!/usr/bin/env bash
# run.sh TAG [lprun.py options]: search, exact LP data and certificates.  Output in $KEPLER_WORK/TAG.
#   bash run.sh full                 all 19,715 graphs (JOBS processes, default 18)
#   bash run.sh test --limit 30      the first 30 graphs of the archive
. "$(dirname "$0")/env.sh"
TAG=$1; shift
OUT=$W/$TAG
[ -e "$OUT/summary.jsonl" ] && { echo "$OUT already has results; remove it or use another TAG"; exit 1; }
mkdir -p "$OUT"
{
  date +"start %F %T"
  /usr/bin/time -f "wall=%e user=%U sys=%S maxrss_kb=%M" $PY "$SCRIPTS/lprun.py" "$OUT" --jobs ${JOBS:-18} "$@"
  date +"end %F %T"
  du -sh "$OUT/graphs"
} 2>&1 | tee "$OUT/run.log"
