#!/usr/bin/env bash
# run.sh TAG TIMEOUT JOBS LISTFILE     check the records named in LISTFILE, JOBS at a time, TIMEOUT seconds each.
# Lean files are taken from $SRC (default $KEPLER_WORK/prep).  Output in $KEPLER_WORK/out/TAG:
#   NAME.log, and NAME.status = "NAME rc=.. wall=.. user=.. sys=.. maxrss_kb=.."  (user/sys include the search tool)
# env: SRC=dir of Lean files, CACHE=certificate cache (default $KEPLER_WORK/cache/main), CHECK=cpu|gpu|auto,
#      NOGPU=1, and tool variables such as RFG_FAST_PROBE.  Records that already have a .status file are skipped.
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
[ $# -eq 4 ] || { echo "usage: run.sh TAG TIMEOUT JOBS LISTFILE"; exit 1; }
[ -n "$NOGPU" ] && export REALFP_NO_GPU=1
[ -n "$CHECK" ] && export REALFP_GRID_CHECK=$CHECK
export GEN=${SRC:-$W/prep} OUT=$W/out/$1 TO=$2; J=$3; LIST=$(realpath "$4")
export REALFP_GRID_CACHE=${CACHE:-$W/cache/main}
mkdir -p "$OUT" "$REALFP_GRID_CACHE"
cd "$REALFP/RealFPMathlib"
one() {
  n=$1; [ -f "$OUT/$n.status" ] && return
  /usr/bin/time -f "wall=%e user=%U sys=%S maxrss_kb=%M" -o "$OUT/$n.time" timeout -k 5 "$TO" lake lean "$GEN/$n.lean" > "$OUT/$n.log" 2>&1; rc=$?
  echo "$n rc=$rc $(tail -1 "$OUT/$n.time")" > "$OUT/$n.status"
  cat "$OUT/$n.status"
}
export -f one
date +"start %F %T"
xargs -a "$LIST" -P "$J" -I{} bash -c 'one {}'
date +"end %F %T"
echo ALL_DONE $1 $(ls "$OUT" | grep -c 'status$')
