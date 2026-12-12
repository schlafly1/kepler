#!/usr/bin/env bash
# check.sh TAG [PERFILE]: write the Lean batch files for $KEPLER_WORK/TAG and check them, JOBS files at
# a time (default 10; a file needs up to 5 GB).
# Stage 1: every batch theorem (modules under FlyspeckLP/ are also compiled to .olean).
# Stage 2: the files that combine the chunks of a large graph into one theorem.
# Stage 1 runs through `lake lean`, which loads realfp's precompiled checker; plain `lean` would run
# the checker interpreted (several times slower, and it hits the heartbeat limit).
# Rerunnable: a file with a .status in TAG/log is skipped.
. "$(dirname "$0")/env.sh"
OUT=$(realpath "$W/$1"); J=${JOBS:-10}
python3 "$SCRIPTS/lplean.py" "$OUT" ${2:-200} || exit 1
mkdir -p "$OUT/log" "$OUT/olean/FlyspeckLP"
export OUT
cd "$REALFP/RealFPMathlib"
export LP0=$(lake env printenv LEAN_PATH)
export LEANBIN=$(lake env which lean)
TM="wall=%e user=%U sys=%S maxrss_kb=%M"; export TM
one() {
  n=$1; t=${n//\//_}; [ -f "$OUT/log/$t.status" ] && return
  case "$n" in
    FlyspeckLP/G_*)   # combining file: imports the chunk modules; a term proof, no native code
      LEAN_PATH="$LP0:$OUT/olean" /usr/bin/time -f "$TM" -o "$OUT/log/$t.time" \
        "$LEANBIN" --root="$OUT/lean" "$OUT/lean/$n.lean" > "$OUT/log/$t.log" 2>&1; rc=$?;;
    FlyspeckLP/C_*)   # chunk module: check and write the .olean
      /usr/bin/time -f "$TM" -o "$OUT/log/$t.time" \
        lake lean "$OUT/lean/$n.lean" -- --root="$OUT/lean" -o "$OUT/olean/$n.olean" > "$OUT/log/$t.log" 2>&1; rc=$?;;
    *)
      /usr/bin/time -f "$TM" -o "$OUT/log/$t.time" lake lean "$OUT/lean/$n.lean" > "$OUT/log/$t.log" 2>&1; rc=$?;;
  esac
  echo "$n rc=$rc $(tail -1 "$OUT/log/$t.time")" > "$OUT/log/$t.status"
}
export -f one
{
  date +"start %F %T"; t0=$(date +%s)
  xargs -a "$OUT/lean.list" -P "$J" -I{} bash -c 'one {}'
  t1=$(date +%s)
  xargs -a "$OUT/lean.list2" -P "$J" -I{} bash -c 'one {}'
  date +"end %F %T"
  echo "files $(ls "$OUT/log" | grep -c status$)  ok $(cat "$OUT"/log/*.status | grep -c ' rc=0 ')  elapsed $(( $(date +%s) - t0 )) s (stage 1: $(( t1 - t0 )) s)"
  cat "$OUT"/log/*.status | grep -v ' rc=0 ' | head
  cat "$OUT"/log/*.status | awk '{split($3,w,"=");split($4,u,"=");split($5,s,"=");split($6,m,"=");W+=w[2];U+=u[2]+s[2];if(m[2]>M)M=m[2]} END{printf "summed wall %.0f s  cpu %.0f s  max rss %.1f GB\n",W,U,M/1048576}'
  echo "logs with error: $(grep -l 'error' "$OUT"/log/*.log | wc -l)  sorry: $(grep -l sorry "$OUT"/log/*.log | wc -l)"
  echo "per-graph theorems of multi-chunk graphs: $(cat "$OUT"/log/FlyspeckLP_G_*.log 2>/dev/null | grep -c 'depends on axioms')"
} 2>&1 | tee "$OUT/check.log"
cat "$OUT"/log/*.status > "$OUT/check.status"
