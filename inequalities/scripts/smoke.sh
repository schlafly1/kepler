#!/usr/bin/env bash
# smoke.sh: check three quick records from the committed lean/ directory (about a minute after the first Mathlib load)
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
printf '%s\n' p_2125338128 p_ZTGIJCF0 p_4680581274_delta_issue_cayleyR > "$W/smoke.list"
rm -rf "$W/out/smoke"
SRC=$INEQ/lean CACHE=$W/cache/smoke bash "$SCRIPTS/run.sh" smoke 900 1 "$W/smoke.list"
grep -h -A3 'depends on axioms' "$W"/out/smoke/*.log | cut -c1-200
