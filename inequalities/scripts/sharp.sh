#!/usr/bin/env bash
# sharp.sh [NAME...]: generate and check the sharp records (default: all five), one at a time.
# Each is proved by monotonicity near the point of equality, an exact identity at that point, and
# interval_grid on the rest of the domain (see ../sharp/sharp_gen.py).  The largest needs about 18 GB.
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
[ $# -gt 0 ] || set -- p_GRKIBMP_B_V2 p_OMKYNLT_3336871894 p_TSKAJXY_RIBCYXU_sharp p_TSKAJXY_IYOUOBF_sharp_v2 p_QZECFIC_wt0_corner
: > "$W/sharp.list"
for n in "$@"; do
  python3 "$INEQ/sharp/sharp_gen.py" "$n" || exit 1
  echo "$n" >> "$W/sharp.list"; rm -f "$W/out/sharp/$n.status"
done
SRC=$W/sharp CACHE=$W/cache/sharp bash "$SCRIPTS/run.sh" sharp "${TIMEOUT:-5400}" 1 "$W/sharp.list"
