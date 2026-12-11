#!/usr/bin/env bash
# fix.sh: QZECFIC wt0 sqrt8.  The statement has a term with weight 0 whose other factor is singular at a corner;
# mul_zero and zero_mul are added to the simp set so that the term disappears before the search.
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
n=p_QZECFIC_wt0_sqrt8
mkdir -p "$W/fix"
sed 's/simp only \[unit6,/simp only [mul_zero, zero_mul, unit6,/' "$W/prep/$n.lean" > "$W/fix/$n.lean"
[ "$(grep -c 'mul_zero, zero_mul' "$W/fix/$n.lean")" = 1 ] || { echo "patch did not apply"; exit 1; }
echo $n > "$W/fix.list"
rm -f "$W/out/fix/$n.status"
SRC=$W/fix bash "$SCRIPTS/run.sh" fix 1800 1 "$W/fix.list"
