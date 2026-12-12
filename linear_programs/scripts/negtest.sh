#!/usr/bin/env bash
# negtest.sh TAG ID: Lean must reject the batch of graph ID when its certificates are put in reverse
# order.  ID must be a graph with at least two leaves in one chunk (e.g. 100414090850).
. "$(dirname "$0")/env.sh"
OUT=$W/$1; G=$2; N=$OUT/neg; mkdir -p "$N"
python3 - "$OUT/graphs/$G.c000.certs" "$N/bad.certs" <<'PY'
import sys
t = open(sys.argv[1]).read().split('realfp-lpf-cert 1\n')[1:]
assert len(t) > 1, 'need a graph with at least two leaves'
open(sys.argv[2], 'w').write(''.join('realfp-lpf-cert 1\n' + b for b in reversed(t)))
PY
cat > "$N/neg.lean" <<LEAN
import RealFPMathlib.LP.BatchTactic
open RealFP.LP.F
def L : Array IntLP := IntLP.parseMany (include_str "../graphs/$G.c000.lps")
theorem T : ∀ D ∈ L, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
  realfp_lp (cert := "bad.certs")
LEAN
cd "$REALFP/RealFPMathlib"
lake lean "$N/neg.lean" > "$N/neg.log" 2>&1; rc=$?
grep "neg.lean.*error" "$N/neg.log" | cut -c1-300
[ $rc -ne 0 ] && echo "rejected, as it should be (rc=$rc)" || { echo "NOT REJECTED"; exit 1; }
