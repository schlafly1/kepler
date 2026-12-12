#!/usr/bin/env bash
# const.sh: regenerate lean/Constants.lean from the intervals of lpexact.py, compare it with the
# committed file, and check it in Lean (the enclosures of pi, sqrt 8, sol0 and rho218).
. "$(dirname "$0")/env.sh"
$PY "$SCRIPTS/lpconst.py" "$W/Constants.lean" || exit 1
diff -q "$W/Constants.lean" "$LPDIR/lean/Constants.lean" && echo "Constants.lean: identical to lean/Constants.lean"
cd "$REALFP/RealFPMathlib"
lake lean "$W/Constants.lean" > "$W/Constants.log" 2>&1; echo "rc=$?"
grep "depends on axioms" "$W/Constants.log"
grep -c "Constants.lean.*error" "$W/Constants.log" | sed 's/^/errors: /'
