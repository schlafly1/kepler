#!/usr/bin/env bash
# rebuild_slow.sh FLYSPECK
#
# The slow verification (../VERIFY.md, "Slow"): make the stored data and the generated files
# again, then build and check the whole proof in Lean.  Run it in a fresh clone; it changes the
# working tree, and `git status` afterwards shows what was made differently.
#
#   FLYSPECK   a checkout of https://github.com/flyspeck/flyspeck at commit 3294871
#
# Steps, in this order:
#   3. the statements of the nonlinear inequalities (mk_nonlinear.py, then check_generated.sh)
#   4. the archive of tame graphs (mk_archive.py, cmp_archive.py)
#   5. the cases of ox3q1h (gen_ox.py)
#   1. the case trees of the linear programs (lp_search.py, lp_shrink.py, lp_pack.py)
#   2. the certificates of the nonlinear inequalities: realfp's search tool is built from the
#      pinned realfp, and verify_fast.sh is run with an empty certificate cache, so that Lean
#      searches for every certificate, stores it, checks it, and then checks the whole proof.
# Steps 3 to 5 should change no file.  The new trees and certificates need not equal the stored
# ones; Lean checks them.
#
# Not made again: the hand-written proofs, the 812 translated files of ../inequalities/lean
# (see ../inequalities/REPRODUCE.md), and Mathlib (taken as binaries).
#
# Environment:
#   PYTHON       python with numpy and scipy, for the search of the linear programs (default python3)
#   LP_JOBS      processes for the search of the linear programs (default: cores - 2)
#   REALFP_GRID  realfp's search tool; built from .lake/packages/realfp_mathlib/grid if unset
#   REALFP_GRID_CHECK, JOBS, GPU_JOBS   passed to verify_fast.sh
# Output: rebuild/ (logs, the new trees, times.txt, kepler-ineq-certs.tar.xz of the new
# certificates); data/lp_trees.tar.xz and the generated Lean files are replaced in place.
set -euo pipefail
FLYSPECK=$(cd "${1:?usage: rebuild_slow.sh FLYSPECK}" && pwd)
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH=$HOME/.elan/bin:$PATH
PYTHON=${PYTHON:-python3}
LP_JOBS=${LP_JOBS:-$(( $(nproc) > 3 ? $(nproc) - 2 : 1 ))}
R=$PWD/rebuild
mkdir -p "$R"
: > "$R/times.txt"

[ "$(git -C "$FLYSPECK" rev-parse --short=7 HEAD 2>/dev/null)" = 3294871 ] ||
  echo "warning: $FLYSPECK is not at Flyspeck commit 3294871"
"$PYTHON" -c 'import numpy, scipy' 2>/dev/null ||
  { echo "error: $PYTHON has no numpy/scipy (set PYTHON)"; exit 1; }

T0=$(date +%s)
step() {   # step NAME: start a timed step
  [ -n "${SNAME:-}" ] && endstep
  SNAME=$1; SSTART=$(date +%s)
  echo; echo "=== $(date +'%F %T') $SNAME"
}
endstep() {
  local s=$(( $(date +%s) - SSTART ))
  printf '%-48s %3d h %02d min\n' "$SNAME" $((s / 3600)) $((s % 3600 / 60)) | tee -a "$R/times.txt"
  SNAME=""
}
changed() {   # changed PATH...: files under PATH that differ from the commit
  { git diff --name-only HEAD -- "$@"; git ls-files --others --exclude-standard -- "$@"; } | sort -u
}

step "Mathlib binaries, lp_serve"
lake exe cache get
lake build lp_serve

step "3. statements of the inequalities"
"$PYTHON" scripts/mk_nonlinear.py "$FLYSPECK" KeplerIneq
bash scripts/check_generated.sh || true

step "4. archive of tame graphs"
"$PYTHON" scripts/mk_archive.py "$FLYSPECK" KeplerTame/Archive
"$PYTHON" scripts/cmp_archive.py "$FLYSPECK" KeplerTame/Archive

step "5. cases of ox3q1h"
"$PYTHON" scripts/gen_ox.py
endstep

c=$(changed KeplerIneq KeplerIneq.lean KeplerTameCheck KeplerTame/Archive KeplerSample/Ox3q1h.lean)
if [ -n "$c" ]; then
  echo "$c" > "$R/generated_changed.txt"
  echo "NOTE: steps 3-5 changed $(echo "$c" | wc -l) file(s); see rebuild/generated_changed.txt"
else
  echo "steps 3-5: no generated file changed"
fi

step "1. case trees of the linear programs"
LP=.lake/packages/realfp_mathlib/lp
rm -rf "$R/lp" "$R/lp_short"
"$PYTHON" scripts/lp_search.py --serve .lake/build/bin/lp_serve --realfp $LP --out "$R/lp" \
  --jobs "$LP_JOBS" all > "$R/lp_search.log" 2>&1
"$PYTHON" scripts/lp_search.py --serve .lake/build/bin/lp_serve --realfp $LP --out "$R/lp" \
  --jobs "$LP_JOBS" --mode hint --max-cases 400000 2 421 685 > "$R/lp_search_hint.log" 2>&1
"$PYTHON" scripts/lp_shrink.py .lake/build/bin/lp_serve "$R/lp/trees" "$R/lp_short" "$LP_JOBS" \
  > "$R/lp_shrink.log" 2>&1
echo "trees: $(ls "$R/lp_short" | grep -c '\.tree$')"
"$PYTHON" scripts/lp_pack.py "$R/lp_short"
tar -cJf data/lp_trees.tar.xz -C data lp_trees

step "2a. realfp search tool"
if [ -z "${REALFP_GRID:-}" ]; then
  bash .lake/packages/realfp_mathlib/grid/build.sh > "$R/grid_build.log" 2>&1
  export REALFP_GRID=$PWD/.lake/packages/realfp_mathlib/grid/build/realfp-grid
fi
export REALFP_GRID
echo "REALFP_GRID=$REALFP_GRID"

step "2b. certificates searched, then the whole proof checked"
rm -rf data/ineq_certs && mkdir -p data/ineq_certs
bash scripts/verify_fast.sh 2>&1 | tee "$R/verify.out"
grep -q "No sorryAx" "$R/verify.out" || { echo "REBUILD FAILED: see rebuild/verify.out"; exit 1; }
endstep

echo "certificates made: $(ls data/ineq_certs | grep -c '\.cert$')" | tee -a "$R/times.txt"
tar -cJf "$R/kepler-ineq-certs.tar.xz" -C data ineq_certs
s=$(( $(date +%s) - T0 ))
printf '%-48s %3d h %02d min\n' "total" $((s / 3600)) $((s % 3600 / 60)) | tee -a "$R/times.txt"
echo; echo "files that differ from the commit:"; git status --short -- . ':!rebuild' | head -50
