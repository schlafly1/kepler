#!/usr/bin/env bash
# verify_fast.sh [CERT_ARCHIVE]
#
# The fast verification: build the whole proof in Lean from the sources of this repository and the
# stored data (the case trees of the linear programs and the certificates of the nonlinear
# inequalities).  Nothing is searched for; Lean checks everything.  See ../VERIFY.md.
#
# CERT_ARCHIVE: kepler-ineq-certs.tar.xz, if already downloaded.  Otherwise it is fetched from
# $CERT_URL.  Environment:
#   REALFP_GRID_CHECK  checker of the certificates of the inequalities: iv-tape (CPU, the default
#                      here) or iv-gpu (CUDA GPU; adds one axiom).  See VERIFY.md.
#   JOBS               Lean processes at a time (default: all cores; 4 with iv-gpu)
#   TARGET             what to build (default: Kepler, the whole proof)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH=$HOME/.elan/bin:$PATH
CERT_URL=${CERT_URL:-https://github.com/schlafly1/kepler/releases/download/ineq-certs/kepler-ineq-certs.tar.xz}
export REALFP_GRID_CHECK=${REALFP_GRID_CHECK:-iv-tape}
TARGET=${TARGET:-Kepler}
if [ -n "${JOBS:-}" ]; then export LEAN_NUM_THREADS=$JOBS
elif [ "$REALFP_GRID_CHECK" = iv-gpu ]; then export LEAN_NUM_THREADS=4; fi

echo "== Mathlib binaries"
lake exe cache get

if [ ! -d data/lp_trees ]; then
  echo "== case trees of the linear programs"
  tar -xJf data/lp_trees.tar.xz -C data
fi

if [ ! -d data/ineq_certs ]; then
  echo "== certificates of the nonlinear inequalities"
  A=${1:-}
  if [ -z "$A" ]; then A=data/kepler-ineq-certs.tar.xz; [ -f "$A" ] || curl -L --fail -o "$A" "$CERT_URL"; fi
  want=$(cut -d' ' -f1 data/ineq_certs.sha256); got=$(sha256sum "$A" | cut -d' ' -f1)
  [ "$want" = "$got" ] || { echo "checksum of $A is $got, expected $want"; exit 1; }
  tar -xJf "$A" -C data
fi
n=$(ls data/ineq_certs | grep -c '\.cert$' || true)
echo "certificates: $n"
export REALFP_GRID_CACHE=$PWD/data/ineq_certs

echo "== build $TARGET (checker of the inequalities: $REALFP_GRID_CHECK)"
date +"start %F %T"
lake build $TARGET 2>&1 | tee verify.log | grep -E "^(✖|error)|Build completed|interval_grid: .*searching" || true
date +"end %F %T"
tail -1 verify.log | grep -q "Build completed successfully" || { echo "BUILD FAILED: see verify.log"; exit 1; }
if grep -q "realfp-grid: OK" verify.log; then
  echo "note: $(grep -c 'realfp-grid: OK' verify.log) certificate(s) were not in data/ineq_certs and were searched for again"
fi

if [ "$TARGET" = Kepler ]; then
  echo "== axioms"
  lake lean PrintAxioms.lean 2>&1 | python3 scripts/axioms_summary.py
fi
