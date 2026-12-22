#!/usr/bin/env bash
# verify_fast.sh [CERT_ARCHIVE]
#
# The fast verification: build the whole proof in Lean from the sources of this repository and the
# stored data (the case trees of the linear programs and the certificates of the nonlinear
# inequalities).  Nothing is searched for; Lean checks everything.  See ../VERIFY.md.
#
# CERT_ARCHIVE: kepler-ineq-certs.tar.xz, if already downloaded.  Otherwise it is fetched from
# $CERT_URL.  If that public URL fails, as it does while the repository is private, it is
# fetched through the GitHub API with the login that git uses for GitHub
# (scripts/download_ineq_certs.sh).  Environment:
#   REALFP_GRID_CHECK  checker of the certificates of the inequalities: iv-tape (CPU, the default
#                      here) or iv-gpu (CUDA GPU; adds one axiom).  See VERIFY.md.
#   JOBS               Lean processes at a time, for the whole build (default: all cores)
#   GPU_JOBS           with iv-gpu and no JOBS: Lean processes at a time for the inequality
#                      modules, which share the GPU memory (default 4).  The rest of the proof
#                      is then built first, with all cores.
#   TARGET             what to build (default: Kepler, the whole proof)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH=$HOME/.elan/bin:$PATH
export REALFP_GRID_CHECK=${REALFP_GRID_CHECK:-iv-tape}
TARGET=${TARGET:-Kepler}
GPU_JOBS=${GPU_JOBS:-4}

echo "== Mathlib binaries"
lake exe cache get

if [ ! -d data/lp_trees ]; then
  echo "== case trees of the linear programs"
  tar -xJf data/lp_trees.tar.xz -C data
fi

if [ ! -d data/ineq_certs ]; then
  echo "== certificates of the nonlinear inequalities"
  A=${1:-}
  if [ -z "$A" ]; then
    A=data/kepler-ineq-certs.tar.xz
    if [ ! -f "$A" ]; then
      if [ -n "${CERT_URL:-}" ]; then
        curl -L --fail -o "$A" "$CERT_URL"
      else
        bash scripts/download_ineq_certs.sh "$A"
      fi
    fi
  fi
  want=$(cut -d' ' -f1 data/ineq_certs.sha256); got=$(sha256sum "$A" | cut -d' ' -f1)
  [ "$want" = "$got" ] || { echo "checksum of $A is $got, expected $want"; exit 1; }
  tar -xJf "$A" -C data
fi
n=$(ls data/ineq_certs | grep -c '\.cert$' || true)
echo "certificates: $n"
export REALFP_GRID_CACHE=$PWD/data/ineq_certs

echo "== build $TARGET (checker of the inequalities: $REALFP_GRID_CHECK)"
date +"start %F %T"
: > verify.log
build() {   # build JOBS TARGET...: the number of Lean processes ("" for all cores), then the targets
  local jobs=$1; shift
  echo "-- $(date +%T) lake build $*${jobs:+ ($jobs processes)}"
  ( [ -z "$jobs" ] || export LEAN_NUM_THREADS=$jobs
    lake build "$@" 2>&1 | tee -a verify.log | grep -E "^(✖|error)|Build completed|interval_grid: .*searching" || true )
  tail -1 verify.log | grep -q "Build completed successfully" || { echo "BUILD FAILED: see verify.log"; exit 1; }
}
if [ -z "${JOBS:-}" ] && [ "$REALFP_GRID_CHECK" = iv-gpu ] && { [ "$TARGET" = Kepler ] || [ "$TARGET" = Kepler.Reduction ]; }; then
  # first what does not use the GPU, with all cores; then the inequality modules, a few at a time
  first="KeplerIneq.Derive.All KeplerSample.EdgeModelProof"
  [ "$TARGET" = Kepler ] && first="KeplerTameCheck $first"
  build "" $first
  build "$GPU_JOBS" KeplerIneq.PrepLib.All
  build "" $TARGET
else
  build "${JOBS:-}" $TARGET
fi
date +"end %F %T"
if grep -q "realfp-grid: OK" verify.log; then
  echo "note: $(grep -c 'realfp-grid: OK' verify.log) certificate(s) were not in data/ineq_certs and were searched for again"
fi

if [ "$TARGET" = Kepler ]; then
  echo "== axioms"
  lake lean PrintAxioms.lean 2>&1 | python3 scripts/axioms_summary.py
fi
