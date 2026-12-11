# env.sh: sourced by the other scripts.  Override any of these in the environment.
#   REALFP       checkout of https://github.com/schlafly1/realfp, built (see REPRODUCE.md)
#   FLYSPECK     checkout of https://github.com/flyspeck/flyspeck
#   KEPLER_WORK  working directory for generated files, logs and certificates (several GB)
SCRIPTS=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export INEQ=$(dirname "$SCRIPTS")
export REALFP=${REALFP:-$HOME/realfp}
export FLYSPECK=${FLYSPECK:-$HOME/flyspeck}
export KEPLER_WORK=${KEPLER_WORK:-$INEQ/work}
export PATH=$HOME/.elan/bin:/usr/local/cuda/bin:$PATH
export REALFP_GRID=${REALFP_GRID:-$REALFP/grid/build/realfp-grid}
W=$KEPLER_WORK
[ -x "$REALFP_GRID" ] || { echo "realfp-grid not found at $REALFP_GRID (set REALFP)"; exit 1; }
[ -d "$REALFP/RealFPMathlib" ] || { echo "RealFPMathlib not found under $REALFP (set REALFP)"; exit 1; }
mkdir -p "$W"
