# env.sh: sourced by the other scripts.  Override any of these in the environment.
#   REALFP       checkout of https://github.com/schlafly1/realfp, built (see REPRODUCE.md)
#   FLYSPECK     checkout of https://github.com/flyspeck/flyspeck
#   KEPLER_WORK  working directory for generated LP data, certificates, Lean files and logs (9 GB)
#   PY           a Python 3 with numpy, scipy and swiglpk
SCRIPTS=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export LPDIR=$(dirname "$SCRIPTS")
export REALFP=${REALFP:-$HOME/realfp}
export FLYSPECK=${FLYSPECK:-$HOME/flyspeck}
export KEPLER_WORK=${KEPLER_WORK:-$LPDIR/work}
export PY=${PY:-python3}
export PATH=$HOME/.elan/bin:$PATH
W=$KEPLER_WORK
[ -d "$REALFP/RealFPMathlib" ] || { echo "RealFPMathlib not found under $REALFP (set REALFP)"; exit 1; }
[ -f "$REALFP/lp/realfp_lp.py" ] || { echo "lp/realfp_lp.py not found under $REALFP (set REALFP)"; exit 1; }
[ -f "$FLYSPECK/formal_lp/glpk/head.mod" ] || { echo "formal_lp/glpk/head.mod not found under $FLYSPECK (set FLYSPECK)"; exit 1; }
$PY -c "import numpy, scipy, swiglpk" || { echo "$PY lacks numpy, scipy or swiglpk (set PY)"; exit 1; }
mkdir -p "$W"
