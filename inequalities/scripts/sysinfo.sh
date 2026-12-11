#!/usr/bin/env bash
# sysinfo.sh: hardware and software versions
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
lscpu | grep -E 'Model name|^CPU\(s\)|Architecture'
free -g | sed -n 2,3p
uname -r; grep PRETTY /etc/os-release
nvidia-smi --query-gpu=name,memory.total,driver_version --format=csv,noheader 2>/dev/null || echo "no GPU"
(cd "$REALFP" && git log -1 --format='realfp %h %ad' --date=short)
(cd "$REALFP/RealFPMathlib" && lean --version && grep -B6 '"name": "mathlib"' lake-manifest.json | grep rev)
(cd "$FLYSPECK" && git log -1 --format='flyspeck %h %ad' --date=short)
"$REALFP_GRID" --info 2>/dev/null | head -4
