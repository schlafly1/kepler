#!/usr/bin/env bash
# verify_fast.sh [CERT_ARCHIVE]
#
# The fast verification: build the whole proof in Lean from the sources of this repository and the
# stored data (the case trees of the linear programs and the certificates of the nonlinear
# inequalities).  Nothing is searched for; Lean checks everything.  See ../VERIFY.md.
#
# CERT_ARCHIVE: kepler-ineq-certs.tar.xz, if already downloaded.  Otherwise it is fetched from
# $CERT_URL, or by scripts/download_ineq_certs.sh, which tries the public release URL and then
# the GitHub API with a login.  Environment:
#   REALFP_GRID_CHECK  checker of the certificates of the inequalities: iv-gpu (CUDA GPU; adds one
#                      axiom), iv-tape (CPU), or lean (pure Lean; pair with IV64_BACKEND=pure for no
#                      C or CUDA kernels).  Default: iv-gpu if a CUDA GPU and libnvrtc are detected,
#                      otherwise iv-tape.  See VERIFY.md.
#   JOBS               Lean processes at a time, for the whole build (default: chosen from RAM,
#                      all cores on 64+ GiB machines, 8 on 48-63 GiB, 4 on 30-47 GiB, 2 below
#                      30 GiB)
#   GPU_JOBS           with iv-gpu and no explicit JOBS: Lean processes at a time for the
#                      inequality modules, which share the GPU memory (default: chosen from the
#                      GPU memory of device 0, 4 on 24+ GiB or if unknown, 2 on 12-23 GiB, 1
#                      below 12 GiB; capped by the RAM-based job limit).  The rest of the proof
#                      is built first.
#   TARGET             what to build (default: Kepler, the whole proof)
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH=$HOME/.elan/bin:$PATH
TARGET=${TARGET:-Kepler}
USER_GPU_JOBS=${GPU_JOBS:-}
USER_JOBS=${JOBS:-}

# Preflight: check required tools (Lean, C compiler for realfp's FFI, and standard archive tools).
missing=()
for cmd in git curl tar xz sha256sum python3; do
  command -v "$cmd" >/dev/null 2>&1 || missing+=("$cmd")
done
if ! command -v lake >/dev/null 2>&1; then
  missing+=("lake (install elan: https://elan.lean-lang.org)")
fi
cc_found=""
if [ -n "${CC:-}" ] && command -v "$CC" >/dev/null 2>&1; then
  cc_found=$CC
else
  for c in cc gcc clang; do
    if command -v "$c" >/dev/null 2>&1; then
      cc_found=$c
      break
    fi
  done
fi
if [ -z "$cc_found" ]; then
  missing+=("C compiler (cc, gcc, or clang; e.g. sudo apt install build-essential)")
fi
if [ ${#missing[@]} -gt 0 ]; then
  echo "error: missing required tool(s):" >&2
  for m in "${missing[@]}"; do
    echo "  - $m" >&2
  done
  exit 1
fi

# Detect CPU cores and memory (Linux / WSL 2).
ncpu=$(nproc 2>/dev/null || echo 4)
mem_gib=""
swap_gib=""
if [ -r /proc/meminfo ]; then
  mem_kb=$(awk '/^MemTotal:/ {print $2}' /proc/meminfo)
  swap_kb=$(awk '/^SwapTotal:/ {print $2}' /proc/meminfo)
  if [ -n "$mem_kb" ]; then
    mem_gib=$(( (mem_kb + 524288) / 1048576 ))
  fi
  if [ -n "$swap_kb" ]; then
    swap_gib=$(( (swap_kb + 524288) / 1048576 ))
  fi
fi

auto_jobs=""
mem_note=""
if [ -n "$mem_gib" ]; then
  if [ "$mem_gib" -ge 64 ]; then
    auto_jobs=""
  elif [ "$mem_gib" -ge 48 ]; then
    auto_jobs=$(( ncpu < 8 ? ncpu : 8 ))
  elif [ "$mem_gib" -ge 30 ]; then
    auto_jobs=$(( ncpu < 4 ? ncpu : 4 ))
    if [ $(( mem_gib + ${swap_gib:-0} )) -lt 40 ]; then
      mem_note="note: ${mem_gib} GiB RAM + ${swap_gib:-0} GiB swap; the largest single Lean process peaks around 22 GB, so adding swap (or raising WSL memory in .wslconfig) helps prevent OOM."
    fi
  else
    auto_jobs=$(( ncpu < 2 ? ncpu : 2 ))
    mem_note="warning: only ${mem_gib} GiB RAM (${swap_gib:-0} GiB swap); the largest single Lean process peaks around 22 GB, so 32+ GiB RAM with swap (or 48-64 GiB RAM) is recommended."
  fi
fi

# Detect CUDA GPU + libnvrtc the same way realfp's grid_gpu.c loads them at runtime.
gpu_probe=$(python3 - <<'PY'
import ctypes, os
for v in ("RFG_NO_GPU", "REALFP_NO_GPU"):
    val = os.environ.get(v, "")
    if val and val != "0":
        print("no:disabled")
        raise SystemExit(0)
hc = None
for name in ("libcuda.so.1", "libcuda.so"):
    try:
        hc = ctypes.CDLL(name)
        break
    except OSError:
        pass
if hc is None:
    print("no:no-cuda-driver")
    raise SystemExit(0)
try:
    if hc.cuInit(0) != 0:
        print("no:cuInit-failed")
        raise SystemExit(0)
    cnt = ctypes.c_int(0)
    if hc.cuDeviceGetCount(ctypes.byref(cnt)) != 0 or cnt.value < 1:
        print("no:no-gpu-device")
        raise SystemExit(0)
except Exception:
    print("no:cuda-probe-failed")
    raise SystemExit(0)
env = os.environ.get("REALFP_NVRTC", "")
nv_names = [n for n in (
    env,
    "libnvrtc.so", "libnvrtc.so.13", "libnvrtc.so.12",
    "/usr/local/cuda/lib64/libnvrtc.so",
    "/usr/local/cuda/lib64/libnvrtc.so.13",
    "/usr/local/cuda/lib64/libnvrtc.so.12",
) if n]
hn = None
for name in nv_names:
    try:
        hn = ctypes.CDLL(name)
        break
    except OSError:
        pass
if hn is None:
    print("no:no-nvrtc")
    raise SystemExit(0)
vram = "?"
try:
    dev = ctypes.c_int(0)
    hc.cuDeviceGet.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int]
    hc.cuDeviceGet.restype = ctypes.c_int
    if hc.cuDeviceGet(ctypes.byref(dev), 0) == 0:
        nbytes = 0
        fn = getattr(hc, "cuDeviceTotalMem_v2", None)
        if fn is not None:
            total = ctypes.c_size_t(0)
            fn.argtypes = [ctypes.POINTER(ctypes.c_size_t), ctypes.c_int]
            fn.restype = ctypes.c_int
            if fn(ctypes.byref(total), dev.value) == 0:
                nbytes = total.value
        if nbytes == 0:
            fn = getattr(hc, "cuDeviceTotalMem", None)
            if fn is not None:
                total32 = ctypes.c_uint(0)
                fn.argtypes = [ctypes.POINTER(ctypes.c_uint), ctypes.c_int]
                fn.restype = ctypes.c_int
                if fn(ctypes.byref(total32), dev.value) == 0:
                    nbytes = total32.value
        if nbytes > 0:
            vram = str((nbytes + (1 << 29)) >> 30)
except Exception:
    vram = "?"
print(f"yes:{cnt.value}:{vram}")
PY
)

if [ -z "${REALFP_GRID_CHECK:-}" ]; then
  if [[ "$gpu_probe" == yes:* ]]; then
    export REALFP_GRID_CHECK=iv-gpu
  else
    export REALFP_GRID_CHECK=iv-tape
  fi
else
  export REALFP_GRID_CHECK
fi

# GPU memory of device 0, from the probe (yes:<count>:<GiB>, or ? if it could not be read).
gpu_vram_gib=""
if [[ "$gpu_probe" == yes:*:* ]]; then
  gpu_vram_gib=${gpu_probe##*:}
fi
# GPU_JOBS: an explicit value wins; otherwise choose from the GPU memory.
if [ -n "$USER_GPU_JOBS" ]; then
  GPU_JOBS=$USER_GPU_JOBS
else
  GPU_JOBS=4
  if [[ "$gpu_vram_gib" =~ ^[0-9]+$ ]]; then
    if [ "$gpu_vram_gib" -lt 12 ]; then
      GPU_JOBS=1
    elif [ "$gpu_vram_gib" -lt 24 ]; then
      GPU_JOBS=2
    fi
  fi
fi
gpu_vram_text="${gpu_vram_gib:-unknown}"
[ "$gpu_vram_text" = "?" ] && gpu_vram_text="unknown"
[[ "$gpu_vram_text" =~ ^[0-9]+$ ]] && gpu_vram_text="$gpu_vram_text GiB"

echo "== system: ${ncpu} CPUs, ${mem_gib:-?} GiB RAM (+ ${swap_gib:-?} GiB swap), C compiler ${cc_found}, GPU probe ${gpu_probe}, GPU VRAM ${gpu_vram_text}, GPU_JOBS ${GPU_JOBS}${USER_GPU_JOBS:+ (set by GPU_JOBS)}"
if [ -n "$mem_note" ]; then
  echo "$mem_note"
fi
if [ "$REALFP_GRID_CHECK" = iv-tape ] && [ "$gpu_probe" = "no:no-nvrtc" ]; then
  echo "note: CUDA GPU detected, but libnvrtc.so was not found; falling back to CPU checker iv-tape."
  echo "      Install CUDA's NVRTC library (or set REALFP_NVRTC=/path/to/libnvrtc.so) to use iv-gpu."
elif [ "$REALFP_GRID_CHECK" = iv-gpu ] && [[ "$gpu_probe" != yes:* ]]; then
  echo "warning: REALFP_GRID_CHECK=iv-gpu was requested, but GPU probe reported ${gpu_probe}; realfp will fall back to CPU if CUDA/NVRTC cannot be loaded."
fi

if [ "${VERIFY_PREFLIGHT_ONLY:-0}" = "1" ]; then
  echo "preflight: REALFP_GRID_CHECK=$REALFP_GRID_CHECK USER_JOBS=${USER_JOBS:-<unset>} auto_jobs=${auto_jobs:-all} GPU_VRAM=${gpu_vram_gib:-unknown} GPU_JOBS=$GPU_JOBS${USER_GPU_JOBS:+ (set by GPU_JOBS)}"
  exit 0
fi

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

echo "== build $TARGET (checker of the inequalities: $REALFP_GRID_CHECK${IV64_BACKEND:+, IV64_BACKEND=$IV64_BACKEND})"
date +"start %F %T"
: > verify.log
build() {   # build JOBS TARGET...: the number of Lean processes ("" for all cores), then the targets
  local jobs=$1; shift
  echo "-- $(date +%T) lake build $*${jobs:+ ($jobs processes)}"
  ( [ -z "$jobs" ] || export LEAN_NUM_THREADS=$jobs
    lake build "$@" 2>&1 | tee -a verify.log | grep -E "^(✖|error)|Build completed|interval_grid: .*searching" || true )
  tail -1 verify.log | grep -q "Build completed successfully" || { echo "BUILD FAILED: see verify.log"; exit 1; }
}
if [ -z "$USER_JOBS" ] && [ "$REALFP_GRID_CHECK" = iv-gpu ] && { [ "$TARGET" = Kepler ] || [ "$TARGET" = Kepler.Reduction ]; }; then
  # first what does not use the GPU, with the RAM-appropriate core count; then the inequality modules
  first="KeplerIneq.Derive.All KeplerSample.EdgeModelProof"
  [ "$TARGET" = Kepler ] && first="KeplerTameCheck $first"
  eff_gpu_jobs=$GPU_JOBS
  if [ -n "$auto_jobs" ] && [ "$auto_jobs" -lt "$eff_gpu_jobs" ]; then
    eff_gpu_jobs=$auto_jobs
  fi
  build "$auto_jobs" $first
  build "$eff_gpu_jobs" KeplerIneq.PrepLib.All
  build "$auto_jobs" $TARGET
else
  eff_jobs=${USER_JOBS:-$auto_jobs}
  build "$eff_jobs" $TARGET
fi
date +"end %F %T"
if grep -q "realfp-grid: OK" verify.log; then
  echo "note: $(grep 'realfp-grid: OK' verify.log | grep -o '[0-9a-f]\{16\}\.cert' | sort -u | wc -l) certificate(s) were not in data/ineq_certs and were searched for again"
fi

if [ "$TARGET" = Kepler ]; then
  echo "== axioms"
  lake lean PrintAxioms.lean 2>&1 | python3 scripts/axioms_summary.py
fi
