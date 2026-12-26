# Verifying the proof

The times marked "measured" are from one workstation (20 Arm cores, 80 GB, one NVIDIA GPU
with 24 GB, Ubuntu under WSL 2), unless another machine is named.

The fast level was run there once from a fresh clone, with `REALFP_GRID_CHECK=iv-gpu JOBS=12`:
5 h 54 min in all (17 min for the Mathlib binaries, 5 h 36 min for the build), 33 CPU-hours,
at most 47 GB of memory in one process, no error, no certificate searched for again.

Since that run the two slowest parts were divided so that Lean runs them in parallel: the
enumeration of tame graphs (4 modules then, 65 now) and the derivation of the 541 records
(`Gamma4` and `Gamma8`, an hour each then, now 16 and 8 files). The fast level was then run
again from a fresh clone (21 December 2026, `REALFP_GRID_CHECK=iv-gpu GPU_JOBS=12`):
2 h 27 min for the build after the Mathlib binaries (7 min), 35 CPU-hours, at most 22 GB in
one process, no error, no certificate searched for again. The enumeration, the derivation
and the implication took 85 min on the 20 cores, the inequality modules 62 min with 12
processes. The slowest modules were a slice of the enumeration (66 min, with 20 processes
at once) and an inequality module (55 min). In that run the certificates were a local copy,
not the download: the repository was private then, so the download step was not tested.

A third run from a fresh clone (22 December 2026, `REALFP_GRID_CHECK=iv-gpu GPU_JOBS=12`)
used the certificate archive of the `ineq-certs` release, downloaded in a browser and given to
`verify_fast.sh` by path: its SHA-256 matched `data/ineq_certs.sha256`, and all 982
certificates were accepted, none searched for again. 2 h 51 min in all: 26 min for the
Mathlib binaries and unpacking the stored data, 2 h 25 min for the build, 35 CPU-hours (user
time; another 9 hours of system time), at most 23 GB in one process, no error. The
enumeration, the derivation and the implication took 84 min on the 20 cores, the inequality
modules 60 min with 12 processes.

There are three levels.

| Level | What it does | Time |
|---|---|---|
| Quick | Lean checks the whole proof except the enumeration of tame graphs, from the stored data | 1.5 to 2 hours with a GPU (not measured as one run) |
| Fast | Lean checks the whole proof, from the stored data | 2 h 25 to 2 h 27 min for the build with a GPU (measured twice, 20 cores; about 2 h 50 min in all from a fresh clone; 6 hours before the parts were divided); about 7 hours without a GPU (from the parts) |
| Slow | the stored data and the generated files are made again, then Lean checks the whole proof | 7 h 02 min with a GPU (measured, 20 cores; `scripts/rebuild_slow.sh`) |

In all three, Lean compiles and checks every proof. "Stored data" means the outputs of two
searches: the case trees of the linear programs (`data/lp_trees.tar.xz`, 22 MB, in the
repository) and the certificates of the nonlinear inequalities (`kepler-ineq-certs.tar.xz`,
165 MB, a release file). The searches are not trusted: Lean checks every tree and every
certificate. The quick and fast levels skip the searches, not the checks.

One hour is not reachable at present on 20 cores. The enumeration of tame graphs is 12
CPU-hours with nothing to store, and the derivation of Flyspeck's records from the prepared
inequalities is 10 CPU-hours; the inequality modules take an hour on one GPU.

## What you need

| | |
|---|---|
| System | **Linux** or **Windows 11 with WSL 2**. Native Windows is not supported: Lean 4 + Mathlib with `realfp`'s native C/CUDA FFI (`cc`/`gcc`/`clang`, `dlopen`) and the bash verification scripts require a Linux environment. Not tested on macOS |
| CPU, memory | Any 64-bit CPU; **48 to 64 GB RAM recommended**, or **32 GB RAM with at least 16 GB of swap**. The largest single Lean process peaks around 22 GB (`Gamma4_6` and the largest inequality module). That is one process; several Lean processes run at once, so the total is larger. A 20-worker fast run on a machine with 122 GiB peaked at 71.6 GiB in all. On WSL with 49 GiB, 8 workers finished cleanly in 3 h 56 min with no swap, while forcing 20 workers filled the 48 GiB of RAM and all 16 GiB of swap. More cores help up to about 20 when RAM permits; `verify_fast.sh` inspects `/proc/meminfo` and caps parallel `JOBS` automatically (all cores on 64+ GiB, up to 8 on 48–63 GiB, up to 4 on 30–47 GiB, up to 2 below 30 GiB) so it stays fast on large machines while still running on smaller ones |
| Disk | 25 GB: Mathlib (8 GB), the build (6 GB), the certificates (3.4 GB unpacked) |
| Software | `git`, `curl`, `tar`, `xz`, `sha256sum`, a **C compiler** (`cc`, `gcc`, or `clang`, e.g. `sudo apt install build-essential` on Ubuntu—required by `realfp`'s C FFI), `python3`, and Lean's installer `elan`. `verify_fast.sh` checks for all of these before starting |
| GPU & CUDA | Optional: an NVIDIA GPU for the faster `iv-gpu` checker. **The CUDA compiler (`nvcc`) is not required for Fast or Quick verification**: `realfp` loads `libcuda.so.1` (from the NVIDIA driver, including Windows's driver under WSL 2) and `libnvrtc.so` (from CUDA's NVRTC runtime package) at runtime. `nvcc` is only needed for Slow Step 2 if you build `realfp-grid` with CUDA |

### WSL 2 memory note (optional)

Editing `.wslconfig` is **not necessary**—`verify_fast.sh` detects WSL's available RAM and lowers parallel `JOBS` automatically. However, Windows caps WSL 2 at 50% of host RAM by default (for example, ~31 GiB on a 64 GB PC). If you want more headroom or faster parallel builds on a 64 GB Windows machine, create or edit `C:\Users\<you>\.wslconfig` on Windows:

    [wsl2]
    memory=48GB
    swap=16GB

Then restart WSL from Windows PowerShell or Command Prompt with `wsl --shutdown`.

Install Lean's installer:

    curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

The Lean version (4.36.0) is selected by `formal/lean-toolchain` and downloaded on first use.

## Fast

    git clone https://github.com/schlafly1/kepler
    cd kepler/formal
    bash scripts/verify_fast.sh

The script

1. gets the Mathlib binaries (`lake exe cache get`);
2. unpacks the case trees of the linear programs into `data/lp_trees`;
3. downloads the certificates of the inequalities, compares the SHA-256 with
   `data/ineq_certs.sha256`, and unpacks them into `data/ineq_certs` (if you have the archive
   already, give its path: `bash scripts/verify_fast.sh /path/kepler-ineq-certs.tar.xz`).
   If the plain download fails, `scripts/download_ineq_certs.sh` tries again through the
   GitHub API with a login (`GH_TOKEN` or `GITHUB_TOKEN`, the GitHub CLI, or a stored git
   credential for `https://github.com`); otherwise download the archive in a browser from the
   `ineq-certs` release and give its path as above;
4. builds everything (`lake build Kepler`), with the log in `verify.log`. With `iv-gpu` this is
   three builds: the parts that do not use the GPU on all cores, then the inequality modules
   with a limited number of processes, then the rest;
5. prints the axioms of `Kepler.kepler_conjecture`.

It ends with

    No sorryAx: the proof is complete.

or with an error. The parts and their times, measured separately:

| Part | Time | Notes |
|---|---|---|
| Classification of tame graphs (`KeplerTameCheck`) | 12 CPU-hours in 65 modules; the slowest 66 min | 41 slices of the pentagon run, 16 of the hexagon run, 7 of the quadrilateral run, with 20 processes at once; as 4 modules, the pentagon run took 5 h 35 min |
| Nonlinear inequalities, 813 modules (`KeplerIneq/PrepLib`) | 1 h with `iv-gpu` (measured, 12 processes) | see "The checker" |
| Derivation of Flyspeck's 541 records (`KeplerIneq/Derive`) | 10 CPU-hours; the slowest file 31 min | `Gamma4` in 16 files, `Gamma8` in 8, with 20 processes at once |
| The implication (`KeplerSample`), with the linear programs | about 10 to 15 min | the linear programs take 3 min |

On 20 cores the classification, the derivation and the implication together took 85 min; the
inequality modules then took 62 min.

### The checker of the inequalities

Each of the 810 records with a certificate is closed by realfp's tactic `interval_grid`, which
reads the certificate and checks it. The environment variable `REALFP_GRID_CHECK` selects the
checker. If you do not set it, `verify_fast.sh` probes for a CUDA GPU (`libcuda.so.1` and
`libnvrtc.so`) and defaults to `iv-gpu` when available, or falls back to `iv-tape` on CPU. Set
`REALFP_GRID_CHECK=iv-tape` to force CPU checking without the GPU axiom.

| `REALFP_GRID_CHECK` | Runs on | Adds to the axioms | Time for the 813 modules |
|---|---|---|---|
| `iv-tape` | CPU, C code for the interval evaluations | nothing | 5 h 10 min for the 813 modules alone (measured: 10 Lean processes on 20 cores, 85 CPU-hours, 17 GB; other builds were running, so it is an upper bound). On another machine the full fast build took 7 h 52 min (20-core ARM workstation, `JOBS=6`, before the slow parts were divided) |
| `iv-gpu` | CUDA GPU | `RealFP.Grid.VPure.gpu_tape_batch_trusted` | 1 h (measured) |
| `cpu` | CPU, a C checker | nothing | 4.5 h in an earlier run of the separate files |
| `lean` | CPU, pure Lean | nothing (no C or CUDA kernels when paired with `IV64_BACKEND=pure`) | multi-day (not yet measured end-to-end) |

With `iv-gpu` the script builds the inequality modules with a limited number of Lean processes
at a time, so that the GPU memory is not exhausted by the CUDA contexts of the large splits
(12 fitted in 24 GB). Unless `GPU_JOBS` is set, the number is chosen from the GPU memory of
device 0: 4 when the GPU has 24 GiB or more (or the size cannot be read), 2 when it has 12 to
23 GiB (for example a 16 GB RTX 4080 SUPER), and 1 below 12 GiB. It is also capped by the
RAM-based job limit. Four concurrent GPU workers can oversubscribe a 16 GB card: on one such
card a run with 4 GPU workers filled the GPU memory, one check failed, and four large splits
stayed busy for more than a day. The other parts use the RAM-based job count. `GPU_JOBS=n`
changes the number. `JOBS=n` limits the whole build instead, as one build. For example:

    REALFP_GRID_CHECK=iv-gpu GPU_JOBS=12 bash scripts/verify_fast.sh

To check the inequalities in pure Lean without any C or CUDA kernels (still compiled via
`native_decide`, so `#print axioms` shows the same standard + `native_decide` axioms as `iv-tape`,
with no GPU axiom):

    IV64_BACKEND=pure REALFP_GRID_CHECK=lean bash scripts/verify_fast.sh

Lake does not rebuild a module because an environment variable changed. To check again with
another checker, delete `.lake/build/lib/lean/KeplerIneq/PrepLib` and
`.lake/build/ir/KeplerIneq/PrepLib` first. `#print axioms` shows whether the GPU axiom is used;
it cannot tell the CPU checkers apart.

All certificates should be found in `data/ineq_certs`. If one is not, `interval_grid` searches
for it again; that needs realfp's search tool (see "Slow"), and the script reports it.

## Quick

    TARGET=Kepler.Reduction bash scripts/verify_fast.sh

`Kepler/Reduction.lean` proves

    theorem Kepler.kepler_conjecture_of_classification
        (hclass : Tame.TameClassification) : KeplerConjecture

This is the whole proof with the classification of tame graphs as a hypothesis: the nonlinear
inequalities, the linear programs and the implication are checked, and the enumeration of tame
graphs is not run. About 2 hours with `iv-gpu`. The script prints the axioms only for the
default target; for this one:

    printf 'import Kepler.Reduction\n#print axioms Kepler.kepler_conjecture_of_classification\n' > /tmp/ax.lean
    lake lean /tmp/ax.lean

## What the axioms should be

`Kepler.kepler_conjecture` depends on

* `propext`, `Classical.choice`, `Quot.sound`, the three standard axioms of Lean;
* axioms named `..._native.native_decide...`: computations that ran as compiled code and that
  the kernel did not replay, 1,171 in all. There are 65 for the classification, 3 for the archive of graphs,
  18 for the linear programs, and 1,085 for the nonlinear inequalities;
* with `iv-gpu` only, `RealFP.Grid.VPure.gpu_tape_batch_trusted`: the results of the GPU are
  trusted.

It must not depend on `sorryAx`. To see that no source file uses `sorry` as a term:

    grep -rnw sorry --include=*.lean Kepler* TameProofs* | grep -v '`sorry`'

(the matches that remain, if any, are in comments).

## Slow: making the stored data and the generated files again

Each step below replaces something that the fast level takes as given. They are independent.
Steps 1 and 2 are the searches. Steps 3 to 5 regenerate Lean files from the Flyspeck sources;
they need a checkout of Flyspeck:

    git clone https://github.com/flyspeck/flyspeck && (cd flyspeck && git checkout 3294871)

After any of them, run the fast level again. `git status` shows what changed; steps 3 to 5
should change nothing.

`scripts/rebuild_slow.sh FLYSPECK` runs all of them in one go, in the order 3, 4, 5, 1, 2, and
ends with the check of the whole proof (step 2 is a build with an empty certificate cache). Set
`PYTHON` to a python with numpy and scipy. Times, logs, the new trees and a new certificate
archive go to `rebuild/`.

Measured (23 December 2026, fresh clone, the workstation above, `iv-gpu`): 7 h 02 min in all,
66 CPU-hours (user time; another 3 hours of system time), at most 22 GB in one process, no
error. Mathlib binaries and `lp_serve` 7 min; steps 3 to 5 under a minute, no file changed;
step 1, 23 min for all 19,715 graphs, with trees identical to the stored ones (only the bytes
of `data/lp_trees.tar.xz` differ); step 2, 6 h 29 min: the parts that do not use the GPU
84 min, then the 813 inequality modules with 4 processes 5 h 05 min, in which all 982
certificates were searched for and checked. The axioms were those of the fast level.

### 1. The case trees of the linear programs (about 30 minutes)

Needs `numpy` and `scipy` (the solver HiGHS).

    lake build lp_serve
    python3 scripts/lp_search.py --serve .lake/build/bin/lp_serve \
        --realfp .lake/packages/realfp_mathlib/lp --out OUT --jobs 18 all
    python3 scripts/lp_search.py --serve .lake/build/bin/lp_serve \
        --realfp .lake/packages/realfp_mathlib/lp --out OUT --jobs 18 \
        --mode hint --max-cases 400000 2 421 685
    python3 scripts/lp_shrink.py .lake/build/bin/lp_serve OUT/trees SHORT 8
    python3 scripts/lp_pack.py SHORT
    tar -cJf data/lp_trees.tar.xz -C data lp_trees

The three graphs of the second command are those that the first leaves open. The new trees
need not be the same as the stored ones; `lp_pack.py` rewrites the modules that check them.

### 2. The certificates of the nonlinear inequalities (about 6 hours with a GPU)

Build realfp's search tool, at the commit that `lakefile.toml` names:

    git clone https://github.com/schlafly1/realfp
    (cd realfp && git checkout cea1a2f && grid/build.sh)      # with CUDA if nvcc is on the PATH
    export REALFP_GRID=$PWD/realfp/grid/build/realfp-grid

Then build with an empty cache:

    cd kepler/formal
    mkdir -p data/ineq_certs && rm -f data/ineq_certs/*
    REALFP_GRID_CHECK=iv-gpu bash scripts/verify_fast.sh

`interval_grid` finds no certificate, runs the search for each record, stores the certificate
in `data/ineq_certs`, and checks it. The search of the hardest records uses the GPU; without
one it takes several times longer. Measured on a DGX Spark with `JOBS=8`, `iv-gpu` and
`realfp-grid`, this made all 982 certificates again in 5 h 45 min, with a peak of 41.9 GiB of
memory. (In that run 17 large splits, `P_ZTGIJCF4_*`, failed their checks because the GPU ran
out of memory for CUDA contexts; the script now uses 4 Lean processes with `iv-gpu`.) The
earlier search in the separate files took about 13 hours (`../inequalities/REPRODUCE.md`,
passes A and B and the sharp records).

### 3. The statements of the nonlinear inequalities

    python3 scripts/mk_nonlinear.py FLYSPECK KeplerIneq     # Functions.lean, Records.lean: the 541 records
    python3 scripts/mk_prep.py ../inequalities KeplerIneq   # PrepDefs.lean, Prep.lean: the 812 statements
    python3 scripts/mk_prep_lib.py ../inequalities KeplerIneq/PrepLib   # the 813 proof modules
    python3 scripts/mk_derive.py KeplerIneq                 # the generated part of KeplerIneq/Derive
    python3 scripts/mk_all.py .                             # KeplerIneq/Derive/All.lean

`bash scripts/check_generated.sh` runs the last four and reports whether any generated file
differs from the one in the repository (a minute; needs python3 and git, not Lean).

The 812 files of `../inequalities/lean` are themselves translated from Flyspeck's `prep.hl`
(`../inequalities/REPRODUCE.md`, step 6); five of them, the sharp records, have proofs written
by hand.

### 4. The archive of tame graphs

    python3 scripts/mk_archive.py FLYSPECK KeplerTame/Archive
    python3 scripts/cmp_archive.py FLYSPECK KeplerTame/Archive

### 5. The cases of the inequality `ox3q1h`

`scripts/gen_ox.py` wrote `KeplerSample/Ox3q1h.lean` (the cover of a domain by 46 cases).
Run it as `python3 scripts/gen_ox.py`; it finds the files from its own place. Not run again since.

### What is not made again

The proofs written by hand (`KeplerTame`, `TameProofs`, `KeplerSample`, the hand-written part
of `KeplerIneq/Derive`) and the translated definitions are the sources. Mathlib is taken as
binaries; `lake build` without `lake exe cache get` compiles it (several hours).

## Known problems

* `lake build` can use much memory when many inequality modules run at once; the largest
  certificate needs about 22 GB in one process. Lower `JOBS` if the machine runs out.
* Before it was divided into 16 files, `KeplerIneq.Derive.Gamma4` peaked at about 39 to 42 GiB of memory in one process, and a full
  `iv-tape` fast build on a 128 GB ARM workstation peaked at 46.2 GiB. A WSL 2 VM with 31 GiB
  of RAM and 8 GiB of swap killed `Gamma4` for lack of memory. Until the divided build is
  measured on such a machine, use 48 to 64 GB of RAM, or 32 GB with at least 16 GB of swap.
* With `iv-gpu`, too many processes for the GPU memory make a check fail. Run the script
  again with a smaller `GPU_JOBS`: what was built is kept.

On a machine with little RAM or little GPU memory:

    JOBS=2 bash scripts/verify_fast.sh
    GPU_JOBS=1 bash scripts/verify_fast.sh
    GPU_JOBS=2 bash scripts/verify_fast.sh
    REALFP_GRID_CHECK=iv-tape bash scripts/verify_fast.sh

`JOBS=2` builds everything with 2 Lean processes, which also limits how many GPU checks run
at once. `GPU_JOBS=1` or `GPU_JOBS=2` limits only the inequality modules. If the GPU memory is
very small, `REALFP_GRID_CHECK=iv-tape` checks the certificates on the CPU and does not use
the GPU. A failed or stopped run can be started again: what was built is kept.
