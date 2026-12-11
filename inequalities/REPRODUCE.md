# Reproducing the proof of the nonlinear inequalities

These steps rebuild and recheck the 812 Lean theorems in `lean/`. They were run on Linux (Ubuntu 26.04 under WSL 2, aarch64). Nothing in them is specific to WSL or to ARM.

## What you need

| | Used in the reported run | Needed |
|---|---|---|
| CPU | 20 cores | any; time scales with cores |
| RAM | 80 GB | 24 GB for the largest record, 20 GB for four small ones at a time |
| GPU | NVIDIA, 24 GB, CUDA 13.1 | optional (see step 9) |
| Disk | | 15 GB: Mathlib build, 2 GB of certificates, logs |
| Time | 13 h, then 4.5 h for the CPU replay | |

Software: `git`, `gcc`, `python3` (standard library only), GNU `time` at `/usr/bin/time`, and Lean's installer `elan`. For the GPU, the CUDA toolkit with `nvcc` on the `PATH`.

Versions of the reported run: Lean 4.36.0, Mathlib `fc4f59e` (v4.36.0), realfp `95ae5a2`, Flyspeck `3294871`.

## 1. Install Lean

    curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

The Lean version itself is selected by realfp's `lean-toolchain` file and is downloaded on first use.

## 2. Get the three repositories

    git clone https://github.com/schlafly1/kepler
    git clone https://github.com/schlafly1/realfp
    git clone https://github.com/flyspeck/flyspeck
    (cd realfp && git checkout 95ae5a2)
    (cd flyspeck && git checkout 3294871)

Only `text_formalization/nonlinear/prep.hl` is read from Flyspeck.

## 3. Build realfp

    cd realfp
    grid/build.sh                  # search tool: grid/build/realfp-grid (with CUDA if nvcc is found)
    grid/build/realfp-grid info    # lists the engines: cpu-fp64, and gpu-fp64 if CUDA was found
    cd RealFPMathlib
    lake exe cache get             # prebuilt Mathlib
    lake build                     # a few minutes, about 8 GB

## 4. Set the environment

    export REALFP=/path/to/realfp
    export FLYSPECK=/path/to/flyspeck
    export KEPLER_WORK=/path/to/work     # generated files, logs, certificates
    cd kepler/inequalities/scripts

`KEPLER_WORK` defaults to `inequalities/work`, which git ignores. Put it on a local Linux file system, not on a Windows drive mounted in WSL.

Every script below is rerunnable. `run.sh` skips a record that already has a `.status` file in `$KEPLER_WORK/out/TAG/`; delete that file to run the record again.

## 5. Smoke test (1 minute)

    bash smoke.sh

It checks three records of `lean/` and prints a line `NAME rc=0 ...` for each, then their axioms. If this works, the setup is right.

## 6. Translate (10 seconds)

    bash translate.sh

This writes the 812 Lean files to `$KEPLER_WORK/prep` and the list of names to `$KEPLER_WORK/all.list`. Expected output: `812 records; 812 translated; 5 of them Sharp`.

## 7. Pass A: all records (6.6 h)

    bash passA.sh            # 4 records at a time, 600 s limit each

Optional arguments: `passA.sh JOBS TIMEOUT`. Progress is in `$KEPLER_WORK/passA.log`, one line per finished record.

Expected at the end: 753 proved, 53 with `rc=124` (timeout) and 6 with `rc=1`. On other hardware the split between proved and timed out will differ; pass B picks up whatever timed out.

The 6 failures are expected. They are the records of steps 9 and 10:
`p_QZECFIC_wt0_sqrt8`, `p_GRKIBMP_B_V2`, `p_OMKYNLT_3336871894`, `p_TSKAJXY_RIBCYXU_sharp`, `p_TSKAJXY_IYOUOBF_sharp_v2`, `p_QZECFIC_wt0_corner`.

## 8. Pass B: the timeouts (6.5 h)

    bash passB.sh            # 1 record at a time, 3600 s limit each

Expected: all proved. The largest record, `p_IXPOTPA_split_0_2`, takes 27 minutes and 22 GB.

Without a GPU these records take longer. Raise the limit: `bash passB.sh 1 14400`.

## 9. The zero-term record (10 seconds)

    bash fix.sh

Expected: `p_QZECFIC_wt0_sqrt8 rc=0`.

## 10. The five sharp records (1 hour)

    bash sharp.sh

It generates the five Lean files in `$KEPLER_WORK/sharp` and checks them one at a time. Expected: five lines with `rc=0`. `p_QZECFIC_wt0_corner` takes about 30 minutes and 18 GB.

To run one record: `bash sharp.sh p_GRKIBMP_B_V2`.

## 11. Assemble and compare

    bash final.sh

It writes the final file of each record, with `#print axioms` appended, to `$KEPLER_WORK/final`. Expected:

    final: sharp=5 fix=1 prep=806 certificates=...
    final/ is identical to the committed lean/ directory

## 12. Pass C: CPU-only replay (4.5 h)

    bash passC.sh            # 4 records at a time, 7200 s limit each

Every final file is checked again from the saved certificates, with the certificate checker forced to the CPU. No search runs. Expected:

    proved: 812
    logs with sorry: 0; with error: 0; with gpu_check_trusted: 0; axioms printed: 812

The axioms of each theorem are at the end of `$KEPLER_WORK/out/C/NAME.log`. They should be `propext`, `Classical.choice`, `Quot.sound` and axioms named `NAME._native.native_decide...`.

## 13. Statistics

    bash collect.sh          # $KEPLER_WORK/results.csv and a summary
    bash sysinfo.sh          # hardware and versions

`python3 stats.py` alone prints the summary of the committed `results/results.csv`.

## Running without a GPU

Set `NOGPU=1 CHECK=cpu` before the passes. The search and the check then run on the CPU only, so pass C adds nothing. This was not timed for the full list. The 68 records that used the GPU in the reported run hold 71% of all boxes, so expect pass B to take several times longer.

## Checking one record directly

Any file of `lean/` can be checked on its own:

    cd $REALFP/RealFPMathlib
    REALFP_GRID=$REALFP/grid/build/realfp-grid lake lean /path/to/kepler/inequalities/lean/p_2125338128.lean

## Known problems

- Right after `lake build`, the first parallel `lake lean` can fail with "no such file or directory". Rerun the record.
- Once, a record started in parallel with three others hung without using CPU time until its limit. Delete its `.status` file and rerun it.
- A first GPU search of a long expression spends about three minutes compiling its kernel. The kernels are cached in `~/.cache/realfp-grid`.
