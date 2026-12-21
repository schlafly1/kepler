# Reproducing the check of the linear programs

These steps regenerate the 42,501 linear programs and recheck them in Lean. They were run on Linux (Ubuntu 26.04 under WSL 2, aarch64). Nothing in them is specific to WSL or to ARM.

## What you need

| | Used in the reported run | Needed |
|---|---|---|
| CPU | 20 cores | any; time scales with cores, except for the largest graph (31 minutes on one core) |
| RAM | 80 GB | 5 GB for each Lean process (10 at a time in the reported run) |
| Disk | | 9 GB of generated data, plus 8 GB for the Mathlib build |
| Time | 31 minutes of search, 3.5 minutes of Lean checking | |

Software: `git`, `gcc`, GNU `time` at `/usr/bin/time`, Lean's installer `elan`, and a Python 3 with `numpy`, `scipy` (which includes the HiGHS solver) and `swiglpk` (GLPK). No GPU is used.

Versions of the reported run: Lean 4.36.0, Mathlib `fc4f59e` (v4.36.0), realfp `f237f42`, Flyspeck `3294871`, Python 3.14.4, numpy 2.5.5, scipy 1.18.1, swiglpk 5.0.13 (GLPK 5.0). They are also in `results/versions.txt`.

The scripts now need a later realfp than the reported run used: `scripts/lpbranch.py` calls `realfp.lp_solve`, which realfp has from `4422b26` on. The steps below check out that revision. The reported run has not been repeated with it.

## 1. Install Lean

    curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

## 2. Get the three repositories

    git clone https://github.com/schlafly1/kepler
    git clone https://github.com/schlafly1/realfp
    git clone https://github.com/flyspeck/flyspeck
    (cd realfp && git checkout 4422b26)
    (cd flyspeck && git checkout 3294871)

From Flyspeck, only `formal_lp/glpk/head.mod`, `formal_lp/glpk/body.mod` and `formal_graph/archive/string_archive.txt` are read.

## 3. Build realfp

    cd realfp/RealFPMathlib
    lake exe cache get             # prebuilt Mathlib
    lake build                     # a few minutes

## 4. Python packages

    python3 -m venv lpvenv
    lpvenv/bin/pip install numpy scipy swiglpk

## 5. Set the environment

    export REALFP=/path/to/realfp
    export FLYSPECK=/path/to/flyspeck
    export KEPLER_WORK=/path/to/work     # generated data, Lean files, logs
    export PY=/path/to/lpvenv/bin/python
    cd kepler/linear_programs/scripts

`KEPLER_WORK` defaults to `linear_programs/work`, which git ignores. Put it on a local Linux file system, not on a Windows drive mounted in WSL.

## 6. The sample (10 seconds)

    cd $REALFP/RealFPMathlib
    lake lean /path/to/kepler/linear_programs/sample/sample.lean

This checks the five linear programs of one graph from the files in `sample/`. It prints the five checked bounds (all negative) and the axioms of the theorem: the three standard ones and one `native_decide` axiom. Lake also repeats some warnings from realfp's own build; they are not about the sample. Run Lean through `lake lean` as shown: with `lake env lean` the compiled checker is not loaded.

## 7. A small run (2 minutes)

    cd /path/to/kepler/linear_programs/scripts
    JOBS=4 bash run.sh test --only 100414090850,164470574315,156458513362
    JOBS=4 bash check.sh test

The first command should end with `leaves 287  stuck 0`, the second with `files 4  ok 4` and `logs with error: 0  sorry: 0`. The second graph has 281 leaves in two chunks, so this also exercises the step that combines chunks into one theorem.

## 8. The constants (10 seconds)

    bash const.sh

It regenerates `Constants.lean`, reports that it is identical to `lean/Constants.lean`, checks it in Lean and lists the axioms of the four enclosure theorems (standard axioms only).

## 9. The full run (31 minutes)

    bash run.sh full

`JOBS` sets the number of processes (default 18). The last lines should read

    graphs 19715  solves 61724  leaves 42501  stuck 0  own-solve 195  ...

`own-solve` counts the leaves that are infeasible even without the row `main`: the search then has no dual vector, and realfp's tool computes the certificate. The output is in `$KEPLER_WORK/full`: `graphs/` (the linear programs and certificates, 5.7 GB), `tree/` (the case trees) and `summary.jsonl`.

The search is deterministic in its structure, but it depends on floating-point results of GLPK and HiGHS: with other versions a borderline case may be split differently, which changes the number of leaves and not the validity of the result.

## 10. The Lean check (3.5 minutes with 10 processes)

    bash check.sh full

`JOBS` sets the number of Lean processes (default 10, 5 GB each). The summary should read

    files 225  ok 225  ...
    logs with error: 0  sorry: 0
    per-graph theorems of multi-chunk graphs: 6

The Lean files are in `$KEPLER_WORK/full/lean`, their logs in `log/`. `lean.index` lists, for each batch theorem, its file, graph, chunk and number of linear programs. The script skips files that already have a `.status` in `log/`; delete it to check a file again.

## 11. A negative test

    bash negtest.sh full 100414090850

It reverses the order of the certificates of one graph and confirms that Lean rejects the batch.

## 12. Statistics

    python3 stats.py $KEPLER_WORK/full

prints the number of leaves and tree nodes, the distribution of the checked margins and the largest graphs. Compare with the paper and with `results/`.
