# The linear programs

**This folder is an earlier, separate check.** The theorem `Kepler.kepler_conjecture` of the folder `formal` does not use it: there the linear programs are checked inside the Lean library, from the case trees of `formal/data/lp_trees.tar.xz` (see `formal/VERIFY.md`). This folder is kept as an independent check of the same linear programs with Flyspeck's own model.

The Hales proof of the Kepler conjecture reduces to a finite list of planar graphs, the tame graphs. Flyspeck's archive holds 19,715 of them. Each one is ruled out by linear programming: a linear relaxation of the packing problem on that graph, together with the condition that would make it a counterexample, has no solution. When one linear program is not enough, the case is split and each part is ruled out separately.

This folder generates those linear programs from Flyspeck's own model and checks in Lean 4 that all of them are infeasible, using the certificate checker of [realfp](https://github.com/schlafly1/realfp). There are 42,501 linear programs. The search takes 31 minutes and the Lean check 3 minutes 18 seconds on one workstation.

- Paper: [`../doc/linear_programs.pdf`](../doc/linear_programs.pdf) (source `linear_programs.tex`, Markdown version `linear_programs.md`)
- How to rerun it: [`REPRODUCE.md`](REPRODUCE.md)

## Contents

| Folder | Content |
|---|---|
| `scripts/` | The generator, the search, the Lean file writer and the scripts that run them. |
| `lean/` | `Constants.lean`: Lean proofs that the intervals used for π, √8, sol0 and rho218 contain those constants. |
| `sample/` | One graph in full: its five linear programs, their certificates, its case tree, and the Lean theorem. |
| `results/` | Logs and tables of the reported run, and the case trees of all graphs (`trees.tar.gz`). |

The linear programs themselves (4.7 GB of text) and their certificates (1.2 GB) are not stored here. `scripts/run.sh` regenerates them.

The main scripts:

| Script | Purpose |
|---|---|
| `lpgen.py` | Reads the archive of tame graphs, writes the data file of a case, and lets GLPK instantiate Flyspeck's model. |
| `lpbranch.py` | The case splitting, ported from Flyspeck's `lpproc.ml` and `hard_lp.ml`, and the floating-point solve. |
| `lpexact.py` | Recomputes every row of a linear program in exact rational arithmetic, with intervals for the irrational constants. |
| `lprun.py` | Runs the search for every graph and writes the linear programs and certificates. |
| `lplean.py` | Writes the Lean files. |
| `lpconst.py` | Writes `lean/Constants.lean`. |

## Conversion to realfp

`scripts/lpbranch.py` has been converted to use `realfp.lp_solve` (realfp's in-process floating-point LP solve) instead of calling `scipy.optimize.linprog` directly. It is functionally the same: on the 3-graph test set `100414090850`, `164470574315`, `156458513362` both versions made 559 solves and 287 leaves with 0 stuck, and the `.lps`, `.certs` and tree outputs were byte-for-byte identical. The overhead was about 2% (about 0.45 ms per solve), within run-to-run noise. All LP solving and certificate checking in `linear_programs` now goes through realfp; `swiglpk` is still used, only for parsing GLPK MathProg `.mod` files in `lpgen.py`.

`lpbranch.py` imports `realfp` from the checkout named by `$REALFP` (`$REALFP/python/src`), or from an installed realfp. It needs a realfp that provides `lp_solve` (realfp `main` at `4422b26` or later); the revision `f237f42` named in `REPRODUCE.md` does not.

## What is and is not proved

For every graph there is a Lean theorem, checked with no `sorry`, of this form: every linear program in the graph's list is infeasible, for every choice of real coefficients inside the stated intervals. Beyond Lean's three standard axioms the theorems use `native_decide`, which trusts compiled code for the certificate check.

Three things are not proved in Lean:

- **The link to the true linear programs.** The theorems hold for all data inside the intervals. That the exact Flyspeck linear program lies inside them is established by the generator, in rational interval arithmetic, and not by Lean. Lean proves only the enclosures of the four base constants.
- **The case tree.** That the cases of a graph cover the graph is in the Python search. More than half of the tree nodes also use two deductions from Flyspeck's `hard_lp.ml` that no certificate checks.
- **The geometry.** That each row of a linear program holds for a real packing is Flyspeck's theory, proved in HOL Light.

The paper's section "What is trusted" gives the details.

## Credits

The model of the linear programs, the archive of tame graphs and the branching strategy come from the Flyspeck project (Thomas Hales, Alexey Solovyev and collaborators, MIT license).
