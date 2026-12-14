# The nonlinear inequalities

The Hales proof of the Kepler conjecture depends on a list of nonlinear real inequalities in at most six variables. Flyspeck's file `nonlinear/prep.hl` holds 812 preprocessed inequalities that suffice for its theorem `the_nonlinear_inequalities`.

This folder proves all 812 in Lean 4, using the interval-arithmetic tactics of [realfp](https://github.com/schlafly1/realfp). The run took 133 CPU-hours and 13 hours of elapsed time on one workstation.

- Paper: [`../doc/inequalities.pdf`](../doc/inequalities.pdf) (source `inequalities.tex`, Markdown version `inequalities.md`)
- How to rerun it: [`REPRODUCE.md`](REPRODUCE.md)

## Contents

| Folder | Content |
|---|---|
| `lean/` | The result: 812 Lean files, one theorem each. Every file is self-contained apart from its imports of realfp and Mathlib. |
| `constants/` | Enclosures of constants that the derivation of Flyspeck's inequalities from the 812 needs (folder `formal`): one theorem, `c_const1_le : const1 ≤ 0.175479657`, proved with realfp in half a minute. The file is the preamble of `translator/` followed by the theorem; check it with `lake lean` like a file of `lean/`. |
| `translator/` | Python translator from the HOL Light text of `prep.hl` to Lean, and the Lean preamble that defines the Flyspeck functions. |
| `sharp/` | Generator and hand proofs for the five inequalities that are equalities at one point. |
| `scripts/` | Scripts that run the translation, the proof passes and the statistics. |
| `results/` | Logs of the passes and `results.csv`, one row per record (time, memory, boxes, certificate size). |

The Lean files in `lean/` are generated. `translator/` and `sharp/` are the sources, and `scripts/final.sh` checks that they reproduce `lean/` exactly.

The certificates found by the search (1.84 GB) are not stored here. Checking a Lean file runs the search again and then checks its result.

## What is and is not proved

Each theorem in `lean/` is checked by Lean with no `sorry`. Beyond Lean's three standard axioms, 810 of the 812 use `native_decide`, which trusts compiled code for the certificate check.

The Lean statements are a translation of the HOL Light statements. The definitions of the Flyspeck functions in `translator/PrepPreamble.lean` were transcribed, and they have not been proved equivalent to the originals. That link, and the step from these 812 inequalities to the main theorem, are not yet in Lean. The paper's section "What is trusted" gives the details.

## Credits

The inequalities and their definitions come from the Flyspeck project (Thomas Hales and collaborators, MIT license). The method for the sharp inequalities follows Flyspeck's `sharp.hl`.
