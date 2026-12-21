# kepler

## The Kepler conjecture

The Kepler conjecture says that no packing of equal balls in three-dimensional space is denser than the familiar pile of cannonballs, the face-centred cubic packing. Its density is π/√18, about 0.7405. Kepler stated this in 1611, and it stood open for almost four centuries.

## The Hales proof

Thomas Hales, with Samuel Ferguson, announced a proof in 1998. It was published in 2005 and 2006:

- T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185.
- T. C. Hales and S. P. Ferguson, *The Kepler conjecture*, Discrete and Computational Geometry 36 (2006), no. 1.

The proof reduces the conjecture to a finite but very large set of computations. The referees could not check all of it, so Hales started the Flyspeck project to verify the whole proof by computer. Flyspeck was completed in 2014, in the proof assistants HOL Light and Isabelle:

- T. Hales et al., *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2. [arXiv:1501.02155](https://arxiv.org/abs/1501.02155)
- The Flyspeck sources: https://github.com/flyspeck/flyspeck

## This project

The aim of this project is a more accessible proof of the Kepler conjecture: one that can be read, run and checked with modest effort and on ordinary hardware. It follows the Hales proof and builds on Flyspeck.

The work is divided into several projects, each in its own folder. Papers and notes are in `doc`.

| Folder | Content |
|---|---|
| [`inequalities`](inequalities) | the nonlinear inequalities, proved in Lean 4 |
| [`linear_programs`](linear_programs) | a first version of the linear programs: Flyspeck's model, with infeasibility certificates checked in Lean 4 |
| [`formal`](formal) | the Lean 4 project: the statement of the conjecture, the classification of tame graphs, the derivation of the nonlinear inequalities, and the proof of the conjecture from the classification and the nonlinear inequalities, with the linear programs |
| [`doc`](doc) | manuscripts: [`summary`](doc/summary.md), [`inequalities`](doc/inequalities.pdf), [`linear_programs`](doc/linear_programs.pdf), [`tame_graphs`](doc/tame_graphs.pdf) |

## Status

Flyspeck's final theorem says that the Kepler conjecture follows from two computations: the classification of tame graphs and the nonlinear inequalities. That implication is proved in Lean (`Kepler.Sample.kepler_conjecture_of_nonlinear`), and so is the classification. One gap remains: the nonlinear inequalities are proved in Lean file by file, but not yet as one library, so the final theorem `Kepler.kepler_conjecture` still depends on one `sorry`.

The implication has two halves: if the Kepler conjecture fails there is a contravening packing, and there is no contravening packing.

| Part | State in Lean |
|---|---|
| Statement of the Kepler conjecture | stated |
| First half: a counterexample gives a contravening packing (the packing chapter) | proved |
| Second half: no contravening packing, from the nonlinear inequalities and the classification | proved (`no_contravening_of_nonlinear`), with the linear programs of the 19,715 graphs |
| Classification of tame graphs | proved; a 5-hour computation |
| Nonlinear inequalities (541 records) | derived in Lean from 813 statements |
| The 813 statements | proved in Lean file by file (folder `inequalities`); not yet rebuilt as one library |

The proofs by computation use `native_decide`, which trusts compiled code. The definitions were translated from HOL Light and Isabelle by hand or by script and are not proved equivalent to the originals. See [`doc/summary.md`](doc/summary.md) and [`formal/README.md`](formal/README.md).
