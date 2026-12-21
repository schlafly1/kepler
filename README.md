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
| [`inequalities`](inequalities) | the nonlinear inequalities, proved in Lean 4 one file at a time: the first form of these proofs, and the search for their certificates |
| [`linear_programs`](linear_programs) | a first version of the linear programs: Flyspeck's model, with infeasibility certificates checked in Lean 4 |
| [`formal`](formal) | the Lean 4 project: the statement of the conjecture, the classification of tame graphs, the derivation of the nonlinear inequalities, and the proof of the conjecture from the classification and the nonlinear inequalities, with the linear programs |
| [`doc`](doc) | manuscripts: [`summary`](doc/summary.md), [`inequalities`](doc/inequalities.pdf), [`linear_programs`](doc/linear_programs.pdf), [`tame_graphs`](doc/tame_graphs.pdf) |

## Status

The Kepler conjecture is a Lean theorem with no hypothesis and no `sorry`: `Kepler.kepler_conjecture`, in [`formal/Kepler/Skeleton.lean`](formal/Kepler/Skeleton.lean). This is a draft for release: the complete proof has been built on one machine so far.

Flyspeck's final theorem says that the conjecture follows from two computations, the classification of tame graphs and the nonlinear inequalities. All three parts are in Lean.

| Part | State in Lean |
|---|---|
| Statement of the Kepler conjecture | stated |
| The implication, first half: a counterexample gives a contravening packing (the packing chapter) | proved |
| The implication, second half: no contravening packing | proved, with the linear programs of the 19,715 graphs |
| Classification of tame graphs | proved; a computation of 13 CPU-hours, in 57 pieces |
| Nonlinear inequalities (541 records) | proved: derived from 813 statements |
| The 813 statements | proved, by checking certificates (1 hour on a GPU) |

## Verifying

[`formal/VERIFY.md`](formal/VERIFY.md) has the instructions. In short:

    git clone https://github.com/schlafly1/kepler
    cd kepler/formal
    bash scripts/verify_fast.sh

This builds the whole proof in Lean from the sources and the stored search results (a few hours on a 20-core machine; see `formal/VERIFY.md` for what was measured), and prints the axioms of the final theorem. The slow verification makes the stored results and the generated files again.

The proofs by computation use `native_decide`, which trusts compiled code. If the certificates of the inequalities are checked on a GPU, one more axiom says that the GPU's results are trusted. The definitions were translated from HOL Light and Isabelle by hand or by script and are not proved equivalent to the originals. See [`doc/summary.md`](doc/summary.md) and [`formal/README.md`](formal/README.md).

## Licence

MIT ([`LICENSE`](LICENSE)). [`NOTICE.md`](NOTICE.md) lists the work this is translated or derived from: Flyspeck, and the Isabelle development of Bauer and Nipkow.
