# The Kepler conjecture in Lean 4: there is no contravening packing

Roger Schlafly

Draft of 19 December 2026

## Abstract

The formal proof of the Kepler conjecture (Flyspeck) has two halves. The first
reduces the conjecture to the statement that a certain kind of finite packing,
a contravening packing, does not exist. The second proves that statement from
two computations: the classification of tame graphs and a list of nonlinear
inequalities. We have the second half in Lean 4. The theorem says that there is
no contravening packing, given the nonlinear inequalities and the
classification, and it has no `sorry`. The classification is also proved
in Lean. The nonlinear inequalities are derived in Lean from 813 statements
whose proofs we have checked in Lean one file at a time, but have not yet
rebuilt as one library. The proof includes the linear programs that exclude
each of the 19,715 tame graphs. They are generated inside Lean from the graph,
their rows are proved to hold for a contravening packing, and 40,265
certificates of infeasibility are checked by compiled code in under three
minutes. No certificate of Flyspeck is used. A build of it from clean sources takes ten minutes on one
workstation; the classification is a separate run of five hours. Of the first half of the
proof, only the last step is in Lean. The definitions were translated by hand or by script and
are not proved equivalent to those of HOL Light. We state what is proved, what
is trusted, and what remains.

## Background

The Kepler conjecture says that no packing of equal balls in space has density
greater than π/√18. Hales and Ferguson proved it in
1998 [1]. The Flyspeck project checked the proof in the proof
assistants HOL Light and Isabelle, and finished in 2014 [2]. Its
final theorem is

> `import_tame_classification` ∧ `the_nonlinear_inequalities` ⟹ `the_kepler_conjecture`.

The two hypotheses are computations that were done outside the main HOL Light
session. The classification of tame graphs was done in Isabelle by Bauer and
Nipkow. The nonlinear inequalities took about 5,000 processor-hours in HOL
Light.

The implication itself is the text of the proof, about 19 MB of HOL Light. Its
main statement (`kepler_conjecture_with_assumptions` in the file
`general/the_main_statement.hl`) has two halves.

1. If the Kepler conjecture fails, there is a *contravening* packing: a
  finite set of points in the shell 2 ≤ |v| ≤ 2.52, at mutual distance at
  least 2, that violates a certain inequality. This is the packing chapter of the
  proof.
2. There is no contravening packing. A contravening packing gives a planar
  hypermap, the hypermap is tame, a tame hypermap corresponds to a tame plane
  graph, the graph is isomorphic to one of the 19,715 graphs of the archive, and
  for each of those graphs a set of linear programs shows that it cannot come
  from a contravening packing.

This paper is a summary of the state of a Lean 4 project that aims at the whole
theorem. Three earlier papers of the project describe the nonlinear
inequalities [3], the classification [4], and a first version
of the linear programs [5]. The new result is the second half of the main
statement.

## The result

```
theorem Kepler.Sample.no_contravening_of_nonlinear
    (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification)
    (V : Set Space) : ¬ contravening V
```

Here `Space` is ℝ³ (`EuclideanSpace` of Mathlib), and
`contravening` is the definition of Flyspeck (`tame/tame_defs.hl`),
translated by hand. `Flyspeck.TheNonlinearInequalities` is the conjunction
of the 541 records of Flyspeck's `the_nonlinear_inequalities`, translated
by a script. `Tame.TameClassification` is the classification, with the
definitions of Bauer and Nipkow translated by hand.

The theorem depends on the three standard axioms of Lean and on 21 uses of
`native_decide`: two checks that the archive graphs are well formed, the
length of the archive, and the 18 batches of linear programming certificates.
It does not depend on `sorryAx`.

Table 1 gives the state of each part.

| Part | State in Lean | Computation |
|---|---|---|
| Statement of the Kepler conjecture | stated | |
| First half: a counterexample gives a contravening packing | last step proved (`fcdjdot`); the packing chapter is not | |
| Second half: no contravening packing | proved | 3 min |
| of which, the linear programs | proved | 3 min |
| Classification of tame graphs | proved | 5 h |
| Nonlinear inequalities, 541 records | derived from 813 statements | |
| The 813 statements | proved file by file, not yet as one library | 76 CPU-hours |

Table 1: State of the parts of the proof. Times are for one 20-core workstation.

## From a contravening packing to a tame graph

The Lean development follows the chain of Flyspeck's main statement. We give
the Flyspeck names of the main steps.

* *The fan.* The points of a contravening packing and the edges
  between points at distance at most 2.52 form a fan (`CKQOWSA`), which is
  fully surrounded and conforming (`PIIJBJK`), and whose hypermap is planar
  (`GGRLKHP`, `JGTDEBU`).
* *Tameness.* The hypermap is tame (`MQMSMAB`). This needs the
  bound on the number of sides of a face (`CRTTXAT`), the types of the nodes
  (`CDTETAT`), the weight bounds at a node (`KCBLRQC`,
  `BDJYFFB`), and the main estimate, a lower bound for the function τ
  of a face with k sides.
* *The main estimate.* It is proved from the record
  `main_nonlinear_terminal_v11` of the nonlinear inequalities, by the
  theory of stable constraint systems of the local fan chapter: 23 reductions
  between systems, 14 terminal systems, and the existence of a minimizer
  (`JEJTVGB`, `OCBICBY`, `XWITCCN`, `EAPGLE`,
  `LFLACKU`).
* *Plane graphs.* A tame hypermap is restricted, a restricted
  hypermap is the hypermap of a good list of faces (`RXOKSKC`,
  `JCAJYDU`), and such a list is generated by the plane graph enumeration
  of Bauer and Nipkow (`restricted_hypermaps_are_planegraphs`, the files
  `tame/reduction1.hl` to `reduction5.hl`).
* *The archive.* Tameness of the hypermap gives tameness of the graph
  in the sense of the classification (`WMLNYMD`), so the graph is isomorphic
  to a graph of the archive, and the hypermap, or its mirror image, is isomorphic
  to the hypermap of that archive graph (`ELLLNYZ`, `ASFUTBF`).
* *The linear programs.* No archive graph is the graph of a
  contravening packing (`linear_programming_results`).

The development is not a line-by-line translation. Where a direct proof was
shorter we wrote one, and the Lean files say where they differ. Three examples:
that a fully surrounded fan is conforming is proved by cutting each face into
triangles from one node, in place of Flyspeck's induction on the edges of the
fan; the standard fan is shown to be a fan from one identity, in place of 5,700
lines of HOL Light; the correspondence between a restricted hypermap and a list
of faces is built in one step from a numbering of the nodes. The library
`KeplerSample` has 64,000 lines in 235 files. The name is historical: it
began as sample ports made to estimate the work.

## The linear programs

An earlier paper of this project [5] regenerated the linear programs from
Flyspeck's GLPK model and checked their infeasibility in Lean, but did not
connect them to packings: the rows were data, and nothing was proved about
them. Here the connection is proved, and the linear programs are generated in
Lean.

### Generation and soundness

A function `Tame.allRows2` computes the rows of the linear program of a
*case*: a graph, given as a list of faces, with a list of hypotheses on
the heights of its nodes, the lengths of its edges and diagonals, and the
perimeters of its triangles. The variables are those of Flyspeck (`yn`,
`ye`, `azim`, `sol`, `tau`, `ln` and others). A row
has rational interval coefficients, so that the irrational constants π,
√8 and sol₀ = 3 arccos(1/3) − π are enclosed, not rounded;
the enclosures are proved.

For a contravening packing whose hypermap is isomorphic to that of the graph,
each variable has a value: a length, an angle, a solid angle. The soundness
theorem says that these values satisfy every generated row whenever the
hypotheses of the case hold. Its proof is the port of Flyspeck's
`formal_lp` directory: the identities (the angles at a node add up to
2π), the inequalities that follow from the records `kcblrqc_ineq_def`
of the nonlinear inequalities, the main estimate for faces with four, five and
six sides, and the inequalities of a face cut by a diagonal.

One row says that the sum of the variables `ln` is at least 12, which
holds for a contravening packing. A case is excluded when its linear program,
with this row, is infeasible.

### Certificates

Infeasibility is checked with `realfp` [6], a Lean library for proofs
by certified numerical computation. A certificate is a vector of floating-point
multipliers of the rows. The checker forms the combination of the rows in
outward-rounded interval arithmetic and verifies that it is violated on the box
of the variables. The checker is proved correct in `realfp` and runs as
compiled code.

### Case trees

One linear program suffices for 19,237 of the 19,715 graphs. For the others the
case is split, as in Flyspeck:

* on a hypothesis and its opposite: the height of a node at 2.18 or 2.36,
  the length of an edge of a triangle at 2.25, the perimeter of a triangle at
  6.25;
* on a face with four, five or six sides, into 5, 11 or 7 cases according
  to the lengths of its diagonals. In some of these cases a diagonal is added to
  the fan, and the graph changes.

The tree of a graph is a list of commands in preorder: a certificate, a
hypothesis, or a face split. A function `Tame.treeCheck` runs the list
against a stack of open cases. The theorem `false_of_treeCheck` says
that a graph whose tree passes the check is not the graph of a contravening
packing. Its proof needs, for each kind of split, that one of the cases holds.

The trees are found by a search outside the proof. A small server, compiled
from the same Lean code as the checker, prints the linear program of any case.
A Python driver solves it with HiGHS [7], maximizing the sum of the
`ln` without the row above. If the maximum is below 12, the dual solution
is the certificate. Otherwise the driver tries every applicable split and
takes the one whose worst case is best. For three graphs that are nearly
triangulations this stalls, and the driver uses the heuristic of Flyspeck's
`hard_lp.ml`: it splits where the angle in the solution of the linear
program is farthest from the angle that its edge lengths give. Nothing found
by the search is trusted; only the check of the tree enters the proof.

| | |
|---|---|
| Graphs | 19,715 |
| Graphs that need no split | 19,237 |
| Certificates (leaves of the trees) | 40,265 |
| of which, for the three hardest graphs | 14,856 |
| Splits on a perimeter, an edge, a node | 4,859, 7,019, 4,576 |
| Splits of a quadrilateral, a pentagon, a hexagon | 644, 152, 0 |
| Search, 18 processes | about 25 min |
| Certificates as text | 88 MB |
| Certificates compressed (`xz`) | 22 MB |
| Check in Lean, 18 batches in parallel | about 2.5 min |
| Peak memory of the check | 7.4 GB |

Table 2: The linear programs.

The certificates were shortened after the search: each multiplier keeps only
as many hexadecimal digits as its certificate needs to pass the check, and
small multipliers are dropped. Most multipliers keep 5 or 6 of 16 digits. This
halved the text. The data is in the repository as one compressed file. Lean
reads it at compile time, in 18 batches, and each batch is one theorem proved
by `native_decide`.

## The two computations

*The classification* [4]. The enumeration of Bauer and Nipkow was
ported to Lean and proved complete. It generates 2,122,001,239 graphs and
checks that each of the 361,969 final ones is isomorphic to a graph of the
archive. It runs as compiled code in about five hours.

*The nonlinear inequalities* [3]. Flyspeck derives its 541 records
from the 812 inequalities of its file `prep.hl`. We proved those 812, and
one enclosure of a constant, in Lean with `realfp`: 133 CPU-hours with a GPU,
and 76 CPU-hours for a second pass on the CPU alone. They are stated with
transcribed, partly simplified definitions. The derivation of the 541 records
from the 813 statements is in Lean, with the three standard axioms only. What
is missing is mechanical: each of the 813 proofs is a file that repeats the
definitions and is checked on its own, and they have not been rebuilt as one
library on top of the shared definitions.

## What is trusted

* *Compiled code.* `native_decide` trusts the Lean compiler and
  the C compiler. The classification uses it four times; the theorem of this
  paper uses it 21 times. The kernel does not replay these computations.
* *The definitions.* The statement of the Kepler conjecture, the
  definition of a contravening packing, and the definitions of the
  classification were translated by hand. The functions and records of the
  nonlinear inequalities were translated by a script that reimplements the
  OCaml code with which Flyspeck builds them. None of this is proved equivalent
  to the HOL Light or Isabelle originals. Each translated definition carries its
  source, so that it can be compared by reading.
* *The joints.* The two hypotheses of the theorem are stated with the
  same Lean definitions that the classification and the derivation of the
  inequalities prove, so no translation lies between the parts that are in
  Lean.

The search for the case trees, the solver, and the Python code are not
trusted.

## What remains

1. *The nonlinear inequalities as one library.* The 813 proofs have to
  be rebuilt on the shared definitions, so that
  `Flyspeck.TheNonlinearInequalities` is a theorem without hypotheses. This
  is a rerun of about 76 CPU-hours with the present methods.
2. *The first half.* The reduction of the Kepler conjecture to the
  nonexistence of a contravening packing: the packing chapter of the proof, with
  Marchal's cells and the cell cluster inequality. It uses the other parts of
  the nonlinear inequalities (`pack_nonlinear_non_ox3q1h`,
  `ox3q1h`, `pack_ineq_def_a`). Its last step is proved (`fcdjdot`: a packing in
  the annulus with `scriptL > 12` gives a contravening packing, with the count of
  the points by the cells of a polyhedron); the packing chapter itself
  (`PackingChapterMainConclusion`) is not ported.
3. *Regeneration.* The certificates are stored. The search is fast
  enough that they could be made during the build.

## Reproduction

The sources are at <https://github.com/schlafly1/kepler>, in the folder
`formal`. With Lean 4.36.0:

```
lake exe cache get                      # Mathlib binaries
tar -xJf data/lp_trees.tar.xz -C data   # the case trees
lake build KeplerSample                 # the theorem of this paper
lake build                              # the rest, with the classification
```

From clean sources on a 20-core workstation the third command took 9 min 24 s
of elapsed time and 46 CPU-minutes, with a peak of 8.7 GB of memory, and ended
with no error. It does not run the classification: the four runs of the
enumeration are in a library of their own, `KeplerTameCheck`, which the
fourth command builds in about five hours.

## References

1. T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185.
2. T. Hales et al., *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2.
3. R. Schlafly, *The Flyspeck nonlinear inequalities in Lean 4*, draft, [`inequalities.pdf`](inequalities.pdf).
4. R. Schlafly, *The classification of tame graphs in Lean 4*, draft, [`tame_graphs.pdf`](tame_graphs.pdf).
5. R. Schlafly, *The Flyspeck linear programs in Lean 4*, draft, [`linear_programs.pdf`](linear_programs.pdf).
6. `realfp`, <https://github.com/schlafly1/realfp>.
7. Q. Huangfu and J. A. J. Hall, *Parallelizing the dual revised simplex method*, Mathematical Programming Computation 10 (2018), 119–142.
