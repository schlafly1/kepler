# The Kepler conjecture in Lean 4

Roger Schlafly

Draft of 21 December 2026

## Abstract

The Kepler conjecture says that no packing of equal balls in space is denser
than the face-centred cubic packing. Hales and Ferguson proved it in 1998, and
the Flyspeck project checked the proof in HOL Light and Isabelle in 2014. We
describe a proof in Lean 4. The theorem `Kepler.kepler_conjecture` has no
hypothesis and no `sorry`. The proof follows Flyspeck: the conjecture is
reduced to two computations, the classification of tame graphs and a list of
nonlinear inequalities, by an argument that includes linear programs for each
of the 19,715 tame graphs. The three computations are done again, by new
methods. The classification is an enumeration that is proved complete and runs
as compiled code in 12 CPU-hours. The inequalities are proved by checking 982
certificates, subdivisions of the domains into boxes, in one hour with a GPU.
The linear programs are generated inside Lean, and 40,265 certificates of
infeasibility are checked in under three minutes. No certificate of Flyspeck
is used. The computations run as compiled code that the kernel does not
replay. The definitions were translated by hand or by script and are not
proved equivalent to those of HOL Light. The complete proof has been built on
one machine so far. We state what is proved, what is trusted, and what
remains.

## Background

The Kepler conjecture concerns the optimal packing of congruent spheres in
three-dimensional Euclidean space. It is perhaps the most famous problem in
computational geometry. It was formulated by the German mathematician and
astronomer Johannes Kepler in his 1611 essay *De nive sexangula* (*On the
Six-Cornered Snowflake*). Significant progress toward proving it began in the
1940s. Thomas C. Hales announced a proof in 1998, published it in 2005 [1],
formalized it in 2014, and published the formalization in 2017 [2]. The full
proof required more than 20 collaborators, the development of automated proof
assistants, and thousands of hours of compute time. While it is well accepted,
it is very complex and not easy to verify.

The goal of this paper is to present a more readily verifiable proof and to
make the steps more accessible. Since Hales, the Lean language has become a
much more popular computer proof assistant, AI tools have become much more
powerful, and computers are faster. I give a Lean proof that requires only a
few hours on a laptop to verify.

The main ingredients are the Hales proof, Lean 4, Mathlib, and `realfp` [6].
Mathlib is a large library of textbook mathematics that has been formalized in
Lean. It has excellent coverage of logic, algebra, analysis, and topology, but
as of this writing, it is weak in real number computation. `realfp` is a Lean
library written to fill that gap.

Concretely, the Kepler conjecture says that no packing of equal balls in space
has density greater than π/√18. The Flyspeck project checked Hales and
Ferguson's proof in the proof assistants HOL Light and Isabelle [2]. Its final
theorem is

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

This paper describes a Lean 4 project that has the whole theorem. Three
earlier papers of the project describe the nonlinear inequalities [3], the
classification [4], and a first version of the linear programs [5].

## The result

```
theorem Kepler.kepler_conjecture : KeplerConjecture
```

`KeplerConjecture` says that for every packing `V` (a set of points of ℝ³ at
mutual distance at least 2) there is a constant `c` such that the ball of radius
r ≥ 1 about the origin has at most π r³/√18 + c r² points of `V`. The proof is
put together as in Flyspeck's final theorem (`Kepler/Skeleton.lean`):

```
theorem kepler_conjecture : KeplerConjecture :=
  kepler_of_tame_and_nonlinear tame_classification nonlinear_inequalities
```

The second and third names are the two computations: the classification of
tame graphs and the nonlinear inequalities. The first is the implication,

```
theorem Kepler.Sample.kepler_conjecture_of_nonlinear
    (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) : KeplerConjecture
```

`Flyspeck.TheNonlinearInequalities` is the conjunction of the 541 records of
Flyspeck's `the_nonlinear_inequalities`, translated by a script.
`Tame.TameClassification` is the classification, with the definitions of Bauer
and Nipkow translated by hand. The implication has two halves. The second is

```
theorem Kepler.Sample.no_contravening_of_nonlinear
    (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification)
    (V : Set Space) : ¬ contravening V
```

and the first is the packing chapter, which gives a contravening packing if the
conjecture fails. Here `Space` is ℝ³ (`EuclideanSpace` of Mathlib), and
`contravening` is the definition of Flyspeck (`tame/tame_defs.hl`), translated
by hand.

`Kepler.kepler_conjecture` depends on the three standard axioms of Lean and on
1,171 uses of `native_decide`: the 65 runs of the pieces of the enumeration of tame graphs,
two checks that the archive graphs are well formed, the length of the archive,
the 18 batches of linear programming certificates, and 1,085 checks of
certificates of the nonlinear inequalities. When those certificates are checked
on a GPU, there is one more axiom, `RealFP.Grid.VPure.gpu_tape_batch_trusted`:
the results of the GPU are trusted. A checker on the CPU does without it. The
theorem does not depend on `sorryAx`.

`Kepler/Reduction.lean` has the theorem with the classification as a hypothesis
(`kepler_conjecture_of_classification`). It can be built without the
enumeration of tame graphs, in about two hours.

Table 1 gives the state of each part.

| Part | State in Lean | Time |
|---|---|---|
| Statement of the Kepler conjecture | stated | |
| First half: a counterexample gives a contravening packing | proved | |
| Second half: no contravening packing | proved | 10 min |
| of which, the linear programs | proved | 3 min |
| Classification of tame graphs | proved | 5 h |
| Nonlinear inequalities, 541 records | proved: derived from 813 statements | 1 h 50 min |
| The 813 statements | proved, by 982 certificates | 1 h with a GPU |

Table 1: State of the parts of the proof. Times are for one workstation with 20 cores and one GPU.

## From a counterexample to a contravening packing

This is the packing chapter of the proof. It uses three parts of the nonlinear
inequalities (`pack_nonlinear_non_ox3q1h`, `ox3q1h`, `pack_ineq_def_a`) and no
other computation. We give the Flyspeck names of the main steps.

* *Saturated packings.* A packing is contained in a saturated one, and the
  count of points in a ball is compared with volumes, so the conjecture follows
  if every saturated packing has a negligible FCC-compatible function
  (`kc_imp_the_kc`, `exists_saturated`).
* *The cells.* The Rogers simplices cover each Voronoi cell and overlap in
  null sets (`GLTVHUM`, `DUUNHOR`). Each Rogers simplex is cut into Marchal's
  cells, of five kinds (`SLTSTLO`), and two cells that meet in a set that is
  not null are the same cell (`RVFXZBU`, `AJRIPQN`). So the cells partition
  space, off a null set, and finitely many meet a ball.
* *The counts in a ball.* Three estimates compare sums over the cells in a
  ball with sums over the points of the packing in the ball: the volumes
  (`KIZHLTL1`), the solid angles (`KIZHLTL2`), and the angles of the cells at
  their edges against the function `lmfun` of the heights (`KIZHLTL4`). The
  error in each is of the order of the square of the radius.
* *The cells without a critical edge.* Such a cell has `gammaX ≥ 0`
  (`TSKAJXY`). The volume, the solid angles and the dihedral angles of a cell
  are computed from the lengths of its edges, for each kind of cell, and the
  sign is then a record of the nonlinear inequalities.
* *The cell cluster inequality.* The cells at a critical edge have terms
  that add up to at least zero (`OXLZLEZ`). The leaves at the edge are put in
  cyclic order by their angle, and the cells between two consecutive leaves form
  a block, whose term and angle are functions of six edge lengths. For these
  blocks 33 estimates are proved from the records; the last is the merged
  inequality `ox3q1h` for three quarters and one more cell, from 230 records.
  The inequality then follows by an argument on cyclic sequences of numbers that
  satisfy the 33 estimates (`GRHIDFA`).
* *The conclusion.* From these, if the inequality of `lmfun` holds at every
  point of a saturated packing, the packing has a negligible FCC-compatible
  function (`UPFZBZM`, with `SUM_GAMMAX_LMFUN_ESTIMATE`). So a counterexample
  has a point where it fails, and the points near it, moved to the origin, are a
  packing in the shell with `scriptL > 12`.
* *The last step.* Such a packing gives a contravening packing (`FCDJDOT`):
  `scriptL` has a maximum over the packings in the shell, a maximizing packing
  can be perturbed so that no point is at distance exactly 2.52 from another,
  and the count of its points uses the cells of a polyhedron.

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
of faces is built in one step from a numbering of the nodes. In the first
half, the sign of the term of a 3-cell next to a quarter is taken from the
cell, where Flyspeck derives it from a further merged inequality. The library
`KeplerSample` has 90,000 lines in 316 files, both halves together; 3,600 of
the lines, the cover of the domain of `ox3q1h` by its 46 cases, are written by
a script. The name is historical: it began as sample ports made to estimate the
work.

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
archive. It runs as compiled code, in 65 pieces that Lean runs in parallel
(12 CPU-hours; as one run for each of the four seeds, the longest took five and a half hours).

*The nonlinear inequalities* [3]. Flyspeck derives its 541 records from the
812 inequalities of its file `prep.hl`. We prove those 812, and one enclosure
of a constant, in Lean with `realfp`. They are stated with transcribed, partly
simplified definitions. For 810 of them the proof rests on certificates. A
certificate is a subdivision of the domain of the inequality into boxes, such
that an interval evaluation on each box gives the inequality, or one of its
alternatives. The tactic `interval_grid` reads the certificate and checks it
with compiled code. Five inequalities are equalities at one point. Their proofs
are written by hand, after the method of Flyspeck's `sharp.hl`, and use
certificates away from that point. The certificates are found by a search
outside the proof, which first took about 13 hours with a GPU; run again inside the
build, search and check together took 5 hours. There are 982 of
them: 3.4 GB as text, 165 MB compressed, the largest of a billion bits. They are
not in the repository; a release file holds them. The check of all of them
takes one hour when the boxes are evaluated on a GPU (12 processes, one GPU
with 24 GB) and the subdivision is walked in Lean. The 813 proofs are modules
of one library, stated with shared definitions. The derivation of the 541
records from the 813 statements is in Lean, with the three standard axioms
only. It takes about two hours to compile.

## What is trusted

* *Compiled code.* `native_decide` trusts the Lean compiler and
  the C compiler. The theorem uses it 1,171 times: 65 for the classification, 21
  in the implication (all in its second half), and 1,085 for the nonlinear
  inequalities. The kernel does not replay these computations.
* *The GPU.* With the checker `iv-gpu` the interval evaluations on the
  boxes are done on a GPU, and one axiom says that their results are right. With
  the checker `iv-tape` they are done by C code on the CPU, and there is no such
  axiom. The time of one hour is for the GPU. The check on the CPU took 5 hours 10
  minutes for the library (85 CPU-hours on 20 cores), and the theorem then
  depends on 1,174 axioms: the three standard ones and 1,171 of `native_decide`.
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

1. *Other machines.* The complete proof has been built on one workstation.
  The procedure for checking it (`formal/VERIFY.md`) has to be run elsewhere, from
  a fresh copy of the sources.
2. *The definitions.* They are not proved equivalent to those of HOL Light.
  A reader can compare them, since each carries its source.
3. *Regeneration.* The certificates of the linear programs and of the
  inequalities are stored. The search for the first is fast enough to run during
  the build; the search for the second, with its check, about 5 hours with a GPU. Both are
made again by `formal/scripts/rebuild_slow.sh`, below.
4. *Names.* The library `KeplerSample` holds the implication and has the name
  of the sample ports with which it began.

## Reproduction

The sources are at <https://github.com/schlafly1/kepler>. With Lean's installer
`elan`:

```
git clone https://github.com/schlafly1/kepler
cd kepler/formal
bash scripts/verify_fast.sh
```

The script gets the Mathlib binaries, unpacks the case trees of the linear
programs, downloads the certificates of the inequalities, builds the proof with
`lake build`, and prints the axioms of `Kepler.kepler_conjecture`. Nothing is
searched for, and Lean checks everything. `formal/VERIFY.md` has the details, the
choice of the checker of the inequalities, a shorter check without the
enumeration of tame graphs, and the steps that make the stored data and the
generated files again.

On a workstation with 20 cores and one GPU with 24 GB the build took 2 hours 27
minutes from a fresh copy (35 CPU-hours): the classification 12 CPU-hours in 65
modules and the derivation of the 541 records 10 CPU-hours, which with the
implication took 85 minutes side by side on the 20 cores; then the 813 modules
of the inequalities, 62 minutes. A second run from a fresh copy, with the
certificates downloaded from the release, took 2 hours 25 minutes for the build
(84 and 60 minutes for the two parts) and 2 hours 51 minutes in all.

The slow check makes the stored data and the generated files again and then
checks the whole proof: `bash scripts/rebuild_slow.sh FLYSPECK`, with a
checkout of Flyspeck. On the same workstation it took 7 hours 2 minutes from a
fresh copy (66 CPU-hours). The generated files came out unchanged and the case
trees of the linear programs identical to the stored ones, in 23 minutes; the
search and the check of all 982 certificates of the inequalities took 5 hours
(4 processes on the GPU), after 84 minutes for the parts that do not use the
GPU. The axioms were the same.

## References

1. T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185.
2. T. Hales et al., *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2.
3. R. Schlafly, *The Flyspeck nonlinear inequalities in Lean 4*, draft, [`inequalities.pdf`](inequalities.pdf).
4. R. Schlafly, *The classification of tame graphs in Lean 4*, draft, [`tame_graphs.pdf`](tame_graphs.pdf).
5. R. Schlafly, *The Flyspeck linear programs in Lean 4*, draft, [`linear_programs.pdf`](linear_programs.pdf).
6. `realfp`, <https://github.com/schlafly1/realfp>.
7. Q. Huangfu and J. A. J. Hall, *Parallelizing the dual revised simplex method*, Mathematical Programming Computation 10 (2018), 119–142.
