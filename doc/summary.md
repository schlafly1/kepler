# The Kepler conjecture in Lean 4

Roger Schlafly

26 December 2026

## Abstract

The Kepler conjecture says that no packing of equal balls in space is denser
than the face-centered cubic packing. Hales and his collaborators proved it in a
series of papers and computer projects from 1998 to 2017. I describe a proof in
Lean 4 with no hypotheses and no `sorry`. It follows the Flyspeck project:
a classification of tame graphs, a list of nonlinear inequalities, a family of
linear programs, and the argument that joins them are all in Lean. A new Lean
library, `realfp`, checks the numerical certificates. The computations run as
compiled code outside the Lean kernel, and I state what is trusted. On one
20-core computer with a 24 GB GPU the whole proof is checked in under
three hours.

## Background

The Kepler conjecture concerns the optimal packing of congruent spheres in
three-dimensional Euclidean space. It is perhaps the most famous problem in
discrete geometry. It was formulated by the German mathematician and
astronomer Johannes Kepler in his 1611 essay *De nive sexangula*
(*On the Six-Cornered Snowflake*). Gauss proved the case of lattice
packings in 1831 [7]. In 1953 Fejes Tóth reduced the general case to
a finite, but very large, computation [8]. Thomas C. Hales, with
Samuel Ferguson, announced a proof in 1998. It was published in
2005 [3], a formal proof was completed in 2014, and the paper on the
formal proof was published in 2017 [1]. The formal proof has 22
authors and took thousands of hours of compute time. While it is well accepted,
it is very complex and not easy to verify.

The goal of this paper is to present a more readily verifiable proof and to
make the steps more accessible. Since Hales, the Lean language has become a
much more popular computer proof assistant, AI tools have become much more
powerful, and computers are faster. I give a Lean proof that requires only a
few hours on one computer to verify.

The main ingredients are the Hales proof, Lean 4 [14],
Mathlib [15], and `realfp` [16]. Mathlib is a large library of
textbook mathematics that has been formalized in Lean. It has excellent coverage
of logic, algebra, analysis, and topology, but as of this writing, it is weak in
real number computation. `realfp` is a Lean library written to fill that gap.

Concretely, the Kepler conjecture says that no packing of equal balls in space
has density greater than π/√18, the density of the face-centered cubic
packing. The Flyspeck project checked a proof of this in the proof assistants
HOL Light and Isabelle [1, 2]. The proof that it checked
is not the one of 1998, but the revision in Hales's book *Dense Sphere
Packings* [4], which uses a partition of space due to
Marchal [6]. Hales has written a critical retrospective of the
project [5]. The final theorem of Flyspeck is

> `import_tame_classification` ∧ `the_nonlinear_inequalities`
⟹ `the_kepler_conjecture`.

The two hypotheses are computations that were done outside the main HOL Light
session. The classification of tame graphs was done in Isabelle by Bauer and
Nipkow [9, 10, 11]. The nonlinear inequalities took about 5,000
processor-hours in HOL Light, by the method of Solovyev and
Hales [12].

The implication itself is the text of the proof, about 19 MB of HOL Light. Its
main statement (`kepler_conjecture_with_assumptions` in the file
`general/the_main_statement.hl`) has two halves.

1. If the Kepler conjecture fails, there is a *contravening* packing: a
  finite set of points in the shell 2 ≤ |v| ≤ 2.52, at mutual distance at
  least 2, that violates a certain inequality and has some further properties
  (Section 2). This is the packing chapter of the proof.
2. There is no contravening packing. A contravening packing gives a planar
  hypermap, the hypermap is tame, a tame hypermap corresponds to a tame plane
  graph, the graph is isomorphic to one of the 19,715 graphs of the archive, and
  for each of those graphs a set of linear programs shows that it cannot come
  from a contravening packing.

This paper describes a Lean 4 project that has the whole theorem. Three
supporting papers of the project describe the nonlinear inequalities [17],
the classification [18], and a first version of the linear
programs [19].

Sphere packing has been formalized in Lean in another dimension: Viazovska's
theorem that the E₈ lattice packing is optimal in dimension 8 was formally
verified in 2026 [13]. That proof is analytic and quite different from the
proof here, where most of the work is a large case analysis.

## The result

```
theorem Kepler.kepler_conjecture : KeplerConjecture
```

`KeplerConjecture` says that for every packing `V` (a set of points of ℝ³ at
mutual distance at least 2) there is a constant `c` such that the ball of radius
r ≥ 1 about the origin has at most π r³/√18 + c r² points of `V`.
In Lean,

```
def Packing (V : Set Space) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 ≤ dist u v

def KeplerConjecture : Prop :=
  ∀ V : Set Space, Packing V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((V ∩ Metric.ball (0 : Space) r).ncard : ℝ) ≤
        Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2
```

The balls of radius 1 about these points have volume 4π/3 each, so this says
that the density is at most π/√18, with an error of order 1/r. It is
the statement of Flyspeck. As there, the constant `c` may depend on
`V`, and nothing is said about which packings are optimal: other packings
made of the same hexagonal layers have the same density. The theorem is the
upper bound. That the face-centered cubic packing attains it is proved in
`Kepler/FCC.lean`, independently of `Kepler.kepler_conjecture`. The
file defines the face-centered cubic lattice `fcc`, the points
√2(a, b, c) with a, b, c integers and a + b + c even, and proves
that it is a packing (`fcc_packing`). By comparing the cells of the
lattice with balls, it proves the two bounds with an error of order r²:
there are constants such that for all r ≥ 1,

> π r³/√18 − c₁ r² ≤ |`fcc` ∩ B(0, r)| ≤ π r³/√18 + c₂ r²

(`fcc_density_lower_bound` and `fcc_density_upper_bound`), and
hence |`fcc` ∩ B(0, r)|/r³ → π/√18 as r → ∞
(`fcc_density_tendsto`). The same limit, written as the ratio of the
volume of the balls of the packing whose centers lie in B(0, r) to the volume
of B(0, r), is `fcc_packing_density_tendsto`. These theorems depend
only on the three standard axioms of Lean, `propext`,
`Classical.choice` and `Quot.sound`, with no `sorry` and no
`native_decide`.

The proof is put together as in Flyspeck's final theorem
(`Kepler/Skeleton.lean`):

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
by hand. It uses the function

> lmfun(h) = (1.26 − h)/0.26 if h ≤ 1.26, lmfun(h) = 0 if h > 1.26,

and the sum scriptL(V) = ∑_(v ∈ V) lmfun(|v|/2). A packing V
in the shell 2 ≤ |v| ≤ 2.52 is contravening if scriptL(V) > 12,
no packing in the shell has a larger `scriptL`, V has 13, 14 or 15 points,
and two conditions on angles hold: every point is surrounded by its neighbors at
distance at most 2.52, and every point with |v| > 2 is surrounded by its
neighbors at distance exactly 2. Here *surrounded* means that the angles
between consecutive neighbors, seen from the origin along v, are all less than
π.

`Kepler.kepler_conjecture` depends on the three standard axioms of Lean and on
1,171 uses of `native_decide`: the 65 runs of the pieces of the enumeration of tame graphs,
two checks that the archive graphs are well formed, the length of the archive,
the 18 batches of linear programming certificates, and 1,085 checks of
certificates of the nonlinear inequalities. When those certificates are checked
on a GPU, there is one more axiom, `RealFP.Grid.VPure.gpu_tape_batch_trusted`:
the results of the GPU are trusted. A checker on the CPU does without this axiom,
but it trusts C code instead (Section 7). The theorem does not
depend on `sorryAx`.

`Kepler/Reduction.lean` has the theorem with the classification as a hypothesis
(`kepler_conjecture_of_classification`). It can be built without the
enumeration of tame graphs, in about two hours.

Table 1 gives the state of each part.

| Part | State in Lean | Time |
|---|---|---|
| Statement of the Kepler conjecture | stated |  |
| The implication, both halves | proved | 10 to 15 min |
| of which, the linear programs | proved | 3 min |
| Classification of tame graphs | proved | 12 CPU-hours |
| Nonlinear inequalities, 541 records | proved, from 813 statements | 10 CPU-hours |
| The 813 statements | proved, by 982 certificates | 1 h with a GPU |

Table 1: State of the parts of the proof. Times are for one computer with
20 cores and one GPU. All but the last part ran side by side in 85
minutes, and the whole build took 2 hours 27 minutes
(Section 9).

## From a counterexample to a contravening packing

This is the packing chapter of the proof. It uses three parts of the nonlinear
inequalities (`pack_nonlinear_non_ox3q1h`, `ox3q1h`,
`pack_ineq_def_a`) and no other computation. I give the Flyspeck names
of the main steps.

* *Saturated packings.* A packing is contained in a saturated one, and
  the count of points in a ball is compared with volumes, so the conjecture
  follows if every saturated packing has a negligible FCC-compatible function
  (`kc_imp_the_kc`, `exists_saturated`).
* *The cells.* The Rogers simplices cover each Voronoi cell and
  overlap in null sets (`GLTVHUM`, `DUUNHOR`). Each Rogers simplex is
  cut into Marchal's cells, of five kinds (`SLTSTLO`), and two cells that
  meet in a set that is not null are the same cell (`RVFXZBU`,
  `AJRIPQN`). So the cells partition space, off a null set, and finitely
  many meet a ball.
* *The counts in a ball.* Three estimates compare sums over the cells
  in a ball with sums over the points of the packing in the ball: the volumes
  (`KIZHLTL1`), the solid angles (`KIZHLTL2`), and the angles of the
  cells at their edges against the function `lmfun` of the heights
  (`KIZHLTL4`). The error in each is of the order of the square of the
  radius.
* *The cells without a critical edge.* Such a cell has
  gammaX ≥ 0 (`TSKAJXY`), where `gammaX` is the volume of the
  cell, minus a multiple of its solid angles at the points of the packing, plus a
  multiple of the sum over its edges of the dihedral angle times `lmfun` of
  half the length. The volume, the solid angles and the
  dihedral angles of a cell are computed from the lengths of its edges, for each
  kind of cell, and the sign is then a record of the nonlinear inequalities.
* *The cell cluster inequality.* The cells at a critical edge have
  terms that add up to at least zero (`OXLZLEZ`). The leaves at the edge are
  put in cyclic order by their angle, and the cells between two consecutive
  leaves form a block, whose term and angle are functions of six edge lengths.
  For these blocks 33 estimates are proved from the records; the last is the
  merged inequality `ox3q1h` for three quarters and one more cell, from 230
  records. The inequality then follows by an argument on cyclic sequences of
  numbers that satisfy the 33 estimates (`GRHIDFA`).
* *The conclusion.* From these, if the inequality of `lmfun`
  holds at every point of a saturated packing, the packing has a negligible
  FCC-compatible function (`UPFZBZM`, with
  `SUM_GAMMAX_LMFUN_ESTIMATE`). So a counterexample has a point where it
  fails, and the points near it, moved to the origin, are a packing in the shell
  with `scriptL > 12`.
* *The last step.* Such a packing gives a contravening packing
  (`FCDJDOT`): `scriptL` has a maximum over the packings in the shell. The
  points of a maximizing packing can be moved, without changing their distances to
  the origin, until every point is either surrounded by its neighbors or has none
  (`FNJLBXS`). The bounds on the number of points use the cells of a
  polyhedron.

## From a contravening packing to a tame graph

The Lean development follows the chain of Flyspeck's main statement. I give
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
shorter I wrote one, and the Lean files say where they differ. Three examples:
that a fully surrounded fan is conforming is proved by cutting each face into
triangles from one node, in place of Flyspeck's induction on the edges of the
fan; the standard fan is shown to be a fan from one identity, in place of 5,700
lines of HOL Light; the correspondence between a restricted hypermap and a list
of faces is built in one step from a numbering of the nodes. In the first
half, the sign of the term of a 3-cell next to a quarter is taken from the
cell, where Flyspeck derives it from a further merged inequality. The library
`KeplerSample` has 90,000 lines in 316 files, both halves together; 3,600
of the lines, the cover of the domain of `ox3q1h` by its 46 cases, are
written by a script. The name is historical: it began as sample ports made to
estimate the work.

## The linear programs

A supporting paper [19] regenerated the linear programs from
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
√8 and sol₀ = 3arccos(1/3) − π are enclosed, not rounded;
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

Infeasibility is checked with `realfp` [16], a Lean library for proofs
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
A Python driver solves it with HiGHS [20], maximizing the sum of the
`ln` without the row above. If the maximum is below 12, the dual solution
is the certificate. Otherwise the driver tries every applicable split and
takes the one whose worst case is best. For three graphs that are nearly
triangulations this stalls, and the driver uses the heuristic of Flyspeck's
`hard_lp.ml`: it splits where the angle in the solution of the linear
program is farthest from the angle that its edge lengths give. Nothing found
by the search is trusted; only the check of the tree enters the proof.

|  |  |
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

*The classification* [18]. The enumeration of Bauer and Nipkow was
ported to Lean and proved complete. It generates 2,122,001,239 graphs and
checks that each of the 361,969 final ones is isomorphic to a graph of the
archive. The archive is the present one of Flyspeck, with 19,715 graphs. The
number in the published accounts [1, 10] is 18,762; the archive
and the definition of tameness have changed since then. It runs as compiled code, in 65 pieces that Lean runs in parallel
(12 CPU-hours; as one run for each of the four seeds, the longest took five and a half hours).

*The nonlinear inequalities* [17]. Flyspeck derives its 541 records from the
812 inequalities of its file `prep.hl`. I prove those 812, and one enclosure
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

* *The statement.* To know what has been proved, a reader has to check
  the definition of `KeplerConjecture` and the definitions it uses, which are
  `Packing`, `Space` and notions of Mathlib. They are a few lines in
  `Kepler/Statement.lean`. The other definitions, such as contravening
  packings, tame graphs and the 541 records, were translated from Flyspeck by hand
  or by a script, and are not proved equivalent to the originals. They matter if
  one wants to know whether the intermediate theorems are those of Flyspeck. They
  do not matter for the final theorem: they occur only inside its proof, and an
  error in one of them could make the proof fail but not make the theorem false.
* *Lean.* The kernel and the three standard axioms `propext`,
  `Classical.choice` and `Quot.sound`.
* *Compiled code.* `native_decide` trusts the Lean compiler and
  the C compiler. The theorem uses it 1,171 times: 65 for the classification, 21
  in the implication (all in its second half), and 1,085 for the nonlinear
  inequalities. The kernel does not replay these computations.
* *The interval arithmetic.* The checks of the linear programs and of
  the inequalities use the interval arithmetic of `realfp`. Its operations are
  defined in Lean, and by default C code replaces the definitions when the check
  runs. That the C code agrees with the definitions, and that the processor rounds
  as specified, is tested but not proved.
* *The evaluation of the boxes.* With the checker `iv-gpu` the
  interval evaluations on the boxes are done on a GPU, and one axiom says that
  their results are right. With the checker `iv-tape` they are done by about
  800 lines of C on the CPU. There is then no such axiom, and the theorem depends
  on 1,174 axioms: the three standard ones and 1,171 of `native_decide`. The C
  code is still trusted, through `native_decide`, and `#print axioms` does
  not show it. In both cases Lean code reads the certificate and walks the
  subdivision. A pure Lean checker, with no C or GPU kernels, can be selected, but
  the whole proof has not been run with it. The time of one hour is for the GPU;
  `iv-tape` took 5 hours 10 minutes for the library (85 CPU-hours on 20
  cores).

The search for the case trees, the search for the certificates of the
inequalities, the solver, and the Python code are not trusted.

## Comparison and limitations

Table 3 sets the project beside Flyspeck.

|  | Flyspeck | This project |
|---|---|---|
| Proof assistant | HOL Light and Isabelle | Lean 4 |
| Final theorem | an implication with two hypotheses, proved separately | no hypotheses |
| Nonlinear inequalities | about 5,000 processor-hours | 1 h with a GPU, or 85 CPU-hours |
| Linear programs | 43,078, in about 15 h | 40,265 certificates, in 3 min |
| Tame graphs | Isabelle, a few hours | 12 CPU-hours |
| Text of the implication | about 19 MB | 90,000 lines |
| Inequalities and linear programs checked by | the HOL Light kernel | compiled code |

Table 3: Flyspeck, from [1], and this project. The times are from
different years and different hardware.

The gain in time has a price. The HOL Light kernel derived every step of the
inequalities and of the linear programs, while Lean runs a compiled checker that
is proved correct. The gain in one system is that the parts fit together inside
Lean: the two hypotheses of the implication are the same Lean propositions that
the computations prove, and nothing is translated between them. The limitations
are these.

* *The upper bound.* The theorem bounds the density. That the
  face-centered cubic lattice attains the bound is proved in
  `Kepler/FCC.lean`, but neither theorem says which other packings attain
  it, and the constant `c` depends on the packing.
* *Compiled code.* A proof checked by the kernel alone would be
  stronger, but the enumeration of two billion graphs and the largest certificates
  are far beyond what the kernel can now do.
* *Independent checks.* All the runs reported here were made by the
  author.
* *Dependence on Flyspeck.* The proof is a port. It gives no new
  mathematical proof of the conjecture, and it is no easier to read as mathematics
  than [4].
* *Versions.* The proof is tied to one version of Lean, of Mathlib and
  of `realfp`, and will need work to follow later ones.

## Reproduction

The sources are at <https://github.com/schlafly1/kepler>, at the tag `arxiv-v1`. With Lean's installer
`elan`:

```
git clone --branch arxiv-v1 https://github.com/schlafly1/kepler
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

On a computer with 20 cores and one GPU with 24 GB the build took 2 hours 27
minutes from a fresh copy (35 CPU-hours): the classification 12 CPU-hours in 65
modules and the derivation of the 541 records 10 CPU-hours, which with the
implication took 85 minutes side by side on the 20 cores; then the 813 modules
of the inequalities, 62 minutes. A second run from a fresh copy, with the
certificates downloaded from the release, took 2 hours 25 minutes for the build
(84 and 60 minutes for the two parts) and 2 hours 51 minutes in all. This
computer is `proart`: Windows 11 on ARM64, with Ubuntu under WSL 2, 20
cores, 78 GiB of memory for WSL, and an NVIDIA RTX Spark N1X with 24 GB. The
times of Table 1 and of the abstract are for this computer.

The same fast check with `iv-gpu` was run on other computers in December
2026.

* `spark`, an NVIDIA DGX Spark with a GB10, native Linux on ARM64, 20
  cores and 122 GiB of unified memory: 2 hours 40 minutes in all, with a peak of
  71.6 GiB of memory.
* `kepler`, Windows 11 on ARM64 under WSL 2, 20 cores, 49 GiB of
  memory for WSL, and an RTX Spark N1X with 64 GB: 3 hours 56 minutes with the
  default of 8 workers. With 20 workers it took 3 hours 37 minutes, but the
  workers filled the memory and the swap.
* `aegis`, Windows 11 on x86-64 under WSL 2, 32 cores, 31 GiB of
  memory for WSL, and a 16 GB RTX 4080 SUPER: about 5 hours 54 minutes, counted
  in two parts. The first stage, with 4 workers, took 3 hours 29 minutes, and the
  later stages, with `GPU_JOBS=2`, took 2 hours 25 minutes, starting from
  the first stage already built.

With the checker `iv-tape` on the CPU, which adds no GPU axiom, a run on
`gx10`, a 20-core ARM workstation, took 7 hours 52 minutes on 21 December
2026, before the slow parts were divided. A complete run with the pure Lean
checker (`IV64_BACKEND=pure`, `REALFP_GRID_CHECK=lean`) has not
finished.

The slow check makes the stored data and the generated files again and then
checks the whole proof: `bash scripts/rebuild_slow.sh FLYSPECK`, with a
checkout of Flyspeck. On the same computer it took 7 hours 2 minutes from a
fresh copy (66 CPU-hours). The generated files came out unchanged and the case
trees of the linear programs identical to the stored ones, in 23 minutes; the
search and the check of all 982 certificates of the inequalities took 5 hours
(4 processes on the GPU), after 84 minutes for the parts that do not use the
GPU. The axioms were the same.

## Conclusion

The Kepler conjecture is now a theorem of Lean 4, in one system and with no
hypotheses. The proof can be checked in a few hours on one computer, at the price
of trusting compiled code. The proof can also be checked in a pure Lean mode,
with no C or GPU code, but that takes weeks on one computer and has not yet been
run to completion.

## Acknowledgments

This work rests on Flyspeck [1, 2], and on the work of
Thomas Hales, Samuel Ferguson and the Flyspeck collaborators. The strategy of the
proof, the reductions and the formulas are theirs. The definitions of the
packing, fan, hypermap and tame graph chapters, the 541 nonlinear inequalities,
the 812 prepared inequalities from which they follow, the model of the linear
programs with its case splits, and the archive of tame graphs were all taken from
the Flyspeck sources, by hand or by a script. The Lean proof follows their chain
of lemmas, and this paper gives their names for the lemmas so that the two can be
compared. The enumeration of tame graphs and the plan of its completeness proof
come from the Isabelle development of Bauer and Nipkow [11]. The
linear-programming certificates, the subdivisions of the inequalities, and many
of the Lean proofs are new, but without Flyspeck there would have been nothing to
certify.

Flyspeck set a high standard of trust. Its text, linear programs and nonlinear
inequalities were checked by the small kernel of HOL Light. The text of the
implication is about 19 MB, the linear programs took about 15 hours, and the
nonlinear inequalities took about 5,000 processor-hours on a cloud service and
were later checked again. Its limitations came from the size of the task. No
single session holds the whole proof. The tame graph classification was proved in
Isabelle, with generated code, and enters the final HOL Light theorem as a
hypothesis whose statement was translated by hand; the nonlinear inequalities
were proved in many separate sessions, whose results were combined in a modified
version of HOL Light. The aim here was to remove those joints and to shorten the
time, and it was possible only because Flyspeck had already found a proof that a
computer can check.

This work also depends heavily on Lean 4.37.1, Mathlib 4.37.1, and `realfp` 0.3.1 (commit `1ec1e42`).
Lean entirely replaces the proof assistants used by Flyspeck. The details of the new
Kepler proofs are quite a bit different from Flyspeck, because the new ones are written
in Lean and build on the large body of theorems in Mathlib. The library `realfp`
does all the number crunching, generating and checking the interval certificates for the linear programs and for hundreds of nonlinear inequalities.

I used AI tools extensively to import the Flyspeck formulas, inequalities, reductions, and proofs,
and to generate new Lean proofs.
I also used several x86-64 and ARM64 GPU computers, some with as much as 128 GB of memory.
The computers did the number crunching and Lean verification. I also used AI tools to manage
computer runs, edit documents, and maintain the public repository.

## References

1. T. Hales, M. Adams, G. Bauer, T. D. Dang, J. Harrison, L. T. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, Q. T. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, T. H. A. Ta, N. T. Tran, T. D. Trieu, J. Urban, K. Vu, R. Zumkeller, *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2. [doi:10.1017/fmp.2017.1](https://doi.org/10.1017/fmp.2017.1). arXiv:1501.02155.

2. The Flyspeck project, <https://github.com/flyspeck/flyspeck>.

3. T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185. [doi:10.4007/annals.2005.162.1065](https://doi.org/10.4007/annals.2005.162.1065).

4. T. C. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, London Mathematical Society Lecture Note Series 400, Cambridge University Press, 2012. [doi:10.1017/CBO9781139193894](https://doi.org/10.1017/CBO9781139193894).

5. T. Hales, *The formal proof of the Kepler conjecture: a critical retrospective*, 2024. arXiv:2402.08032.

6. C. Marchal, *Study of the Kepler's conjecture: the problem of the closest packing*, Mathematische Zeitschrift 267 (2011), 737–765. [doi:10.1007/s00209-009-0644-2](https://doi.org/10.1007/s00209-009-0644-2).

7. C. F. Gauss, *Untersuchungen über die Eigenschaften der positiven ternären quadratischen Formen von Ludwig August Seeber*, Göttingische gelehrte Anzeigen, July 1831. Reprinted in Journal für die reine und angewandte Mathematik 20 (1840), 312–320.

8. L. Fejes Tóth, *Lagerungen in der Ebene, auf der Kugel und im Raum*, Springer, 1953.

9. T. Nipkow, G. Bauer and P. Schultz, *Flyspeck I: Tame graphs*, in: Automated Reasoning (IJCAR 2006), Lecture Notes in Computer Science 4130, Springer, 2006, 21–35. [doi:10.1007/11814771_4](https://doi.org/10.1007/11814771_4).

10. T. Nipkow, *Verified efficient enumeration of plane graphs modulo isomorphism*, in: Interactive Theorem Proving (ITP 2011), Lecture Notes in Computer Science 6898, Springer, 2011, 281–296. [doi:10.1007/978-3-642-22863-6_21](https://doi.org/10.1007/978-3-642-22863-6_21).

11. G. Bauer and T. Nipkow, *Flyspeck I: Tame graphs*, Archive of Formal Proofs, 2006. <https://isa-afp.org/entries/Flyspeck-Tame.html>

12. A. Solovyev and T. C. Hales, *Formal verification of nonlinear inequalities with Taylor interval approximations*, NASA Formal Methods 2013, Lecture Notes in Computer Science 7871, Springer, 2013, 383–397. [doi:10.1007/978-3-642-38088-4_26](https://doi.org/10.1007/978-3-642-38088-4_26).

13. S. Hariharan, C. Birkbeck, S. Lee, H. K. G. Ma, B. Mehta, A. Poiroux and M. Viazovska, *Progress in formalizing sphere packing in dimension 8*, 2026. arXiv:2604.23468.

14. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625–635. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).

15. The mathlib Community, *The Lean mathematical library*, Proceedings of CPP 2020, ACM, 2020, 367–381. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).

16. R. Schlafly, *realfp*, <https://github.com/schlafly1/realfp>.

17. R. Schlafly, *The Flyspeck nonlinear inequalities in Lean 4*, 2026, <https://github.com/schlafly1/kepler/blob/arxiv-v1/doc/inequalities.pdf>.

18. R. Schlafly, *The classification of tame graphs in Lean 4*, 2026, <https://github.com/schlafly1/kepler/blob/arxiv-v1/doc/tame_graphs.pdf>.

19. R. Schlafly, *The Flyspeck linear programs in Lean 4*, 2026, <https://github.com/schlafly1/kepler/blob/arxiv-v1/doc/linear_programs.pdf>.

20. Q. Huangfu and J. A. J. Hall, *Parallelizing the dual revised simplex method*, Mathematical Programming Computation 10 (2018), 119–142. [doi:10.1007/s12532-017-0130-5](https://doi.org/10.1007/s12532-017-0130-5).
