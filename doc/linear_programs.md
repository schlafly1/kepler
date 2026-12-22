# The Flyspeck linear programs in Lean 4: 42,501 infeasibility certificates checked in three minutes

Roger Schlafly

Draft of 11 December 2026

## Abstract

The formal proof of the Kepler conjecture (Flyspeck) eliminates each of 19,715 tame planar graphs by linear programming. Flyspeck reports about 15 hours for the verification of these linear programs in HOL Light. We regenerated all of them from Flyspeck's own model, in exact rational arithmetic with interval enclosures for the irrational constants, and checked in Lean 4 with the realfp library that every one is infeasible. There are 42,501 linear programs, each with 660 to 1,111 variables and 1,126 to 2,217 rows. On one 20-core workstation the search for the case splits and certificates took 31 minutes, and Lean checked all certificates in 3 minutes 18 seconds, with no `sorry`. For every graph there is one Lean theorem: each linear program of the graph is infeasible for every choice of real data inside the stated intervals. The result is narrower than Flyspeck's. The certificate check relies on compiled code (`native_decide`); the exhaustiveness of the case splits and the correspondence between the linear programs and sphere packings are not proved in Lean. We state exactly what is checked and what is trusted.

## 1. Background

Flyspeck [1] is the formal verification of Hales's proof of the Kepler conjecture [2]. The proof reduces the conjecture to three computations: the classification of tame planar graphs, a list of nonlinear inequalities, and a family of linear programs. A companion manuscript treats the nonlinear inequalities. This one treats the linear programs.

A counterexample to the Kepler conjecture would give rise to a tame graph together with real quantities attached to its nodes, edges and faces: lengths, angles, solid angles and so on. These quantities satisfy linear relations, and the nonlinear inequalities supply further linear relations between them. Flyspeck's archive lists 19,715 tame graphs. For each one, the linear relations are collected into a linear program, and the proof shows that the program has no solution that also satisfies the condition for a counterexample. When the program does have such a solution, the case is divided, for example according to whether a certain edge is shorter or longer than 2.25, and each part gets its own, stronger, linear program [3].

In Flyspeck the linear programs were solved with GLPK, and their dual solutions were turned into HOL Light proofs by Solovyev and Hales [4]. The Flyspeck sources state that this verification takes about 15 hours (on a 2 GHz Mac mini with 2 GB of memory).

realfp is a Lean 4 library for proofs by certified numerical computation. Its linear programming module checks a certificate of infeasibility: a vector of floating-point dual multipliers, verified in outward-rounded interval arithmetic.

## 2. The linear programs

### 2.1 The model

Flyspeck states the linear programs in one model file in the GNU MathProg language (`formal_lp/glpk/head.mod` and `body.mod`, about 1,000 lines). A small data file describes a case: the graph, and for each face, node and edge the sets it belongs to. GLPK instantiates the model for that case.

The model has 20 families of variables, among them

- `yn[i]`, the distance of node `i` from the origin, in [2, 2.52];
- `ye[i,j]`, the length of an edge, in [2, 3];
- `azim[i,j]`, an angle at node `i` in face `j`, in [0, π];
- `sol[j]` and `tau[j]`, the solid angle and a weighted excess of face `j`;
- `ln[i]`, a linear function of `yn[i]`, in [0, 1].

Every variable has finite bounds. The rows are of three kinds: linear identities (for example, the angles around a node sum to 2π), definitions of the sets of a case (an edge in the set of short edges has length at most 2.25), and 123 families of linear inequalities that come from the nonlinear inequalities and hold for the faces of a given type.

One row, called `main`, is the condition for a counterexample:

    sum over nodes i of ln[i]  ≥  12.

A case is eliminated when the linear program including `main` is infeasible.

### 2.2 The constants

The model contains four irrational constants: π, √8, sol0 = 3 arccos(1/3) − π, and rho218 = 1 + (sol0/π)(1 − (2.52 − 2.18)/0.52). The model file gives them as 17-digit decimals. They occur as right-hand sides (2π, 4π, π + sol0, √8) and as coefficients of variables (1 + sol0/π, sol0/π, rho218). All other numbers in the model are decimal literals with a few digits, which are exact rationals.

### 2.3 Case splitting

We ported the branching of Flyspeck's `lpproc.ml` and `hard_lp.ml` to Python. A node of the case tree is solved as a linear program without `main`, maximising the sum of the `ln[i]`. If the maximum is at most 11.9999 (Flyspeck's threshold) or the program is infeasible, the node is a leaf. Otherwise it is split:

- a quadrilateral face into 5 cases, a pentagon into 11, a hexagon into 7, according to which diagonals are short;
- a triangle into two cases, by whether its edge lengths sum to at most or at least 6.25;
- a node into two cases, by `yn` at 2.18 or at 2.36;
- an edge into two cases, by `ye` at 2.25.

For 15 graphs that Flyspeck lists as hard, the choice of the triangle, node or edge to split follows Flyspeck's heuristic, which compares the angles in the solution of the linear program with the angles computed from its lengths.

A split changes the linear program in two ways. It adds the rows that define the case, and it turns on the inequality families that are valid only in that case. The second effect is what makes the children stronger than the parent.

## 3. Method

### 3.1 Exact data

GLPK computes in floating point, so the coefficients it produces are rounded. In a first run we used them as they were. The checked statements were then about linear programs close to the intended ones, with π replaced by a 17-digit decimal.

For the run reported here, every row is evaluated a second time, exactly. GLPK still instantiates the model: it determines which variables and rows exist for a case, which is integer work. A small evaluator (`lpexact.py`, 250 lines) parses the bodies of the model's 174 row families and 23 variable declarations and evaluates each row in rational arithmetic. Decimal literals are exact rationals. The four irrational constants are rational intervals of half-width 10⁻¹³, and interval arithmetic carries them through sums, products and quotients.

Two safeguards apply. Every exact coefficient, right-hand side and bound is compared with GLPK's floating-point value and must agree to 10⁻⁹, and the set of variables in each row must be the same, so an error in our parser would be noticed. And a Lean file, `Constants.lean`, proves that the four intervals contain the true constants. Those proofs use realfp's kernel-checked interval tactic and depend on the three standard axioms only.

On average a linear program has 236 interval entries. The rest of its roughly 5,500 nonzero entries are exact rationals.

### 3.2 Certificates

Write a linear program as rows aᵢ·x ≤ bᵢ or aᵢ·x = bᵢ and bounds l ≤ x ≤ u. For any multipliers y with yᵢ ≥ 0 on the inequality rows, and r = −Aᵀy, every feasible x satisfies

    0 = Σ yᵢ (aᵢ·x) + r·x ≤ Σ yᵢ bᵢ + Σⱼ max(rⱼ lⱼ, rⱼ uⱼ).

If the right side is negative, there is no feasible x. This is the bound of Neumaier and Shcherbina [5]. It does not require Aᵀy = 0 exactly, because the bounds on x absorb the residual r, so a floating-point y is enough.

The vector y comes from the search at no extra cost. The solver (HiGHS [6], through scipy) returns the dual solution of "maximise the sum of ln without `main`", and that vector together with multiplier 1 on `main` is a certificate. For 195 leaves the program is infeasible even without `main`, the solver returns no duals, and realfp's tool computes a certificate from a phase-one problem.

realfp evaluates the right side in outward-rounded binary64 interval arithmetic. With interval data the only change is that the entries of A and b enter as intervals. The statement proved is then about every real linear program whose data lie in the intervals.

### 3.3 The Lean statements

The linear programs of a graph are stored as one text file, and their certificates as another. The Lean file for a graph reads

```lean
def L_100414090850_0 : Array IntLP :=
  IntLP.parseMany (include_str "100414090850.c000.lps")

theorem T_100414090850_0 : ∀ D ∈ L_100414090850_0, ∀ a b, D.Encl a b →
    ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
  realfp_lp (cert := "100414090850.c000.certs")
```

`IntLP` is realfp's type of linear programs with interval data. `D.Encl a b` says that the real coefficients `a` and right-hand sides `b` lie in the intervals of `D`, `D.inBox x` that `x` satisfies the bounds, and `D.feasibleWith a b x` that `x` satisfies the rows with the data `a`, `b`. The tactic evaluates the check for all linear programs of the list in one `native_decide`.

A graph with more than 200 leaves is divided into chunks of 200, each with a theorem of this form in its own module. A further file imports the modules and combines the chunk theorems into one theorem about the concatenated list. This keeps the memory of a Lean process below 5 GB.

## 4. Results

### 4.1 Hardware and software

The machine is a workstation with a 20-core Arm CPU (Cortex-X925 and Cortex-A725 cores), running Ubuntu 26.04 under WSL 2 with 80 GB of memory. No GPU was used. Software: Lean 4.36.0, Mathlib v4.36.0, realfp `f237f42`, Flyspeck `3294871`, GLPK 5.0, scipy 1.18.1 (HiGHS).

### 4.2 The search

| | |
|---|---|
| Graphs | 19,715 |
| Graphs infeasible at the root | 19,237 |
| Graphs that need splitting | 478 |
| Linear programs solved (tree nodes) | 61,724 |
| Leaves | 42,501 |
| Largest tree | 8,874 leaves |
| Greatest depth | 33 |
| Leaves without a certificate | 0 |

The splits were: 902 quadrilaterals, 88 pentagons, 13 hexagons, 5,250 triangles, 5,234 nodes and 7,736 edges. Flyspeck reports a tree of similar size, about 43,000 linear programs.

The trees are very uneven. Six graphs have more than 200 leaves, and five of them account for 17,391 leaves:

| Graph | Leaves | Time (one core) |
|---|---|---|
| 223336279535 | 8,874 | 1,867 s |
| 154005963125 | 3,120 | 712 s |
| 161847242261 | 2,899 | 720 s |
| 75641658977 | 1,741 | 344 s |
| 86506100695 | 757 | 244 s |
| 164470574315 | 281 | 66 s |

| Search | |
|---|---|
| Elapsed, 18 processes | 31 min 24 s |
| CPU, summed over graphs | 2.27 h |
| of which exact evaluation of the leaves | 1.28 h |
| of which certificate check in Python | 0.31 h |
| Peak memory of a process | 0.15 GB |

The elapsed time is that of the largest graph, which runs on one core. The exact evaluation in Python (0.11 s per leaf) costs more than solving the linear programs, and was not optimised.

### 4.3 The linear programs

| | Smallest | Median | Largest |
|---|---|---|---|
| Variables | 660 | 869 | 1,111 |
| Rows | 1,126 | 1,684 | 2,217 |

The text of the 42,501 linear programs takes 4.7 GB, about 110 KB each, and the certificates 1.2 GB. Neither is stored in the repository; they are regenerated in 31 minutes.

The checked bound must be negative. Its distribution over the leaves:

| | |
|---|---|
| Weakest (closest to zero) | −1.0 × 10⁻⁴ |
| Median | −0.196 |
| Leaves with bound above −10⁻³ | 453 |
| Leaves with bound above −10⁻² | 3,951 |

The weakest bounds sit at 10⁻⁴ because of the threshold 11.9999 in the search. The intervals for the constants have width 2 × 10⁻¹³ and binary64 rounding is near 10⁻¹⁶, so neither is close to mattering.

### 4.4 The Lean check

| | |
|---|---|
| Batch theorems | 19,800 |
| Lean files | 225 (219 with batches, 6 that combine chunks) |
| Files that pass | 225 |
| Elapsed, 10 processes | 3 min 18 s |
| Wall time, summed over files | 32 min |
| CPU | 44 min |
| Peak memory of a process | 4.6 GB |

That is 46 ms of wall time per linear program, including reading and parsing its text. There are no errors and no `sorry`. As a negative test, reversing the order of the certificates of one graph makes Lean reject the batch.

### 4.5 Comparison

| | Elapsed | Machine |
|---|---|---|
| Flyspeck, HOL Light (as stated in its sources) | about 15 h | Mac mini, 2 GHz, 2 GB |
| First run here: floating-point data, one theorem per linear program | 11 min 24 s | this workstation |
| This run: exact interval data, one theorem per graph | 3 min 18 s | this workstation |

The machines differ by many years and by the number of cores, so this is not a measurement of the methods. And the checks are not equivalent, as the next section explains. The fair conclusion is that the linear programs are a small part of the computation: under an hour in all, against 133 CPU-hours for the nonlinear inequalities.

The gain from the first run to this one comes from realfp's batch check, which makes one `native_decide` call per graph in place of one per linear program, and from a faster conversion of rationals to floating-point intervals.

## 5. What is trusted

### 5.1 Checked by Lean

For each graph, Lean checks that each stored linear program is infeasible for all data in its intervals. The soundness theorem of the check is proved in realfp from the three standard axioms. Its application uses `native_decide`: the check is run as compiled code, including realfp's C interval kernels, and Lean accepts the result. Each batch theorem therefore depends on one compiler-trust axiom. This is the same trust as in our proofs of the nonlinear inequalities.

Lean also checks, with standard axioms only, that the intervals for π, √8, sol0 and rho218 contain those numbers.

### 5.2 Not checked by Lean

**The data.** The theorems say "for all data in the intervals". That the linear program defined by Flyspeck's model lies in the intervals is the claim of our generator. It is supported by exact arithmetic and by the comparison with GLPK, and not by a Lean proof. In particular the enclosures of derived quantities such as sol0/π are computed by interval arithmetic in Python. A Lean proof would need the model itself as a Lean definition.

**The case tree.** Lean sees only leaves. That the leaves of a graph cover the root case is established by the Python search. Each split is exhaustive by its definition (a length is at most or at least 2.25), but this is not stated in Lean.

**Two deductions.** Flyspeck's `hard_lp.ml` strengthens a case by two deductions before solving it. One marks edges and triangles as long or short when that follows from the case. The other uses `main`: with 13 nodes, too many high nodes contradict it, and then the remaining nodes are low. Of the 61,724 tree nodes, 35,241 use such a deduction, nearly all in the 15 hard graphs. We ported the deductions as they are. No certificate checks them.

**The geometry.** That the rows of the linear programs hold for the quantities of a real packing is Flyspeck's theory of linear programming inequalities, proved in HOL Light. That the 19,715 graphs are all the tame graphs is a separate part of Flyspeck. Neither is in Lean.

**The search.** The search itself needs no trust, with the exception of the points above: a wrong dual vector is rejected by Lean.

### 5.3 What Flyspeck proves that we do not

Flyspeck's linear programs are HOL Light theorems, derived inside the logic from the nonlinear inequalities and the properties of tame hypermaps, and their infeasibility is proved by the HOL Light kernel. Our result replaces only the last step, the arithmetic of the certificates, and uses compiled code for it.

## 6. Notes on the method

**Use the original model.** The model has about 1,000 lines and 123 inequality families with six-digit coefficients. Letting GLPK instantiate it, and evaluating the row bodies of the same file a second time, avoids retyping any number.

**Exact evaluation with a floating-point cross-check.** The two evaluations are independent. GLPK supplies the structure and a check value for every number; the exact evaluator supplies the number. Agreement on all 42,501 linear programs is strong evidence that the evaluator reads the model as GLPK does.

**Intervals for the constants.** With interval data the irrational constants need no special treatment in the certificate. The margins are near 10⁻⁴ at worst and the intervals near 10⁻¹³.

**Duals from the search.** The search solves each leaf anyway. Its dual vector is the certificate, so no second solve is needed, except for the 195 leaves that are infeasible without `main`.

**Bounded variables.** Every variable of the model has finite bounds. This is what lets a floating-point dual vector serve as a rigorous certificate, since the residual of the dual equations is multiplied by a bounded quantity.

**Batches.** Checking one linear program takes milliseconds, and starting Lean with Mathlib takes seconds. One theorem per graph, and about 200 linear programs per Lean file, keeps the overhead small.

**Compiled checker.** The Lean files must be run through `lake lean`, which loads realfp's precompiled modules. Run with plain `lean`, the same check is interpreted and takes about six times longer.

## 7. Further work

The gaps of section 5.2 suggest the order of further work. The model can be written as a Lean function from a case to a linear program with real coefficients; the enclosure hypotheses of our theorems then become provable, and the theorems become statements about the true linear programs. The case tree can be represented in Lean with the covering property of each split as a lemma, and the two deductions can be replaced by certificates or proved. The correspondence with packings requires porting Flyspeck's theory of tame hypermaps and is a much larger task.

*Added 21 December 2026.* This has been carried out in the folder `formal` of the repository. The linear programs are generated inside Lean from the model, the case trees are checked by Lean with 40,265 certificates of infeasibility, and the correspondence with packings is proved by a port of Flyspeck's theory of tame hypermaps. With the nonlinear inequalities and the classification of tame graphs this gives the Kepler conjecture as a Lean theorem without hypotheses. The run reported in this manuscript is not used by that proof; it remains a separate check of the same linear programs. The manuscript `summary` describes the whole proof.

## 8. Reproduction

The repository https://github.com/schlafly1/kepler contains, in the folder `linear_programs`, the scripts, the logs and tables of the reported run, the case trees of all graphs, one graph in full as a sample, and step-by-step instructions (`REPRODUCE.md`).

## References

[1] T. Hales, M. Adams, G. Bauer, T. D. Dang, J. Harrison, L. T. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, Q. T. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, T. H. A. Ta, N. T. Tran, T. D. Trieu, J. Urban, K. Vu, R. Zumkeller, *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2.

[2] T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185.

[3] T. C. Hales, *Linear programs for the Kepler conjecture (extended abstract)*, in: Mathematical Software – ICMS 2010, Lecture Notes in Computer Science 6327, Springer, 2010.

[4] A. Solovyev and T. C. Hales, *Efficient formal verification of bounds of linear programs*, in: Intelligent Computer Mathematics, Lecture Notes in Computer Science 6824, Springer, 2011.

[5] A. Neumaier and O. Shcherbina, *Safe bounds in linear and mixed-integer linear programming*, Mathematical Programming 99 (2004), 283–296.

[6] Q. Huangfu and J. A. J. Hall, *Parallelizing the dual revised simplex method*, Mathematical Programming Computation 10 (2018), 119–142.
