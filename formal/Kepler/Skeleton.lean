/-
The skeleton of the proof of the Kepler conjecture.

Flyspeck's final theorem (`text_formalization/general/the_kepler_conjecture.hl`) is

    |- import_tame_classification /\ the_nonlinear_inequalities ==> the_kepler_conjecture

and the two hypotheses are established by computation: the classification of tame plane graphs
(Isabelle) and the nonlinear inequalities (HOL Light).  The linear programs are used inside the
proof of the implication.

This file states the same decomposition in Lean.  Every `sorry` below is a part of the proof that
is not yet in Lean; nothing else in this project uses `sorry`.

| Item | Status |
|---|---|
| `KeplerConjecture` | stated (`Kepler.Statement`) |
| `Tame.TameClassification` | stated; proved from the computation and one open lemma |
| `Tame.tameEnumArchive` | proved (`KeplerTame.Computation`, by `native_decide`) |
| `Tame.tameMaxGon` | proved (`KeplerTame.MaxGon`) |
| `tameEnumComplete` | `sorry`: proved in Isabelle, to be ported |
| `NonlinearInequalities` | `sorry`: the definition itself is missing, see below |
| `nonlinear_inequalities` | `sorry`: see below |
| `kepler_of_tame_and_nonlinear` | `sorry`: the body of the Flyspeck proof |
-/
import Kepler.Statement
import KeplerTame.Computation
import KeplerTame.MaxGon

namespace Kepler

/-! ### The tame graph classification -/

/-- The pruned enumeration loses no tame graph.  Proved in Isabelle (`TameEnum_comp`). -/
theorem tameEnumComplete : Tame.TameEnumComplete := sorry

/-- Every tame plane graph is isomorphic to one of the 19,715 graphs of the archive. -/
theorem tame_classification : Tame.TameClassification :=
  Tame.tameClassification_of tameEnumComplete Tame.tameMaxGon Tame.tameEnumArchive

/-! ### The nonlinear inequalities

Flyspeck's `the_nonlinear_inequalities` is a conjunction of several hundred inequalities about
functions of the edge lengths of simplices (dihedral angle, solid angle, volume and so on), defined
through the geometry of `ℝ³`.

The folder `inequalities` of this repository proves 812 Lean theorems, the records of Flyspeck's
`prep.hl`, which suffice for `the_nonlinear_inequalities` in Flyspeck.  They are stated with
transcribed, partly simplified definitions of those functions, repeated in each file.  To replace
the two `sorry`s below one needs: the Flyspeck definitions in Lean, the statement of the
conjunction, and the proof that the 812 theorems imply it. -/

/-- Flyspeck's `the_nonlinear_inequalities`.  Not yet defined in Lean. -/
def NonlinearInequalities : Prop := sorry

theorem nonlinear_inequalities : NonlinearInequalities := sorry

/-! ### The reduction

This is the mathematical body of the Hales proof: from a counterexample one obtains a tame plane
graph, and the linear programs of each archive graph (folder `linear_programs`) exclude it. -/

/-- Flyspeck: `import_tame_classification /\ the_nonlinear_inequalities ==> the_kepler_conjecture`. -/
theorem kepler_of_tame_and_nonlinear :
    Tame.TameClassification → NonlinearInequalities → KeplerConjecture := sorry

/-- The Kepler conjecture. -/
theorem kepler_conjecture : KeplerConjecture :=
  kepler_of_tame_and_nonlinear tame_classification nonlinear_inequalities

end Kepler
