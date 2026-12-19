/-
The end of the chain from a contravening packing to a contradiction
(`general/the_main_statement.hl`, second half of `kepler_conjecture_with_assumptions`), with the
linear programs proved (`LpTreesAll.lean`).

* `no_contravening_of_nonlinear`: there is no contravening packing, from the nonlinear
  inequalities and the classification of tame graphs.

`Tame.TameClassification` is proved in `Kepler/Skeleton.lean` (`Kepler.tame_classification`); it
is a hypothesis here so that this library does not depend on that computation.
-/
import KeplerSample.NoContravening
import KeplerSample.LpTreesAll

namespace Kepler.Sample

/-- No contravening packing, from the nonlinear inequalities and the classification of tame
graphs. -/
theorem no_contravening_of_nonlinear (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (V : Set Space) : ¬ contravening V :=
  no_contravening_tm h.kcblrqc_ineq_def h.lp_ineqs h.main_nonlinear_terminal_v11 hclass
    (linearProgrammingResults_archive h.kcblrqc_ineq_def) V

end Kepler.Sample
