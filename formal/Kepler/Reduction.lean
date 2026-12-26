/-
The Kepler conjecture from the classification of tame graphs alone.

This is `Kepler.kepler_conjecture` (`Kepler/Skeleton.lean`) without its last step: the nonlinear
inequalities are proved and used, and the classification of tame graphs is a hypothesis.  The
module does not import `KeplerTameCheck`, the runs of the enumeration of tame graphs (65 modules,
12 CPU-hours), so it can be built without them:

    lake build Kepler.Reduction

`Kepler/Skeleton.lean` proves the hypothesis (`Kepler.tame_classification`).
-/
import Kepler.Statement
import KeplerIneq.Derive.All
import KeplerIneq.PrepLib.All
import KeplerSample.EdgeModelProof

namespace Kepler

/-- Flyspeck's `the_nonlinear_inequalities`, proved. -/
theorem the_nonlinear_inequalities : Flyspeck.TheNonlinearInequalities :=
  Flyspeck.theNonlinearInequalities_of_prepared Flyspeck.preparedNonlinear Flyspeck.preparedConstants

/-- The Kepler conjecture, given the classification of tame graphs. -/
theorem kepler_conjecture_of_classification (hclass : Tame.TameClassification) :
    KeplerConjecture :=
  Sample.kepler_conjecture_of_nonlinear the_nonlinear_inequalities hclass

end Kepler
