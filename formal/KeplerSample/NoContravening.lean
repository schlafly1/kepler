/-
Sample port: the chain from a contravening packing to a contradiction
(`general/the_main_statement.hl`, second half of `kepler_conjecture_with_assumptions`), with
`restricted_hypermaps_are_planegraphs_v4` proved.

`no_contravening''` (`Wmlnymd.lean`) and `no_contravening_arrows` (`PolyConvex.lean`) take
`RestrictedHypermapsArePlanegraphs` as a hypothesis, as their files come before its proof
(`PlaneGraphsProof.lean`).  Here it is discharged.

* `no_contravening_plane`: no contravening packing, from the records of the nonlinear
  inequalities, the main estimate, the classification of tame graphs and the linear programs;
* `no_contravening_tm`: the same with the main estimate proved from the record
  `main_nonlinear_terminal_v11`.

`Tame.TameClassification` is proved in `Kepler/Skeleton.lean` (`Kepler.tame_classification`).
-/
import KeplerSample.PlaneGraphsProof
import KeplerSample.ScsArrowsAll

namespace Kepler.Sample

/-- No contravening packing, without the hypothesis `RestrictedHypermapsArePlanegraphs`. -/
theorem no_contravening_plane (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (hmain : lpMainEstimate) (hclass : Tame.TameClassification)
    (hlp : LinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V :=
  no_contravening'' ineqs lp hmain hclass restricted_hypermaps_are_planegraphs hlp V

/-- No contravening packing, from the records of the nonlinear inequalities, the classification
of tame graphs and the linear programs. -/
theorem no_contravening_tm (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (tm : Flyspeck.P_main_nonlinear_terminal_v11) (hclass : Tame.TameClassification)
    (hlp : LinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V :=
  no_contravening_plane ineqs lp (lpMainEstimate_of_tm tm) hclass hlp V

end Kepler.Sample
