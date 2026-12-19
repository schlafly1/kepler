/-
Sample port, stage 36 of `linear_programming_results`: a case of the linear programs that passes
the check `Tame.caseCheck` is impossible.

* `allRows_hold`: the rows of a case hold when its hypotheses do;
* `false_of_caseCheck`: the hypotheses of a checked case cannot all hold at a contravening
  packing.
-/
import KeplerSample.LpCase
import KeplerSample.LpRealfp
import KeplerTame.LpLeaf

namespace Kepler.Sample
open Set Function Real

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- The rows of a case hold when its hypotheses do. -/
theorem allRows_hold (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V)
    (hmain : lpMainEstimate) {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.allRows L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact headRowsAll_hold hc ht cV r hr
  · exact caseRows_hold hc hmain hstd hF r hr

/-- The hypotheses of a case that passes the check cannot all hold at a contravening packing. -/
theorem false_of_caseCheck (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V)
    (hmain : lpMainEstimate) {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {y : FloatArray}
    (hy : Tame.caseCheck L c y = true) : False :=
  false_of_leafCheck hc ht cV (allRows_hold hc ht cV hmain hstd hF) hy

end Kepler.Sample
