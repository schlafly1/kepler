/-
The five leaf linear programs of the tame graph 100414090850, as one batch theorem.
Check it from realfp's RealFPMathlib directory:  lake lean /path/to/sample.lean
-/
import RealFPMathlib.LP.BatchTactic
open RealFP.LP.F
namespace FlyspeckLP

def L_100414090850_0 : Array IntLP := IntLP.parseMany (include_str "100414090850.c000.lps")
theorem T_100414090850_0 : ∀ D ∈ L_100414090850_0, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
  realfp_lp (cert := "100414090850.c000.certs") (bound := true)
#print axioms T_100414090850_0

end FlyspeckLP
