/-
Enclosures of the irrational constants of the Flyspeck linear programs (written by lpconst.py).
The intervals of lpexact.py contain the intervals proved here.
-/
import RealFPMathlib.Front

namespace FlyspeckLP

noncomputable def sol0 : ℝ := 3 * Real.arccos (1 / 3) - Real.pi
noncomputable def rho218 : ℝ := 1 + sol0 / Real.pi * (1 - (2.52 - 2.18) / 0.52)

theorem pi_encl : (3.141592653589693238462643383280 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 3.141592653589893238462643383279 := by
  constructor <;> realfp

theorem sqrt8_encl : (2.828427124746090097603377448420 : ℝ) ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ 2.828427124746290097603377448419 := by
  constructor <;> realfp

theorem sol0_encl : (0.551285598432430807942144151400 : ℝ) ≤ sol0 ∧ sol0 ≤ 0.551285598432630807942144151400 := by
  unfold sol0
  constructor <;> realfp

theorem rho218_encl : (1.060742957877925367096042782895 : ℝ) ≤ rho218 ∧ rho218 ≤ 1.060742957877951270951118763993 := by
  unfold rho218 sol0
  constructor <;> realfp

#print axioms pi_encl
#print axioms sqrt8_encl
#print axioms sol0_encl
#print axioms rho218_encl

end FlyspeckLP
