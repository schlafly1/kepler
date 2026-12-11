import RealFPGrid
open Real
set_option maxHeartbeats 0
set_option linter.unusedVariables false

/-! Flyspeck definitions (text_formalization/general/sphere.hl), transcribed for realfp sampling.
`dih_x` is stated in its `dihatn_x` form `π/2 + arctan(-Δ4/√(4 x1 Δ))`, equal to `dih_x` where Δ > 0. -/
namespace FS
noncomputable def dX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6) + x3*x6*(x1+x2-x3+x4+x5-x6)
    - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6
noncomputable def d4X (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6 + x1*(-x1+x2+x3-x4+x5+x6)
noncomputable def dihX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  π / 2 + Real.arctan (-d4X x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * dX x1 x2 x3 x4 x5 x6))
noncomputable def yOfX (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  f (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def dihY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := dihX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def dih2Y (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := dihY y2 y1 y3 y5 y4 y6
noncomputable def dih3Y (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := dihY y3 y1 y2 y6 y4 y5
noncomputable def solY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 - π
noncomputable def deltaY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := dX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def d4Y (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := d4X (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def x1DeltaX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x1 * dX x1 x2 x3 x4 x5 x6
noncomputable def d4SqX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := d4X x1 x2 x3 x4 x5 x6 ^ 2
noncomputable def x1DeltaY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := x1DeltaX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def d4SqY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := d4SqX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)
noncomputable def ly (y : ℝ) : ℝ := 1 - (y - 2) / (52/100)
noncomputable def const1 : ℝ := (3 * Real.arccos (1/3) - π) / π
noncomputable def rho (y : ℝ) : ℝ := 1 + const1 - const1 * ly y
noncomputable def lnazim (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := ly y1 * dihY y1 y2 y3 y4 y5 y6
noncomputable def rhazim (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := rho y1 * dihY y1 y2 y3 y4 y5 y6
noncomputable def taum (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  solY y1 y2 y3 y4 y5 y6 * (1 + const1)
    - const1 * (lnazim y1 y2 y3 y4 y5 y6 + lnazim y2 y3 y1 y5 y6 y4 + lnazim y3 y1 y2 y6 y4 y5)
noncomputable def upsX (x1 x2 x6 : ℝ) : ℝ := -x1*x1 - x2*x2 - x6*x6 + 2*x1*x6 + 2*x1*x2 + 2*x2*x6
noncomputable def etaY (y1 y2 y3 : ℝ) : ℝ :=
  Real.sqrt ((y1^2 * y2^2 * y3^2) / upsX (y1^2) (y2^2) (y3^2))
noncomputable def rhoX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1*x1*x4*x4 - x2*x2*x5*x5 - x3*x3*x6*x6 + 2*x1*x2*x4*x5 + 2*x1*x3*x4*x6 + 2*x2*x3*x5*x6
noncomputable def rad2X (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhoX x1 x2 x3 x4 x5 x6 / (dX x1 x2 x3 x4 x5 x6 * 4)
end FS
open FS
set_option realfp.grid.fast true
set_option trace.interval true
