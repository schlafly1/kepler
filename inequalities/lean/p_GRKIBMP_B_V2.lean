import RealFPGrid
import RealFPMathlib.Front
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Real
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! Flyspeck functions used by `nonlinear/prep.hl` (definitions from general/sphere.hl and
nonlinear/nonlin_def.hl), transcribed by hand for realfp sampling.  Simplifications:
* `dih_x` is the `dihatn` form `π/2 + arctan(-Δ4/√(4 x1 Δ))` (equal to the atn2 form where Δ > 0);
  `arclength` likewise.
* functions defined through `sqrt x * sqrt x` use `x` (equal for `x ≥ 0`).
* `hminus` is passed as an explicit argument `hm` where a body needs it. -/
namespace FS
noncomputable def unit6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := 1
noncomputable def proj_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x1
noncomputable def proj_x2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x2
noncomputable def proj_x3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x3
noncomputable def proj_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x4
noncomputable def proj_x5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x5
noncomputable def proj_x6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x6
noncomputable def sqrt_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt x1
noncomputable def sqrt_x2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt x2
noncomputable def sqrt_x3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt x3
noncomputable def sqrt_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt x4
noncomputable def sqrt_x5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt x5
noncomputable def sqrt_x6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt x6

noncomputable def sol0 : ℝ := 3 * Real.arccos (1/3) - π
noncomputable def tau0 : ℝ := 4 * π - 20 * sol0
noncomputable def mm1 : ℝ := sol0 * Real.sqrt 8 / tau0
noncomputable def mm2 : ℝ := (6 * sol0 - π) * Real.sqrt 2 / (6 * tau0)
noncomputable def const1 : ℝ := sol0 / π
noncomputable def ly (y : ℝ) : ℝ := 1 + (y - 2) * (0 - 1) / (252/100 - 2)
noncomputable def rho (y : ℝ) : ℝ := 1 + const1 - const1 * ly y
noncomputable def lfun (h : ℝ) : ℝ := (126/100 - h) / (126/100 - 1)
noncomputable def gchi (y : ℝ) : ℝ := 4 * mm1 / π - 504 * (mm2 / π) / 13 + 200 * y * (mm2 / π) / 13
noncomputable def bump (h : ℝ) : ℝ := (5/1000) * (1 - (h - 126/100)^2 / (13254/10000 - 126/100)^2)
noncomputable def flat_term (y : ℝ) : ℝ := sol0 * (y - 2 * (126/100)) / (2 * (126/100) - 2)
noncomputable def mu_y (y1 y2 y3 : ℝ) : ℝ := 12/1000 + (7/100) * (252/100 - y1) + (1/100) * (252/100 * 2 - y2 - y3)

noncomputable def delta_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6) + x3*x6*(x1+x2-x3+x4+x5-x6)
    - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6
noncomputable def delta_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x2*x3 - x1*x4 + x2*x5 + x3*x6 - x5*x6 + x1*(-x1+x2+x3-x4+x5+x6)
noncomputable def delta_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1*x4 + x2*x5 - x3*x5 - x2*x6 + x3*x6 + x4*(-x1+x2+x3-x4+x5+x6)
noncomputable def x1_delta_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := x1 * delta_x x1 x2 x3 x4 x5 x6
noncomputable def delta4_squared_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x4 x1 x2 x3 x4 x5 x6 ^ 2
noncomputable def delta_126_x (x3s x4s x5s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x x1 x2 x3s x4s x5s x6
noncomputable def delta_135_x (x2s x4s x6s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x x1 x2s x3 x4s x5 x6s
noncomputable def delta_234_x (x1s x5s x6s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x x1s x2 x3 x4 x5s x6s
noncomputable def deltaL_x (m6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x x1 x2 x3 x4 x5 m6
noncomputable def deltaL_x4 (m6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x4 x1 x2 x3 x4 x5 m6
noncomputable def ups_x (x1 x2 x6 : ℝ) : ℝ := -x1*x1 - x2*x2 - x6*x6 + 2*x1*x6 + 2*x1*x2 + 2*x2*x6
noncomputable def ups234_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := ups_x x2 x3 x4
noncomputable def rho_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1*x1*x4*x4 - x2*x2*x5*x5 - x3*x3*x6*x6 + 2*x1*x2*x4*x5 + 2*x1*x3*x4*x6 + 2*x2*x3*x5*x6
noncomputable def rad2_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rho_x x1 x2 x3 x4 x5 x6 / (delta_x x1 x2 x3 x4 x5 x6 * 4)
noncomputable def eta2_126 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := (x1*x2*x6) / ups_x x1 x2 x6
noncomputable def eta2_135 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := (x1*x3*x5) / ups_x x1 x3 x5
noncomputable def eta2_456 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := (x4*x5*x6) / ups_x x4 x5 x6
noncomputable def eulerA_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 + Real.sqrt x1 * (x2 + x3 - x4) / 2
    + Real.sqrt x2 * (x1 + x3 - x5) / 2 + Real.sqrt x3 * (x1 + x2 - x6) / 2
noncomputable def vol_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.sqrt (delta_x x1 x2 x3 x4 x5 x6) / 12

noncomputable def dih_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  π / 2 + Real.arctan (-delta_x4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * delta_x x1 x2 x3 x4 x5 x6))
noncomputable def dih2_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x x2 x1 x3 x5 x4 x6
noncomputable def dih3_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x x3 x1 x2 x6 x4 x5
noncomputable def dih4_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x x4 x2 x6 x1 x5 x3
noncomputable def dih5_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x x5 x1 x6 x2 x4 x3
noncomputable def dih6_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x x6 x1 x5 x3 x4 x2
noncomputable def sol_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dih_x x1 x2 x3 x4 x5 x6 + dih_x x2 x3 x1 x5 x6 x4 + dih_x x3 x1 x2 x6 x4 x5 - π
noncomputable def rhazim_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := rho (Real.sqrt x1) * dih_x x1 x2 x3 x4 x5 x6
noncomputable def rhazim2_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := rho (Real.sqrt x2) * dih_x x2 x3 x1 x5 x6 x4
noncomputable def rhazim3_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := rho (Real.sqrt x3) * dih_x x3 x1 x2 x6 x4 x5
noncomputable def gchi1_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := gchi (Real.sqrt x1) * dih_x x1 x2 x3 x4 x5 x6
noncomputable def gchi2_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := gchi (Real.sqrt x2) * dih2_x x1 x2 x3 x4 x5 x6
noncomputable def gchi3_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := gchi (Real.sqrt x3) * dih3_x x1 x2 x3 x4 x5 x6
noncomputable def gchi4_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := gchi (Real.sqrt x4) * dih4_x x1 x2 x3 x4 x5 x6
noncomputable def gchi5_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := gchi (Real.sqrt x5) * dih5_x x1 x2 x3 x4 x5 x6
noncomputable def gchi6_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := gchi (Real.sqrt x6) * dih6_x x1 x2 x3 x4 x5 x6

noncomputable def norm2hh_x (hm x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt x1 - hm - 13254/10000)^2 + (Real.sqrt x2 - 2)^2 + (Real.sqrt x3 - 2)^2
    + (Real.sqrt x4 - 2)^2 + (Real.sqrt x5 - 2)^2 + (Real.sqrt x6 - 2)^2
noncomputable def halfbump_x1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := bump (Real.sqrt x1 / 2)
noncomputable def halfbump_x4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := bump (Real.sqrt x4 / 2)

noncomputable def mu6_x (x1 x2 x3 : ℝ) : ℝ :=
  12/1000 + (7/100) * (252/100 - Real.sqrt x1) + (1/100) * (252/100 * 2 - Real.sqrt x2 - Real.sqrt x3)
noncomputable def mud_126_x_v1 (y3 y4 y5 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  mu_y y3 (Real.sqrt x1) (Real.sqrt x2) * Real.sqrt (delta_126_x (y3*y3) (y4*y4) (y5*y5) x1 x2 x3 x4 x5 x6)
noncomputable def mud_135_x_v1 (y2 y4 y6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  mu_y y2 (Real.sqrt x1) (Real.sqrt x3) * Real.sqrt (delta_135_x (y2*y2) (y4*y4) (y6*y6) x1 x2 x3 x4 x5 x6)
noncomputable def mud_234_x_v1 (y1 y5 y6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  mu_y y1 (Real.sqrt x2) (Real.sqrt x3) * Real.sqrt (delta_234_x (y1*y1) (y5*y5) (y6*y6) x1 x2 x3 x4 x5 x6)
noncomputable def mudLs_126_x (d1s d2s y3 y4 y5 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  mu6_x (y3*y3) x1 x2 * (1 / (d1s + d2s) * (delta_126_x (y3*y3) (y4*y4) (y5*y5) x1 x2 x3 x4 x5 x6 - d1s*d1s) + d1s)
noncomputable def mudLs_135_x (d1s d2s y2 y4 y6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  mu6_x (y2*y2) x1 x3 * (1 / (d1s + d2s) * (delta_135_x (y2*y2) (y4*y4) (y6*y6) x1 x2 x3 x4 x5 x6 - d1s*d1s) + d1s)
noncomputable def mudLs_234_x (d1s d2s y1 y5 y6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  mu6_x (y1*y1) x2 x3 * (1 / (d1s + d2s) * (delta_234_x (y1*y1) (y5*y5) (y6*y6) x1 x2 x3 x4 x5 x6 - d1s*d1s) + d1s)

/- edge2_flatD_x1 d x2 … x6 = quadratic_root_plus (abc_of_quadratic (fun x1 => d - delta_x x1 x2 … x6)) -/
noncomputable def e2c (d x2 x3 x4 x5 x6 : ℝ) : ℝ := d - delta_x 0 x2 x3 x4 x5 x6
noncomputable def e2a (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((d - delta_x 1 x2 x3 x4 x5 x6) + (d - delta_x (-1) x2 x3 x4 x5 x6)) / 2 - e2c d x2 x3 x4 x5 x6
noncomputable def e2b (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((d - delta_x 1 x2 x3 x4 x5 x6) - (d - delta_x (-1) x2 x3 x4 x5 x6)) / 2
noncomputable def edge2_flatD_x1 (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (-e2b d x2 x3 x4 x5 x6 + Real.sqrt (e2b d x2 x3 x4 x5 x6 ^ 2 - 4 * e2a d x2 x3 x4 x5 x6 * e2c d x2 x3 x4 x5 x6))
    / (2 * e2a d x2 x3 x4 x5 x6)
noncomputable def flat_term2_126_x (d p4 p5 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  flat_term (Real.sqrt (edge2_flatD_x1 d x1 x2 x6 p4 p5))
noncomputable def flat_term2_135_x (d p4 p6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  flat_term (Real.sqrt (edge2_flatD_x1 d x1 x3 x5 p4 p6))
noncomputable def flat_term2_234_x (d p5 p6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  flat_term (Real.sqrt (edge2_flatD_x1 d x2 x3 x4 p5 p6))

noncomputable def taud_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  flat_term (Real.sqrt x1) + Real.sqrt (delta_x x1 x2 x3 x4 x5 x6) * mu_y (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)
noncomputable def tdp (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := delta_x1 x1 x2 x3 x4 x5 x6 * 2 * Real.sqrt x1
noncomputable def tdpp (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := (-8) * x1 * x4 + delta_x1 x1 x2 x3 x4 x5 x6 * 2
noncomputable def taud_D1_num_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (-(7/100)) * delta_x x1 x2 x3 x4 x5 x6 + (1/2) * mu6_x x1 x2 x3 * tdp x1 x2 x3 x4 x5 x6
    + (sol0 / (52/100)) * Real.sqrt (delta_x x1 x2 x3 x4 x5 x6)
noncomputable def taud_D2_num_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (-(7/100)) * delta_x x1 x2 x3 x4 x5 x6 * tdp x1 x2 x3 x4 x5 x6
    - (1/4) * mu6_x x1 x2 x3 * (tdp x1 x2 x3 x4 x5 x6 * tdp x1 x2 x3 x4 x5 x6)
    + (1/2) * mu6_x x1 x2 x3 * delta_x x1 x2 x3 x4 x5 x6 * tdpp x1 x2 x3 x4 x5 x6
noncomputable def num1 (e1 e2 e3 a2 b2 c2 : ℝ) : ℝ :=
  -4 * (a2^2 * e1 + 8 * (b2 - c2) * (e2 - e3) - a2 * (16 * e1 + (b2 - 8) * e2 + (c2 - 8) * e3))
noncomputable def dnum1 (e1 e2 e3 x4 x5 x6 : ℝ) : ℝ := (16 - 2 * x4) * e1 + (x5 - 8) * e2 + (x6 - 8) * e3

noncomputable def arclength (a b c : ℝ) : ℝ :=
  π / 2 + Real.arctan ((c*c - a*a - b*b) / Real.sqrt (ups_x (a*a) (b*b) (c*c)))
noncomputable def arc_hhn : ℝ := arclength (2 * (126/100)) (2 * (126/100)) 2
noncomputable def arclength_x1 (a b x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := arclength (Real.sqrt x1) a b
noncomputable def arclength_x_123 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  arclength (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)
noncomputable def acs_sqrt_x1_d4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := Real.arccos (Real.sqrt x1 / 4)
noncomputable def asn797k (k x2 x3 x4 x5 x6 : ℝ) : ℝ := k * Real.arcsin (Real.cos (797/1000) * Real.sin (π / k))
noncomputable def asnFnhk (h k x3 x4 x5 x6 : ℝ) : ℝ :=
  k * Real.arcsin ((h * Real.sqrt 3 / 4 + Real.sqrt (1 - (h/2)^2) / 2) * Real.sin (π / k))
noncomputable def lfun_y1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := lfun y1
noncomputable def gamma2_x1_div_a_v2 (m x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (8 - x1) * Real.sqrt x1 / 24
    - (2 * (2 * mm1 / π) * (1 - Real.sqrt x1 / Real.sqrt 8) - (8 * mm2 / π) * m * lfun (Real.sqrt x1 / 2))

noncomputable def vol3_x_sqrt (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := vol_x 2 2 2 x1 x2 x6
noncomputable def vol3f_x_lfun (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (2 * mm1 / π) * (sol_x x1 x2 2 2 2 x6 + sol_x x2 x6 2 2 2 x1 + sol_x x6 x1 2 2 2 x2)
    - (8 * mm2 / π) * (lfun (Real.sqrt x1 / 2) * dih_x x1 x2 2 2 2 x6 + lfun (Real.sqrt x2 / 2) * dih_x x2 x6 2 2 2 x1
        + lfun (Real.sqrt x6 / 2) * dih_x x6 x1 2 2 2 x2)
noncomputable def vol3f_x_sqrt2_lmplus (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (2 * mm1 / π) * (2 * dih_x x1 x2 2 2 2 x6 + 2 * dih2_x x1 x2 2 2 2 x6 + 2 * dih6_x x1 x2 2 2 2 x6
        + dih3_x x1 x2 2 2 2 x6 + dih4_x x1 x2 2 2 2 x6 + dih5_x x1 x2 2 2 2 x6 - 3 * π)
    - (8 * mm2 / π) * (lfun (Real.sqrt x2 / 2) * dih2_x x1 x2 2 2 2 x6 + lfun (Real.sqrt x6 / 2) * dih6_x x1 x2 2 2 2 x6)

/- gamma3_x m4 = mk_456 vol_x - vol3f_456 m4, as a function of (x4, x5, x6) -/
noncomputable def gamma3_x (m4 x4 x5 x6 : ℝ) : ℝ :=
  vol_x 2 2 2 x4 x5 x6
    - ((sol_x x5 2 x4 2 x6 2 + sol_x x6 2 x5 2 x4 2 + sol_x x4 2 x6 2 x5 2) * (2 * mm1 / π)
       - (lfun (Real.sqrt x4 * (1/2)) * m4 * dih_x x4 2 x6 2 x5 2 + lfun (Real.sqrt x5 * (1/2)) * dih_x x5 2 x4 2 x6 2
           + lfun (Real.sqrt x6 * (1/2)) * dih_x x6 2 x5 2 x4 2) * (8 * mm2 / π))
noncomputable def gamma23_full8_x (m1 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  gamma3_x m1 x1 x2 x6 + gamma3_x m1 x1 x3 x5
    + (dih_x x1 x2 x3 x4 x5 x6 - (dih_x x1 x2 2 2 2 x6 + dih_x x1 2 x3 2 x5 2)) * (8/1000)
noncomputable def gamma23_keep135_x (m1 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  gamma3_x m1 x1 x3 x5 + (dih_x x1 x2 x3 x4 x5 x6 - dih_x x1 2 x3 2 x5 2) * (8/1000)
/-! matan-based functions (nonlinear/nonlin_def.hl), added for run 2 (realfp has `RealFP.matan`). -/
noncomputable def euler_a (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt (x1*x2*x3) + Real.sqrt x1*(x2 + x3 - x4)/2 + Real.sqrt x2*(x1 + x3 - x5)/2 +
    Real.sqrt x3*(x1 + x2 - x6)/2
noncomputable def sol_euler_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  RealFP.matan (delta_x x1 x2 x3 x4 x5 x6 / (4 * (euler_a x1 x2 x3 x4 x5 x6)^2)) / euler_a x1 x2 x3 x4 x5 x6
noncomputable def sol_euler246_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := sol_euler_x_div_sqrtdelta x4 x2 x6 x1 x5 x3
noncomputable def sol_euler345_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := sol_euler_x_div_sqrtdelta x5 x3 x4 x2 x6 x1
noncomputable def sol_euler156_x_div_sqrtdelta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := sol_euler_x_div_sqrtdelta x6 x1 x5 x3 x4 x2
noncomputable def dih_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  (Real.sqrt (4 * x1) / delta_x4 x1 x2 x3 x4 x5 x6) *
    RealFP.matan ((4 * x1 * delta_x x1 x2 x3 x4 x5 x6) / (delta_x4 x1 x2 x3 x4 x5 x6)^2)
noncomputable def dih3_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5
noncomputable def dih4_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x_div_sqrtdelta_posbranch x4 x2 x6 x1 x5 x3
noncomputable def dih5_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := dih_x_div_sqrtdelta_posbranch x5 x3 x4 x2 x6 x1
noncomputable def rhazim_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rho (Real.sqrt x1) * dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6
noncomputable def rhazim2_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := rhazim_x_div_sqrtdelta_posbranch x2 x3 x1 x5 x6 x4
noncomputable def rhazim3_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := rhazim_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5
noncomputable def tau_residual_x (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhazim_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 + rhazim2_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 +
    rhazim3_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6
/-- `mk_456 (rotateK f) x = f` at `(x5,2,x4,2,x6,2)` (K=5), `(x6,2,x5,2,x4,2)` (K=6), `(x4,2,x6,2,x5,2)` (K=4). -/
noncomputable def gamma3f_x_div_sqrtdelta (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  1/12 - ((sol_euler_x_div_sqrtdelta x5 2 x4 2 x6 2 + sol_euler_x_div_sqrtdelta x6 2 x5 2 x4 2 +
            sol_euler_x_div_sqrtdelta x4 2 x6 2 x5 2) * (2 * mm1 / π)
          - (lfun (Real.sqrt x4 * (1/2)) * m4 * dih_x_div_sqrtdelta_posbranch x4 2 x6 2 x5 2 +
             lfun (Real.sqrt x5 * (1/2)) * m5 * dih_x_div_sqrtdelta_posbranch x5 2 x4 2 x6 2 +
             lfun (Real.sqrt x6 * (1/2)) * m6 * dih_x_div_sqrtdelta_posbranch x6 2 x5 2 x4 2) * (8 * mm2 / π))
noncomputable def ldih_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  lfun (Real.sqrt x1 / 2) * dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6
noncomputable def ldih2_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := ldih_x_div_sqrtdelta_posbranch x2 x3 x1 x5 x6 x4
noncomputable def ldih3_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := ldih_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5
noncomputable def ldih5_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := ldih_x_div_sqrtdelta_posbranch x5 x3 x4 x2 x6 x1
noncomputable def ldih6_x_div_sqrtdelta_posbranch (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := ldih_x_div_sqrtdelta_posbranch x6 x1 x5 x3 x4 x2

/- generated from nonlinear/nonlin_def.hl by run3/patch_tr.py -/
noncomputable def cayleyR6u (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((-(((x1 * x1) * x4) * x4)) + ((((2 * x1) * x6) * x4) * x4)) - (((x6 * x6) * x4) * x4)) + ((((2 * x2) * x1) * x4) * x5)) - ((((2 * x2) * x6) * x4) * x5)) - ((((2 * x1) * x6) * x4) * x5)) + ((((2 * x6) * x6) * x4) * x5)) - (((x2 * x2) * x5) * x5)) + ((((2 * x2) * x6) * x5) * x5)) - (((x6 * x6) * x5) * x5)) - ((((2 * x2) * x1) * x4) * 4)) + ((((2 * x1) * x1) * x4) * 4)) + ((((2 * x2) * x6) * x4) * 4)) - ((((2 * x1) * x6) * x4) * 4)) + ((((2 * x2) * x2) * x5) * 4)) - ((((2 * x2) * x1) * x5) * 4)) - ((((2 * x2) * x6) * x5) * 4)) + ((((2 * x1) * x6) * x5) * 4)) - (((x2 * x2) * 4) * 4)) + ((((2 * x2) * x1) * 4) * 4)) - (((x1 * x1) * 4) * 4)) + ((((2 * x3) * x1) * x4) * 4)) - ((((2 * x3) * x6) * x4) * 4)) - ((((2 * x1) * x6) * x4) * 4)) + ((((2 * x6) * x6) * x4) * 4)) + ((((2 * x3) * x2) * x5) * 4)) - ((((2 * x3) * x6) * x5) * 4)) - ((((2 * x2) * x6) * x5) * 4)) + ((((2 * x6) * x6) * x5) * 4)) + ((((4 * x6) * x4) * x5) * 4)) - ((((2 * x3) * x2) * 4) * 4)) - ((((2 * x3) * x1) * 4) * 4)) + ((((4 * x2) * x1) * 4) * 4)) + ((((4 * x3) * x6) * 4) * 4)) - ((((2 * x2) * x6) * 4) * 4)) - ((((2 * x1) * x6) * 4) * 4)) - ((((2 * x1) * x4) * 4) * 4)) - ((((2 * x6) * x4) * 4) * 4)) - ((((2 * x2) * x5) * 4) * 4)) - ((((2 * x6) * x5) * 4) * 4)) + ((((2 * x2) * 4) * 4) * 4)) + ((((2 * x1) * 4) * 4) * 4)) - (((x3 * x3) * 4) * 4)) + ((((2 * x3) * x6) * 4) * 4)) - (((x6 * x6) * 4) * 4)) + ((((2 * x3) * 4) * 4) * 4)) + ((((2 * x6) * 4) * 4) * 4)) - (((4 * 4) * 4) * 4)) - (((((2 * x3) * x1) * x4) * (301/100)) * (301/100))) + (((((2 * x1) * x1) * x4) * (301/100)) * (301/100))) + (((((2 * x3) * x6) * x4) * (301/100)) * (301/100))) - (((((2 * x1) * x6) * x4) * (301/100)) * (301/100))) - (((((2 * x3) * x2) * x5) * (301/100)) * (301/100))) + (((((4 * x3) * x1) * x5) * (301/100)) * (301/100))) - (((((2 * x2) * x1) * x5) * (301/100)) * (301/100))) - (((((2 * x3) * x6) * x5) * (301/100)) * (301/100))) + (((((4 * x2) * x6) * x5) * (301/100)) * (301/100))) - (((((2 * x1) * x6) * x5) * (301/100)) * (301/100))) - (((((2 * x1) * x4) * x5) * (301/100)) * (301/100))) - (((((2 * x6) * x4) * x5) * (301/100)) * (301/100))) + (((((2 * x2) * x5) * x5) * (301/100)) * (301/100))) + (((((2 * x6) * x5) * x5) * (301/100)) * (301/100))) + (((((2 * x3) * x2) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x1) * 4) * (301/100)) * (301/100))) - (((((2 * x2) * x1) * 4) * (301/100)) * (301/100))) + (((((2 * x1) * x1) * 4) * (301/100)) * (301/100))) + (((((4 * x1) * x4) * 4) * (301/100)) * (301/100))) - (((((2 * x2) * x5) * 4) * (301/100)) * (301/100))) - (((((2 * x1) * x5) * 4) * (301/100)) * (301/100))) + (((((2 * x3) * x3) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x1) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x6) * 4) * (301/100)) * (301/100))) + (((((2 * x1) * x6) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x5) * 4) * (301/100)) * (301/100))) - (((((2 * x6) * x5) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * 4) * 4) * (301/100)) * (301/100))) - (((((2 * x1) * 4) * 4) * (301/100)) * (301/100))) + (((((2 * x5) * 4) * 4) * (301/100)) * (301/100))) - ((((x3 * x3) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x3) * x1) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - ((((x1 * x1) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x3) * x5) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x1) * x5) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - ((((x5 * x5) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((4 * x3) * x2) * x4) * (301/100)) * (301/100))) - (((((2 * x3) * x1) * x4) * (301/100)) * (301/100))) - (((((2 * x2) * x1) * x4) * (301/100)) * (301/100))) - (((((2 * x3) * x6) * x4) * (301/100)) * (301/100))) - (((((2 * x2) * x6) * x4) * (301/100)) * (301/100))) + (((((4 * x1) * x6) * x4) * (301/100)) * (301/100))) + (((((2 * x1) * x4) * x4) * (301/100)) * (301/100))) + (((((2 * x6) * x4) * x4) * (301/100)) * (301/100))) - (((((2 * x3) * x2) * x5) * (301/100)) * (301/100))) + (((((2 * x2) * x2) * x5) * (301/100)) * (301/100))) + (((((2 * x3) * x6) * x5) * (301/100)) * (301/100))) - (((((2 * x2) * x6) * x5) * (301/100)) * (301/100))) - (((((2 * x2) * x4) * x5) * (301/100)) * (301/100))) - (((((2 * x6) * x4) * x5) * (301/100)) * (301/100))) - (((((2 * x3) * x2) * 4) * (301/100)) * (301/100))) + (((((2 * x2) * x2) * 4) * (301/100)) * (301/100))) + (((((2 * x3) * x1) * 4) * (301/100)) * (301/100))) - (((((2 * x2) * x1) * 4) * (301/100)) * (301/100))) - (((((2 * x2) * x4) * 4) * (301/100)) * (301/100))) - (((((2 * x1) * x4) * 4) * (301/100)) * (301/100))) + (((((4 * x2) * x5) * 4) * (301/100)) * (301/100))) + (((((2 * x3) * x3) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x2) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x6) * 4) * (301/100)) * (301/100))) + (((((2 * x2) * x6) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * x4) * 4) * (301/100)) * (301/100))) - (((((2 * x6) * x4) * 4) * (301/100)) * (301/100))) - (((((2 * x3) * 4) * 4) * (301/100)) * (301/100))) - (((((2 * x2) * 4) * 4) * (301/100)) * (301/100))) + (((((2 * x4) * 4) * 4) * (301/100)) * (301/100))) + (((((2 * x3) * x3) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - (((((2 * x3) * x2) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - (((((2 * x3) * x1) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x2) * x1) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - (((((2 * x3) * x4) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - (((((2 * x1) * x4) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - (((((2 * x3) * x5) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - (((((2 * x2) * x5) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x4) * x5) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((4 * x3) * 4) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - ((((x3 * x3) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x3) * x2) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - ((((x2 * x2) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x3) * x4) * ((301/100) * (301/100))) * (301/100)) * (301/100))) + (((((2 * x2) * x4) * ((301/100) * (301/100))) * (301/100)) * (301/100))) - ((((x4 * x4) * ((301/100) * (301/100))) * (301/100)) * (301/100)))
noncomputable def cayleytr6u (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  ((((((((((((((((((((((((((((((((((((((((((((((((2 * x4) * 4) * 4) + ((((2 * x4) * x5) * (301/100)) * (301/100))) + (((-1) * (x4 ^ 2)) * 0)) + ((((-2) * x6) * x4) * 4)) + ((((-2) * x6) * x4) * x5)) + ((2 * x6) * (x4 ^ 2))) + (((((-2) * x1) * x4) * (301/100)) * (301/100))) + ((((-2) * x1) * x4) * 4)) + ((2 * x1) * (x4 ^ 2))) + (((4 * x1) * x6) * x4)) + ((((-2) * x2) * 4) * 4)) + (((((-2) * x2) * x5) * (301/100)) * (301/100))) + (((4 * x2) * x5) * 4)) + (((2 * x2) * x4) * 0)) + ((((-2) * x2) * x4) * 4)) + ((((-2) * x2) * x4) * x5)) + (((2 * x2) * x6) * 4)) + ((((-2) * x2) * x6) * x5)) + ((((-2) * x2) * x6) * x4)) + ((((2 * x2) * x1) * (301/100)) * (301/100))) + ((((-2) * x2) * x1) * 4)) + ((((-2) * x2) * x1) * x4)) + (((-1) * (x2 ^ 2)) * 0)) + ((2 * (x2 ^ 2)) * 4)) + ((2 * (x2 ^ 2)) * x5)) + ((((4 * x3) * 4) * (301/100)) * (301/100))) + ((((-2) * x3) * 4) * 4)) + (((((-2) * x3) * x5) * (301/100)) * (301/100))) + (((2 * x3) * x4) * 0)) + (((((-2) * x3) * x4) * (301/100)) * (301/100))) + ((((-2) * x3) * x4) * 4)) + ((((-2) * x3) * x6) * 4)) + (((2 * x3) * x6) * x5)) + ((((-2) * x3) * x6) * x4)) + (((((-2) * x3) * x1) * (301/100)) * (301/100))) + (((2 * x3) * x1) * 4)) + ((((-2) * x3) * x1) * x4)) + (((2 * x3) * x2) * 0)) + (((((-2) * x3) * x2) * (301/100)) * (301/100))) + ((((-2) * x3) * x2) * 4)) + ((((-2) * x3) * x2) * 4)) + ((((-2) * x3) * x2) * x5)) + (((4 * x3) * x2) * x4)) + (((-1) * (x3 ^ 2)) * 0)) + (((2 * (x3 ^ 2)) * (301/100)) * (301/100))) + ((2 * (x3 ^ 2)) * 4))

/- Closed form of edge2_flatD_x1 (added 2026-12-09 for the 7550003505 family): delta_x is the quadratic
   -x4*x1^2 + B*x1 + C in x1, and B^2 + 4*x4*C = ups_x x2 x3 x4 * ups_x x4 x5 x6.  Proved, not assumed. -/
theorem e2a_eq (d x2 x3 x4 x5 x6 : ℝ) : e2a d x2 x3 x4 x5 x6 = x4 := by
  unfold e2a e2c delta_x; ring
theorem e2b_eq (d x2 x3 x4 x5 x6 : ℝ) :
    e2b d x2 x3 x4 x5 x6 = -(x4*(x2+x3-x4+x5+x6) + (x2-x3)*(x5-x6)) := by
  unfold e2b delta_x; ring
theorem edge2_flatD_x1_eq (d x2 x3 x4 x5 x6 : ℝ) :
    edge2_flatD_x1 d x2 x3 x4 x5 x6 =
      (x4*(x2+x3-x4+x5+x6) + (x2-x3)*(x5-x6)
        + Real.sqrt (ups_x x2 x3 x4 * ups_x x4 x5 x6 - 4*x4*d)) / (2*x4) := by
  have h : e2b d x2 x3 x4 x5 x6 ^ 2 - 4 * e2a d x2 x3 x4 x5 x6 * e2c d x2 x3 x4 x5 x6
      = ups_x x2 x3 x4 * ups_x x4 x5 x6 - 4*x4*d := by
    unfold e2b e2a e2c ups_x delta_x; ring
  unfold edge2_flatD_x1
  rw [h, e2a_eq, e2b_eq]; ring

end FS
open FS
set_option realfp.grid.fast true
set_option trace.interval true


theorem mono_lo {f D : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ Set.Icc a b, HasDerivAt f (D t) t)
    (hD : ∀ t ∈ Set.Icc a b, D t ≤ 0) : ∀ x ∈ Set.Icc a b, f x ≤ f a := by
  intro x hx
  have hanti : AntitoneOn f (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(h t (interior_subset ht)).deriv]; exact hD t (interior_subset ht)
  exact hanti (Set.left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
theorem sh_pow2 {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun y => f y ^ 2) (2 * f x * f') x := by
  have := h.fun_pow 2
  simpa using this
theorem mono_hi {f D : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ Set.Icc a b, HasDerivAt f (D t) t)
    (hD : ∀ t ∈ Set.Icc a b, 0 ≤ D t) : ∀ x ∈ Set.Icc a b, f x ≤ f b := by
  intro x hx
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(h t (interior_subset ht)).deriv]; exact hD t (interior_subset ht)
  exact hmono hx (Set.right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2

/-! ### exact values used at the corners (hand proofs; Flyspeck: nonlinear/sharp.hl, azure/flyspeck-nat/sharp_theorems.hl) -/
theorem sh_sqrt_eq {a b : ℝ} (hb : 0 ≤ b) (h : b * b = a) : Real.sqrt a = b := by
  rw [← h]; exact Real.sqrt_mul_self hb
theorem sh_s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem sh_sqrt4 : Real.sqrt 4 = 2 := sh_sqrt_eq (by norm_num) (by norm_num)
theorem sh_sqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := sh_sqrt_eq (by positivity) (by nlinarith [sh_s2])
theorem sh_sqrt128 : Real.sqrt 128 = 8 * Real.sqrt 2 := sh_sqrt_eq (by positivity) (by nlinarith [sh_s2])
theorem sh_sqrt2048 : Real.sqrt 2048 = 32 * Real.sqrt 2 := sh_sqrt_eq (by positivity) (by nlinarith [sh_s2])
theorem sh_arccos : Real.arccos (1/3) = Real.arctan (2 * Real.sqrt 2) := by
  rw [Real.arccos_eq_arctan (by norm_num)]
  congr 1
  have h : Real.sqrt (1 - (1/3:ℝ)^2) = 2 * Real.sqrt 2 / 3 :=
    sh_sqrt_eq (by positivity) (by nlinarith [sh_s2])
  rw [h]; ring
theorem sh_arctan4 : Real.arctan (Real.sqrt 2 / 4) = π / 2 - Real.arccos (1/3) := by
  rw [sh_arccos, ← Real.arctan_inv_of_pos (by positivity)]
  congr 1
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; nlinarith [sh_s2]
theorem sh_arctan2 : Real.arctan (Real.sqrt 2 / 2) = Real.arccos (1/3) / 2 := by
  have h := Real.arctan_add (x := Real.sqrt 2 / 2) (y := Real.sqrt 2 / 2) (by nlinarith [sh_s2])
  have e : (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) / (1 - Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) = 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [sh_s2]
    rw [this]; ring
  rw [e, ← sh_arccos] at h; linarith
theorem sh_dih_444444 : dih_x 4 4 4 4 4 4 = Real.arccos (1/3) := by
  have e : -delta_x4 4 4 4 4 4 4 / Real.sqrt (4 * 4 * delta_x 4 4 4 4 4 4) = -(Real.sqrt 2 / 4) := by
    have h1 : delta_x4 4 4 4 4 4 4 = 16 := by unfold delta_x4; norm_num
    have h2 : (4:ℝ) * 4 * delta_x 4 4 4 4 4 4 = 2048 := by unfold delta_x; norm_num
    have h : Real.sqrt 2 ≠ 0 := by positivity
    rw [h1, h2, sh_sqrt2048]; field_simp; nlinarith [sh_s2]
  unfold dih_x; rw [e, Real.arctan_neg, sh_arctan4]; ring
theorem sh_dih_844444 : dih_x 8 4 4 4 4 4 = π / 2 := by
  have h1 : delta_x4 8 4 4 4 4 4 = 0 := by unfold delta_x4; norm_num
  unfold dih_x; rw [h1]; simp
theorem sh_dih_484444 : dih_x 4 8 4 4 4 4 = π / 2 - Real.arccos (1/3) / 2 := by
  have e : -delta_x4 4 8 4 4 4 4 / Real.sqrt (4 * 4 * delta_x 4 8 4 4 4 4) = -(Real.sqrt 2 / 2) := by
    have h1 : delta_x4 4 8 4 4 4 4 = 32 := by unfold delta_x4; norm_num
    have h2 : (4:ℝ) * 4 * delta_x 4 8 4 4 4 4 = 2048 := by unfold delta_x; norm_num
    have h : Real.sqrt 2 ≠ 0 := by positivity
    rw [h1, h2, sh_sqrt2048]; field_simp; nlinarith [sh_s2]
  unfold dih_x; rw [e, Real.arctan_neg, sh_arctan2]; ring
theorem sh_dih_444844 : dih_x 4 4 4 8 4 4 = π - Real.arccos (1/3) := by
  have e : -delta_x4 4 4 4 8 4 4 / Real.sqrt (4 * 4 * delta_x 4 4 4 8 4 4) = Real.sqrt 2 / 4 := by
    have h1 : delta_x4 4 4 4 8 4 4 = -16 := by unfold delta_x4; norm_num
    have h2 : (4:ℝ) * 4 * delta_x 4 4 4 8 4 4 = 2048 := by unfold delta_x; norm_num
    have h : Real.sqrt 2 ≠ 0 := by positivity
    rw [h1, h2, sh_sqrt2048]; field_simp; nlinarith [sh_s2]
  unfold dih_x; rw [e, sh_arctan4]; ring
theorem sh_const1_pi : const1 * π = 3 * Real.arccos (1/3) - π := by
  unfold const1 sol0; exact div_mul_cancel₀ _ Real.pi_ne_zero
theorem sh_T_pos : (0:ℝ) < 24 * π - 60 * Real.arccos (1/3) := by
  realfp
theorem sh_arctan_a : Real.arctan (3 - 2 * Real.sqrt 2) = (π / 2 - Real.arccos (1/3)) / 2 := by
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have h := Real.arctan_add (x := 3 - 2 * Real.sqrt 2) (y := 3 - 2 * Real.sqrt 2) (by nlinarith [sh_s2])
  have e : (3 - 2 * Real.sqrt 2 + (3 - 2 * Real.sqrt 2)) / (1 - (3 - 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2)) = Real.sqrt 2 / 4 := by
    have hne : (1 - (3 - 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2)) ≠ 0 := by nlinarith [sh_s2]
    rw [div_eq_iff hne]; nlinarith [sh_s2]
  rw [e, sh_arctan4] at h; linarith
theorem sh_arctan_s2 : Real.arctan (Real.sqrt 2) = π / 2 - Real.arccos (1/3) / 2 := by
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have h := Real.arctan_inv_of_pos hs
  have e : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 :=
    inv_eq_of_mul_eq_one_right (by nlinarith [sh_s2])
  rw [e, sh_arctan2] at h; linarith
theorem sh_euler_a : euler_a 4 2 4 2 4 2 = 8 + 6 * Real.sqrt 2 := by
  unfold euler_a
  have h32 : Real.sqrt (4 * 2 * 4) = 4 * Real.sqrt 2 := sh_sqrt_eq (by positivity) (by nlinarith [sh_s2])
  rw [h32, sh_sqrt4]; ring
theorem sh_se : sol_euler_x_div_sqrtdelta 4 2 4 2 4 2 = (π / 2 - Real.arccos (1/3)) / (4 * Real.sqrt 2) := by
  have hd : delta_x 4 2 4 2 4 2 = 32 := by unfold delta_x; norm_num
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hlt : (0:ℝ) < 3 - 2 * Real.sqrt 2 := by nlinarith [sh_s2]
  have k : (3 - 2 * Real.sqrt 2) * (8 + 6 * Real.sqrt 2) = 2 * Real.sqrt 2 := by nlinarith [sh_s2]
  have hX : delta_x 4 2 4 2 4 2 / (4 * (euler_a 4 2 4 2 4 2) ^ 2) = (3 - 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) := by
    rw [hd, sh_euler_a, div_eq_iff (by positivity)]
    have : (3 - 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) * (4 * (8 + 6 * Real.sqrt 2) ^ 2)
        = 4 * ((3 - 2 * Real.sqrt 2) * (8 + 6 * Real.sqrt 2)) ^ 2 := by ring
    rw [this, k]; nlinarith [sh_s2]
  unfold sol_euler_x_div_sqrtdelta
  rw [hX, RealFP.matan_of_pos (mul_pos hlt hlt), Real.sqrt_mul_self hlt.le, sh_arctan_a, sh_euler_a, div_div, k]
  field_simp; ring
theorem sh_dd : dih_x_div_sqrtdelta_posbranch 4 2 4 2 4 2 = (π / 2 - Real.arccos (1/3) / 2) / (4 * Real.sqrt 2) := by
  have hd : delta_x 4 2 4 2 4 2 = 32 := by unfold delta_x; norm_num
  have h4 : delta_x4 4 2 4 2 4 2 = 16 := by unfold delta_x4; norm_num
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hX : 4 * 4 * delta_x 4 2 4 2 4 2 / (delta_x4 4 2 4 2 4 2) ^ 2 = 2 := by rw [hd, h4]; norm_num
  have h16 : Real.sqrt (4 * 4) = 4 := sh_sqrt_eq (by norm_num) (by norm_num)
  unfold dih_x_div_sqrtdelta_posbranch
  rw [hX, h4, h16, RealFP.matan_of_pos (by norm_num), sh_arctan_s2]
  field_simp; ring

/-! ## p_GRKIBMP_B_V2: generated by run3/sharp_gen.py -/

theorem s1_GRKIBMP_B_V2 : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8,
    ((gamma2_x1_div_a_v2 0 x1 1 1 1 1 1) * (-1)) ≤ ((gamma2_x1_div_a_v2 0 8 1 1 1 1 1) * (-1)) := by
  have hp0 : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, 0 < x1 := by
    intro x1 hx1
    have h : (-x1) < 0 := by
      try simp only [sol0, tau0, mm1, mm2, const1, arc_hhn]
      interval_grid (split := widest)
    exact neg_lt_zero.mp h
  have hd0 : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, ((-1) * (Real.sqrt x1) + (8 - x1) * (1 / (2 * (Real.sqrt x1)))) < (-(2081692247440/777786389907)) := by
    intro x1 hx1
    have h : (((-1) * (Real.sqrt x1) + (8 - x1) * (1 / (2 * (Real.sqrt x1)))) - (-(2081692247440/777786389907))) < 0 := by
      try simp only [sol0, tau0, mm1, mm2, const1, arc_hhn]
      interval_grid (split := widest)
    exact sub_neg.mp h
  have hd1 : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, (-(64269768575/740648655927)) < ((2 * ((2 * mm1) / π)) * (-((1 / (2 * (Real.sqrt x1))) / (Real.sqrt 8)))) := by
    intro x1 hx1
    have h : ((-(64269768575/740648655927)) - ((2 * ((2 * mm1) / π)) * (-((1 / (2 * (Real.sqrt x1))) / (Real.sqrt 8))))) < 0 := by
      try simp only [sol0, tau0, mm1, mm2, const1, arc_hhn]
      interval_grid (split := widest)
    exact sub_neg.mp h
  have hd2 : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, ((((8 * mm2) / π) * 0) * ((-((1 / (2 * (Real.sqrt x1))) / 2)) / ((126 / 100) - 1))) < (2585215276/417930472381) := by
    intro x1 hx1
    have h : (((((8 * mm2) / π) * 0) * ((-((1 / (2 * (Real.sqrt x1))) / 2)) / ((126 / 100) - 1))) - (2585215276/417930472381)) < 0 := by
      try simp only [sol0, tau0, mm1, mm2, const1, arc_hhn]
      interval_grid (split := widest)
    exact sub_neg.mp h
  have hD : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, 0 < (((((-1) * (Real.sqrt x1) + (8 - x1) * (1 / (2 * (Real.sqrt x1)))) / 24) - (((2 * ((2 * mm1) / π)) * (-((1 / (2 * (Real.sqrt x1))) / (Real.sqrt 8)))) - ((((8 * mm2) / π) * 0) * ((-((1 / (2 * (Real.sqrt x1))) / 2)) / ((126 / 100) - 1))))) * (-1)) := by
    intro x1 hx1
    have h2 := hd2 x1 hx1
    have h1 := hd1 x1 hx1
    have h0 := hd0 x1 hx1
    generalize ((((8 * mm2) / π) * 0) * ((-((1 / (2 * (Real.sqrt x1))) / 2)) / ((126 / 100) - 1))) = d2 at h2 ⊢
    generalize ((2 * ((2 * mm1) / π)) * (-((1 / (2 * (Real.sqrt x1))) / (Real.sqrt 8)))) = d1 at h1 ⊢
    generalize ((-1) * (Real.sqrt x1) + (8 - x1) * (1 / (2 * (Real.sqrt x1)))) = d0 at h0 ⊢
    linarith [hx1.1, hx1.2]
  have hder : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, HasDerivAt (fun x1 => (((((8 - x1) * (Real.sqrt x1)) / 24) - (((2 * ((2 * mm1) / π)) * (1 - ((Real.sqrt x1) / (Real.sqrt 8)))) - ((((8 * mm2) / π) * 0) * (((126 / 100) - ((Real.sqrt x1) / 2)) / ((126 / 100) - 1))))) * (-1))) (((((-1) * (Real.sqrt x1) + (8 - x1) * (1 / (2 * (Real.sqrt x1)))) / 24) - (((2 * ((2 * mm1) / π)) * (-((1 / (2 * (Real.sqrt x1))) / (Real.sqrt 8)))) - ((((8 * mm2) / π) * 0) * ((-((1 / (2 * (Real.sqrt x1))) / 2)) / ((126 / 100) - 1))))) * (-1)) x1 := by
    intro x1 hx1
    exact ((((((hasDerivAt_id' x1).const_sub 8).fun_mul ((hasDerivAt_id' x1).sqrt (hp0 x1 hx1).ne')).div_const 24).fun_sub ((((((hasDerivAt_id' x1).sqrt (hp0 x1 hx1).ne').div_const (Real.sqrt 8)).const_sub 1).const_mul (2 * ((2 * mm1) / π))).fun_sub ((((((hasDerivAt_id' x1).sqrt (hp0 x1 hx1).ne').div_const 2).const_sub (126 / 100)).div_const ((126 / 100) - 1)).const_mul (((8 * mm2) / π) * 0)))).mul_const (-1))
  intro x1 hx1
  exact mono_hi hder (fun t ht => (hD t ht).le) x1 hx1

theorem corner_GRKIBMP_B_V2 : ((gamma2_x1_div_a_v2 0 8 1 1 1 1 1) * (-1)) ≤ 0 := by
  have h8 : Real.sqrt 8 / Real.sqrt 8 = 1 := div_self (by positivity)
  simp only [gamma2_x1_div_a_v2]
  rw [h8]; norm_num

theorem cbox_GRKIBMP_B_V2 : ∀ x1 ∈ Set.Icc (799/100:ℝ) 8, 
    ((gamma2_x1_div_a_v2 0 x1 1 1 1 1 1) * (-1)) ≤ 0 := by
  intro x1 hx1
  have s1 := s1_GRKIBMP_B_V2 x1 hx1
  have c := corner_GRKIBMP_B_V2
  linarith [s1, c]

theorem out_x1_GRKIBMP_B_V2 : ∀ x1 ∈ Set.Icc ((43917129/6250000):ℝ) (799/100:ℝ), 
    ((gamma2_x1_div_a_v2 0 x1 1 1 1 1 1) * (-1)) ≤ 0 := by
  intro x1 hx1
  simp only [unit6, proj_x1, proj_x2, proj_x3, proj_x4, proj_x5, proj_x6, sqrt_x1, sqrt_x2, sqrt_x3, sqrt_x4, sqrt_x5, sqrt_x6, sol0, tau0, mm1, mm2, const1, ly, rho, lfun, gchi, bump, flat_term, mu_y, delta_x, delta_x4, delta_x1, x1_delta_x, delta4_squared_x, delta_126_x, delta_135_x, delta_234_x, deltaL_x, deltaL_x4, ups_x, ups234_x, rho_x, rad2_x, eta2_126, eta2_135, eta2_456, eulerA_x, vol_x, dih_x, dih2_x, dih3_x, dih4_x, dih5_x, dih6_x, sol_x, rhazim_x, rhazim2_x, rhazim3_x, gchi1_x, gchi2_x, gchi3_x, gchi4_x, gchi5_x, gchi6_x, norm2hh_x, halfbump_x1, halfbump_x4, mu6_x, mud_126_x_v1, mud_135_x_v1, mud_234_x_v1, mudLs_126_x, mudLs_135_x, mudLs_234_x, flat_term2_126_x, flat_term2_135_x, flat_term2_234_x, taud_x, tdp, tdpp, taud_D1_num_x, taud_D2_num_x, num1, dnum1, arclength, arc_hhn, arclength_x1, arclength_x_123, acs_sqrt_x1_d4, asn797k, asnFnhk, lfun_y1, gamma2_x1_div_a_v2, vol3_x_sqrt, vol3f_x_lfun, vol3f_x_sqrt2_lmplus, gamma3_x, gamma23_full8_x, gamma23_keep135_x, euler_a, sol_euler_x_div_sqrtdelta, sol_euler246_x_div_sqrtdelta, sol_euler345_x_div_sqrtdelta, sol_euler156_x_div_sqrtdelta, dih_x_div_sqrtdelta_posbranch, dih3_x_div_sqrtdelta_posbranch, dih4_x_div_sqrtdelta_posbranch, dih5_x_div_sqrtdelta_posbranch, rhazim_x_div_sqrtdelta_posbranch, rhazim2_x_div_sqrtdelta_posbranch, rhazim3_x_div_sqrtdelta_posbranch, tau_residual_x, gamma3f_x_div_sqrtdelta, ldih_x_div_sqrtdelta_posbranch, ldih2_x_div_sqrtdelta_posbranch, ldih3_x_div_sqrtdelta_posbranch, ldih5_x_div_sqrtdelta_posbranch, ldih6_x_div_sqrtdelta_posbranch, cayleyR6u, cayleytr6u, edge2_flatD_x1_eq]
  interval_grid (split := widest)

-- Flyspeck prep-GRKIBMP B V2 (prep.hl) tags=[Sharp;Branching]
theorem p_GRKIBMP_B_V2 : ∀ x1 ∈ Set.Icc ((43917129/6250000):ℝ) 8, 
    ((gamma2_x1_div_a_v2 0 x1 1 1 1 1 1) * (-1)) ≤ 0 := by
  intro x1 hx1
  rcases le_total (799/100:ℝ) x1 with h | h
  · have hcx1 : x1 ∈ Set.Icc (799/100:ℝ) 8 := ⟨h, hx1.2⟩
    exact cbox_GRKIBMP_B_V2 x1 hcx1
  · exact out_x1_GRKIBMP_B_V2 x1 ⟨hx1.1, h⟩

#print axioms p_GRKIBMP_B_V2
