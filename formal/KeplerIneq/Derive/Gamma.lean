/-
The function `gamma4fgcy` (Flyspeck: the volume of a simplex minus a combination of its solid and
dihedral angles) in terms of the transcribed functions of `PrepDefs.lean`.

`gamma4fgcy_eq`: where `Δ > 0`,

    gamma4fgcy y f = vol_x X - ((4 mm1/π) (C₁ + … + C₆) - 8 mm1 - (8 mm2/π) Σ f(yᵢ/2) Cᵢ)

with `X = (y₁², …, y₆²)` and `Cᵢ` the transcribed dihedral angle at the edge `i`.  The four solid
angles of `vol4f` contain each dihedral angle twice, with the arguments in different orders; the
orders are identified by the symmetries of the polynomials `Δ` and `Δ₄`.
-/
import KeplerIneq.Derive.Hminus

namespace Flyspeck.Derive

open Flyspeck

theorem dih_y_to {a b c d e f C : ℝ} (ha : 0 < a)
    (hd : 0 < FS.delta_x (a * a) (b * b) (c * c) (d * d) (e * e) (f * f))
    (hC : FS.dih_x (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) = C) :
    Flyspeck.dih_y a b c d e f = C :=
  (dih_y_eq ha hd).trans hC

theorem dih_x_congr {x1 x2 x3 x4 x5 x6 z2 z3 z4 z5 z6 : ℝ}
    (h4 : FS.delta_x4 x1 x2 x3 x4 x5 x6 = FS.delta_x4 x1 z2 z3 z4 z5 z6)
    (hd : FS.delta_x x1 x2 x3 x4 x5 x6 = FS.delta_x x1 z2 z3 z4 z5 z6) :
    FS.dih_x x1 x2 x3 x4 x5 x6 = FS.dih_x x1 z2 z3 z4 z5 z6 := by
  unfold FS.dih_x; rw [h4, hd]

/-- `dih_y` with its arguments in some order is the transcribed dihedral angle with the arguments
in the standard order for that edge; `hd` is `Δ > 0` in the standard order. -/
syntax "dih_to " term ", " term : tactic
macro_rules
  | `(tactic| dih_to $hn, $hd) =>
    `(tactic| exact dih_y_to $hn (by have h := $hd; unfold FS.delta_x at h ⊢; linarith)
        (dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)))

theorem mm1_eq : Flyspeck.mm1 = FS.mm1 := by
  unfold Flyspeck.mm1 FS.mm1 Flyspeck.tau0 FS.tau0 Flyspeck.sol0 FS.sol0
  rw [hsqrt_of_nonneg (by norm_num)]

theorem mm2_eq : Flyspeck.mm2 = FS.mm2 := by
  unfold Flyspeck.mm2 FS.mm2 Flyspeck.tau0 FS.tau0 Flyspeck.sol0 FS.sol0
  rw [hsqrt_of_nonneg (by norm_num)]

theorem vol_y_eq {y1 y2 y3 y4 y5 y6 : ℝ}
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.vol_y y1 y2 y3 y4 y5 y6 =
      FS.vol_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold Flyspeck.vol_y Flyspeck.y_of_x Flyspeck.vol_x FS.vol_x
  rw [delta_x_eq, hsqrt_of_nonneg hd.le]

theorem gamma4fgcy_eq {y1 y2 y3 y4 y5 y6 : ℝ} (f : ℝ → ℝ)
    (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3) (h4 : 0 < y4) (h5 : 0 < y5) (h6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 f =
      FS.vol_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        ((4 * FS.mm1 / Real.pi) *
            ((FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
                FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) +
                FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) +
                FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) +
                FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) +
                FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2))) -
            8 * FS.mm1 -
          (8 * FS.mm2 / Real.pi) *
            (f (y1 / 2) * FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
              f (y2 / 2) * FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) +
              f (y3 / 2) * FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) +
              f (y4 / 2) * FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) +
              f (y5 / 2) * FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) +
              f (y6 / 2) * FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2))) := by
  -- the occurrences of `dih_y`
  have a1 : Flyspeck.dih_y y1 y2 y3 y4 y5 y6 = FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by dih_to h1, hd
  have a2 : Flyspeck.dih_y y2 y3 y1 y5 y6 y4 = FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) := by dih_to h2, hd
  have a3 : Flyspeck.dih_y y3 y1 y2 y6 y4 y5 = FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by dih_to h3, hd
  have b1 : Flyspeck.dih_y y1 y5 y6 y4 y2 y3 = FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by dih_to h1, hd
  have b2 : Flyspeck.dih_y y5 y6 y1 y2 y3 y4 = FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) := by dih_to h5, hd
  have b3 : Flyspeck.dih_y y6 y1 y5 y3 y4 y2 = FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) := by dih_to h6, hd
  have c1 : Flyspeck.dih_y y4 y5 y3 y1 y2 y6 = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) := by dih_to h4, hd
  have c2 : Flyspeck.dih_y y5 y3 y4 y2 y6 y1 = FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) := by dih_to h5, hd
  have c3 : Flyspeck.dih_y y3 y4 y5 y6 y1 y2 = FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by dih_to h3, hd
  have d1 : Flyspeck.dih_y y4 y2 y6 y1 y5 y3 = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) := by dih_to h4, hd
  have d2 : Flyspeck.dih_y y2 y6 y4 y5 y3 y1 = FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) := by dih_to h2, hd
  have d3 : Flyspeck.dih_y y6 y4 y2 y3 y1 y5 = FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) := by dih_to h6, hd
  have e4 : Flyspeck.dih_y y4 y3 y5 y1 y6 y2 = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) := by dih_to h4, hd
  have e5 : Flyspeck.dih_y y5 y1 y6 y2 y4 y3 = FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) := by dih_to h5, hd
  unfold Flyspeck.gamma4fgcy Flyspeck.gamma4f Flyspeck.vol4f Flyspeck.sol_y
  rw [vol_y_eq hd, mm1_eq, mm2_eq]
  simp only [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e4, e5]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### `lmfun` and constants -/

/-- Division by `π` as a product, so that `π⁻¹` is one atom for `linarith`. -/
theorem div_pi (x : ℝ) : x / Real.pi = x * Real.pi⁻¹ := div_eq_mul_inv x Real.pi

theorem lmfun_low {t : ℝ} (h : t ≤ 63/50) : lmfun t = (63/50 - t) / (63/50 - 1) := by
  unfold lmfun h0; rw [if_pos h]

theorem lmfun_high {t : ℝ} (h : 63/50 ≤ t) : lmfun t = 0 := by
  unfold lmfun h0
  by_cases h' : t ≤ 63/50
  · rw [if_pos h', le_antisymm h' h]; norm_num
  · rw [if_neg h']

/-- A shape in which `mm1` occurs in the prepared inequalities. -/
theorem mm1_shape (u c : ℝ) :
    u * c * Real.pi * FS.const1 * Real.sqrt 8 * 1 / (4 * Real.pi + 20 * Real.pi * -FS.const1) =
      u * c * FS.mm1 := by
  unfold FS.mm1 FS.tau0 FS.const1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 : 4 * Real.pi + 20 * Real.pi * -(FS.sol0 / Real.pi) = 4 * Real.pi - 20 * FS.sol0 := by
    field_simp; ring
  have e2 : u * c * Real.pi * (FS.sol0 / Real.pi) * Real.sqrt 8 * 1 = u * c * (FS.sol0 * Real.sqrt 8) := by
    field_simp
  rw [e1, e2]; ring

/-- Another shape of `mm1` in the prepared inequalities. -/
theorem mm1_shape2 (u c : ℝ) :
    u * c * Real.pi * FS.const1 * Real.sqrt 8 * -(1 / (4 * Real.pi + 20 * Real.pi * -FS.const1)) =
      -(u * c * FS.mm1) := by
  have h := mm1_shape u c
  rw [← h]; ring

theorem rad2_x_eq (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.rad2_x x1 x2 x3 x4 x5 x6 = FS.rad2_x x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.rad2_x FS.rad2_x
  rw [delta_x_eq]
  unfold Flyspeck.rho_x FS.rho_x
  ring

end Flyspeck.Derive
