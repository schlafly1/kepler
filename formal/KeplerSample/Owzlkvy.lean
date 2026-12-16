/-
Sample port: `OWZLKVY4` (`local/terminal.hl`), for the terminal quadrilateral `scs_4T3`:
`taud ≤ taum` for a triangle with two sides `2` and the third side from `3.01` to `3.915`.

* `dih_div_pos`, `dih_div_neg`: the dihedral angle is `√delta` times the function
  `dih_x_div_sqrtdelta_posbranch`, where `delta_x4` is positive, and `π` more where it is
  negative (`dih_x_dih_x_div_sqrtdelta_posbranch`, `..._negbranch` of `merge_ineq.hl`).
* `dih_y_flat_neg`, `dih_y_flat_pos`: the angles `π` and `0` of a flat simplex.
* `taum_residual`: `taum = √delta * tau_residual_x + flat_term` (`tau_x_tau_residual_x_general`),
  and `taum_flat` for `delta = 0`.
* `ear_delta_x4`: the signs of `delta_x4` at the three nodes (`EAR_DELTA_X4`, the inequalities
  `8346775862` and `8631418063`).
* `OWZLKVY4`, with the inequalities `2314572187` and `7796879304`.
-/
import KeplerSample.CayleyFive
import KeplerIneq.Derive.Taud

namespace Kepler.Sample
open Set Function Real

/-! ### The dihedral angle divided by `√delta` -/

theorem dih_div_pos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hD : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) (hd : 0 < FS.delta_x4 x1 x2 x3 x4 x5 x6) :
    FS.dih_x x1 x2 x3 x4 x5 x6 = √(FS.delta_x x1 x2 x3 x4 x5 x6) *
      FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold FS.dih_x FS.dih_x_div_sqrtdelta_posbranch RealFP.matan
  generalize FS.delta_x x1 x2 x3 x4 x5 x6 = D at *
  generalize FS.delta_x4 x1 x2 x3 x4 x5 x6 = d at *
  have hz : 0 < 4 * x1 * D / d ^ 2 := by positivity
  rw [if_pos hz]
  have hs : 0 < √(4 * x1 * D) := sqrt_pos.2 (by positivity)
  have e1 : √(4 * x1 * D / d ^ 2) = √(4 * x1 * D) / d := by
    rw [sqrt_div' _ (sq_nonneg d), sqrt_sq hd.le]
  have e2 : √(4 * x1 * D) = √(4 * x1) * √D := sqrt_mul (by positivity) D
  have e3 : -d / √(4 * x1 * D) = -(√(4 * x1 * D) / d)⁻¹ := by
    field_simp
  rw [e1, e3, arctan_neg, arctan_inv_of_pos (div_pos hs hd)]
  generalize arctan (√(4 * x1 * D) / d) = A
  rw [e2]
  have hq : 0 < √(4 * x1) := sqrt_pos.2 (by positivity)
  have hr : 0 < √D := sqrt_pos.2 hD
  field_simp
  ring

theorem dih_div_neg {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hD : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) (hd : FS.delta_x4 x1 x2 x3 x4 x5 x6 < 0) :
    FS.dih_x x1 x2 x3 x4 x5 x6 = π + √(FS.delta_x x1 x2 x3 x4 x5 x6) *
      FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold FS.dih_x FS.dih_x_div_sqrtdelta_posbranch RealFP.matan
  generalize FS.delta_x x1 x2 x3 x4 x5 x6 = D at *
  generalize FS.delta_x4 x1 x2 x3 x4 x5 x6 = d at *
  have hd2 : 0 < d ^ 2 := by nlinarith
  have hz : 0 < 4 * x1 * D / d ^ 2 := div_pos (by positivity) hd2
  rw [if_pos hz]
  have hs : 0 < √(4 * x1 * D) := sqrt_pos.2 (by positivity)
  have e1 : √(4 * x1 * D / d ^ 2) = √(4 * x1 * D) / (-d) := by
    rw [sqrt_div' _ (sq_nonneg d), sqrt_sq_eq_abs, abs_of_neg hd]
  have e2 : √(4 * x1 * D) = √(4 * x1) * √D := sqrt_mul (by positivity) D
  have e3 : -d / √(4 * x1 * D) = (√(4 * x1 * D) / (-d))⁻¹ := by
    field_simp
  rw [e1, e3, arctan_inv_of_pos (div_pos hs (neg_pos.2 hd))]
  generalize arctan (√(4 * x1 * D) / (-d)) = A
  rw [e2]
  have hq : 0 < √(4 * x1) := sqrt_pos.2 (by positivity)
  have hr : 0 < √D := sqrt_pos.2 hD
  have hd' : d ≠ 0 := hd.ne
  field_simp
  ring

/-! ### The flat simplex -/

theorem atn2_zero_pos {t : ℝ} (ht : 0 < t) : Flyspeck.atn2 (0, t) = π / 2 := by
  unfold Flyspeck.atn2
  simp only
  rw [if_neg (not_lt.2 (abs_nonneg t)), if_pos ht, zero_div, arctan_zero, sub_zero]

theorem atn2_zero_neg {t : ℝ} (ht : t < 0) : Flyspeck.atn2 (0, t) = -(π / 2) := by
  unfold Flyspeck.atn2
  simp only
  rw [if_neg (not_lt.2 (abs_nonneg t)), if_neg (not_lt.2 ht.le), if_pos ht, zero_div,
    arctan_zero, sub_zero]

theorem dih_y_flat_neg {y1 y2 y3 y4 y5 y6 : ℝ}
    (hD : FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = 0)
    (hd : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 = π := by
  unfold Flyspeck.dih_y Flyspeck.dih_x
  rw [Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq, hD, mul_zero,
    Flyspeck.Derive.hsqrt_of_nonneg le_rfl, sqrt_zero, atn2_zero_pos (neg_pos.2 hd)]
  ring

theorem dih_y_flat_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (hD : FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = 0)
    (hd : 0 < FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 = 0 := by
  unfold Flyspeck.dih_y Flyspeck.dih_x
  rw [Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq, hD, mul_zero,
    Flyspeck.Derive.hsqrt_of_nonneg le_rfl, sqrt_zero, atn2_zero_neg (neg_neg_of_pos hd)]
  ring

/-! ### `taum` and `tau_residual_x` -/

theorem rho_flat (y : ℝ) : FS.rho y * π - (1 + FS.const1) * π = FS.flat_term y := by
  unfold FS.rho FS.ly FS.flat_term FS.const1
  have := pi_pos.ne'
  field_simp
  ring

/-- `tau_x_tau_residual_x_general`, where `delta` is positive. -/
theorem taum_residual {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hD : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (s1 : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0)
    (s2 : 0 < FS.delta_x4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4))
    (s3 : 0 < FS.delta_x4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) :
    Flyspeck.taum y1 y2 y3 y4 y5 y6 =
      √(FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        FS.tau_residual_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
        FS.flat_term y1 := by
  have r2 := Flyspeck.Derive.delta_rot2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have r3 := Flyspeck.Derive.delta_rot3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hD2 : 0 < FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
    rw [r2]; exact hD
  have hD3 : 0 < FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
    rw [r3]; exact hD
  have p1 := dih_div_neg (mul_pos h1 h1) hD s1
  have p2 := dih_div_pos (mul_pos h2 h2) hD2 s2
  have p3 := dih_div_pos (mul_pos h3 h3) hD3 s3
  rw [r2] at p2
  rw [r3] at p3
  rw [taum_eq_rho, Flyspeck.Derive.dih_y_eq h1 hD, Flyspeck.Derive.dih_y_eq h2 hD2,
    Flyspeck.Derive.dih_y_eq h3 hD3, p1, p2, p3, Flyspeck.Derive.rho_eq, Flyspeck.Derive.rho_eq,
    Flyspeck.Derive.rho_eq, Flyspeck.Derive.const1_eq]
  simp only [FS.tau_residual_x, FS.rhazim2_x_div_sqrtdelta_posbranch,
    FS.rhazim3_x_div_sqrtdelta_posbranch, FS.rhazim_x_div_sqrtdelta_posbranch,
    sqrt_mul_self h1.le, sqrt_mul_self h2.le, sqrt_mul_self h3.le]
  linear_combination rho_flat y1

/-- `tau_x_tau_residual_x_general`, where `delta` is zero. -/
theorem taum_flat {y1 y2 y3 y4 y5 y6 : ℝ}
    (hD : FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = 0)
    (s1 : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0)
    (s2 : 0 < FS.delta_x4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4))
    (s3 : 0 < FS.delta_x4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) :
    Flyspeck.taum y1 y2 y3 y4 y5 y6 = FS.flat_term y1 := by
  have r2 := Flyspeck.Derive.delta_rot2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have r3 := Flyspeck.Derive.delta_rot3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  rw [taum_eq_rho, dih_y_flat_neg hD s1, dih_y_flat_pos (by rw [r2]; exact hD) s2,
    dih_y_flat_pos (by rw [r3]; exact hD) s3, Flyspeck.Derive.rho_eq, Flyspeck.Derive.const1_eq]
  linear_combination rho_flat y1

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- `EAR_DELTA_X4`, from the inequalities `8346775862` and `8631418063`. -/
theorem ear_delta_x4 {y1 y2 y3 y4 : ℝ} (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (b4 : 301 / 100 ≤ y4 ∧ y4 ≤ 783 / 200)
    (hD : FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) ≤ 200) :
    FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) < 0 ∧
      0 < FS.delta_x4 (y2 * y2) (y3 * y3) (y1 * y1) (2 * 2) (2 * 2) (y4 * y4) ∧
      0 < FS.delta_x4 (y3 * y3) (y1 * y1) (y2 * y2) (2 * 2) (y4 * y4) (2 * 2) := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have key := tm.i8346775862 y1 y2 y3 y4 2 2
    simp only [Flyspeck.r_8346775862, Flyspeck.ineq, two_h0_eq, Flyspeck.y_of_x,
      Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq] at key
    rcases key b1 b2 b3 b4 t2 t2 with h | h
    · linarith
    · exact h
  · have key := tm.i8631418063 y2 y1 y3 2 y4 2
    simp only [Flyspeck.r_8631418063, Flyspeck.ineq, two_h0_eq, Flyspeck.y_of_x,
      Flyspeck.Derive.delta_x4_eq] at key
    have h := key b2 b1 b3 t2 b4 t2
    have e : FS.delta_x4 (y2 * y2) (y3 * y3) (y1 * y1) (2 * 2) (2 * 2) (y4 * y4) =
        FS.delta_x4 (y2 * y2) (y1 * y1) (y3 * y3) (2 * 2) (y4 * y4) (2 * 2) := by
      unfold FS.delta_x4; ring
    rw [e]
    exact h
  · have key := tm.i8631418063 y3 y1 y2 2 y4 2
    simp only [Flyspeck.r_8631418063, Flyspeck.ineq, two_h0_eq, Flyspeck.y_of_x,
      Flyspeck.Derive.delta_x4_eq] at key
    exact key b3 b1 b2 t2 b4 t2

/-- `OWZLKVY4`, from the inequalities `2314572187` and `7796879304`. -/
theorem OWZLKVY4 {y1 y2 y3 y4 : ℝ} (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (b4 : 301 / 100 ≤ y4 ∧ y4 ≤ 783 / 200)
    (hD : 0 ≤ FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)) :
    Flyspeck.taud_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) ≤
      Flyspeck.taum y1 y2 y3 y4 2 2 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have h1 : (0 : ℝ) < y1 := by linarith [b1.1]
  have h2 : (0 : ℝ) < y2 := by linarith [b2.1]
  have h3 : (0 : ℝ) < y3 := by linarith [b3.1]
  have eT : Flyspeck.taud_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) =
      FS.flat_term y1 +
        √(FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)) *
          FS.mu_y y1 y2 y3 := by
    rw [Flyspeck.Derive.taud_eq (mul_self_nonneg y1) (mul_self_nonneg y2) (mul_self_nonneg y3) hD]
    unfold FS.taud_x
    rw [sqrt_mul_self h1.le, sqrt_mul_self h2.le, sqrt_mul_self h3.le]
  by_cases h80 : 80 ≤ FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  · have key := tm.i2314572187 y1 y2 y3 y4 2 2
    simp only [Flyspeck.r_2314572187, Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.delta_y,
      Flyspeck.Derive.delta_x_eq] at key
    rcases key b1 b2 b3 b4 t2 t2 with h | h
    · exact h.le
    · linarith
  · rw [not_le] at h80
    obtain ⟨s1, s2, s3⟩ := ear_delta_x4 tm b1 b2 b3 b4 (by linarith)
    rw [eT]
    rcases eq_or_lt_of_le hD with h0 | hpos
    · rw [taum_flat h0.symm s1 s2 s3, ← h0, sqrt_zero, zero_mul, add_zero]
    · rw [taum_residual h1 h2 h3 hpos s1 s2 s3]
      have key := tm.i7796879304 y1 y2 y3 y4 2 2
      simp only [Flyspeck.r_7796879304, Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.delta_y,
        Flyspeck.Derive.delta_x_eq] at key
      rw [Flyspeck.Derive.tau_residual_eq (mul_self_nonneg y1) (mul_self_nonneg y2)
        (mul_self_nonneg y3) hD] at key
      have hm : FS.mu_y y1 y2 y3 ≤
          FS.tau_residual_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) := by
        rcases key b1 b2 b3 b4 t2 t2 with h | h | h
        · linarith
        · linarith
        · unfold FS.mu_y
          linarith
      have := mul_le_mul_of_nonneg_left hm
        (sqrt_nonneg (FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)))
      linarith

end terminals

end Kepler.Sample
