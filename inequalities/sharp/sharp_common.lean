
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
