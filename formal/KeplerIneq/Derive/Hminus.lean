/-
The constant `hminus`.

Flyspeck defines `hminus` by the choice operator, as a number `x` with `1.2 ≤ x < 1.3` and
`marchal_quartic x = lmfun x`.  The prepared inequalities have a variable `hm` in its place, in an
interval of width `10⁻¹³`.  This file proves that there is exactly one such `x`, and that it lies
in that interval (`hminus_mem`).

On `[1.2, 1.26]` the equation is `G x = 0` for the polynomial `G` below, whose coefficients
involve `√2`.  `G` is strictly increasing there, and negative and positive at the ends of the
interval; these two signs are decided by exact rational arithmetic, since `G x = α + β √2` with
rational `α`, `β` for rational `x`.  On `(1.26, 1.3)` the function `lmfun` vanishes and
`marchal_quartic` does not.
-/
import KeplerIneq.Derive.Bridge

namespace Flyspeck.Derive

open Flyspeck

/-- `√2`. -/
noncomputable def s2 : ℝ := Real.sqrt 2

theorem hsqrt2 : hsqrt 2 = s2 := by unfold hsqrt s2; simp

theorem s2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem s2_pos : 0 < s2 := Real.sqrt_pos.2 (by norm_num)

theorem s2_gt : (14142/10000 : ℝ) < s2 := by nlinarith [s2_sq, s2_pos]

theorem s2_lt : s2 < (14143/10000 : ℝ) := by nlinarith [s2_sq, s2_pos]

/-- `(x - hplus) (9 x² - 17 x + 3)`. -/
noncomputable def pA (x : ℝ) : ℝ := (x - 6627/5000) * (9 * x ^ 2 - 17 * x + 3)

/-- The divided difference of `pA`. -/
noncomputable def pB (x y : ℝ) : ℝ :=
  9 * (x ^ 2 + x * y + y ^ 2) - (17 + 9 * (6627/5000)) * (x + y) + (3 + 17 * (6627/5000))

/-- The denominator of `marchal_quartic`. -/
noncomputable def cc : ℝ := (s2 - 1) * 5 * (6627/5000 - 1)

/-- `marchal_quartic x - lmfun x` on `x ≤ 1.26`, multiplied by its denominators. -/
noncomputable def G (x : ℝ) : ℝ := (13/50) * ((s2 - x) * pA x) - cc * (63/50 - x)

theorem cc_gt : (67/100 : ℝ) < cc := by
  unfold cc; nlinarith [s2_gt]

theorem eq_iff_G {x : ℝ} (hx : x ≤ 63/50) : marchal_quartic x = lmfun x ↔ G x = 0 := by
  have hc : 0 < cc := lt_trans (by norm_num) cc_gt
  unfold marchal_quartic lmfun h0 hplus
  rw [if_pos hx, hsqrt2]
  have hc' : (s2 - 1) * 5 * (6627/5000 - 1) ≠ 0 := hc.ne'
  rw [div_eq_div_iff hc' (by norm_num)]
  unfold G pA cc
  constructor <;> intro h <;> linarith

theorem ne_of_gt {x : ℝ} (h1 : 63/50 < x) (h2 : x < 13/10) : marchal_quartic x ≠ lmfun x := by
  unfold marchal_quartic lmfun h0 hplus
  rw [if_neg (not_le.2 h1), hsqrt2]
  have a1 : s2 - x ≠ 0 := by have := s2_gt; intro h; linarith
  have a2 : x - 6627/5000 ≠ 0 := by intro h; linarith
  have a3 : 9 * x ^ 2 - 17 * x + 3 ≠ 0 := by
    intro h; nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  have a4 : (s2 - 1) * 5 * (6627/5000 - 1) ≠ 0 := (lt_trans (by norm_num) cc_gt).ne'
  exact div_ne_zero (mul_ne_zero (mul_ne_zero a1 a2) a3) a4

theorem pB_lower {x y : ℝ} (hx : 6/5 ≤ x) (hy : 6/5 ≤ y) : -(503/100) ≤ pB x y := by
  unfold pB
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy), sq_nonneg (x - 6/5), sq_nonneg (y - 6/5)]

theorem pB_upper {x y : ℝ} (hx : 6/5 ≤ x) (hx' : x ≤ 63/50) (hy : 6/5 ≤ y) (hy' : y ≤ 63/50) :
    pB x y ≤ -4 := by
  unfold pB
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx'), mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy'),
    mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hy'), mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]

theorem pA_le {x : ℝ} (hx : 6/5 ≤ x) (hx' : x ≤ 63/50) : pA x ≤ 14/25 := by
  have key : pA x - pA (6/5) = (x - 6/5) * pB (6/5) x := by unfold pA pB; ring
  have h1 := pB_upper (le_refl (6/5 : ℝ)) (by norm_num) hx hx'
  have h2 : pA (6/5) ≤ 14/25 := by unfold pA; norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0:ℝ) ≤ -pB (6/5) x)]

/-- `G` is strictly increasing on `[1.2, 1.26]`. -/
theorem G_lt {x y : ℝ} (hx : 6/5 ≤ x) (hy' : y ≤ 63/50) (hxy : x < y) : G x < G y := by
  have hy : 6/5 ≤ y := by linarith
  have hx' : x ≤ 63/50 := by linarith
  have key : G y - G x = (y - x) * ((13/50) * ((s2 - y) * pB x y - pA x) + cc) := by
    unfold G pA pB; ring
  have hB := pB_lower hx hy
  have hA := pA_le hx hx'
  have hs1 : 0 ≤ s2 - y := by have := s2_gt; linarith
  have hs2 : s2 - y ≤ 2143/10000 := by have := s2_lt; linarith
  have h1 : -(503/100) * (2143/10000) ≤ (s2 - y) * pB x y := by
    nlinarith [mul_nonneg hs1 (by linarith : (0:ℝ) ≤ pB x y + 503/100)]
  have h2 : 0 < (13/50) * ((s2 - y) * pB x y - pA x) + cc := by
    have := cc_gt; nlinarith
  have h3 : 0 < G y - G x := by rw [key]; exact mul_pos (sub_pos.2 hxy) h2
  linarith

/-- `G x = α + β √2`. -/
theorem G_eq (x : ℝ) :
    G x = (-(13/50) * x * pA x + 5 * (6627/5000 - 1) * (63/50 - x)) +
      ((13/50) * pA x - 5 * (6627/5000 - 1) * (63/50 - x)) * s2 := by
  unfold G cc; ring

theorem lin_neg {α β : ℝ} (hβ : 0 < β) (hα : α < 0) (h : 2 * β ^ 2 < α ^ 2) : α + β * s2 < 0 := by
  by_contra hc
  have h1 : -α ≤ β * s2 := by linarith
  have h2 := mul_self_le_mul_self (by linarith : (0:ℝ) ≤ -α) h1
  nlinarith [s2_sq]

theorem lin_pos {α β : ℝ} (hβ : 0 < β) (hα : α < 0) (h : α ^ 2 < 2 * β ^ 2) : 0 < α + β * s2 := by
  by_contra hc
  have h1 : β * s2 ≤ -α := by linarith
  have h2 := mul_self_le_mul_self (mul_nonneg hβ.le s2_pos.le) h1
  nlinarith [s2_sq]

/-- The lower end of the interval for `hminus` in the prepared inequalities. -/
noncomputable def hmLo : ℝ := 12317544220903/10000000000000

/-- The upper end. -/
noncomputable def hmHi : ℝ := 12317544220904/10000000000000

theorem G_lo : G hmLo < 0 := by
  rw [G_eq]
  apply lin_neg <;> norm_num [pA, hmLo]

theorem G_hi : 0 < G hmHi := by
  rw [G_eq]
  apply lin_pos <;> norm_num [pA, hmHi]

theorem G_continuous : Continuous G := by
  unfold G pA
  fun_prop

/-- There is a solution of the equation that defines `hminus`. -/
theorem hminus_exists :
    ∃ x : ℝ, (12/10 : ℝ) ≤ x ∧ x < (13/10 : ℝ) ∧ marchal_quartic x = lmfun x := by
  have hab : hmLo ≤ hmHi := by norm_num [hmLo, hmHi]
  have h0 : (0 : ℝ) ∈ Set.Icc (G hmLo) (G hmHi) := ⟨G_lo.le, G_hi.le⟩
  obtain ⟨x, hx, hG⟩ := intermediate_value_Icc hab G_continuous.continuousOn h0
  have h1 : hmLo ≤ x := hx.1
  have h2 : x ≤ hmHi := hx.2
  unfold hmLo at h1
  unfold hmHi at h2
  exact ⟨x, by linarith, by linarith, (eq_iff_G (by linarith)).2 hG⟩

theorem hminus_spec :
    (12/10 : ℝ) ≤ hminus ∧ hminus < (13/10 : ℝ) ∧ marchal_quartic hminus = lmfun hminus :=
  Classical.epsilon_spec hminus_exists

/-- `hminus` lies in the interval that the prepared inequalities use for it. -/
theorem hminus_mem : hminus ∈ Set.Icc hmLo hmHi := by
  obtain ⟨h1, h2, h3⟩ := hminus_spec
  have hle : hminus ≤ 63/50 := by
    by_contra hc
    exact ne_of_gt (not_le.1 hc) h2 h3
  have hG : G hminus = 0 := (eq_iff_G hle).1 h3
  constructor
  · by_contra hc
    have := G_lt (by linarith) (by norm_num [hmLo]) (not_le.1 hc)
    have := G_lo
    linarith
  · by_contra hc
    have := G_lt (by norm_num [hmHi]) hle (not_le.1 hc)
    have := G_hi
    linarith

theorem hminus_mem' : hminus ∈ Set.Icc ((12317544220903/10000000000000 : ℝ)) (12317544220904/10000000000000) :=
  hminus_mem

theorem hminus_lo : (12317544220903/10000000000000 : ℝ) ≤ hminus := hminus_mem.1

theorem hminus_hi : hminus ≤ (12317544220904/10000000000000 : ℝ) := hminus_mem.2

theorem sqrt2_eq : Flyspeck.sqrt2 = s2 := by unfold Flyspeck.sqrt2; exact hsqrt2

/-- As `bnd`, for bounds that involve `hminus`. -/
syntax "bndh " term : tactic
macro_rules
  | `(tactic| bndh $h) =>
    `(tactic| (constructor <;>
        nlinarith [($h).1, ($h).2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt, hminus_lo, hminus_hi, s2_sq, s2_pos, s2_gt, s2_lt]))

end Flyspeck.Derive
