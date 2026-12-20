/-
The first half of the main statement, stage 22: the inequality of the 4-cells, as an inequality
of six real variables (`nonlinear/merge_ineq.hl`: `sol_x_sol_euler_x`,
`dih_x_dih_x_div_sqrtdelta_posbranch`, `gamma4fgcy_div_sqrtdelta`, `tsk_lemma1`).

* `arctan_sum_eq`, `euler_fs`: Euler's formula for the solid angle of a simplex at a vertex.
  Flyspeck has it from a theorem of geometry; here it is an identity of arctangents;
* `dih_pos_fs`: the dihedral angle as `√Δ` times the function `dih_x_div_sqrtdelta_posbranch`;
* `gamma4_two_long` (`tsk_lemma1`): `gamma4fgcy ≥ 0` for a simplex with two opposite edges in
  `[2.8, √8]` and four edges in `[2, 2.01]`, from the inequality `TSKAJXY-GXSABWC DIV`.
-/
import KeplerSample.Tskajxy4
import KeplerIneq.Derive.Hand

namespace Kepler.Sample
open Real

theorem sin_arctan_c (t : ℝ) : sin (arctan t) = t * cos (arctan t) := by
  have h := tan_mul_cos (cos_arctan_pos t).ne'
  rw [tan_arctan] at h
  exact h.symm

/-- The sum of three angles `π / 2 + arctan t` minus `π` as twice an arctangent. -/
theorem arctan_sum_eq {t1 t2 t3 u : ℝ} (hu : 0 < u)
    (h1 : (1 - (t1 * t2 + t1 * t3 + t2 * t3)) * (1 - u * u) +
      (t1 + t2 + t3 - t1 * t2 * t3) * (2 * u) = 0)
    (h2 : 0 < -(t1 + t2 + t3 - t1 * t2 * t3) * (1 - u * u) +
      (1 - (t1 * t2 + t1 * t3 + t2 * t3)) * (2 * u)) :
    π / 2 + arctan t1 + (π / 2 + arctan t2) + (π / 2 + arctan t3) - π = 2 * arctan u := by
  obtain ⟨x, hx⟩ : ∃ x, x = arctan t1 + arctan t2 + arctan t3 - (arctan u + arctan u) :=
    ⟨_, rfl⟩
  have c1 := cos_arctan_pos t1
  have c2 := cos_arctan_pos t2
  have c3 := cos_arctan_pos t3
  have cb := cos_arctan_pos u
  have hpos : 0 < cos (arctan t1) * cos (arctan t2) * cos (arctan t3) *
      (cos (arctan u) * cos (arctan u)) := mul_pos (mul_pos (mul_pos c1 c2) c3) (mul_pos cb cb)
  have hs : sin (x + π / 2) = 0 := by
    have e : sin (x + π / 2) = cos (arctan t1) * cos (arctan t2) * cos (arctan t3) *
        (cos (arctan u) * cos (arctan u)) *
        ((1 - (t1 * t2 + t1 * t3 + t2 * t3)) * (1 - u * u) +
          (t1 + t2 + t3 - t1 * t2 * t3) * (2 * u)) := by
      rw [Real.sin_add_pi_div_two, hx]
      simp only [Real.cos_sub, Real.cos_add, Real.sin_add, sin_arctan_c]
      ring
    rw [e, h1, mul_zero]
  have hc : 0 < cos (x + π / 2) := by
    have e : cos (x + π / 2) = cos (arctan t1) * cos (arctan t2) * cos (arctan t3) *
        (cos (arctan u) * cos (arctan u)) *
        (-(t1 + t2 + t3 - t1 * t2 * t3) * (1 - u * u) +
          (1 - (t1 * t2 + t1 * t3 + t2 * t3)) * (2 * u)) := by
      rw [Real.cos_add_pi_div_two, hx]
      simp only [Real.sin_sub, Real.cos_sub, Real.cos_add, Real.sin_add, sin_arctan_c]
      ring
    rw [e]
    exact mul_pos hpos h2
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  have l1 := Real.neg_pi_div_two_lt_arctan t1
  have l2 := Real.neg_pi_div_two_lt_arctan t2
  have l3 := Real.neg_pi_div_two_lt_arctan t3
  have r1 := Real.arctan_lt_pi_div_two t1
  have r2 := Real.arctan_lt_pi_div_two t2
  have r3 := Real.arctan_lt_pi_div_two t3
  have lb : 0 < arctan u := Real.arctan_pos.2 hu
  have rb := Real.arctan_lt_pi_div_two u
  have hp := pi_pos
  have hlo : (-2 : ℝ) * π < n * π := by rw [hn, hx]; linarith
  have hhi : (n : ℝ) * π < 2 * π := by rw [hn, hx]; linarith
  have n1 : (-2 : ℝ) < n := lt_of_mul_lt_mul_right hlo hp.le
  have n2 : (n : ℝ) < 2 := lt_of_mul_lt_mul_right hhi hp.le
  have n1' : (-2 : ℤ) < n := by exact_mod_cast n1
  have n2' : n < (2 : ℤ) := by exact_mod_cast n2
  have hn0 : n = 0 := by
    interval_cases n
    · exfalso
      have e : x + π / 2 = -π := by rw [← hn]; push_cast; ring
      rw [e, Real.cos_neg, Real.cos_pi] at hc
      linarith
    · rfl
    · exfalso
      have e : x + π / 2 = π := by rw [← hn]; push_cast; ring
      rw [e, Real.cos_pi] at hc
      linarith
  rw [hn0] at hn
  push_cast at hn
  rw [hx] at hn
  linarith

theorem sqrt_four_mul_c {y : ℝ} (D : ℝ) (hy : 0 < y) : √(4 * (y * y) * D) = 2 * y * √D := by
  rw [show 4 * (y * y) * D = (2 * y) ^ 2 * D by ring, sqrt_mul (sq_nonneg _),
    sqrt_sq (by linarith)]

set_option maxHeartbeats 1600000 in
/-- Euler's formula (`sol_x_sol_euler_x` with `sol_x_sol_x_sqrtdelta`). -/
theorem euler_fs {y1 y2 y3 x4 x5 x6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2) (p3 : 0 < y3)
    (hΔ : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6)
    (hA : 0 < y1 * y2 * y3 + y1 * (y2 * y2 + y3 * y3 - x4) / 2 +
      y2 * (y1 * y1 + y3 * y3 - x5) / 2 + y3 * (y1 * y1 + y2 * y2 - x6) / 2)
    (t4 : (y2 - y3) ^ 2 < x4) (t5 : (y1 - y3) ^ 2 < x5) (t6 : (y1 - y2) ^ 2 < x6) :
    FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 +
        FS.dih_x (y2 * y2) (y3 * y3) (y1 * y1) x5 x6 x4 +
        FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) x6 x4 x5 - π =
      √(FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6) *
        FS.sol_euler_x_div_sqrtdelta (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := by
  have e2 : FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) x5 x6 x4 =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := by
    unfold FS.delta_x
    ring
  have e3 : FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) x6 x4 x5 =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := by
    unfold FS.delta_x
    ring
  obtain ⟨A, hAd⟩ : ∃ A, A = y1 * y2 * y3 + y1 * (y2 * y2 + y3 * y3 - x4) / 2 +
      y2 * (y1 * y1 + y3 * y3 - x5) / 2 + y3 * (y1 * y1 + y2 * y2 - x6) / 2 := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = (x4 - (y2 - y3) ^ 2) * (x5 - (y1 - y3) ^ 2) *
      (x6 - (y1 - y2) ^ 2) := ⟨_, rfl⟩
  have hW : 0 < W := by
    rw [hWd]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [← hAd] at hA
  have r1 : √(y1 * y1) = y1 := sqrt_mul_self p1.le
  have r2 : √(y2 * y2) = y2 := sqrt_mul_self p2.le
  have r3 : √(y3 * y3) = y3 := sqrt_mul_self p3.le
  have r4 : √(y1 * y1 * (y2 * y2) * (y3 * y3)) = y1 * y2 * y3 := by
    rw [show y1 * y1 * (y2 * y2) * (y3 * y3) = (y1 * y2 * y3) * (y1 * y2 * y3) by ring,
      sqrt_mul_self (mul_nonneg (mul_nonneg p1.le p2.le) p3.le)]
  unfold FS.sol_euler_x_div_sqrtdelta FS.euler_a FS.dih_x
  rw [e2, e3, sqrt_four_mul_c _ p1, sqrt_four_mul_c _ p2, sqrt_four_mul_c _ p3, r1, r2, r3, r4,
    ← hAd]
  obtain ⟨d1, hd1⟩ : ∃ d, d = FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, d = FS.delta_x4 (y2 * y2) (y3 * y3) (y1 * y1) x5 x6 x4 := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, d = FS.delta_x4 (y3 * y3) (y1 * y1) (y2 * y2) x6 x4 x5 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ'⟩ : ∃ d, d = FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := ⟨_, rfl⟩
  have I2 : y3 * d1 * d2 + y2 * d1 * d3 + y1 * d2 * d3 - 4 * y1 * y2 * y3 * Δ =
      -(2 * A * W) := by
    rw [hd1, hd2, hd3, hΔ', hAd, hWd]
    unfold FS.delta_x4 FS.delta_x
    ring
  have I3 : d1 * d2 * d3 - 4 * Δ * (d1 * y2 * y3 + d2 * y1 * y3 + d3 * y1 * y2) =
      -((4 * A ^ 2 - Δ) * W) := by
    rw [hd1, hd2, hd3, hΔ', hAd, hWd]
    unfold FS.delta_x4 FS.delta_x
    ring
  rw [← hd1, ← hd2, ← hd3, ← hΔ']
  rw [← hΔ'] at hΔ
  have hq : 0 < √Δ := sqrt_pos.2 hΔ
  have hqq : √Δ * √Δ = Δ := mul_self_sqrt hΔ.le
  obtain ⟨q, hqd⟩ : ∃ q, q = √Δ := ⟨_, rfl⟩
  rw [← hqd] at hq hqq ⊢
  have hy1 := p1.ne'
  have hy2 := p2.ne'
  have hy3 := p3.ne'
  have hq0 := hq.ne'
  have hA0 := hA.ne'
  have hΔ0 := hΔ.ne'
  have hu : 0 < q / (2 * A) := div_pos hq (by linarith)
  have hyyy : 0 < y1 * y2 * y3 := mul_pos (mul_pos p1 p2) p3
  have k1 : (1 - (-d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) +
        -d1 / (2 * y1 * q) * (-d3 / (2 * y3 * q)) +
        -d2 / (2 * y2 * q) * (-d3 / (2 * y3 * q)))) = 2 * A * W / (4 * (y1 * y2 * y3) * Δ) := by
    rw [eq_div_iff (by positivity)]
    have : (1 - (-d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) +
        -d1 / (2 * y1 * q) * (-d3 / (2 * y3 * q)) +
        -d2 / (2 * y2 * q) * (-d3 / (2 * y3 * q)))) * (4 * (y1 * y2 * y3) * (q * q)) =
        4 * y1 * y2 * y3 * (q * q) - (y3 * d1 * d2 + y2 * d1 * d3 + y1 * d2 * d3) := by
      field_simp
      ring
    rw [hqq] at this
    linarith
  have k2 : (-d1 / (2 * y1 * q) + -d2 / (2 * y2 * q) + -d3 / (2 * y3 * q) -
        -d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) * (-d3 / (2 * y3 * q))) =
      -((4 * A ^ 2 - Δ) * W) / (8 * (y1 * y2 * y3) * Δ * q) := by
    rw [eq_div_iff (by positivity)]
    have : (-d1 / (2 * y1 * q) + -d2 / (2 * y2 * q) + -d3 / (2 * y3 * q) -
        -d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) * (-d3 / (2 * y3 * q))) *
        (8 * (y1 * y2 * y3) * (q * q) * q) =
        d1 * d2 * d3 - 4 * (q * q) * (d1 * y2 * y3 + d2 * y1 * y3 + d3 * y1 * y2) := by
      field_simp
      ring
    rw [hqq] at this
    linarith
  have k3 : 1 - q / (2 * A) * (q / (2 * A)) = (4 * A ^ 2 - Δ) / (4 * A ^ 2) := by
    rw [div_mul_div_comm, hqq]
    field_simp
    ring
  have k4 : 2 * (q / (2 * A)) = q / A := by
    field_simp
  have h1 : (1 - (-d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) +
        -d1 / (2 * y1 * q) * (-d3 / (2 * y3 * q)) +
        -d2 / (2 * y2 * q) * (-d3 / (2 * y3 * q)))) * (1 - q / (2 * A) * (q / (2 * A))) +
      (-d1 / (2 * y1 * q) + -d2 / (2 * y2 * q) + -d3 / (2 * y3 * q) -
        -d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) * (-d3 / (2 * y3 * q))) *
        (2 * (q / (2 * A))) = 0 := by
    rw [k1, k2, k3, k4]
    field_simp
    ring
  have h2 : 0 < -(-d1 / (2 * y1 * q) + -d2 / (2 * y2 * q) + -d3 / (2 * y3 * q) -
        -d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) * (-d3 / (2 * y3 * q))) *
        (1 - q / (2 * A) * (q / (2 * A))) +
      (1 - (-d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) +
        -d1 / (2 * y1 * q) * (-d3 / (2 * y3 * q)) +
        -d2 / (2 * y2 * q) * (-d3 / (2 * y3 * q)))) * (2 * (q / (2 * A))) := by
    rw [k1, k2, k3, k4]
    have e : -(-((4 * A ^ 2 - Δ) * W) / (8 * (y1 * y2 * y3) * Δ * q)) *
        ((4 * A ^ 2 - Δ) / (4 * A ^ 2)) =
        (4 * A ^ 2 - Δ) ^ 2 * W / ((8 * (y1 * y2 * y3) * Δ * q) * (4 * A ^ 2)) := by
      field_simp
    rw [e]
    have t1 : 0 ≤ (4 * A ^ 2 - Δ) ^ 2 * W / ((8 * (y1 * y2 * y3) * Δ * q) * (4 * A ^ 2)) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hW.le) (by positivity)
    have t2 : 0 < 2 * A * W / (4 * (y1 * y2 * y3) * Δ) * (q / A) :=
      mul_pos (div_pos (mul_pos (by linarith) hW) (by positivity)) (div_pos hq hA)
    linarith
  rw [arctan_sum_eq hu h1 h2]
  have hpos : 0 < Δ / (4 * A ^ 2) := div_pos hΔ (by positivity)
  have hs : √(Δ / (4 * A ^ 2)) = q / (2 * A) := by
    rw [show Δ / (4 * A ^ 2) = (q / (2 * A)) ^ 2 by
      rw [div_pow, mul_pow, pow_two q, hqq]; norm_num, sqrt_sq hu.le]
  unfold RealFP.matan
  rw [if_pos hpos, hs]
  field_simp

/-- `dih_x_dih_x_div_sqrtdelta_posbranch`. -/
theorem dih_pos_fs {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) (h4 : 0 < FS.delta_x4 x1 x2 x3 x4 x5 x6) :
    FS.dih_x x1 x2 x3 x4 x5 x6 = √(FS.delta_x x1 x2 x3 x4 x5 x6) *
      FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold FS.dih_x FS.dih_x_div_sqrtdelta_posbranch
  obtain ⟨d, hd⟩ : ∃ d, d = FS.delta_x4 x1 x2 x3 x4 x5 x6 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ'⟩ : ∃ d, d = FS.delta_x x1 x2 x3 x4 x5 x6 := ⟨_, rfl⟩
  rw [← hd] at h4 ⊢
  rw [← hΔ'] at hΔ ⊢
  have hx : 0 < 4 * x1 := by linarith
  have hs1 : 0 < √(4 * x1) := sqrt_pos.2 hx
  have hs2 : 0 < √Δ := sqrt_pos.2 hΔ
  have hm : √(4 * x1 * Δ) = √(4 * x1) * √Δ := sqrt_mul hx.le Δ
  have hz : 0 < √(4 * x1) * √Δ / d := div_pos (mul_pos hs1 hs2) h4
  have hpos : 0 < 4 * x1 * Δ / d ^ 2 := div_pos (mul_pos hx hΔ) (by positivity)
  have hs : √(4 * x1 * Δ / d ^ 2) = √(4 * x1) * √Δ / d := by
    rw [sqrt_div (mul_pos hx hΔ).le, sqrt_sq h4.le, hm]
  have ha : arctan (-d / (√(4 * x1) * √Δ)) = -(π / 2 - arctan (√(4 * x1) * √Δ / d)) := by
    rw [← Real.arctan_inv_of_pos hz, inv_div, neg_div, Real.arctan_neg]
  unfold RealFP.matan
  rw [if_pos hpos, hs, hm, ha]
  have := hs1.ne'
  have := hs2.ne'
  have := h4.ne'
  field_simp
  ring

/-! ### A simplex with two long opposite edges -/

theorem boxL {a : ℝ} (ha : 14 / 5 ≤ a ∧ a ≤ Flyspeck.sqrt8) :
    (14 / 5 : ℝ) ^ 2 ≤ a * a ∧ a * a ≤ 8 := by
  have h8 := Flyspeck.Derive.sqrt8_mul_self
  have h0 := Flyspeck.Derive.sqrt8_nonneg
  constructor
  · nlinarith [ha.1]
  · nlinarith [mul_self_le_mul_self (by linarith [ha.1] : (0 : ℝ) ≤ a) ha.2]

theorem boxS {a : ℝ} (ha : 2 ≤ a ∧ a ≤ 201 / 100) :
    (4 : ℝ) ≤ a * a ∧ a * a ≤ (201 / 100 : ℝ) ^ 2 := by
  constructor <;> nlinarith [ha.1, ha.2]

theorem tri_lt {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ 3) (hb : 2 ≤ b ∧ b ≤ 3) (hc : 2 ≤ c) :
    (a - b) ^ 2 < c * c := by
  have h1 : (a - b) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - (a - b) by linarith [ha.1, hb.2])
      (show (0 : ℝ) ≤ 1 + (a - b) by linarith [ha.2, hb.1])]
  nlinarith

section two_long
variable (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
include H

/-- The inequality `TSKAJXY-eulerA`. -/
theorem eulerA_pos4 {a b c d e f : ℝ} (ha : 14 / 5 ≤ a ∧ a ≤ Flyspeck.sqrt8)
    (hb : 2 ≤ b ∧ b ≤ 201 / 100) (hc : 2 ≤ c ∧ c ≤ 201 / 100)
    (hd : 14 / 5 ≤ d ∧ d ≤ Flyspeck.sqrt8) (he : 2 ≤ e ∧ e ≤ 201 / 100)
    (hf : 2 ≤ f ∧ f ≤ 201 / 100) :
    0 < a * b * c + a * (b * b + c * c - d * d) / 2 + b * (a * a + c * c - e * e) / 2 +
      c * (a * a + b * b - f * f) / 2 := by
  have h := H.TSKAJXY_eulerA (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)
  simp only [Flyspeck.ineq] at h
  have h := h (boxL ha) (boxS hb) (boxS hc) (boxL hd) (boxS he) (boxS hf)
  rw [Flyspeck.Derive.eulerA_eq _ _ _ (mul_self_nonneg a) (mul_self_nonneg b)
    (mul_self_nonneg c)] at h
  unfold FS.eulerA_x at h
  rw [sqrt_mul_self (by linarith [ha.1] : (0 : ℝ) ≤ a),
    sqrt_mul_self (by linarith [hb.1] : (0 : ℝ) ≤ b),
    sqrt_mul_self (by linarith [hc.1] : (0 : ℝ) ≤ c)] at h
  exact h

/-- The inequality `TSKAJXY-delta_x4`. -/
theorem delta4_pos4 {a b c d e f : ℝ} (ha : 2 ≤ a ∧ a ≤ 201 / 100)
    (hb : 2 ≤ b ∧ b ≤ 201 / 100) (hc : 14 / 5 ≤ c ∧ c ≤ Flyspeck.sqrt8)
    (hd : 2 ≤ d ∧ d ≤ 201 / 100) (he : 2 ≤ e ∧ e ≤ 201 / 100)
    (hf : 14 / 5 ≤ f ∧ f ≤ Flyspeck.sqrt8) :
    0 < FS.delta_x4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) := by
  have h := H.TSKAJXY_delta_x4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)
  simp only [Flyspeck.ineq] at h
  have h := h (boxS ha) (boxS hb) (boxL hc) (boxS hd) (boxS he) (boxL hf)
  rwa [Flyspeck.Derive.delta_x4_eq] at h

set_option maxHeartbeats 3200000 in
/-- `tsk_lemma1`. -/
theorem gamma4_two_long {y1 y2 y3 y4 y5 y6 : ℝ} (b1 : 14 / 5 ≤ y1 ∧ y1 ≤ Flyspeck.sqrt8)
    (b2 : 2 ≤ y2 ∧ y2 ≤ 201 / 100) (b3 : 2 ≤ y3 ∧ y3 ≤ 201 / 100)
    (b4 : 14 / 5 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (b5 : 2 ≤ y5 ∧ y5 ≤ 201 / 100)
    (b6 : 2 ≤ y6 ∧ y6 ≤ 201 / 100) (hΔ : 0 < Flyspeck.delta_y y1 y2 y3 y4 y5 y6) :
    0 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun := by
  have s8 := Flyspeck.Derive.sqrt8_lt
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  have p5 : 0 < y5 := by linarith [b5.1]
  have p6 : 0 < y6 := by linarith [b6.1]
  have R1 : 2 ≤ y1 ∧ y1 ≤ 3 := ⟨by linarith [b1.1], by linarith [b1.2]⟩
  have R2 : 2 ≤ y2 ∧ y2 ≤ 3 := ⟨by linarith [b2.1], by linarith [b2.2]⟩
  have R3 : 2 ≤ y3 ∧ y3 ≤ 3 := ⟨by linarith [b3.1], by linarith [b3.2]⟩
  have R4 : 2 ≤ y4 ∧ y4 ≤ 3 := ⟨by linarith [b4.1], by linarith [b4.2]⟩
  have R5 : 2 ≤ y5 ∧ y5 ≤ 3 := ⟨by linarith [b5.1], by linarith [b5.2]⟩
  have R6 : 2 ≤ y6 ∧ y6 ≤ 3 := ⟨by linarith [b6.1], by linarith [b6.2]⟩
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.delta_y at hΔ
    rwa [Flyspeck.Derive.delta_x_eq] at hΔ
  rw [Flyspeck.Derive.gamma4fgcy_eq Flyspeck.lmfun p1 p2 p3 p4 p5 p6 hd]
  -- the inequality
  have hR := H.TSKAJXY_GXSABWC_DIV (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  simp only [Flyspeck.ineq] at hR
  have hR := hR (boxL b1) (boxS b2) (boxS b3) (boxL b4) (boxS b5) (boxS b6)
  have X1 : (196 / 25 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 8 := by
    have := boxL b1
    constructor <;> [(have := this.1; norm_num at this; linarith); exact this.2]
  have X4 : (196 / 25 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := by
    have := boxL b4
    constructor <;> [(have := this.1; norm_num at this; linarith); exact this.2]
  have X2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 40401 / 10000 := by
    have := boxS b2
    constructor <;> [exact this.1; (have := this.2; norm_num at this; linarith)]
  have X3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 40401 / 10000 := by
    have := boxS b3
    constructor <;> [exact this.1; (have := this.2; norm_num at this; linarith)]
  have X5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 40401 / 10000 := by
    have := boxS b5
    constructor <;> [exact this.1; (have := this.2; norm_num at this; linarith)]
  have X6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 40401 / 10000 := by
    have := boxS b6
    constructor <;> [exact this.1; (have := this.2; norm_num at this; linarith)]
  have E0 := Flyspeck.Derive.sol_euler_eq_x (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3)
    (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6) (by linarith [X1.1]) (by linarith [X2.1])
    (by linarith [X3.1]) (by linarith [X1.1, X2.1, X6.2]) (by linarith [X1.1, X3.1, X5.2])
    (by linarith [X2.1, X3.1, X4.2])
  have E345 := Flyspeck.Derive.sol_euler_eq_x (x1 := y5 * y5) (x2 := y3 * y3) (x3 := y4 * y4)
    (x4 := y2 * y2) (x5 := y6 * y6) (x6 := y1 * y1) (by linarith [X5.1]) (by linarith [X3.1])
    (by linarith [X4.1]) (by linarith [X5.1, X3.1, X1.2]) (by linarith [X5.1, X4.1, X6.2])
    (by linarith [X3.1, X4.1, X2.2])
  have E156 := Flyspeck.Derive.sol_euler_eq_x (x1 := y6 * y6) (x2 := y1 * y1) (x3 := y5 * y5)
    (x4 := y3 * y3) (x5 := y4 * y4) (x6 := y2 * y2) (by linarith [X6.1]) (by linarith [X1.1])
    (by linarith [X5.1]) (by linarith [X6.1, X1.1, X2.2]) (by linarith [X6.1, X5.1, X4.2])
    (by linarith [X1.1, X5.1, X3.2])
  have E246 := Flyspeck.Derive.sol_euler_eq_x (x1 := y4 * y4) (x2 := y2 * y2) (x3 := y6 * y6)
    (x4 := y1 * y1) (x5 := y5 * y5) (x6 := y3 * y3) (by linarith [X4.1]) (by linarith [X2.1])
    (by linarith [X6.1]) (by linarith [X4.1, X2.1, X3.2]) (by linarith [X4.1, X6.1, X5.2])
    (by linarith [X2.1, X6.1, X1.2])
  have G2 := Flyspeck.Derive.ldih_div_eq (x1 := y2 * y2) (x2 := y3 * y3) (x3 := y1 * y1)
    (x4 := y5 * y5) (x5 := y6 * y6) (x6 := y4 * y4) (by linarith [X2.1])
    (mul_nonneg (Flyspeck.Derive.ups_SSL X2 X3 X4) (Flyspeck.Derive.ups_SLS X2 X1 X6))
  have G3 := Flyspeck.Derive.ldih_div_eq (x1 := y3 * y3) (x2 := y1 * y1) (x3 := y2 * y2)
    (x4 := y6 * y6) (x5 := y4 * y4) (x6 := y5 * y5) (by linarith [X3.1])
    (mul_nonneg (Flyspeck.Derive.ups_SLS X3 X1 X5) (Flyspeck.Derive.ups_SSL X3 X2 X4))
  have G5 := Flyspeck.Derive.ldih_div_eq (x1 := y5 * y5) (x2 := y3 * y3) (x3 := y4 * y4)
    (x4 := y2 * y2) (x5 := y6 * y6) (x6 := y1 * y1) (by linarith [X5.1])
    (mul_nonneg (Flyspeck.Derive.ups_SSL X5 X3 X1) (Flyspeck.Derive.ups_SLS X5 X4 X6))
  have G6 := Flyspeck.Derive.ldih_div_eq (x1 := y6 * y6) (x2 := y1 * y1) (x3 := y5 * y5)
    (x4 := y3 * y3) (x5 := y4 * y4) (x6 := y2 * y2) (by linarith [X6.1])
    (mul_nonneg (Flyspeck.Derive.ups_SLS X6 X1 X2) (Flyspeck.Derive.ups_SSL X6 X5 X4))
  simp only [Flyspeck.sol_euler345_x_div_sqrtdelta, Flyspeck.sol_euler156_x_div_sqrtdelta,
    Flyspeck.sol_euler246_x_div_sqrtdelta, Flyspeck.ldih2_x_div_sqrtdelta_posbranch,
    Flyspeck.ldih3_x_div_sqrtdelta_posbranch, Flyspeck.ldih5_x_div_sqrtdelta_posbranch,
    Flyspeck.ldih6_x_div_sqrtdelta_posbranch, Flyspeck.rotate2, Flyspeck.rotate3,
    Flyspeck.rotate4, Flyspeck.rotate5, Flyspeck.rotate6] at hR
  rw [E0, E345, E156, E246, G2, G3, G5, G6, Flyspeck.Derive.mm1_eq, Flyspeck.Derive.mm2_eq,
    Flyspeck.Derive.delta_x_eq] at hR
  have hR := hR.resolve_right (not_lt.2 hd.le)
  unfold FS.ldih_x_div_sqrtdelta_posbranch at hR
  rw [sqrt_mul_self p2.le, sqrt_mul_self p3.le, sqrt_mul_self p5.le, sqrt_mul_self p6.le] at hR
  -- the equalities of the functions `Δ` and of the angles
  have dA : FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have dB : FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) = FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have dC : FS.delta_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) = FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have dD : FS.delta_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) = FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have dE : FS.delta_x (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) = FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have c2a : FS.dih_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c1b : FS.dih_x (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) = FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c5b : FS.dih_x (y5 * y5) (y6 * y6) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) = FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c2c : FS.dih_x (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) = FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c6c : FS.dih_x (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) = FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c5d : FS.dih_x (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) = FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c3d : FS.dih_x (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) (y1 * y1) (y2 * y2) = FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c4d : FS.dih_x (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  -- the solid angles
  have V0 := euler_fs p1 p2 p3 hd (eulerA_pos4 H b1 b2 b3 b4 b5 b6) (tri_lt R2 R3 R4.1)
    (tri_lt R1 R3 R5.1) (tri_lt R1 R2 R6.1)
  have V1 := euler_fs (y1 := y6) (y2 := y1) (y3 := y5) (x4 := y3 * y3) (x5 := y4 * y4)
    (x6 := y2 * y2) p6 p1 p5 (by rw [dC]; exact hd)
    (by linarith [eulerA_pos4 H b1 b5 b6 b4 b2 b3]) (tri_lt R1 R5 R3.1) (tri_lt R6 R5 R4.1)
    (tri_lt R6 R1 R2.1)
  have V2 := euler_fs (y1 := y4) (y2 := y2) (y3 := y6) (x4 := y1 * y1) (x5 := y5 * y5)
    (x6 := y3 * y3) p4 p2 p6 (by rw [dD]; exact hd) (eulerA_pos4 H b4 b2 b6 b1 b5 b3)
    (tri_lt R2 R6 R1.1) (tri_lt R4 R6 R5.1) (tri_lt R4 R2 R3.1)
  have V3 := euler_fs (y1 := y5) (y2 := y3) (y3 := y4) (x4 := y2 * y2) (x5 := y6 * y6)
    (x6 := y1 * y1) p5 p3 p4 (by rw [dE]; exact hd)
    (by linarith [eulerA_pos4 H b4 b5 b3 b1 b2 b6]) (tri_lt R3 R4 R2.1) (tri_lt R5 R4 R6.1)
    (tri_lt R5 R3 R1.1)
  rw [c2a] at V0
  rw [dC, c1b, c5b] at V1
  rw [dD, c2c, c6c] at V2
  rw [dE, c5d, c3d, c4d] at V3
  -- the dihedral angles at the four short edges
  have B2 := dih_pos_fs (x1 := y2 * y2) (x2 := y3 * y3) (x3 := y1 * y1) (x4 := y5 * y5)
    (x5 := y6 * y6) (x6 := y4 * y4) (mul_pos p2 p2) (by rw [dA]; exact hd)
    (delta4_pos4 H b2 b3 b1 b5 b6 b4)
  have B3 := dih_pos_fs (x1 := y3 * y3) (x2 := y1 * y1) (x3 := y2 * y2) (x4 := y6 * y6)
    (x5 := y4 * y4) (x6 := y5 * y5) (mul_pos p3 p3) (by rw [dB]; exact hd)
    (by
      have h := delta4_pos4 H b3 b2 b1 b6 b5 b4
      have e : FS.delta_x4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
          FS.delta_x4 (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) := by
        unfold FS.delta_x4
        ring
      rw [e]
      exact h)
  have B5 := dih_pos_fs (x1 := y5 * y5) (x2 := y3 * y3) (x3 := y4 * y4) (x4 := y2 * y2)
    (x5 := y6 * y6) (x6 := y1 * y1) (mul_pos p5 p5) (by rw [dE]; exact hd)
    (delta4_pos4 H b5 b3 b4 b2 b6 b1)
  have B6 := dih_pos_fs (x1 := y6 * y6) (x2 := y1 * y1) (x3 := y5 * y5) (x4 := y3 * y3)
    (x5 := y4 * y4) (x6 := y2 * y2) (mul_pos p6 p6) (by rw [dC]; exact hd)
    (by
      have h := delta4_pos4 H b6 b5 b1 b3 b2 b4
      have e : FS.delta_x4 (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) =
          FS.delta_x4 (y6 * y6) (y5 * y5) (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) := by
        unfold FS.delta_x4
        ring
      rw [e]
      exact h)
  rw [c2a, dA] at B2
  rw [dB] at B3
  rw [c5d, dE] at B5
  rw [dC] at B6
  -- the function `lmfun`
  have L1 : Flyspeck.lmfun (y1 / 2) = 0 := Flyspeck.Derive.lmfun_high (by linarith [b1.1])
  have L4 : Flyspeck.lmfun (y4 / 2) = 0 := Flyspeck.Derive.lmfun_high (by linarith [b4.1])
  have L2 : Flyspeck.lmfun (y2 / 2) = FS.lfun (y2 / 2) := by
    rw [Flyspeck.Derive.lmfun_low (by linarith [b2.2])]
    unfold FS.lfun
    norm_num
  have L3 : Flyspeck.lmfun (y3 / 2) = FS.lfun (y3 / 2) := by
    rw [Flyspeck.Derive.lmfun_low (by linarith [b3.2])]
    unfold FS.lfun
    norm_num
  have L5 : Flyspeck.lmfun (y5 / 2) = FS.lfun (y5 / 2) := by
    rw [Flyspeck.Derive.lmfun_low (by linarith [b5.2])]
    unfold FS.lfun
    norm_num
  have L6 : Flyspeck.lmfun (y6 / 2) = FS.lfun (y6 / 2) := by
    rw [Flyspeck.Derive.lmfun_low (by linarith [b6.2])]
    unfold FS.lfun
    norm_num
  rw [L1, L2, L3, L4, L5, L6]
  unfold FS.vol_x
  have h8 : 8 * FS.mm1 = 2 * FS.mm1 / π * (4 * π) := by
    field_simp
    ring
  have hq := sqrt_nonneg (FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6))
  have hfin := mul_nonneg hq hR
  refine le_of_le_of_eq hfin ?_
  linear_combination (2 * FS.mm1 / π) * (V0 + V1 + V2 + V3) -
    (8 * FS.mm2 / π) * (FS.lfun (y2 / 2) * B2 + FS.lfun (y3 / 2) * B3 +
      FS.lfun (y5 / 2) * B5 + FS.lfun (y6 / 2) * B6) - h8

end two_long

end Kepler.Sample
