/-
Sample port: the four-point lemma `BALL_ANNULUS_4PONITS_AFF_GT` (`local/dih2k.hl`), for the
closedness of the configurations (`CLOSED_SY`, `local/WJSCPRO.hl`).

* `annulus_line_dist` (`BALL_ANNULUS_3PONITS_NORM_MIN`): if `v` and `z` are in the annulus and
  at least `2` apart, every point `a • z` with `0 ≤ a` is at least `√(4 - h0²)` from `v`.
* `four_point`: if `v`, `w`, `z` are in the annulus, `z` is at least `2` from `v` and from `w`,
  and `dist v w ≤ 3.01` (`cstab`), then `z` is not in the open cone on `v` and `w`:
  `z ≠ α • v + β • w` for `0 < α`, `0 < β`.

The proof is Flyspeck's: the ray of `z` meets the segment from `v` to `w` at a point that is at
least `√(4 - h0²) > 1.553` from both ends, and `2 · 1.553 > 3.01`.
-/
import KeplerSample.XwitccnCont

namespace Kepler.Sample
open Set Function Real

/-- `BALL_ANNULUS_3PONITS_NORM_MIN`, squared (`4 - h0² = 2.4124`). -/
theorem annulus_line_dist {v z : Space} (hv : v ∈ ballAnnulus) (hz : z ∈ ballAnnulus)
    (hd : 2 ≤ dist z v) {a : ℝ} (ha : 0 ≤ a) : 2.4124 ≤ ‖v - a • z‖ ^ 2 := by
  obtain ⟨v1, v2⟩ := annulus_norm hv
  obtain ⟨z1, z2⟩ := annulus_norm hz
  have e1 : ‖v - a • z‖ ^ 2 = ‖v‖ ^ 2 - 2 * a * inner ℝ v z + a ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have e2 : dist z v ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ v z + ‖v‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]
  have hd2 : 4 ≤ dist z v ^ 2 := by nlinarith
  rw [e1]
  rw [e2] at hd2
  obtain ⟨X, hX⟩ : ∃ X, X = ‖v‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖z‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = inner ℝ v z := ⟨_, rfl⟩
  rw [← hX, ← hZ, ← hP] at hd2 ⊢
  have X1 : 4 ≤ X := by rw [hX]; nlinarith
  have X2 : X ≤ 6.3504 := by rw [hX]; nlinarith
  have Z1 : 4 ≤ Z := by rw [hZ]; nlinarith
  have Z2 : Z ≤ 6.3504 := by rw [hZ]; nlinarith
  by_cases hP0 : P ≤ 0
  · nlinarith [mul_nonneg ha (neg_nonneg.2 hP0), mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ Z)]
  · have hP1 : 0 < P := not_le.1 hP0
    have hQ : P ≤ (X + Z - 4) / 2 := by linarith
    have hPQ : P ^ 2 ≤ ((X + Z - 4) / 2) ^ 2 := pow_le_pow_left₀ hP1.le hQ 2
    have g : 4 * X * Z - (X + Z - 4) ^ 2 - 9.6496 * Z =
        Z * (6.3504 - Z) + (X - 4) * (2 * Z - X + 4) := by ring
    have g1 : 0 ≤ Z * (6.3504 - Z) := mul_nonneg (by linarith) (by linarith)
    have g2 : 0 ≤ (X - 4) * (2 * Z - X + 4) := mul_nonneg (by linarith) (by linarith)
    have key : Z * 2.4124 ≤ Z * (X - 2 * a * P + a ^ 2 * Z) := by
      nlinarith [sq_nonneg (a * Z - P)]
    exact le_of_mul_le_mul_left key (by linarith)

/-- `BALL_ANNULUS_4PONITS_AFF_GT`: no node in the open cone on an edge. -/
theorem four_point {v w z : Space} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hz : z ∈ ballAnnulus) (h1 : 2 ≤ dist z v) (h2 : 2 ≤ dist z w) (h3 : dist v w ≤ 3.01)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : z ≠ α • v + β • w := by
  intro e
  obtain ⟨c, hc⟩ : ∃ c, c = α + β := ⟨_, rfl⟩
  have cpos : 0 < c := by rw [hc]; linarith
  have scale : ∀ u : Space, ‖c • u - z‖ ^ 2 = c ^ 2 * ‖u - (1 / c) • z‖ ^ 2 := by
    intro u
    have : c • u - z = c • (u - (1 / c) • z) := by
      rw [smul_sub, smul_smul, mul_one_div_cancel cpos.ne', one_smul]
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have ev : c • v - z = β • (v - w) := by
    rw [e, hc]
    module
  have ew : c • w - z = α • (w - v) := by
    rw [e, hc]
    module
  have a0 : (0 : ℝ) ≤ 1 / c := by positivity
  have Lv := annulus_line_dist hv hz h1 a0
  have Lw := annulus_line_dist hw hz h2 a0
  have Sv := scale v
  have Sw := scale w
  rw [ev, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← dist_eq_norm] at Sv
  rw [ew, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← dist_eq_norm, dist_comm] at Sw
  obtain ⟨D, hD⟩ : ∃ D, D = dist v w := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact dist_nonneg
  rw [← hD] at Sv Sw h3
  have c2 : 0 < c ^ 2 := by positivity
  have Bv : 2.4124 * c ^ 2 ≤ (β * D) ^ 2 := by
    rw [mul_pow, Sv]
    nlinarith
  have Bw : 2.4124 * c ^ 2 ≤ (α * D) ^ 2 := by
    rw [mul_pow, Sw]
    nlinarith
  have Rv : 1.553 * c ≤ β * D := by
    by_contra h
    have h' : β * D < 1.553 * c := not_le.1 h
    have := mul_self_lt_mul_self (mul_nonneg hβ.le D0) h'
    nlinarith
  have Rw : 1.553 * c ≤ α * D := by
    by_contra h
    have h' : α * D < 1.553 * c := not_le.1 h
    have := mul_self_lt_mul_self (mul_nonneg hα.le D0) h'
    nlinarith
  have : 3.106 * c ≤ c * D := by rw [hc] at Rv Rw ⊢; nlinarith
  nlinarith

end Kepler.Sample
