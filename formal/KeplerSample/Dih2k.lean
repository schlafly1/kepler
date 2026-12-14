/-
Sample port: `BALL_ANNULUS_3PONITS_NORM_MIN` of Flyspeck `text_formalization/local/dih2k.hl`
(line 852, a proof of 297 lines).

For `v`, `w` in the annulus `2 <= norm <= 2 h0` at distance at least 2, every point of the open
ray from the origin through `w` is at distance at least `sqrt (4 - h0^2)` from `v`.
-/
import KeplerSample.Local

namespace Kepler.Sample
open Metric Set

/-- Flyspeck `BALL_ANNULUS_3PONITS_NORM_MIN`.  (The hypotheses `v ≠ 0`, `w ≠ 0`, `v ≠ w`, not
collinear and `0 < t` of Flyspeck are not needed.) -/
theorem BALL_ANNULUS_3PONITS_NORM_MIN (v w z : Space) (t a : ℝ) (_hv0 : v ≠ 0) (_hw0 : w ≠ 0)
    (_hvw : v ≠ w) (_hcol : ¬ Collinear ℝ {0, v, w}) (h2 : 2 ≤ ‖v - w‖) (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (hz : t • w = z) (_ht : 0 < t) (ha : a = Real.sqrt (4 - 1.26 ^ 2)) :
    a ≤ ‖v - z‖ := by
  simp only [ballAnnulus, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hv hw
  rw [ha, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  rw [← hz, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  have hI : 2 * inner ℝ v w = ‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  set A := ‖v‖ ^ 2
  set B := ‖w‖ ^ 2
  set I := inner ℝ v w
  have hA : 4 ≤ A := by nlinarith [hv.2]
  have hB : 4 ≤ B := by nlinarith [hw.2]
  have hB' : B ≤ 4 * 1.26 ^ 2 := by nlinarith [hw.1, hw.2]
  have hA' : A ≤ 4 * 1.26 ^ 2 := by nlinarith [hv.1, hv.2]
  have hd : 4 ≤ ‖v - w‖ ^ 2 := by nlinarith
  have hI2 : 2 * I ≤ A + B - 4 := by linarith
  rcases le_or_gt I 0 with hneg | hpos
  · nlinarith [mul_nonneg (mul_nonneg _ht.le (neg_nonneg.2 hneg)) (by norm_num : (0 : ℝ) ≤ 2),
      mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ B)]
  · -- `B * (A - 2 t I + t² B) = A B - I² + (t B - I)²` and `I² <= ((A + B - 4) / 2)²`
    have hI3 : I ^ 2 ≤ ((A + B - 4) / 2) ^ 2 := by nlinarith
    have hkey : B * (4 - 1.26 ^ 2) ≤ A * B - I ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : (0 : ℝ) ≤ 4 * 1.26 ^ 2 - B),
        mul_nonneg (by linarith : (0 : ℝ) ≤ A - 4) (by linarith : (0 : ℝ) ≤ 2 * B - (A - 4))]
    have hsq : B * (A - 2 * (t * I) + t ^ 2 * B) = A * B - I ^ 2 + (t * B - I) ^ 2 := by ring
    have hBpos : (0 : ℝ) < B := by linarith
    have : B * (4 - 1.26 ^ 2) ≤ B * (A - 2 * (t * I) + t ^ 2 * B) := by
      rw [hsq]; nlinarith [sq_nonneg (t * B - I)]
    exact le_of_mul_le_mul_left this hBpos

end Kepler.Sample
