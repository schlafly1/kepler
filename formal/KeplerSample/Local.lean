/-
Sample port: Flyspeck `text_formalization/local/LFJCIXP.hl` (Lemma [LFJCIXP] of the local fan
chapter) with what it depends on: the function `delta` and `DELTA_POS_4POINTS` [LBEVAKV]
(`leg/collect_geom.hl`: the Cayley-Menger determinant of four points of space is not negative),
and `ball_annulus` (`packing/pack_defs.hl`).
-/
import Kepler.Statement

namespace Kepler.Sample
open Metric Set

/-- Flyspeck `delta x12 x13 x14 x23 x24 x34` (`leg/collect_geom.hl`). -/
def delta (x12 x13 x14 x23 x24 x34 : ℝ) : ℝ :=
  -(x12 * x13 * x23) - x12 * x14 * x24 - x13 * x14 * x34 - x23 * x24 * x34 +
    x12 * x34 * (-x12 + x13 + x14 + x23 + x24 - x34) +
    x13 * x24 * (x12 - x13 + x14 + x23 - x24 + x34) +
    x14 * x23 * (x12 + x13 - x14 - x23 + x24 + x34)

theorem dist_sq_eq (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- Flyspeck `DELTA_POS_4POINTS` [LBEVAKV]: `delta` of the squared distances is four times the
square of a determinant. -/
theorem DELTA_POS_4POINTS (x1 x2 x3 x4 : Space) :
    0 ≤ delta (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2) (dist x2 x3 ^ 2)
      (dist x2 x4 ^ 2) (dist x3 x4 ^ 2) := by
  have key : delta (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2) (dist x2 x3 ^ 2)
      (dist x2 x4 ^ 2) (dist x3 x4 ^ 2) =
      4 * ((x2 0 - x1 0) * ((x3 1 - x1 1) * (x4 2 - x1 2) - (x3 2 - x1 2) * (x4 1 - x1 1))
        - (x2 1 - x1 1) * ((x3 0 - x1 0) * (x4 2 - x1 2) - (x3 2 - x1 2) * (x4 0 - x1 0))
        + (x2 2 - x1 2) * ((x3 0 - x1 0) * (x4 1 - x1 1) - (x3 1 - x1 1) * (x4 0 - x1 0))) ^ 2 := by
    simp only [dist_sq_eq, delta]
    ring
  rw [key]
  positivity

/-- Flyspeck `ball_annulus = cball(vec 0, &2 * h0) DIFF ball(vec 0, &2)`, with `h0 = 1.26`. -/
noncomputable def ballAnnulus : Set Space := closedBall 0 (2 * 1.26) \ ball 0 2

/-- Lemma [LFJCIXP].  The first hypothesis is a nonlinear inequality, which Flyspeck supplies
where the lemma is used. -/
theorem LFJCIXP (v u w : Space)
    (H : ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 ∧ y1 ≤ 2.52 ∧ 2 ≤ y2 ∧ y2 ≤ 2.52 ∧ 2 ≤ y3 ∧ y3 ≤ 2.52 ∧
      2 ≤ y4 ∧ y4 ≤ 4.52 ∧ y5 = 2 ∧ y6 = 2 →
      y4 ≤ 3.915 ∨ delta (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 0)
    (hsub : {v, u, w} ⊆ ballAnnulus) (hp : Packing {v, u, w}) (huw : u ≠ w)
    (hvu : ‖v - u‖ = 2) (hvw : ‖v - w‖ = 2) (h : ‖u - w‖ ≤ 4.52) : ‖u - w‖ ≤ 3.915 := by
  have mem : ∀ z ∈ ({v, u, w} : Set Space), 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2.52 := by
    intro z hz
    have := hsub hz
    simp only [ballAnnulus, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at this
    exact ⟨this.2, by linarith [this.1]⟩
  have hv := mem v (by simp)
  have hu := mem u (by simp)
  have hw := mem w (by simp)
  have h2 : 2 ≤ ‖u - w‖ := by
    rw [← dist_eq_norm]; exact hp u (by simp) w (by simp) huw
  have hpos := DELTA_POS_4POINTS 0 w u v
  rw [dist_zero_left, dist_zero_left, dist_zero_left, dist_comm w u, dist_comm w v, dist_comm u v,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, hvu, hvw] at hpos
  rcases H ‖w‖ ‖u‖ ‖v‖ ‖u - w‖ 2 2
    ⟨hw.1, hw.2, hu.1, hu.2, hv.1, hv.2, h2, h, rfl, rfl⟩ with h' | h'
  · exact h'
  · exact absurd hpos (not_le.2 h')

end Kepler.Sample
