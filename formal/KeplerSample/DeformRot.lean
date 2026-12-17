/-
Sample port: the rotation of a node about the axis through another node, by a formula
(`deform_simplex_edge_exists` of `local/CUXVZOZ.hl`), not as in Flyspeck.

* `rotA x u θ`: the vector `u` turned about the axis through `x` by the angle `θ`.  Its inner
  product with any vector is `rotA_inner`; it keeps the norm and the distance to `x`
  (`rotA_norm`, `rotA_dist`).
* `rotA_hasDeriv`: the derivative at `0` of the inner product with `w` is a multiple of
  `triple x u w`, so that the node comes nearer to `w` for small positive angles when the triple
  product is positive (`rotA_gt`), and a triple product that is zero becomes positive when its
  derivative is positive (`rotA_keep`).
-/
import KeplerSample.DeformSecond
import KeplerSample.DeformMove

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

theorem triple_inner_cross (x u r : Space) : triple x u r = inner ℝ (cross x u) r := by cr

theorem triple_inner_cross' (x u r : Space) : triple r x u = inner ℝ r (cross x u) := by cr

/-- The rotation of `u` about the axis through `x`. -/
noncomputable def rotA (x u : Space) (θ : ℝ) : Space :=
  u + (cos θ - 1) • (u - (inner ℝ u x * ‖x‖⁻¹ ^ 2) • x) + (sin θ * ‖x‖⁻¹) • cross x u

theorem rotA_zero (x u : Space) : rotA x u 0 = u := by simp [rotA]

theorem rotA_continuous (x u : Space) : Continuous (rotA x u) := by
  unfold rotA
  fun_prop

theorem rotA_inner (x u w : Space) (θ : ℝ) :
    inner ℝ (rotA x u θ) w = inner ℝ u w +
      ((cos θ - 1) * (inner ℝ u w - inner ℝ u x * ‖x‖⁻¹ ^ 2 * inner ℝ x w) +
        sin θ * (‖x‖⁻¹ * triple x u w)) := by
  have e : inner ℝ (cross x u) w = triple x u w := (triple_inner_cross x u w).symm
  unfold rotA
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, e]
  ring

theorem inv_norm_sq {x : Space} (hx : x ≠ 0) : ‖x‖⁻¹ ^ 2 * inner ℝ x x = 1 := by
  have hX : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [real_inner_self_eq_norm_sq]
  field_simp

/-- The rotation keeps the inner product with the axis. -/
theorem rotA_inner_axis {x : Space} (hx : x ≠ 0) (u : Space) (θ : ℝ) :
    inner ℝ (rotA x u θ) x = inner ℝ u x := by
  have hn := inv_norm_sq hx
  have z2 : triple x u x = 0 := by cr
  rw [rotA_inner, z2]
  linear_combination (-(cos θ - 1) * inner ℝ u x) * hn

theorem rotA_inner_self {x : Space} (hx : x ≠ 0) (u : Space) (θ : ℝ) :
    inner ℝ (rotA x u θ) (rotA x u θ) = inner ℝ u u := by
  have hn := inv_norm_sq hx
  have hcs := sin_sq_add_cos_sq θ
  have i1 := rotA_inner x u u θ
  have i2 := rotA_inner_axis hx u θ
  have i3 := rotA_inner x u (cross x u) θ
  have z1 : triple x u u = 0 := by cr
  have z3 : triple x u (cross x u) = inner ℝ x x * inner ℝ u u - inner ℝ u x ^ 2 := by cr
  have z4 : inner ℝ u (cross x u) = 0 := by cr
  have z5 : inner ℝ x (cross x u) = 0 := by cr
  have t : triple x u (rotA x u θ) = inner ℝ (rotA x u θ) (cross x u) := by
    rw [triple_inner_cross, real_inner_comm]
  rw [z1, real_inner_comm u x] at i1
  rw [z3, z4, z5] at i3
  rw [rotA_inner x u (rotA x u θ) θ, real_inner_comm (rotA x u θ) u,
    real_inner_comm (rotA x u θ) x, t, i1, i2, i3]
  linear_combination (inner ℝ u u - inner ℝ u x ^ 2 * ‖x‖⁻¹ ^ 2) * hcs +
    (sin θ ^ 2 * inner ℝ u u) * hn

theorem rotA_norm {x : Space} (hx : x ≠ 0) (u : Space) (θ : ℝ) : ‖rotA x u θ‖ = ‖u‖ := by
  have h := rotA_inner_self hx u θ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem rotA_dist {x : Space} (hx : x ≠ 0) (u : Space) (θ : ℝ) :
    dist (rotA x u θ) x = dist u x := by
  have h1 := dist_sq_inner (rotA x u θ) x
  have h2 := dist_sq_inner u x
  rw [rotA_inner_self hx, rotA_inner_axis hx] at h1
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [h1, h2])

/-- A larger inner product is a smaller distance. -/
theorem rotA_dist_lt {x u w : Space} (hx : x ≠ 0) {θ : ℝ}
    (h : inner ℝ u w < inner ℝ (rotA x u θ) w) : dist (rotA x u θ) w < dist u w := by
  have h1 := dist_sq_inner (rotA x u θ) w
  have h2 := dist_sq_inner u w
  rw [rotA_inner_self hx] at h1
  by_contra hc
  have := not_lt.1 hc
  nlinarith [dist_nonneg (x := u) (y := w), dist_nonneg (x := rotA x u θ) (y := w)]

theorem rotA_dist_gt {x u w : Space} (hx : x ≠ 0) {θ : ℝ}
    (h : inner ℝ (rotA x u θ) w < inner ℝ u w) : dist u w < dist (rotA x u θ) w := by
  have h1 := dist_sq_inner (rotA x u θ) w
  have h2 := dist_sq_inner u w
  rw [rotA_inner_self hx] at h1
  by_contra hc
  have := not_lt.1 hc
  nlinarith [dist_nonneg (x := u) (y := w), dist_nonneg (x := rotA x u θ) (y := w)]

theorem rotA_hasDeriv (x u w : Space) :
    HasDerivAt (fun θ => inner ℝ (rotA x u θ) w) (‖x‖⁻¹ * triple x u w) 0 := by
  have h : (fun θ => inner ℝ (rotA x u θ) w) = fun θ => inner ℝ u w +
      ((cos θ - 1) * (inner ℝ u w - inner ℝ u x * ‖x‖⁻¹ ^ 2 * inner ℝ x w) +
        sin θ * (‖x‖⁻¹ * triple x u w)) := funext (rotA_inner x u w)
  have d := ((((hasDerivAt_cos (0 : ℝ)).sub_const 1).mul_const
    (inner ℝ u w - inner ℝ u x * ‖x‖⁻¹ ^ 2 * inner ℝ x w)).add
    ((hasDerivAt_sin (0 : ℝ)).mul_const (‖x‖⁻¹ * triple x u w))).const_add (inner ℝ u w)
  rw [h]
  convert d using 1
  simp

theorem inv_norm_pos {x : Space} (hx : x ≠ 0) : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)

/-- For small positive angles the node is nearer to `w`, when the triple product is positive. -/
theorem rotA_gt {x u w : Space} (hx : x ≠ 0) (h : 0 < triple x u w) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), inner ℝ u w < inner ℝ (rotA x u θ) w := by
  have := gt_right_of_deriv_pos (rotA_hasDeriv x u w) (mul_pos (inv_norm_pos hx) h)
  simpa only [rotA_zero] using this

/-- For small negative angles the node is farther from `w`. -/
theorem rotA_lt_left {x u w : Space} (hx : x ≠ 0) (h : 0 < triple x u w) :
    ∀ᶠ θ in 𝓝[<] (0 : ℝ), inner ℝ (rotA x u θ) w < inner ℝ u w := by
  have := lt_left_of_deriv_pos (rotA_hasDeriv x u w) (mul_pos (inv_norm_pos hx) h)
  simpa only [rotA_zero] using this

theorem rotA_lt {x u w : Space} (hx : x ≠ 0) (h : triple x u w < 0) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), inner ℝ (rotA x u θ) w < inner ℝ u w := by
  have := lt_right_of_deriv_neg (rotA_hasDeriv x u w)
    (mul_neg_of_pos_of_neg (inv_norm_pos hx) h)
  simpa only [rotA_zero] using this

theorem rotA_gt_left {x u w : Space} (hx : x ≠ 0) (h : triple x u w < 0) :
    ∀ᶠ θ in 𝓝[<] (0 : ℝ), inner ℝ u w < inner ℝ (rotA x u θ) w := by
  have := gt_left_of_deriv_neg (rotA_hasDeriv x u w)
    (mul_neg_of_pos_of_neg (inv_norm_pos hx) h)
  simpa only [rotA_zero] using this

/-- A positive inner product stays positive near the angle `0`. -/
theorem rotA_pos_nhds {x u w : Space} (h : 0 < inner ℝ u w) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < inner ℝ (rotA x u θ) w :=
  ((rotA_continuous x u).inner continuous_const).continuousAt.eventually
    (lt_mem_nhds (by show 0 < inner ℝ (rotA x u 0) w; rw [rotA_zero]; exact h))

/-- An inner product that is positive, or zero with a positive derivative, is positive for
small positive angles. -/
theorem rotA_keep {x u w : Space} (hx : x ≠ 0)
    (h : 0 < inner ℝ u w ∨ (inner ℝ u w = 0 ∧ 0 < triple x u w)) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < inner ℝ (rotA x u θ) w := by
  rcases h with h | ⟨h0, h⟩
  · exact (rotA_pos_nhds h).filter_mono nhdsWithin_le_nhds
  · have := rotA_gt hx h
    rw [h0] at this
    exact this

theorem rotA_dist_tendsto (x u w : Space) :
    Tendsto (fun θ => dist (rotA x u θ) w) (𝓝 0) (𝓝 (dist u w)) := by
  have := ((rotA_continuous x u).dist (continuous_const (y := w))).tendsto 0
  rwa [rotA_zero] at this

end Kepler.Sample
