/-
Sample port: the motion of one node of a simplex (`deform_simplex_edge_exists` of
`local/CUXVZOZ.hl`), not as in Flyspeck.

* `exists_move`: for `a, p, b` that are not coplanar with the origin, `p` moves on the circle
  about the axis through `a`, keeping its norm and its distance to `a`, and its distance to `b`
  becomes smaller at points arbitrarily near.  Flyspeck prescribes the three lengths
  (`mk_simplex1`); here the circle is written in a frame, and the distance to `b` is not
  locally least because its derivative is a multiple of `triple a p b`.
-/
import KeplerSample.DeformTaum

namespace Kepler.Sample
open Set Function Real Filter Topology

theorem frame_coords {a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3) (u v w : ℝ) :
    inner ℝ (u • a1 + v • a2 + w • a3) a1 = u ∧ inner ℝ (u • a1 + v • a2 + w • a3) a2 = v ∧
      inner ℝ (u • a1 + v • a2 + w • a3) a3 = w := by
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := hA
  have h21 : inner ℝ a2 a1 = 0 := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ a3 a1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ a3 a2 = 0 := by rw [real_inner_comm]; exact h23
  simp only [inner_add_left, real_inner_smul_left, h11, h22, h33, h12, h13, h23, h21, h31, h32]
  refine ⟨by ring, by ring, by ring⟩

theorem dist_sq_inner (x b : Space) :
    dist x b ^ 2 = inner ℝ x x + inner ℝ b b - 2 * inner ℝ x b := by
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- A node moves, keeping its norm and its distance to `a`, nearer to `b`. -/
theorem exists_move {a p b : Space} (ha : a ≠ 0) (hT : triple a p b ≠ 0) :
    ∃ γ : ℝ → Space, Continuous γ ∧ γ 0 = p ∧ (∀ θ, ‖γ θ‖ = ‖p‖) ∧
      (∀ θ, dist (γ θ) a = dist p a) ∧ ∃ᶠ θ in 𝓝 (0 : ℝ), dist (γ θ) b < dist p b := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h3 : inner ℝ (‖a‖⁻¹ • a) (‖a‖⁻¹ • a) = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨a1, a2, hA⟩ := exists_frame _ h3
  have haa : a = ‖a‖ • (‖a‖⁻¹ • a) := by
    rw [smul_smul, mul_inv_cancel₀ hna.ne', one_smul]
  generalize ‖a‖⁻¹ • a = a3 at hA haa
  have hTr : triple a p b = ‖a‖ * (inner ℝ p a1 * inner ℝ b a2 - inner ℝ p a2 * inner ℝ b a1) := by
    have := frame_triple hA (v := a) (by rw [dist_zero_right, sub_zero]; exact haa.symm) p b
    rwa [dist_zero_right] at this
  have hB : inner ℝ p a1 * inner ℝ b a2 - inner ℝ p a2 * inner ℝ b a1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hTr
    exact hT hTr
  let γ : ℝ → Space := fun θ => (inner ℝ p a1 * cos θ - inner ℝ p a2 * sin θ) • a1 +
    (inner ℝ p a1 * sin θ + inner ℝ p a2 * cos θ) • a2 + inner ℝ p a3 • a3
  have hc : ∀ θ, inner ℝ (γ θ) a1 = inner ℝ p a1 * cos θ - inner ℝ p a2 * sin θ ∧
      inner ℝ (γ θ) a2 = inner ℝ p a1 * sin θ + inner ℝ p a2 * cos θ ∧
      inner ℝ (γ θ) a3 = inner ℝ p a3 := fun θ => frame_coords hA _ _ _
  have hself : ∀ θ, inner ℝ (γ θ) (γ θ) = inner ℝ p p := by
    intro θ
    rw [hA.inner_eq (γ θ) (γ θ), hA.inner_eq p p, (hc θ).1, (hc θ).2.1, (hc θ).2.2]
    nlinarith [sin_sq_add_cos_sq θ]
  have hnorm : ∀ θ, ‖γ θ‖ = ‖p‖ := by
    intro θ
    have := hself θ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hia : ∀ θ, inner ℝ (γ θ) a = inner ℝ p a := by
    intro θ
    rw [haa, real_inner_smul_right, real_inner_smul_right, (hc θ).2.2]
  have hib : ∀ θ, inner ℝ (γ θ) b = inner ℝ b a1 * (inner ℝ p a1 * cos θ - inner ℝ p a2 * sin θ) +
      inner ℝ b a2 * (inner ℝ p a1 * sin θ + inner ℝ p a2 * cos θ) +
      inner ℝ p a3 * inner ℝ b a3 := by
    intro θ
    rw [hA.inner_eq (γ θ) b, (hc θ).1, (hc θ).2.1, (hc θ).2.2]
    ring
  have h0 : γ 0 = p := by
    show (inner ℝ p a1 * cos 0 - inner ℝ p a2 * sin 0) • a1 +
      (inner ℝ p a1 * sin 0 + inner ℝ p a2 * cos 0) • a2 + inner ℝ p a3 • a3 = p
    rw [cos_zero, sin_zero, mul_one, mul_zero, sub_zero, mul_zero, mul_one, zero_add]
    exact (hA.expand p).symm
  refine ⟨γ, by fun_prop, h0, hnorm, ?_, ?_⟩
  · intro θ
    have e : dist (γ θ) a ^ 2 = dist p a ^ 2 := by
      rw [dist_sq_inner, dist_sq_inner, hself, hia]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 e
  · by_contra hf
    rw [not_frequently] at hf
    have hder : HasDerivAt (fun θ => inner ℝ (γ θ) b)
        (inner ℝ p a1 * inner ℝ b a2 - inner ℝ p a2 * inner ℝ b a1) 0 := by
      have e : (fun θ => inner ℝ (γ θ) b) = fun θ : ℝ =>
          inner ℝ b a1 * (inner ℝ p a1 * cos θ - inner ℝ p a2 * sin θ) +
          inner ℝ b a2 * (inner ℝ p a1 * sin θ + inner ℝ p a2 * cos θ) +
          inner ℝ p a3 * inner ℝ b a3 := funext hib
      rw [e]
      have hcos := hasDerivAt_cos (0 : ℝ)
      have hsin := hasDerivAt_sin (0 : ℝ)
      have t := ((((hcos.const_mul (inner ℝ p a1)).sub (hsin.const_mul (inner ℝ p a2))).const_mul
        (inner ℝ b a1)).add (((hsin.const_mul (inner ℝ p a1)).add
        (hcos.const_mul (inner ℝ p a2))).const_mul (inner ℝ b a2))).add_const
        (inner ℝ p a3 * inner ℝ b a3)
      refine t.congr_deriv ?_
      rw [sin_zero, cos_zero]
      ring
    have hmax : IsLocalMax (fun θ => inner ℝ (γ θ) b) 0 := by
      filter_upwards [hf] with θ hθ
      have h1 : dist p b ≤ dist (γ θ) b := not_lt.1 hθ
      have h2 : dist p b ^ 2 ≤ dist (γ θ) b ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      rw [dist_sq_inner, dist_sq_inner, hself] at h2
      show inner ℝ (γ θ) b ≤ inner ℝ (γ 0) b
      rw [h0]
      linarith
    exact hB (hmax.hasDerivAt_eq_zero hder)

end Kepler.Sample
