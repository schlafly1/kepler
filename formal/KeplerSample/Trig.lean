/-
Sample port: Flyspeck `text_formalization/trigonometry/trig2.hl`, lines 80-265
(Lemma [RLXWSTK], the spherical law of cosines, with its auxiliary lemmas).
-/
import Mathlib

namespace Kepler.Sample
open InnerProductGeometry Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Flyspeck `arcV u v w = acs (((v - u) dot (w - u)) / (norm (v - u) * norm (w - u)))`. -/
noncomputable def arcV (u v w : E) : ℝ :=
  arccos (inner ℝ (v - u) (w - u) / (‖v - u‖ * ‖w - u‖))

/-- Flyspeck `dihV`. -/
noncomputable def dihV (w0 w1 w2 w3 : E) : ℝ :=
  let va := w2 - w0
  let vb := w3 - w0
  let vc := w1 - w0
  let vap := inner ℝ vc vc • va - inner ℝ va vc • vc
  let vbp := inner ℝ vc vc • vb - inner ℝ vb vc • vc
  arcV 0 vap vbp

/-- Flyspeck `ANGLE_EQ_ARCV`: `arcV` is Mathlib's angle between vectors. -/
theorem arcV_eq_angle (u v w : E) : arcV u v w = angle (v - u) (w - u) := rfl

/-- Flyspeck `COMPUTE_NORM_OF_P`, `SQRT_SEPARATED`, `MOVE_NORM_OUT_OF_SQRT`,
`NOT_2EQ_IMP_SIN_ARCV`. -/
theorem norm_proj (x u : E) :
    ‖inner ℝ x x • u - inner ℝ u x • x‖ = ‖x‖ * (sin (angle x u) * (‖x‖ * ‖u‖)) := by
  rw [sin_angle_mul_norm_mul_norm]
  have hcs : 0 ≤ inner ℝ x x * inner ℝ u u - inner ℝ x u * inner ℝ x u :=
    sub_nonneg.2 (real_inner_mul_inner_self_le x u)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt hcs, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u x]
  ring

theorem inner_proj (x u w : E) :
    inner ℝ (inner ℝ x x • u - inner ℝ u x • x) (inner ℝ x x • w - inner ℝ w x • x) =
      inner ℝ x x * (inner ℝ x x * inner ℝ u w - inner ℝ u x * inner ℝ x w) := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x w]
  ring

theorem sub_ne_zero_of_not_collinear {v0 vc va : E} (h : ¬ Collinear ℝ {v0, vc, va}) :
    vc - v0 ≠ 0 ∧ va - v0 ≠ 0 := by
  constructor <;> intro h0 <;> apply h <;> rw [sub_eq_zero.1 h0]
  · have : ({v0, v0, va} : Set E) = {v0, va} := by ext; simp
    rw [this]; exact collinear_pair ℝ _ _
  · have : ({v0, vc, v0} : Set E) = {v0, vc} := by ext; simp; tauto
    rw [this]; exact collinear_pair ℝ _ _

/-- Lemma [RLXWSTK], the spherical law of cosines. -/
theorem RLXWSTK (v0 va vb vc : E) (h1 : ¬ Collinear ℝ {v0, vc, va})
    (h2 : ¬ Collinear ℝ {v0, vc, vb}) :
    cos (dihV v0 vc va vb) =
      (cos (arcV v0 va vb) - cos (arcV v0 vc vb) * cos (arcV v0 vc va)) /
        (sin (arcV v0 vc vb) * sin (arcV v0 vc va)) := by
  obtain ⟨hx, hu⟩ := sub_ne_zero_of_not_collinear h1
  obtain ⟨-, hw⟩ := sub_ne_zero_of_not_collinear h2
  simp only [dihV, arcV_eq_angle, sub_zero]
  generalize vc - v0 = x at *
  generalize va - v0 = u at *
  generalize vb - v0 = w at *
  rw [cos_angle, inner_proj, norm_proj, norm_proj, cos_angle, cos_angle, cos_angle,
    real_inner_self_eq_norm_sq]
  have hX : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hU : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hW : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  by_cases hsa : sin (angle x w) = 0
  · simp [hsa]
  by_cases hsb : sin (angle x u) = 0
  · simp [hsb]
  rw [real_inner_comm x u]
  field_simp

end Kepler.Sample
