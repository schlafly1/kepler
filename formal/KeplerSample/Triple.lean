/-
Sample port, fourth part: towards Flyspeck's `GGRLKHP`.  The azimuth angle and the triple
product.

`triple v b y` is the determinant of `v, b, y`.  Around the axis from `0` to `v`, it is a
positive multiple of the sine of the angle from `b` to `y` (`triple_eq_sin_sub`), so a wedge of
angle less than `π` is cut out by two linear inequalities (`mem_wedge_iff`).  Flyspeck has the
corresponding facts for `azim` in `fan/topology.hl` and in HOL Light's `Multivariate/flyspeck.ml`
(`WEDGE_LUNE`, `AZIM_EQ_0_PI_IMP_COPLANAR`, ...).
-/
import KeplerSample.SolidAngle

namespace Kepler.Sample
open Set Function Real

/-- The triple product `(b × y) · v`. -/
noncomputable def triple (v b y : Space) : ℝ := inner ℝ (cross b y) v

theorem triple_coord (v b y : Space) : triple v b y =
    (b 1 * y 2 - b 2 * y 1) * v 0 + (b 2 * y 0 - b 0 * y 2) * v 1 +
      (b 0 * y 1 - b 1 * y 0) * v 2 := by
  simp only [triple, inner_coord, cross_0, cross_1, cross_2]

theorem inner_cross_cross (b y p q : Space) : inner ℝ (cross b y) (cross p q) =
    inner ℝ b p * inner ℝ y q - inner ℝ b q * inner ℝ y p := by
  simp only [inner_coord, cross_0, cross_1, cross_2]; ring

theorem cross_frame {a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3) : cross a1 a2 = a3 := by
  have x := hA.expand (cross a1 a2)
  have c1 : inner ℝ (cross a1 a2) a1 = 0 := by
    simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  have c2 : inner ℝ (cross a1 a2) a2 = 0 := by
    simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  have hn := inner_cross_cross a1 a2 a1 a2
  have hi := hA.inner_eq (cross a1 a2) (cross a1 a2)
  rw [c1, c2, hn, hA.1, hA.2.1, hA.2.2.2.1] at hi
  have hpos := hA.2.2.2.2.2.2
  have hc : inner ℝ (cross a1 a2) a3 = 1 := by nlinarith
  rw [c1, c2, hc, zero_smul, zero_smul, zero_add, zero_add, one_smul] at x
  exact x

/-- The triple product in a frame of the axis. -/
theorem frame_triple {a1 a2 a3 v : Space} (hA : Orthonormal3 a1 a2 a3)
    (hd : dist v 0 • a3 = v - 0) (b y : Space) :
    triple v b y = dist v 0 * (inner ℝ b a1 * inner ℝ y a2 - inner ℝ b a2 * inner ℝ y a1) := by
  rw [← inner_cross_cross, cross_frame hA, ← real_inner_smul_right, hd, sub_zero]
  rfl

/-- The triple product of `v, y, z` is a multiple of the sine of the angle from `y` to `z`. -/
theorem triple_eq_sin_sub {v b : Space} (hb : ¬ Collinear ℝ {0, v, b}) (y z : Space) :
    ∃ k : ℝ, 0 ≤ k ∧ (¬ Collinear ℝ {0, v, y} → ¬ Collinear ℝ {0, v, z} → 0 < k) ∧
      triple v y z = k * sin (azim 0 v b z - azim 0 v b y) := by
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (ne_of_not_collinear hb)
  have hN := proj_normSq_pos hA hd hb
  obtain ⟨ρy, hρy, hρy', y1, y2⟩ := azim_coords hA hd hb y
  obtain ⟨ρz, hρz, hρz', z1, z2⟩ := azim_coords hA hd hb z
  simp only [sub_zero] at hN y1 y2 z1 z2
  have hdpos : 0 < dist v 0 := dist_pos.2 (ne_of_not_collinear hb)
  refine ⟨dist v 0 * ρy * ρz * (inner ℝ b a1 ^ 2 + inner ℝ b a2 ^ 2), by positivity,
    fun hy hz => ?_, ?_⟩
  · have := hρy' hy
    have := hρz' hz
    positivity
  · rw [frame_triple hA hd, y1, y2, z1, z2, sin_sub]; ring

/-- The triple product of `v, b, y` is a multiple of the sine of the angle from `b` to `y`. -/
theorem triple_eq_sin {v b : Space} (hb : ¬ Collinear ℝ {0, v, b}) (y : Space) :
    ∃ k : ℝ, 0 ≤ k ∧ (¬ Collinear ℝ {0, v, y} → 0 < k) ∧
      triple v b y = k * sin (azim 0 v b y) := by
  obtain ⟨k, hk, hk', h⟩ := triple_eq_sin_sub hb b y
  rw [azim_self hb, sub_zero] at h
  exact ⟨k, hk, fun hy => hk' hb hy, h⟩

theorem triple_pos_of_azim {v u w : Space} (hu : ¬ Collinear ℝ {0, v, u})
    (hw : ¬ Collinear ℝ {0, v, w}) (h0 : 0 < azim 0 v u w) (hπ : azim 0 v u w < π) :
    0 < triple v u w := by
  obtain ⟨k, -, hk, h⟩ := triple_eq_sin hu w
  rw [h]
  exact mul_pos (hk hw) (sin_pos_of_pos_of_lt_pi h0 hπ)

theorem sin_pos_imp {γ : ℝ} (h0 : 0 ≤ γ) (h2 : γ < 2 * π) (hs : 0 < sin γ) : 0 < γ ∧ γ < π := by
  constructor
  · rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h, sin_zero] at hs; exact absurd hs (lt_irrefl _)
  · by_contra hc
    push Not at hc
    have : sin (γ - 2 * π) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [sin_sub_two_pi] at this
    linarith

/-- A wedge of angle less than `π` is cut out by two linear inequalities. -/
theorem mem_wedge_iff {v u w y : Space} (hu : ¬ Collinear ℝ {0, v, u})
    (hw : ¬ Collinear ℝ {0, v, w}) (hπ : azim 0 v u w < π) :
    y ∈ wedge 0 v u w ↔ 0 < triple v u y ∧ 0 < triple v y w := by
  have hθ0 := azim_nonneg 0 v u w
  constructor
  · rintro ⟨hy, h1, h2⟩
    obtain ⟨k, -, hk, e⟩ := triple_eq_sin hu y
    obtain ⟨k', -, hk', e'⟩ := triple_eq_sin_sub hu y w
    rw [e, e']
    exact ⟨mul_pos (hk hy) (sin_pos_of_pos_of_lt_pi h1 (by linarith)),
      mul_pos (hk' hy hw) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk0, hk, e⟩ := triple_eq_sin hu y
    obtain ⟨k', hk0', hk', e'⟩ := triple_eq_sin_sub hu y w
    have hy : ¬ Collinear ℝ {0, v, y} := by
      intro hc
      rw [e, azim_of_collinear_right hc, sin_zero, mul_zero] at h1
      exact lt_irrefl _ h1
    have hs : 0 < sin (azim 0 v u y) := by
      rw [e] at h1
      exact (pos_iff_pos_of_mul_pos h1).1 (hk hy)
    have hs' : 0 < sin (azim 0 v u w - azim 0 v u y) := by
      rw [e'] at h2
      exact (pos_iff_pos_of_mul_pos h2).1 (hk' hy hw)
    obtain ⟨g0, gπ⟩ := sin_pos_imp (azim_nonneg _ _ _ _) (azim_lt _ _ _ _) hs
    refine ⟨hy, g0, ?_⟩
    by_contra hc
    push Not at hc
    have : sin (azim 0 v u w - azim 0 v u y) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith

end Kepler.Sample
