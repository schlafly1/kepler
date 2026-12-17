/-
Sample port: the quadrilaterals with long diagonals are strictly convex (`SCS_4I2_STRAIGHT`,
`ear_acute` of `local/ARDBZYE.hl`), not as in Flyspeck.

* `ear_inner_pos`: by the inequality `2485876245a`, at a node `v` with a neighbour `x` and a
  node `y` at distance at least `3`, the angle between the planes is acute:
  `0 < ⟪v × x, v × y⟫`.
* `quad_strict`: four points with nonnegative triple products of consecutive points and acute
  angles have a positive triple product.  If `triple a b c = 0`, Cramer's rule gives that all
  the four triple products are zero, and then the signs of the acute angles in the plane are
  inconsistent.
-/
import KeplerSample.DeformMove

namespace Kepler.Sample
open Set Function Real

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

theorem cross_cross_a (a b c : Space) :
    cross (cross b a) (cross a c) = (-triple a b c) • a := by
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2, triple_coord, inner_coord] <;> ring

theorem cross_cross_c (a b c : Space) :
    cross (cross b c) (cross a c) = (-triple a b c) • c := by
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2, triple_coord, inner_coord] <;> ring

theorem cross_zero_left (x : Space) : cross 0 x = 0 := by
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2]

/-- Vectors parallel to `n`. -/
theorem par_inner {u n : Space} (h : cross u n = 0) (w : Space) :
    inner ℝ u w * inner ℝ n n = inner ℝ u n * inner ℝ w n := by
  have e := inner_cross_cross u n w n
  rw [h] at e
  have z : inner ℝ (0 : Space) (cross w n) = 0 := inner_zero_left _
  rw [z] at e
  rw [real_inner_comm n w]
  linarith

/-- The acute angle of an ear. -/
theorem ear_inner_pos (tm : Flyspeck.P_main_nonlinear_terminal_v11) {v x y : Space}
    (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 25) (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25) (hy : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 63 / 25)
    (hxy : 2 ≤ dist x y ∧ dist x y ≤ 63 / 25) (hvx : 2 ≤ dist v x ∧ dist v x ≤ 63 / 25)
    (hvy : 3 ≤ dist v y) : 0 < inner ℝ (cross v x) (cross v y) := by
  have hvy2 : dist v y ≤ 2 * (63 / 25) := by
    have := dist_le_norm_add_norm v y
    linarith [hv.2, hy.2]
  have key := tm.i2485876245a ‖v‖ ‖x‖ ‖y‖ (dist x y) (dist v y) (dist v x)
  simp only [Flyspeck.ineq, Flyspeck.delta4_y, Flyspeck.y_of_x,
    Flyspeck.Derive.delta_x4_eq] at key
  have k := key hv hx hy hxy ⟨hvy, hvy2⟩ hvx
  have e1 : ‖v‖ * ‖v‖ = inner ℝ v v := by rw [real_inner_self_eq_norm_sq]; ring
  have e2 : ‖x‖ * ‖x‖ = inner ℝ x x := by rw [real_inner_self_eq_norm_sq]; ring
  have e3 : ‖y‖ * ‖y‖ = inner ℝ y y := by rw [real_inner_self_eq_norm_sq]; ring
  have e4 : dist x y * dist x y = inner ℝ x x + inner ℝ y y - 2 * inner ℝ x y := by
    rw [← dist_sq_inner]; ring
  have e5 : dist v y * dist v y = inner ℝ v v + inner ℝ y y - 2 * inner ℝ v y := by
    rw [← dist_sq_inner]; ring
  have e6 : dist v x * dist v x = inner ℝ v v + inner ℝ x x - 2 * inner ℝ v x := by
    rw [← dist_sq_inner]; ring
  rw [e1, e2, e3, e4, e5, e6] at k
  rw [inner_cross_cross, real_inner_comm v x]
  unfold FS.delta_x4 at k
  nlinarith [k]

/-- A quadrilateral with acute ears is strictly convex. -/
theorem quad_strict {a b c d : Space} (hb : b ≠ 0) (T1 : 0 ≤ triple a b c)
    (T2 : 0 ≤ triple b c d) (T4 : 0 ≤ triple d a b)
    (g1 : 0 < inner ℝ (cross b a) (cross b d)) (g2 : 0 < inner ℝ (cross b c) (cross b d))
    (g3 : 0 < inner ℝ (cross a b) (cross a c)) (g4 : 0 < inner ℝ (cross c b) (cross c a)) :
    0 < triple a b c := by
  rcases eq_or_lt_of_le T1 with h0 | h
  swap
  · exact h
  exfalso
  have E := tri_expand a b c d
  rw [← h0, zero_smul] at E
  have r1 : triple c a d = -triple c d a := by cr
  have r2 : triple a b d = triple d a b := by cr
  rw [r1, r2] at E
  -- `triple b c d • a + triple d a b • c = triple c d a • b`
  have Ed := congrArg (fun x : Space => inner ℝ x d) E
  have Eb := congrArg (fun x : Space => inner ℝ x b) E
  simp only [inner_zero_left, inner_add_left, real_inner_smul_left] at Ed Eb
  have k1 : triple b c d * inner ℝ (cross b a) (cross b d) +
      triple d a b * inner ℝ (cross b c) (cross b d) = 0 := by
    rw [inner_cross_cross, inner_cross_cross]
    linear_combination (inner ℝ b b) * (-Ed) + (inner ℝ b d) * Eb
  have z2 : triple b c d = 0 := by nlinarith [mul_nonneg T2 g1.le, mul_nonneg T4 g2.le]
  have z4 : triple d a b = 0 := by nlinarith [mul_nonneg T2 g1.le, mul_nonneg T4 g2.le]
  rw [z2, z4, zero_smul, zero_smul, zero_add, neg_smul, add_zero] at E
  have z3 : triple c d a = 0 := by
    rcases smul_eq_zero.1 (neg_eq_zero.1 E.symm) with h | h
    · exact h
    · exact absurd h hb
  -- the planar case
  have pa : cross (cross b a) (cross a c) = 0 := by
    rw [cross_cross_a, ← h0, neg_zero, zero_smul]
  have pc : cross (cross b c) (cross a c) = 0 := by
    rw [cross_cross_c, ← h0, neg_zero, zero_smul]
  have q1 := par_inner pa (cross b d)
  have q2 := par_inner pc (cross b d)
  have s1 : inner ℝ (cross b a) (cross a c) = -inner ℝ (cross a b) (cross a c) := by cr
  have s2 : inner ℝ (cross b c) (cross a c) = inner ℝ (cross c b) (cross c a) := by cr
  rw [s1] at q1
  rw [s2] at q2
  have N0 : 0 ≤ inner ℝ (cross a c) (cross a c) := real_inner_self_nonneg
  have hs3 : inner ℝ (cross b d) (cross a c) = 0 := by
    have u1 : inner ℝ (cross b d) (cross a c) ≤ 0 := by
      by_contra hc
      have := mul_pos g3 (not_le.1 hc)
      nlinarith [mul_nonneg g1.le N0]
    have u2 : 0 ≤ inner ℝ (cross b d) (cross a c) := by
      by_contra hc
      have := mul_pos_of_neg_of_neg (neg_neg_of_pos g4) (not_le.1 hc)
      nlinarith [mul_nonneg g2.le N0]
    linarith
  rw [hs3, mul_zero] at q1
  have N : inner ℝ (cross a c) (cross a c) = 0 := by
    rcases mul_eq_zero.1 q1 with h | h
    · exact absurd h g1.ne'
    · exact h
  have n0 : cross a c = 0 := inner_self_eq_zero.1 N
  rw [n0, inner_zero_right] at g3
  exact lt_irrefl 0 g3

end Kepler.Sample
