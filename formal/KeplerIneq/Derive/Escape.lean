/-
Boxes that contain degenerate simplices: lemmas for the escape clauses.

Some records hold on a box where `Δ ≤ 0` at some points, and have a clause that covers those
points.  For the clause `4 x₁ Δ < K Δ₄²` this follows from the identity

    Δ₄² + 4 x₁ Δ = ups (x₁, x₂, x₆) · ups (x₁, x₃, x₅)

and from `ups > 0` for the two triangles at the first edge, which is checked at the vertices of
the box (`ups` is concave in each variable).
-/
import KeplerIneq.Derive.MainEst

namespace Flyspeck.Derive

open Flyspeck

theorem ups_concave1 {a b x1 x2 x6 m : ℝ} (hx : a ≤ x1 ∧ x1 ≤ b)
    (ha : m ≤ FS.ups_x a x2 x6) (hb : m ≤ FS.ups_x b x2 x6) : m ≤ FS.ups_x x1 x2 x6 :=
  concave_min (c := 1) hx (by norm_num) (by unfold FS.ups_x; ring) ha hb (heq := fun e => by
    have : x1 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem ups_concave2 {a b x1 x2 x6 m : ℝ} (hx : a ≤ x2 ∧ x2 ≤ b)
    (ha : m ≤ FS.ups_x x1 a x6) (hb : m ≤ FS.ups_x x1 b x6) : m ≤ FS.ups_x x1 x2 x6 :=
  concave_min (c := 1) hx (by norm_num) (by unfold FS.ups_x; ring) ha hb (heq := fun e => by
    have : x2 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem ups_concave3 {a b x1 x2 x6 m : ℝ} (hx : a ≤ x6 ∧ x6 ≤ b)
    (ha : m ≤ FS.ups_x x1 x2 a) (hb : m ≤ FS.ups_x x1 x2 b) : m ≤ FS.ups_x x1 x2 x6 :=
  concave_min (c := 1) hx (by norm_num) (by unfold FS.ups_x; ring) ha hb (heq := fun e => by
    have : x6 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

/-- `ups ≥ m` on a box, from its values at the eight vertices. -/
theorem ups_box {a1 b1 a2 b2 a3 b3 m : ℝ}
    (hv : ∀ x1 ∈ ({a1, b1} : Set ℝ), ∀ x2 ∈ ({a2, b2} : Set ℝ), ∀ x3 ∈ ({a3, b3} : Set ℝ),
      m ≤ FS.ups_x x1 x2 x3)
    {x1 x2 x3 : ℝ} (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3) :
    m ≤ FS.ups_x x1 x2 x3 := by
  have s : ∀ (a b : ℝ), a ∈ ({a, b} : Set ℝ) ∧ b ∈ ({a, b} : Set ℝ) := fun a b => by simp
  have e3 : ∀ z1 ∈ ({a1, b1} : Set ℝ), ∀ z2 ∈ ({a2, b2} : Set ℝ), m ≤ FS.ups_x z1 z2 x3 :=
    fun z1 m1 z2 m2 => ups_concave3 h3 (hv z1 m1 z2 m2 a3 (s a3 b3).1) (hv z1 m1 z2 m2 b3 (s a3 b3).2)
  have e2 : ∀ z1 ∈ ({a1, b1} : Set ℝ), m ≤ FS.ups_x z1 x2 x3 :=
    fun z1 m1 => ups_concave2 h2 (e3 z1 m1 a2 (s a2 b2).1) (e3 z1 m1 b2 (s a2 b2).2)
  exact ups_concave1 h1 (e2 a1 (s a1 b1).1) (e2 b1 (s a1 b1).2)

/-- The eight vertices of a box, for `ups_box`. -/
syntax "vertices3" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| vertices3) => `(tactic|
      (intro x1 m1 x2 m2 x3 m3
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3
       rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;>
       norm_num [FS.ups_x, sqrt8_mul_self]))

theorem ups_eq (x1 x2 x6 : ℝ) : Flyspeck.ups_x x1 x2 x6 = FS.ups_x x1 x2 x6 := by
  unfold Flyspeck.ups_x FS.ups_x; ring

/-- The square of the circumradius `eta_y` of a triangle that is not degenerate.  (Flyspeck's
square root is odd, so the square of `eta_y` is the absolute value of the quotient.) -/
theorem eta_y_sq {y1 y2 y3 : ℝ} (hu : 0 ≤ FS.ups_x (y1 * y1) (y2 * y2) (y3 * y3)) :
    Flyspeck.eta_y y1 y2 y3 ^ 2 =
      (y1 * y1) * (y2 * y2) * (y3 * y3) / FS.ups_x (y1 * y1) (y2 * y2) (y3 * y3) := by
  unfold Flyspeck.eta_y Flyspeck.eta_x
  rw [ups_eq]
  have h : 0 ≤ (y1 * y1) * (y2 * y2) * (y3 * y3) / FS.ups_x (y1 * y1) (y2 * y2) (y3 * y3) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg y1) (mul_self_nonneg y2)) (mul_self_nonneg y3)) hu
  rw [hsqrt_of_nonneg h, Real.sq_sqrt h]

theorem delta4_sq_identity (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 + 4 * x1 * FS.delta_x x1 x2 x3 x4 x5 x6 =
      FS.ups_x x1 x2 x6 * FS.ups_x x1 x3 x5 := by
  unfold FS.delta_x4 FS.delta_x FS.ups_x; ring

/-- Where `Δ ≤ 0` and the two triangles at the first edge are not degenerate, the clause
`4 x₁ Δ < K Δ₄²` holds. -/
theorem x1delta_escape {x1 x2 x3 x4 x5 x6 K : ℝ} (hx1 : 0 < x1) (hK : 0 < K)
    (hd : FS.delta_x x1 x2 x3 x4 x5 x6 ≤ 0)
    (hu1 : 0 < FS.ups_x x1 x2 x6) (hu2 : 0 < FS.ups_x x1 x3 x5) :
    4 * (x1 * FS.delta_x x1 x2 x3 x4 x5 x6) < K * FS.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 := by
  have id := delta4_sq_identity x1 x2 x3 x4 x5 x6
  have hu := mul_pos hu1 hu2
  have h1 : x1 * FS.delta_x x1 x2 x3 x4 x5 x6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx1.le hd
  have h2 : 0 < FS.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 := by nlinarith
  have h3 : 0 < K * FS.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 := mul_pos hK h2
  linarith

end Flyspeck.Derive
