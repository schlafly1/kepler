/-
The Flyspeck functions of `Functions.lean` in terms of the transcribed functions of
`PrepDefs.lean` (namespace `FS`), with which the prepared inequalities are stated.

The transcribed dihedral angle is `π/2 + arctan (-Δ₄ / √(4 x₁ Δ))`; Flyspeck's is
`π/2 + atn2 (√(4 x₁ Δ), -Δ₄)`.  They agree where `x₁ > 0` and `Δ > 0` (`dih_x_eq`).  That `Δ > 0`
on a box is proved from its values at the 64 vertices: `Δ` is concave in each variable
(`delta_concave₁` and so on).
-/
import KeplerIneq.Derive.Tactics

namespace Flyspeck.Derive

open Flyspeck

/-! ### The polynomial `Δ` -/

theorem delta_x_eq (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_x x1 x2 x3 x4 x5 x6 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_x FS.delta_x; ring

theorem delta_x4_eq (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_x4 x1 x2 x3 x4 x5 x6 = FS.delta_x4 x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_x4 FS.delta_x4; ring

theorem delta_rot2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.delta_x x2 x3 x1 x5 x6 x4 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
  unfold FS.delta_x; ring

theorem delta_rot3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.delta_x x3 x1 x2 x6 x4 x5 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
  unfold FS.delta_x; ring

theorem delta_swap2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.delta_x x2 x1 x3 x5 x4 x6 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
  unfold FS.delta_x; ring

/-- A function `f` with `f x (b - a) = (b - x) f a + (x - a) f b + c (x - a) (b - x) (b - a)`,
`c ≥ 0` (a concave quadratic) is at least `m` on `[a, b]` if it is at the endpoints. -/
theorem concave_min {a b x m fa fb fx c : ℝ} (hx : a ≤ x ∧ x ≤ b) (hc : 0 ≤ c)
    (key : fx * (b - a) = (b - x) * fa + (x - a) * fb + c * (x - a) * (b - x) * (b - a))
    (ha : m ≤ fa) (hb : m ≤ fb) (hab : fx = fa → a = b → True := fun _ _ => trivial)
    (heq : a = b → fx = fa) : m ≤ fx := by
  rcases eq_or_lt_of_le (le_trans hx.1 hx.2) with h | h
  · rw [heq h]; exact ha
  · have h1 : 0 ≤ x - a := by linarith [hx.1]
    have h2 : 0 ≤ b - x := by linarith [hx.2]
    have h3 : 0 < b - a := by linarith
    have h4 : 0 ≤ c * (x - a) * (b - x) * (b - a) := by positivity
    have h5 : m * (b - a) ≤ fx * (b - a) := by
      rw [key]; nlinarith [mul_le_mul_of_nonneg_left ha h2, mul_le_mul_of_nonneg_left hb h1]
    exact le_of_mul_le_mul_right h5 h3

theorem delta_concave1 {a b x1 x2 x3 x4 x5 x6 m : ℝ} (hx : a ≤ x1 ∧ x1 ≤ b) (h : 0 ≤ x4)
    (ha : m ≤ FS.delta_x a x2 x3 x4 x5 x6) (hb : m ≤ FS.delta_x b x2 x3 x4 x5 x6) :
    m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
  concave_min hx h (by unfold FS.delta_x; ring) ha hb (heq := fun e => by
    have : x1 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem delta_concave2 {a b x1 x2 x3 x4 x5 x6 m : ℝ} (hx : a ≤ x2 ∧ x2 ≤ b) (h : 0 ≤ x5)
    (ha : m ≤ FS.delta_x x1 a x3 x4 x5 x6) (hb : m ≤ FS.delta_x x1 b x3 x4 x5 x6) :
    m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
  concave_min hx h (by unfold FS.delta_x; ring) ha hb (heq := fun e => by
    have : x2 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem delta_concave3 {a b x1 x2 x3 x4 x5 x6 m : ℝ} (hx : a ≤ x3 ∧ x3 ≤ b) (h : 0 ≤ x6)
    (ha : m ≤ FS.delta_x x1 x2 a x4 x5 x6) (hb : m ≤ FS.delta_x x1 x2 b x4 x5 x6) :
    m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
  concave_min hx h (by unfold FS.delta_x; ring) ha hb (heq := fun e => by
    have : x3 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem delta_concave4 {a b x1 x2 x3 x4 x5 x6 m : ℝ} (hx : a ≤ x4 ∧ x4 ≤ b) (h : 0 ≤ x1)
    (ha : m ≤ FS.delta_x x1 x2 x3 a x5 x6) (hb : m ≤ FS.delta_x x1 x2 x3 b x5 x6) :
    m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
  concave_min hx h (by unfold FS.delta_x; ring) ha hb (heq := fun e => by
    have : x4 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem delta_concave5 {a b x1 x2 x3 x4 x5 x6 m : ℝ} (hx : a ≤ x5 ∧ x5 ≤ b) (h : 0 ≤ x2)
    (ha : m ≤ FS.delta_x x1 x2 x3 x4 a x6) (hb : m ≤ FS.delta_x x1 x2 x3 x4 b x6) :
    m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
  concave_min hx h (by unfold FS.delta_x; ring) ha hb (heq := fun e => by
    have : x5 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

theorem delta_concave6 {a b x1 x2 x3 x4 x5 x6 m : ℝ} (hx : a ≤ x6 ∧ x6 ≤ b) (h : 0 ≤ x3)
    (ha : m ≤ FS.delta_x x1 x2 x3 x4 x5 a) (hb : m ≤ FS.delta_x x1 x2 x3 x4 x5 b) :
    m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
  concave_min hx h (by unfold FS.delta_x; ring) ha hb (heq := fun e => by
    have : x6 = a := le_antisymm (e ▸ hx.2) hx.1
    rw [this])

/-- `Δ ≥ m` on a box, from its values at the vertices. -/
theorem delta_box {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 m : ℝ}
    (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3) (p4 : 0 ≤ a4) (p5 : 0 ≤ a5) (p6 : 0 ≤ a6)
    (hv : ∀ x1 ∈ ({a1, b1} : Set ℝ), ∀ x2 ∈ ({a2, b2} : Set ℝ), ∀ x3 ∈ ({a3, b3} : Set ℝ),
      ∀ x4 ∈ ({a4, b4} : Set ℝ), ∀ x5 ∈ ({a5, b5} : Set ℝ), ∀ x6 ∈ ({a6, b6} : Set ℝ),
      m ≤ FS.delta_x x1 x2 x3 x4 x5 x6)
    {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2)
    (h3 : a3 ≤ x3 ∧ x3 ≤ b3) (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5)
    (h6 : a6 ≤ x6 ∧ x6 ≤ b6) : m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 := by
  have q1 : 0 ≤ b1 := le_trans p1 (le_trans h1.1 h1.2)
  have q2 : 0 ≤ b2 := le_trans p2 (le_trans h2.1 h2.2)
  have q3 : 0 ≤ b3 := le_trans p3 (le_trans h3.1 h3.2)
  have q4 : 0 ≤ b4 := le_trans p4 (le_trans h4.1 h4.2)
  have q5 : 0 ≤ b5 := le_trans p5 (le_trans h5.1 h5.2)
  have q6 : 0 ≤ b6 := le_trans p6 (le_trans h6.1 h6.2)
  have n : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ z ∈ ({a, b} : Set ℝ), 0 ≤ z := by
    intro a b ha hb z hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have s : ∀ (a b : ℝ), a ∈ ({a, b} : Set ℝ) ∧ b ∈ ({a, b} : Set ℝ) := fun a b => by simp
  -- eliminate the variables one after the other
  have e6 : ∀ x1 ∈ ({a1, b1} : Set ℝ), ∀ x2 ∈ ({a2, b2} : Set ℝ), ∀ x3 ∈ ({a3, b3} : Set ℝ),
      ∀ x4 ∈ ({a4, b4} : Set ℝ), ∀ x5 ∈ ({a5, b5} : Set ℝ), m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
    fun x1 m1 x2 m2 x3 m3 x4 m4 x5 m5 => delta_concave6 h6 (n p3 q3 x3 m3)
      (hv x1 m1 x2 m2 x3 m3 x4 m4 x5 m5 a6 (s a6 b6).1) (hv x1 m1 x2 m2 x3 m3 x4 m4 x5 m5 b6 (s a6 b6).2)
  have e5 : ∀ x1 ∈ ({a1, b1} : Set ℝ), ∀ x2 ∈ ({a2, b2} : Set ℝ), ∀ x3 ∈ ({a3, b3} : Set ℝ),
      ∀ x4 ∈ ({a4, b4} : Set ℝ), m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
    fun x1 m1 x2 m2 x3 m3 x4 m4 => delta_concave5 h5 (n p2 q2 x2 m2)
      (e6 x1 m1 x2 m2 x3 m3 x4 m4 a5 (s a5 b5).1) (e6 x1 m1 x2 m2 x3 m3 x4 m4 b5 (s a5 b5).2)
  have e4 : ∀ x1 ∈ ({a1, b1} : Set ℝ), ∀ x2 ∈ ({a2, b2} : Set ℝ), ∀ x3 ∈ ({a3, b3} : Set ℝ),
      m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
    fun x1 m1 x2 m2 x3 m3 => delta_concave4 h4 (n p1 q1 x1 m1)
      (e5 x1 m1 x2 m2 x3 m3 a4 (s a4 b4).1) (e5 x1 m1 x2 m2 x3 m3 b4 (s a4 b4).2)
  have e3 : ∀ x1 ∈ ({a1, b1} : Set ℝ), ∀ x2 ∈ ({a2, b2} : Set ℝ), m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
    fun x1 m1 x2 m2 => delta_concave3 h3 (le_trans p6 h6.1)
      (e4 x1 m1 x2 m2 a3 (s a3 b3).1) (e4 x1 m1 x2 m2 b3 (s a3 b3).2)
  have e2 : ∀ x1 ∈ ({a1, b1} : Set ℝ), m ≤ FS.delta_x x1 x2 x3 x4 x5 x6 :=
    fun x1 m1 => delta_concave2 h2 (le_trans p5 h5.1) (e3 x1 m1 a2 (s a2 b2).1) (e3 x1 m1 b2 (s a2 b2).2)
  exact delta_concave1 h1 (le_trans p4 h4.1) (e2 a1 (s a1 b1).1) (e2 b1 (s a1 b1).2)

/-! ### The dihedral angle -/

theorem atn2_eq_arctan {s t : ℝ} (hs : 0 < s) : atn2 (s, t) = Real.arctan (t / s) := by
  unfold atn2
  simp only
  by_cases h1 : |t| < s
  · rw [if_pos h1]
  · rw [if_neg h1]
    have hts : s ≤ |t| := not_lt.1 h1
    by_cases h2 : 0 < t
    · rw [if_pos h2, ← Real.arctan_inv_of_pos (div_pos hs h2), inv_div]
    · rw [if_neg h2]
      have h3 : t < 0 := by
        rcases lt_or_eq_of_le (not_lt.1 h2) with h | h
        · exact h
        · rw [h] at hts; simp at hts; linarith
      rw [if_pos h3]
      have := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hs h3)
      rw [inv_div] at this
      rw [this]

theorem hsqrt_of_nonneg {x : ℝ} (h : 0 ≤ x) : hsqrt x = Real.sqrt x := by
  unfold hsqrt; rw [if_pos h]

/-- Flyspeck's dihedral angle is the transcribed one where the simplex is not degenerate. -/
theorem dih_x_eq {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (hd : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) :
    Flyspeck.dih_x x1 x2 x3 x4 x5 x6 = FS.dih_x x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.dih_x FS.dih_x
  rw [delta_x_eq, delta_x4_eq]
  have hp : 0 < 4 * x1 * FS.delta_x x1 x2 x3 x4 x5 x6 := by positivity
  rw [hsqrt_of_nonneg hp.le, atn2_eq_arctan (Real.sqrt_pos.2 hp)]

theorem dih_y_eq {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 =
      FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold Flyspeck.dih_y
  exact dih_x_eq (by positivity) hd

/-- The dihedral angle does not change when the two other vertices are exchanged. -/
theorem dih_x_swap (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.dih_x x1 x3 x2 x4 x6 x5 = FS.dih_x x1 x2 x3 x4 x5 x6 := by
  unfold FS.dih_x
  have e1 : FS.delta_x4 x1 x3 x2 x4 x6 x5 = FS.delta_x4 x1 x2 x3 x4 x5 x6 := by
    unfold FS.delta_x4; ring
  have e2 : FS.delta_x x1 x3 x2 x4 x6 x5 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
    unfold FS.delta_x; ring
  rw [e1, e2]

/-! ### Constants -/

/-- The 64 vertices of a box, for `delta_box`. -/
syntax "vertices" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| vertices) => `(tactic|
      (intro x1 m1 x2 m2 x3 m3 x4 m4 x5 m5 x6 m6
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3 m4 m5 m6
       rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;>
       rcases m4 with rfl | rfl <;> rcases m5 with rfl | rfl <;> rcases m6 with rfl | rfl <;>
       norm_num [FS.delta_x, sqrt8_mul_self]))

theorem dih_222 : FS.dih_x 4 4 4 4 4 4 = Real.arccos (1/3) := by
  unfold FS.dih_x FS.delta_x4 FS.delta_x
  have h1 : (4 * 4 * (-4 + 4 + 4 - 4 + 4 + 4) + 4 * 4 * (4 - 4 + 4 + 4 - 4 + 4) + 4 * 4 * (4 + 4 - 4 + 4 + 4 - 4) - 4 * 4 * 4 - 4 * 4 * 4 - 4 * 4 * 4 - 4 * 4 * 4 : ℝ) = 128 := by norm_num
  have h2 : (-4 * 4 - 4 * 4 + 4 * 4 + 4 * 4 - 4 * 4 + 4 * (-4 + 4 + 4 - 4 + 4 + 4) : ℝ) = 16 := by norm_num
  rw [h1, h2, Real.arccos, Real.arcsin_eq_arctan (by constructor <;> norm_num)]
  have e : (4 * 4 * 128 : ℝ) = 2304 * (1 - (1/3)^2) := by norm_num
  have s : Real.sqrt (2304 : ℝ) = 48 := by norm_num
  rw [e, Real.sqrt_mul (by norm_num), s]
  have hpos : 0 < Real.sqrt (1 - (1/3 : ℝ)^2) := Real.sqrt_pos.2 (by norm_num)
  have : (-16 : ℝ) / (48 * Real.sqrt (1 - (1/3)^2)) = -((1/3) / Real.sqrt (1 - (1/3)^2)) := by
    field_simp; norm_num
  rw [this, Real.arctan_neg]; ring

theorem const1_eq : Flyspeck.const1 = FS.const1 := by
  unfold Flyspeck.const1 FS.const1 FS.sol0 Flyspeck.sol_y
  have hd : 0 < FS.delta_x ((2:ℝ)*2) (2*2) (2*2) (2*2) (2*2) (2*2) := by
    unfold FS.delta_x; norm_num
  have e : Flyspeck.dih_y 2 2 2 2 2 2 = Real.arccos (1/3) := by
    rw [dih_y_eq (by norm_num) hd]
    have : ((2:ℝ)*2) = 4 := by norm_num
    rw [this]; exact dih_222
  rw [e]; ring

end Flyspeck.Derive
