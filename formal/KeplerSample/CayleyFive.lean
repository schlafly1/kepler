/-
Sample port: the Cayley-Menger polynomial of five points (`cayleyR`), for the terminal
quadrilateral `scs_4T3` (`local/terminal.hl`, `quad_cross_diag2_x_bound`; `LEMMA50` of
`collect_geom.hl`).

* `cayleyR_five`: `cayleyR` of the ten squared distances of the origin and four points of space
  is zero.  It is `-16` times the Gram determinant of the four points (`cayleyR_gram`), which
  is zero in dimension three (`gram4_zero`).
* `cayleyR_quadratic`: `cayleyR` is a quadratic polynomial in its last variable, with the
  coefficients `ups_x`, `cayleytr` at `0` and `cayleyR` at `0` (`LEMMA50`).
* `quadratic_root_lt`: a root of a quadratic polynomial is less than `e`, if the leading
  coefficient, the derivative at `e` and the value at `e` are positive
  (`quadratic_root_upper_bound`).
* `cayleyR_root_lt`: the three together.  A distance between two of five points is bounded
  from the other nine, with no reference to the function `enclosed` of Flyspeck: the bound
  holds for each root, so there is no need to know which root the distance is.
-/
import KeplerSample.QuadTerminal3

namespace Kepler.Sample
open Set Function Real

/-- The determinant of the symmetric matrix with the diagonal `A B C D` and the entries
`p q r` (first row), `s t` (second row), `u`. -/
def gram4 (A B C D p q r s t u : ℝ) : ℝ :=
  A * B * C * D - A * B * u * u - A * s * s * D + A * s * u * t + A * t * s * u - A * t * C * t -
    p * p * C * D + p * p * u * u + p * s * q * D - p * s * u * r - p * t * q * u + p * t * C * r +
    q * p * s * D - q * p * u * t - q * B * q * D + q * B * u * r + q * t * q * t - q * t * s * r -
    r * p * s * u + r * p * C * t + r * B * q * u - r * B * C * r - r * s * q * t + r * s * s * r

theorem cayleyR_gram (A B C D p q r s t u : ℝ) :
    Flyspeck.cayleyR A B C D (A + B - 2 * p) (A + C - 2 * q) (A + D - 2 * r) (B + C - 2 * s)
      (B + D - 2 * t) (C + D - 2 * u) = -16 * gram4 A B C D p q r s t u := by
  unfold Flyspeck.cayleyR gram4
  ring

/-- The Gram determinant of four points of space is zero. -/
theorem gram4_zero (a b c d : Space) :
    gram4 (inner ℝ a a) (inner ℝ b b) (inner ℝ c c) (inner ℝ d d) (inner ℝ a b) (inner ℝ a c)
      (inner ℝ a d) (inner ℝ b c) (inner ℝ b d) (inner ℝ c d) = 0 := by
  unfold gram4
  simp only [inner_coord]
  ring

/-- The Cayley-Menger polynomial of the origin and four points of space is zero. -/
theorem cayleyR_five (a b c d : Space) :
    Flyspeck.cayleyR (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (‖d‖ ^ 2) (dist a b ^ 2) (dist a c ^ 2)
      (dist a d ^ 2) (dist b c ^ 2) (dist b d ^ 2) (dist c d ^ 2) = 0 := by
  have e : ∀ v w : Space, dist v w ^ 2 = inner ℝ v v + inner ℝ w w - 2 * inner ℝ v w := by
    intro v w
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [e a b, e a c, e a d, e b c, e b d, e c d, ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b, ← real_inner_self_eq_norm_sq c,
    ← real_inner_self_eq_norm_sq d, cayleyR_gram, gram4_zero, mul_zero]

/-- `LEMMA50`: `cayleyR` is a quadratic polynomial in its last variable. -/
theorem cayleyR_quadratic (x12 x13 x14 x15 x23 x24 x25 x34 x35 x : ℝ) :
    Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 x =
      Flyspeck.ups_x x12 x13 x23 * x ^ 2 +
        Flyspeck.cayleytr x12 x13 x14 x15 x23 x24 x25 x34 x35 0 * x +
        Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 0 := by
  unfold Flyspeck.cayleyR Flyspeck.cayleytr Flyspeck.ups_x
  ring

/-- `quadratic_root_upper_bound`. -/
theorem quadratic_root_lt {a b c e x : ℝ} (ha : 0 < a) (hd : 0 < 2 * a * e + b)
    (he : 0 < a * e ^ 2 + b * e + c) (hx : a * x ^ 2 + b * x + c = 0) : x < e := by
  by_contra h
  rw [not_lt] at h
  have h1 : 0 ≤ a * (x - e) ^ 2 := by positivity
  have h2 : 0 ≤ (2 * a * e + b) * (x - e) := mul_nonneg hd.le (by linarith)
  nlinarith

set_option linter.constructorNameAsVariable false in
/-- `quad_cross_diag2_x_bound`, for each root: the bound of the tenth squared distance of five
points by `e`. -/
theorem cayleyR_root_lt {x12 x13 x14 x15 x23 x24 x25 x34 x35 e x : ℝ}
    (hx : Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 x = 0)
    (ha : 0 < Flyspeck.ups_x x12 x13 x23)
    (hd : 0 < 2 * Flyspeck.ups_x x12 x13 x23 * e +
      Flyspeck.cayleytr x12 x13 x14 x15 x23 x24 x25 x34 x35 0)
    (he : 0 < Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 e) : x < e := by
  have h1 := cayleyR_quadratic x12 x13 x14 x15 x23 x24 x25 x34 x35 x
  have h2 := cayleyR_quadratic x12 x13 x14 x15 x23 x24 x25 x34 x35 e
  generalize Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 x = Rx at hx h1
  generalize Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 e = Re at he h2
  generalize Flyspeck.cayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 0 = c at h1 h2
  generalize Flyspeck.cayleytr x12 x13 x14 x15 x23 x24 x25 x34 x35 0 = b at hd h1 h2
  generalize Flyspeck.ups_x x12 x13 x23 = a at ha hd h1 h2
  exact quadratic_root_lt ha hd (by linarith) (by linarith)

end Kepler.Sample
