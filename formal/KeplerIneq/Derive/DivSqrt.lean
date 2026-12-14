/-
The functions "divided by `√Δ`" (`sol_euler_x_div_sqrtdelta`, `dih_x_div_sqrtdelta_posbranch`,
`gamma3f_x_div_sqrtdelta`) in terms of the transcribed functions of `PrepDefs.lean`.

They are defined with `matan`, which continues `arctan (√x) / √x` to negative `x`, so they make sense
where `Δ ≤ 0` too.  Flyspeck's `matan` and the transcribed one (realfp's) agree for `x ≥ -1`; for
smaller `x` Flyspeck's is a logarithm of a negative number.  The arguments that occur are `≥ -1`
because of two identities:

* `Δ₄² + 4 x₁ Δ = υ(x₁,x₂,x₆) υ(x₁,x₃,x₅)`,
* `Δ + 4 a² = ((y₁+y₂)² - x₆) ((y₁+y₃)² - x₅) ((y₂+y₃)² - x₄)`, where `a` is the denominator of
  Euler's formula for the solid angle.
-/
import KeplerIneq.Derive.Gamma23

namespace Flyspeck.Derive

open Flyspeck

theorem matan_eq' {x : ℝ} (hx : -1 ≤ x) : Flyspeck.matan x = RealFP.matan x := by
  rcases le_or_gt 0 x with h | h
  · exact matan_eq h
  · have hs : 0 ≤ -x := by linarith
    have s1 : Real.sqrt (-x) ≤ 1 := by
      have := Real.sqrt_le_sqrt (show -x ≤ 1 by linarith)
      rwa [Real.sqrt_one] at this
    unfold Flyspeck.matan RealFP.matan
    simp only [gt_iff_lt, if_neg h.ne, if_neg (not_lt.2 h.le)]
    rw [hsqrt_of_nonneg hs, Real.artanh_eq_half_log ⟨by linarith [Real.sqrt_nonneg (-x)], s1⟩]
    ring

theorem neg_one_le_div {n d : ℝ} (hd : 0 ≤ d) (h : 0 ≤ n + d) : -1 ≤ n / d := by
  rcases eq_or_lt_of_le hd with e | e
  · rw [← e]; simp
  · rw [le_div_iff₀ e]; linarith

/-- `dih_x_div_sqrtdelta_posbranch`, where the two triangles at the first edge exist. -/
theorem dih_div_eq' {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1)
    (hu : 0 ≤ FS.ups_x x1 x2 x6 * FS.ups_x x1 x3 x5) :
    Flyspeck.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 =
      FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.dih_x_div_sqrtdelta_posbranch FS.dih_x_div_sqrtdelta_posbranch
  have id := delta4_sq_identity x1 x2 x3 x4 x5 x6
  rw [delta_x_eq, delta_x4_eq, hsqrt_of_nonneg (by linarith),
    matan_eq' (neg_one_le_div (sq_nonneg _) (by linarith))]

theorem euler_identity (y1 y2 y3 x4 x5 x6 : ℝ) :
    FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 +
        4 * (y1 * y2 * y3 + y1 * (y2 * y2 + y3 * y3 - x4) / 2 + y2 * (y1 * y1 + y3 * y3 - x5) / 2 +
          y3 * (y1 * y1 + y2 * y2 - x6) / 2) ^ 2 =
      ((y1 + y2) ^ 2 - x6) * ((y1 + y3) ^ 2 - x5) * ((y2 + y3) ^ 2 - x4) := by
  unfold FS.delta_x; ring

/-- `sol_euler_x_div_sqrtdelta`, where the three faces at the vertex satisfy the triangle
inequality. -/
theorem sol_euler_eq {y1 y2 y3 x4 x5 x6 : ℝ} (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3)
    (t6 : x6 ≤ (y1 + y2) ^ 2) (t5 : x5 ≤ (y1 + y3) ^ 2) (t4 : x4 ≤ (y2 + y3) ^ 2) :
    Flyspeck.sol_euler_x_div_sqrtdelta (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 =
      FS.sol_euler_x_div_sqrtdelta (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := by
  have s1 : hsqrt (y1 * y1) = y1 := by rw [hsqrt_of_nonneg (mul_self_nonneg y1), Real.sqrt_mul_self h1]
  have s2 : hsqrt (y2 * y2) = y2 := by rw [hsqrt_of_nonneg (mul_self_nonneg y2), Real.sqrt_mul_self h2]
  have s3 : hsqrt (y3 * y3) = y3 := by rw [hsqrt_of_nonneg (mul_self_nonneg y3), Real.sqrt_mul_self h3]
  have p : 0 ≤ y1 * y2 * y3 := mul_nonneg (mul_nonneg h1 h2) h3
  have e : y1 * y1 * (y2 * y2) * (y3 * y3) = (y1 * y2 * y3) * (y1 * y2 * y3) := by ring
  have s4 : hsqrt (y1 * y1 * (y2 * y2) * (y3 * y3)) = y1 * y2 * y3 := by
    rw [e, hsqrt_of_nonneg (mul_self_nonneg _), Real.sqrt_mul_self p]
  have r1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self h1
  have r2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self h2
  have r3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self h3
  have r4 : Real.sqrt (y1 * y1 * (y2 * y2) * (y3 * y3)) = y1 * y2 * y3 := by
    rw [e, Real.sqrt_mul_self p]
  have id := euler_identity y1 y2 y3 x4 x5 x6
  have hprod : 0 ≤ ((y1 + y2) ^ 2 - x6) * ((y1 + y3) ^ 2 - x5) * ((y2 + y3) ^ 2 - x4) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 t6) (sub_nonneg.2 t5)) (sub_nonneg.2 t4)
  unfold Flyspeck.sol_euler_x_div_sqrtdelta FS.sol_euler_x_div_sqrtdelta FS.euler_a
  rw [delta_x_eq, s1, s2, s3, s4, r1, r2, r3, r4,
    matan_eq' (neg_one_le_div (by positivity) (by linarith))]

theorem le_sqrt_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a + b) :
    c ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The same with the squares of the edges as the variables. -/
theorem sol_euler_eq_x {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (t6 : x6 ≤ x1 + x2) (t5 : x5 ≤ x1 + x3) (t4 : x4 ≤ x2 + x3) :
    Flyspeck.sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 = FS.sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 := by
  have e := sol_euler_eq (Real.sqrt_nonneg x1) (Real.sqrt_nonneg x2) (Real.sqrt_nonneg x3)
    (le_sqrt_add_sq h1 h2 t6) (le_sqrt_add_sq h1 h3 t5) (le_sqrt_add_sq h2 h3 t4)
  rwa [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2, Real.mul_self_sqrt h3] at e

theorem ups_48 {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) (hb : 4 ≤ b ∧ b ≤ 8) (hc : 4 ≤ c ∧ c ≤ 8) :
    0 ≤ FS.ups_x a b c :=
  ups_box (m := 0) (a1 := 4) (b1 := 8) (a2 := 4) (b2 := 8) (a3 := 4) (b3 := 8) (by vertices3) ha hb hc

theorem ups_x22 {a : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) : 0 ≤ FS.ups_x a 2 2 := by
  unfold FS.ups_x; nlinarith [mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 ha.2)]

/-- `dih_x_div_sqrtdelta_posbranch` for the simplex with three edges `√2` at a vertex. -/
theorem dih_div_222 {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) (hb : 4 ≤ b ∧ b ≤ 8) (hc : 4 ≤ c ∧ c ≤ 8) :
    Flyspeck.dih_x_div_sqrtdelta_posbranch a 2 b 2 c 2 = FS.dih_x_div_sqrtdelta_posbranch a 2 b 2 c 2 :=
  dih_div_eq' (by linarith [ha.1]) (mul_nonneg (ups_x22 ha) (ups_48 ha hb hc))

theorem sol_euler_222 {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) (hb : 4 ≤ b ∧ b ≤ 8) (hc : 4 ≤ c ∧ c ≤ 8) :
    Flyspeck.sol_euler_x_div_sqrtdelta a 2 b 2 c 2 = FS.sol_euler_x_div_sqrtdelta a 2 b 2 c 2 :=
  sol_euler_eq_x (by linarith [ha.1]) (by norm_num) (by linarith [hb.1]) (by linarith [ha.1])
    (by linarith [ha.1, hb.1, hc.2]) (by linarith [hb.1])

/-- `gamma3f_x_div_sqrtdelta`; it does not depend on its first three variables. -/
theorem gamma3f_div_eq (m4 m5 m6 u v w u' v' w' : ℝ) {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) (hb : 4 ≤ b ∧ b ≤ 8)
    (hc : 4 ≤ c ∧ c ≤ 8) :
    Flyspeck.gamma3f_x_div_sqrtdelta m4 m5 m6 u v w a b c = FS.gamma3f_x_div_sqrtdelta m4 m5 m6 u' v' w' a b c := by
  have e1 := sol_euler_222 hb ha hc
  have e2 := sol_euler_222 hc hb ha
  have e3 := sol_euler_222 ha hc hb
  have d1 := dih_div_222 ha hc hb
  have d2 := dih_div_222 hb ha hc
  have d3 := dih_div_222 hc hb ha
  simp only [Flyspeck.gamma3f_x_div_sqrtdelta, mk_456, compose6, scalar6, uni, constant6, two6, rotate4, rotate5,
    rotate6, proj_x4, proj_x5, proj_x6, proj_y4, proj_y5, proj_y6, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [mm1_eq, mm2_eq, hsqrt_of_nonneg (by linarith [ha.1]), hsqrt_of_nonneg (by linarith [hb.1]),
    hsqrt_of_nonneg (by linarith [hc.1])]
  simp only [e1, e2, e3, d1, d2, d3, lfun_eq]
  unfold FS.gamma3f_x_div_sqrtdelta
  ring

/-- Where `y₄ ≥ 2 h0`, the factor `h0cut y₄` of `lfun (y₄/2)` can be replaced by `0`. -/
theorem gamma3f_div_h0cut4_high {y4 : ℝ} (m5 m6 u v w b c : ℝ) (h1 : 0 < y4) (h : 63/25 ≤ y4) :
    FS.gamma3f_x_div_sqrtdelta (h0cut y4) m5 m6 u v w (y4 * y4) b c =
      FS.gamma3f_x_div_sqrtdelta 0 m5 m6 u v w (y4 * y4) b c := by
  unfold FS.gamma3f_x_div_sqrtdelta
  have hl : FS.lfun (Real.sqrt (y4 * y4) * (1/2)) * h0cut y4 = FS.lfun (Real.sqrt (y4 * y4) * (1/2)) * 0 := by
    rw [Real.sqrt_mul_self h1.le]
    by_cases h' : y4 ≤ 63/25
    · have : y4 = 63/25 := le_antisymm h' h
      rw [this]; unfold FS.lfun; norm_num
    · unfold h0cut h0; rw [if_neg (by intro hc; apply h'; linarith)]
  rw [hl]

theorem gamma3f_div_h0cut5_high {y5 : ℝ} (m4 m6 u v w a c : ℝ) (h1 : 0 < y5) (h : 63/25 ≤ y5) :
    FS.gamma3f_x_div_sqrtdelta m4 (h0cut y5) m6 u v w a (y5 * y5) c =
      FS.gamma3f_x_div_sqrtdelta m4 0 m6 u v w a (y5 * y5) c := by
  unfold FS.gamma3f_x_div_sqrtdelta
  have hl : FS.lfun (Real.sqrt (y5 * y5) * (1/2)) * h0cut y5 = FS.lfun (Real.sqrt (y5 * y5) * (1/2)) * 0 := by
    rw [Real.sqrt_mul_self h1.le]
    by_cases h' : y5 ≤ 63/25
    · have : y5 = 63/25 := le_antisymm h' h
      rw [this]; unfold FS.lfun; norm_num
    · unfold h0cut h0; rw [if_neg (by intro hc; apply h'; linarith)]
  rw [hl]

end Flyspeck.Derive
