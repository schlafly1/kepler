/-
Functions of the main estimate (`flat_term2`, `mud`, `mudLs`, `eulerA_x`) in terms of the
transcribed functions of `PrepDefs.lean`.

Flyspeck defines several of these without variables, by composition of functions of six variables
(`compose6`, `mul6`, `uni`); the lemmas below evaluate them.  Where Flyspeck's square root is
applied to a quantity that can be negative, the lemma has the hypothesis that it is not.
-/
import KeplerIneq.Derive.Gamma

namespace Flyspeck.Derive

open Flyspeck

/-! ### Constants -/

theorem sol0_eq : Flyspeck.sol0 = FS.sol0 := rfl

theorem fs_sol0 : FS.sol0 = Real.pi * FS.const1 := by
  unfold FS.const1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem sol0_pi : Flyspeck.sol0 = Real.pi * FS.const1 := sol0_eq.trans fs_sol0

/-! ### Polynomials and `eulerA_x` -/

theorem delta_126_eq (a b c x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_126_x a b c x1 x2 x3 x4 x5 x6 = FS.delta_126_x a b c x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_126_x FS.delta_126_x; exact delta_x_eq _ _ _ _ _ _

theorem delta_135_eq (a b c x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_135_x a b c x1 x2 x3 x4 x5 x6 = FS.delta_135_x a b c x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_135_x FS.delta_135_x; exact delta_x_eq _ _ _ _ _ _

theorem delta_234_eq (a b c x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_234_x a b c x1 x2 x3 x4 x5 x6 = FS.delta_234_x a b c x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_234_x FS.delta_234_x; exact delta_x_eq _ _ _ _ _ _

theorem eulerA_eq {x1 x2 x3 : ℝ} (x4 x5 x6 : ℝ) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    Flyspeck.eulerA_x x1 x2 x3 x4 x5 x6 = FS.eulerA_x x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.eulerA_x FS.eulerA_x
  rw [hsqrt_of_nonneg h1, hsqrt_of_nonneg h2, hsqrt_of_nonneg h3]

/-! ### `flat_term2` -/

theorem flat_term_eq (y : ℝ) : Flyspeck.flat_term y = FS.flat_term y := by
  unfold Flyspeck.flat_term FS.flat_term h0
  rw [sol0_eq]; ring

theorem edge2_eq (d a b c p q : ℝ)
    (hdisc : 0 ≤ FS.e2b d a b c p q ^ 2 - 4 * FS.e2a d a b c p q * FS.e2c d a b c p q) :
    Flyspeck.edge2_flatD_x1 d a b c p q = FS.edge2_flatD_x1 d a b c p q := by
  have e : Flyspeck.edge2_flatD_x1 d a b c p q =
      (-(FS.e2b d a b c p q) + hsqrt (FS.e2b d a b c p q ^ 2 - 4 * FS.e2a d a b c p q * FS.e2c d a b c p q)) /
        (2 * FS.e2a d a b c p q) := by
    unfold Flyspeck.edge2_flatD_x1 quadratic_root_plus abc_of_quadratic FS.e2a FS.e2b FS.e2c
    simp only [delta_x_eq]
  rw [e, hsqrt_of_nonneg hdisc]
  rfl

theorem flat_term2_234_eq {d p5 p6 : ℝ} (x1 : ℝ) {x2 x3 x4 : ℝ} (x5 x6 : ℝ)
    (hdisc : 0 ≤ FS.e2b d x2 x3 x4 p5 p6 ^ 2 - 4 * FS.e2a d x2 x3 x4 p5 p6 * FS.e2c d x2 x3 x4 p5 p6)
    (hval : 0 ≤ FS.edge2_flatD_x1 d x2 x3 x4 p5 p6) :
    Flyspeck.flat_term2_234_x d p5 p6 x1 x2 x3 x4 x5 x6 = FS.flat_term2_234_x d p5 p6 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.flat_term2_234_x d p5 p6 x1 x2 x3 x4 x5 x6 =
      Flyspeck.flat_term (hsqrt (Flyspeck.edge2_flatD_x1 d x2 x3 x4 p5 p6)) := rfl
  rw [e, edge2_eq _ _ _ _ _ _ hdisc, hsqrt_of_nonneg hval, flat_term_eq]
  rfl

theorem flat_term2_126_eq {d p4 p5 : ℝ} {x1 x2 : ℝ} (x3 x4 x5 : ℝ) {x6 : ℝ}
    (hdisc : 0 ≤ FS.e2b d x1 x2 x6 p4 p5 ^ 2 - 4 * FS.e2a d x1 x2 x6 p4 p5 * FS.e2c d x1 x2 x6 p4 p5)
    (hval : 0 ≤ FS.edge2_flatD_x1 d x1 x2 x6 p4 p5) :
    Flyspeck.flat_term2_126_x d p4 p5 x1 x2 x3 x4 x5 x6 = FS.flat_term2_126_x d p4 p5 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.flat_term2_126_x d p4 p5 x1 x2 x3 x4 x5 x6 =
      Flyspeck.flat_term (hsqrt (Flyspeck.edge2_flatD_x1 d x1 x2 x6 p4 p5)) := rfl
  rw [e, edge2_eq _ _ _ _ _ _ hdisc, hsqrt_of_nonneg hval, flat_term_eq]
  rfl

theorem flat_term2_135_eq {d p4 p6 : ℝ} {x1 : ℝ} (x2 : ℝ) {x3 : ℝ} (x4 : ℝ) {x5 : ℝ} (x6 : ℝ)
    (hdisc : 0 ≤ FS.e2b d x1 x3 x5 p4 p6 ^ 2 - 4 * FS.e2a d x1 x3 x5 p4 p6 * FS.e2c d x1 x3 x5 p4 p6)
    (hval : 0 ≤ FS.edge2_flatD_x1 d x1 x3 x5 p4 p6) :
    Flyspeck.flat_term2_135_x d p4 p6 x1 x2 x3 x4 x5 x6 = FS.flat_term2_135_x d p4 p6 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.flat_term2_135_x d p4 p6 x1 x2 x3 x4 x5 x6 =
      Flyspeck.flat_term (hsqrt (Flyspeck.edge2_flatD_x1 d x1 x3 x5 p4 p6)) := rfl
  rw [e, edge2_eq _ _ _ _ _ _ hdisc, hsqrt_of_nonneg hval, flat_term_eq]
  rfl

/-- The two conditions of the `flat_term2` lemmas for `d = 0` and the other two edges of squared
length `4`, on the box of the family `7550003505`. -/
theorem flat0_ok {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 3969/625) (hb : 4 ≤ b ∧ b ≤ 3969/625)
    (hc : 90601/10000 ≤ c ∧ c ≤ 613089/40000) :
    0 ≤ FS.e2b 0 a b c 4 4 ^ 2 - 4 * FS.e2a 0 a b c 4 4 * FS.e2c 0 a b c 4 4 ∧
      0 ≤ FS.edge2_flatD_x1 0 a b c 4 4 := by
  have hups : 0 ≤ FS.ups_x a b c := by
    unfold FS.ups_x
    nlinarith [mul_nonneg (sub_nonneg.2 hc.1) (by linarith [ha.1, hb.1, hc.2] : (0:ℝ) ≤ 2 * a + 2 * b - c - 67/100),
      mul_nonneg (by linarith [ha.1, ha.2, hb.1, hb.2] : (0:ℝ) ≤ 3969/625 - 4 - (a - b))
        (by linarith [ha.1, ha.2, hb.1, hb.2] : (0:ℝ) ≤ 3969/625 - 4 + (a - b))]
  have hups2 : 0 ≤ FS.ups_x c 4 4 := by
    unfold FS.ups_x
    nlinarith [mul_nonneg (by linarith [hc.1] : (0:ℝ) ≤ c) (by linarith [hc.2] : (0:ℝ) ≤ 16 - c)]
  have hd : FS.e2b 0 a b c 4 4 ^ 2 - 4 * FS.e2a 0 a b c 4 4 * FS.e2c 0 a b c 4 4 =
      FS.ups_x a b c * FS.ups_x c 4 4 - 4 * c * 0 := by
    unfold FS.e2b FS.e2a FS.e2c FS.ups_x FS.delta_x; ring
  constructor
  · rw [hd]; nlinarith [mul_nonneg hups hups2]
  · rw [FS.edge2_flatD_x1_eq]
    apply div_nonneg
    · apply add_nonneg
      · nlinarith [mul_nonneg (by linarith [hc.1] : (0:ℝ) ≤ c) (by linarith [ha.1, hb.1, hc.2] : (0:ℝ) ≤ a + b - c + 4 + 4)]
      · exact Real.sqrt_nonneg _
    · linarith [hc.1]

/-- The same for `d = 20`, with the third edge at most `3.237`. -/
theorem flat20_ok {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 3969/625) (hb : 4 ≤ b ∧ b ≤ 3969/625)
    (hc : 90601/10000 ≤ c ∧ c ≤ 10478169/1000000) :
    0 ≤ FS.e2b 20 a b c 4 4 ^ 2 - 4 * FS.e2a 20 a b c 4 4 * FS.e2c 20 a b c 4 4 ∧
      0 ≤ FS.edge2_flatD_x1 20 a b c 4 4 := by
  have hups : 40 ≤ FS.ups_x a b c := by
    unfold FS.ups_x
    nlinarith [mul_nonneg (sub_nonneg.2 hc.1) (by linarith [ha.1, hb.1, hc.2] : (0:ℝ) ≤ 2 * a + 2 * b - c - 67/100),
      mul_nonneg (by linarith [ha.1, ha.2, hb.1, hb.2] : (0:ℝ) ≤ 3969/625 - 4 - (a - b))
        (by linarith [ha.1, ha.2, hb.1, hb.2] : (0:ℝ) ≤ 3969/625 - 4 + (a - b))]
  have hups2 : 50 ≤ FS.ups_x c 4 4 := by
    unfold FS.ups_x
    nlinarith [mul_nonneg (sub_nonneg.2 hc.1) (sub_nonneg.2 hc.2)]
  have hd : FS.e2b 20 a b c 4 4 ^ 2 - 4 * FS.e2a 20 a b c 4 4 * FS.e2c 20 a b c 4 4 =
      FS.ups_x a b c * FS.ups_x c 4 4 - 4 * c * 20 := by
    unfold FS.e2b FS.e2a FS.e2c FS.ups_x FS.delta_x; ring
  constructor
  · rw [hd]; nlinarith [mul_nonneg (sub_nonneg.2 hups) (sub_nonneg.2 hups2), hc.2]
  · rw [FS.edge2_flatD_x1_eq]
    apply div_nonneg
    · apply add_nonneg
      · nlinarith [mul_nonneg (by linarith [hc.1] : (0:ℝ) ≤ c) (by linarith [ha.1, hb.1, hc.2] : (0:ℝ) ≤ a + b - c + 4 + 4)]
      · exact Real.sqrt_nonneg _
    · linarith [hc.1]

/-! ### `mud` -/

theorem mud_126_eq {y3 y4 y5 x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2)
    (hq : 0 ≤ FS.delta_126_x (y3 * y3) (y4 * y4) (y5 * y5) x1 x2 x3 x4 x5 x6) :
    Flyspeck.mud_126_x_v1 y3 y4 y5 x1 x2 x3 x4 x5 x6 = FS.mud_126_x_v1 y3 y4 y5 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.mud_126_x_v1 y3 y4 y5 x1 x2 x3 x4 x5 x6 =
      Flyspeck.mu_y y3 (hsqrt x1) (hsqrt x2) *
        hsqrt (Flyspeck.delta_126_x (y3 * y3) (y4 * y4) (y5 * y5) x1 x2 x3 x4 x5 x6) := rfl
  rw [e, delta_126_eq, hsqrt_of_nonneg h1, hsqrt_of_nonneg h2, hsqrt_of_nonneg hq]
  unfold Flyspeck.mu_y FS.mud_126_x_v1 FS.mu_y; ring

theorem mud_135_eq {y2 y4 y6 x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h3 : 0 ≤ x3)
    (hq : 0 ≤ FS.delta_135_x (y2 * y2) (y4 * y4) (y6 * y6) x1 x2 x3 x4 x5 x6) :
    Flyspeck.mud_135_x_v1 y2 y4 y6 x1 x2 x3 x4 x5 x6 = FS.mud_135_x_v1 y2 y4 y6 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.mud_135_x_v1 y2 y4 y6 x1 x2 x3 x4 x5 x6 =
      Flyspeck.mu_y y2 (hsqrt x1) (hsqrt x3) *
        hsqrt (Flyspeck.delta_135_x (y2 * y2) (y4 * y4) (y6 * y6) x1 x2 x3 x4 x5 x6) := rfl
  rw [e, delta_135_eq, hsqrt_of_nonneg h1, hsqrt_of_nonneg h3, hsqrt_of_nonneg hq]
  unfold Flyspeck.mu_y FS.mud_135_x_v1 FS.mu_y; ring

theorem mud_234_eq {y1 y5 y6 x1 x2 x3 x4 x5 x6 : ℝ} (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hq : 0 ≤ FS.delta_234_x (y1 * y1) (y5 * y5) (y6 * y6) x1 x2 x3 x4 x5 x6) :
    Flyspeck.mud_234_x_v1 y1 y5 y6 x1 x2 x3 x4 x5 x6 = FS.mud_234_x_v1 y1 y5 y6 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.mud_234_x_v1 y1 y5 y6 x1 x2 x3 x4 x5 x6 =
      Flyspeck.mu_y y1 (hsqrt x2) (hsqrt x3) *
        hsqrt (Flyspeck.delta_234_x (y1 * y1) (y5 * y5) (y6 * y6) x1 x2 x3 x4 x5 x6) := rfl
  rw [e, delta_234_eq, hsqrt_of_nonneg h2, hsqrt_of_nonneg h3, hsqrt_of_nonneg hq]
  unfold Flyspeck.mu_y FS.mud_234_x_v1 FS.mu_y; ring

/-! ### `mudLs` -/

theorem mudLs_126_eq {d1 d2 y3 y4 y5 x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    Flyspeck.mudLs_126_x d1 d2 y3 y4 y5 x1 x2 x3 x4 x5 x6 = FS.mudLs_126_x d1 d2 y3 y4 y5 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.mudLs_126_x d1 d2 y3 y4 y5 x1 x2 x3 x4 x5 x6 =
      (3/250 + 7/100 * (63/25 - hsqrt (y3 * y3)) + 1/100 * (63/25 * 2 - hsqrt x1 - hsqrt x2)) *
        (1 / (d1 + d2) * (Flyspeck.delta_126_x (y3 * y3) (y4 * y4) (y5 * y5) x1 x2 x3 x4 x5 x6 - d1 * d1) + d1) := rfl
  rw [e, delta_126_eq, hsqrt_of_nonneg (mul_self_nonneg y3), hsqrt_of_nonneg h1, hsqrt_of_nonneg h2]
  unfold FS.mudLs_126_x FS.mu6_x; ring

theorem mudLs_135_eq {d1 d2 y2 y4 y6 x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h3 : 0 ≤ x3) :
    Flyspeck.mudLs_135_x d1 d2 y2 y4 y6 x1 x2 x3 x4 x5 x6 = FS.mudLs_135_x d1 d2 y2 y4 y6 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.mudLs_135_x d1 d2 y2 y4 y6 x1 x2 x3 x4 x5 x6 =
      (3/250 + 7/100 * (63/25 - hsqrt (y2 * y2)) + 1/100 * (63/25 * 2 - hsqrt x1 - hsqrt x3)) *
        (1 / (d1 + d2) * (Flyspeck.delta_135_x (y2 * y2) (y4 * y4) (y6 * y6) x1 x2 x3 x4 x5 x6 - d1 * d1) + d1) := rfl
  rw [e, delta_135_eq, hsqrt_of_nonneg (mul_self_nonneg y2), hsqrt_of_nonneg h1, hsqrt_of_nonneg h3]
  unfold FS.mudLs_135_x FS.mu6_x; ring

theorem mudLs_234_eq {d1 d2 y1 y5 y6 x1 x2 x3 x4 x5 x6 : ℝ} (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    Flyspeck.mudLs_234_x d1 d2 y1 y5 y6 x1 x2 x3 x4 x5 x6 = FS.mudLs_234_x d1 d2 y1 y5 y6 x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.mudLs_234_x d1 d2 y1 y5 y6 x1 x2 x3 x4 x5 x6 =
      (3/250 + 7/100 * (63/25 - hsqrt (y1 * y1)) + 1/100 * (63/25 * 2 - hsqrt x2 - hsqrt x3)) *
        (1 / (d1 + d2) * (Flyspeck.delta_234_x (y1 * y1) (y5 * y5) (y6 * y6) x1 x2 x3 x4 x5 x6 - d1 * d1) + d1) := rfl
  rw [e, delta_234_eq, hsqrt_of_nonneg (mul_self_nonneg y1), hsqrt_of_nonneg h2, hsqrt_of_nonneg h3]
  unfold FS.mudLs_234_x FS.mu6_x; ring

end Flyspeck.Derive
