/-
Sample port: Flyspeck's `quad_3862621143_revised` (`local/lp_details.hl`), the lemma behind
`q4_ineq`.

* `arctan_lo11`, `arctan_hi9`: bounds of `arctan` by its series;
* `atn_3418`, `atn_38`, `atn_405`, `atn_29`, `atn_1914`, `atn_68158`, `atn_833`: the bounds of
  `arctan` of the square roots (`atn_sqrt_3418`, ...), each for a rational number that is at
  least the square root;
* `dih_lt_y`: if `0 ≤ delta_y`, `0 < delta4_y` and `4 x1 delta < b delta4 ^ 2`, then `dih_y` is
  less than a bound of `arctan` of the square root of `b` (`lindihpi_lt_y_small`);
* `delta4_y_pos`: `0 < delta4_y`, from the nonlinear inequality `JNTEFVP 1`;
* `quad_rev_wlog`: `quad_3862621143_revised_wlog`;
* `quad_3862621143_revised`: the statement `quad_3862621143_revised_concl` of `QIneq.lean`, from
  the nonlinear inequalities `kcblrqc_ineq_def`.
-/
import KeplerSample.QuadA

namespace Kepler.Sample
open Set Function Real

/-! ### Bounds of `arctan` -/

theorem arctan_lo11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 ≤ arctan x := by
  have key : ∀ x : ℝ, HasDerivAt
      (fun x => arctan x - x + x ^ 3 / 3 - x ^ 5 / 5 + x ^ 7 / 7 - x ^ 9 / 9 + x ^ 11 / 11)
      (x ^ 12 / (1 + x ^ 2)) x := by
    intro x
    have h := ((((((Real.hasDerivAt_arctan x).sub (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 5 x).div_const 5)).add
      ((hasDerivAt_pow 7 x).div_const 7)).sub ((hasDerivAt_pow 9 x).div_const 9)).add
      ((hasDerivAt_pow 11 x).div_const 11)
    have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    convert h using 1
    field_simp
    ring
  have : 0 ≤ arctan x - x + x ^ 3 / 3 - x ^ 5 / 5 + x ^ 7 / 7 - x ^ 9 / 9 + x ^ 11 / 11 :=
    nonneg_of_deriv
      (f := fun x => arctan x - x + x ^ 3 / 3 - x ^ 5 / 5 + x ^ 7 / 7 - x ^ 9 / 9 + x ^ 11 / 11)
      (g := fun x => x ^ 12 / (1 + x ^ 2)) key (fun x _ => by positivity) (by simp) hx
  linarith

theorem arctan_hi9 {x : ℝ} (hx : 0 ≤ x) :
    arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  have key : ∀ x : ℝ, HasDerivAt
      (fun x => x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - arctan x)
      (x ^ 10 / (1 + x ^ 2)) x := by
    intro x
    have h := (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)).add
      ((hasDerivAt_pow 9 x).div_const 9)).sub (Real.hasDerivAt_arctan x)
    have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    convert h using 1
    field_simp
    ring
  have : 0 ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - arctan x :=
    nonneg_of_deriv
      (f := fun x => x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - arctan x)
      (g := fun x => x ^ 10 / (1 + x ^ 2)) key (fun x _ => by positivity) (by simp) hx
  linarith

/-- A bound of `arctan` of an inverse. -/
theorem arctan_inv_le {r K : ℝ} (hr : 0 < r)
    (h : 3.14159265358979323847 / 2 -
      (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7 + r ^ 9 / 9 - r ^ 11 / 11) ≤ K) :
    arctan r⁻¹ ≤ K := by
  rw [Real.arctan_inv_of_pos hr]
  linarith [arctan_lo11 hr.le, pi_lt_d20]

/-- A bound of `arctan` at `(1 + y) / (1 - y)`. -/
theorem arctan_shift_le {y K : ℝ} (hy : 0 ≤ y) (hy1 : y < 1)
    (h : 3.14159265358979323847 / 4 +
      (y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9) ≤ K) :
    arctan ((1 + y) / (1 - y)) ≤ K := by
  have := Real.arctan_add (x := 1) (y := y) (by linarith)
  rw [one_mul, Real.arctan_one] at this
  rw [← this]
  linarith [arctan_hi9 hy, pi_lt_d20]

/-- A bound of `arctan` at `(1 - y) / (1 + y)`. -/
theorem arctan_shift_le_neg {y K : ℝ} (hy : 0 ≤ y)
    (h : 3.14159265358979323847 / 4 - (y - y ^ 3 / 3) ≤ K) :
    arctan ((1 - y) / (1 + y)) ≤ K := by
  have := Real.arctan_add (x := 1) (y := -y) (by linarith)
  rw [one_mul, Real.arctan_one, Real.arctan_neg] at this
  rw [show (1 - y) / (1 + y) = (1 + -y) / (1 - -y) by ring_nf, ← this]
  linarith [arctan_ge hy, pi_lt_d20]

/-- `atn_sqrt_3418`. -/
theorem atn_3418 : (1709 / 500 : ℝ) ≤ (3697567 / 2000000) ^ 2 ∧ (0 : ℝ) < 3697567 / 2000000 ∧
    arctan (3697567 / 2000000) ≤ 43 / 40 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_shift_le (y := 1697567 / 5697567) (K := 43 / 40) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [show ((1 : ℝ) + 1697567 / 5697567) / (1 - 1697567 / 5697567) = 3697567 / 2000000 by
    norm_num] at this

/-- `atn_sqrt_38`. -/
theorem atn_38 : (38 : ℝ) ≤ (30822071 / 5000000) ^ 2 ∧ (0 : ℝ) < 30822071 / 5000000 ∧
    arctan (30822071 / 5000000) ≤ 141 / 100 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_inv_le (r := 5000000 / 30822071) (K := 141 / 100) (by norm_num) (by norm_num)
  rwa [show ((5000000 / 30822071 : ℝ))⁻¹ = 30822071 / 5000000 by norm_num] at this

/-- `atn_sqrt_405`. -/
theorem atn_405 : (81 / 20 : ℝ) ≤ (20124613 / 10000000) ^ 2 ∧ (0 : ℝ) < 20124613 / 10000000 ∧
    arctan (20124613 / 10000000) ≤ 111 / 100 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_inv_le (r := 10000000 / 20124613) (K := 111 / 100) (by norm_num) (by norm_num)
  rwa [show ((10000000 / 20124613 : ℝ))⁻¹ = 20124613 / 10000000 by norm_num] at this

/-- `atn_sqrt_29`. -/
theorem atn_29 : (29 / 10 : ℝ) ≤ (4257347 / 2500000) ^ 2 ∧ (0 : ℝ) < 4257347 / 2500000 ∧
    arctan (4257347 / 2500000) ≤ 26 / 25 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_inv_le (r := 2500000 / 4257347) (K := 26 / 25) (by norm_num) (by norm_num)
  rwa [show ((2500000 / 4257347 : ℝ))⁻¹ = 4257347 / 2500000 by norm_num] at this

/-- `atn_sqrt_1914`. -/
theorem atn_1914 : (957 / 500 : ℝ) ≤ (691737 / 500000) ^ 2 ∧ (0 : ℝ) < 691737 / 500000 ∧
    arctan (691737 / 500000) ≤ 189 / 200 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_shift_le (y := 191737 / 1191737) (K := 189 / 200) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [show ((1 : ℝ) + 191737 / 1191737) / (1 - 191737 / 1191737) = 691737 / 500000 by
    norm_num] at this

/-- `atn_sqrt_68158`. -/
theorem atn_68158 : (34079 / 5000 : ℝ) ≤ (26107089 / 10000000) ^ 2 ∧
    (0 : ℝ) < 26107089 / 10000000 ∧ arctan (26107089 / 10000000) ≤ 241 / 200 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_inv_le (r := 10000000 / 26107089) (K := 241 / 200) (by norm_num) (by norm_num)
  rwa [show ((10000000 / 26107089 : ℝ))⁻¹ = 26107089 / 10000000 by norm_num] at this

/-- `atn_sqrt_833`. -/
theorem atn_833 : (833 / 1000 : ℝ) ≤ (1825377 / 2000000) ^ 2 ∧ (0 : ℝ) < 1825377 / 2000000 ∧
    arctan (1825377 / 2000000) ≤ 37 / 50 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_shift_le_neg (y := 174623 / 3825377) (K := 37 / 50) (by norm_num) (by norm_num)
  rwa [show ((1 : ℝ) - 174623 / 3825377) / (1 + 174623 / 3825377) = 1825377 / 2000000 by
    norm_num] at this

/-! ### The angle and `delta4` -/

/-- The angle `π / 2 + atn2` is less than a bound of `arctan c` when `4 x1 delta < b delta4 ^ 2`
with `b ≤ c ^ 2` and `0 < delta4`. -/
theorem atn2_lt {x1 δ δ4 b c K : ℝ} (hx : 0 < x1) (hδ : 0 ≤ δ) (h4 : 0 < δ4)
    (hb : b ≤ c ^ 2) (hc : 0 < c) (hK : arctan c ≤ K) (hlt : 4 * (x1 * δ) < b * δ4 ^ 2) :
    π / 2 + Flyspeck.atn2 (Flyspeck.hsqrt (4 * x1 * δ), -δ4) < K := by
  have hA : 0 ≤ 4 * x1 * δ := by positivity
  have hs : Flyspeck.hsqrt (4 * x1 * δ) = √(4 * x1 * δ) := by
    unfold Flyspeck.hsqrt
    rw [if_pos hA]
  rw [hs]
  obtain ⟨s, hsdef⟩ : ∃ s, s = √(4 * x1 * δ) := ⟨_, rfl⟩
  rw [← hsdef]
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have hsq : s ^ 2 = 4 * x1 * δ := by rw [hsdef]; exact Real.sq_sqrt hA
  have h5 : b * δ4 ^ 2 ≤ c ^ 2 * δ4 ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hsu : s < c * δ4 := by
    by_contra hge
    push_neg at hge
    have h6 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ c * δ4) hge
    have e1 : c * δ4 * (c * δ4) = c ^ 2 * δ4 ^ 2 := by ring
    have e2 : s * s = s ^ 2 := by ring
    linarith
  have ht : s / δ4 < c := (div_lt_iff₀ h4).2 hsu
  have ha := Real.arctan_strictMono ht
  unfold Flyspeck.atn2
  simp only
  split_ifs with c1 c2 c3
  · have hspos : 0 < s := lt_of_le_of_lt (abs_nonneg _) c1
    have hinv := Real.arctan_inv_of_pos (div_pos h4 hspos)
    rw [inv_div] at hinv
    rw [neg_div, Real.arctan_neg]
    linarith
  · exact absurd c2 (by linarith)
  · rw [div_neg, Real.arctan_neg]
    linarith
  · exact absurd (by linarith : -δ4 < 0) c3

/-- `lindihpi_lt_y_small`, in the form that is used. -/
theorem dih_lt_y {y1 y2 y3 y4 y5 y6 b c K : ℝ} (h1 : 0 < y1)
    (hδ : 0 ≤ Flyspeck.delta_y y1 y2 y3 y4 y5 y6) (h4 : 0 < Flyspeck.delta4_y y1 y2 y3 y4 y5 y6)
    (hb : b ≤ c ^ 2) (hc : 0 < c) (hK : arctan c ≤ K)
    (hlt : 4 * Flyspeck.x1_delta_y y1 y2 y3 y4 y5 y6 <
      b * Flyspeck.delta4_squared_y y1 y2 y3 y4 y5 y6) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 < K := by
  simp only [Flyspeck.delta_y, Flyspeck.delta4_y, Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y,
    Flyspeck.y_of_x, Flyspeck.x1_delta_x, Flyspeck.delta4_squared_x] at hδ h4 hlt
  have := atn2_lt (mul_pos h1 h1) hδ h4 hb hc hK hlt
  unfold Flyspeck.dih_y Flyspeck.dih_x
  exact this

theorem sq_std {y : ℝ} (b : 2 ≤ y ∧ y ≤ 2 * (63 / 50)) :
    4 ≤ y * y ∧ y * y ≤ (2 * (63 / 50)) ^ 2 :=
  ⟨by nlinarith [b.1], by nlinarith [b.1, b.2]⟩

/-- `0 < delta4_y`, from `JNTEFVP 1`. -/
theorem delta4_y_pos (ineqs : Flyspeck.P_kcblrqc_ineq_def) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 2 * (63 / 50)) (b2 : 2 ≤ y2 ∧ y2 ≤ 2 * (63 / 50))
    (b3 : 2 ≤ y3 ∧ y3 ≤ 2 * (63 / 50)) (b4 : 2 ≤ y4 ∧ y4 ≤ 2 * (63 / 50))
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 4 * (63 / 50)) (b6 : 2 ≤ y6 ∧ y6 ≤ 2 * (63 / 50)) :
    0 < Flyspeck.delta4_y y1 y2 y3 y4 y5 y6 := by
  have key := ineqs.JNTEFVP_1 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5)
  simp only [Flyspeck.ineq, Flyspeck.h0] at key
  have := key (sq_std b1) (sq_std b3) (sq_std b2) (sq_std b4) (sq_std b6)
    ⟨by nlinarith [b5.1], by nlinarith [b5.1, b5.2]⟩
  have e : Flyspeck.delta4_y y1 y2 y3 y4 y5 y6 =
      Flyspeck.delta_x4 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) := by
    simp only [Flyspeck.delta4_y, Flyspeck.y_of_x]
    unfold Flyspeck.delta_x4
    ring
  rw [e]
  exact this

/-! ### The lemma -/

/-- `quad_3862621143_revised_wlog`: the case where the angle of the first triangle is at most
the angle of the second triangle. -/
theorem quad_rev_wlog (ineqs : Flyspeck.P_kcblrqc_ineq_def) {y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ}
    (b0 : 301 / 100 ≤ y0 ∧ y0 ≤ 4 * (63 / 50)) (b1 : 2 ≤ y1 ∧ y1 ≤ 2 * (63 / 50))
    (b2 : 2 ≤ y2 ∧ y2 ≤ 2 * (63 / 50)) (b3 : 2 ≤ y3 ∧ y3 ≤ 2 * (63 / 50))
    (b5 : 2 ≤ y5 ∧ y5 ≤ 2 * (63 / 50)) (b6 : 2 ≤ y6 ∧ y6 ≤ 2 * (63 / 50))
    (b7 : 2 ≤ y7 ∧ y7 ≤ 2 * (63 / 50)) (b8 : 2 ≤ y8 ∧ y8 ≤ 2 * (63 / 50))
    (b9 : 2 ≤ y9 ∧ y9 ≤ 2 * (63 / 50))
    (nA : 206 / 1000 ≤ Flyspeck.taum y1 y2 y7 y9 y0 y6 + Flyspeck.taum y1 y3 y7 y8 y0 y5)
    (nB : Flyspeck.taum y1 y2 y7 y9 y0 y6 + Flyspeck.taum y1 y3 y7 y8 y0 y5 -
      453 / 1000 * (Flyspeck.dih_y y1 y2 y7 y9 y0 y6 + Flyspeck.dih_y y1 y3 y7 y8 y0 y5) +
      777 / 1000 ≤ 0)
    (nC : 0 ≤ Flyspeck.delta_y y1 y2 y7 y9 y0 y6) (nD : 0 ≤ Flyspeck.delta_y y1 y3 y7 y8 y0 y5)
    (hle : Flyspeck.dih_y y1 y2 y7 y9 y0 y6 ≤ Flyspeck.dih_y y1 y3 y7 y8 y0 y5) : False := by
  have h1 : 0 < y1 := by linarith [b1.1]
  have p2 := delta4_y_pos ineqs b1 b2 b7 b9 b0 b6
  have p3 := delta4_y_pos ineqs b1 b3 b7 b8 b0 b5
  have L2 : ∀ {b c K : ℝ}, b ≤ c ^ 2 ∧ 0 < c ∧ arctan c ≤ K →
      4 * Flyspeck.x1_delta_y y1 y2 y7 y9 y0 y6 <
        b * Flyspeck.delta4_squared_y y1 y2 y7 y9 y0 y6 →
      Flyspeck.dih_y y1 y2 y7 y9 y0 y6 < K :=
    fun hh h => dih_lt_y h1 nC p2 hh.1 hh.2.1 hh.2.2 h
  have L3 : ∀ {b c K : ℝ}, b ≤ c ^ 2 ∧ 0 < c ∧ arctan c ≤ K →
      4 * Flyspeck.x1_delta_y y1 y3 y7 y8 y0 y5 <
        b * Flyspeck.delta4_squared_y y1 y3 y7 y8 y0 y5 →
      Flyspeck.dih_y y1 y3 y7 y8 y0 y5 < K :=
    fun hh h => dih_lt_y h1 nD p3 hh.1 hh.2.1 hh.2.2 h
  rcases lt_or_ge (39 / 10 : ℝ) y0 with h39 | h39
  · have r2 := ineqs.i8425800388 y1 y2 y7 y9 y0 y6
    have r3 := ineqs.i8425800388 y1 y3 y7 y8 y0 y5
    simp only [Flyspeck.ineq, Flyspeck.h0] at r2 r3
    rcases r2 b1 b2 b7 b9 ⟨h39.le, b0.2⟩ b6 with a2 | a2
    swap
    · linarith
    rcases r3 b1 b3 b7 b8 ⟨h39.le, b0.2⟩ b5 with a3 | a3
    swap
    · linarith
    have := L2 atn_3418 a2
    have := L3 atn_3418 a3
    linarith
  have hy0 : (301 / 100 : ℝ) ≤ y0 ∧ y0 ≤ 39 / 10 := ⟨b0.1, h39⟩
  have r2 := ineqs.i3253650737 y1 y2 y7 y9 y0 y6
  have r3 := ineqs.i3253650737 y1 y3 y7 y8 y0 y5
  simp only [Flyspeck.ineq, Flyspeck.h0] at r2 r3
  have u2 := L2 atn_38 (r2 b1 b2 b7 b9 hy0 b6)
  have u3 := L3 atn_38 (r3 b1 b3 b7 b8 hy0 b5)
  by_cases c111 : 111 / 100 < Flyspeck.dih_y y1 y2 y7 y9 y0 y6
  · have s2 := ineqs.i6723997360 y1 y2 y7 y9 y0 y6
    have s3 := ineqs.i6723997360 y1 y3 y7 y8 y0 y5
    simp only [Flyspeck.ineq, Flyspeck.h0] at s2 s3
    rcases s3 b1 b3 b7 b8 hy0 b5 with a3 | a3
    · have := L3 atn_405 a3
      linarith
    rcases s2 b1 b2 b7 b9 hy0 b6 with a2 | a2
    · have := L2 atn_405 a2
      linarith
    linarith
  push_neg at c111
  have s3 := ineqs.i1968758929 y1 y3 y7 y8 y0 y5
  simp only [Flyspeck.ineq, Flyspeck.h0] at s3
  rcases s3 b1 b3 b7 b8 hy0 b5 with a3 | t3a
  · have := L3 atn_29 a3
    linarith
  by_cases c945 : 189 / 200 < Flyspeck.dih_y y1 y2 y7 y9 y0 y6
  · have s2 := ineqs.i6404645741 y1 y2 y7 y9 y0 y6
    simp only [Flyspeck.ineq, Flyspeck.h0] at s2
    rcases s2 b1 b2 b7 b9 hy0 b6 with a2 | a2
    · have := L2 atn_1914 a2
      linarith
    linarith
  push_neg at c945
  have s3' := ineqs.i2513405547 y1 y3 y7 y8 y0 y5
  simp only [Flyspeck.ineq, Flyspeck.h0] at s3'
  rcases s3' b1 b3 b7 b8 hy0 b5 with a3 | t3b
  · have := L3 atn_68158 a3
    linarith
  by_cases c74 : 37 / 50 < Flyspeck.dih_y y1 y2 y7 y9 y0 y6
  · have s2 := ineqs.i8293089898 y1 y2 y7 y9 y0 y6
    simp only [Flyspeck.ineq, Flyspeck.h0] at s2
    rcases s2 b1 b2 b7 b9 hy0 b6 with a2 | a2
    · have := L2 atn_833 a2
      linarith
    linarith
  push_neg at c74
  linarith

/-- `quad_3862621143_revised` (`local/lp_details.hl`). -/
theorem quad_3862621143_revised (ineqs : Flyspeck.P_kcblrqc_ineq_def) :
    quad_3862621143_revised_concl := by
  intro y0 y1 y2 y3 y5 y6 y7 y8 y9
  simp only [Flyspeck.ineq, Flyspeck.h0]
  intro b0 b1 b2 b3 b5 b6 b7 b8 b9
  by_contra hcon
  push_neg at hcon
  obtain ⟨nA, nB, nC, nD⟩ := hcon
  rcases le_total (Flyspeck.dih_y y1 y2 y7 y9 y0 y6) (Flyspeck.dih_y y1 y3 y7 y8 y0 y5) with
    hle | hle
  · exact quad_rev_wlog ineqs b0 b1 b2 b3 b5 b6 b7 b8 b9 nA nB nC nD hle
  · exact quad_rev_wlog ineqs b0 b1 b3 b2 b6 b5 b7 b9 b8 (by linarith) (by linarith) nD nC hle

end Kepler.Sample
