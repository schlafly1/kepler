/-
Sample port: Flyspeck's `quad_4240815464_a` (`local/lp_details.hl`), the lemma behind `q3_ineq`.

* `arctan_ge`: `x - x ^ 3 / 3 ≤ arctan x` for `0 ≤ x`;
* `arctan_c0`: `1.621 < π / 2 + arctan (1 / 19.90202)` (`atn_sqrt_39609`);
* `dih_y_sym`, `taum_sym`: `dih_y` and `taum` with the second and third nodes exchanged
  (`dih_y_sym`, `taum_sym2`);
* `dih_small_imp`: if `dih_y < 1.621`, `0 ≤ delta_y` and `delta4_y < 0`, then
  `4 x1 delta ≥ 396.09 delta4 ^ 2` (`lindihpi_gt_y` with `dih_y_imp_delta_y_nz`);
* `quad_4240815464_a`: the statement `quad_4240815464_a_concl` of `QIneq.lean`, from the
  nonlinear inequalities `kcblrqc_ineq_def`.
-/
import KeplerSample.QIneq

namespace Kepler.Sample
open Set Function Real

/-- A lower bound of `arctan`. -/
theorem arctan_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ arctan x := by
  have key : ∀ x : ℝ, HasDerivAt (fun x => arctan x - x + x ^ 3 / 3) (x ^ 4 / (1 + x ^ 2)) x := by
    intro x
    have h := ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 3 x).div_const 3)
    have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    convert h using 1
    field_simp
    ring
  have : 0 ≤ arctan x - x + x ^ 3 / 3 := nonneg_of_deriv (f := fun x => arctan x - x + x ^ 3 / 3)
    (g := fun x => x ^ 4 / (1 + x ^ 2)) key (fun x _ => by positivity) (by simp) hx
  linarith

/-- `atn_sqrt_39609`, with `19.90202` in place of the square root of `396.09`. -/
theorem arctan_c0 : 1621 / 1000 < π / 2 + arctan (100000 / 1990202) := by
  have h1 := arctan_ge (x := 100000 / 1990202) (by norm_num)
  have h2 := pi_gt_d20
  have h3 : (1621 / 1000 : ℝ) - 3.14159265358979323846 / 2 <
      100000 / 1990202 - (100000 / 1990202) ^ 3 / 3 := by norm_num
  linarith

theorem dih_y_sym (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.dih_y y1 y3 y2 y4 y6 y5 = Flyspeck.dih_y y1 y2 y3 y4 y5 y6 := by
  unfold Flyspeck.dih_y Flyspeck.dih_x
  rw [show Flyspeck.delta_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      Flyspeck.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by
        unfold Flyspeck.delta_x; ring,
    show Flyspeck.delta_x4 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      Flyspeck.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by
        unfold Flyspeck.delta_x4; ring]

/-- `taum_sym2`. -/
theorem taum_sym (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y1 y3 y2 y4 y6 y5 = Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  unfold Flyspeck.taum Flyspeck.sol_y Flyspeck.lnazim
  rw [dih_y_sym y1 y2 y3 y4 y5 y6, dih_y_sym y3 y1 y2 y6 y4 y5, dih_y_sym y2 y3 y1 y5 y6 y4]
  ring

/-- The angle `π / 2 + atn2` is more than `1.621` when `4 x1 delta < 396.09 delta4 ^ 2` and
`delta4 < 0`. -/
theorem atn2_bound {x1 δ δ4 : ℝ} (hx : 0 < x1) (hδ : 0 ≤ δ) (h4 : δ4 < 0)
    (hlt : 4 * (x1 * δ) < 39609 / 100 * δ4 ^ 2) :
    1621 / 1000 < π / 2 + Flyspeck.atn2 (Flyspeck.hsqrt (4 * x1 * δ), -δ4) := by
  have hA : 0 ≤ 4 * x1 * δ := by positivity
  have hs : Flyspeck.hsqrt (4 * x1 * δ) = √(4 * x1 * δ) := by
    unfold Flyspeck.hsqrt
    rw [if_pos hA]
  rw [hs]
  obtain ⟨s, hsdef⟩ : ∃ s, s = √(4 * x1 * δ) := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u, u = -δ4 := ⟨_, rfl⟩
  rw [← hsdef, ← hudef]
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have hu : 0 < u := by rw [hudef]; linarith
  have hsq : s ^ 2 = 4 * x1 * δ := by rw [hsdef]; exact Real.sq_sqrt hA
  have hlt' : s ^ 2 < 39609 / 100 * u ^ 2 := by
    rw [hsq, hudef]; nlinarith
  have hsu : s < 1990202 / 100000 * u := by
    by_contra hge
    push_neg at hge
    nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1990202 / 100000 * u) hge,
      mul_pos hu hu]
  have hc := arctan_c0
  unfold Flyspeck.atn2
  simp only
  split_ifs with c1 c2 c3
  · have hspos : 0 < s := lt_of_le_of_lt (abs_nonneg _) c1
    have : (100000 / 1990202 : ℝ) < u / s := by
      rw [lt_div_iff₀ hspos]; linarith
    have := Real.arctan_strictMono this
    linarith
  · have h1 : s / u < 1990202 / 100000 := by
      rw [div_lt_iff₀ hu]; exact hsu
    have h2 := Real.arctan_strictMono h1
    have h3 : arctan ((1990202 / 100000 : ℝ))⁻¹ = π / 2 - arctan (1990202 / 100000) :=
      Real.arctan_inv_of_pos (by norm_num)
    rw [show ((1990202 / 100000 : ℝ))⁻¹ = 100000 / 1990202 by norm_num] at h3
    linarith

/-- `lindihpi_gt_y`, in the form that is used: a small angle with `delta4_y < 0`. -/
theorem dih_small_imp {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hδ : 0 ≤ Flyspeck.delta_y y1 y2 y3 y4 y5 y6) (h4 : Flyspeck.delta4_y y1 y2 y3 y4 y5 y6 < 0)
    (hd : Flyspeck.dih_y y1 y2 y3 y4 y5 y6 < 1621 / 1000) :
    ¬(4 * Flyspeck.x1_delta_y y1 y2 y3 y4 y5 y6 <
      39609 / 100 * Flyspeck.delta4_squared_y y1 y2 y3 y4 y5 y6) := by
  intro hlt
  simp only [Flyspeck.delta_y, Flyspeck.delta4_y, Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y,
    Flyspeck.y_of_x, Flyspeck.x1_delta_x, Flyspeck.delta4_squared_x] at hδ h4 hlt
  have := atn2_bound (mul_pos h1 h1) hδ h4 hlt
  unfold Flyspeck.dih_y Flyspeck.dih_x at hd
  linarith

/-- `quad_4240815464_a` (`local/lp_details.hl`). -/
theorem quad_4240815464_a (ineqs : Flyspeck.P_kcblrqc_ineq_def) : quad_4240815464_a_concl := by
  intro y1 y2 y3 y4 y5 y6 y7 y8 y9
  simp only [Flyspeck.ineq, Flyspeck.h0]
  intro b1 b2 b3 b4 b5 b6 b7 b8 b9
  by_contra hcon
  push_neg at hcon
  obtain ⟨nA, nB, nC, nD⟩ := hcon
  unfold tauq at nA nC
  have hd : Flyspeck.dih_y y1 y2 y3 y4 y5 y6 < 1621 / 1000 := by linarith
  have K := dih_small_imp (by linarith [b1.1] : 0 < y1) nD
  rcases le_or_gt (84 / 25 : ℝ) y4 with h336 | h336
  · have r1 := ineqs.i6184614449 y1 y2 y3 y4 y5 y6
    have r2 := ineqs.i6078657299 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.h0] at r1 r2
    have d4 := r1 b1 b2 b3 ⟨by linarith, by linarith [b4.2]⟩ b5 b6
    rcases r2 b1 b2 b3 ⟨h336, by linarith [b4.2]⟩ b5 b6 with a | a
    · exact K d4 hd a
    · linarith
  rcases le_or_gt y4 (301 / 100 : ℝ) with h301 | h301
  · by_cases h23 : y2 < y3
    · have r3 := ineqs.i1611600345x y7 y3 y2 y4 y9 y8
      have r4 := ineqs.i2608321088x y1 y3 y2 y4 y6 y5
      simp only [Flyspeck.ineq, Flyspeck.h0] at r3 r4
      have r3' := r3 b7 b3 b2 ⟨by linarith [b4.1], h301⟩ b9 b8
      have r4' := r4 b1 b3 b2 ⟨by linarith [b4.1], h301⟩ b6 b5
      rw [taum_sym] at r3' r4'
      rw [dih_y_sym] at r4'
      rcases r3' with a | a
      · rcases r4' with c | c | c
        · linarith
        · linarith
        · linarith
      · linarith
    · have r3 := ineqs.i1611600345x y7 y2 y3 y4 y8 y9
      have r4 := ineqs.i2608321088x y1 y2 y3 y4 y5 y6
      simp only [Flyspeck.ineq, Flyspeck.h0] at r3 r4
      have r3' := r3 b7 b2 b3 ⟨by linarith [b4.1], h301⟩ b8 b9
      have r4' := r4 b1 b2 b3 ⟨by linarith [b4.1], h301⟩ b5 b6
      rcases r3' with a | a
      · rcases r4' with c | c | c
        · linarith
        · linarith
        · exact h23 c
      · exact h23 a
  · have r5 := ineqs.i8384429938 y1 y2 y3 y4 y5 y6
    have r6 := ineqs.i9893763499 y1 y2 y3 y4 y5 y6
    have r7 := ineqs.i5429228381 y7 y2 y3 y4 y8 y9
    have r8 := ineqs.i3508342905 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.h0, Flyspeck.y_of_x, Flyspeck.delta_234_x] at r5 r6 r7 r8
    have hy4 : (301 / 100 : ℝ) ≤ y4 ∧ y4 ≤ 84 / 25 := ⟨h301.le, h336.le⟩
    have r5' := r5 b1 b2 b3 hy4 b5 b6
    have r6' := r6 b1 b2 b3 hy4 b5 b6
    have r7' := r7 b7 b2 b3 hy4 b8 b9
    have r8' := r8 b1 b2 b3 hy4 b5 b6
    have hDq : Flyspeck.delta_x ((2 * (63 / 50)) ^ 2) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 > 98 := by
      rcases r5' with a | a
      · exact a
      · rcases r6' with c | c
        · exact absurd c (K a hd)
        · exact c
    rcases r7' with t7 | c
    · rcases r8' with t1 | c
      · linarith
      · linarith
    · linarith

end Kepler.Sample
