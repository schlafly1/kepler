/-
Sample port: the second derivative test for `taum` (`LEMMA_1834976363`, `NEHXMWH` of
`local/OCBICBY.hl`, `local/VASYYAU.hl`), at a point.

* `gt_right_of_deriv_pos`, `lt_left_of_deriv_pos`, `lt_right_of_deriv_neg`: the sign of a
  derivative gives the values of the function on one side of the point.
* `taum_hasDerivAt`: the derivative of `taum` in its fourth length, for a simplex that is not
  flat.
* `taum_edge_cases`: by the inequality `1834976363`, `taum` becomes smaller when the fourth
  length, at most `3.01`, is made a little smaller, or when it is made a little larger.  Where
  the derivative is zero, the second derivative is negative, so that the derivative is positive
  just before the point.
-/
import KeplerSample.DeformTaum

namespace Kepler.Sample
open Set Function Real Filter Topology

theorem gt_right_of_deriv_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hpos : 0 < f') :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y := h.filter_mono (nhdsGT_le_nhdsNE x)
  filter_upwards [h2, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field] at hy
  have hp : 0 < y - x := sub_pos.2 hxy
  by_contra hc
  have : (f y - f x) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  linarith

theorem lt_left_of_deriv_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hpos : 0 < f') :
    ∀ᶠ y in 𝓝[<] x, f y < f x := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ y in 𝓝[<] x, 0 < slope f x y := h.filter_mono (nhdsLT_le_nhdsNE x)
  filter_upwards [h2, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field] at hy
  have hp : y - x < 0 := sub_neg.2 hxy
  by_contra hc
  have : (f y - f x) / (y - x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hp.le
  linarith

theorem lt_right_of_deriv_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hneg : f' < 0) :
    ∀ᶠ y in 𝓝[>] x, f y < f x := by
  filter_upwards [gt_right_of_deriv_pos hf.neg (neg_pos.2 hneg)] with y hy
  have hy' : -f x < -f y := hy
  linarith

theorem gt_left_of_deriv_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hneg : f' < 0) :
    ∀ᶠ y in 𝓝[<] x, f x < f y := by
  filter_upwards [lt_left_of_deriv_pos hf.neg (neg_pos.2 hneg)] with y hy
  have hy' : -f y < -f x := hy
  linarith

/-- In a simplex with three edges of length `2` at a node that is not flat, the squares of the
opposite edges are less than `16`. -/
theorem x_lt16 {x4 x5 x6 : ℝ} (h4 : 0 < x4) (h4' : x4 < 16) (h5 : 0 < x5) (h6 : 0 < x6)
    (hδ : 0 < FS.delta_x 4 4 4 x4 x5 x6) : x5 < 16 ∧ x6 < 16 := by
  have id5 : 16 * FS.delta_x 4 4 4 x4 x5 x6 + FS.delta_x4 4 4 4 x6 x4 x5 ^ 2 =
      x4 * (16 - x4) * (x5 * (16 - x5)) := by
    unfold FS.delta_x FS.delta_x4; ring
  have id6 : 16 * FS.delta_x 4 4 4 x4 x5 x6 + FS.delta_x4 4 4 4 x5 x4 x6 ^ 2 =
      x4 * (16 - x4) * (x6 * (16 - x6)) := by
    unfold FS.delta_x FS.delta_x4; ring
  have h44 : 0 < x4 * (16 - x4) := mul_pos h4 (by linarith)
  have q5 : 0 < x4 * (16 - x4) * (x5 * (16 - x5)) := by rw [← id5]; positivity
  have q6 : 0 < x4 * (16 - x4) * (x6 * (16 - x6)) := by rw [← id6]; positivity
  have r5 := (mul_pos_iff_of_pos_left h5).1 ((mul_pos_iff_of_pos_left h44).1 q5)
  have r6 := (mul_pos_iff_of_pos_left h6).1 ((mul_pos_iff_of_pos_left h44).1 q6)
  exact ⟨by linarith, by linarith⟩

/-- The derivative of `taum` in its fourth length. -/
theorem taum_hasDerivAt {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2) (p3 : 0 < y3)
    (h4 : 0 < xrr y2 y3 y4 ∧ xrr y2 y3 y4 < 16) (h5 : 0 < xrr y1 y3 y5 ∧ xrr y1 y3 y5 < 16)
    (h6 : 0 < xrr y1 y2 y6 ∧ xrr y1 y2 y6 < 16)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    HasDerivAt (fun y => Flyspeck.taum y1 y2 y3 y y5 y6)
      (gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5) (xrr y1 y2 y6)
        y2 y3 y4) y4 := by
  have hδ : 0 < FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_xrr y4 y5 y6 p1 p2 p3]
    exact div_pos (mul_pos (by norm_num) hd) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
  have dX : HasDerivAt (fun y => xrr y2 y3 y) (2 * (4 / (y2 * y3)) * y4 + 0) y4 :=
    hasDerivAt_quad (4 / (y2 * y3)) 0 (8 - 4 * (y2 * y2 + y3 * y3) / (y2 * y3)) y4
      (fun x => by unfold xrr; field_simp; ring)
  have hG := HasDerivAt.comp y4 (gsum_deriv (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2 hδ) dX
  have hcont : Continuous fun y : ℝ =>
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y * y) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    fun_prop
  have hev : (fun y => Flyspeck.taum y1 y2 y3 y y5 y6) =ᶠ[𝓝 y4]
      fun y => (gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
        (xrr y1 y2 y6) ∘ fun y => xrr y2 y3 y) y - (1 + Flyspeck.const1) * π := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hd)] with y hy
    exact taum_gsum p1 p2 p3 hy
  exact (hG.sub_const ((1 + Flyspeck.const1) * π)).congr_of_eventuallyEq hev

theorem continuous_xrr (y2 y3 : ℝ) : Continuous fun y : ℝ => xrr y2 y3 y := by
  unfold xrr
  fun_prop

/-- `LEMMA_1834976363`, at a point: `taum` is smaller for a smaller fourth length, or it is
smaller for a larger one. -/
theorem taum_edge_cases (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 301 / 100) (b5 : 2 ≤ y5) (b6 : 2 ≤ y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    (∀ᶠ y in 𝓝[<] y4, Flyspeck.taum y1 y2 y3 y y5 y6 < Flyspeck.taum y1 y2 y3 y4 y5 y6) ∨
      (∀ᶠ y in 𝓝[>] y4, Flyspeck.taum y1 y2 y3 y y5 y6 < Flyspeck.taum y1 y2 y3 y4 y5 y6) := by
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  obtain ⟨L4, x4u⟩ := xrr_bounds2 b2 b3 b4.1
  obtain ⟨L5, -⟩ := xrr_bounds2 b1 b3 b5
  obtain ⟨L6, -⟩ := xrr_bounds2 b1 b2 b6
  have hlow : (2 / Flyspeck.h0 : ℝ) ^ 2 = 10000 / 3969 := by unfold Flyspeck.h0; norm_num
  have x4l := L4
  have x5l := L5
  have x6l := L6
  rw [hlow] at x4l x5l x6l
  have x4u' : xrr y2 y3 y4 ≤ 1553 / 100 := le_trans x4u (by nlinarith [b4.1, b4.2])
  have hδ : 0 < FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_xrr y4 y5 y6 p1 p2 p3]
    exact div_pos (mul_pos (by norm_num) hd) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
  have q4 : 0 < xrr y2 y3 y4 := by linarith
  have q4' : xrr y2 y3 y4 < 16 := by linarith
  have q5 : 0 < xrr y1 y3 y5 := by linarith
  have q6 : 0 < xrr y1 y2 y6 := by linarith
  obtain ⟨x5u, x6u⟩ := x_lt16 q4 q4' q5 q6 hδ
  have hF := taum_hasDerivAt p1 p2 p3 ⟨q4, q4'⟩ ⟨q5, x5u⟩ ⟨q6, x6u⟩ hd
  have hden : ∀ x : ℝ, 0 < x → x < 16 →
      0 < FS.delta_x 4 4 4 x (xrr y1 y3 y5) (xrr y1 y2 y6) →
      0 < 2 * x * (16 - x) * √(FS.delta_x 4 4 4 x (xrr y1 y3 y5) (xrr y1 y2 y6)) :=
    fun x a b d => mul_pos (mul_pos (mul_pos two_pos a) (by linarith)) (Real.sqrt_pos.2 d)
  have hK : ∀ y : ℝ, 0 < y → 0 < 2 * (4 / (y2 * y3)) * y + 0 := by
    intro y hy
    have : 0 < 4 / (y2 * y3) := div_pos (by norm_num) (mul_pos p2 p3)
    nlinarith [mul_pos this hy]
  rcases lt_trichotomy (Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
    (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) 0 with hN | hN | hN
  · right
    refine lt_right_of_deriv_neg hF ?_
    unfold gder
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hN (hden _ q4 q4' hδ)) (hK y4 p4)
  swap
  · left
    refine lt_left_of_deriv_pos hF ?_
    unfold gder
    exact mul_pos (div_pos hN (hden _ q4 q4' hδ)) (hK y4 p4)
  left
  have hdn : Flyspeck.dnum1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) < 0 := by
    have key := tm.i1834976363 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)
    simp only [Flyspeck.r_1834976363, Flyspeck.ineq] at key
    rcases key (rho_std b1) (rho_std b2) (rho_std b3) ⟨L4, x4u'⟩
      ⟨L5, by norm_num; linarith⟩ ⟨L6, by norm_num; linarith⟩ with h | h | h
    · rw [hN] at h; exact absurd h (lt_irrefl 0)
    · rw [hN] at h; exact absurd h (lt_irrefl 0)
    · exact h
  have r1 : 0 < Flyspeck.rho y1 := by linarith [(rho_std b1).1]
  have hcont : Continuous fun y : ℝ =>
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y * y) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    fun_prop
  have hX := continuous_xrr y2 y3
  have E1 : ∀ᶠ y in 𝓝 y4, (0 : ℝ) < y := continuous_id.continuousAt.eventually (lt_mem_nhds p4)
  have E2 := hcont.continuousAt.eventually (lt_mem_nhds hd)
  have E3 := hX.continuousAt.eventually (lt_mem_nhds q4)
  have E4 := hX.continuousAt.eventually (gt_mem_nhds q4')
  have hc5 : Continuous fun y : ℝ => 4 * Flyspeck.dnum1 (Flyspeck.rho y1) (Flyspeck.rho y2)
      (Flyspeck.rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) -
      4 * Flyspeck.rho y1 * (xrr y2 y3 y - xrr y2 y3 y4) :=
    continuous_const.sub (continuous_const.mul (hX.sub continuous_const))
  have E5 := hc5.continuousAt.eventually (gt_mem_nhds (show
    4 * Flyspeck.dnum1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y2 y3 y4)
      (xrr y1 y3 y5) (xrr y1 y2 y6) - 4 * Flyspeck.rho y1 * (xrr y2 y3 y4 - xrr y2 y3 y4) < 0 by
    rw [sub_self, mul_zero, sub_zero]; linarith))
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and (E3.and (E4.and E5))))
  filter_upwards [Ioo_mem_nhdsLT (show y4 - ε < y4 by linarith)] with y hy
  have hin : ∀ x ∈ Icc y y4, dist x y4 < ε := by
    intro x hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1]
  have hder : ∀ x ∈ Icc y y4, HasDerivAt (fun y => Flyspeck.taum y1 y2 y3 y y5 y6)
      (gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5) (xrr y1 y2 y6)
        y2 y3 x) x := by
    intro x hx
    obtain ⟨-, c2, c3, c4, -⟩ := H (hin x hx)
    exact taum_hasDerivAt p1 p2 p3 ⟨c3, c4⟩ ⟨q5, x5u⟩ ⟨q6, x6u⟩ c2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun y => Flyspeck.taum y1 y2 y3 y y5 y6)
    (fun x => gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
      (xrr y1 y2 y6) y2 y3 x) hy.2
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨c1, c2, c3, c4, c5⟩ := H (hin ξ ⟨hξ.1.le, hξ.2.le⟩)
  have hXξ : xrr y2 y3 ξ < xrr y2 y3 y4 := by
    have e : xrr y2 y3 y4 - xrr y2 y3 ξ = 4 * (y4 * y4 - ξ * ξ) / (y2 * y3) := by
      unfold xrr
      field_simp
      ring
    have : 0 < 4 * (y4 * y4 - ξ * ξ) / (y2 * y3) :=
      div_pos (by nlinarith [hξ.2, c1]) (mul_pos p2 p3)
    linarith
  have hNξ : 0 < Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y2 y3 ξ) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [num1_expand _ _ _ (xrr y2 y3 y4) (xrr y2 y3 ξ), hN, zero_add]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hXξ) c5
  have hpos : 0 < gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
      (xrr y1 y2 y6) y2 y3 ξ := by
    have dξ : 0 < FS.delta_x 4 4 4 (xrr y2 y3 ξ) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      rw [delta_xrr ξ y5 y6 p1 p2 p3]
      exact div_pos (mul_pos (by norm_num) c2) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
    unfold gder
    exact mul_pos (div_pos hNξ (hden _ c3 c4 dξ)) (hK ξ c1)
  have hslope' : (fun x => gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y1 y3 y5) (xrr y1 y2 y6) y2 y3 x) ξ =
      (Flyspeck.taum y1 y2 y3 y4 y5 y6 - Flyspeck.taum y1 y2 y3 y y5 y6) / (y4 - y) := hslope
  have hq : 0 < (Flyspeck.taum y1 y2 y3 y4 y5 y6 - Flyspeck.taum y1 y2 y3 y y5 y6) / (y4 - y) := by
    rw [← hslope']
    exact hpos
  have := (div_pos_iff_of_pos_right (sub_pos.2 hy.2)).1 hq
  linarith

end Kepler.Sample
