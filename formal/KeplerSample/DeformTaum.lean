/-
Sample port: the first derivative test for `taum` (`FIRST_DERIVATIVE_TEST_TAUM`,
`LEMMA_4828966562` of `local/OCBICBY.hl`), in the form used by the deformations of a minimizer
(`local/CUXVZOZ.hl`).

* `taum_gsum`: `taum` in the variables `xrr`, for a simplex that is not flat.
* `taum_edge_decr`: by the inequality `4828966562`, `taum` becomes smaller when the fourth
  length, in `[2, 2.52]`, is made a little smaller, if the fifth length is at most `3.01` and
  the sixth is at least `3`.  Only the derivative at the point is used.
-/
import KeplerSample.Lflacku

namespace Kepler.Sample
open Set Function Real Filter Topology

/-- A function with a positive derivative is smaller just before the point. -/
theorem lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hpos : 0 < f') :
    ∃ ε > 0, ∀ y, x - ε < y → y < x → f y < f x := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, H⟩ := h
  refine ⟨ε, hε, fun y h1 h2 => ?_⟩
  have hs := H (show dist y x < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    (show y ∈ ({x}ᶜ : Set ℝ) from ne_of_lt h2)
  rw [slope_def_field] at hs
  have hneg : y - x < 0 := by linarith
  by_contra hcon
  have : (f y - f x) / (y - x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
  linarith

theorem xrr_bounds2 {a b c : ℝ} (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 2 ≤ c) : (2 / Flyspeck.h0) ^ 2 ≤ xrr a b c ∧ xrr a b c ≤ c ^ 2 := by
  have pa : 0 < a := by linarith [ba.1]
  have pb : 0 < b := by linarith [bb.1]
  have e : xrr a b c = 4 * (c * c - (a - b) ^ 2) / (a * b) := by
    unfold xrr
    field_simp
    ring
  have hl : (2 / Flyspeck.h0 : ℝ) ^ 2 = 10000 / 3969 := by unfold Flyspeck.h0; norm_num
  rw [e, hl]
  constructor
  · rw [le_div_iff₀ (mul_pos pa pb)]
    nlinarith [mul_nonneg (sub_nonneg.2 ba.2) (sub_nonneg.2 bb.2),
      mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 ba.2),
      mul_nonneg (sub_nonneg.2 bb.1) (sub_nonneg.2 bb.2),
      mul_nonneg (sub_nonneg.2 bc) (show (0 : ℝ) ≤ c + 2 by linarith)]
  · rw [div_le_iff₀ (mul_pos pa pb)]
    nlinarith [mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 bb.1), sq_nonneg (a - b),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 bb.1)) (sq_nonneg c),
      mul_nonneg (sub_nonneg.2 ba.1) (sq_nonneg c), mul_nonneg (sub_nonneg.2 bb.1) (sq_nonneg c)]

theorem xrr_diag_lo {a b c : ℝ} (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 3 ≤ c) : (119 / 50 : ℝ) ^ 2 ≤ xrr a b c := by
  have pa : 0 < a := by linarith [ba.1]
  have pb : 0 < b := by linarith [bb.1]
  have e : xrr a b c = 4 * (c * c - (a - b) ^ 2) / (a * b) := by
    unfold xrr
    field_simp
    ring
  rw [e, le_div_iff₀ (mul_pos pa pb)]
  nlinarith [mul_nonneg (sub_nonneg.2 ba.2) (sub_nonneg.2 bb.2),
    mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 ba.2),
    mul_nonneg (sub_nonneg.2 bb.1) (sub_nonneg.2 bb.2),
    mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 bb.2),
    mul_nonneg (sub_nonneg.2 ba.2) (sub_nonneg.2 bb.1),
    mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 bb.1),
    mul_nonneg (sub_nonneg.2 bc) (show (0 : ℝ) ≤ c + 3 by linarith)]

/-- `taum_compose_xrr`, for a simplex that is not flat. -/
theorem taum_gsum {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2) (p3 : 0 < y3)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.taum y1 y2 y3 y4 y5 y6 =
      gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5) (xrr y1 y2 y6)
        (xrr y2 y3 y4) - (1 + Flyspeck.const1) * π := by
  have hd2 : 0 < FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
    have : FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) =
        FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold FS.delta_x; ring
    rw [this]
    exact hd
  have hd3 : 0 < FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
    have : FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
        FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold FS.delta_x; ring
    rw [this]
    exact hd
  unfold gsum
  rw [taum_eq_rho, Flyspeck.Derive.dih_y_eq p1 hd, Flyspeck.Derive.dih_y_eq p2 hd2,
    Flyspeck.Derive.dih_y_eq p3 hd3, dih_xrr p1 p2 p3 hd, dih_xrr p2 p3 p1 hd2,
    dih_xrr p3 p1 p2 hd3, xrr_sym y3 y1 y5, xrr_sym y2 y1 y6, xrr_sym y3 y2 y4]

/-- `LEMMA_4828966562`, at a point: `taum` is smaller for a smaller fourth length. -/
theorem taum_edge_decr (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (b5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (b6 : 3 ≤ y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    ∃ ε > 0, ∀ y, y4 - ε < y → y < y4 →
      Flyspeck.taum y1 y2 y3 y y5 y6 < Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  obtain ⟨x4l, x4u⟩ := xrr_bounds2 b2 b3 b4.1
  obtain ⟨x5l, x5u⟩ := xrr_bounds2 b1 b3 b5.1
  have x6l := xrr_diag_lo b1 b2 b6
  have hlow : (2 / Flyspeck.h0 : ℝ) ^ 2 = 10000 / 3969 := by unfold Flyspeck.h0; norm_num
  rw [hlow] at x4l x5l
  have x4u' : xrr y2 y3 y4 ≤ (63 / 25) ^ 2 := le_trans x4u (by nlinarith [b4.1, b4.2])
  have x5u' : xrr y1 y3 y5 ≤ (301 / 100) ^ 2 := le_trans x5u (by nlinarith [b5.1, b5.2])
  have hδ : 0 < FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_xrr y4 y5 y6 p1 p2 p3]
    exact div_pos (mul_pos (by norm_num) hd) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
  have x6u : xrr y1 y2 y6 < 16 := by
    have id : 16 * FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) +
        FS.delta_x4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) ^ 2 =
        xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * (xrr y1 y2 y6 * (16 - xrr y1 y2 y6)) := by
      unfold FS.delta_x FS.delta_x4; ring
    have hp : 0 < xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * (xrr y1 y2 y6 * (16 - xrr y1 y2 y6)) := by
      rw [← id]
      positivity
    have h5 : 0 < xrr y1 y3 y5 * (16 - xrr y1 y3 y5) :=
      mul_pos (by linarith) (by norm_num at x5u'; linarith)
    have h6 := (mul_pos_iff_of_pos_left h5).1 hp
    have := (mul_pos_iff_of_pos_left (show 0 < xrr y1 y2 y6 by norm_num at x6l; linarith)).1 h6
    linarith
  have hnum : 0 < Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    have key := tm.i4828966562 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) (Flyspeck.rho y1)
      (Flyspeck.rho y2) (Flyspeck.rho y3)
    simp only [Flyspeck.r_4828966562, Flyspeck.ineq] at key
    rw [two_h0_eq, hlow] at key
    exact key (rho_std b1) (rho_std b2) (rho_std b3) ⟨x4l, x4u'⟩ ⟨x5l, x5u'⟩ ⟨x6l, x6u.le⟩
  have dX : HasDerivAt (fun y => xrr y2 y3 y) (2 * (4 / (y2 * y3)) * y4 + 0) y4 :=
    hasDerivAt_quad (4 / (y2 * y3)) 0 (8 - 4 * (y2 * y2 + y3 * y3) / (y2 * y3)) y4
      (fun x => by unfold xrr; field_simp; ring)
  have x4lt : xrr y2 y3 y4 < 16 := by norm_num at x4u'; linarith
  have x5lt : xrr y1 y3 y5 < 16 := by norm_num at x5u'; linarith
  have hG := HasDerivAt.comp y4 (gsum_deriv (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
    (show 0 < xrr y2 y3 y4 by linarith) x4lt (show 0 < xrr y1 y3 y5 by linarith) x5lt
    (show 0 < xrr y1 y2 y6 by norm_num at x6l; linarith) x6u hδ) dX
  have hcont : Continuous fun y : ℝ =>
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y * y) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    fun_prop
  have hev : (fun y => Flyspeck.taum y1 y2 y3 y y5 y6) =ᶠ[𝓝 y4]
      fun y => (gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
        (xrr y1 y2 y6) ∘ fun y => xrr y2 y3 y) y - (1 + Flyspeck.const1) * π := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hd)] with y hy
    exact taum_gsum p1 p2 p3 hy
  have hF := (hG.sub_const ((1 + Flyspeck.const1) * π)).congr_of_eventuallyEq hev
  refine lt_of_hasDerivAt_pos hF ?_
  have hden : 0 < 2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4) *
      √(FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) :=
    mul_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith)) (Real.sqrt_pos.2 hδ)
  have hK : 0 < 2 * (4 / (y2 * y3)) * y4 + 0 := by
    have : 0 < 4 / (y2 * y3) := div_pos (by norm_num) (mul_pos p2 p3)
    nlinarith [mul_pos this p4]
  exact mul_pos (div_pos hnum hden) hK

end Kepler.Sample
