/-
The first half of the main statement, stage 48: the clauses `gaz9` and `azim2` of the real
model (for `OXLZLEZ`; Flyspeck `beta_bumpA_lb1`, `gamma_wt` in `nonlinear/merge_ineq.hl` and
`gamma4fgcy_POS`, `real_model_gaz9`, `real_model_azim2` in `packing/OXLZLEZ3.hl`).
-/
import KeplerSample.FourQx

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem bump_nonneg_crit {y : ℝ} (hy : critY y) : 0 ≤ Flyspeck.bump (y / 2) := by
  have hm := Flyspeck.Derive.hminus_lo
  obtain ⟨a, b⟩ := hy
  unfold Flyspeck.bump
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  rw [hp] at b ⊢
  rw [h0]
  have hsq : (y / 2 - 63 / 50) ^ 2 ≤ (6627 / 5000 - 63 / 50 : ℝ) ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  have : (y / 2 - 63 / 50) ^ 2 / (6627 / 5000 - 63 / 50 : ℝ) ^ 2 ≤ 1 :=
    div_le_one_of_le₀ hsq (by positivity)
  linarith

/-- `gamma4fgcy_POS`. -/
theorem gamma4_pos (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (h3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (h4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (h6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hnq : ¬ (y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ y4 < 2 * Flyspeck.hminus ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus)) :
    0 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun := by
  have r := H.GLFVCVK4_2477216213 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  rcases r h1 h2 h3 h4 h5 h6 with r | r | r
  · exact r
  · exact absurd (quarter_norm2hh h2.1 h3.1 h4.1 h5.1 h6.1 r) hnq
  · linarith

/-- `real_model_gaz9`, for six real numbers. -/
theorem gaz9_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus) (h4 : 2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2) :
    0.213849 - 0.119482 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ≤
      Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) +
        beta6 y1 y2 y3 y4 y5 y6 := by
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  have s8 := Flyspeck.Derive.sqrt8_gt
  have big : ∀ {y : ℝ}, 2 ≤ y ∧ y < 2 * Flyspeck.hminus → 2 ≤ y ∧ y ≤ Flyspeck.sqrt8 :=
    fun h => ⟨h.1, by linarith [h.2]⟩
  have hg := gamma4_pos H h1 (big h2) (big h3) ⟨by linarith, h4.2⟩ (big h5) (big h6) hr
    (fun h => by linarith [h.2.2.1, h4.1])
  have r := H.QITNPEA_2134082733 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.beta_bump_lb] at r
  rcases r h1 ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ h4 ⟨h5.1, h5.2.le⟩ ⟨h6.1, h6.2.le⟩ with r | r
  · by_cases c4 : critY y4
    · have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 2 := by
        unfold wt6
        rw [Nat.cast_add, wt3_one h1 h2.2 h3.2, wt3_one c4 h5.2 h6.2]
        norm_num
      have eb : beta6 y1 y2 y3 y4 y5 y6 = Flyspeck.bump (y1 / 2) - Flyspeck.bump (y4 / 2) := by
        unfold beta6
        rw [if_pos ⟨h1, h2.2, h3.2, c4, h5.2, h6.2⟩]
      have b1 := bump_nonneg_crit h1
      have b2 := bump_le (y4 / 2)
      rw [e, eb]
      norm_num at r ⊢
      linarith
    · rw [wt6_one h1 h2.2 h3.2 c4 h5.2 h6.2]
      norm_num at r ⊢
      linarith
  · linarith

/-- `real_model_azim2`, for six real numbers. -/
theorem azim2_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus) (h4 : 2 * Flyspeck.hplus < y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2) :
    0.00457511 + 0.00609451 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ≤
      Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) +
        beta6 y1 y2 y3 y4 y5 y6 := by
  rw [wt6_one h1 h2.2 h3.2 (fun h => by linarith [h.2, h4.1]) h5.2 h6.2]
  have r := H.QITNPEA_9939613598 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  rcases r h1 ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ ⟨h4.1.le, h4.2⟩ ⟨h5.1, h5.2.le⟩
    ⟨h6.1, h6.2.le⟩ with r | r
  · norm_num at r ⊢
    linarith
  · linarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `real_model_gaz9`: the clause `gaz9` of `Oxl.RealModel`. -/
theorem cc_gaz9 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i)
    (hs : Oxl.hassmall E.cc i) : 0.213849 - 0.119482 * E.cc.azim i ≤ E.cc.gg i := by
  obtain ⟨h4, hnq⟩ := E.qx_unpack hq
  obtain ⟨hg, hang, c1, b2, b3, b4, b5, b6, hr⟩ := E.four_real hP hS hlo hhi h4
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hs
  have n4 : 2 * Flyspeck.hminus ≤ dist (f i) (f (i + 1)) := by
    by_contra hc
    exact hnq ⟨a1, a3, not_le.1 hc, a4, a2⟩
  rw [hg, hang]
  exact gaz9_real H c1 ⟨b2.1, a1⟩ ⟨b3.1, a3⟩ ⟨n4, b4.2⟩ ⟨b5.1, a4⟩ ⟨b6.1, a2⟩ hr

/-- `real_model_azim2`: the clause `azim2` of `Oxl.RealModel`. -/
theorem cc_azim2 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i)
    (hs : Oxl.hassmall E.cc i) (hsup : E.cc.supercrit i) :
    0.00457511 + 0.00609451 * E.cc.azim i ≤ E.cc.gg i := by
  obtain ⟨hg, hang, c1, b2, b3, b4, b5, b6, hr⟩ := E.four_real hP hS hlo hhi hq.1
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hs
  rw [hg, hang]
  exact azim2_real H c1 ⟨b2.1, a1⟩ ⟨b3.1, a3⟩ ⟨hsup, b4.2⟩ ⟨b5.1, a4⟩ ⟨b6.1, a2⟩ hr

end LeafEnum

end Kepler.Sample
