/-
The first half of the main statement, stage 50: a 4-cell next to a 3-cell (for `OXLZLEZ`;
Flyspeck `g_quqya_g_quqyb`, `gamma10_gamma11` in `nonlinear/merge_ineq.hl` and
`real_model_quqy`, `real_model_quqy_sym`, `real_model_gamma10`, `real_model_gamma11` in
`packing/OXLZLEZ3.hl`).

Flyspeck derives the sign of the term of the 3-cell from inequalities; here it is taken
from `cellA_term`, `cellB_term`.
-/
import KeplerSample.FourQx3

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `g_quqya_g_quqyb`. -/
theorem quqy_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus) (h4 : 2 ≤ y4 ∧ y4 < 2 * Flyspeck.hminus)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hg : 0 ≤ Flyspeck.gamma3f y1 y2 y6 Flyspeck.sqrt2 Flyspeck.lmfun) :
    0 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun +
      Flyspeck.gamma3f y1 y2 y6 Flyspeck.sqrt2 Flyspeck.lmfun := by
  by_cases he : Flyspeck.eta_y y1 y2 y6 ^ 2 < (67 / 50 : ℝ) ^ 2
  · have r := H.FHBVYXZ_b y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rcases r h1 ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ ⟨h4.1, h4.2.le⟩ ⟨h5.1, h5.2.le⟩
      ⟨h6.1, h6.2.le⟩ with r | r | r
    · linarith
    · linarith
    · linarith
  · have r := H.FHBVYXZ_a y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rcases r h1 ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ ⟨h4.1, h4.2.le⟩ ⟨h5.1, h5.2.le⟩
      ⟨h6.1, h6.2.le⟩ with r | r | r
    · linarith
    · linarith
    · exact absurd r he

theorem delta_x_s1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.delta_x x1 x3 x2 x4 x6 x5 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
  unfold FS.delta_x
  ring

/-- `g_quqya_g_quqyb`, for the other leaf. -/
theorem quqy_real' (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus) (h4 : 2 ≤ y4 ∧ y4 < 2 * Flyspeck.hminus)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hg : 0 ≤ Flyspeck.gamma3f y1 y3 y5 Flyspeck.sqrt2 Flyspeck.lmfun) :
    0 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun +
      Flyspeck.gamma3f y1 y3 y5 Flyspeck.sqrt2 Flyspeck.lmfun := by
  have hm := Flyspeck.Derive.hminus_lo
  have p1 : 0 < y1 := by linarith [h1.1]
  have := quqy_real H h1 h3 h2 h4 h6 h5 (by rw [rad2_x_s1]; exact hr) hg
  rw [gamma4_sym2 _ p1 (by linarith [h2.1]) (by linarith [h3.1]) (by linarith [h4.1])
    (by linarith [h5.1]) (by linarith [h6.1]) hd] at this
  exact this

/-- The first step of `gamma10_gamma11`. -/
theorem gamma10_step (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus)
    (h4 : 2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hg : 0 ≤ Flyspeck.gamma3f y1 y2 y6 Flyspeck.sqrt2 Flyspeck.lmfun) :
    0.0057 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_lb + Flyspeck.gamma3f y1 y2 y6 Flyspeck.sqrt2 Flyspeck.lmfun := by
  have e57 : (0.0057 : ℝ) = 57 / 10000 := by norm_num
  rw [e57]
  by_cases he : Flyspeck.eta_y y1 y2 y6 ^ 2 < (67 / 50 : ℝ) ^ 2
  · have r := H.QITNPEA_5400790175_b y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rcases r h1 ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ h4 ⟨h5.1, h5.2.le⟩
      ⟨h6.1, h6.2.le⟩ with r | r | r
    · linarith
    · linarith
    · linarith
  · have r := H.QITNPEA_5400790175_a y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rcases r h1 ⟨h2.1, h2.2.le⟩ ⟨h3.1, h3.2.le⟩ h4 ⟨h5.1, h5.2.le⟩
      ⟨h6.1, h6.2.le⟩ with r | r | r
    · linarith
    · linarith
    · exact absurd r he

/-- `gamma_wt` with `beta_bumpA_lb1`: the weight is at most 2 and the bump is at least
`beta_bump_lb`. -/
theorem four_lb (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus)
    (h4 : 2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2) :
    Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / 2 + Flyspeck.beta_bump_lb ≤
      Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) +
        beta6 y1 y2 y3 y4 y5 y6 := by
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  have s8 := Flyspeck.Derive.sqrt8_gt
  have big : ∀ {y : ℝ}, 2 ≤ y ∧ y < 2 * Flyspeck.hminus → 2 ≤ y ∧ y ≤ Flyspeck.sqrt8 :=
    fun h => ⟨h.1, by linarith [h.2]⟩
  have hg := gamma4_pos H h1 (big h2) (big h3) ⟨by linarith, h4.2⟩ (big h5) (big h6) hr
    (fun h => by linarith [h.2.2.1, h4.1])
  have hlb : Flyspeck.beta_bump_lb = -(1 / 200) := by
    unfold Flyspeck.beta_bump_lb
    norm_num
  rw [hlb]
  by_cases c4 : critY y4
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
    linarith
  · rw [wt6_one h1 h2.2 h3.2 c4 h5.2 h6.2]
    linarith

/-- `gamma10_gamma11`. -/
theorem gamma10_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus)
    (h4 : 2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hg : 0 ≤ Flyspeck.gamma3f y1 y2 y6 Flyspeck.sqrt2 Flyspeck.lmfun) :
    0.0057 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
        (wt6 y1 y2 y3 y4 y5 y6 : ℝ) + beta6 y1 y2 y3 y4 y5 y6 +
      Flyspeck.gamma3f y1 y2 y6 Flyspeck.sqrt2 Flyspeck.lmfun := by
  have a := gamma10_step H h1 h2 h3 h4 h5 h6 hr hg
  have b := four_lb H h1 h2 h3 h4 h5 h6 hr
  linarith

/-- `gamma10_gamma11`, for the other leaf. -/
theorem gamma10_real' (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 ≤ y3 ∧ y3 < 2 * Flyspeck.hminus)
    (h4 : 2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hg : 0 ≤ Flyspeck.gamma3f y1 y3 y5 Flyspeck.sqrt2 Flyspeck.lmfun) :
    0.0057 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
        (wt6 y1 y2 y3 y4 y5 y6 : ℝ) + beta6 y1 y2 y3 y4 y5 y6 +
      Flyspeck.gamma3f y1 y3 y5 Flyspeck.sqrt2 Flyspeck.lmfun := by
  have hm := Flyspeck.Derive.hminus_lo
  have s8 := Flyspeck.Derive.sqrt8_nonneg
  have p1 : 0 < y1 := by linarith [h1.1]
  have a := gamma10_step H h1 h3 h2 h4 h6 h5 (by rw [rad2_x_s1]; exact hr) hg
  rw [gamma4_sym2 _ p1 (by linarith [h2.1]) (by linarith [h3.1]) (by linarith [h4.1])
    (by linarith [h5.1]) (by linarith [h6.1]) hd] at a
  have b := four_lb H h1 h2 h3 h4 h5 h6 hr
  linarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `mcell3_gammaX_gamma3f` with `critical_weight1a`: the term of the first 3-cell at a
leaf with short edges. -/
theorem g3a_small (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {j : ℕ} (hq : Oxl.qy E.cc j)
    (su : dist u (f j) < 2 * Flyspeck.hminus) (sv : dist v (f j) < 2 * Flyspeck.hminus) :
    E.cc.gg3a j = Flyspeck.gamma3f (dist u v) (dist u (f j)) (dist v (f j)) Flyspeck.sqrt2
        Flyspeck.lmfun ∧ 0 ≤ E.cc.gg3a j := by
  have hj := Nat.mod_lt j E.pos
  have h4 : ¬ E.four0 (j % n) := hq
  obtain ⟨h0, e⟩ := E.cellA_term H hP hS hj h4
  obtain ⟨e2, -⟩ := E.cellA_explicit H hP hS hj h4
  rw [hl_pair] at hlo hhi
  have c1 : critY (dist u v) := ⟨by linarith, by linarith⟩
  rw [E.f_mod] at e2
  rw [wt3_one c1 su sv, div_one] at e2
  refine ⟨?_, h0⟩
  show gammaX V (E.cellA (j % n)) lmfun * criticalWeight V (E.cellA (j % n)) = _
  rw [← e, e2]

/-- `mcell3_gammaXb_gamma3f` with `critical_weight1b`. -/
theorem g3b_small (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {j : ℕ} (hq : Oxl.qy E.cc j)
    (su : dist u (f (j + 1)) < 2 * Flyspeck.hminus)
    (sv : dist v (f (j + 1)) < 2 * Flyspeck.hminus) :
    E.cc.gg3b j = Flyspeck.gamma3f (dist u v) (dist u (f (j + 1))) (dist v (f (j + 1)))
        Flyspeck.sqrt2 Flyspeck.lmfun ∧ 0 ≤ E.cc.gg3b j := by
  have hj := Nat.mod_lt j E.pos
  have h4 : ¬ E.four0 (j % n) := hq
  obtain ⟨h0, e⟩ := E.cellB_term H hP hS hj h4
  obtain ⟨e2, -⟩ := E.cellB_explicit H hP hS hj h4
  rw [hl_pair] at hlo hhi
  have c1 : critY (dist u v) := ⟨by linarith, by linarith⟩
  rw [E.f_mod_succ] at e2
  rw [wt3_one c1 su sv, div_one] at e2
  refine ⟨?_, h0⟩
  show gammaX V (E.cellB (j % n)) lmfun * criticalWeight V (E.cellB (j % n)) = _
  rw [← e, e2]

/-- `real_model_quqy`: the clause `quqy` of `Oxl.RealModel`. -/
theorem cc_quqy (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i)
    (hy : Oxl.qy E.cc (i + 1)) : 0 ≤ E.cc.gg i + E.cc.gg3a (i + 1) := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h4, hs⟩ := hq
  obtain ⟨hg, -, c1, d2, d3, d4, d5, d6, hr⟩ := E.four_real hP hS hlo hhi h4
  have hd := E.four_delta hP hS h4
  obtain ⟨e3, h3⟩ := E.g3a_small H hP hS hlo hhi hy b1 b2
  rw [quarter_eval _ c1 a1 b1 hs b2 a2] at hg
  rw [e3] at h3 ⊢
  rw [hg]
  exact quqy_real' H c1 ⟨d2.1, a1⟩ ⟨d3.1, b1⟩ ⟨d4.1, hs⟩ ⟨d5.1, b2⟩ ⟨d6.1, a2⟩ hr hd h3

/-- `real_model_quqy_sym`: the clause `quqy'` of `Oxl.RealModel`. -/
theorem cc_quqy' (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc (i + 1))
    (hy : Oxl.qy E.cc i) : 0 ≤ E.cc.gg3b i + E.cc.gg (i + 1) := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h4, hs⟩ := hq
  obtain ⟨hg, -, c1, d2, d3, d4, d5, d6, hr⟩ := E.four_real hP hS hlo hhi h4
  obtain ⟨e3, h3⟩ := E.g3b_small H hP hS hlo hhi hy a1 a2
  rw [quarter_eval _ c1 a1 b1 hs b2 a2] at hg
  rw [e3] at h3 ⊢
  rw [hg, add_comm]
  exact quqy_real H c1 ⟨d2.1, a1⟩ ⟨d3.1, b1⟩ ⟨d4.1, hs⟩ ⟨d5.1, b2⟩ ⟨d6.1, a2⟩ hr h3

/-- `real_model_gamma10`: the clause `gamma10` of `Oxl.RealModel`. -/
theorem cc_gamma10 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i)
    (hs : Oxl.hassmall E.cc i) (hy : Oxl.qy E.cc (i + 1)) :
    Oxl.ccEps ≤ E.cc.gg i + E.cc.gg3a (i + 1) := by
  obtain ⟨h4, hnq⟩ := E.qx_unpack hq
  obtain ⟨hg, -, c1, d2, d3, d4, d5, d6, hr⟩ := E.four_real hP hS hlo hhi h4
  have hd := E.four_delta hP hS h4
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hs
  have n4 : 2 * Flyspeck.hminus ≤ dist (f i) (f (i + 1)) := by
    by_contra hc
    exact hnq ⟨a1, b1, not_le.1 hc, b2, a2⟩
  obtain ⟨e3, h3⟩ := E.g3a_small H hP hS hlo hhi hy b1 b2
  rw [e3] at h3 ⊢
  rw [hg]
  unfold Oxl.ccEps
  exact gamma10_real' H c1 ⟨d2.1, a1⟩ ⟨d3.1, b1⟩ ⟨n4, d4.2⟩ ⟨d5.1, b2⟩ ⟨d6.1, a2⟩ hr hd h3

/-- `real_model_gamma11`: the clause `gamma11` of `Oxl.RealModel`. -/
theorem cc_gamma11 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc (i + 1))
    (hs : Oxl.hassmall E.cc (i + 1)) (hy : Oxl.qy E.cc i) :
    Oxl.ccEps ≤ E.cc.gg3b i + E.cc.gg (i + 1) := by
  obtain ⟨h4, hnq⟩ := E.qx_unpack hq
  obtain ⟨hg, -, c1, d2, d3, d4, d5, d6, hr⟩ := E.four_real hP hS hlo hhi h4
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hs
  have n4 : 2 * Flyspeck.hminus ≤ dist (f (i + 1)) (f (i + 1 + 1)) := by
    by_contra hc
    exact hnq ⟨a1, b1, not_le.1 hc, b2, a2⟩
  obtain ⟨e3, h3⟩ := E.g3b_small H hP hS hlo hhi hy a1 a2
  rw [e3] at h3 ⊢
  rw [hg, add_comm]
  unfold Oxl.ccEps
  exact gamma10_real H c1 ⟨d2.1, a1⟩ ⟨d3.1, b1⟩ ⟨n4, d4.2⟩ ⟨d5.1, b2⟩ ⟨d6.1, a2⟩ hr h3

end LeafEnum

end Kepler.Sample
