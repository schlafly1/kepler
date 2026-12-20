/-
The first half of the main statement, stage 47: a 4-cell that is not a quarter (for
`OXLZLEZ`; Flyspeck `quarter_norm2hh`, `gamma_qx` in `nonlinear/merge_ineq.hl` and
`real_model_gamma_qx` in `packing/OXLZLEZ3.hl`).

* `LeafEnum.four_real`: the data of a block with a 4-cell, in the terms of `f i` and
  `f (i + 1)`.
* `gamma_qx_real`: the inequality of the real numbers.
* `LeafEnum.cc_gamma_qx`: the clause `gamma_qx` of `Oxl.RealModel`.
* `g_qxd_real`, `LeafEnum.cc_g_qxd`: the clause `g_qxd` (Flyspeck `g_qxd`,
  `real_model_g_qxd`).
-/
import KeplerSample.Quarter

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem wt6_pos {y1 : ℝ} (h1 : critY y1) (y2 y3 y4 y5 y6 : ℝ) :
    (0 : ℝ) < (wt6 y1 y2 y3 y4 y5 y6 : ℝ) := by
  have : 1 ≤ wt6 y1 y2 y3 y4 y5 y6 := by
    unfold wt6 wt3
    rw [if_pos h1]
    omega
  exact_mod_cast this

/-- `quarter_norm2hh`. -/
theorem quarter_norm2hh {y1 y2 y3 y4 y5 y6 : ℝ} (h2 : 2 ≤ y2) (h3 : 2 ≤ y3) (h4 : 2 ≤ y4)
    (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h : Flyspeck.norm2hh y1 y2 y3 y4 y5 y6 < (Flyspeck.hplus - Flyspeck.hminus) ^ 2) :
    y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ y4 < 2 * Flyspeck.hminus ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus := by
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  unfold Flyspeck.norm2hh at h
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have c0 : 0 ≤ Flyspeck.hplus - Flyspeck.hminus := by rw [hp]; linarith
  have key : ∀ y : ℝ, 2 ≤ y → (y - 2) ^ 2 < (Flyspeck.hplus - Flyspeck.hminus) ^ 2 →
      y < 2 * Flyspeck.hminus := by
    intro y hy hlt
    by_contra hc
    have h1 : Flyspeck.hplus - Flyspeck.hminus ≤ y - 2 := by rw [hp]; linarith
    have := pow_le_pow_left₀ c0 h1 2
    linarith
  have s1 := sq_nonneg (y1 - Flyspeck.hminus - Flyspeck.hplus)
  have s2 := sq_nonneg (y2 - 2)
  have s3 := sq_nonneg (y3 - 2)
  have s4 := sq_nonneg (y4 - 2)
  have s5 := sq_nonneg (y5 - 2)
  have s6 := sq_nonneg (y6 - 2)
  exact ⟨key y2 h2 (by linarith), key y3 h3 (by linarith), key y4 h4 (by linarith),
    key y5 h5 (by linarith), key y6 h6 (by linarith)⟩

/-- `gamma_qx`. -/
theorem gamma_qx_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (h3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (h4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (h6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hnq : ¬ (y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ y4 < 2 * Flyspeck.hminus ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus)) :
    0 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
        (wt6 y1 y2 y3 y4 y5 y6 : ℝ) + beta6 y1 y2 y3 y4 y5 y6 := by
  have hw := wt6_pos h1 y2 y3 y4 y5 y6
  by_cases hB : y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ critY y4 ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus
  · obtain ⟨s2, s3, c4, s5, s6⟩ := hB
    have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 2 := by
      unfold wt6
      rw [Nat.cast_add, wt3_one h1 s2 s3, wt3_one c4 s5 s6]
      norm_num
    have eb : beta6 y1 y2 y3 y4 y5 y6 = Flyspeck.beta_bump_force_y y1 y2 y3 y4 y5 y6 := by
      unfold beta6 Flyspeck.beta_bump_force_y
      rw [if_pos ⟨h1, s2, s3, c4, s5, s6⟩]
    have r := H.GLFVCVK4a_8328676778 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rw [e, eb]
    rcases r h1 ⟨h2.1, s2.le⟩ ⟨h3.1, s3.le⟩ c4 ⟨h5.1, s5.le⟩ ⟨h6.1, s6.le⟩ with r | r
    · exact r
    · linarith
  · have eb : beta6 y1 y2 y3 y4 y5 y6 = 0 := by
      unfold beta6
      rw [if_neg (fun h => hB ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    have r := H.GLFVCVK4_2477216213 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rw [eb, add_zero]
    rcases r h1 h2 h3 h4 h5 h6 with r | r | r
    · exact div_pos r hw
    · exact absurd (quarter_norm2hh h2.1 h3.1 h4.1 h5.1 h6.1 r) hnq
    · linarith

theorem dih_y_s2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.dih_y y1 y6 y5 y4 y3 y2 = Flyspeck.dih_y y1 y2 y3 y4 y5 y6 := by
  unfold Flyspeck.dih_y
  exact dih_x_s2 _ _ _ _ _ _

theorem dih_y_s3 (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.dih_y y1 y5 y6 y4 y2 y3 = Flyspeck.dih_y y1 y2 y3 y4 y5 y6 :=
  (dih_y_sym _ _ _ _ _ _).symm.trans (dih_y_s2 _ _ _ _ _ _)

/-- The weight and the bump when the edge opposite to the first is not critical and the
other four are short. -/
theorem wt6_one {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : critY y1) (h2 : y2 < 2 * Flyspeck.hminus)
    (h3 : y3 < 2 * Flyspeck.hminus) (h4 : ¬ critY y4) (h5 : y5 < 2 * Flyspeck.hminus)
    (h6 : y6 < 2 * Flyspeck.hminus) (g : ℝ) :
    g / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) + beta6 y1 y2 y3 y4 y5 y6 = g := by
  have n5 : ¬ critY y5 := fun h => by linarith [h.1]
  have n6 : ¬ critY y6 := fun h => by linarith [h.1]
  have e0 : wt3 y4 y5 y6 = 0 := by
    unfold wt3
    rw [if_neg h4, if_neg n5, if_neg n6]
  have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 1 := by
    unfold wt6
    rw [Nat.cast_add, wt3_one h1 h2 h3, e0]
    norm_num
  unfold beta6
  rw [e, if_neg (fun h => h4 h.2.2.2.1)]
  ring

/-- `g_qxd`. -/
theorem g_qxd_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (h3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (h4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (h6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hd : 2.3 < Flyspeck.dih_y y1 y2 y3 y4 y5 y6) :
    0.0057 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
        (wt6 y1 y2 y3 y4 y5 y6 : ℝ) + beta6 y1 y2 y3 y4 y5 y6 := by
  have key : ∀ z2 z3 z5 z6 : ℝ, 2 ≤ z2 ∧ z2 ≤ Flyspeck.sqrt8 → 2 ≤ z3 ∧ z3 ≤ Flyspeck.sqrt8 →
      2 ≤ z5 ∧ z5 ≤ Flyspeck.sqrt8 → 2 ≤ z6 ∧ z6 ≤ Flyspeck.sqrt8 →
      2.3 < Flyspeck.dih_y y1 z2 z3 y4 z5 z6 → z2 < 2 * Flyspeck.hminus := by
    intro z2 z3 z5 z6 a2 a3 a5 a6 hz
    by_contra hc
    have r := H.BIXPCGW_7080972881_a2 y1 z2 z3 y4 z5 z6
    simp only [Flyspeck.ineq] at r
    have := r h1 ⟨not_lt.1 hc, a2.2⟩ a3 h4 a5 a6
    norm_num at this hz
    linarith
  have s2 := key y2 y3 y5 y6 h2 h3 h5 h6 hd
  have s3 := key y3 y2 y6 y5 h3 h2 h6 h5 (by rw [dih_y_sym]; exact hd)
  have s5 := key y5 y6 y2 y3 h5 h6 h2 h3 (by rw [dih_y_s3]; exact hd)
  have s6 := key y6 y5 y3 y2 h6 h5 h3 h2 (by rw [dih_y_s2]; exact hd)
  have n4 : ¬ y4 ≤ 2 * Flyspeck.hplus := by
    intro hc
    have r := H.BIXPCGW_1738910218_a2 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq] at r
    have := r h1 h2 h3 ⟨h4.1, hc⟩ h5 h6
    norm_num at this hd
    linarith
  rw [wt6_one h1 s2 s3 (fun h => n4 h.2) s5 s6]
  have r := H.BIXPCGW_7274157868_a y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at r
  rcases r h1 ⟨h2.1, s2.le⟩ ⟨h3.1, s3.le⟩ ⟨(not_le.1 n4).le, h4.2⟩ ⟨h5.1, s5.le⟩
    ⟨h6.1, s6.le⟩ with r | r
  · norm_num at r ⊢
    exact r
  · norm_num at r hd
    linarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `GG_MCELL_GENERAL`, `c_4_azim_mcell_dih_y`, `MCELL4_DOMAIN`, in the terms of `f i` and
`f (i + 1)`. -/
theorem four_real (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V)
    (hlo : Flyspeck.hminus ≤ hl [u, v]) (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ}
    (h4 : E.cc.four i) :
    E.cc.gg i =
        Flyspeck.gamma4fgcy (dist u v) (dist u (f i)) (dist u (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i)) Flyspeck.lmfun /
          (wt6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
            (dist v (f (i + 1))) (dist v (f i)) : ℝ) +
        beta6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
          (dist v (f (i + 1))) (dist v (f i)) ∧
      E.cc.azim i = Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i)) ∧
      critY (dist u v) ∧
      (2 ≤ dist u (f i) ∧ dist u (f i) ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist u (f (i + 1)) ∧ dist u (f (i + 1)) ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist (f i) (f (i + 1)) ∧ dist (f i) (f (i + 1)) ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist v (f (i + 1)) ∧ dist v (f (i + 1)) ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist v (f i) ∧ dist v (f i) ≤ Flyspeck.sqrt8) ∧
      Flyspeck.rad2_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1)))
        (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) < 2 := by
  have hj := Nat.mod_lt i E.pos
  have h4' : E.four0 (i % n) := h4
  obtain ⟨hb, hh, -, -, -⟩ := E.four_data hP hS hj h4'
  obtain ⟨d2, d3, d4, d5, d6, hrad, -⟩ := four_cell_domain hP hb hh
  have hsum : E.cc.gg i = _ := E.four_sum hP hS hj h4'
  have hang : E.cc.azim i = _ := E.four_angle hP hS hj h4'
  rw [hl_pair] at hlo hhi
  simp only [E.f_mod_succ, E.f_mod] at d2 d3 d4 d5 d6 hrad hsum hang
  exact ⟨hsum, hang, ⟨by linarith, by linarith⟩, ⟨d2.1, d2.2.le⟩, ⟨d3.1, d3.2.le⟩,
    ⟨d4.1, d4.2.le⟩, ⟨d5.1, d5.2.le⟩, ⟨d6.1, d6.2.le⟩, hrad⟩

/-- A 4-cell that is not a quarter has a long edge. -/
theorem qx_unpack (E : LeafEnum V u v n f) {i : ℕ} (hq : Oxl.qx E.cc i) :
    E.cc.four i ∧ ¬ (dist u (f i) < 2 * Flyspeck.hminus ∧
      dist u (f (i + 1)) < 2 * Flyspeck.hminus ∧
      dist (f i) (f (i + 1)) < 2 * Flyspeck.hminus ∧
      dist v (f (i + 1)) < 2 * Flyspeck.hminus ∧ dist v (f i) < 2 * Flyspeck.hminus) := by
  obtain ⟨h4, hnq⟩ := hq
  exact ⟨h4, fun ⟨a, b, c, d, e⟩ => hnq ⟨⟨⟨a, e⟩, ⟨b, d⟩⟩, h4, c⟩⟩

/-- `real_model_gamma_qx`: the clause `gamma_qx` of `Oxl.RealModel`. -/
theorem cc_gamma_qx (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i) : 0 ≤ E.cc.gg i := by
  obtain ⟨h4, hnq⟩ := E.qx_unpack hq
  obtain ⟨hg, -, c1, b2, b3, b4, b5, b6, hr⟩ := E.four_real hP hS hlo hhi h4
  rw [hg]
  exact (gamma_qx_real H c1 b2 b3 b4 b5 b6 hr hnq).le

/-- `real_model_g_qxd`: the clause `g_qxd` of `Oxl.RealModel`. -/
theorem cc_g_qxd (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i)
    (ha : 2.3 < E.cc.azim i) : Oxl.ccEps ≤ E.cc.gg i := by
  obtain ⟨hg, hang, c1, b2, b3, b4, b5, b6, -⟩ := E.four_real hP hS hlo hhi hq.1
  rw [hang] at ha
  rw [hg]
  unfold Oxl.ccEps
  exact (g_qxd_real H c1 b2 b3 b4 b5 b6 ha).le

end LeafEnum

end Kepler.Sample
