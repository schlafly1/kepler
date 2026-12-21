/-
The first half of the main statement, stage 51: the clause `ztg4` of the real model (for
`OXLZLEZ`; Flyspeck `REAL_WLOG_SIMPLEX_LEMMA2_LE`, `ineq_approxA_ztg4`, `beta_bumpA_lb0`,
`gamma_wt`, `gamma_wte`, `ztg4` in `nonlinear/merge_ineq.hl` and `real_model_ztg4` in
`packing/OXLZLEZ3.hl`).

* `ztg_case`: one of the 16 records `ZTGIJCF4 a b c d 1821661595` gives the inequality,
  when its weight bounds the weight count and its multiple of `beta_bump_lb` bounds the
  bump.
* `ztg4_core`: the inequality when `y2` is the least of `y2`, `y3`, `y5`, `y6`.
* `ztg4_real`: the inequality, by the symmetries.
* `LeafEnum.cc_ztg4`: the clause.
-/
import KeplerSample.FourQy

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The statement of `ztg4`. -/
def ztgP (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  Flyspeck.a_spine5 + Flyspeck.b_spine5 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 <
    Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) +
      beta6 y1 y2 y3 y4 y5 y6

theorem beta6_s1 (y1 y2 y3 y4 y5 y6 : ℝ) :
    beta6 y1 y3 y2 y4 y6 y5 = beta6 y1 y2 y3 y4 y5 y6 := by
  unfold beta6
  by_cases h : critY y1 ∧ y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ critY y4 ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus
  · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩]
  · rw [if_neg h, if_neg (fun k => h ⟨k.1, k.2.2.1, k.2.1, k.2.2.2.1, k.2.2.2.2.2,
      k.2.2.2.2.1⟩)]

theorem beta6_s2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    beta6 y1 y6 y5 y4 y3 y2 = beta6 y1 y2 y3 y4 y5 y6 := by
  unfold beta6
  by_cases h : critY y1 ∧ y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ critY y4 ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus
  · rw [if_pos h, if_pos ⟨h.1, h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.1⟩]
  · rw [if_neg h, if_neg (fun k => h ⟨k.1, k.2.2.2.2.2, k.2.2.2.2.1, k.2.2.2.1, k.2.2.1,
      k.2.1⟩)]

theorem delta_x_s2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.delta_x x1 x6 x5 x4 x3 x2 = FS.delta_x x1 x2 x3 x4 x5 x6 := by
  unfold FS.delta_x
  ring

theorem ztgP_s1 {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2) (p3 : 0 < y3)
    (p4 : 0 < y4) (p5 : 0 < y5) (p6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (h : ztgP y1 y3 y2 y4 y6 y5) : ztgP y1 y2 y3 y4 y5 y6 := by
  unfold ztgP at h ⊢
  rw [gamma4_sym2 _ p1 p2 p3 p4 p5 p6 hd, wt6_s1, beta6_s1, dih_y_sym] at h
  exact h

theorem ztgP_s2 {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2) (p3 : 0 < y3)
    (p4 : 0 < y4) (p5 : 0 < y5) (p6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (h : ztgP y1 y6 y5 y4 y3 y2) : ztgP y1 y2 y3 y4 y5 y6 := by
  unfold ztgP at h ⊢
  rw [gamma4_sym4 _ p1 p2 p3 p4 p5 p6 hd, wt6_s2, beta6_s2, dih_y_s2] at h
  exact h

/-- The weight count is at most one more than the number of the edges that can be
critical. -/
theorem wt6_le {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : critY y1) (h2 : y2 < 2 * Flyspeck.hminus)
    {k3 k4 k5 k6 : ℕ} (c3 : critY y3 → 1 ≤ k3) (c4 : critY y4 → 1 ≤ k4)
    (c5 : critY y5 → 1 ≤ k5) (c6 : critY y6 → 1 ≤ k6) :
    wt6 y1 y2 y3 y4 y5 y6 ≤ 1 + k3 + k4 + k5 + k6 := by
  classical
  have n2 : ¬ critY y2 := fun h => by linarith [h.1]
  have e : ∀ (y : ℝ) (k : ℕ), (critY y → 1 ≤ k) → wt3 y y2 y2 ≤ k := by
    intro y k h
    unfold wt3
    rw [if_neg n2]
    by_cases c : critY y
    · rw [if_pos c]
      exact h c
    · rw [if_neg c]
      exact Nat.zero_le _
  have s : wt6 y1 y2 y3 y4 y5 y6 =
      1 + wt3 y3 y2 y2 + wt3 y4 y2 y2 + wt3 y5 y2 y2 + wt3 y6 y2 y2 := by
    unfold wt6 wt3
    rw [if_pos h1, if_neg n2]
    ring
  have a3 := e y3 k3 c3
  have a4 := e y4 k4 c4
  have a5 := e y5 k5 c5
  have a6 := e y6 k6 c6
  omega

/-- `ineq_approxA_ztg4` with `gamma_wt`, `gamma_wte`, `beta_bumpA_lb0`, `beta_bumpA_lb1`. -/
theorem ztg_case (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (b3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8) (b4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (b5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8) (b6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (k3 k4 k5 k6 : ℕ) (μ K : ℝ) (c3 : critY y3 → 1 ≤ k3) (c4 : critY y4 → 1 ≤ k4)
    (c5 : critY y5 → 1 ≤ k5) (c6 : critY y6 → 1 ≤ k6)
    (hK : K = ((1 + k3 + k4 + k5 + k6 : ℕ) : ℝ))
    (hg : (y3 < 2 * Flyspeck.hminus ∧ y4 < 2 * Flyspeck.hminus ∧ y5 < 2 * Flyspeck.hminus ∧
        y6 < 2 * Flyspeck.hminus ∧ k3 + k4 + k5 + k6 = 0) ∨
      ¬ (y3 < 2 * Flyspeck.hminus ∧ y4 < 2 * Flyspeck.hminus ∧ y5 < 2 * Flyspeck.hminus ∧
        y6 < 2 * Flyspeck.hminus))
    (hμ : (μ = 0 ∧ (y4 < 2 * Flyspeck.hminus ∨ 2 * Flyspeck.hminus ≤ y3 ∨
        2 * Flyspeck.hminus ≤ y5 ∨ 2 * Flyspeck.hminus ≤ y6)) ∨ μ = 1)
    (r : Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / K + μ * Flyspeck.beta_bump_lb >
        Flyspeck.a_spine5 + Flyspeck.b_spine5 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ∨
      Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) > 2) :
    ztgP y1 y2 y3 y4 y5 y6 := by
  unfold ztgP
  have hm' := Flyspeck.Derive.hminus_hi
  have s8 := Flyspeck.Derive.sqrt8_gt
  rcases r with r | r
  swap
  · linarith
  have hw0 := wt6_pos h1 y2 y3 y4 y5 y6
  have hwt : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) ≤ K := by
    rw [hK]
    exact_mod_cast wt6_le h1 h2.2 c3 c4 c5 c6
  have hgw : Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / K ≤
      Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) := by
    rcases hg with ⟨s3, s4, s5, s6, hk⟩ | hn
    · have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 1 := by
        unfold wt6
        rw [Nat.cast_add, wt3_one h1 h2.2 s3, wt3_zero s4 s5 s6]
        norm_num
      have e' : 1 + k3 + k4 + k5 + k6 = 1 := by omega
      rw [hK, e', e, Nat.cast_one]
    · have hgp := gamma4_pos H h1 ⟨h2.1, by linarith [h2.2]⟩ b3 b4 b5 b6 hr
        (fun h => hn ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      exact div_le_div_of_nonneg_left hgp.le hw0 hwt
  have hlb : Flyspeck.beta_bump_lb = -(1 / 200) := by
    unfold Flyspeck.beta_bump_lb
    norm_num
  have hb : μ * Flyspeck.beta_bump_lb ≤ beta6 y1 y2 y3 y4 y5 y6 := by
    rcases hμ with ⟨rfl, h⟩ | rfl
    · have : beta6 y1 y2 y3 y4 y5 y6 = 0 := by
        unfold beta6
        rw [if_neg]
        intro hc
        rcases h with h | h | h | h
        · linarith [hc.2.2.2.1.1]
        · linarith [hc.2.2.1]
        · linarith [hc.2.2.2.2.1]
        · linarith [hc.2.2.2.2.2]
      rw [this, zero_mul]
    · rw [hlb, one_mul]
      unfold beta6
      by_cases hc : critY y1 ∧ y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ critY y4 ∧
          y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus
      · rw [if_pos hc]
        have b1 := bump_nonneg_crit h1
        have b2 := bump_le (y4 / 2)
        linarith
      · rw [if_neg hc]
        norm_num
  linarith

/-- `ztg4`, when `y2` is the least of `y2`, `y3`, `y5`, `y6`. -/
theorem ztg4_core (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (b2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (b3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (b4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (b5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (b6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (m3 : y2 ≤ y3) (m5 : y2 ≤ y5) (m6 : y2 ≤ y6) : ztgP y1 y2 y3 y4 y5 y6 := by
  have s2 : y2 < 2 * Flyspeck.hminus := by
    by_contra hc
    push Not at hc
    have r := H.MKFKQWU y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    have := r h1 ⟨hc, b2.2⟩ ⟨by linarith, b3.2⟩ b4 ⟨by linarith, b5.2⟩ ⟨by linarith, b6.2⟩
    linarith
  have h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus := ⟨b2.1, s2⟩
  rcases lt_or_ge y3 (2 * Flyspeck.hminus) with q3 | q3 <;>
  rcases lt_or_ge y4 (2 * Flyspeck.hminus) with q4 | q4 <;>
  rcases lt_or_ge y5 (2 * Flyspeck.hminus) with q5 | q5 <;>
  rcases lt_or_ge y6 (2 * Flyspeck.hminus) with q6 | q6
  · have r := H.ZTGIJCF4_0_0_0_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 0 0 0 0 1
      (fun c => absurd c.1 (not_le.2 q3)) (fun c => absurd c.1 (not_le.2 q4))
      (fun c => absurd c.1 (not_le.2 q5)) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inl ⟨q3, q4, q5, q6, rfl⟩)
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨b4.1, q4.le⟩ ⟨b5.1, q5.le⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_0_0_0_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 0 0 1 0 2
      (fun c => absurd c.1 (not_le.2 q3)) (fun c => absurd c.1 (not_le.2 q4))
      (fun c => absurd c.1 (not_le.2 q5)) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨b4.1, q4.le⟩ ⟨b5.1, q5.le⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_0_0_1_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 0 1 0 0 2
      (fun c => absurd c.1 (not_le.2 q3)) (fun c => absurd c.1 (not_le.2 q4))
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨b4.1, q4.le⟩ ⟨q5, b5.2⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_0_0_1_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 0 1 1 0 3
      (fun c => absurd c.1 (not_le.2 q3)) (fun c => absurd c.1 (not_le.2 q4))
      (fun _ => le_rfl) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨b4.1, q4.le⟩ ⟨q5, b5.2⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_0_1_0_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 1 0 0 1 2
      (fun c => absurd c.1 (not_le.2 q3)) (fun _ => le_rfl)
      (fun c => absurd c.1 (not_le.2 q5)) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inr rfl)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨q4, b4.2⟩ ⟨b5.1, q5.le⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_0_1_0_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 1 0 1 0 3
      (fun c => absurd c.1 (not_le.2 q3)) (fun _ => le_rfl)
      (fun c => absurd c.1 (not_le.2 q5)) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr q6))⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨q4, b4.2⟩ ⟨b5.1, q5.le⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_0_1_1_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 1 1 0 0 3
      (fun c => absurd c.1 (not_le.2 q3)) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl q5))⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨q4, b4.2⟩ ⟨q5, b5.2⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_0_1_1_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 0 1 1 1 0 4
      (fun c => absurd c.1 (not_le.2 q3)) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl q5))⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨b3.1, q3.le⟩ ⟨q4, b4.2⟩ ⟨q5, b5.2⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_1_0_0_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 0 0 0 0 2
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q4))
      (fun c => absurd c.1 (not_le.2 q5)) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨b4.1, q4.le⟩ ⟨b5.1, q5.le⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_1_0_0_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 0 0 1 0 3
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q4))
      (fun c => absurd c.1 (not_le.2 q5)) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨b4.1, q4.le⟩ ⟨b5.1, q5.le⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_1_0_1_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 0 1 0 0 3
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q4))
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨b4.1, q4.le⟩ ⟨q5, b5.2⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_1_0_1_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 0 1 1 0 4
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q4))
      (fun _ => le_rfl) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inl q4⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨b4.1, q4.le⟩ ⟨q5, b5.2⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_1_1_0_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 1 0 0 0 3
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun c => absurd c.1 (not_le.2 q5)) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inl q3)⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨q4, b4.2⟩ ⟨b5.1, q5.le⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_1_1_0_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 1 0 1 0 4
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun c => absurd c.1 (not_le.2 q5)) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inl q3)⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨q4, b4.2⟩ ⟨b5.1, q5.le⟩ ⟨q6, b6.2⟩)
  · have r := H.ZTGIJCF4_1_1_1_0_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 1 1 0 0 4
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun c => absurd c.1 (not_le.2 q6))
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inl q3)⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨q4, b4.2⟩ ⟨q5, b5.2⟩ ⟨b6.1, q6.le⟩)
  · have r := H.ZTGIJCF4_1_1_1_1_1821661595 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    exact ztg_case H h1 h2 b3 b4 b5 b6 hr 1 1 1 1 0 5
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
      (by norm_num) (Or.inr (fun h => by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]))
      (Or.inl ⟨rfl, Or.inr (Or.inl q3)⟩)
      (r h1 ⟨b2.1, s2.le⟩ ⟨q3, b3.2⟩ ⟨q4, b4.2⟩ ⟨q5, b5.2⟩ ⟨q6, b6.2⟩)

/-- `ztg4`. -/
theorem ztg4_real (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (b2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (b3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (b4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (b5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (b6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    ztgP y1 y2 y3 y4 y5 y6 := by
  have hm := Flyspeck.Derive.hminus_lo
  have p1 : 0 < y1 := by linarith [h1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  have p5 : 0 < y5 := by linarith [b5.1]
  have p6 : 0 < y6 := by linarith [b6.1]
  have A : y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → ztgP y1 y2 y3 y4 y5 y6 :=
    ztg4_core H h1 b2 b3 b4 b5 b6 hr
  have B : y3 ≤ y2 → y3 ≤ y6 → y3 ≤ y5 → ztgP y1 y2 y3 y4 y5 y6 := fun a b c =>
    ztgP_s1 p1 p2 p3 p4 p5 p6 hd
      (ztg4_core H h1 b3 b2 b4 b6 b5 (by rw [rad2_x_s1]; exact hr) a b c)
  have C : y6 ≤ y5 → y6 ≤ y3 → y6 ≤ y2 → ztgP y1 y2 y3 y4 y5 y6 := fun a b c =>
    ztgP_s2 p1 p2 p3 p4 p5 p6 hd
      (ztg4_core H h1 b6 b5 b4 b3 b2 (by rw [rad2_x_s2]; exact hr) a b c)
  have D : y5 ≤ y6 → y5 ≤ y2 → y5 ≤ y3 → ztgP y1 y2 y3 y4 y5 y6 := fun a b c =>
    ztgP_s2 p1 p2 p3 p4 p5 p6 hd
      (ztgP_s1 p1 p6 p5 p4 p3 p2 (by rw [delta_x_s2]; exact hd)
        (ztg4_core H h1 b5 b6 b4 b2 b3 (by rw [rad2_x_s1, rad2_x_s2]; exact hr) a b c))
  rcases le_total y2 y3 with a | a <;> rcases le_total y5 y6 with b | b
  · rcases le_total y2 y5 with c | c
    · exact A a c (by linarith)
    · exact D b c (by linarith)
  · rcases le_total y2 y6 with c | c
    · exact A a (by linarith) c
    · exact C b (by linarith) c
  · rcases le_total y3 y5 with c | c
    · exact B a (by linarith) c
    · exact D b (by linarith) c
  · rcases le_total y3 y6 with c | c
    · exact B a c (by linarith)
    · exact C b c (by linarith)

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `real_model_ztg4`: the clause `ztg4` of `Oxl.RealModel`. -/
theorem cc_ztg4 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (h4 : E.cc.four i) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * E.cc.azim i ≤ E.cc.gg i := by
  obtain ⟨hg, hang, c1, b2, b3, b4, b5, b6, hr⟩ := E.four_real hP hS hlo hhi h4
  have hd := E.four_delta hP hS h4
  rw [hg, hang]
  exact (ztg4_real H c1 b2 b3 b4 b5 b6 hr hd).le

end LeafEnum

end Kepler.Sample
