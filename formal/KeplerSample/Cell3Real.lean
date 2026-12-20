/-
The first half of the main statement, stage 40: the inequality `0.008` of the 3-cells, as an
inequality of three real variables (`nonlinear/merge_ineq.hl`: `cell3_008_from_ineq_thm`,
`undiv_gamma3_nn`).

* `cell3_008`: for a critical `a` and `b`, `c` in `[2, √8]` with `0 < D3 a b c`,
  `0.008 * dih_y a b √2 √2 √2 c ≤ gamma3f a b c √2 lmfun / wt3 a b c`,
  from the inequalities `QZECFIC wt1`, `QZECFIC wt2 A` and `CIHTIUM`.
-/
import KeplerSample.CritWeight

namespace Kepler.Sample
open Real

section ineq
variable (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
include H

theorem critY_box {a : ℝ} (ha : critY a) : 2 ≤ a ∧ a ≤ Flyspeck.sqrt8 := by
  have hlo := Flyspeck.Derive.hminus_lo
  have s8 := Flyspeck.Derive.sqrt8_gt
  have hpl : Flyspeck.hplus = 6627 / 5000 := by unfold Flyspeck.hplus; rfl
  obtain ⟨h1, h2⟩ := ha
  rw [hpl] at h2
  exact ⟨by linarith, by linarith⟩

omit H in
theorem no_eta {a b c : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (hD : 0 < D3 a b c) :
    ¬ (Flyspeck.eta_y a b c ^ 2 > 2) := by
  have hD' := hD
  rw [D3_ups] at hD'
  have hprod : 0 < a * a * (b * b) * (c * c) := by positivity
  have hu : 0 < FS.ups_x (a * a) (b * b) (c * c) := by linarith
  rw [Flyspeck.Derive.eta_y_sq hu.le, gt_iff_lt, not_lt, div_le_iff₀ hu]
  linarith

set_option maxHeartbeats 1600000 in
theorem cell3_core {a b c : ℝ} (ha : critY a) (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8)
    (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c) (hc2 : c < 2 * Flyspeck.hminus) :
    1 / 125 * FS.dih_x_div_sqrtdelta_posbranch (a * a) 2 (c * c) 2 (b * b) 2 ≤
      G3 a b c / (wt3 a b c : ℝ) := by
  have ha8 := critY_box H ha
  have ba := box48 ha8
  have bb := box48 hb
  have bc := box48 hc
  have a0 : 0 < a := by linarith [ha8.1]
  have b0 : 0 < b := by linarith [hb.1]
  have c0 : 0 < c := by linarith [hc.1]
  have two : Flyspeck.sqrt2 ≤ Flyspeck.sqrt2 ∧ Flyspeck.sqrt2 ≤ Flyspeck.sqrt2 :=
    ⟨le_rfl, le_rfl⟩
  have noeta := no_eta a0 b0 c0 hD
  have hlo := Flyspeck.Derive.hminus_lo
  have hhi := Flyspeck.Derive.hminus_hi
  have cut : ∀ {y : ℝ}, y ≤ 2 * Flyspeck.hminus → Flyspeck.h0cut y = 1 := fun h =>
    Flyspeck.Derive.h0cut_low (by linarith)
  have ncc : ¬ critY c := fun h => by linarith [h.1]
  rcases lt_or_ge b (2 * Flyspeck.hminus) with h4 | h4
  · have ncb : ¬ critY b := fun h => by linarith [h.1]
    have hw : (wt3 a b c : ℝ) = 1 := by
      unfold wt3
      rw [if_pos ha, if_neg ncb, if_neg ncc]
      norm_num
    have h := H.QZECFIC_wt1 Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 a b c
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    rcases h two two two ⟨ha.1, ha.2⟩ ⟨hb.1, h4.le⟩ ⟨hc.1, hc2.le⟩ with h | h
    · rw [Flyspeck.Derive.gamma3f_div_eq _ 1 1 _ _ _ 0 0 0 ba bb bc, dih4_222 ba bb bc] at h
      rw [hw, div_one]
      unfold G3
      rw [cut h4.le, cut hc2.le]
      linarith
    · exact absurd h noeta
  · have hG := G3_nonneg H ha8 hb hc hD
    have h := H.QZECFIC_wt2_A Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 a b c
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    rcases h two two two ⟨ha.1, ha8.2⟩ ⟨h4, hb.2⟩ ⟨hc.1, hc2.le⟩ with h | h
    · rw [Flyspeck.Derive.gamma3f_div_eq _ _ 1 _ _ _ 0 0 0 ba bb bc, dih4_222 ba bb bc] at h
      by_cases hcb : critY b
      · have hw : (wt3 a b c : ℝ) = 2 := by
          unfold wt3
          rw [if_pos ha, if_pos hcb, if_neg ncc]
          norm_num
        rw [hw]
        unfold G3
        rw [cut hc2.le]
        linarith
      · have hw : (wt3 a b c : ℝ) = 1 := by
          unfold wt3
          rw [if_pos ha, if_neg hcb, if_neg ncc]
          norm_num
        rw [hw, div_one]
        unfold G3 at hG ⊢
        rw [cut hc2.le] at hG ⊢
        linarith
    · exact absurd h noeta

omit H in
theorem wt3_swap23 (a b c : ℝ) : wt3 a c b = wt3 a b c := by
  unfold wt3
  omega

theorem cell3_div {a b c : ℝ} (ha : critY a) (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8)
    (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c) :
    1 / 125 * FS.dih_x_div_sqrtdelta_posbranch (a * a) 2 (c * c) 2 (b * b) 2 ≤
      G3 a b c / (wt3 a b c : ℝ) := by
  have ha8 := critY_box H ha
  rcases lt_or_ge c (2 * Flyspeck.hminus) with h1 | h1
  · exact cell3_core H ha hb hc hD h1
  rcases lt_or_ge b (2 * Flyspeck.hminus) with h2 | h2
  · have dacb : 0 < D3 a c b := by rw [← D3_cyc, ← D3_swp]; exact hD
    have := cell3_core H ha hc hb dacb h2
    rw [G3_swp, G3_cyc, wt3_swap23, ← posD_sym (a * a) 2 (c * c) 2 (b * b) 2] at this
    exact this
  · exfalso
    have one : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, le_rfl⟩
    have h := H.CIHTIUM 1 1 1 a b c
    simp only [Flyspeck.ineq] at h
    exact no_eta (by linarith [ha8.1]) (by linarith [hb.1]) (by linarith [hc.1]) hD
      (h one one one ⟨ha.1, ha8.2⟩ ⟨h2, hb.2⟩ ⟨h1, hc.2⟩)

/-- `cell3_008_from_ineq`. -/
theorem cell3_008 {a b c : ℝ} (ha : critY a) (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8)
    (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c) :
    0.008 * Flyspeck.dih_y a b Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 c ≤
      Flyspeck.gamma3f a b c Flyspeck.sqrt2 Flyspeck.lmfun / (wt3 a b c : ℝ) := by
  have ha8 := critY_box H ha
  have b0 : 0 < b := by linarith [hb.1]
  have c0 : 0 < c := by linarith [hc.1]
  have a8 : a * a < 8 := D3_lt8 b0 c0 hD
  have E3 : FS.delta_x (a * a) 2 (c * c) 2 (b * b) 2 = D3 a b c := by
    unfold D3 FS.delta_x; ring
  rw [gamma3f_factor ha8 hb hc hD, dih3_eq ha8.1 hb.1 hc.1 a8 (by rw [E3]; exact hD), E3]
  have key := mul_le_mul_of_nonneg_left (cell3_div H ha hb hc hD) (sqrt_nonneg (D3 a b c))
  have e : (0.008 : ℝ) = 1 / 125 := by norm_num
  rw [e, mul_div_assoc]
  calc 1 / 125 * (√(D3 a b c) * FS.dih_x_div_sqrtdelta_posbranch (a * a) 2 (c * c) 2 (b * b) 2)
      = √(D3 a b c) * (1 / 125 * FS.dih_x_div_sqrtdelta_posbranch (a * a) 2 (c * c) 2 (b * b) 2) := by
        ring
    _ ≤ _ := key

end ineq

end Kepler.Sample
