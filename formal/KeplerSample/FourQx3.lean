/-
The first half of the main statement, stage 49: the clauses `gamma8` and `gamma8b` of the
real model (for `OXLZLEZ`; Flyspeck `QITNPEA_9063653052_weak` in `nonlinear/merge_ineq.hl`
and `leaf_CIHTIUM`, `real_model_gamma8`, `real_model_gamma8b` in `packing/OXLZLEZ3.hl`).
-/
import KeplerSample.FourQx2
import KeplerSample.Gamma4B

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `QITNPEA_9063653052_weak`.  The six records have the exact weights, so the sign of
`gamma4fgcy` is not needed. -/
theorem qitnpea_weak (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (h2 : 2 ≤ y2 ∧ y2 < 2 * Flyspeck.hminus)
    (h3 : 2 * Flyspeck.hminus ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8) (h4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8)
    (h5 : 2 ≤ y5 ∧ y5 < 2 * Flyspeck.hminus) (h6 : 2 ≤ y6 ∧ y6 < 2 * Flyspeck.hminus)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2) :
    0.0057 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
      (wt6 y1 y2 y3 y4 y5 y6 : ℝ) := by
  have n2 : ¬ critY y2 := fun h => by linarith [h.1, h2.2]
  have n5 : ¬ critY y5 := fun h => by linarith [h.1, h5.2]
  have n6 : ¬ critY y6 := fun h => by linarith [h.1, h6.2]
  have fin : ∀ k : ℝ, (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = k →
      (Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun / k > 57 / 10000 ∨
        Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) > 2) →
      0.0057 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
        (wt6 y1 y2 y3 y4 y5 y6 : ℝ) := by
    intro k e r
    rw [e]
    rcases r with r | r
    · have : (0.0057 : ℝ) = 57 / 10000 := by norm_num
      rw [this]
      exact r
    · linarith
  have b2 : 2 ≤ y2 ∧ y2 ≤ 2 * Flyspeck.hminus := ⟨h2.1, h2.2.le⟩
  have b5 : 2 ≤ y5 ∧ y5 ≤ 2 * Flyspeck.hminus := ⟨h5.1, h5.2.le⟩
  have b6 : 2 ≤ y6 ∧ y6 ≤ 2 * Flyspeck.hminus := ⟨h6.1, h6.2.le⟩
  by_cases c3 : critY y3
  · by_cases s4 : y4 < 2 * Flyspeck.hminus
    · have n4 : ¬ critY y4 := fun h => by linarith [h.1]
      have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 2 := by
        unfold wt6 wt3
        rw [if_pos h1, if_neg n2, if_pos c3, if_neg n4, if_neg n5, if_neg n6]
        norm_num
      have r := H.QITNPEA1_1_0_9063653052_A y1 y2 y3 y4 y5 y6
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
      exact fin 2 e (r h1 b2 c3 ⟨h4.1, s4.le⟩ b5 b6)
    · by_cases c4 : critY y4
      · have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 3 := by
          unfold wt6 wt3
          rw [if_pos h1, if_neg n2, if_pos c3, if_pos c4, if_neg n5, if_neg n6]
          norm_num
        have r := H.QITNPEA1_1_1_9063653052_A y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
        exact fin 3 e (r h1 b2 c3 c4 b5 b6)
      · have l4 : 2 * Flyspeck.hplus ≤ y4 := by
          by_contra hc
          exact c4 ⟨not_lt.1 s4, (not_le.1 hc).le⟩
        have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 2 := by
          unfold wt6 wt3
          rw [if_pos h1, if_neg n2, if_pos c3, if_neg c4, if_neg n5, if_neg n6]
          norm_num
        have r := H.QITNPEA1_1_2_9063653052_A y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
        exact fin 2 e (r h1 b2 c3 ⟨l4, h4.2⟩ b5 b6)
  · have l3 : 2 * Flyspeck.hplus ≤ y3 := by
      by_contra hc
      exact c3 ⟨h3.1, (not_le.1 hc).le⟩
    by_cases s4 : y4 < 2 * Flyspeck.hminus
    · have n4 : ¬ critY y4 := fun h => by linarith [h.1]
      have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 1 := by
        unfold wt6 wt3
        rw [if_pos h1, if_neg n2, if_neg c3, if_neg n4, if_neg n5, if_neg n6]
        norm_num
      have r := H.QITNPEA1_2_0_9063653052_A y1 y2 y3 y4 y5 y6
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
      exact fin 1 e (r h1 b2 ⟨l3, h3.2⟩ ⟨h4.1, s4.le⟩ b5 b6)
    · by_cases c4 : critY y4
      · have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 2 := by
          unfold wt6 wt3
          rw [if_pos h1, if_neg n2, if_neg c3, if_pos c4, if_neg n5, if_neg n6]
          norm_num
        have r := H.QITNPEA1_2_1_9063653052_A y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
        exact fin 2 e (r h1 b2 ⟨l3, h3.2⟩ c4 b5 b6)
      · have l4 : 2 * Flyspeck.hplus ≤ y4 := by
          by_contra hc
          exact c4 ⟨not_lt.1 s4, (not_le.1 hc).le⟩
        have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 1 := by
          unfold wt6 wt3
          rw [if_pos h1, if_neg n2, if_neg c3, if_neg c4, if_neg n5, if_neg n6]
          norm_num
        have r := H.QITNPEA1_2_2_9063653052_A y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
        exact fin 1 e (r h1 b2 ⟨l3, h3.2⟩ ⟨l4, h4.2⟩ b5 b6)

theorem rad2_x_s2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.rad2_x x1 x6 x5 x4 x3 x2 = Flyspeck.rad2_x x1 x2 x3 x4 x5 x6 := by
  rw [Flyspeck.Derive.rad2_x_eq, Flyspeck.Derive.rad2_x_eq]
  unfold FS.rad2_x
  rw [show FS.rho_x x1 x6 x5 x4 x3 x2 = FS.rho_x x1 x2 x3 x4 x5 x6 by unfold FS.rho_x; ring,
    show FS.delta_x x1 x6 x5 x4 x3 x2 = FS.delta_x x1 x2 x3 x4 x5 x6 by unfold FS.delta_x; ring]

theorem wt6_s1 (y1 y2 y3 y4 y5 y6 : ℝ) : wt6 y1 y3 y2 y4 y6 y5 = wt6 y1 y2 y3 y4 y5 y6 := by
  unfold wt6 wt3
  ring

theorem wt6_s2 (y1 y2 y3 y4 y5 y6 : ℝ) : wt6 y1 y6 y5 y4 y3 y2 = wt6 y1 y2 y3 y4 y5 y6 := by
  unfold wt6 wt3
  ring

/-- The first case of `real_model_gamma8`: the edges at the first leaf are short, and just
one of the edges at the second is. -/
theorem g8_core (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (b2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (b3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (b4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (b5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (b6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (s2 : y2 < 2 * Flyspeck.hminus) (s6 : y6 < 2 * Flyspeck.hminus)
    (hor : y3 < 2 * Flyspeck.hminus ∨ y5 < 2 * Flyspeck.hminus)
    (hn : ¬ (y3 < 2 * Flyspeck.hminus ∧ y5 < 2 * Flyspeck.hminus)) :
    0.0057 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
      (wt6 y1 y2 y3 y4 y5 y6 : ℝ) := by
  have hm := Flyspeck.Derive.hminus_lo
  have p1 : 0 < y1 := by linarith [h1.1]
  rcases hor with s3 | s5
  · have l5 : 2 * Flyspeck.hminus ≤ y5 := not_lt.1 (fun h => hn ⟨s3, h⟩)
    have := qitnpea_weak H h1 ⟨b6.1, s6⟩ ⟨l5, b5.2⟩ b4 ⟨b3.1, s3⟩ ⟨b2.1, s2⟩
      (by rw [rad2_x_s2]; exact hr)
    rw [gamma4_sym4 _ p1 (by linarith [b2.1]) (by linarith [b3.1]) (by linarith [b4.1])
      (by linarith [b5.1]) (by linarith [b6.1]) hd, wt6_s2] at this
    exact this
  · have l3 : 2 * Flyspeck.hminus ≤ y3 := not_lt.1 (fun h => hn ⟨h, s5⟩)
    exact qitnpea_weak H h1 ⟨b2.1, s2⟩ ⟨l3, b3.2⟩ b4 ⟨b5.1, s5⟩ ⟨b6.1, s6⟩ hr

/-- The case of `real_model_gamma8b`. -/
theorem g8b_core (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : critY y1) (b2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (b3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (b4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (b5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (b6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (s3 : y3 < 2 * Flyspeck.hminus) (s5 : y5 < 2 * Flyspeck.hminus)
    (hor : y2 < 2 * Flyspeck.hminus ∨ y6 < 2 * Flyspeck.hminus)
    (hn : ¬ (y2 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus)) :
    0.0057 < Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun /
      (wt6 y1 y2 y3 y4 y5 y6 : ℝ) := by
  have hm := Flyspeck.Derive.hminus_lo
  have p1 : 0 < y1 := by linarith [h1.1]
  have hd' : 0 < FS.delta_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) := by
    rw [show FS.delta_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by
        unfold FS.delta_x; ring]
    exact hd
  have := g8_core H h1 b3 b2 b4 b6 b5 (by rw [rad2_x_s1]; exact hr) hd' s3 s5 hor hn
  rw [gamma4_sym2 _ p1 (by linarith [b2.1]) (by linarith [b3.1]) (by linarith [b4.1])
    (by linarith [b5.1]) (by linarith [b6.1]) hd, wt6_s1] at this
  exact this

/-- `leaf_CIHTIUM`: a leaf at a critical edge has a short edge. -/
theorem leaf_cihtium (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v w : Space} (hleaf : Leaf V [u, v, w]) (hc : critY (dist u v)) :
    dist u w < 2 * Flyspeck.hminus ∨ dist v w < 2 * Flyspeck.hminus := by
  obtain ⟨he, h0, d1, d2, d3⟩ := leaf_eta hP hleaf
  have hlt : hl [u, v, w] < √2 := hleaf.2
  by_contra hcon
  push Not at hcon
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 := Real.sqrt_nonneg 2
  have hsq : hl [u, v, w] ^ 2 < 2 := by nlinarith
  have s8 := Flyspeck.Derive.sqrt8_nonneg
  have s8m := Flyspeck.Derive.sqrt8_mul_self
  have big : ∀ d : ℝ, d ≤ 2 * hl [u, v, w] → d ≤ Flyspeck.sqrt8 := by
    intro d hd
    by_contra hx
    push Not at hx
    have a1 := mul_self_lt_mul_self s8 hx
    have a2 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ d) hd
    nlinarith
  have one : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, le_rfl⟩
  have r := H.CIHTIUM 1 1 1 (dist u v) (dist u w) (dist v w)
  simp only [Flyspeck.ineq] at r
  have := r one one one ⟨hc.1, big _ d1⟩ ⟨hcon.1, big _ d2⟩ ⟨hcon.2, big _ d3⟩
  rw [← he] at this
  linarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `MCELL4_DOMAIN`: the Cayley-Menger determinant of a 4-cell is positive. -/
theorem four_delta (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (h4 : E.cc.four i) :
    0 < FS.delta_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1)))
        (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) := by
  have hj := Nat.mod_lt i E.pos
  have h4' : E.four0 (i % n) := h4
  obtain ⟨hb, hh, -, -, -⟩ := E.four_data hP hS hj h4'
  obtain ⟨-, -, -, -, -, -, hd⟩ := four_cell_domain hP hb hh
  simp only [E.f_mod_succ, E.f_mod] at hd
  exact hd

/-- `real_model_gamma8`: the clause `gamma8` of `Oxl.RealModel`. -/
theorem cc_gamma8 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i) (hs : E.cc.small i)
    (hns : ¬ E.cc.small (i + 1)) : Oxl.ccEps ≤ E.cc.gg i := by
  obtain ⟨hg, -, c1, b2, b3, b4, b5, b6, hr⟩ := E.four_real hP hS hlo hhi hq.1
  have hd := E.four_delta hP hS hq.1
  obtain ⟨a1, a2⟩ := hs
  have hn : ¬ (dist u (f (i + 1)) < 2 * Flyspeck.hminus ∧
      dist v (f (i + 1)) < 2 * Flyspeck.hminus) := hns
  have hor := leaf_cihtium H hP (E.leaf hP (i + 1)) c1
  have eb : beta6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
      (dist v (f (i + 1))) (dist v (f i)) = 0 := by
    unfold beta6
    rw [if_neg (fun h => hn ⟨h.2.2.1, h.2.2.2.2.1⟩)]
  rw [hg, eb, add_zero]
  unfold Oxl.ccEps
  exact (g8_core H c1 b2 b3 b4 b5 b6 hr hd a1 a2 hor hn).le

/-- `real_model_gamma8b`: the clause `gamma8b` of `Oxl.RealModel`. -/
theorem cc_gamma8b (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qx E.cc i)
    (hs : E.cc.small (i + 1)) (hns : ¬ E.cc.small i) : Oxl.ccEps ≤ E.cc.gg i := by
  obtain ⟨hg, -, c1, b2, b3, b4, b5, b6, hr⟩ := E.four_real hP hS hlo hhi hq.1
  have hd := E.four_delta hP hS hq.1
  obtain ⟨a1, a2⟩ := hs
  have hn : ¬ (dist u (f i) < 2 * Flyspeck.hminus ∧ dist v (f i) < 2 * Flyspeck.hminus) := hns
  have hor := leaf_cihtium H hP (E.leaf hP i) c1
  have eb : beta6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
      (dist v (f (i + 1))) (dist v (f i)) = 0 := by
    unfold beta6
    rw [if_neg (fun h => hn ⟨h.2.1, h.2.2.2.2.2⟩)]
  rw [hg, eb, add_zero]
  unfold Oxl.ccEps
  exact (g8b_core H c1 b2 b3 b4 b5 b6 hr hd a1 a2 hor hn).le

end LeafEnum

end Kepler.Sample
