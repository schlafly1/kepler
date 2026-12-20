/-
The first half of the main statement, stage 46: the clauses of the real model for quarters
(for `OXLZLEZ`; Flyspeck `GG_MCELL_QUARTER`, `real_model_gamma_qu`, `real_model_fhbv2`,
`real_model_fhbv2_sym`, `real_model_azim1`, `real_model_gaz4`, `real_model_gaz6` in
`packing/OXLZLEZ3.hl`).  The symmetry of `gamma4fgcy` that Flyspeck uses is replaced by the
4-cell with its last two points in the other order.
-/
import KeplerSample.FourCell

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem wt3_zero {a b c : ℝ} (ha : a < 2 * Flyspeck.hminus) (hb : b < 2 * Flyspeck.hminus)
    (hc : c < 2 * Flyspeck.hminus) : wt3 a b c = 0 := by
  have na : ¬ critY a := fun h => by linarith [h.1]
  have nb : ¬ critY b := fun h => by linarith [h.1]
  have nc : ¬ critY c := fun h => by linarith [h.1]
  unfold wt3
  rw [if_neg na, if_neg nb, if_neg nc]

/-- `GG_MCELL_QUARTER`: the weight and the bump of a quarter. -/
theorem quarter_eval (g : ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : critY y1)
    (h2 : y2 < 2 * Flyspeck.hminus) (h3 : y3 < 2 * Flyspeck.hminus)
    (h4 : y4 < 2 * Flyspeck.hminus) (h5 : y5 < 2 * Flyspeck.hminus)
    (h6 : y6 < 2 * Flyspeck.hminus) :
    g / (wt6 y1 y2 y3 y4 y5 y6 : ℝ) + beta6 y1 y2 y3 y4 y5 y6 = g := by
  have n4 : ¬ critY y4 := fun h => by linarith [h.1]
  have e : (wt6 y1 y2 y3 y4 y5 y6 : ℝ) = 1 := by
    unfold wt6
    rw [Nat.cast_add, wt3_one h1 h2 h3, wt3_zero h4 h5 h6]
    norm_num
  unfold beta6
  rw [e, if_neg (fun h => n4 h.2.2.2.1)]
  ring

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- The 4-cell of a block, with its last two points in the other order. -/
theorem four_swap (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : E.four0 i) :
    BarV V 3 [u, v, f (i + 1), f i] ∧ hl [u, v, f (i + 1), f i] < √2 ∧
      ∑ᶠ X ∈ E.block i, cterm V u v X =
        Flyspeck.gamma4fgcy (dist u v) (dist u (f (i + 1))) (dist u (f i))
            (dist (f i) (f (i + 1))) (dist v (f i)) (dist v (f (i + 1))) Flyspeck.lmfun /
          (wt6 (dist u v) (dist u (f (i + 1))) (dist u (f i)) (dist (f i) (f (i + 1)))
            (dist v (f i)) (dist v (f (i + 1))) : ℝ) +
        beta6 (dist u v) (dist u (f (i + 1))) (dist u (f i)) (dist (f i) (f (i + 1)))
          (dist v (f i)) (dist v (f (i + 1))) := by
  obtain ⟨hb, hh, hn, hbl, -⟩ := E.four_data hP hS hi h4
  obtain ⟨hb', hh'⟩ := sLeaf_other hP hb hh
  rw [four_cell_swap u v (f i) (f (i + 1))] at hbl hn
  refine ⟨hb', hh', ?_⟩
  rw [hbl, finsum_mem_singleton]
  unfold cterm
  rw [(gammaX_four_cell hP hb' hn).1, four_cell_weight hP hb' hn, four_cell_beta hP hb' hh' hn,
    mul_one_div, lmfun_fly, dist_comm (f (i + 1)) (f i)]

/-- A quarter, in the terms of the block `i % n`. -/
theorem qu_unpack (E : LeafEnum V u v n f) {i : ℕ} (hq : Oxl.qu E.cc i) :
    E.four0 (i % n) ∧ dist u (f (i % n)) < 2 * Flyspeck.hminus ∧
      dist v (f (i % n)) < 2 * Flyspeck.hminus ∧
      dist u (f (i % n + 1)) < 2 * Flyspeck.hminus ∧
      dist v (f (i % n + 1)) < 2 * Flyspeck.hminus ∧
      dist (f (i % n)) (f (i % n + 1)) < 2 * Flyspeck.hminus := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h4, hs⟩ := hq
  rw [E.f_mod, E.f_mod_succ]
  exact ⟨h4, a1, a2, b1, b2, hs⟩

/-- `GG_MCELL_QUARTER` with `MCELL4_DOMAIN`. -/
theorem qu_data (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V)
    (hlo : Flyspeck.hminus ≤ hl [u, v]) (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ}
    (hq : Oxl.qu E.cc i) :
    ∃ y2 y3 y4 y5 y6 : ℝ,
      E.cc.gg i = Flyspeck.gamma4fgcy (dist u v) y2 y3 y4 y5 y6 Flyspeck.lmfun ∧
      E.cc.azim i = Flyspeck.dih_y (dist u v) y2 y3 y4 y5 y6 ∧
      (2 * Flyspeck.hminus ≤ dist u v ∧ dist u v ≤ 2 * Flyspeck.hplus) ∧
      (2 ≤ y2 ∧ y2 ≤ 2 * Flyspeck.hminus) ∧ (2 ≤ y3 ∧ y3 ≤ 2 * Flyspeck.hminus) ∧
      (2 ≤ y4 ∧ y4 ≤ 2 * Flyspeck.hminus) ∧ (2 ≤ y5 ∧ y5 ≤ 2 * Flyspeck.hminus) ∧
      (2 ≤ y6 ∧ y6 ≤ 2 * Flyspeck.hminus) := by
  obtain ⟨h4, a1, a2, b1, b2, hs⟩ := E.qu_unpack hq
  have hj := Nat.mod_lt i E.pos
  obtain ⟨hb, hh, -, -, -⟩ := E.four_data hP hS hj h4
  obtain ⟨d2, d3, d4, d5, d6, -, -⟩ := four_cell_domain hP hb hh
  rw [hl_pair] at hlo hhi
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  refine ⟨_, _, _, _, _, ?_, E.four_angle hP hS hj h4, hc, ⟨d2.1, a1.le⟩, ⟨d3.1, b1.le⟩,
    ⟨d4.1, hs.le⟩, ⟨d5.1, b2.le⟩, ⟨d6.1, a2.le⟩⟩
  show ∑ᶠ X ∈ E.block (i % n), cterm V u v X = _
  rw [E.four_sum hP hS hj h4]
  exact quarter_eval _ hc a1 b1 hs b2 a2

/-- `real_model_gamma_qu`: the clause `gamma_qu` of `Oxl.RealModel`. -/
theorem cc_gamma_qu (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i) :
    -Oxl.ccEps ≤ E.cc.gg i := by
  obtain ⟨y2, y3, y4, y5, y6, hg, -, b1, b2, b3, b4, b5, b6⟩ := E.qu_data hP hS hlo hhi hq
  have r := H.BIXPCGW_9455898160 (dist u v) y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at r
  have := r b1 b2 b3 b4 b5 b6
  rw [hg]
  unfold Oxl.ccEps
  norm_num at this ⊢
  linarith

/-- `real_model_azim1`: the clause `azim1` of `Oxl.RealModel`. -/
theorem cc_azim1 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i) :
    -0.0659 + 0.042 * E.cc.azim i ≤ E.cc.gg i := by
  obtain ⟨y2, y3, y4, y5, y6, hg, ha, b1, b2, b3, b4, b5, b6⟩ := E.qu_data hP hS hlo hhi hq
  have r := H.QITNPEA_5653753305 (dist u v) y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at r
  have := r b1 b2 b3 b4 b5 b6
  rw [hg, ha]
  norm_num at this ⊢
  linarith

/-- `real_model_gaz4`: the clause `gaz4` of `Oxl.RealModel`. -/
theorem cc_gaz4 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i) :
    -0.0142852 + 0.00609451 * E.cc.azim i ≤ E.cc.gg i := by
  obtain ⟨y2, y3, y4, y5, y6, hg, ha, b1, b2, b3, b4, b5, b6⟩ := E.qu_data hP hS hlo hhi hq
  have r := H.QITNPEA_6206775865 (dist u v) y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at r
  have := r b1 b2 b3 b4 b5 b6
  rw [hg, ha]
  norm_num at this ⊢
  linarith

/-- `real_model_gaz6`: the clause `gaz6` of `Oxl.RealModel`. -/
theorem cc_gaz6 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i) :
    0.161517 - 0.119482 * E.cc.azim i ≤ E.cc.gg i := by
  obtain ⟨y2, y3, y4, y5, y6, hg, ha, b1, b2, b3, b4, b5, b6⟩ := E.qu_data hP hS hlo hhi hq
  have r := H.QITNPEA_3848804089 (dist u v) y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at r
  have := r b1 b2 b3 b4 b5 b6
  rw [hg, ha]
  norm_num at this ⊢
  linarith

/-- `real_model_fhbv2_sym`: the clause `fhbv2'` of `Oxl.RealModel`. -/
theorem cc_fhbv2' (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i)
    (hns : ¬ E.cc.smallEta (i + 1)) : Oxl.ccEps ≤ E.cc.gg i := by
  obtain ⟨h4, a1, a2, b1, b2, hs⟩ := E.qu_unpack hq
  have hj := Nat.mod_lt i E.pos
  obtain ⟨hb, hh, -, -, -⟩ := E.four_data hP hS hj h4
  obtain ⟨d2, d3, d4, d5, d6, hrad, -⟩ := four_cell_domain hP hb hh
  have hns' : ¬ hl [u, v, f (i % n + 1)] < 1.34 := by rw [E.f_mod_succ]; exact hns
  obtain ⟨eB, -, -⟩ := leaf_eta hP (E.leaf hP (i % n + 1))
  have hlo' := hlo
  have hhi' := hhi
  rw [hl_pair] at hlo' hhi'
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  show Oxl.ccEps ≤ ∑ᶠ X ∈ E.block (i % n), cterm V u v X
  rw [E.four_sum hP hS hj h4, quarter_eval _ hc a1 b1 hs b2 a2]
  have r := H.FHBVYXZv2_a (dist u v) (dist u (f (i % n))) (dist u (f (i % n + 1)))
    (dist (f (i % n)) (f (i % n + 1))) (dist v (f (i % n + 1))) (dist v (f (i % n)))
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  unfold Oxl.ccEps
  rcases r hc ⟨d2.1, a1.le⟩ ⟨d3.1, b1.le⟩ ⟨d4.1, hs.le⟩ ⟨d5.1, b2.le⟩ ⟨d6.1, a2.le⟩ with
    r | r | r
  · norm_num at r ⊢
    linarith
  · linarith
  · rw [← eB] at r
    have := sq_le_of (by norm_num) (not_lt.1 hns')
    norm_num at this r
    linarith

/-- `real_model_fhbv2`: the clause `fhbv2` of `Oxl.RealModel`. -/
theorem cc_fhbv2 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qu E.cc i)
    (hns : ¬ E.cc.smallEta i) : Oxl.ccEps ≤ E.cc.gg i := by
  obtain ⟨h4, a1, a2, b1, b2, hs⟩ := E.qu_unpack hq
  have hj := Nat.mod_lt i E.pos
  obtain ⟨hb, hh, hsum⟩ := E.four_swap hP hS hj h4
  obtain ⟨d2, d3, d4, d5, d6, hrad, -⟩ := four_cell_domain hP hb hh
  have hns' : ¬ hl [u, v, f (i % n)] < 1.34 := by rw [E.f_mod]; exact hns
  obtain ⟨eA, -, -⟩ := leaf_eta hP (E.leaf hP (i % n))
  have hlo' := hlo
  have hhi' := hhi
  rw [hl_pair] at hlo' hhi'
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  rw [dist_comm (f (i % n + 1)) (f (i % n))] at d4 hrad
  show Oxl.ccEps ≤ ∑ᶠ X ∈ E.block (i % n), cterm V u v X
  rw [hsum, quarter_eval _ hc b1 a1 hs a2 b2]
  have r := H.FHBVYXZv2_a (dist u v) (dist u (f (i % n + 1))) (dist u (f (i % n)))
    (dist (f (i % n)) (f (i % n + 1))) (dist v (f (i % n))) (dist v (f (i % n + 1)))
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  unfold Oxl.ccEps
  rcases r hc ⟨d2.1, b1.le⟩ ⟨d3.1, a1.le⟩ ⟨d4.1, hs.le⟩ ⟨d5.1, a2.le⟩ ⟨d6.1, b2.le⟩ with
    r | r | r
  · norm_num at r ⊢
    linarith
  · linarith
  · rw [← eA] at r
    have := sq_le_of (by norm_num) (not_lt.1 hns')
    norm_num at this r
    linarith

end LeafEnum

end Kepler.Sample
