/-
The first half of the main statement, stage 45: a block that is a 4-cell (for `OXLZLEZ`;
Flyspeck `CC_4_BETA_BUMP_EXPLICIT`, `CC_4_BETA_BUMP_0`, `c_4_azim_mcell_dih_y`,
`MCELL4_DOMAIN`, `GG_MCELL_GENERAL` in `packing/OXLZLEZ3.hl`, with other proofs).

* `four_cell_beta`: the bump of a 4-cell, as a function of the distances.
* `LeafEnum.four_data`: a block with a 4-cell is the cell of `u, v, f i, f (i + 1)`.
* `LeafEnum.four_sum`, `four_angle`, `four_domain`: its sum, its angle, and the bounds of
  the six distances.
-/
import KeplerSample.EdgeTxq

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem subcritEdge_iff {V X e : Set Space} :
    e ∈ subcriticalEdgeX V X ↔ e ∈ edgeX V X ∧ radV e < Flyspeck.hminus := by
  constructor
  · rintro ⟨a, b, rfl, he, h1⟩
    rw [hl_pair_set] at h1
    exact ⟨he, h1⟩
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, h1⟩
    rw [← hl_pair_set] at h1
    exact ⟨a, b, rfl, ⟨a, b, ha, hb, hab, rfl⟩, h1⟩

open Classical in
/-- `beta_bumpA_y`, with the bump. -/
noncomputable def beta6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  if critY y1 ∧ y2 < 2 * Flyspeck.hminus ∧ y3 < 2 * Flyspeck.hminus ∧ critY y4 ∧
      y5 < 2 * Flyspeck.hminus ∧ y6 < 2 * Flyspeck.hminus then
    Flyspeck.bump (y1 / 2) - Flyspeck.bump (y4 / 2)
  else 0

theorem four_cell_hull {V : Set Space} {u v w d : Space} (hh : hl [u, v, w, d] < √2) :
    mcell 4 V [u, v, w, d] = convexHull ℝ ({u, v, w, d} : Set Space) := by
  have hset4 : ({x | x ∈ [u, v, w, d]} : Set Space) = {u, v, w, d} := by
    ext x
    simp only [mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
      mem_singleton_iff]
  rw [mcell_ge_four le_rfl V _]
  unfold mcell4
  rw [if_pos hh, hset4]

set_option maxHeartbeats 1600000 in
/-- `CC_4_BETA_BUMP_EXPLICIT`, `CC_4_BETA_BUMP_0`. -/
theorem four_cell_beta {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hh : hl [u, v, w, d] < √2)
    (hn : ¬ NullSet (mcell 4 V [u, v, w, d])) :
    betaBumpV1 V {u, v} (mcell 4 V [u, v, w, d]) =
      beta6 (dist u v) (dist u w) (dist u d) (dist w d) (dist v d) (dist v w) := by
  classical
  have hnd := hb.nodup hP hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨huv, huw, hud⟩, ⟨hvw, hvd⟩, hwd⟩ := hnd
  have hVX : VX V (mcell 4 V [u, v, w, d]) = {u, v, w, d} := by
    rw [VX_form hP hb (by norm_num) (by norm_num) hn]
    ext x
    simp
  have hE := edgeX_of_four hVX huv huw hud hvw hvd hwd
  have hdiff : VX V (mcell 4 V [u, v, w, d]) \ {u, v} = {w, d} := by
    rw [hVX]
    ext x
    simp only [mem_diff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨h | h | h | h, h1, h2⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Ne.symm huw, Ne.symm hvw⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Ne.symm hud, Ne.symm hvd⟩
  have hXm : mcell 4 V [u, v, w, d] ∈ mcellSet V := ⟨4, _, rfl, hb⟩
  have mem : ∀ e : Set Space, e ∈ ({{u, v}, {u, w}, {u, d}, {w, d}, {v, d}, {v, w}} :
      Set (Set Space)) → e ∈ edgeX V (mcell 4 V [u, v, w, d]) := fun e he => by
    rw [hE]; exact he
  have crit : ∀ a b : Space, ({a, b} : Set Space) ∈ edgeX V (mcell 4 V [u, v, w, d]) →
      (({a, b} : Set Space) ∈ criticalEdgeX V (mcell 4 V [u, v, w, d]) ↔ critY (dist a b)) := by
    intro a b he
    rw [critEdge_iff, radV_pair, crit_half]
    exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
  have sub : ∀ a b : Space, ({a, b} : Set Space) ∈ edgeX V (mcell 4 V [u, v, w, d]) →
      (({a, b} : Set Space) ∈ subcriticalEdgeX V (mcell 4 V [u, v, w, d]) ↔
        dist a b < 2 * Flyspeck.hminus) := by
    intro a b he
    rw [subcritEdge_iff, radV_pair]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      exact ⟨he, by linarith⟩
  have m1 := mem {u, v} (by simp)
  have m2 := mem {u, w} (by simp)
  have m3 := mem {u, d} (by simp)
  have m4 := mem {w, d} (by simp)
  have m5 := mem {v, d} (by simp)
  have m6 := mem {v, w} (by simp)
  have hiff : (mcell 4 V [u, v, w, d] ∈ mcellSet V ∧ ¬ NullSet (mcell 4 V [u, v, w, d]) ∧
      ({u, v} : Set Space) ∈ criticalEdgeX V (mcell 4 V [u, v, w, d]) ∧
      ({w, d} : Set Space) ∈ criticalEdgeX V (mcell 4 V [u, v, w, d]) ∧
      ∀ f ∈ edgeX V (mcell 4 V [u, v, w, d]), f = {u, v} ∨ f = {w, d} ∨
        f ∈ subcriticalEdgeX V (mcell 4 V [u, v, w, d])) ↔
      (critY (dist u v) ∧ dist u w < 2 * Flyspeck.hminus ∧ dist u d < 2 * Flyspeck.hminus ∧
        critY (dist w d) ∧ dist v d < 2 * Flyspeck.hminus ∧
        dist v w < 2 * Flyspeck.hminus) := by
    constructor
    · rintro ⟨-, -, c1, c2, hall⟩
      have k : ∀ a b : Space, ({a, b} : Set Space) ∈ edgeX V (mcell 4 V [u, v, w, d]) →
          ({a, b} : Set Space) ≠ {u, v} → ({a, b} : Set Space) ≠ {w, d} →
          dist a b < 2 * Flyspeck.hminus := by
        intro a b he n1 n2
        rcases hall _ he with h | h | h
        · exact absurd h n1
        · exact absurd h n2
        · exact (sub a b he).1 h
      refine ⟨(crit u v m1).1 c1, k u w m2 ?_ ?_, k u d m3 ?_ ?_, (crit w d m4).1 c2,
        k v d m5 ?_ ?_, k v w m6 ?_ ?_⟩ <;>
      simp [Set.pair_eq_pair_iff, huv, huw, hud, hvw, hvd, hwd, Ne.symm huv, Ne.symm huw, Ne.symm hud,
        Ne.symm hvw, Ne.symm hvd, Ne.symm hwd]
    · rintro ⟨c1, s2, s3, c4, s5, s6⟩
      refine ⟨hXm, hn, (crit u v m1).2 c1, (crit w d m4).2 c4, ?_⟩
      intro f hf
      rw [hE] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ((sub u w m2).2 s2))
      · exact Or.inr (Or.inr ((sub u d m3).2 s3))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((sub v d m5).2 s5))
      · exact Or.inr (Or.inr ((sub v w m6).2 s6))
  unfold betaBumpV1 beta6
  rw [hdiff]
  by_cases h6 : critY (dist u v) ∧ dist u w < 2 * Flyspeck.hminus ∧
      dist u d < 2 * Flyspeck.hminus ∧ critY (dist w d) ∧ dist v d < 2 * Flyspeck.hminus ∧
      dist v w < 2 * Flyspeck.hminus
  · rw [if_pos h6, if_pos (hiff.2 h6), radV_pair, radV_pair]
  · rw [if_neg h6, if_neg (fun h => h6 (hiff.1 h))]

/-- `MCELL4_DOMAIN`: the distances of a 4-cell. -/
theorem four_cell_domain {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hh : hl [u, v, w, d] < √2) :
    (2 ≤ dist u w ∧ dist u w < Flyspeck.sqrt8) ∧ (2 ≤ dist u d ∧ dist u d < Flyspeck.sqrt8) ∧
      (2 ≤ dist w d ∧ dist w d < Flyspeck.sqrt8) ∧ (2 ≤ dist v d ∧ dist v d < Flyspeck.sqrt8) ∧
      (2 ≤ dist v w ∧ dist v w < Flyspeck.sqrt8) ∧
      Flyspeck.rad2_x (dist u v * dist u v) (dist u w * dist u w) (dist u d * dist u d)
        (dist w d * dist w d) (dist v d * dist v d) (dist v w * dist v w) < 2 ∧
      0 < FS.delta_x (dist u v * dist u v) (dist u w * dist u w) (dist u d * dist u d)
        (dist w d * dist w d) (dist v d * dist v d) (dist v w * dist v w) := by
  have hnd := hb.nodup hP hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨huv, huw, hud⟩, ⟨hvw, hvd⟩, hwd⟩ := hnd
  obtain ⟨C, R, hC, hR0, hR2⟩ := hb.isCC hh
  have hD := four_cell_triple hP hb hh
  have hV : ∀ x ∈ [u, v, w, d], x ∈ V := fun x hx => hb.subset hx
  have hu := hV u (by simp)
  have hv := hV v (by simp)
  have hw := hV w (by simp)
  have hd := hV d (by simp)
  have cu : dist C u = R := hC.2 u (by simp)
  have cv : dist C v = R := hC.2 v (by simp)
  have cw : dist C w = R := hC.2 w (by simp)
  have cd : dist C d = R := hC.2 d (by simp)
  have key : ∀ a b : Space, dist C a = R → dist C b = R → dist a b < Flyspeck.sqrt8 := by
    intro a b ha hb'
    have h1 : dist a b ≤ 2 * R := by
      have := dist_triangle a C b
      rw [dist_comm a C, ha, hb'] at this
      linarith
    by_contra hc
    have h2 := mul_self_le_mul_self Flyspeck.Derive.sqrt8_nonneg (not_lt.1 hc)
    rw [Flyspeck.Derive.sqrt8_mul_self] at h2
    have h3 : dist a b * dist a b ≤ (2 * R) * (2 * R) :=
      mul_self_le_mul_self dist_nonneg h1
    nlinarith
  refine ⟨⟨hP _ hu _ hw huw, key u w cu cw⟩, ⟨hP _ hu _ hd hud, key u d cu cd⟩,
    ⟨hP _ hw _ hd hwd, key w d cw cd⟩, ⟨hP _ hv _ hd hvd, key v d cv cd⟩,
    ⟨hP _ hv _ hw hvw, key v w cv cw⟩, ?_, ?_⟩
  · rw [circum_rad2 cu cv cw cd hD]
    exact hR2
  · rw [delta_tetra]
    have := pow_pos (abs_pos.2 hD) 2
    rw [sq_abs] at this
    linarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- A block with a 4-cell is the 4-cell of `u, v, f i, f (i + 1)`. -/
theorem four_data (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : E.four0 i) :
    BarV V 3 [u, v, f i, f (i + 1)] ∧ hl [u, v, f i, f (i + 1)] < √2 ∧
      ¬ NullSet (mcell 4 V [u, v, f i, f (i + 1)]) ∧
      E.block i = {mcell 4 V [u, v, f i, f (i + 1)]} ∧
      dihX V (mcell 4 V [u, v, f i, f (i + 1)]) u v = E.hi i - az u v (f 0) (f i) := by
  obtain ⟨c, d, hb, hh, hX⟩ := h4
  obtain ⟨hcd | hcd, hbl, hang⟩ := E.four_block hP hS hi hb hh hX
  · obtain ⟨rfl, rfl⟩ := hcd
    exact ⟨hb, hh, (four_cell_ok hP hb hh).1, hbl, hang⟩
  · obtain ⟨rfl, rfl⟩ := hcd
    obtain ⟨hb', hh'⟩ := sLeaf_other hP hb hh
    rw [four_cell_swap u v (f (i + 1)) (f i)] at hbl hang
    exact ⟨hb', hh', (four_cell_ok hP hb' hh').1, hbl, hang⟩

/-- `GG_MCELL_GENERAL`. -/
theorem four_sum (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : E.four0 i) :
    ∑ᶠ X ∈ E.block i, cterm V u v X =
      Flyspeck.gamma4fgcy (dist u v) (dist u (f i)) (dist u (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i)) Flyspeck.lmfun /
        (wt6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
          (dist v (f (i + 1))) (dist v (f i)) : ℝ) +
      beta6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
        (dist v (f (i + 1))) (dist v (f i)) := by
  obtain ⟨hb, hh, hn, hbl, -⟩ := E.four_data hP hS hi h4
  rw [hbl, finsum_mem_singleton]
  unfold cterm
  rw [(gammaX_four_cell hP hb hn).1, four_cell_weight hP hb hn, four_cell_beta hP hb hh hn,
    mul_one_div, lmfun_fly]

/-- `c_4_azim_mcell_dih_y`. -/
theorem four_angle (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : E.four0 i) :
    E.hi i - az u v (f 0) (f i) =
      Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
        (dist v (f (i + 1))) (dist v (f i)) := by
  obtain ⟨hb, hh, hn, -, hang⟩ := E.four_data hP hS hi h4
  have hV : ∀ x ∈ [u, v, f i, f (i + 1)], x ∈ V := fun x hx => hb.subset hx
  have hXe := four_cell_hull (V := V) hh
  have huX : u ∈ mcell 4 V [u, v, f i, f (i + 1)] := by
    rw [hXe]; exact subset_convexHull ℝ _ (by simp)
  have hvX : v ∈ mcell 4 V [u, v, f i, f (i + 1)] := by
    rw [hXe]; exact subset_convexHull ℝ _ (by simp)
  rw [← hang]
  exact dihX_hull_y hP ⟨4, _, rfl, hb⟩ hn (hV u (by simp)) (hV v (by simp)) huX hvX hXe

/-- `real_model_azim_c4`: the clause `azim_c4` of `Oxl.RealModel`. -/
theorem cc_azim_c4 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (h4 : E.cc.four i) : E.cc.azim i < 2.8 := by
  have hj := Nat.mod_lt i E.pos
  have h4' : E.four0 (i % n) := h4
  obtain ⟨hb, hh, -, -, -⟩ := E.four_data hP hS hj h4'
  obtain ⟨b2, b3, b4, b5, b6, -, -⟩ := four_cell_domain hP hb hh
  rw [hl_pair] at hlo hhi
  show E.hi (i % n) - az u v (f 0) (f (i % n)) < 2.8
  rw [E.four_angle hP hS hj h4']
  have r := H.BIXPCGW_6652007036_a2 (dist u v) (dist u (f (i % n))) (dist u (f (i % n + 1)))
    (dist (f (i % n)) (f (i % n + 1))) (dist v (f (i % n + 1))) (dist v (f (i % n)))
  simp only [Flyspeck.ineq] at r
  have := r ⟨by linarith, by linarith⟩ ⟨b2.1, b2.2.le⟩ ⟨b3.1, b3.2.le⟩ ⟨b4.1, b4.2.le⟩
    ⟨b5.1, b5.2.le⟩ ⟨b6.1, b6.2.le⟩
  norm_num at this ⊢
  exact this

/-- `real_model_gckb`: the clause `gckb` of `Oxl.RealModel`. -/
theorem cc_gckb (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) : 0.606 ≤ E.cc.azim i := by
  have hj := Nat.mod_lt i E.pos
  have hlo' := hlo
  have hhi' := hhi
  rw [hl_pair] at hlo' hhi'
  show 0.606 ≤ E.hi (i % n) - az u v (f 0) (f (i % n))
  by_cases h4 : E.four0 (i % n)
  · obtain ⟨hb, hh, -, -, -⟩ := E.four_data hP hS hj h4
    obtain ⟨b2, b3, b4, b5, b6, -, -⟩ := four_cell_domain hP hb hh
    rw [E.four_angle hP hS hj h4]
    have r := H.GCKBQEA (dist u v) (dist u (f (i % n))) (dist u (f (i % n + 1)))
      (dist (f (i % n)) (f (i % n + 1))) (dist v (f (i % n + 1))) (dist v (f (i % n)))
    simp only [Flyspeck.ineq] at r
    have := r ⟨by linarith, by linarith⟩ ⟨b2.1, b2.2.le⟩ ⟨b3.1, b3.2.le⟩ ⟨b4.1, b4.2.le⟩
      ⟨b5.1, b5.2.le⟩ ⟨b6.1, b6.2.le⟩
    norm_num at this ⊢
    exact this.le
  · obtain ⟨y4, a4, b4, hdih, -, -⟩ := E.block_y4 H hP hS hlo hhi hj h4
    obtain ⟨-, -, bA1, bA2, -⟩ := E.cellA_explicit H hP hS hj h4
    obtain ⟨-, -, bB1, bB2, -⟩ := E.cellB_explicit H hP hS hj h4
    have r := H.GCKBQEA (dist u v) (dist u (f (i % n))) (dist u (f (i % n + 1))) y4
      (dist v (f (i % n + 1))) (dist v (f (i % n)))
    simp only [Flyspeck.ineq] at r
    have := r ⟨by linarith, by linarith⟩ bA1 bB1 ⟨a4, b4⟩ bB2 bA2
    norm_num at this ⊢
    linarith

end LeafEnum

end Kepler.Sample
