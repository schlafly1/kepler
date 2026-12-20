/-
The first half of the main statement, stage 40: the clause `cell3_008` of the model (for
`OXLZLEZ`; Flyspeck `MCELL3_DIHX`, `MCELL3_DOMAIN`, `MCELL3_008`, `CC_2_PROPS`,
`real_model_008` in `packing/OXLZLEZ3.hl`, with other proofs).

* `three_cell_data`: `gammaX`, `dihX` and the distances of a 3-cell at an edge.
* `three_cell_008`: `0.008 * dihX ≤` the term of a 3-cell at a critical edge.
* `LeafEnum.block_term_008`, `LeafEnum.cc_cell3_008`: the clause `cell3_008` of
  `Oxl.RealModel` for the data `LeafEnum.cc`.
-/
import KeplerSample.Cell3Real

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem le_sqrt8_of {a b c : ℝ} (ha : 2 ≤ a) (pb : 0 < b) (pc : 0 < c) (h : 0 < D3 a b c) :
    2 ≤ a ∧ a ≤ Flyspeck.sqrt8 := by
  refine ⟨ha, ?_⟩
  have h8 := D3_lt8 pb pc h
  by_contra h'
  push Not at h'
  have := mul_self_lt_mul_self Flyspeck.Derive.sqrt8_nonneg h'
  rw [Flyspeck.Derive.sqrt8_mul_self] at this
  linarith

set_option maxHeartbeats 1600000 in
/-- A 3-cell at an edge: `gammaX`, the angle and the distances. -/
theorem three_cell_data {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hn : ¬ NullSet (mcell 3 V [u, v, w, d])) :
    gammaX V (mcell 3 V [u, v, w, d]) lmfun =
        Flyspeck.gamma3f (dist u v) (dist u w) (dist v w) Flyspeck.sqrt2 Flyspeck.lmfun ∧
      dihX V (mcell 3 V [u, v, w, d]) u v =
        Flyspeck.dih_y (dist u v) (dist u w) Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2
          (dist v w) ∧
      (2 ≤ dist u v ∧ dist u v ≤ Flyspeck.sqrt8) ∧ (2 ≤ dist u w ∧ dist u w ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist v w ∧ dist v w ≤ Flyspeck.sqrt8) ∧
      0 < D3 (dist u v) (dist u w) (dist v w) := by
  obtain ⟨hg, h2, h3, hΔ, huw, hvu, hwv⟩ := gammaX_three_cell hP hb hn
  have hV : ∀ x ∈ [u, v, w, d], x ∈ V := fun x hx => hb.subset hx
  have hu : u ∈ V := hV u (by simp)
  have hv : v ∈ V := hV v (by simp)
  have hw : w ∈ V := hV w (by simp)
  have e01 : 2 ≤ dist u v := hP u hu v hv hvu.symm
  have e02 : 2 ≤ dist u w := hP u hu w hw huw
  have e12 : 2 ≤ dist v w := hP v hv w hw hwv.symm
  have hD0 : 0 < D3 (dist v w) (dist u w) (dist u v) := hΔ
  have e1 : D3 (dist v w) (dist u w) (dist u v) = D3 (dist u v) (dist u w) (dist v w) :=
    ((D3_cyc (dist u v) (dist u w) (dist v w)).trans
      (D3_swp (dist u w) (dist v w) (dist u v))).symm
  have e2 : G3 (dist v w) (dist u w) (dist u v) = G3 (dist u v) (dist u w) (dist v w) :=
    ((G3_cyc (dist u v) (dist u w) (dist v w)).trans
      (G3_swp (dist u w) (dist v w) (dist u v))).symm
  have hD : 0 < D3 (dist u v) (dist u w) (dist v w) := by
    rw [← e1]; exact hD0
  have hD1 : 0 < D3 (dist u w) (dist v w) (dist u v) := by rw [← D3_cyc]; exact hD
  have ba := le_sqrt8_of e01 (by linarith) (by linarith) hD
  have bb := le_sqrt8_of e02 (by linarith) (by linarith) hD1
  have bc := le_sqrt8_of e12 (by linarith) (by linarith) hD0
  refine ⟨?_, ?_, ba, bb, bc, hD⟩
  · rw [hg, lmfun_fly, gamma3f_factor bc bb ba hD0, gamma3f_factor ba bb bc hD]
    rw [e1, e2]
  · obtain ⟨s, hsd⟩ : ∃ s, s = mxi V [u, v, w, d] := ⟨_, rfl⟩
    obtain ⟨f0, f1, f2, -, -⟩ := mxi_facts hP hb h2 h3
    rw [← hsd] at f0 f1 f2
    have hm3 : mcell 3 V [u, v, w, d] = mcell3 V [u, v, w, d] := by simp [mcell]
    have hXe : mcell 3 V [u, v, w, d] = convexHull ℝ ({u, v, w, s} : Set Space) := by
      rw [hm3, mcell3_explicit, if_pos ⟨h2, h3⟩, ← hsd]
      congr 1
      ext x
      simp only [mem_union, mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        mem_singleton_iff, mem_insert_iff]
      tauto
    obtain ⟨huX, hvX⟩ := edge_mem hP hb (by norm_num) (by norm_num) (nonempty_of_not_null hn)
    rw [dihX_hull_y hP ⟨3, _, rfl, hb⟩ hn hu hv huX hvX hXe, dist_comm u s, dist_comm w s,
      dist_comm v s, f0, f1, f2, sqrt2_fly]

/-- `MCELL3_008`. -/
theorem three_cell_008 (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v w d : Space} (hb : BarV V 3 [u, v, w, d])
    (hn : ¬ NullSet (mcell 3 V [u, v, w, d])) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) :
    0.008 * dihX V (mcell 3 V [u, v, w, d]) u v ≤ cterm V u v (mcell 3 V [u, v, w, d]) := by
  obtain ⟨hg, hd, -, bb, bc, hD⟩ := three_cell_data hP hb hn
  obtain ⟨-, h3⟩ := three_cell_term H hP hb hn
  rw [hl_pair] at hlo hhi
  have ha : critY (dist u v) := ⟨by linarith, by linarith⟩
  have key := cell3_008 H ha bb bc hD
  unfold cterm
  rw [h3, add_zero, three_cell_weight hP hb hn, hg, hd, mul_one_div]
  exact key

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- In a block without a 4-cell, `0.008 * dihX ≤` the term of a cell. -/
theorem block_term_008 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hlo : Flyspeck.hminus ≤ hl [u, v]) (hhi : hl [u, v] ≤ Flyspeck.hplus)
    {i : ℕ} (h4 : ¬ E.four0 i) {X : Set Space} (hX : X ∈ E.block i) :
    0.008 * dihX V X u v ≤ cterm V u v X := by
  have hn : ¬ NullSet X := not_null_of_VX (mem_edgeX_iff.1 hX.1.2).1
  obtain ⟨k, c, d, hk2, hk4, hb, rfl⟩ := edge_cell_form hP hX.1.1 hX.1.2
  rcases cell_cases hk2 hk4 (nonempty_of_not_null hn) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩
  · obtain ⟨h1, h3⟩ := two_cell_term H hP hb hn hhi
    unfold cterm
    rw [h3, add_zero, two_cell_weight hP hb hn hlo hhi, mul_one]
    exact h1
  · exact three_cell_008 H hP hb hn hlo hhi
  · exact absurd ⟨c, d, hb, h, hX⟩ h4

/-- The clause `cell3_008`. -/
theorem cc_cell3_008 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qy E.cc i) :
    0.008 * E.cc.azim i ≤ E.cc.gg i := by
  have hj := Nat.mod_lt i E.pos
  have h4 : ¬ E.four0 (i % n) := hq
  have hbf : (E.block (i % n)).Finite := (E.cells_finite hP hS).subset fun X h => h.1
  show 0.008 * (E.hi (i % n) - az u v (f 0) (f (i % n))) ≤
    ∑ᶠ X ∈ E.block (i % n), cterm V u v X
  rw [← E.block_sum hP hS hj, finsum_mem_eq_finite_toFinset_sum _ hbf,
    finsum_mem_eq_finite_toFinset_sum _ hbf, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro X hX
  exact E.block_term_008 H hP hlo hhi h4 (hbf.mem_toFinset.1 hX)

end LeafEnum

end Kepler.Sample
