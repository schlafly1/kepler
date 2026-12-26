/-
The first half of the main statement, stage 36: the cell cluster inequality from the
estimates of the model (for `OXLZLEZ`; Flyspeck `CELL_CLUSTER_ESTIMATE_PROPS`, `OXLZLEZ` in
`packing/OXLZLEZ3.hl`, with other proofs).

* `three_cell_term`: the term of a 3-cell at an edge is `gammaX` times the weight, and is
  not negative.
* `no_leaf_nonneg`: at a critical edge with no 4-cell the sum of the terms is not negative.
* `EdgeModel_concl`: the estimates of the model, `Oxl.RealModel` and the clause `eta_small`,
  for the data `LeafEnum.cc` at a critical edge.  Proved in a later file.
* `OXLZLEZ_of_edgeModel`: `EdgeModel_concl → OXLZLEZ_concl`.
-/
import KeplerSample.EdgeModel
import KeplerSample.Tskajxy3b

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The term of a 3-cell at an edge. -/
theorem three_cell_term (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v c d : Space} (hb : BarV V 3 [u, v, c, d])
    (hn : ¬ NullSet (mcell 3 V [u, v, c, d])) :
    0 ≤ gammaX V (mcell 3 V [u, v, c, d]) lmfun ∧
      betaBumpV1 V {u, v} (mcell 3 V [u, v, c, d]) = 0 := by
  refine ⟨gammaX_three_nonneg H hP hb hn, ?_⟩
  unfold betaBumpV1
  rw [if_neg]
  rintro ⟨hXm, -, -, ⟨a, b, hab, hedge', -, -⟩, -⟩
  have hne : a ≠ b := (mem_edgeX_iff.1 hedge').2.2
  have key : ∀ x, x ∈ VX V (mcell 3 V [u, v, c, d]) \ {u, v} → x = c := by
    intro x hx
    have hx2 := hx.1
    rw [VX_eq hP hXm hn] at hx2
    have hx3 := (mem_V_mcell hP hb (by norm_num : 3 ≤ 4) hx2.1 hx2.2).2
    have hx4 := hx.2
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hx3
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx4
    rcases hx3 with h | h | h
    · exact absurd h hx4.1
    · exact absurd h hx4.2
    · exact h
  have ha : a = c := key a (by rw [hab]; exact Set.mem_insert _ _)
  have hb' : b = c := key b (by rw [hab]; exact Set.mem_insert_of_mem _ rfl)
  exact hne (ha.trans hb'.symm)

theorem three_cell_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v c d : Space} (hb : BarV V 3 [u, v, c, d])
    (hn : ¬ NullSet (mcell 3 V [u, v, c, d])) : 0 ≤ cterm V u v (mcell 3 V [u, v, c, d]) := by
  obtain ⟨h1, h3⟩ := three_cell_term H hP hb hn
  unfold cterm
  rw [h3, add_zero]
  exact mul_nonneg h1 (critWeight_bounds V _).1

/-- At a critical edge with no 4-cell the sum of the terms is not negative. -/
theorem no_leaf_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v : Space} (h2 : hl [u, v] ≤ Flyspeck.hplus)
    (hemp : ¬ (sLeaves V u v).Nonempty) : 0 ≤ ∑ᶠ X ∈ EC V u v, cterm V u v X := by
  refine finsum_nonneg fun X => finsum_nonneg fun hX => ?_
  have hn : ¬ NullSet X := not_null_of_VX (mem_edgeX_iff.1 hX.2).1
  obtain ⟨k, c, d, hk2, hk4, hb, rfl⟩ := edge_cell_form hP hX.1 hX.2
  rcases cell_cases hk2 hk4 (nonempty_of_not_null hn) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩
  · exact two_cell_nonneg H hP hb hn h2
  · exact three_cell_nonneg H hP hb hn
  · exact absurd ⟨c, d, hb, h⟩ hemp

/-- The estimates of the model at a critical edge: `Oxl.RealModel` and the clause `eta_small`
of `Oxl.BoolModel`.  Proved in a later file. -/
def EdgeModel_concl : Prop :=
  Flyspeck.P_pack_nonlinear_non_ox3q1h → Flyspeck.P_ox3q1h →
    ∀ (V : Set Space), Packing V → Saturated V →
    ∀ (u v : Space) (n : ℕ) (f : ℕ → Space) (E : LeafEnum V u v n f),
      Flyspeck.hminus ≤ hl [u, v] → hl [u, v] ≤ Flyspeck.hplus →
      Oxl.RealModel E.cc ∧
        ∀ i, hl [u, v, f i] < 1.34 →
          dist u (f i) < 2 * Flyspeck.hminus ∧ dist v (f i) < 2 * Flyspeck.hminus

/-- The cell cluster inequality from the estimates of the model. -/
theorem OXLZLEZ_of_edgeModel (h : EdgeModel_concl) : OXLZLEZ_concl := by
  intro H1 H2 V hP hS
  apply cluster_reduce
  intro u v huv hlo hhi
  have hset : {X | ({u, v} : Set Space) ∈ edgeX V X ∧ X ∈ mcellSet V} = EC V u v := by
    ext X
    exact and_comm
  rw [hset]
  show 0 ≤ ∑ᶠ X ∈ EC V u v, cterm V u v X
  by_cases hne : (sLeaves V u v).Nonempty
  · obtain ⟨n, f, E⟩ := exists_leafEnum hP hS hne
    obtain ⟨hr, heta⟩ := h H1 H2 V hP hS u v n f E hlo hhi
    have := Oxl.GRHIDFA E.cc (E.cc_boolModel heta) (E.cc_boolPrep hP hS) hr
    rw [← E.cc_sum_gg hP hS]
    exact this
  · exact no_leaf_nonneg H1 hP hhi hne

end Kepler.Sample
