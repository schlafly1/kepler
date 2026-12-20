/-
The first half of the main statement, stage 38: the blocks without a 4-cell (for `OXLZLEZ`;
Flyspeck `real_model_3a`, `real_model_3b`, `real_model_cell23`, `EDGE_IMP_K23` in
`packing/OXLZLEZ3.hl`, with other proofs).

* `LeafEnum.block_term_nonneg`: in a block without a 4-cell at a critical edge the terms of
  the cells are not negative.
* `LeafEnum.cc_g3a_nonneg`, `cc_g3b_nonneg`, `cc_cell23`: the clauses `g3a_nonneg`,
  `g3b_nonneg`, `cell23` of `Oxl.RealModel` for the data `LeafEnum.cc`.
-/
import KeplerSample.LeafEta

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- In a block without a 4-cell the terms are not negative. -/
theorem block_term_nonneg (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (h4 : ¬ E.four0 i)
    {X : Set Space} (hX : X ∈ E.block i) : 0 ≤ cterm V u v X := by
  have hn : ¬ NullSet X := not_null_of_VX (mem_edgeX_iff.1 hX.1.2).1
  obtain ⟨k, c, d, hk2, hk4, hb, rfl⟩ := edge_cell_form hP hX.1.1 hX.1.2
  rcases cell_cases hk2 hk4 (nonempty_of_not_null hn) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩
  · exact two_cell_nonneg H hP hb hn hhi
  · exact three_cell_nonneg H hP hb hn
  · exact absurd ⟨c, d, hb, h, hX⟩ h4

theorem cellA_term (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i) :
    0 ≤ gammaX V (E.cellA i) lmfun * criticalWeight V (E.cellA i) ∧
      cterm V u v (E.cellA i) = gammaX V (E.cellA i) lmfun * criticalWeight V (E.cellA i) := by
  obtain ⟨d, hb, hn, e⟩ := E.cellA_three hP hS hi h4
  obtain ⟨h1, h3⟩ := three_cell_term H hP hb hn
  rw [e]
  refine ⟨mul_nonneg h1 (critWeight_bounds V _).1, ?_⟩
  unfold cterm
  rw [h3, add_zero]

theorem cellB_term (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i) :
    0 ≤ gammaX V (E.cellB i) lmfun * criticalWeight V (E.cellB i) ∧
      cterm V u v (E.cellB i) = gammaX V (E.cellB i) lmfun * criticalWeight V (E.cellB i) := by
  obtain ⟨d, hb, hn, e⟩ := E.cellB_three hP hS hi h4
  obtain ⟨h1, h3⟩ := three_cell_term H hP hb hn
  rw [e]
  refine ⟨mul_nonneg h1 (critWeight_bounds V _).1, ?_⟩
  unfold cterm
  rw [h3, add_zero]

/-- The clause `g3a_nonneg`. -/
theorem cc_g3a_nonneg (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (i : ℕ) (hq : Oxl.qy E.cc i) : 0 ≤ E.cc.gg3a i :=
  (E.cellA_term H hP hS (Nat.mod_lt i E.pos) hq).1

/-- The clause `g3b_nonneg`. -/
theorem cc_g3b_nonneg (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (i : ℕ) (hq : Oxl.qy E.cc i) : 0 ≤ E.cc.gg3b i :=
  (E.cellB_term H hP hS (Nat.mod_lt i E.pos) hq).1

/-- The clause `cell23`. -/
theorem cc_cell23 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ)
    (hq : Oxl.qy E.cc i) : E.cc.gg3a i + E.cc.gg3b i ≤ E.cc.gg i := by
  classical
  have hj := Nat.mod_lt i E.pos
  have h4 : ¬ E.four0 (i % n) := hq
  obtain ⟨-, eA⟩ := E.cellA_term H hP hS hj h4
  obtain ⟨-, eB⟩ := E.cellB_term H hP hS hj h4
  obtain ⟨kA, dA, -, -, -, -, hAm⟩ := E.cellA_form hP hS hj
  obtain ⟨kB, dB, -, -, -, -, hBm⟩ := E.cellB_form hP hS hj
  have hne := E.cellA_ne_cellB hP hS hj h4
  have hbf : (E.block (i % n)).Finite := (E.cells_finite hP hS).subset fun X h => h.1
  show gammaX V (E.cellA (i % n)) lmfun * criticalWeight V (E.cellA (i % n)) +
      gammaX V (E.cellB (i % n)) lmfun * criticalWeight V (E.cellB (i % n)) ≤
    ∑ᶠ X ∈ E.block (i % n), cterm V u v X
  rw [finsum_mem_eq_finite_toFinset_sum _ hbf, ← eA, ← eB, ← Finset.sum_pair hne]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro X hX
    rw [Finset.mem_insert, Finset.mem_singleton] at hX
    rw [hbf.mem_toFinset]
    rcases hX with rfl | rfl
    · exact hAm
    · exact hBm
  · intro X hX _
    exact E.block_term_nonneg H hP hhi h4 (hbf.mem_toFinset.1 hX)

end LeafEnum

end Kepler.Sample
