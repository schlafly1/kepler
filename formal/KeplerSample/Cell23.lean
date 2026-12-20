/-
The first half of the main statement, stage 41: the two 3-cells at the ends of a block
without a 4-cell (for `OXLZLEZ`; Flyspeck `real_model_cell23_008`, `GAMMAX_008a`,
`GAMMAX_008b`, `mcell3_gammaX_gamma3f`, `mcell3_dihX_dih_y`, `critical_weight1` in
`packing/OXLZLEZ3.hl`, with other proofs).

* `LeafEnum.block_23_008`: the sum of a block without a 4-cell is at least the terms of its
  two end cells, each less `0.008` times its angle, plus `0.008` times the angle of the block.
* `LeafEnum.cellA_explicit`, `cellB_explicit`: the term and the angle of the end cells as
  functions of the distances.
* `wt3_one`: the weight count is `1` when the two other distances are less than `2 hminus`.
-/
import KeplerSample.Cell3Edge

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem wt3_one {a b c : ℝ} (ha : critY a) (hb : b < 2 * Flyspeck.hminus)
    (hc : c < 2 * Flyspeck.hminus) : (wt3 a b c : ℝ) = 1 := by
  have nb : ¬ critY b := fun h => by linarith [h.1]
  have nc : ¬ critY c := fun h => by linarith [h.1]
  unfold wt3
  rw [if_pos ha, if_neg nb, if_neg nc]
  norm_num

/-- The term and the angle of a 3-cell at an edge. -/
theorem three_cell_explicit (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v w d : Space} (hb : BarV V 3 [u, v, w, d])
    (hn : ¬ NullSet (mcell 3 V [u, v, w, d])) :
    cterm V u v (mcell 3 V [u, v, w, d]) =
        Flyspeck.gamma3f (dist u v) (dist u w) (dist v w) Flyspeck.sqrt2 Flyspeck.lmfun /
          (wt3 (dist u v) (dist u w) (dist v w) : ℝ) ∧
      dihX V (mcell 3 V [u, v, w, d]) u v =
        Flyspeck.dih_y (dist u v) (dist u w) Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2
          (dist v w) ∧
      (2 ≤ dist u w ∧ dist u w ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist v w ∧ dist v w ≤ Flyspeck.sqrt8) ∧
      0 < D3 (dist u v) (dist u w) (dist v w) := by
  obtain ⟨hg, hd, -, bb, bc, hD⟩ := three_cell_data hP hb hn
  obtain ⟨-, h3⟩ := three_cell_term H hP hb hn
  refine ⟨?_, hd, bb, bc, hD⟩
  unfold cterm
  rw [h3, add_zero, three_cell_weight hP hb hn, hg, mul_one_div]

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

theorem cellA_explicit (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i) :
    cterm V u v (E.cellA i) =
        Flyspeck.gamma3f (dist u v) (dist u (f i)) (dist v (f i)) Flyspeck.sqrt2
          Flyspeck.lmfun / (wt3 (dist u v) (dist u (f i)) (dist v (f i)) : ℝ) ∧
      dihX V (E.cellA i) u v =
        Flyspeck.dih_y (dist u v) (dist u (f i)) Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2
          (dist v (f i)) ∧
      (2 ≤ dist u (f i) ∧ dist u (f i) ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist v (f i) ∧ dist v (f i) ≤ Flyspeck.sqrt8) ∧
      0 < D3 (dist u v) (dist u (f i)) (dist v (f i)) := by
  obtain ⟨d, hb, hn, e⟩ := E.cellA_three hP hS hi h4
  rw [e]
  exact three_cell_explicit H hP hb hn

theorem cellB_explicit (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i) :
    cterm V u v (E.cellB i) =
        Flyspeck.gamma3f (dist u v) (dist u (f (i + 1))) (dist v (f (i + 1))) Flyspeck.sqrt2
          Flyspeck.lmfun / (wt3 (dist u v) (dist u (f (i + 1))) (dist v (f (i + 1))) : ℝ) ∧
      dihX V (E.cellB i) u v =
        Flyspeck.dih_y (dist u v) (dist u (f (i + 1))) Flyspeck.sqrt2 Flyspeck.sqrt2
          Flyspeck.sqrt2 (dist v (f (i + 1))) ∧
      (2 ≤ dist u (f (i + 1)) ∧ dist u (f (i + 1)) ≤ Flyspeck.sqrt8) ∧
      (2 ≤ dist v (f (i + 1)) ∧ dist v (f (i + 1)) ≤ Flyspeck.sqrt8) ∧
      0 < D3 (dist u v) (dist u (f (i + 1))) (dist v (f (i + 1))) := by
  obtain ⟨d, hb, hn, e⟩ := E.cellB_three hP hS hi h4
  rw [e]
  exact three_cell_explicit H hP hb hn

/-- `real_model_cell23_008`, `GAMMAX_008a`, `GAMMAX_008b`. -/
theorem block_23_008 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i) :
    (cterm V u v (E.cellA i) - 0.008 * dihX V (E.cellA i) u v) +
        (cterm V u v (E.cellB i) - 0.008 * dihX V (E.cellB i) u v) +
        0.008 * (E.hi i - az u v (f 0) (f i)) ≤ ∑ᶠ X ∈ E.block i, cterm V u v X ∧
      0 ≤ cterm V u v (E.cellA i) - 0.008 * dihX V (E.cellA i) u v ∧
      0 ≤ cterm V u v (E.cellB i) - 0.008 * dihX V (E.cellB i) u v := by
  classical
  obtain ⟨kA, dA, -, -, -, -, hAm⟩ := E.cellA_form hP hS hi
  obtain ⟨kB, dB, -, -, -, -, hBm⟩ := E.cellB_form hP hS hi
  have hne := E.cellA_ne_cellB hP hS hi h4
  have hbf : (E.block i).Finite := (E.cells_finite hP hS).subset fun X h => h.1
  have t : ∀ X ∈ E.block i, 0 ≤ cterm V u v X - 0.008 * dihX V X u v := fun X hX => by
    have := E.block_term_008 H hP hlo hhi h4 hX
    linarith
  refine ⟨?_, t _ hAm, t _ hBm⟩
  have hsum : ∑ X ∈ hbf.toFinset, (cterm V u v X - 0.008 * dihX V X u v) =
      ∑ᶠ X ∈ E.block i, cterm V u v X - 0.008 * (E.hi i - az u v (f 0) (f i)) := by
    rw [← E.block_sum hP hS hi, finsum_mem_eq_finite_toFinset_sum _ hbf,
      finsum_mem_eq_finite_toFinset_sum _ hbf, Finset.sum_sub_distrib, Finset.mul_sum]
  have hle : ∑ X ∈ ({E.cellA i, E.cellB i} : Finset (Set Space)),
      (cterm V u v X - 0.008 * dihX V X u v) ≤
      ∑ X ∈ hbf.toFinset, (cterm V u v X - 0.008 * dihX V X u v) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro X hX
      rw [Finset.mem_insert, Finset.mem_singleton] at hX
      rw [hbf.mem_toFinset]
      rcases hX with rfl | rfl
      · exact hAm
      · exact hBm
    · intro X hX _
      exact t X (hbf.mem_toFinset.1 hX)
  rw [Finset.sum_pair hne, hsum] at hle
  linarith

end LeafEnum

end Kepler.Sample
