/-
The first half of the main statement, stage 31: the cells at an edge in the order of the
azimuth angle (for `OXLZLEZ`; Flyspeck `MCELL_AVOID_LEAVES`, `MCELL_WEDGE_UNIQUE`,
`WEDGE_UNIQUE_CC_CELL` in `packing/OXLZLEZ3.hl`, with other proofs).

An oriented wedge `OWedge X u v A B` of a cell `X` at the edge `{u, v}` goes from the half
plane of `A` to the half plane of `B` in the positive sense.

* `edge_cell_oriented`: a cell at the edge has an oriented wedge, and its angle `dihX` is the
  azimuth angle from `A` to `B`.
* `owedge_start`: the first half plane of the oriented wedge is determined by the cell.
* `owedge_eq_of_start`: if the first half plane of the wedge of `X` is in the wedge of `Y`,
  at its beginning or inside, then `X = Y`.
* `leaf_cell_pos`, `leaf_cell_neg`: the cells at a leaf, whose oriented wedges begin and end
  at the half plane of the leaf.
* `leaf_not_inside`: the half plane of a leaf is not inside the wedge of a cell.
-/
import KeplerSample.LeafSide

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- An oriented wedge of `X` at the axis from `u` to `v`. -/
def OWedge (X : Set Space) (u v A B : Space) : Prop :=
  LocalWedge X u v A B ∧ 0 < triple (v - u) (A - u) (B - u)

theorem localWedge_swap {X : Set Space} {u v A B : Space} (h : LocalWedge X u v A B) :
    LocalWedge X u v B A := by
  obtain ⟨hD, ε, hε, heq⟩ := h
  refine ⟨?_, ε, hε, by rw [Set.pair_comm B A]; exact heq⟩
  rw [triple_swap]
  exact neg_ne_zero.2 hD

/-- The closed wedge of directions is determined by the set. -/
theorem localWedge_wedgeC {X : Set Space} {u v A B A' B' : Space} (h : LocalWedge X u v A B)
    (h' : LocalWedge X u v A' B') {y : Space} (hy : y ∈ wedgeC (v - u) (A - u) (B - u)) :
    y ∈ wedgeC (v - u) (A' - u) (B' - u) := by
  obtain ⟨hD, ε, hε, heq⟩ := h
  obtain ⟨hD', ε', hε', heq'⟩ := h'
  have hny := norm_nonneg y
  obtain ⟨s, hsd⟩ : ∃ s, s = min ε ε' / (2 * (‖y‖ + 1)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (‖y‖ + 1) := by linarith
  have hmin : 0 < min ε ε' := lt_min hε hε'
  have hs : 0 < s := by rw [hsd]; exact div_pos hmin hden
  have hs1 : s * (2 * (‖y‖ + 1)) = min ε ε' := by rw [hsd]; field_simp
  have hsy : s * ‖y‖ < min ε ε' := by nlinarith
  exact (local_mem_iff hD' heq' hs (hsy.trans_le (min_le_right _ _))).1
    ((local_mem_iff hD heq hs (hsy.trans_le (min_le_left _ _))).2 hy)

/-- A cell at an edge has an oriented wedge. -/
theorem edge_cell_oriented {V : Set Space} (hP : Packing V) {X : Set Space}
    (hX : X ∈ mcellSet V) {u v : Space} (he : ({u, v} : Set Space) ∈ edgeX V X) :
    ∃ A B, OWedge X u v A B ∧ dihX V X u v = azim 0 (v - u) (A - u) (B - u) := by
  obtain ⟨A, B, hw, hd⟩ := edge_cell_wedge hP hX he
  rcases lt_or_gt_of_ne hw.1 with hneg | hpos
  · have hpos' : 0 < triple (v - u) (B - u) (A - u) := by rw [triple_swap]; linarith
    exact ⟨B, A, ⟨localWedge_swap hw, hpos'⟩, by
      rw [hd, dihV_swap', dihV_origin, azim_dihV hpos']⟩
  · exact ⟨A, B, ⟨hw, hpos⟩, by rw [hd, dihV_origin, azim_dihV hpos]⟩

/-- The first half plane of an oriented wedge is determined by the set. -/
theorem owedge_start {X : Set Space} {u v A B A' B' : Space} (h : OWedge X u v A B)
    (h' : OWedge X u v A' B') : azim 0 (v - u) (A' - u) (A - u) = 0 := by
  obtain ⟨hw, hD⟩ := h
  obtain ⟨hw', hD'⟩ := h'
  have ha : A - u ∈ wedgeC (v - u) (A - u) (B - u) :=
    ⟨by rw [triple_self_23, mul_zero], mul_self_nonneg _⟩
  have ha' : A' - u ∈ wedgeC (v - u) (A' - u) (B' - u) :=
    ⟨by rw [triple_self_23, mul_zero], mul_self_nonneg _⟩
  obtain ⟨t1, t2⟩ := localWedge_wedgeC hw hw' ha
  obtain ⟨t3, -⟩ := localWedge_wedgeC hw' hw ha'
  rw [mul_nonneg_iff_of_pos_left hD'] at t1 t2
  rw [mul_nonneg_iff_of_pos_left hD] at t3
  have hsw : triple (v - u) (A - u) (A' - u) = -triple (v - u) (A' - u) (A - u) :=
    triple_swap _ _ _
  have hz : triple (v - u) (A' - u) (A - u) = 0 := by linarith
  have hnc' : ¬ Collinear ℝ {0, v - u, A' - u} := not_collinear_of_triple hD'.ne'
  have hnc : ¬ Collinear ℝ {0, v - u, A - u} := not_collinear_of_triple hD.ne'
  have hncb' : ¬ Collinear ℝ {0, v - u, B' - u} :=
    not_collinear_of_triple (b := B' - u) (c := A' - u)
      (by rw [triple_swap]; exact neg_ne_zero.2 hD'.ne')
  obtain ⟨k, -, hk, e⟩ := triple_eq_sin hnc' (A - u)
  rw [hz] at e
  have hsin : sin (azim 0 (v - u) (A' - u) (A - u)) = 0 := by
    rcases mul_eq_zero.1 e.symm with h0 | h0
    · exact absurd h0 (hk hnc).ne'
    · exact h0
  by_contra hne
  have h0 := azim_nonneg 0 (v - u) (A' - u) (A - u)
  have h2 := azim_lt 0 (v - u) (A' - u) (A - u)
  have hpi : azim 0 (v - u) (A' - u) (A - u) = π := by
    have hs' : sin (azim 0 (v - u) (A' - u) (A - u) - π) = 0 := by rw [sin_sub_pi, hsin, neg_zero]
    have hpos : 0 < azim 0 (v - u) (A' - u) (A - u) := lt_of_le_of_ne h0 (Ne.symm hne)
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith [pi_pos])).1 hs'
    linarith
  obtain ⟨k', -, hk', e'⟩ := triple_eq_sin_sub hnc' (A - u) (B' - u)
  obtain ⟨-, g0, gπ⟩ := mu_wedge hD'
  rw [hpi, sin_sub_pi] at e'
  have hsp : 0 < sin (azim 0 (v - u) (A' - u) (B' - u)) := sin_pos_of_pos_of_lt_pi g0 gπ
  have := mul_pos (hk' hnc hncb') hsp
  rw [e'] at t2
  linarith

theorem exists_small {T1 T2 T3 T4 : ℝ} (hT3 : 0 < T3) (h : 0 < T1 ∨ (T1 = 0 ∧ 0 < T2)) :
    ∃ s : ℝ, 0 < s ∧ 0 < T1 + s * T2 ∧ 0 < T3 + s * T4 := by
  have key : ∀ s : ℝ, 0 < s → s ≤ T3 / (2 * (|T4| + 1)) → 0 < T3 + s * T4 := by
    intro s hs hle
    have hd : 0 < 2 * (|T4| + 1) := by have := abs_nonneg T4; linarith
    have h1 := (le_div_iff₀ hd).1 hle
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le T4) hs.le
    have h3 := mul_nonneg hs.le (abs_nonneg T4)
    nlinarith
  have hp3 : 0 < T3 / (2 * (|T4| + 1)) :=
    div_pos hT3 (by have := abs_nonneg T4; linarith)
  rcases h with h | ⟨h, h2⟩
  · have hp1 : 0 < T1 / (2 * (|T2| + 1)) :=
      div_pos h (by have := abs_nonneg T2; linarith)
    refine ⟨min (T3 / (2 * (|T4| + 1))) (T1 / (2 * (|T2| + 1))), lt_min hp3 hp1, ?_,
      key _ (lt_min hp3 hp1) (min_le_left _ _)⟩
    exact (fun s hs hle => by
      have hd : 0 < 2 * (|T2| + 1) := by have := abs_nonneg T2; linarith
      have h1 := (le_div_iff₀ hd).1 hle
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le T2) hs.le
      have h3 := mul_nonneg hs.le (abs_nonneg T2)
      nlinarith : ∀ s : ℝ, 0 < s → s ≤ T1 / (2 * (|T2| + 1)) → 0 < T1 + s * T2) _
        (lt_min hp3 hp1) (min_le_right _ _)
  · refine ⟨T3 / (2 * (|T4| + 1)), hp3, ?_, key _ hp3 le_rfl⟩
    rw [h, zero_add]
    exact mul_pos hp3 h2

set_option maxHeartbeats 1600000 in
/-- If the wedge of `X` begins in the wedge of `Y`, not at its end, the cells are equal. -/
theorem owedge_eq_of_start {V : Set Space} (hP : Packing V) {X Y : Set Space}
    (hX : X ∈ mcellSet V) (hY : Y ∈ mcellSet V) {u v A B A' B' : Space}
    (h : OWedge X u v A B) (h' : OWedge Y u v A' B')
    (hlt : azim 0 (v - u) (A' - u) (A - u) < azim 0 (v - u) (A' - u) (B' - u)) : X = Y := by
  obtain ⟨hw, hD⟩ := h
  obtain ⟨hw', hD'⟩ := h'
  have hnc' : ¬ Collinear ℝ {0, v - u, A' - u} := not_collinear_of_triple hD'.ne'
  have hnc : ¬ Collinear ℝ {0, v - u, A - u} := not_collinear_of_triple hD.ne'
  have hncb' : ¬ Collinear ℝ {0, v - u, B' - u} :=
    not_collinear_of_triple (b := B' - u) (c := A' - u)
      (by rw [triple_swap]; exact neg_ne_zero.2 hD'.ne')
  obtain ⟨-, g0, gπ⟩ := mu_wedge hD'
  have h0 := azim_nonneg 0 (v - u) (A' - u) (A - u)
  -- the four triple products
  obtain ⟨k3, -, hk3, e3⟩ := triple_eq_sin_sub hnc' (A - u) (B' - u)
  have hT3 : 0 < triple (v - u) (A - u) (B' - u) := by
    rw [e3]
    exact mul_pos (hk3 hnc hncb') (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hT1 : 0 < triple (v - u) (A' - u) (A - u) ∨
      (triple (v - u) (A' - u) (A - u) = 0 ∧ 0 < triple (v - u) (A' - u) (B - u)) := by
    obtain ⟨k1, -, hk1, e1⟩ := triple_eq_sin hnc' (A - u)
    rcases h0.lt_or_eq with hp | hz
    · left
      rw [e1]
      exact mul_pos (hk1 hnc) (sin_pos_of_pos_of_lt_pi hp (by linarith))
    · right
      refine ⟨by rw [e1, ← hz, sin_zero, mul_zero], ?_⟩
      obtain ⟨ρ, hh, hρ, hae⟩ := azim_eq_zero_imp hnc' hnc hz.symm
      simp only [sub_zero] at hae
      have : triple (v - u) (A - u) (B - u) = ρ * triple (v - u) (A' - u) (B - u) := by
        rw [hae]; tr
      rw [this] at hD
      exact (mul_pos_iff_of_pos_left hρ).1 hD
  obtain ⟨s, hs, hs1, hs2⟩ := exists_small (T2 := triple (v - u) (A' - u) (B - u))
    (T4 := triple (v - u) (B - u) (B' - u)) hT3 hT1
  obtain ⟨y, hyd⟩ : ∃ y, y = (A - u) + s • (B - u) := ⟨_, rfl⟩
  have x1 : triple (v - u) (A - u) y = s * triple (v - u) (A - u) (B - u) := by rw [hyd]; tr
  have x2 : triple (v - u) y (B - u) = triple (v - u) (A - u) (B - u) := by rw [hyd]; tr
  have x3 : triple (v - u) (A' - u) y =
      triple (v - u) (A' - u) (A - u) + s * triple (v - u) (A' - u) (B - u) := by rw [hyd]; tr
  have x4 : triple (v - u) y (B' - u) =
      triple (v - u) (A - u) (B' - u) + s * triple (v - u) (B - u) (B' - u) := by rw [hyd]; tr
  have hyX : y ∈ wedgeO (v - u) (A - u) (B - u) := by
    show 0 < triple (v - u) (A - u) (B - u) * triple (v - u) (A - u) y ∧
      0 < triple (v - u) (A - u) (B - u) * triple (v - u) y (B - u)
    rw [x1, x2]
    exact ⟨mul_pos hD (mul_pos hs hD), mul_pos hD hD⟩
  have hyY : y ∈ wedgeO (v - u) (A' - u) (B' - u) := by
    show 0 < triple (v - u) (A' - u) (B' - u) * triple (v - u) (A' - u) y ∧
      0 < triple (v - u) (A' - u) (B' - u) * triple (v - u) y (B' - u)
    rw [x3, x4]
    exact ⟨mul_pos hD' hs1, mul_pos hD' hs2⟩
  by_contra hne
  exact Set.disjoint_left.1 (edge_cells_disjoint hP hX hY hne hw hw') hyX hyY

/-- The cell at a leaf on the positive side: its oriented wedge begins at the leaf. -/
theorem leaf_cell_pos {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w : Space}
    (hleaf : Leaf V [u, v, w]) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, w, d] ∧
      ¬ NullSet (mcell k V [u, v, w, d]) ∧
      OWedge (mcell k V [u, v, w, d]) u v w (cellB V k [u, v, w, d]) := by
  obtain ⟨k, d, hk, hb, hn, eA, hsgn⟩ := leaf_side hP hS hleaf (σ := 1) (Or.inl rfl)
  rw [one_mul] at hsgn
  have hw := cell_localWedge hP hb (by rcases hk with rfl | rfl <;> norm_num)
    (by rcases hk with rfl | rfl <;> norm_num) hn
  rw [eA] at hw
  exact ⟨k, d, hk, hb, hn, hw, hsgn⟩

/-- The cell at a leaf on the negative side: its oriented wedge ends at the leaf. -/
theorem leaf_cell_neg {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w : Space}
    (hleaf : Leaf V [u, v, w]) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, w, d] ∧
      ¬ NullSet (mcell k V [u, v, w, d]) ∧
      OWedge (mcell k V [u, v, w, d]) u v (cellB V k [u, v, w, d]) w := by
  obtain ⟨k, d, hk, hb, hn, eA, hsgn⟩ := leaf_side hP hS hleaf (σ := -1) (Or.inr rfl)
  have hw := cell_localWedge hP hb (by rcases hk with rfl | rfl <;> norm_num)
    (by rcases hk with rfl | rfl <;> norm_num) hn
  rw [eA] at hw
  refine ⟨k, d, hk, hb, hn, localWedge_swap hw, ?_⟩
  rw [triple_swap]
  linarith

/-- The half plane of a leaf is not inside the wedge of a cell. -/
theorem leaf_not_inside {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w : Space}
    (hleaf : Leaf V [u, v, w]) {X : Set Space} (hX : X ∈ mcellSet V) {A B : Space}
    (h : OWedge X u v A B) (h0 : 0 < azim 0 (v - u) (A - u) (w - u)) :
    azim 0 (v - u) (A - u) (B - u) ≤ azim 0 (v - u) (A - u) (w - u) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, d, -, hb, -, hY⟩ := leaf_cell_pos hP hS hleaf
  have heq := owedge_eq_of_start hP ⟨k, _, rfl, hb⟩ hX hY h hlt
  rw [heq] at hY
  have := owedge_start hY h
  linarith

end Kepler.Sample
