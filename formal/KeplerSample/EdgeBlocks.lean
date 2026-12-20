/-
The first half of the main statement, stage 34: the blocks of cells between consecutive
leaves (for `OXLZLEZ`; Flyspeck `azim_mcell`, `gg_mcell`, `SUM_AZIM_MCELL`, `SUM_GG_MCELL`,
`AZIM_MCELL_FOUR` in `packing/OXLZLEZ3.hl`, with other proofs).

For a list `E : LeafEnum V u v n f` of the leaves of the 4-cells at an edge:

* `E.block i`: the cells at the edge whose interval begins from the angle of `f i` up to the
  angle of the next leaf.
* `LeafEnum.block_sum`: the angles `dihX` of the cells of a block add up to the angle from
  `f i` to the next leaf.
* `LeafEnum.block_sum_all`: a sum over the cells at the edge is the sum over the blocks.
* `LeafEnum.four_block`: a block with a 4-cell has no other cell, and the 4-cell is
  `[u, v, f i, f (i + 1)]` in one of the two orders.
-/
import KeplerSample.LeafEnum

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem leaf_hl_edge {V : Set Space} (hP : Packing V) {u v w : Space} (h : Leaf V [u, v, w]) :
    hl [u, v] < √2 := by
  have h1 := XNHPWAB4 V [u, v, w] 2 hP h.1 h.2 1 2 (by norm_num) le_rfl
  rw [truncateSimplex_eq_take (by simp), truncateSimplex_eq_take (by simp)] at h1
  have h2 : hl [u, v] < hl [u, v, w] := h1
  exact h2.trans h.2

/-! ### Intervals of the line -/

/-- Disjoint intervals in `[c, d]` have total length at most `d - c`. -/
theorem pack_le {ι : Type*} (T : Finset ι) (s θ : ι → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hθ : ∀ x ∈ T, 0 ≤ θ x) (hin : ∀ x ∈ T, c ≤ s x ∧ s x + θ x ≤ d)
    (hdisj : ∀ x ∈ T, ∀ y ∈ T, s y ≤ s x → s x < s y + θ y → x = y) :
    ∑ x ∈ T, θ x ≤ d - c := by
  have hpd : Set.PairwiseDisjoint (↑T : Set ι) (fun x => Ico (s x) (s x + θ x)) := by
    intro x hx y hy hne
    show Disjoint (Ico (s x) (s x + θ x)) (Ico (s y) (s y + θ y))
    rw [Set.disjoint_left]
    rintro t ⟨a1, a2⟩ ⟨b1, b2⟩
    rcases le_total (s y) (s x) with h | h
    · exact hne (hdisj x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) h (by linarith))
    · exact hne (hdisj y (Finset.mem_coe.1 hy) x (Finset.mem_coe.1 hx) h (by linarith)).symm
  have hm := measure_biUnion_finset (μ := (volume : Measure ℝ)) hpd
    (fun x _ => measurableSet_Ico)
  have hsub : (⋃ x ∈ T, Ico (s x) (s x + θ x)) ⊆ Icc c d := by
    intro t ht
    simp only [mem_iUnion, exists_prop] at ht
    obtain ⟨x, hx, a1, a2⟩ := ht
    obtain ⟨b1, b2⟩ := hin x hx
    exact ⟨by linarith, by linarith⟩
  have hle := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hm, Real.volume_Icc] at hle
  simp only [Real.volume_Ico, add_sub_cancel_left] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg hθ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hle

/-- Disjoint intervals of total length `L` in `[0, L]`: the intervals that begin in `[a, b)`
have total length `b - a`, when neither `a` nor `b` is inside an interval. -/
theorem tiling_block {ι : Type*} (S T : Finset ι) (s θ : ι → ℝ) {L a b : ℝ}
    (hθ : ∀ x ∈ S, 0 < θ x) (hin : ∀ x ∈ S, 0 ≤ s x ∧ s x + θ x ≤ L)
    (hdisj : ∀ x ∈ S, ∀ y ∈ S, s y ≤ s x → s x < s y + θ y → x = y)
    (hsum : ∑ x ∈ S, θ x = L) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hca : ∀ x ∈ S, s x < a → s x + θ x ≤ a) (hcb : ∀ x ∈ S, s x < b → s x + θ x ≤ b)
    (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ a ≤ s x ∧ s x < b) : ∑ x ∈ T, θ x = b - a := by
  classical
  have e1 := Finset.sum_filter_add_sum_filter_not S (fun x => s x < a) θ
  have e2 := Finset.sum_filter_add_sum_filter_not (S.filter fun x => ¬ s x < a)
    (fun x => s x < b) θ
  have m1 : ∀ x ∈ S.filter (fun x => s x < a), x ∈ S ∧ s x < a := fun x hx =>
    Finset.mem_filter.1 hx
  have m2 : ∀ x ∈ (S.filter fun x => ¬ s x < a).filter (fun x => s x < b),
      x ∈ S ∧ a ≤ s x ∧ s x < b := by
    intro x hx
    simp only [Finset.mem_filter, not_lt] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have m3 : ∀ x ∈ (S.filter fun x => ¬ s x < a).filter (fun x => ¬ s x < b),
      x ∈ S ∧ b ≤ s x := by
    intro x hx
    simp only [Finset.mem_filter, not_lt] at hx
    exact ⟨hx.1.1, hx.2⟩
  have p1 : ∑ x ∈ S.filter (fun x => s x < a), θ x ≤ a - 0 :=
    pack_le _ s θ ha (fun x hx => (hθ x (m1 x hx).1).le)
      (fun x hx => ⟨(hin x (m1 x hx).1).1, hca x (m1 x hx).1 (m1 x hx).2⟩)
      (fun x hx y hy => hdisj x (m1 x hx).1 y (m1 y hy).1)
  have p2 : ∑ x ∈ (S.filter fun x => ¬ s x < a).filter (fun x => s x < b), θ x ≤ b - a :=
    pack_le _ s θ hab (fun x hx => (hθ x (m2 x hx).1).le)
      (fun x hx => ⟨(m2 x hx).2.1, hcb x (m2 x hx).1 (m2 x hx).2.2⟩)
      (fun x hx y hy => hdisj x (m2 x hx).1 y (m2 y hy).1)
  have p3 : ∑ x ∈ (S.filter fun x => ¬ s x < a).filter (fun x => ¬ s x < b), θ x ≤ L - b :=
    pack_le _ s θ hb (fun x hx => (hθ x (m3 x hx).1).le)
      (fun x hx => ⟨(m3 x hx).2, (hin x (m3 x hx).1).2⟩)
      (fun x hx y hy => hdisj x (m3 x hx).1 y (m3 y hy).1)
  have e3 : T = (S.filter fun x => ¬ s x < a).filter (fun x => s x < b) := by
    ext x
    rw [hT]
    simp only [Finset.mem_filter, not_lt]
    tauto
  rw [e3]
  linarith

/-! ### The blocks -/

theorem four_cell_swap {V : Set Space} (u v c d : Space) :
    mcell 4 V [u, v, c, d] = mcell 4 V [u, v, d, c] := by
  have hs : ({x | x ∈ [u, v, c, d]} : Set Space) = {x | x ∈ [u, v, d, c]} := by
    ext x
    simp only [mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hh : hl [u, v, c, d] = hl [u, v, d, c] := by
    unfold hl
    rw [hs]
  rw [mcell_ge_four le_rfl V _, mcell_ge_four le_rfl V _]
  unfold mcell4
  rw [hh, hs]

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- The cells whose interval begins from the angle of `f i` up to that of the next leaf. -/
def block (E : LeafEnum V u v n f) (i : ℕ) : Set (Set Space) :=
  {X | X ∈ EC V u v ∧ az u v (f 0) (f i) ≤ startAz u v (f 0) X ∧
    startAz u v (f 0) X < E.hi i}

theorem cells_finite (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) :
    (EC V u v).Finite := by
  obtain ⟨hu, hv, -, huv, -, -⟩ := leaf_basic hP (E.leaf hP 0)
  exact edge_cells_finite hP hS hu hv huv

theorem hi_le (E : LeafEnum V u v n f) (i : ℕ) : E.hi i ≤ 2 * π := by
  unfold LeafEnum.hi
  split_ifs
  · exact (az_lt _ _ _ _).le
  · exact le_rfl

theorem az_le_hi (E : LeafEnum V u v n f) {i : ℕ} (hi : i < n) :
    az u v (f 0) (f i) ≤ E.hi i := by
  unfold LeafEnum.hi
  split_ifs with h
  · exact (E.mono i (i + 1) (by omega) h).le
  · exact (az_lt _ _ _ _).le

theorem hi_le_az (E : LeafEnum V u v n f) {i j : ℕ} (hij : i < j) (hj : j < n) :
    E.hi i ≤ az u v (f 0) (f j) := by
  unfold LeafEnum.hi
  rw [if_pos (by omega)]
  rcases (show i + 1 = j ∨ i + 1 < j by omega) with h | h
  · rw [h]
  · exact (E.mono (i + 1) j h hj).le

/-- The angle of the next leaf is not inside an interval. -/
theorem hi_cut (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) (i : ℕ)
    {X : Set Space} (hX : X ∈ EC V u v) (h : startAz u v (f 0) X < E.hi i) :
    startAz u v (f 0) X + dihX V X u v ≤ E.hi i := by
  unfold LeafEnum.hi at h ⊢
  split_ifs at h ⊢ with h1
  · exact arc_leaf hP hS (E.leaf hP 0) (E.leaf hP (i + 1)) hX h
  · exact (arc_bounds hP hS (E.leaf hP 0) hX).2.2.2

/-- The angles of the cells of a block add up to the angle between the two leaves. -/
theorem block_sum (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) :
    ∑ᶠ X ∈ E.block i, dihX V X u v = E.hi i - az u v (f 0) (f i) := by
  have h0 := E.leaf hP 0
  obtain ⟨hu, hv, -, huv, -, -⟩ := leaf_basic hP h0
  have hfin := E.cells_finite hP hS
  have hbf : (E.block i).Finite := hfin.subset fun X h => h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hbf]
  have hsum : ∑ X ∈ hfin.toFinset, dihX V X u v = 2 * π := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact dihX_sum_eq hP hS hu hv huv (leaf_hl_edge hP h0)
  refine tiling_block hfin.toFinset hbf.toFinset (startAz u v (f 0)) (fun X => dihX V X u v)
    (L := 2 * π) ?_ ?_ ?_ hsum (az_nonneg _ _ _ _) (E.az_le_hi hi) (E.hi_le i) ?_ ?_ ?_
  · intro X hX
    exact (arc_bounds hP hS h0 (hfin.mem_toFinset.1 hX)).2.1
  · intro X hX
    obtain ⟨g0, -, -, g3⟩ := arc_bounds hP hS h0 (hfin.mem_toFinset.1 hX)
    exact ⟨g0, g3⟩
  · intro X hX Y hY h1 h2
    exact arc_unique hP hS h0 (hfin.mem_toFinset.1 hX) (hfin.mem_toFinset.1 hY) h1 h2
  · intro X hX h
    exact arc_leaf hP hS h0 (E.leaf hP i) (hfin.mem_toFinset.1 hX) h
  · intro X hX h
    exact E.hi_cut hP hS i (hfin.mem_toFinset.1 hX) h
  · intro X
    rw [hbf.mem_toFinset, hfin.mem_toFinset]
    exact Iff.rfl

/-- A cell at the edge is in a block. -/
theorem block_cover (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V)
    {X : Set Space} (hX : X ∈ EC V u v) : ∃ i < n, X ∈ E.block i := by
  classical
  obtain ⟨g0, g1, -, g3⟩ := arc_bounds hP hS (E.leaf hP 0) hX
  have hpos := E.pos
  obtain ⟨i, hid⟩ : ∃ i, i = Nat.findGreatest
      (fun j => az u v (f 0) (f j) ≤ startAz u v (f 0) X) (n - 1) := ⟨_, rfl⟩
  have hP0 : az u v (f 0) (f 0) ≤ startAz u v (f 0) X := by rw [E.az_zero hP hS]; exact g0
  have h1 : az u v (f 0) (f i) ≤ startAz u v (f 0) X := by
    rw [hid]
    exact Nat.findGreatest_spec (P := fun j => az u v (f 0) (f j) ≤ startAz u v (f 0) X)
      (Nat.zero_le _) hP0
  have h2 : i ≤ n - 1 := by rw [hid]; exact Nat.findGreatest_le _
  refine ⟨i, by omega, hX, h1, ?_⟩
  unfold LeafEnum.hi
  split_ifs with h
  · have := Nat.findGreatest_is_greatest
      (P := fun j => az u v (f 0) (f j) ≤ startAz u v (f 0) X) (n := n - 1) (k := i + 1)
      (by rw [← hid]; omega) (by omega)
    exact not_le.1 this
  · linarith

/-- The blocks are disjoint. -/
theorem block_idx (E : LeafEnum V u v n f) {i j : ℕ} (hi : i < n) (hj : j < n)
    {X : Set Space} (h1 : X ∈ E.block i) (h2 : X ∈ E.block j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := E.hi_le_az h hj
    have a := h1.2.2
    have b := h2.2.1
    linarith
  · exact h
  · have := E.hi_le_az h hi
    have a := h2.2.2
    have b := h1.2.1
    linarith

/-- A sum over the cells at the edge is the sum over the blocks. -/
theorem block_sum_all (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V)
    (g : Set Space → ℝ) :
    ∑ i ∈ Finset.range n, ∑ᶠ X ∈ E.block i, g X = ∑ᶠ X ∈ EC V u v, g X := by
  classical
  have hfin := E.cells_finite hP hS
  have hb : ∀ i, ∑ᶠ X ∈ E.block i, g X =
      ∑ X ∈ hfin.toFinset, if X ∈ E.block i then g X else 0 := by
    intro i
    have hbf : (E.block i).Finite := hfin.subset fun X h => h.1
    rw [finsum_mem_eq_finite_toFinset_sum _ hbf, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext X
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  simp_rw [hb]
  rw [Finset.sum_comm, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr rfl ?_
  intro X hX
  obtain ⟨i0, hi0, hm⟩ := E.block_cover hP hS (hfin.mem_toFinset.1 hX)
  rw [Finset.sum_eq_single i0]
  · rw [if_pos hm]
  · intro j hj hne
    rw [if_neg]
    intro hmj
    exact hne (E.block_idx (Finset.mem_range.1 hj) hi0 hmj hm)
  · intro h
    exact absurd (Finset.mem_range.2 hi0) h

theorem four_block_aux (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) {c d : Space} (hb : BarV V 3 [u, v, c, d]) (hh : hl [u, v, c, d] < √2)
    (hX : mcell 4 V [u, v, c, d] ∈ E.block i)
    (hstart : startAz u v (f 0) (mcell 4 V [u, v, c, d]) = az u v (f 0) c) :
    c = f i ∧ d = f (i + 1) ∧ E.block i = {mcell 4 V [u, v, c, d]} ∧
      dihX V (mcell 4 V [u, v, c, d]) u v = E.hi i - az u v (f 0) (f i) := by
  have hcs : c ∈ sLeaves V u v := ⟨d, hb, hh⟩
  obtain ⟨j, hj, rfl⟩ := E.surj c hcs
  obtain ⟨hd, hend⟩ := E.four_next hP hS hj hb hh hstart
  obtain ⟨hn, hE, -⟩ := four_cell_ok hP hb hh
  obtain ⟨-, g1, -, -⟩ := arc_bounds hP hS (E.leaf hP 0) hE
  have hXj : mcell 4 V [u, v, f j, d] ∈ E.block j :=
    ⟨hE, hstart.ge, by rw [← hend]; linarith⟩
  have hij : i = j := E.block_idx hi hj hX hXj
  subst hij
  refine ⟨rfl, hd, ?_, by rw [← hend, hstart]; ring⟩
  ext Y
  simp only [mem_singleton_iff]
  constructor
  · intro hY
    exact arc_unique hP hS (E.leaf hP 0) hY.1 hE (by rw [hstart]; exact hY.2.1)
      (by rw [hend]; exact hY.2.2)
  · rintro rfl
    exact hX

/-- A block with a 4-cell has no other cell; the 4-cell is at the leaves `f i` and
`f (i + 1)`, and its angle is the angle between them. -/
theorem four_block (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) {c d : Space} (hb : BarV V 3 [u, v, c, d]) (hh : hl [u, v, c, d] < √2)
    (hX : mcell 4 V [u, v, c, d] ∈ E.block i) :
    ((c = f i ∧ d = f (i + 1)) ∨ (d = f i ∧ c = f (i + 1))) ∧
      E.block i = {mcell 4 V [u, v, c, d]} ∧
      dihX V (mcell 4 V [u, v, c, d]) u v = E.hi i - az u v (f 0) (f i) := by
  rcases four_cell_arc hP hS (E.leaf hP 0) hb hh with ⟨hs, -⟩ | ⟨hs, -⟩
  · obtain ⟨a1, a2, a3, a4⟩ := E.four_block_aux hP hS hi hb hh hX hs
    exact ⟨Or.inl ⟨a1, a2⟩, a3, a4⟩
  · obtain ⟨hb', hh'⟩ := sLeaf_other hP hb hh
    rw [four_cell_swap u v c d] at hX hs ⊢
    obtain ⟨a1, a2, a3, a4⟩ := E.four_block_aux hP hS hi hb' hh' hX hs
    exact ⟨Or.inr ⟨a1, a2⟩, a3, a4⟩

end LeafEnum

end Kepler.Sample
