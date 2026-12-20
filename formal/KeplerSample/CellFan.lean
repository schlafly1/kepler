/-
The first half of the main statement, stage 7: towards `CellBound`, the graph of the
neighbours.

For a set `G` of points with `CellSys G`, the pairs of neighbours are the edges of a fully
surrounded fan (`cell_fan`, `cell_fullySurrounded`): two cones over edges meet in the cone
over the common nodes, because each edge has a point where exactly its two nodes have the
largest inner product.  With `fan_dart_count`, the numbers of neighbours add up to at most
`6 n - 12` (`sum_nbrs_le`), and every point has at least three neighbours (`three_le_nbrs`).
-/
import KeplerSample.CellGraph
import KeplerSample.FanCount
import KeplerSample.Perturb

namespace Kepler.Sample
open Set Real

variable {G : Finset Space} {a b : Space}

/-- The edges between neighbours. -/
def cellEdges (G : Finset Space) : Set (Set Space) := {e | ∃ a b, Nbr G a b ∧ e = {a, b}}

theorem pair_mem_cellEdges : ({a, b} : Set Space) ∈ cellEdges G ↔ Nbr G a b := by
  constructor
  · rintro ⟨a', b', hN, e⟩
    rcases Set.pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hN
    · exact hN.symm
  · exact fun h => ⟨a, b, h, rfl⟩

theorem setOfEdge_cell (a : Space) :
    setOfEdge a (↑G : Set Space) (cellEdges G) = ↑(nbrs G a) := by
  ext w
  simp only [setOfEdge, mem_setOf_eq, Finset.mem_coe, pair_mem_cellEdges, mem_nbrs]
  exact ⟨fun h => h.1, fun h => ⟨h, h.2.1⟩⟩

/-- A point where exactly the two nodes of an edge have the largest inner product. -/
theorem Nbr.witness (h : CellSys G) (hN : Nbr G a b) :
    ∃ (y : Space) (m : ℝ), 0 < m ∧ inner ℝ a y = m ∧ inner ℝ b y = m ∧
      ∀ c ∈ G, c ≠ a → c ≠ b → inner ℝ c y < m := by
  obtain ⟨ha, hb, hab, y, hy, e, hc⟩ := hN
  refine ⟨y, inner ℝ a y, ?_, rfl, e.symm, hc⟩
  obtain ⟨c, hcG, hpos⟩ := h.pos y hy
  by_cases h1 : c = a
  · rw [← h1]; exact hpos
  by_cases h2 : c = b
  · rw [e, ← h2]; exact hpos
  exact hpos.trans (hc c hcG h1 h2)

theorem gen_cellEdge (h : CellSys G) {e : Set Space}
    (he : e ∈ cellEdges G ∪ {s | ∃ v ∈ (↑G : Set Space), s = {v}}) :
    ∃ a b, a ∈ G ∧ b ∈ G ∧ e = {a, b} ∧ ∃ (y : Space) (m : ℝ), 0 < m ∧ inner ℝ a y = m ∧
      inner ℝ b y = m ∧ ∀ c ∈ G, c ≠ a → c ≠ b → inner ℝ c y < m := by
  rcases he with ⟨a, b, hN, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨a, b, hN.1, hN.2.1, rfl, hN.witness h⟩
  · have hv' : v ∈ G := Finset.mem_coe.1 hv
    exact ⟨v, v, hv', hv', (pair_eq_singleton v).symm, v, inner ℝ v v,
      real_inner_self_pos.2 (h.ne_zero hv'), rfl, rfl, fun c hc h1 _ => h.own v hv' c hc h1⟩

theorem cell_cones_inter (h : CellSys G) {a b c d p : Space} (ha : a ∈ G) (hb : b ∈ G)
    (hc : c ∈ G) (hd : d ∈ G)
    (w1 : ∃ (y : Space) (m : ℝ), 0 < m ∧ inner ℝ a y = m ∧ inner ℝ b y = m ∧
      ∀ v ∈ G, v ≠ a → v ≠ b → inner ℝ v y < m)
    (w2 : ∃ (y : Space) (m : ℝ), 0 < m ∧ inner ℝ c y = m ∧ inner ℝ d y = m ∧
      ∀ v ∈ G, v ≠ c → v ≠ d → inner ℝ v y < m)
    (hp1 : p ∈ affGe {0} {a, b}) (hp2 : p ∈ affGe {0} {c, d}) :
    p ∈ affGe {0} ({a, b} ∩ {c, d}) := by
  have h0 : ∀ v ∈ G, (0 : Space) ≠ v := fun v hv => (h.ne_zero hv).symm
  obtain ⟨α, β, hα, hβ, rfl⟩ := (cone_pair_iff (h0 a ha) (h0 b hb)).1 hp1
  obtain ⟨γ, δ, hγ, hδ, hp⟩ := (cone_pair_iff (h0 c hc) (h0 d hd)).1 hp2
  obtain ⟨y, m, hm, ya, yb, yo⟩ := w1
  obtain ⟨y', m', hm', yc, yd, yo'⟩ := w2
  have le1 : ∀ v ∈ G, inner ℝ v y ≤ m := fun v hv => by
    by_cases h1 : v = a
    · rw [h1, ya]
    by_cases h2 : v = b
    · rw [h2, yb]
    exact (yo v hv h1 h2).le
  have le2 : ∀ v ∈ G, inner ℝ v y' ≤ m' := fun v hv => by
    by_cases h1 : v = c
    · rw [h1, yc]
    by_cases h2 : v = d
    · rw [h2, yd]
    exact (yo' v hv h1 h2).le
  have e1 : (α + β) * m = γ * inner ℝ c y + δ * inner ℝ d y := by
    have := congrArg (fun z => inner ℝ z y) hp
    simp only [inner_add_left, real_inner_smul_left, ya, yb] at this
    linarith
  have e2 : (γ + δ) * m' = α * inner ℝ a y' + β * inner ℝ b y' := by
    have := congrArg (fun z => inner ℝ z y') hp
    simp only [inner_add_left, real_inner_smul_left, yc, yd] at this
    linarith
  have s1 : α + β ≤ γ + δ := by
    have : (α + β) * m ≤ (γ + δ) * m := by
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left (le1 c hc) hγ, mul_le_mul_of_nonneg_left (le1 d hd) hδ]
    exact le_of_mul_le_mul_right this hm
  have s2 : γ + δ ≤ α + β := by
    have : (γ + δ) * m' ≤ (α + β) * m' := by
      rw [e2]
      nlinarith [mul_le_mul_of_nonneg_left (le2 a ha) hα, mul_le_mul_of_nonneg_left (le2 b hb) hβ]
    exact le_of_mul_le_mul_right this hm'
  have s : α + β = γ + δ := le_antisymm s1 s2
  have n1 := mul_nonneg hγ (sub_nonneg.2 (le1 c hc))
  have n2 := mul_nonneg hδ (sub_nonneg.2 (le1 d hd))
  have t0 : γ * (m - inner ℝ c y) + δ * (m - inner ℝ d y) = 0 := by
    linear_combination e1 - m * s
  have hc' : γ = 0 ∨ c ∈ ({a, b} : Set Space) := by
    rcases mul_eq_zero.1 (by linarith : γ * (m - inner ℝ c y) = 0) with h1 | h1
    · exact Or.inl h1
    · right
      by_contra hne
      have hne' : c ≠ a ∧ c ≠ b := by
        constructor
        · exact fun e => hne (Or.inl e)
        · exact fun e => hne (Or.inr e)
      have := yo c hc hne'.1 hne'.2
      linarith
  have hd' : δ = 0 ∨ d ∈ ({a, b} : Set Space) := by
    rcases mul_eq_zero.1 (by linarith : δ * (m - inner ℝ d y) = 0) with h1 | h1
    · exact Or.inl h1
    · right
      by_contra hne
      have hne' : d ≠ a ∧ d ≠ b := by
        constructor
        · exact fun e => hne (Or.inl e)
        · exact fun e => hne (Or.inr e)
      have := yo d hd hne'.1 hne'.2
      linarith
  have h0ab : (0 : Space) ∉ ({a, b} ∩ {c, d} : Set Space) := by
    rintro ⟨h1 | h1, -⟩
    · exact h0 a ha h1
    · exact h0 b hb h1
  rw [hp]
  rcases hc' with hγ0 | hc'
  · rcases hd' with hδ0 | hd'
    · rw [hγ0, hδ0, zero_smul, zero_smul, add_zero]
      exact affGe_mono h0ab (empty_subset _) (by rw [affGe_empty]; rfl)
    · rw [hγ0, zero_smul, zero_add]
      exact affGe_mono h0ab (singleton_subset_iff.2 ⟨hd', by simp⟩)
        (mem_affGe_single (h0 d hd) hδ)
  · rcases hd' with hδ0 | hd'
    · rw [hδ0, zero_smul, add_zero]
      exact affGe_mono h0ab (singleton_subset_iff.2 ⟨hc', by simp⟩)
        (mem_affGe_single (h0 c hc) hγ)
    · refine affGe_mono h0ab (fun z hz => ⟨?_, hz⟩)
        ((cone_pair_iff (h0 c hc) (h0 d hd)).2 ⟨γ, δ, hγ, hδ, rfl⟩)
      rcases hz with rfl | hz
      · exact hc'
      · rw [mem_singleton_iff.1 hz]; exact hd'

theorem Nbr.not_collinear (h : CellSys G) (hN : Nbr G a b) : ¬ Collinear ℝ {0, a, b} := by
  intro hcol
  obtain ⟨t, rfl⟩ := collinear_zero hcol (h.ne_zero hN.1)
  obtain ⟨y, m, hm, ya, yb, -⟩ := hN.witness h
  rw [real_inner_smul_left, ya] at yb
  have ht : t = 1 := mul_right_cancel₀ hm.ne' (by linarith : t * m = 1 * m)
  exact hN.2.2.1 (by rw [ht, one_smul])

theorem Nbr.cross_ne_zero (h : CellSys G) (hN : Nbr G a b) : cross a b ≠ 0 := by
  intro h0
  apply hN.not_collinear h
  have ha0 := h.ne_zero hN.1
  have hX : inner ℝ (inner ℝ a a • b - inner ℝ a b • a) (inner ℝ a a • b - inner ℝ a b • a) =
      inner ℝ a a * inner ℝ (cross a b) (cross a b) := by
    rw [inner_cross_cross]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b a]
    ring
  rw [h0, inner_zero_left, mul_zero] at hX
  have hX' := sub_eq_zero.1 (inner_self_eq_zero.1 hX)
  have haa : inner ℝ a a ≠ 0 := (real_inner_self_pos.2 ha0).ne'
  have hb : b = (inner ℝ a b / inner ℝ a a) • a := by
    rw [div_eq_inv_mul, mul_smul, ← hX', smul_smul, inv_mul_cancel₀ haa, one_smul]
  rw [hb]
  exact collinear_zero_smul a _

/-- The cells and their neighbours form a fan. -/
theorem cell_fan (h : CellSys G) : FAN 0 (↑G : Set Space) (cellEdges G) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x ⟨e, ⟨a, b, hN, rfl⟩, hx⟩
    rcases hx with rfl | hx
    · exact hN.1
    · rw [mem_singleton_iff.1 hx]; exact hN.2.1
  · rintro e ⟨a, b, hN, rfl⟩
    exact ⟨toFinite _, ncard_pair hN.2.2.1⟩
  · exact G.finite_toSet
  · obtain ⟨c, hc, -⟩ := h.pos e0 e0_ne_zero
    exact fun hsub => hsub (Finset.mem_coe.2 hc)
  · exact fun h0 => h.ne_zero (Finset.mem_coe.1 h0) rfl
  · rintro e ⟨a, b, hN, rfl⟩
    rw [singleton_union]
    exact hN.not_collinear h
  · intro e1 e2 h1 h2
    obtain ⟨a, b, ha, hb, rfl, w1⟩ := gen_cellEdge h h1
    obtain ⟨c, d, hc, hd, rfl, w2⟩ := gen_cellEdge h h2
    apply Subset.antisymm
    · rintro p ⟨hp1, hp2⟩
      exact cell_cones_inter h ha hb hc hd w1 w2 hp1 hp2
    · intro p hp
      refine ⟨affGe_mono ?_ inter_subset_left hp, affGe_mono ?_ inter_subset_right hp⟩
      · rintro (h0 | h0)
        · exact h.ne_zero ha h0.symm
        · exact h.ne_zero hb (mem_singleton_iff.1 h0).symm
      · rintro (h0 | h0)
        · exact h.ne_zero hc h0.symm
        · exact h.ne_zero hd (mem_singleton_iff.1 h0).symm

/-- If the angle of a dart is at least `π`, the edges at its node are on one side of a
plane (`not_surrounded_imp_on_one_side_of_plane`). -/
theorem one_side_gen {V : Set Space} {E : Set (Set Space)} {v w : Space}
    (hfin : (setOfEdge v V E).Finite) (hvw : v ≠ w) (hw : w ∈ setOfEdge v V E)
    (hcol : ¬ Collinear ℝ {0, v, w}) (hπ : π ≤ azimDart V E (v, w)) :
    ∀ w2 ∈ setOfEdge v V E, inner ℝ w2 (cross v w) ≤ 0 := by
  intro w2 hw2
  rw [inner_cross_eq_triple]
  by_cases hww : w2 = w
  · rw [hww]
    obtain ⟨k, -, -, hk⟩ := triple_eq_sin hcol w
    rw [hk, azim_self hcol, sin_zero, mul_zero]
  · have hS1 : setOfEdge v V E ≠ {w} := by
      intro h
      rw [h] at hw2
      exact hww hw2
    have hcard : 1 < (setOfEdge v V E).ncard := by
      rw [Set.one_lt_ncard_iff hfin]
      exact ⟨w2, w, hw2, hw, hww⟩
    have hπ2 : π ≤ azimFan 0 V E v w := by
      unfold azimDart at hπ
      simpa [hvw] using hπ
    have hazim : π ≤ azim 0 v w (sigmaFan 0 V E v w) := by
      unfold azimFan at hπ2
      rw [if_pos hcard] at hπ2
      exact hπ2
    have hex : ∃ u, u ∈ setOfEdge v V E ∧ u ≠ w ∧
        ∀ w1, w1 ∈ setOfEdge v V E ∧ w1 ≠ w → azim 0 v w u ≤ azim 0 v w w1 := by
      have hfin' : (setOfEdge v V E \ {w}).Finite := hfin.subset sdiff_subset
      obtain ⟨u, hu, hmin⟩ := hfin'.toFinset.exists_min_image (fun u => azim 0 v w u)
        (hfin'.toFinset_nonempty.2 ⟨w2, hw2, hww⟩)
      have hu' := hfin'.mem_toFinset.1 hu
      exact ⟨u, hu'.1, hu'.2, fun w1 h1 => hmin w1 (hfin'.mem_toFinset.2 ⟨h1.1, h1.2⟩)⟩
    have hspec := Classical.epsilon_spec hex
    have hσ : sigmaFan 0 V E v w = Classical.epsilon fun u =>
        u ∈ setOfEdge v V E ∧ u ≠ w ∧
        ∀ w1, w1 ∈ setOfEdge v V E ∧ w1 ≠ w → azim 0 v w u ≤ azim 0 v w w1 := by
      unfold sigmaFan
      rw [if_neg hS1]
    rw [hσ] at hazim
    have hge : π ≤ azim 0 v w w2 := hazim.trans (hspec.2.2 w2 ⟨hw2, hww⟩)
    have hlt := azim_lt 0 v w w2
    obtain ⟨k, hk0, -, hk⟩ := triple_eq_sin hcol w2
    rw [hk]
    apply mul_nonpos_of_nonneg_of_nonpos hk0
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- The fan of the cells is fully surrounded. -/
theorem cell_fullySurrounded (h : CellSys G) :
    fullySurrounded (↑G : Set Space) (cellEdges G) := by
  rintro ⟨v, w⟩ hp
  by_contra hπ
  have hπ' := not_lt.1 hπ
  rcases hp with ⟨h1, hv, hempty⟩ | hp
  · simp only at h1 hv hempty
    have hv' : v ∈ G := Finset.mem_coe.1 hv
    obtain ⟨ν, hν, hνv⟩ := exists_perp (h.ne_zero hv')
    obtain ⟨b, hb, -⟩ := nbrs_span h hv' hν (by rw [real_inner_comm]; exact hνv)
    have hmem : b ∈ setOfEdge v (↑G : Set Space) (cellEdges G) := by
      rw [setOfEdge_cell]; exact hb
    rw [hempty] at hmem
    exact hmem
  · have hN : Nbr G v w := pair_mem_cellEdges.1 hp
    have hside := one_side_gen (V := (↑G : Set Space)) (E := cellEdges G)
      (by rw [setOfEdge_cell]; exact (nbrs G v).finite_toSet) hN.2.2.1
      (by rw [setOfEdge_cell]; exact mem_nbrs.2 hN) (hN.not_collinear h) hπ'
    obtain ⟨b, hb, hpos⟩ := nbrs_span h hN.1 (hN.cross_ne_zero h) (inner_cross_self v w)
    have := hside b (by rw [setOfEdge_cell]; exact hb)
    linarith

/-- Every point has at least three neighbours. -/
theorem three_le_nbrs (h : CellSys G) (ha : a ∈ G) : 3 ≤ (nbrs G a).card := by
  classical
  obtain ⟨ν, hν, hνa⟩ := exists_perp (h.ne_zero ha)
  obtain ⟨b, hb, -⟩ := nbrs_span h ha hν (by rw [real_inner_comm]; exact hνa)
  have hN := mem_nbrs.1 hb
  have hn0 := hN.cross_ne_zero h
  have hb0 : inner ℝ b (cross a b) = 0 := by
    simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  obtain ⟨c1, hc1, hp1⟩ := nbrs_span h ha hn0 (inner_cross_self a b)
  obtain ⟨c2, hc2, hp2⟩ := nbrs_span h ha (neg_ne_zero.2 hn0)
    (by rw [inner_neg_right, inner_cross_self, neg_zero])
  rw [inner_neg_right] at hp2
  have h1 : c1 ≠ b := by rintro rfl; linarith
  have h2 : c2 ≠ b := by rintro rfl; linarith
  have h3 : c1 ≠ c2 := by rintro rfl; linarith
  have hsub : ({b, c1, c2} : Finset Space) ⊆ nbrs G a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({b, c1, c2} : Finset Space).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]), Finset.card_pair h3]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- The numbers of neighbours add up to at most `6 n - 12`. -/
theorem sum_nbrs_le (h : CellSys G) : ∑ a ∈ G, ((nbrs G a).card : ℝ) ≤ 6 * G.card - 12 := by
  classical
  have hcount := fan_dart_count (cell_fan h) (cell_fullySurrounded h)
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Space × Space),
    D = G.biUnion (fun a => (nbrs G a).image (Prod.mk a)) := ⟨_, rfl⟩
  have hD : dartsOfHyp (cellEdges G) (↑G : Set Space) = ↑D := by
    ext ⟨v, w⟩
    rw [hDdef]
    simp only [Finset.coe_biUnion, Finset.coe_image, mem_iUnion, mem_image, Finset.mem_coe,
      Prod.mk.injEq, exists_prop]
    constructor
    · rintro (ho | ⟨h1, hv, hempty⟩)
      · have hN : Nbr G v w := pair_mem_cellEdges.1 ho
        exact ⟨v, hN.1, w, mem_nbrs.2 hN, rfl, rfl⟩
      · exfalso
        simp only at h1 hv hempty
        have hv' : v ∈ G := Finset.mem_coe.1 hv
        obtain ⟨ν, hν, hνv⟩ := exists_perp (h.ne_zero hv')
        obtain ⟨b, hb, -⟩ := nbrs_span h hv' hν (by rw [real_inner_comm]; exact hνv)
        have hmem : b ∈ EE v (cellEdges G) := pair_mem_cellEdges.2 (mem_nbrs.1 hb)
        rw [hempty] at hmem
        exact hmem
    · rintro ⟨a, -, b, hb, rfl, rfl⟩
      exact Or.inl (pair_mem_cellEdges.2 (mem_nbrs.1 hb))
  have hcardD : D.card = ∑ a ∈ G, (nbrs G a).card := by
    rw [hDdef, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun a _ =>
        Finset.card_image_of_injective _ (Prod.mk_right_injective a)
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨b1, -, rfl⟩ := Finset.mem_image.1 hp1
      obtain ⟨b2, -, e⟩ := Finset.mem_image.1 hp2
      exact hxy (Prod.mk.inj e).1.symm
  rw [hD, ncard_coe_finset, ncard_coe_finset, hcardD] at hcount
  have hc : ((∑ a ∈ G, (nbrs G a).card + 12 : ℕ) : ℝ) ≤ ((6 * G.card : ℕ) : ℝ) := by
    exact_mod_cast hcount
  push_cast at hc
  linarith

end Kepler.Sample
