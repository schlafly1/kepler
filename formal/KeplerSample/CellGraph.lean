/-
The first half of the main statement, stage 7: towards `CellBound`, the cells of a finite set
of points and their neighbours.

For a finite set `G` of points with `⟪b, a⟫ < ⟪a, a⟫` for `b ≠ a` in `G`, and such that every
direction has a positive inner product with a point of `G` (`CellSys G`), the cell of `a` is
`cell G a = {x | ∀ b ≠ a, ⟪b, x⟫ < ⟪a, x⟫}`, and `b` is a neighbour of `a` (`Nbr G a b`) if
there is a point `y ≠ 0` where exactly `a` and `b` have the largest inner product.

* `sum_mu_cell_le`: the cells are disjoint, so that their solid angles add up to at most `4 π`;
* `nbrs_suffice`: the cell of `a` is cut out by the neighbours of `a` alone;
* `nbrs_span`: the neighbours of `a` are not on one side of a plane through `a`.
-/
import KeplerSample.CellArea

namespace Kepler.Sample
open Set Real MeasureTheory Filter Topology

/-- The hypotheses on the set of points. -/
structure CellSys (G : Finset Space) : Prop where
  own : ∀ a ∈ G, ∀ b ∈ G, b ≠ a → inner ℝ b a < inner ℝ a a
  pos : ∀ x : Space, x ≠ 0 → ∃ a ∈ G, 0 < inner ℝ a x

/-- The open cell of `a`. -/
def cell (G : Finset Space) (a : Space) : Set Space :=
  {x | ∀ b ∈ G, b ≠ a → inner ℝ b x < inner ℝ a x}

/-- `b` is a neighbour of `a`. -/
def Nbr (G : Finset Space) (a b : Space) : Prop :=
  a ∈ G ∧ b ∈ G ∧ a ≠ b ∧ ∃ y : Space, y ≠ 0 ∧ inner ℝ a y = inner ℝ b y ∧
    ∀ c ∈ G, c ≠ a → c ≠ b → inner ℝ c y < inner ℝ a y

open Classical in
/-- The neighbours of `a`. -/
noncomputable def nbrs (G : Finset Space) (a : Space) : Finset Space := G.filter (Nbr G a)

variable {G : Finset Space} {a b : Space}

theorem mem_nbrs : b ∈ nbrs G a ↔ Nbr G a b := by
  classical
  unfold nbrs
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

theorem Nbr.symm (h : Nbr G a b) : Nbr G b a := by
  obtain ⟨ha, hb, hab, y, hy, e, hc⟩ := h
  exact ⟨hb, ha, hab.symm, y, hy, e.symm, fun c hcG h1 h2 => by rw [← e]; exact hc c hcG h2 h1⟩

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := std_frame.1
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

theorem CellSys.ne_zero (h : CellSys G) (ha : a ∈ G) : a ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc, hpos⟩ := h.pos e0 e0_ne_zero
  by_cases hc0 : c = 0
  · rw [hc0, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  · have := h.own 0 ha c hc hc0
    rw [inner_zero_right, inner_zero_right] at this
    exact lt_irrefl _ this

theorem CellSys.self_mem_cell (h : CellSys G) (ha : a ∈ G) : a ∈ cell G a :=
  fun b hb hba => h.own a ha b hb hba

theorem cell_disjoint (hb : b ∈ G) (ha : a ∈ G) (hab : a ≠ b) :
    Disjoint (cell G a) (cell G b) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact lt_asymm (h1 b hb hab.symm) (h2 a ha hab)

theorem isOpen_cell (G : Finset Space) (a : Space) : IsOpen (cell G a) := by
  have : cell G a = ⋂ b ∈ G, {x : Space | b ≠ a → inner ℝ b x < inner ℝ a x} := by
    ext x; simp only [cell, mem_setOf_eq, mem_iInter]
  rw [this]
  refine isOpen_biInter_finset fun b _ => ?_
  by_cases hba : b = a
  · simp [hba]
  · simp only [ne_eq, hba, not_false_eq_true, forall_const]
    exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The solid angles of the cells add up to at most `4 π`. -/
theorem sum_mu_cell_le (G : Finset Space) : ∑ a ∈ G, mu (cell G a) ≤ 4 / 3 * π := by
  rw [← mu_univ]
  exact sum_mu_le G (cell G) univ (fun a _ => (isOpen_cell G a).measurableSet)
    (fun a _ => subset_univ _) (fun a ha b hb hab => cell_disjoint hb ha hab)

/-! ### Points in general position -/

theorem exists_perp {a : Space} (ha : a ≠ 0) : ∃ ν : Space, ν ≠ 0 ∧ inner ℝ ν a = 0 := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨a1, a2, h11, -, -, -, h13, -, -⟩ := exists_frame ((‖a‖)⁻¹ • a) (by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp)
  refine ⟨a1, ?_, ?_⟩
  · rintro rfl
    rw [inner_zero_left] at h11
    exact zero_ne_one h11
  · rw [real_inner_smul_right] at h13
    rcases mul_eq_zero.1 h13 with h | h
    · exact absurd h (inv_ne_zero hn.ne')
    · exact h

theorem exists_generic {W : Set Space} (hW : IsOpen W) (hne : W.Nonempty) (S : Finset Space)
    (hS : ∀ ν ∈ S, ν ≠ 0) : ∃ x ∈ W, ∀ ν ∈ S, inner ℝ ν x ≠ 0 := by
  by_contra hc
  have hsub : W ⊆ ⋃ ν ∈ S, {y : Space | inner ℝ ν y = 0} := by
    intro x hx
    by_contra hx'
    simp only [mem_iUnion, mem_setOf_eq, not_exists] at hx'
    exact hc ⟨x, hx, fun ν hν h0 => hx' ν hν h0⟩
  have h0 : volume (⋃ ν ∈ S, {y : Space | inner ℝ ν y = 0}) = 0 :=
    (measure_biUnion_null_iff S.countable_toSet).2 fun ν hν => volume_plane (hS ν hν)
  exact (hW.measure_pos volume hne).ne' (measure_mono_null hsub h0)

/-- Three points of `G` are not on a line. -/
theorem CellSys.nu_ne_zero (h : CellSys G) {c : Space} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c) :
    inner ℝ a (b - a) • (c - a) - inner ℝ a (c - a) • (b - a) ≠ 0 := by
  intro h0
  have hα : inner ℝ a (b - a) < 0 := by
    rw [inner_sub_right, real_inner_comm]; linarith [h.own a ha b hb hba]
  have hγ : inner ℝ a (c - a) < 0 := by
    rw [inner_sub_right, real_inner_comm]; linarith [h.own a ha c hc hca]
  obtain ⟨t, ht⟩ : ∃ t, t = inner ℝ a (c - a) / inner ℝ a (b - a) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos_of_neg_of_neg hγ hα
  have hct : c - a = t • (b - a) := by
    have h1 : inner ℝ a (b - a) • (c - a) = inner ℝ a (c - a) • (b - a) := sub_eq_zero.1 h0
    rw [ht, div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hα.ne, one_smul]
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · have e1 : a - c = (-t) • (b - a) := by rw [neg_smul, ← hct]; abel
    have e2 : b - c = (1 - t) • (b - a) := by rw [sub_smul, one_smul, ← hct]; abel
    have o1 := h.own c hc a ha (Ne.symm hca)
    have o2 := h.own c hc b hb hbc
    have i1 : inner ℝ (a - c) c < 0 := by rw [inner_sub_left]; linarith
    have i2 : inner ℝ (b - c) c < 0 := by rw [inner_sub_left]; linarith
    rw [e1, real_inner_smul_left] at i1
    rw [e2, real_inner_smul_left] at i2
    nlinarith
  · rw [h1, one_smul] at hct
    exact hbc (sub_left_injective hct).symm
  · have e2 : c - b = (t - 1) • (b - a) := by rw [sub_smul, one_smul, ← hct]; abel
    have o1 := h.own b hb a ha (Ne.symm hba)
    have o2 := h.own b hb c hc (Ne.symm hbc)
    have i1 : 0 < inner ℝ (b - a) b := by rw [inner_sub_left]; linarith
    have i2 : inner ℝ (c - b) b < 0 := by rw [inner_sub_left]; linarith
    rw [e2, real_inner_smul_left] at i2
    nlinarith

/-! ### The neighbours cut out the cell -/

theorem nbrs_suffice (h : CellSys G) (ha : a ∈ G) {x : Space}
    (hx : ∀ b ∈ nbrs G a, inner ℝ b x < inner ℝ a x) : x ∈ cell G a := by
  classical
  by_contra hxU
  simp only [cell, mem_setOf_eq, not_forall, not_lt] at hxU
  obtain ⟨b0, hb0, hb0a, hle⟩ := hxU
  have ha0 := h.ne_zero ha
  obtain ⟨ν0, hν0, hν0a⟩ := exists_perp ha0
  have hown0 := h.own a ha b0 hb0 hb0a
  -- an open set of points outside the cell
  obtain ⟨W, hWdef⟩ : ∃ W : Set Space, W = {z | (∀ b ∈ nbrs G a, inner ℝ b z < inner ℝ a z) ∧
      inner ℝ a z < inner ℝ b0 z} := ⟨_, rfl⟩
  have hC'open : IsOpen {z : Space | ∀ b ∈ nbrs G a, inner ℝ b z < inner ℝ a z} := by
    have : {z : Space | ∀ b ∈ nbrs G a, inner ℝ b z < inner ℝ a z} =
        ⋂ b ∈ nbrs G a, {z : Space | inner ℝ b z < inner ℝ a z} := by
      ext z; simp only [mem_setOf_eq, mem_iInter]
    rw [this]
    exact isOpen_biInter_finset fun b _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hWopen : IsOpen W := by
    have : W = {z : Space | ∀ b ∈ nbrs G a, inner ℝ b z < inner ℝ a z} ∩
        {z : Space | inner ℝ a z < inner ℝ b0 z} := by rw [hWdef]; rfl
    rw [this]
    exact hC'open.inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hWne : W.Nonempty := by
    have hcont : ContinuousAt (fun ε : ℝ => x + ε • (x - a)) 0 := by fun_prop
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • (x - a) ∈
        {z : Space | ∀ b ∈ nbrs G a, inner ℝ b z < inner ℝ a z} :=
      (hcont.eventually (hC'open.mem_nhds (by simpa using hx))).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, hε1, hε2⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨x + ε • (x - a), ?_⟩
    rw [hWdef]
    refine ⟨hε1, ?_⟩
    have hε : 0 < ε := hε2
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right,
      inner_sub_right]
    have := real_inner_comm a b0
    nlinarith
  -- the planes to avoid
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Space, S = insert ν0 (((G ×ˢ G).filter
      (fun p => p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2)).image
      (fun p => inner ℝ a (p.1 - a) • (p.2 - a) - inner ℝ a (p.2 - a) • (p.1 - a))) := ⟨_, rfl⟩
  have hS0 : ∀ ν ∈ S, ν ≠ 0 := by
    intro ν hν
    rw [hSdef, Finset.mem_insert] at hν
    rcases hν with rfl | hν
    · exact hν0
    · obtain ⟨⟨b, c⟩, hp, rfl⟩ := Finset.mem_image.1 hν
      obtain ⟨hp1, hba, hca, hbc⟩ := Finset.mem_filter.1 hp
      obtain ⟨hbG, hcG⟩ := Finset.mem_product.1 hp1
      exact h.nu_ne_zero ha hbG hcG hba hca hbc
  obtain ⟨x', hx'W, hgen⟩ := exists_generic hWopen hWne S hS0
  rw [hWdef] at hx'W
  obtain ⟨hx'C, hx'b0⟩ := hx'W
  -- the first point on the segment from `a` to `x'` on the boundary of the cell
  obtain ⟨p, hp⟩ : ∃ p : Space → ℝ, p = fun b => inner ℝ a a - inner ℝ b a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Space → ℝ, q = fun b => inner ℝ (b - a) (x' - a) := ⟨_, rfl⟩
  have hp0 : ∀ b ∈ G, b ≠ a → 0 < p b := fun b hb hba => by
    rw [hp]; exact sub_pos.2 (h.own a ha b hb hba)
  have hqb0 : p b0 < q b0 := by
    rw [hp, hq]
    simp only [inner_sub_left, inner_sub_right]
    have := real_inner_comm a b0
    linarith
  obtain ⟨B, hBdef⟩ : ∃ B : Finset Space, B = G.filter (fun b => b ≠ a ∧ 0 < q b) := ⟨_, rfl⟩
  have hb0B : b0 ∈ B := by
    rw [hBdef, Finset.mem_filter]
    exact ⟨hb0, hb0a, (hp0 b0 hb0 hb0a).trans hqb0⟩
  obtain ⟨b1, hb1B, hmin⟩ := B.exists_min_image (fun b => p b / q b) ⟨b0, hb0B⟩
  rw [hBdef, Finset.mem_filter] at hb1B
  obtain ⟨hb1, hb1a, hq1⟩ := hb1B
  obtain ⟨s, hs⟩ : ∃ s, s = p b1 / q b1 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos (hp0 b1 hb1 hb1a) hq1
  have hs1 : s < 1 := by
    have h1 : s ≤ p b0 / q b0 := by rw [hs]; exact hmin b0 hb0B
    have h2 : p b0 / q b0 < 1 := (div_lt_one ((hp0 b0 hb0 hb0a).trans hqb0)).2 hqb0
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = a + s • (x' - a) := ⟨_, rfl⟩
  have hval : ∀ b : Space, inner ℝ b y - inner ℝ a y = -p b + s * q b := by
    intro b
    rw [hy, hp, hq]
    simp only [inner_add_right, inner_smul_right, inner_sub_right, inner_sub_left]
    have := real_inner_comm a b
    linarith
  have hlin : ∀ ν : Space, inner ℝ ν y = (1 - s) * inner ℝ ν a + s * inner ℝ ν x' := by
    intro ν
    rw [hy]
    simp only [inner_add_right, inner_smul_right, inner_sub_right]
    ring
  have hle' : ∀ b ∈ G, b ≠ a → inner ℝ b y ≤ inner ℝ a y := by
    intro b hb hba
    have hv := hval b
    have hpb := hp0 b hb hba
    rcases le_or_gt (q b) 0 with hqb | hqb
    · nlinarith
    · have h1 : s ≤ p b / q b := by
        rw [hs]; exact hmin b (by rw [hBdef, Finset.mem_filter]; exact ⟨hb, hba, hqb⟩)
      have h2 : s * q b ≤ p b := (le_div_iff₀ hqb).1 h1
      linarith
  have heq1 : inner ℝ b1 y = inner ℝ a y := by
    have hv := hval b1
    have : s * q b1 = p b1 := by rw [hs]; field_simp
    linarith
  have hyC : ∀ b ∈ nbrs G a, inner ℝ b y < inner ℝ a y := by
    intro b hb
    have hbN := mem_nbrs.1 hb
    have h1 := h.own a ha b hbN.2.1 (Ne.symm hbN.2.2.1)
    have h2 := hx'C b hb
    rw [hlin b, hlin a]
    nlinarith
  have hy0 : y ≠ 0 := by
    intro hy0
    have h1 := hlin ν0
    rw [hy0, inner_zero_right, hν0a, mul_zero, zero_add] at h1
    have h2 := hgen ν0 (by rw [hSdef]; exact Finset.mem_insert_self _ _)
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact hs0.ne' h3
    · exact h2 h3
  have huniq : ∀ c ∈ G, c ≠ a → c ≠ b1 → inner ℝ c y < inner ℝ a y := by
    intro c hc hca hcb1
    rcases (hle' c hc hca).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨ν, hνdef⟩ : ∃ ν, ν = inner ℝ a (b1 - a) • (c - a) - inner ℝ a (c - a) • (b1 - a) :=
        ⟨_, rfl⟩
      have hνS : ν ∈ S := by
        rw [hSdef, Finset.mem_insert]
        right
        refine Finset.mem_image.2 ⟨(b1, c), ?_, hνdef.symm⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hb1, hc⟩, hb1a, hca, Ne.symm hcb1⟩
      have hνy : inner ℝ ν y = 0 := by
        rw [hνdef]
        simp only [inner_sub_left, real_inner_smul_left]
        rw [heq, heq1]; ring
      have hνa : inner ℝ ν a = 0 := by
        rw [hνdef]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
        have e1 := real_inner_comm a b1
        have e2 := real_inner_comm a c
        rw [e1, e2]; ring
      have h1 := hlin ν
      rw [hνy, hνa, mul_zero, zero_add] at h1
      rcases mul_eq_zero.1 h1.symm with h3 | h3
      · exact hs0.ne' h3
      · exact hgen ν hνS h3
  have hN : Nbr G a b1 := ⟨ha, hb1, Ne.symm hb1a, y, hy0, heq1.symm, huniq⟩
  exact lt_irrefl _ (heq1 ▸ hyC b1 (mem_nbrs.2 hN))

/-- The neighbours of `a` are not on one side of a plane through `a`. -/
theorem nbrs_span (h : CellSys G) (ha : a ∈ G) {n : Space} (hn : n ≠ 0)
    (han : inner ℝ a n = 0) : ∃ b ∈ nbrs G a, 0 < inner ℝ b n := by
  by_contra hc
  have hc' : ∀ b ∈ nbrs G a, inner ℝ b n ≤ 0 := fun b hb =>
    not_lt.1 fun hpos => hc ⟨b, hb, hpos⟩
  have key : ∀ s : ℝ, 0 ≤ s → a + s • n ∈ cell G a := by
    intro s hs
    refine nbrs_suffice h ha fun b hb => ?_
    have hbN := mem_nbrs.1 hb
    have h1 := h.own a ha b hbN.2.1 (Ne.symm hbN.2.2.1)
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, han]
    nlinarith [hc' b hb]
  obtain ⟨c, hcG, hpos⟩ := h.pos n hn
  have hca : c ≠ a := by
    rintro rfl
    linarith
  have hown := h.own a ha c hcG hca
  have h1 := key ((inner ℝ a a - inner ℝ c a) / inner ℝ c n)
    (div_nonneg (by linarith) hpos.le) c hcG hca
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, han,
    div_mul_cancel₀ _ hpos.ne'] at h1
  linarith
