/-
The first half of the main statement, stage 28: the form of the cells at an edge (for
`OXLZLEZ`; Flyspeck `packing/leaf_cell.hl`, `packing/OXLZLEZ3.hl`).

* `edge_cell_form`: a cell with the edge `{u, v}` is `mcell k V [u, v, c, d]` with
  `2 ≤ k ≤ 4`.
* `dihX_form`: the angle `dihX` of such a cell is `dihu2`, `dihu3` or `dihu4` of that list.
* `cell_cases`: the conditions on `hl` in the three cases.
* `Leaf` (Flyspeck `leaf`), `leaf_of_three`, `leaf_of_four`: a 3-cell at the edge has a leaf
  and a 4-cell has two.
* `two_cell_term`: at a critical edge a 2-cell has `0.008 * dihX ≤ gammaX` (the inequality
  `GRKIBMP A V2`) and no `beta_bump` term.
-/
import KeplerSample.EdgeCells

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- Flyspeck `leaf V ul`. -/
def Leaf (V : Set Space) (ul : List Space) : Prop := BarV V 2 ul ∧ hl ul < √2

set_option maxHeartbeats 800000 in
/-- A cell with the edge `{u, v}` has a list that begins with `u`, `v`. -/
theorem edge_cell_form {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    {u v : Space} (he : ({u, v} : Set Space) ∈ edgeX V X) :
    ∃ (k : ℕ) (c d : Space), 2 ≤ k ∧ k ≤ 4 ∧ BarV V 3 [u, v, c, d] ∧
      X = mcell k V [u, v, c, d] := by
  classical
  obtain ⟨h1, h2, huv⟩ := mem_edgeX_iff.1 he
  have hn := not_null_of_VX h1
  rw [VX_eq hP hX hn] at h1 h2
  obtain ⟨hu, huX⟩ := h1
  obtain ⟨hv, hvX⟩ := h2
  obtain ⟨k0, ul0, hXe0, hb0⟩ := hX
  obtain ⟨k, hk, hXe⟩ : ∃ k, k ≤ 4 ∧ X = mcell k V ul0 := by
    rcases le_total k0 4 with h | h
    · exact ⟨k0, h, hXe0⟩
    · exact ⟨4, le_rfl, by rw [hXe0, mcell_ge_four h, mcell_ge_four le_rfl]⟩
  have hne : (mcell k V ul0).Nonempty := ⟨u, hXe ▸ huX⟩
  obtain ⟨-, hut⟩ := mem_V_mcell hP hb0 hk hu (hXe ▸ huX)
  obtain ⟨-, hvt⟩ := mem_V_mcell hP hb0 hk hv (hXe ▸ hvX)
  have hk2 := two_le_of_mem_take hb0 hut hvt huv
  have hh := hl_take_of_nonempty hb0 hk2 hk hne
  have hlen : (ul0.take k).length = k := by rw [List.length_take, hb0.1]; omega
  have hvt' : v ∈ (ul0.take k).erase u := (List.mem_erase_of_ne huv.symm).2 hvt
  obtain ⟨vl, hvl⟩ : ∃ vl, vl = (u :: v :: ((ul0.take k).erase u).erase v) ++ ul0.drop k :=
    ⟨_, rfl⟩
  have hlen2 : (u :: v :: ((ul0.take k).erase u).erase v).length = k := by
    rw [List.length_cons, List.length_cons, List.length_erase_of_mem hvt',
      List.length_erase_of_mem hut, hlen]
    omega
  have hp : (vl.take k).Perm (ul0.take k) := by
    rw [hvl, List.take_left' hlen2]
    exact ((List.perm_cons_erase hvt').symm.cons u).trans (List.perm_cons_erase hut).symm
  have hd : vl.drop k = ul0.drop k := by rw [hvl, List.drop_left' hlen2]
  have hbv := barV_rearr hP hb0 (by omega) hh hp hd
  have e := RVFXZBU hP hb0 hp hd
  obtain ⟨a, b, c, d, hq⟩ := Marchal1.BARV_3_EXPLICIT V vl hbv
  have hq' := hq
  rw [hvl] at hq'
  simp only [List.cons_append, List.cons.injEq] at hq'
  obtain ⟨ha, hb', -⟩ := hq'
  rw [← ha, ← hb'] at hq
  rw [hq] at hbv e
  exact ⟨k, c, d, hk2, hk, hbv, by rw [hXe, e]⟩

/-- The first two points of the list are in the cell. -/
theorem edge_mem {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hne : (mcell k V [u, v, c, d]).Nonempty) :
    u ∈ mcell k V [u, v, c, d] ∧ v ∈ mcell k V [u, v, c, d] :=
  ⟨take_mem_mcell hP hb (by omega) hk hne (by interval_cases k <;> simp),
    take_mem_mcell hP hb (by omega) hk hne (by interval_cases k <;> simp)⟩

theorem nonempty_of_not_null {X : Set Space} (hn : ¬ NullSet X) : X.Nonempty := by
  by_contra h
  exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)

/-- The angle of a cell at its first edge. -/
theorem dihX_form {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hn : ¬ NullSet (mcell k V [u, v, c, d])) :
    dihX V (mcell k V [u, v, c, d]) u v =
      (if k = 2 then dihu2 V [u, v, c, d] else if k = 3 then dihu3 V [u, v, c, d]
        else dihu4 [u, v, c, d]) := by
  have huv := barV_ne hP hb
  obtain ⟨huX, hvX⟩ := edge_mem hP hb hk2 hk (nonempty_of_not_null hn)
  have hu : u ∈ V := hb.subset (show u ∈ {w | w ∈ [u, v, c, d]} by simp)
  have hv : v ∈ V := hb.subset (show v ∈ {w | w ∈ [u, v, c, d]} by simp)
  obtain ⟨ε1, h1, e1⟩ := dihX_vol hP ⟨k, _, rfl, hb⟩ hn hu hv huX hvX huv
  obtain ⟨ε2, h2, e2⟩ := mcell_wedge_vol hP hb hk2 hk hn
  have hε : 0 < min ε1 ε2 := lt_min h1 h2
  have a1 := e1 _ hε (min_le_left _ _)
  have a2 := e2 _ hε (min_le_right _ _)
  have h3 : 0 < min ε1 ε2 ^ 3 := pow_pos hε 3
  have a3 := a1.symm.trans a2
  exact mul_right_cancel₀ h3.ne' (by linarith)

/-- The edge of the cell. -/
theorem edge_of_form {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hn : ¬ NullSet (mcell k V [u, v, c, d])) :
    ({u, v} : Set Space) ∈ edgeX V (mcell k V [u, v, c, d]) := by
  obtain ⟨huX, hvX⟩ := edge_mem hP hb hk2 hk (nonempty_of_not_null hn)
  have hu : u ∈ V := hb.subset (show u ∈ {w | w ∈ [u, v, c, d]} by simp)
  have hv : v ∈ V := hb.subset (show v ∈ {w | w ∈ [u, v, c, d]} by simp)
  exact ((edge_cell_iff hP hu hv (barV_ne hP hb) _).2 ⟨⟨k, _, rfl, hb⟩, hn, huX, hvX⟩).2

/-- The three kinds of cells at an edge. -/
theorem cell_cases {V : Set Space} {u v c d : Space} {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hne : (mcell k V [u, v, c, d]).Nonempty) :
    (k = 2 ∧ hl [u, v] < √2 ∧ √2 ≤ hl [u, v, c, d]) ∨
      (k = 3 ∧ hl [u, v, c] < √2 ∧ √2 ≤ hl [u, v, c, d]) ∨
      (k = 4 ∧ hl [u, v, c, d] < √2) := by
  obtain ⟨x, hx⟩ := hne
  have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  interval_cases k
  · refine Or.inl ⟨rfl, ?_⟩
    rw [hm2, mcell2_explicit] at hx
    by_contra hc
    rw [if_neg hc] at hx
    exact hx
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rw [hm3, mcell3_explicit] at hx
    by_contra hc
    rw [if_neg hc] at hx
    exact hx
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [mcell_ge_four le_rfl V _] at hx
    unfold mcell4 at hx
    by_contra hc
    rw [if_neg hc] at hx
    exact hx

/-- A 3-cell at an edge has a leaf. -/
theorem leaf_of_three {V : Set Space} {u v c d : Space} (hb : BarV V 3 [u, v, c, d])
    (h : hl [u, v, c] < √2) : Leaf V [u, v, c] :=
  ⟨⟨rfl, fun vl hvl hpos => hb.2 vl (hvl.trans ⟨[d], rfl⟩) hpos⟩, h⟩

/-- A 4-cell at an edge has two leaves. -/
theorem leaf_of_four {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) (h : hl [u, v, c, d] < √2) :
    Leaf V [u, v, c] ∧ Leaf V [u, v, d] ∧ c ≠ d := by
  have hnd := hb.nodup hP h
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd'
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd'
  refine ⟨barV_of_sub hP hb h (j := 2) (wl := [u, v, c]) rfl (fun w hw => ?_) ?_,
    barV_of_sub hP hb h (j := 2) (wl := [u, v, d]) rfl (fun w hw => ?_) ?_, n6⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨n1, n2⟩, n4⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨n1, n3⟩, n5⟩

/-- A 2-cell at a critical edge. -/
theorem two_cell_term (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v c d : Space} (hb : BarV V 3 [u, v, c, d])
    (hn : ¬ NullSet (mcell 2 V [u, v, c, d])) (h2 : hl [u, v] ≤ Flyspeck.hplus) :
    0.008 * dihX V (mcell 2 V [u, v, c, d]) u v ≤ gammaX V (mcell 2 V [u, v, c, d]) lmfun ∧
      betaBumpV1 V {u, v} (mcell 2 V [u, v, c, d]) = 0 := by
  obtain ⟨θ, hθ, hg, hd2, hlt, hedge, hdih⟩ := gammaX_two_cell hP hb hn
  constructor
  · rw [hl_pair] at h2
    have h := H.GRKIBMP_A_V2 (dist u v) 1 1 1 1 1
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    have one : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, le_rfl⟩
    have h := h ⟨hd2, by linarith⟩ one one one one one
    have e : Flyspeck.gamma2_x1_div_a_v2 (Flyspeck.h0cut (dist u v)) (dist u v * dist u v)
        (1 * 1) (1 * 1) (1 * 1) (1 * 1) (1 * 1) =
        Flyspeck.gamma2_x_div_azim_v2 (Flyspeck.h0cut (dist u v)) (dist u v * dist u v) := rfl
    rw [e, gamma2_form (by linarith)] at h
    rw [hg, lmfun_fly, ← hdih]
    have := mul_le_mul_of_nonneg_left h.le hθ
    linarith
  · unfold betaBumpV1
    rw [if_neg]
    rintro ⟨hXm, -, -, ⟨a, b, hab, hedge', -, -⟩, -⟩
    have ha : a ∈ VX V (mcell 2 V [u, v, c, d]) \ {u, v} := by
      rw [hab]; exact Set.mem_insert _ _
    have ha2 := ha.1
    rw [VX_eq hP hXm hn] at ha2
    have ha3 := (mem_V_mcell hP hb (by norm_num : 2 ≤ 4) ha2.1 ha2.2).2
    apply ha.2
    simpa using ha3

/-- The term of a 2-cell at a critical edge is not negative. -/
theorem two_cell_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v c d : Space} (hb : BarV V 3 [u, v, c, d])
    (hn : ¬ NullSet (mcell 2 V [u, v, c, d])) (h2 : hl [u, v] ≤ Flyspeck.hplus) :
    0 ≤ gammaX V (mcell 2 V [u, v, c, d]) lmfun * criticalWeight V (mcell 2 V [u, v, c, d]) +
      betaBumpV1 V {u, v} (mcell 2 V [u, v, c, d]) := by
  obtain ⟨h1, h3⟩ := two_cell_term H hP hb hn h2
  rw [h3, add_zero]
  have := dihX_nonneg V (mcell 2 V [u, v, c, d]) u v
  exact mul_nonneg (by linarith) (critWeight_bounds V _).1

end Kepler.Sample
