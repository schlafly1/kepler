/-
The first half of the main statement, stage 33: the leaves of the 4-cells at an edge in
cyclic order (for `OXLZLEZ`; Flyspeck `s_leaf`, `leaf_rank`, `LEAF_RANKING_LEMMA`,
`S_LEAF_FINITE`, `MCELL4_FULL_WEDGE` in `packing/OXLZLEZ3.hl`, with other proofs).

* `sLeaves V u v`: the points `w` with a 4-cell `[u, v, w, d]` (Flyspeck `s_leaf`).
* `four_cell_ok`: such a 4-cell has positive volume and is a cell at the edge.
* `LeafEnum V u v n f`: `f` lists the points of `sLeaves V u v` with period `n` in the order
  of the azimuth angle from `f 0`; `exists_leafEnum`.
* `LeafEnum.four_next`: the 4-cell that begins at the leaf `f i` ends at the leaf
  `f (i + 1)`, the next one.
-/
import KeplerSample.EdgeArcs

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The leaves in the 4-cells at the edge `{u, v}` (Flyspeck `s_leaf`). -/
def sLeaves (V : Set Space) (u v : Space) : Set Space :=
  {w | ∃ d, BarV V 3 [u, v, w, d] ∧ hl [u, v, w, d] < √2}

theorem sLeaf_leaf {V : Set Space} (hP : Packing V) {u v w : Space} (h : w ∈ sLeaves V u v) :
    Leaf V [u, v, w] := by
  obtain ⟨d, hb, hh⟩ := h
  exact (leaf_of_four hP hb hh).1

theorem sLeaves_finite {V : Set Space} (hP : Packing V) (hS : Saturated V) (u v : Space) :
    (sLeaves V u v).Finite := by
  refine (KIUMVTC u 4 hP).subset ?_
  rintro w ⟨d, hb, -⟩
  exact ⟨hb.subset (show w ∈ {x | x ∈ [u, v, w, d]} by simp), by
    rw [mem_ball]
    exact barV_dist_lt hS hb (by simp) (by simp)⟩

/-- The other leaf of a 4-cell. -/
theorem sLeaf_other {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hh : hl [u, v, w, d] < √2) :
    BarV V 3 [u, v, d, w] ∧ hl [u, v, d, w] < √2 := by
  have hnd := hb.nodup hP hh
  have hp : ([u, v, w, d] : List Space).Perm [u, v, d, w] :=
    List.Perm.cons u (List.Perm.cons v (List.Perm.swap d w []))
  exact barV_of_sub hP hb hh (j := 3) (wl := [u, v, d, w]) rfl
    (fun x hx => hp.mem_iff.2 hx) (hp.nodup hnd)

set_option maxHeartbeats 800000 in
/-- The four points of a 4-cell are not in a plane. -/
theorem four_cell_triple {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hh : hl [u, v, w, d] < √2) :
    triple (v - u) (w - u) (d - u) ≠ 0 := by
  intro h0
  obtain ⟨hleaf, -, -⟩ := leaf_of_four hP hb hh
  obtain ⟨-, -, -, huv, huw, hvw⟩ := leaf_basic hP hleaf
  obtain ⟨c, R, hc, -, -⟩ := hleaf.1.isCC hleaf.2
  obtain ⟨N, hNd⟩ : ∃ N, N = cross (v - u) (w - u) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hNd]
    exact cross_ne_zero_of_cc huv huw hvw (hc.2 u (by simp)) (hc.2 v (by simp))
      (hc.2 w (by simp))
  have hx : ∀ x ∈ [u, v, w, d], inner ℝ (x - u) N = 0 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [sub_self, inner_zero_left]
    · rw [hNd, real_inner_comm]; exact cross_inner_left _ _
    · rw [hNd, real_inner_comm]; exact cross_inner_right _ _
    · rw [hNd, real_inner_comm, ← triple_inner_left]; exact h0
  have hNo : N ∈ (vectorSpan ℝ {x | x ∈ [u, v, w, d]})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hxs
    rw [vectorSpan_def] at hxs
    induction hxs using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a, ha, b, hb', rfl⟩ := h
      simp only [vsub_eq_sub]
      have : a - b = (a - u) - (b - u) := by abel
      rw [this, inner_sub_left, hx a ha, hx b hb', sub_zero]
    | zero => exact inner_zero_left _
    | add x y _ _ hx' hy' => rw [inner_add_left, hx', hy', add_zero]
    | smul a x _ hx' => rw [real_inner_smul_left, hx', mul_zero]
  have h3 : dm {x | x ∈ [u, v, w, d]} = 3 := hb.dm_eq hP hh
  have h1 := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ {x | x ∈ [u, v, w, d]})
  have h3' : Module.finrank ℝ Space = 3 := by simp [Space]
  have h4 : Module.finrank ℝ ↥(vectorSpan ℝ {x | x ∈ [u, v, w, d]})ᗮ = 0 := by
    have h3'' : Module.finrank ℝ ↥(vectorSpan ℝ {x | x ∈ [u, v, w, d]}) = 3 := h3
    omega
  have h5 := Submodule.finrank_eq_zero.1 h4
  rw [h5, Submodule.mem_bot] at hNo
  exact hN0 hNo

/-- A 4-cell at an edge has positive volume and is a cell at the edge. -/
theorem four_cell_ok {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hh : hl [u, v, w, d] < √2) :
    ¬ NullSet (mcell 4 V [u, v, w, d]) ∧ mcell 4 V [u, v, w, d] ∈ EC V u v ∧
      LocalWedge (mcell 4 V [u, v, w, d]) u v w d := by
  have hD := four_cell_triple hP hb hh
  have hset4 : ({x | x ∈ [u, v, w, d]} : Set Space) = {u, v, w, d} := by
    ext x
    simp only [mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
      mem_singleton_iff]
  have hw : LocalWedge (mcell 4 V [u, v, w, d]) u v w d := by
    rw [mcell_ge_four le_rfl V _]
    unfold mcell4
    rw [if_pos hh, hset4]
    exact ⟨hD, hull_eq_wedge_near hD⟩
  have hn := localWedge_not_null hw
  exact ⟨hn, ⟨⟨4, _, rfl, hb⟩, edge_of_form hP hb (by norm_num) le_rfl hn⟩, hw⟩

/-- The end of an interval at the angle of `p`. -/
def EndsAt (V : Set Space) (u v w0 : Space) (X : Set Space) (p : Space) : Prop :=
  az u v w0 p = startAz u v w0 X + dihX V X u v ∨
    (startAz u v w0 X + dihX V X u v = 2 * π ∧ az u v w0 p = 0)

/-- The interval of a 4-cell goes from one of its leaves to the other. -/
theorem four_cell_arc {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 w d : Space}
    (h0 : Leaf V [u, v, w0]) (hb : BarV V 3 [u, v, w, d]) (hh : hl [u, v, w, d] < √2) :
    (startAz u v w0 (mcell 4 V [u, v, w, d]) = az u v w0 w ∧
        EndsAt V u v w0 (mcell 4 V [u, v, w, d]) d) ∨
      (startAz u v w0 (mcell 4 V [u, v, w, d]) = az u v w0 d ∧
        EndsAt V u v w0 (mcell 4 V [u, v, w, d]) w) := by
  obtain ⟨hn, hE, hw⟩ := four_cell_ok hP hb hh
  rcases lt_or_gt_of_ne hw.1 with hneg | hpos
  · right
    have ho : OWedge (mcell 4 V [u, v, w, d]) u v d w :=
      ⟨localWedge_swap hw, by rw [triple_swap]; linarith⟩
    obtain ⟨e1, -, -, -, -, e6⟩ := arc_data hP hS h0 hE ho
    exact ⟨e1, e6⟩
  · left
    obtain ⟨e1, -, -, -, -, e6⟩ := arc_data hP hS h0 hE ⟨hw, hpos⟩
    exact ⟨e1, e6⟩

/-! ### The list of the leaves -/

/-- A finite set in the order of a key, as a function of period `n`. -/
theorem exists_cyclic_enum {α : Type*} {S : Set α} (hfin : S.Finite) (hne : S.Nonempty)
    (κ : α → ℝ) (hinj : ∀ a ∈ S, ∀ b ∈ S, κ a = κ b → a = b) :
    ∃ (n : ℕ) (f : ℕ → α), 0 < n ∧ (∀ i, f (i + n) = f i) ∧ (∀ i, f i ∈ S) ∧
      (∀ w ∈ S, ∃ i < n, f i = w) ∧ ∀ i j, i < j → j < n → κ (f i) < κ (f j) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Finset ℝ, K = hfin.toFinset.image κ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = K.card := ⟨_, rfl⟩
  have hnpos : 0 < n := by
    rw [hn, Finset.card_pos, hK]
    exact (hfin.toFinset_nonempty.2 hne).image κ
  have h2 : ∀ x ∈ K, ∃ w ∈ S, κ w = x := by
    intro x hx
    rw [hK, Finset.mem_image] at hx
    obtain ⟨w, hw, e⟩ := hx
    exact ⟨w, hfin.mem_toFinset.1 hw, e⟩
  have hmemK : ∀ j : Fin n, ∃ w ∈ S, κ w = K.orderEmbOfFin hn.symm j := fun j =>
    h2 _ (K.orderEmbOfFin_mem hn.symm j)
  choose g hgS hgκ using hmemK
  refine ⟨n, fun i => g ⟨i % n, Nat.mod_lt _ hnpos⟩, hnpos, ?_, fun i => hgS _, ?_, ?_⟩
  · intro i
    simp only [Nat.add_mod_right]
  · intro w hw
    have hx : κ w ∈ K := by
      rw [hK]; exact Finset.mem_image_of_mem κ (hfin.mem_toFinset.2 hw)
    have hr : κ w ∈ Set.range (K.orderEmbOfFin hn.symm) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hx
    obtain ⟨j, hj⟩ := hr
    refine ⟨j.1, j.2, ?_⟩
    have e : (⟨j.1 % n, Nat.mod_lt _ hnpos⟩ : Fin n) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    show g ⟨j.1 % n, Nat.mod_lt _ hnpos⟩ = w
    rw [e]
    exact hinj _ (hgS j) _ hw (by rw [hgκ, hj])
  · intro i j hij hj
    show κ (g ⟨i % n, Nat.mod_lt _ hnpos⟩) < κ (g ⟨j % n, Nat.mod_lt _ hnpos⟩)
    rw [hgκ, hgκ]
    apply (K.orderEmbOfFin hn.symm).strictMono
    rw [Fin.lt_def]
    show i % n < j % n
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj]
    exact hij

/-- `f` lists the leaves of the 4-cells at the edge `{u, v}`, with period `n`, in the order of
the azimuth angle from `f 0` (Flyspeck `leaf_rank`). -/
structure LeafEnum (V : Set Space) (u v : Space) (n : ℕ) (f : ℕ → Space) : Prop where
  pos : 0 < n
  per : ∀ i, f (i + n) = f i
  mem : ∀ i, f i ∈ sLeaves V u v
  surj : ∀ w ∈ sLeaves V u v, ∃ i < n, f i = w
  mono : ∀ i j, i < j → j < n → az u v (f 0) (f i) < az u v (f 0) (f j)

theorem az_self {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 : Space}
    (h0 : Leaf V [u, v, w0]) : az u v w0 w0 = 0 :=
  azim_self (leaf_nc hP hS h0)

theorem exists_leafEnum {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v : Space}
    (hne : (sLeaves V u v).Nonempty) : ∃ n f, LeafEnum V u v n f := by
  obtain ⟨w0, hw0⟩ := hne
  have h0 := sLeaf_leaf hP hw0
  obtain ⟨n, f, hn, hper, hmem, hsurj, hmono⟩ :=
    exists_cyclic_enum (sLeaves_finite hP hS u v) ⟨w0, hw0⟩ (az u v w0)
      (fun a ha b hb h => az_leaf_inj hP hS h0 (sLeaf_leaf hP ha) (sLeaf_leaf hP hb) h)
  have hf0 : f 0 = w0 := by
    obtain ⟨j, hj, hfj⟩ := hsurj w0 hw0
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · exact hfj
    · exfalso
      have := hmono 0 j hjp hj
      rw [hfj, az_self hP hS h0] at this
      exact absurd this (not_lt.2 (az_nonneg _ _ _ _))
  exact ⟨n, f, hn, hper, hmem, hsurj, by rw [hf0]; exact hmono⟩

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

theorem leaf (E : LeafEnum V u v n f) (hP : Packing V) (i : ℕ) : Leaf V [u, v, f i] :=
  sLeaf_leaf hP (E.mem i)

theorem az_zero (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) :
    az u v (f 0) (f 0) = 0 := az_self hP hS (E.leaf hP 0)

theorem per_n (E : LeafEnum V u v n f) : f n = f 0 := by
  have := E.per 0
  rwa [zero_add] at this

/-- A leaf of a 4-cell with its angle from that of `f i` up to that of the next leaf. -/
theorem between (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) {w : Space} (hw : w ∈ sLeaves V u v)
    (h1 : az u v (f 0) (f i) ≤ az u v (f 0) w)
    (h2 : i + 1 < n → az u v (f 0) w < az u v (f 0) (f (i + 1))) : w = f i := by
  obtain ⟨j, hj, rfl⟩ := E.surj w hw
  rcases lt_trichotomy j i with h | h | h
  · exact absurd (E.mono j i h hi) (not_lt.2 h1)
  · rw [h]
  · exfalso
    have hi1 : i + 1 < n := by omega
    have h2' := h2 hi1
    rcases (show i + 1 = j ∨ i + 1 < j by omega) with h' | h'
    · rw [h'] at h2'; exact lt_irrefl _ h2'
    · exact absurd (E.mono (i + 1) j h' hj) (not_lt.2 h2'.le)

/-- There are at least two leaves. -/
theorem two_le (E : LeafEnum V u v n f) (hP : Packing V) : 2 ≤ n := by
  obtain ⟨d, hb, hh⟩ := E.mem 0
  obtain ⟨hb', hh'⟩ := sLeaf_other hP hb hh
  obtain ⟨-, -, hne⟩ := leaf_of_four hP hb hh
  obtain ⟨j, hj, hfj⟩ := E.surj d ⟨_, hb', hh'⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjp
  · exact absurd hfj hne
  · omega

/-- The angle of the next leaf, `2 π` after the last one. -/
noncomputable def hi (_E : LeafEnum V u v n f) (i : ℕ) : ℝ :=
  if i + 1 < n then az u v (f 0) (f (i + 1)) else 2 * π

set_option maxHeartbeats 800000 in
/-- The 4-cell that begins at the leaf `f i` ends at the next leaf. -/
theorem four_next (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) {d : Space} (hb : BarV V 3 [u, v, f i, d]) (hh : hl [u, v, f i, d] < √2)
    (hstart : startAz u v (f 0) (mcell 4 V [u, v, f i, d]) = az u v (f 0) (f i)) :
    d = f (i + 1) ∧
      startAz u v (f 0) (mcell 4 V [u, v, f i, d]) + dihX V (mcell 4 V [u, v, f i, d]) u v =
        E.hi i := by
  have h0 := E.leaf hP 0
  obtain ⟨hn, hE, -⟩ := four_cell_ok hP hb hh
  obtain ⟨-, g1, -, g3⟩ := arc_bounds hP hS h0 hE
  obtain ⟨hb', hh'⟩ := sLeaf_other hP hb hh
  have hds : d ∈ sLeaves V u v := ⟨_, hb', hh'⟩
  have hdl := sLeaf_leaf hP hds
  obtain ⟨-, -, hne⟩ := leaf_of_four hP hb hh
  rcases four_cell_arc hP hS h0 hb hh with ⟨-, hend⟩ | ⟨hs, -⟩
  · rcases hend with hA | ⟨hB1, hB2⟩
    · -- the end is the angle of `d`
      have hlt : az u v (f 0) (f i) < az u v (f 0) d := by rw [hA, hstart]; linarith
      obtain ⟨j, hj, hfj⟩ := E.surj d hds
      have hij : i < j := by
        by_contra hc
        rcases (show j < i ∨ j = i by omega) with h | h
        · have := E.mono j i h hi
          rw [hfj] at this
          linarith
        · rw [h] at hfj
          rw [hfj] at hlt
          exact lt_irrefl _ hlt
      have hi1 : i + 1 < n := by omega
      have hj1 : j = i + 1 := by
        by_contra hc
        have h' : i + 1 < j := by omega
        have m1 := E.mono (i + 1) j h' hj
        rw [hfj] at m1
        have m2 : startAz u v (f 0) (mcell 4 V [u, v, f i, d]) < az u v (f 0) (f (i + 1)) := by
          rw [hstart]; exact E.mono i (i + 1) (by omega) hi1
        have := arc_leaf hP hS h0 (E.leaf hP (i + 1)) hE m2
        linarith
      rw [hj1] at hfj
      refine ⟨hfj.symm, ?_⟩
      unfold LeafEnum.hi
      rw [if_pos hi1, hfj, hA]
    · -- the end is `2 π`
      have hd0 : d = f 0 :=
        az_leaf_inj hP hS h0 hdl h0 (by rw [hB2, E.az_zero hP hS])
      have hi1 : ¬ i + 1 < n := by
        intro hi1
        have m2 : startAz u v (f 0) (mcell 4 V [u, v, f i, d]) < az u v (f 0) (f (i + 1)) := by
          rw [hstart]; exact E.mono i (i + 1) (by omega) hi1
        have := arc_leaf hP hS h0 (E.leaf hP (i + 1)) hE m2
        have := az_lt u v (f 0) (f (i + 1))
        linarith
      have hin : i + 1 = n := by omega
      refine ⟨by rw [hin, E.per_n, hd0], ?_⟩
      unfold LeafEnum.hi
      rw [if_neg hi1, hB1]
  · exfalso
    rw [hstart] at hs
    exact hne (az_leaf_inj hP hS h0 (E.leaf hP i) hdl hs)

end LeafEnum

end Kepler.Sample
