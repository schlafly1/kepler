/-
The first half of the main statement, stage 35: the data of the model of the cells at an
edge (for `OXLZLEZ`; Flyspeck `cc_data_v8`, `CC_BOOL_MODEL`, `CC_BOOL_PREP`,
`real_model_periodic`, `real_model_sum_azim` in `packing/OXLZLEZ3.hl`, with other proofs).

For a list `E : LeafEnum V u v n f` of the leaves of the 4-cells at an edge:

* `E.cellA i`, `E.cellB i`: the first and the last cell of the block `i`
  (`cellA_form`, `cellB_form`); in a block without a 4-cell they are two different 3-cells
  (`cellA_three`, `cellB_three`, `cellA_ne_cellB`).
* `E.four_or`: of two consecutive blocks, one has a 4-cell.
* `E.cc`: the data `Oxl.CC` of the model; `cc_boolPrep`, `cc_boolModel` (with the clause
  `eta_small` as a hypothesis), `cc_sum_azim`, `cc_sum_gg`.
-/
import KeplerSample.EdgeBlocks
import KeplerSample.Oxl

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The term of a cell in the cell cluster inequality. -/
noncomputable def cterm (V : Set Space) (u v : Space) (X : Set Space) : ℝ :=
  gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u, v} X

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

theorem f_mod (E : LeafEnum V u v n f) (i : ℕ) : f (i % n) = f i := by
  have key : ∀ k j, f (j + k * n) = f j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [show j + (k + 1) * n = (j + k * n) + n by ring, E.per, ih]
  have := key (i / n) (i % n)
  rw [Nat.mul_comm, Nat.mod_add_div] at this
  exact this.symm

theorem az_lt_hi (E : LeafEnum V u v n f) {i : ℕ} (hi : i < n) :
    az u v (f 0) (f i) < E.hi i := by
  unfold LeafEnum.hi
  split_ifs with h
  · exact E.mono i (i + 1) (by omega) h
  · exact az_lt _ _ _ _

theorem f_succ_ne (E : LeafEnum V u v n f) (hP : Packing V) {i : ℕ} (hi : i < n) :
    f (i + 1) ≠ f i := by
  intro h
  have h2 := E.two_le hP
  by_cases h1 : i + 1 < n
  · have := E.mono i (i + 1) (by omega) h1
    rw [h] at this
    exact lt_irrefl _ this
  · have e : f (i + 1) = f 0 := by rw [show i + 1 = n by omega]; exact E.per_n
    have := E.mono 0 i (by omega) hi
    rw [← h, e] at this
    exact lt_irrefl _ this

/-- A cell that begins at the angle of `f i` is in the block `i`. -/
theorem starts_in_block (E : LeafEnum V u v n f) {i : ℕ} (hi : i < n) {X : Set Space}
    (hX : X ∈ EC V u v) (hs : startAz u v (f 0) X = az u v (f 0) (f i)) : X ∈ E.block i :=
  ⟨hX, hs.ge, by rw [hs]; exact E.az_lt_hi hi⟩

/-- A cell that ends at the angle of `f (i + 1)` is in the block `i`. -/
theorem ends_in_block (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) {X : Set Space} (hX : X ∈ EC V u v)
    (he : EndsAt V u v (f 0) X (f (i + 1))) :
    X ∈ E.block i ∧ startAz u v (f 0) X + dihX V X u v = E.hi i := by
  have h0 := E.leaf hP 0
  obtain ⟨g0, g1, -, g3⟩ := arc_bounds hP hS h0 hX
  have hend : startAz u v (f 0) X + dihX V X u v = E.hi i := by
    unfold LeafEnum.hi
    split_ifs with h1
    · rcases he with h | ⟨-, hz⟩
      · exact h.symm
      · have := E.mono 0 (i + 1) (by omega) h1
        rw [E.az_zero hP hS] at this
        linarith
    · have e : f (i + 1) = f 0 := by rw [show i + 1 = n by omega]; exact E.per_n
      rw [e] at he
      rcases he with h | ⟨h, -⟩
      · rw [E.az_zero hP hS] at h
        linarith
      · exact h
  refine ⟨⟨hX, ?_, by rw [← hend]; linarith⟩, hend⟩
  by_contra hc
  push Not at hc
  have := arc_leaf hP hS h0 (E.leaf hP i) hX hc
  have := E.az_lt_hi hi
  linarith

/-- The first cell of a block. -/
theorem first_cell (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, f i, d] ∧
      ¬ NullSet (mcell k V [u, v, f i, d]) ∧ mcell k V [u, v, f i, d] ∈ E.block i ∧
      startAz u v (f 0) (mcell k V [u, v, f i, d]) = az u v (f 0) (f i) := by
  obtain ⟨k, d, hk, hb, hn, hE, -, hs⟩ := arc_leaf_pos hP hS (E.leaf hP 0) (E.leaf hP i)
  exact ⟨k, d, hk, hb, hn, E.starts_in_block hi hE hs, hs⟩

/-- The last cell of a block. -/
theorem last_cell (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, f (i + 1), d] ∧
      ¬ NullSet (mcell k V [u, v, f (i + 1), d]) ∧
      mcell k V [u, v, f (i + 1), d] ∈ E.block i ∧
      startAz u v (f 0) (mcell k V [u, v, f (i + 1), d]) +
        dihX V (mcell k V [u, v, f (i + 1), d]) u v = E.hi i := by
  obtain ⟨k, d, hk, hb, hn, hE, -, he⟩ :=
    arc_leaf_neg hP hS (E.leaf hP 0) (E.leaf hP (i + 1))
  obtain ⟨h1, h2⟩ := E.ends_in_block hP hS hi hE he
  exact ⟨k, d, hk, hb, hn, h1, h2⟩

/-- The block `i` has a 4-cell. -/
def four0 (E : LeafEnum V u v n f) (i : ℕ) : Prop :=
  ∃ c d, BarV V 3 [u, v, c, d] ∧ hl [u, v, c, d] < √2 ∧ mcell 4 V [u, v, c, d] ∈ E.block i

/-- Of two consecutive blocks, one has a 4-cell. -/
theorem four_or (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) : E.four0 i ∨ E.four0 ((i + 1) % n) := by
  have h0 := E.leaf hP 0
  obtain ⟨d, hb, hh⟩ := E.mem (i + 1)
  obtain ⟨-, hE, -⟩ := four_cell_ok hP hb hh
  rcases four_cell_arc hP hS h0 hb hh with ⟨hs, -⟩ | ⟨-, he⟩
  · right
    refine ⟨f (i + 1), d, hb, hh, E.starts_in_block (Nat.mod_lt _ E.pos) hE ?_⟩
    rw [E.f_mod]
    exact hs
  · left
    exact ⟨f (i + 1), d, hb, hh, (E.ends_in_block hP hS hi hE he).1⟩

/-- The first cell of the block `i`. -/
noncomputable def cellA (E : LeafEnum V u v n f) (i : ℕ) : Set Space :=
  Classical.epsilon fun X : Set Space =>
    X ∈ E.block i ∧ startAz u v (f 0) X = az u v (f 0) (f i)

/-- The last cell of the block `i`. -/
noncomputable def cellB (E : LeafEnum V u v n f) (i : ℕ) : Set Space :=
  Classical.epsilon fun X : Set Space =>
    X ∈ E.block i ∧ startAz u v (f 0) X + dihX V X u v = E.hi i

theorem cellA_form (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, f i, d] ∧
      ¬ NullSet (mcell k V [u, v, f i, d]) ∧ E.cellA i = mcell k V [u, v, f i, d] ∧
      E.cellA i ∈ E.block i := by
  obtain ⟨k, d, hk, hb, hn, hB, hs⟩ := E.first_cell hP hS hi
  have hex : ∃ X : Set Space, X ∈ E.block i ∧ startAz u v (f 0) X = az u v (f 0) (f i) :=
    ⟨_, hB, hs⟩
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
  have h1' : E.cellA i ∈ E.block i := h1
  have h2' : startAz u v (f 0) (E.cellA i) = az u v (f 0) (f i) := h2
  obtain ⟨-, g1, -, -⟩ := arc_bounds hP hS (E.leaf hP 0) hB.1
  have e : E.cellA i = mcell k V [u, v, f i, d] :=
    arc_unique hP hS (E.leaf hP 0) h1'.1 hB.1 (by rw [h2', hs]) (by rw [h2', hs]; linarith)
  exact ⟨k, d, hk, hb, hn, e, h1'⟩

theorem cellB_form (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, f (i + 1), d] ∧
      ¬ NullSet (mcell k V [u, v, f (i + 1), d]) ∧
      E.cellB i = mcell k V [u, v, f (i + 1), d] ∧ E.cellB i ∈ E.block i := by
  obtain ⟨k, d, hk, hb, hn, hB, hs⟩ := E.last_cell hP hS hi
  have hex : ∃ X : Set Space, X ∈ E.block i ∧
      startAz u v (f 0) X + dihX V X u v = E.hi i := ⟨_, hB, hs⟩
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
  have h1' : E.cellB i ∈ E.block i := h1
  have h2' : startAz u v (f 0) (E.cellB i) + dihX V (E.cellB i) u v = E.hi i := h2
  obtain ⟨-, g1, -, -⟩ := arc_bounds hP hS (E.leaf hP 0) hB.1
  obtain ⟨-, g1', -, -⟩ := arc_bounds hP hS (E.leaf hP 0) h1'.1
  have e : E.cellB i = mcell k V [u, v, f (i + 1), d] := by
    rcases le_total (startAz u v (f 0) (mcell k V [u, v, f (i + 1), d]))
      (startAz u v (f 0) (E.cellB i)) with h | h
    · exact arc_unique hP hS (E.leaf hP 0) h1'.1 hB.1 h (by linarith)
    · exact (arc_unique hP hS (E.leaf hP 0) hB.1 h1'.1 h (by linarith)).symm
  exact ⟨k, d, hk, hb, hn, e, h1'⟩

theorem four0_of_cell (E : LeafEnum V u v n f) {i : ℕ} {c d : Space}
    (hb : BarV V 3 [u, v, c, d]) (hn : ¬ NullSet (mcell 4 V [u, v, c, d]))
    (hB : mcell 4 V [u, v, c, d] ∈ E.block i) : E.four0 i := by
  rcases cell_cases (by norm_num) le_rfl (nonempty_of_not_null hn) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · omega
  · omega
  · exact ⟨c, d, hb, h, hB⟩

/-- In a block without a 4-cell the first cell is a 3-cell. -/
theorem cellA_three (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : ¬ E.four0 i) :
    ∃ d, BarV V 3 [u, v, f i, d] ∧ ¬ NullSet (mcell 3 V [u, v, f i, d]) ∧
      E.cellA i = mcell 3 V [u, v, f i, d] := by
  obtain ⟨k, d, hk, hb, hn, e, hB⟩ := E.cellA_form hP hS hi
  rcases hk with rfl | rfl
  · exact ⟨d, hb, hn, e⟩
  · rw [e] at hB
    exact absurd (E.four0_of_cell hb hn hB) h4

/-- In a block without a 4-cell the last cell is a 3-cell. -/
theorem cellB_three (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : ¬ E.four0 i) :
    ∃ d, BarV V 3 [u, v, f (i + 1), d] ∧ ¬ NullSet (mcell 3 V [u, v, f (i + 1), d]) ∧
      E.cellB i = mcell 3 V [u, v, f (i + 1), d] := by
  obtain ⟨k, d, hk, hb, hn, e, hB⟩ := E.cellB_form hP hS hi
  rcases hk with rfl | rfl
  · exact ⟨d, hb, hn, e⟩
  · rw [e] at hB
    exact absurd (E.four0_of_cell hb hn hB) h4

/-- In a block without a 4-cell the first and the last cell are different. -/
theorem cellA_ne_cellB (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : ¬ E.four0 i) : E.cellA i ≠ E.cellB i := by
  obtain ⟨d, hb, hn, e⟩ := E.cellA_three hP hS hi h4
  obtain ⟨d', hb', hn', e'⟩ := E.cellB_three hP hS hi h4
  intro heq
  obtain ⟨-, -, hwV, -, huw, hvw⟩ := leaf_basic hP (E.leaf hP (i + 1))
  have hw : f (i + 1) ∈ mcell 3 V [u, v, f (i + 1), d'] :=
    take_mem_mcell hP hb' (by norm_num) (by norm_num) (nonempty_of_not_null hn') (by simp)
  rw [← e', ← heq, e] at hw
  have hmem := (mem_V_mcell hP hb (by norm_num) hwV hw).2
  simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with h1 | h1 | h1
  · exact huw h1.symm
  · exact hvw h1.symm
  · exact E.f_succ_ne hP hi h1

/-! ### The data of the model -/

/-- The data of the model of the cells at the edge (Flyspeck `cc_data_v8`). -/
noncomputable def cc (E : LeafEnum V u v n f) : Oxl.CC where
  azim := fun i => E.hi (i % n) - az u v (f 0) (f (i % n))
  gg := fun i => ∑ᶠ X ∈ E.block (i % n), cterm V u v X
  gg3a := fun i => gammaX V (E.cellA (i % n)) lmfun * criticalWeight V (E.cellA (i % n))
  gg3b := fun i => gammaX V (E.cellB (i % n)) lmfun * criticalWeight V (E.cellB (i % n))
  subcrit := fun i => dist (f i) (f (i + 1)) < 2 * Flyspeck.hminus
  crit := fun i => 2 * Flyspeck.hminus ≤ dist (f i) (f (i + 1)) ∧
    dist (f i) (f (i + 1)) ≤ 2 * Flyspeck.hplus
  supercrit := fun i => 2 * Flyspeck.hplus < dist (f i) (f (i + 1))
  small := fun i => dist u (f i) < 2 * Flyspeck.hminus ∧ dist v (f i) < 2 * Flyspeck.hminus
  smallEta := fun i => hl [u, v, f i] < 1.34
  four := fun i => E.four0 (i % n)
  card := n

theorem cc_boolPrep (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) :
    Oxl.BoolPrep E.cc := by
  intro i h1 h2
  rcases E.four_or hP hS (Nat.mod_lt i E.pos) with h | h
  · exact h1 h
  · rw [Nat.mod_add_mod] at h
    exact h2 h

/-- `cc_bool_model_v11` for the data, but for the clause `eta_small`. -/
theorem cc_boolModel (E : LeafEnum V u v n f)
    (heta : ∀ i, hl [u, v, f i] < 1.34 →
      dist u (f i) < 2 * Flyspeck.hminus ∧ dist v (f i) < 2 * Flyspeck.hminus) :
    Oxl.BoolModel E.cc where
  card_ne := E.pos.ne'
  per_subcrit := fun i => by
    show (dist (f (i + n)) (f (i + n + 1)) < _) = (dist (f i) (f (i + 1)) < _)
    rw [show i + n + 1 = (i + 1) + n by omega, E.per, E.per]
  per_crit := fun i => by
    show (_ ≤ dist (f (i + n)) (f (i + n + 1)) ∧ dist (f (i + n)) (f (i + n + 1)) ≤ _) =
      (_ ≤ dist (f i) (f (i + 1)) ∧ dist (f i) (f (i + 1)) ≤ _)
    rw [show i + n + 1 = (i + 1) + n by omega, E.per, E.per]
  per_supercrit := fun i => by
    show (_ < dist (f (i + n)) (f (i + n + 1))) = (_ < dist (f i) (f (i + 1)))
    rw [show i + n + 1 = (i + 1) + n by omega, E.per, E.per]
  per_small := fun i => by
    show (dist u (f (i + n)) < _ ∧ dist v (f (i + n)) < _) =
      (dist u (f i) < _ ∧ dist v (f i) < _)
    rw [E.per]
  per_smallEta := fun i => by
    show (hl [u, v, f (i + n)] < 1.34) = (hl [u, v, f i] < 1.34)
    rw [E.per]
  per_four := fun i => by
    show E.four0 ((i + n) % n) = E.four0 (i % n)
    rw [Nat.add_mod_right]
  crit_super := fun i h => by
    have h1 : dist (f i) (f (i + 1)) ≤ 2 * Flyspeck.hplus := h.1.2
    have h2 : 2 * Flyspeck.hplus < dist (f i) (f (i + 1)) := h.2
    linarith
  crit_sub := fun i h => by
    have h1 : 2 * Flyspeck.hminus ≤ dist (f i) (f (i + 1)) := h.1.1
    have h2 : dist (f i) (f (i + 1)) < 2 * Flyspeck.hminus := h.2
    linarith
  super_sub := fun i h => by
    have h1 : 2 * Flyspeck.hplus < dist (f i) (f (i + 1)) := h.1
    have h2 : dist (f i) (f (i + 1)) < 2 * Flyspeck.hminus := h.2
    have h3 : Flyspeck.hminus ≤ Flyspeck.hplus := by
      unfold Flyspeck.hplus
      have := Flyspeck.Derive.hminus_hi
      linarith
    linarith
  four_cases := fun i _ => by
    show (2 * Flyspeck.hminus ≤ dist (f i) (f (i + 1)) ∧
        dist (f i) (f (i + 1)) ≤ 2 * Flyspeck.hplus) ∨
      dist (f i) (f (i + 1)) < 2 * Flyspeck.hminus ∨
      2 * Flyspeck.hplus < dist (f i) (f (i + 1))
    rcases lt_or_ge (dist (f i) (f (i + 1))) (2 * Flyspeck.hminus) with h | h
    · exact Or.inr (Or.inl h)
    · rcases le_or_gt (dist (f i) (f (i + 1))) (2 * Flyspeck.hplus) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr h')
  eta_small := fun i h => heta i h

/-- The angles of the model add up to `2 π` (`real_model_sum_azim`). -/
theorem cc_sum_azim (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) :
    ∑ i ∈ Finset.range n, E.cc.azim i = 2 * π := by
  obtain ⟨hu, hv, -, huv, -, -⟩ := leaf_basic hP (E.leaf hP 0)
  have h1 := E.block_sum_all hP hS (fun X => dihX V X u v)
  have h2 : ∑ᶠ X ∈ EC V u v, dihX V X u v = 2 * π :=
    dihX_sum_eq hP hS hu hv huv (leaf_hl_edge hP (E.leaf hP 0))
  rw [← h2, ← h1]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.1 hi
  show E.hi (i % n) - az u v (f 0) (f (i % n)) = _
  rw [Nat.mod_eq_of_lt hi', E.block_sum hP hS hi']

/-- The sum of the model is the sum of the terms of the cells at the edge. -/
theorem cc_sum_gg (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) :
    ∑ i ∈ Finset.range n, E.cc.gg i = ∑ᶠ X ∈ EC V u v, cterm V u v X := by
  rw [← E.block_sum_all hP hS (cterm V u v)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  show ∑ᶠ X ∈ E.block (i % n), cterm V u v X = _
  rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]

end LeafEnum

end Kepler.Sample
