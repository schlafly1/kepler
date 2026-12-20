/-
The first half of the main statement, stage 32: the cells at an edge as intervals of the
azimuth angle (for `OXLZLEZ`; Flyspeck `MCELL_IN_WEDGE`, `LEAF_RANK_AZIM_INJ`,
`CC_CELL_SUBSET_WEDGE` in `packing/OXLZLEZ3.hl`, with other proofs).

With a leaf `[u, v, w0]` for reference, `az u v w0 p` is the azimuth angle of `p` and
`startAz u v w0 X` the angle at which the wedge of the cell `X` begins.  A cell `X` at the
edge is the interval from `startAz X` to `startAz X + dihX X` in `[0, 2 π]`:

* `arc_bounds`: the interval is in `[0, 2 π]`, and `0 < dihX < π`;
* `arc_unique`: if the interval of `X` begins in the interval of `Y`, not at its end, then
  `X = Y`;
* `arc_leaf`: the angle of a leaf is not inside an interval;
* `arc_leaf_pos`, `arc_leaf_neg`: the cells at a leaf, whose intervals begin and end at the
  angle of the leaf;
* `az_leaf_inj`: different leaves have different angles.
-/
import KeplerSample.EdgeOrient

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The cells at the edge `{u, v}`. -/
def EC (V : Set Space) (u v : Space) : Set (Set Space) :=
  {X | X ∈ mcellSet V ∧ ({u, v} : Set Space) ∈ edgeX V X}

/-- The azimuth angle of `p` at the axis from `u` to `v`, from the half plane of `w0`. -/
noncomputable def az (u v w0 p : Space) : ℝ := azim 0 (v - u) (w0 - u) (p - u)

/-- The angle at which the oriented wedge of `X` begins. -/
noncomputable def startAz (u v w0 : Space) (X : Set Space) : ℝ :=
  Classical.epsilon fun t : ℝ => ∃ A B, OWedge X u v A B ∧ t = az u v w0 A

theorem az_nonneg (u v w0 p : Space) : 0 ≤ az u v w0 p := azim_nonneg _ _ _ _

theorem az_lt (u v w0 p : Space) : az u v w0 p < 2 * π := azim_lt _ _ _ _

theorem OWedge.ncA {X : Set Space} {u v A B : Space} (h : OWedge X u v A B) :
    ¬ Collinear ℝ {0, v - u, A - u} := not_collinear_of_triple h.2.ne'

theorem OWedge.ncB {X : Set Space} {u v A B : Space} (h : OWedge X u v A B) :
    ¬ Collinear ℝ {0, v - u, B - u} :=
  not_collinear_of_triple (b := B - u) (c := A - u)
    (by rw [triple_swap]; exact neg_ne_zero.2 h.2.ne')

theorem OWedge.angle {X : Set Space} {u v A B : Space} (h : OWedge X u v A B) :
    0 < azim 0 (v - u) (A - u) (B - u) ∧ azim 0 (v - u) (A - u) (B - u) < π :=
  (mu_wedge h.2).2

theorem leaf_basic {V : Set Space} (hP : Packing V) {u v w : Space} (h : Leaf V [u, v, w]) :
    u ∈ V ∧ v ∈ V ∧ w ∈ V ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have hnd := h.1.nodup hP h.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨huv, huw⟩, hvw⟩ := hnd
  have hV : ∀ x ∈ [u, v, w], x ∈ V := fun x hx => h.1.subset hx
  exact ⟨hV u (by simp), hV v (by simp), hV w (by simp), huv, huw, hvw⟩

theorem leaf_nc {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w : Space}
    (h : Leaf V [u, v, w]) : ¬ Collinear ℝ {0, v - u, w - u} := by
  obtain ⟨k, d, -, -, -, hY⟩ := leaf_cell_pos hP hS h
  exact hY.ncA

theorem az_eq_of_azim_zero {e a0 a b : Space} (nc0 : ¬ Collinear ℝ {0, e, a0})
    (nca : ¬ Collinear ℝ {0, e, a}) (ncb : ¬ Collinear ℝ {0, e, b})
    (h : azim 0 e a b = 0) : azim 0 e a0 a = azim 0 e a0 b := by
  have h1 := azim_lt 0 e a0 a
  have h2 := azim_nonneg 0 e a0 b
  rcases azim_add nc0 nca ncb with h' | h' <;> linarith

theorem azim_of_lt {e a0 a b : Space} (nc0 : ¬ Collinear ℝ {0, e, a0})
    (nca : ¬ Collinear ℝ {0, e, a}) (ncb : ¬ Collinear ℝ {0, e, b})
    (h : azim 0 e a0 b < azim 0 e a0 a) :
    azim 0 e a b = azim 0 e a0 b - azim 0 e a0 a + 2 * π := by
  have h1 := azim_nonneg 0 e a b
  rcases azim_add nc0 nca ncb with h' | h' <;> linarith

theorem startAz_eq {u v w0 : Space} (nc0 : ¬ Collinear ℝ {0, v - u, w0 - u}) {X : Set Space}
    {A B : Space} (h : OWedge X u v A B) : startAz u v w0 X = az u v w0 A := by
  have hex : ∃ t : ℝ, ∃ A B, OWedge X u v A B ∧ t = az u v w0 A := ⟨_, A, B, h, rfl⟩
  obtain ⟨A', B', h', ht⟩ := Classical.epsilon_spec hex
  have ht' : startAz u v w0 X = az u v w0 A' := ht
  rw [ht']
  exact az_eq_of_azim_zero nc0 h'.ncA h.ncA (owedge_start h h')

/-- The angle `dihX` of a cell from a wedge of the cell. -/
theorem dihX_of_localWedge {V : Set Space} (hP : Packing V) {u v : Space} (hu : u ∈ V)
    (hv : v ∈ V) (huv : u ≠ v) {X : Set Space} (hX : X ∈ EC V u v) {A B : Space}
    (h : LocalWedge X u v A B) : dihX V X u v = dihV u v A B := by
  obtain ⟨hXm, hn, huX, hvX⟩ := (edge_cell_iff hP hu hv huv X).1 hX
  obtain ⟨ε1, h1, e1⟩ := dihX_vol hP hXm hn hu hv huX hvX huv
  obtain ⟨hD, ε2, h2, heq⟩ := h
  have hε : 0 < min ε1 ε2 := lt_min h1 h2
  have a1 := e1 _ hε (min_le_left _ _)
  have a2 := vol_wedge hD (1 / 2) hε
  have e : X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) (min ε1 ε2) =
      affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) (min ε1 ε2) := by
    ext x
    have hx := Set.ext_iff.1 heq x
    constructor
    · rintro ⟨k1, k2⟩
      exact ⟨(hx.1 ⟨k1, ball_subset_ball (min_le_right _ _) k2⟩).1, k2⟩
    · rintro ⟨k1, k2⟩
      exact ⟨(hx.2 ⟨k1, ball_subset_ball (min_le_right _ _) k2⟩).1, k2⟩
  rw [e, a2] at a1
  have h3 : 0 < min ε1 ε2 ^ 3 := pow_pos hε 3
  exact (mul_right_cancel₀ h3.ne' (by linarith)).symm

theorem dihX_of_owedge {V : Set Space} (hP : Packing V) {u v : Space} (hu : u ∈ V)
    (hv : v ∈ V) (huv : u ≠ v) {X : Set Space} (hX : X ∈ EC V u v) {A B : Space}
    (h : OWedge X u v A B) : dihX V X u v = azim 0 (v - u) (A - u) (B - u) := by
  rw [dihX_of_localWedge hP hu hv huv hX h.1, dihV_origin, azim_dihV h.2]

/-! ### The intervals -/

/-- The interval of a cell. -/
theorem arc_data {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 : Space}
    (h0 : Leaf V [u, v, w0]) {X : Set Space} (hX : X ∈ EC V u v) {A B : Space}
    (h : OWedge X u v A B) :
    startAz u v w0 X = az u v w0 A ∧ dihX V X u v = azim 0 (v - u) (A - u) (B - u) ∧
      0 < dihX V X u v ∧ dihX V X u v < π ∧ startAz u v w0 X + dihX V X u v ≤ 2 * π ∧
      (az u v w0 B = startAz u v w0 X + dihX V X u v ∨
        (startAz u v w0 X + dihX V X u v = 2 * π ∧ az u v w0 B = 0)) := by
  obtain ⟨hu, hv, -, huv, -, -⟩ := leaf_basic hP h0
  have nc0 := leaf_nc hP hS h0
  have e1 := startAz_eq nc0 h (w0 := w0)
  have e2 := dihX_of_owedge hP hu hv huv hX h
  obtain ⟨g0, gπ⟩ := h.angle
  have hwrap : az u v w0 A + azim 0 (v - u) (A - u) (B - u) ≤ 2 * π := by
    rcases (az_nonneg u v w0 A).lt_or_eq with hp | hz
    · have hs := azim_self nc0 (x := 0) (v := v - u)
      have hpos : 0 < azim 0 (v - u) (A - u) (w0 - u) := by
        have := azim_nonneg 0 (v - u) (A - u) (w0 - u)
        rcases azim_add nc0 h.ncA nc0 with h' | h'
        · rw [hs] at h'
          have : az u v w0 A = azim 0 (v - u) (w0 - u) (A - u) := rfl
          linarith
        · rw [hs] at h'
          have : az u v w0 A = azim 0 (v - u) (w0 - u) (A - u) := rfl
          have := az_lt u v w0 A
          linarith
      have hle := leaf_not_inside hP hS h0 hX.1 h hpos
      have hl2 : azim 0 (v - u) (A - u) (w0 - u) = 2 * π - az u v w0 A := by
        have : az u v w0 A = azim 0 (v - u) (w0 - u) (A - u) := rfl
        rcases azim_add nc0 h.ncA nc0 with h' | h'
        · rw [hs] at h'
          have := azim_nonneg 0 (v - u) (A - u) (w0 - u)
          linarith
        · rw [hs] at h'; linarith
      linarith
    · rw [← hz]; linarith [pi_pos]
  refine ⟨e1, e2, by rw [e2]; exact g0, by rw [e2]; exact gπ, by rw [e1, e2]; exact hwrap, ?_⟩
  rw [e1, e2]
  have hB0 := az_nonneg u v w0 B
  rcases azim_add nc0 h.ncA h.ncB with h' | h'
  · left
    exact h'.symm
  · right
    have h'' : az u v w0 A + azim 0 (v - u) (A - u) (B - u) = az u v w0 B + 2 * π := h'
    exact ⟨by linarith, by linarith⟩

theorem arc_bounds {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 : Space}
    (h0 : Leaf V [u, v, w0]) {X : Set Space} (hX : X ∈ EC V u v) :
    0 ≤ startAz u v w0 X ∧ 0 < dihX V X u v ∧ dihX V X u v < π ∧
      startAz u v w0 X + dihX V X u v ≤ 2 * π := by
  obtain ⟨A, B, h, -⟩ := edge_cell_oriented hP hX.1 hX.2
  obtain ⟨e1, -, g1, g2, g3, -⟩ := arc_data hP hS h0 hX h
  exact ⟨by rw [e1]; exact az_nonneg _ _ _ _, g1, g2, g3⟩

/-- If the interval of `X` begins in the interval of `Y`, not at its end, then `X = Y`. -/
theorem arc_unique {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 : Space}
    (h0 : Leaf V [u, v, w0]) {X Y : Set Space} (hX : X ∈ EC V u v) (hY : Y ∈ EC V u v)
    (h1 : startAz u v w0 Y ≤ startAz u v w0 X)
    (h2 : startAz u v w0 X < startAz u v w0 Y + dihX V Y u v) : X = Y := by
  have nc0 := leaf_nc hP hS h0
  obtain ⟨A, B, h, -⟩ := edge_cell_oriented hP hX.1 hX.2
  obtain ⟨A', B', h', -⟩ := edge_cell_oriented hP hY.1 hY.2
  obtain ⟨e1, -, -, -, -, -⟩ := arc_data hP hS h0 hX h
  obtain ⟨e1', e2', -, -, -, -⟩ := arc_data hP hS h0 hY h'
  refine owedge_eq_of_start hP hX.1 hY.1 h h' ?_
  rw [← e2']
  have hs := azim_sub nc0 h'.ncA h.ncA (x := 0) (v := v - u) (by
    have a1 : az u v w0 A' = azim 0 (v - u) (w0 - u) (A' - u) := rfl
    have a2 : az u v w0 A = azim 0 (v - u) (w0 - u) (A - u) := rfl
    rw [← a1, ← a2, ← e1, ← e1']
    exact h1)
  have a1 : az u v w0 A' = azim 0 (v - u) (w0 - u) (A' - u) := rfl
  have a2 : az u v w0 A = azim 0 (v - u) (w0 - u) (A - u) := rfl
  rw [hs, ← a1, ← a2, ← e1, ← e1']
  linarith

/-- The angle of a leaf is not inside the interval of a cell. -/
theorem arc_leaf {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 w : Space}
    (h0 : Leaf V [u, v, w0]) (hw : Leaf V [u, v, w]) {X : Set Space} (hX : X ∈ EC V u v)
    (h1 : startAz u v w0 X < az u v w0 w) :
    startAz u v w0 X + dihX V X u v ≤ az u v w0 w := by
  have nc0 := leaf_nc hP hS h0
  have ncw := leaf_nc hP hS hw
  obtain ⟨A, B, h, -⟩ := edge_cell_oriented hP hX.1 hX.2
  obtain ⟨e1, e2, -, -, -, -⟩ := arc_data hP hS h0 hX h
  have a1 : az u v w0 A = azim 0 (v - u) (w0 - u) (A - u) := rfl
  have a2 : az u v w0 w = azim 0 (v - u) (w0 - u) (w - u) := rfl
  have hs := azim_sub nc0 h.ncA ncw (x := 0) (v := v - u) (by
    rw [← a1, ← a2, ← e1]; exact h1.le)
  rw [← a1, ← a2, ← e1] at hs
  have hle := leaf_not_inside hP hS hw hX.1 h (by rw [hs]; linarith)
  rw [hs, ← e2] at hle
  linarith

/-- The cell at a leaf whose interval begins at the angle of the leaf. -/
theorem arc_leaf_pos {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 w : Space}
    (h0 : Leaf V [u, v, w0]) (hw : Leaf V [u, v, w]) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, w, d] ∧
      ¬ NullSet (mcell k V [u, v, w, d]) ∧ mcell k V [u, v, w, d] ∈ EC V u v ∧
      OWedge (mcell k V [u, v, w, d]) u v w (cellB V k [u, v, w, d]) ∧
      startAz u v w0 (mcell k V [u, v, w, d]) = az u v w0 w := by
  have nc0 := leaf_nc hP hS h0
  obtain ⟨k, d, hk, hb, hn, hY⟩ := leaf_cell_pos hP hS hw
  have hk2 : 2 ≤ k ∧ k ≤ 4 := by rcases hk with rfl | rfl <;> norm_num
  exact ⟨k, d, hk, hb, hn, ⟨⟨k, _, rfl, hb⟩, edge_of_form hP hb hk2.1 hk2.2 hn⟩, hY,
    startAz_eq nc0 hY⟩

/-- The cell at a leaf whose interval ends at the angle of the leaf. -/
theorem arc_leaf_neg {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 w : Space}
    (h0 : Leaf V [u, v, w0]) (hw : Leaf V [u, v, w]) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, w, d] ∧
      ¬ NullSet (mcell k V [u, v, w, d]) ∧ mcell k V [u, v, w, d] ∈ EC V u v ∧
      OWedge (mcell k V [u, v, w, d]) u v (cellB V k [u, v, w, d]) w ∧
      (az u v w0 w = startAz u v w0 (mcell k V [u, v, w, d]) +
          dihX V (mcell k V [u, v, w, d]) u v ∨
        (startAz u v w0 (mcell k V [u, v, w, d]) + dihX V (mcell k V [u, v, w, d]) u v =
          2 * π ∧ az u v w0 w = 0)) := by
  obtain ⟨k, d, hk, hb, hn, hY⟩ := leaf_cell_neg hP hS hw
  have hk2 : 2 ≤ k ∧ k ≤ 4 := by rcases hk with rfl | rfl <;> norm_num
  have hE : mcell k V [u, v, w, d] ∈ EC V u v :=
    ⟨⟨k, _, rfl, hb⟩, edge_of_form hP hb hk2.1 hk2.2 hn⟩
  exact ⟨k, d, hk, hb, hn, hE, hY, (arc_data hP hS h0 hE hY).2.2.2.2.2⟩

set_option maxHeartbeats 800000 in
/-- Different leaves have different angles. -/
theorem az_leaf_inj {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w0 w w' : Space}
    (h0 : Leaf V [u, v, w0]) (hw : Leaf V [u, v, w]) (hw' : Leaf V [u, v, w'])
    (h : az u v w0 w = az u v w0 w') : w = w' := by
  have nc0 := leaf_nc hP hS h0
  obtain ⟨k, d, hk, hb, hn, hE, hY, hs⟩ := arc_leaf_pos hP hS h0 hw
  obtain ⟨k', d', hk', hb', hn', hE', hY', hs'⟩ := arc_leaf_pos hP hS h0 hw'
  obtain ⟨-, g1, -, -⟩ := arc_bounds hP hS h0 hE'
  have heq : mcell k V [u, v, w, d] = mcell k' V [u, v, w', d'] :=
    arc_unique hP hS h0 hE hE' (by rw [hs, hs', h]) (by rw [hs, hs', h]; linarith)
  obtain ⟨-, -, hw'V, -, huw', hvw'⟩ := leaf_basic hP hw'
  have hk2' : 2 ≤ k' ∧ k' ≤ 4 := by rcases hk' with rfl | rfl <;> norm_num
  have hk4 : k ≤ 4 := by rcases hk with rfl | rfl <;> norm_num
  have hw'X : w' ∈ mcell k' V [u, v, w', d'] :=
    take_mem_mcell hP hb' (by omega) hk2'.2 (nonempty_of_not_null hn')
      (by rcases hk' with rfl | rfl <;> simp)
  rw [← heq] at hw'X
  have hmem := (mem_V_mcell hP hb hk4 hw'V hw'X).2
  by_contra hne
  have hd : k = 4 ∧ w' = d := by
    rcases hk with rfl | rfl
    · simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with h1 | h1 | h1
      · exact absurd h1.symm huw'
      · exact absurd h1.symm hvw'
      · exact absurd h1.symm hne
    · simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with h1 | h1 | h1 | h1
      · exact absurd h1.symm huw'
      · exact absurd h1.symm hvw'
      · exact absurd h1.symm hne
      · exact ⟨rfl, h1⟩
  obtain ⟨rfl, rfl⟩ := hd
  have eB : cellB V 4 [u, v, w, w'] = w' := by
    rw [cellB, if_neg (by norm_num), if_neg (by norm_num)]; rfl
  rw [eB] at hY
  obtain ⟨g0, -⟩ := hY.angle
  have := az_eq_of_azim_zero nc0 hY.ncA hY.ncB
  have h2 := azim_lt 0 (v - u) (w - u) (w' - u)
  have a1 : az u v w0 w = azim 0 (v - u) (w0 - u) (w - u) := rfl
  have a2 : az u v w0 w' = azim 0 (v - u) (w0 - u) (w' - u) := rfl
  rcases azim_add nc0 hY.ncA hY.ncB with h' | h' <;> linarith

end Kepler.Sample
