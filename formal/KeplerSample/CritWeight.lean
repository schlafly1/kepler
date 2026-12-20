/-
The first half of the main statement, stage 39: the critical weight of the cells at an edge
(for `OXLZLEZ`; Flyspeck `MCELL2_CRITICAL_WEIGHT1`, `MCELL3_EDGE_EXPLICIT`,
`MCELL3_CRITICAL_WEIGHT`, `MCELL4_EDGE_EXPLICIT`, `critical_weight_wtcount6_y` in
`packing/OXLZLEZ3.hl`, with other proofs).

* `VX_form`: the points of `V` in a cell `mcell k V ul` are the first `k` points of `ul`.
* `critY`, `wt3`, `wt6`: Flyspeck `critical_edge_y`, `wtcount3_y`, `wtcount6_y`.
* `two_cell_weight`, `three_cell_weight`, `four_cell_weight`: the critical weight of a
  2-cell at a critical edge is `1`; of a 3-cell, `1 / wt3` of its three distances; of a
  4-cell, `1 / wt6` of its six distances.
-/
import KeplerSample.EdgeQy

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `critical_edge_y`. -/
def critY (y : ℝ) : Prop := 2 * Flyspeck.hminus ≤ y ∧ y ≤ 2 * Flyspeck.hplus

open Classical in
/-- `wtcount3_y`. -/
noncomputable def wt3 (a b c : ℝ) : ℕ :=
  (if critY a then 1 else 0) + (if critY b then 1 else 0) + (if critY c then 1 else 0)

/-- `wtcount6_y`. -/
noncomputable def wt6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℕ := wt3 y1 y2 y3 + wt3 y4 y5 y6

/-- The points of `V` in a cell. -/
theorem VX_form {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ 4) (hn : ¬ NullSet (mcell k V ul)) :
    VX V (mcell k V ul) = {x | x ∈ ul.take k} := by
  rw [VX_eq hP ⟨k, ul, rfl, hb⟩ hn]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact (mem_V_mcell hP hb hk h1 h2).2
  · intro hx
    exact ⟨hb.subset (List.mem_of_mem_take hx),
      take_mem_mcell hP hb hk1 hk (nonempty_of_not_null hn) hx⟩

theorem radV_pair (a b : Space) : radV {a, b} = dist a b / 2 := by
  rw [← hl_pair_set, hl_pair]

theorem critEdge_iff {V X e : Set Space} :
    e ∈ criticalEdgeX V X ↔
      e ∈ edgeX V X ∧ Flyspeck.hminus ≤ radV e ∧ radV e ≤ Flyspeck.hplus := by
  constructor
  · rintro ⟨a, b, rfl, he, h1, h2⟩
    rw [hl_pair_set] at h1 h2
    exact ⟨he, h1, h2⟩
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, h1, h2⟩
    rw [← hl_pair_set] at h1 h2
    exact ⟨a, b, rfl, ⟨a, b, ha, hb, hab, rfl⟩, h1, h2⟩

theorem crit_half (d : ℝ) :
    (Flyspeck.hminus ≤ d / 2 ∧ d / 2 ≤ Flyspeck.hplus) ↔ critY d := by
  unfold critY
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem edgeX_of_two {V X : Set Space} {u v : Space} (h : VX V X = {u, v}) (huv : u ≠ v) :
    edgeX V X = {{u, v}} := by
  ext e
  simp only [edgeX, mem_setOf_eq, h, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨a, b, (rfl | rfl), (rfl | rfl), hab, rfl⟩
    all_goals first
      | exact absurd rfl hab
      | rfl
      | exact Set.pair_comm _ _
  · rintro rfl
    exact ⟨u, v, Or.inl rfl, Or.inr rfl, huv, rfl⟩

theorem edgeX_of_three {V X : Set Space} {u v w : Space} (h : VX V X = {u, v, w})
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    edgeX V X = {{u, v}, {u, w}, {v, w}} := by
  ext e
  simp only [edgeX, mem_setOf_eq, h, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨a, b, (rfl | rfl | rfl), (rfl | rfl | rfl), hab, rfl⟩
    all_goals first
      | exact absurd rfl hab
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inl (Set.pair_comm _ _)
      | exact Or.inr (Or.inl (Set.pair_comm _ _))
      | exact Or.inr (Or.inr (Set.pair_comm _ _))
  · rintro (rfl | rfl | rfl)
    · exact ⟨u, v, Or.inl rfl, Or.inr (Or.inl rfl), huv, rfl⟩
    · exact ⟨u, w, Or.inl rfl, Or.inr (Or.inr rfl), huw, rfl⟩
    · exact ⟨v, w, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hvw, rfl⟩

/-- The critical weight of a 2-cell at a critical edge. -/
theorem two_cell_weight {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) (hn : ¬ NullSet (mcell 2 V [u, v, c, d]))
    (hlo : Flyspeck.hminus ≤ hl [u, v]) (hhi : hl [u, v] ≤ Flyspeck.hplus) :
    criticalWeight V (mcell 2 V [u, v, c, d]) = 1 := by
  have huv : u ≠ v := by
    have := (mem_edgeX_iff.1 (edge_of_form hP hb le_rfl (by norm_num) hn)).2.2
    exact this
  have hVX : VX V (mcell 2 V [u, v, c, d]) = {u, v} := by
    rw [VX_form hP hb (by norm_num) (by norm_num) hn]
    ext x
    simp
  have hE := edgeX_of_two hVX huv
  have hc : criticalEdgeX V (mcell 2 V [u, v, c, d]) = {{u, v}} := by
    ext e
    rw [critEdge_iff, hE]
    simp only [mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      rw [← hl_pair_set]
      exact ⟨rfl, hlo, hhi⟩
  unfold criticalWeight
  rw [hc, Set.ncard_singleton]
  norm_num

/-- The critical weight of a 3-cell. -/
theorem three_cell_weight {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hn : ¬ NullSet (mcell 3 V [u, v, w, d])) :
    criticalWeight V (mcell 3 V [u, v, w, d]) =
      1 / (wt3 (dist u v) (dist u w) (dist v w) : ℝ) := by
  classical
  obtain ⟨-, -, -, -, huw, hvu, hwv⟩ := gammaX_three_cell hP hb hn
  have huv : u ≠ v := hvu.symm
  have hvw : v ≠ w := hwv.symm
  have hVX : VX V (mcell 3 V [u, v, w, d]) = {u, v, w} := by
    rw [VX_form hP hb (by norm_num) (by norm_num) hn]
    ext x
    simp
  have hE := edgeX_of_three hVX huv huw hvw
  have hc : criticalEdgeX V (mcell 3 V [u, v, w, d]) =
      ↑(({{u, v}, {u, w}, {v, w}} : Finset (Set Space)).filter
        (fun e => Flyspeck.hminus ≤ radV e ∧ radV e ≤ Flyspeck.hplus)) := by
    ext e
    rw [critEdge_iff, hE]
    simp only [Finset.coe_filter, Finset.mem_insert, Finset.mem_singleton, mem_setOf_eq,
      mem_insert_iff, mem_singleton_iff]
  have n1 : ({u, v} : Set Space) ∉ ({{u, w}, {v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hvw, huv.symm, huw.symm, hvw.symm]
  have n2 : ({u, w} : Set Space) ∉ ({{v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hvw, huv.symm, huw.symm, hvw.symm]
  unfold criticalWeight
  rw [hc, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert n1, Finset.sum_insert n2,
    Finset.sum_singleton]
  congr 2
  unfold wt3
  simp only [radV_pair, crit_half]
  split_ifs <;> rfl

theorem edgeX_of_four {V X : Set Space} {u v w d : Space} (h : VX V X = {u, v, w, d})
    (huv : u ≠ v) (huw : u ≠ w) (hud : u ≠ d) (hvw : v ≠ w) (hvd : v ≠ d) (hwd : w ≠ d) :
    edgeX V X = {{u, v}, {u, w}, {u, d}, {w, d}, {v, d}, {v, w}} := by
  ext e
  simp only [edgeX, mem_setOf_eq, h, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨a, b, (rfl | rfl | rfl | rfl), (rfl | rfl | rfl | rfl), hab, rfl⟩
    all_goals first
      | exact absurd rfl hab
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      | exact Or.inl (Set.pair_comm _ _)
      | exact Or.inr (Or.inl (Set.pair_comm _ _))
      | exact Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm _ _))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.pair_comm _ _)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨u, v, by simp, by simp, huv, rfl⟩
    · exact ⟨u, w, by simp, by simp, huw, rfl⟩
    · exact ⟨u, d, by simp, by simp, hud, rfl⟩
    · exact ⟨w, d, by simp, by simp, hwd, rfl⟩
    · exact ⟨v, d, by simp, by simp, hvd, rfl⟩
    · exact ⟨v, w, by simp, by simp, hvw, rfl⟩

set_option maxHeartbeats 1600000 in
/-- The critical weight of a 4-cell. -/
theorem four_cell_weight {V : Set Space} (hP : Packing V) {u v w d : Space}
    (hb : BarV V 3 [u, v, w, d]) (hn : ¬ NullSet (mcell 4 V [u, v, w, d])) :
    criticalWeight V (mcell 4 V [u, v, w, d]) =
      1 / (wt6 (dist u v) (dist u w) (dist u d) (dist w d) (dist v d) (dist v w) : ℝ) := by
  classical
  have hh : hl [u, v, w, d] < √2 := by
    rcases cell_cases (by norm_num) le_rfl (nonempty_of_not_null hn) with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · exact h
  have hnd := hb.nodup hP hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨huv, huw, hud⟩, ⟨hvw, hvd⟩, hwd⟩ := hnd
  have hVX : VX V (mcell 4 V [u, v, w, d]) = {u, v, w, d} := by
    rw [VX_form hP hb (by norm_num) (by norm_num) hn]
    ext x
    simp
  have hE := edgeX_of_four hVX huv huw hud hvw hvd hwd
  have hc : criticalEdgeX V (mcell 4 V [u, v, w, d]) =
      ↑(({{u, v}, {u, w}, {u, d}, {w, d}, {v, d}, {v, w}} : Finset (Set Space)).filter
        (fun e => Flyspeck.hminus ≤ radV e ∧ radV e ≤ Flyspeck.hplus)) := by
    ext e
    rw [critEdge_iff, hE]
    simp only [Finset.coe_filter, Finset.mem_insert, Finset.mem_singleton, mem_setOf_eq,
      mem_insert_iff, mem_singleton_iff]
  have n1 : ({u, v} : Set Space) ∉
      ({{u, w}, {u, d}, {w, d}, {v, d}, {v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hud, hvw, hvd, hwd, Ne.symm huv, Ne.symm huw,
      Ne.symm hud, Ne.symm hvw, Ne.symm hvd, Ne.symm hwd]
  have n2 : ({u, w} : Set Space) ∉ ({{u, d}, {w, d}, {v, d}, {v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hud, hvw, hvd, hwd, Ne.symm huv, Ne.symm huw,
      Ne.symm hud, Ne.symm hvw, Ne.symm hvd, Ne.symm hwd]
  have n3 : ({u, d} : Set Space) ∉ ({{w, d}, {v, d}, {v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hud, hvw, hvd, hwd, Ne.symm huv, Ne.symm huw,
      Ne.symm hud, Ne.symm hvw, Ne.symm hvd, Ne.symm hwd]
  have n4 : ({w, d} : Set Space) ∉ ({{v, d}, {v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hud, hvw, hvd, hwd, Ne.symm huv, Ne.symm huw,
      Ne.symm hud, Ne.symm hvw, Ne.symm hvd, Ne.symm hwd]
  have n5 : ({v, d} : Set Space) ∉ ({{v, w}} : Finset (Set Space)) := by
    simp [Set.pair_eq_pair_iff, huv, huw, hud, hvw, hvd, hwd, Ne.symm huv, Ne.symm huw,
      Ne.symm hud, Ne.symm hvw, Ne.symm hvd, Ne.symm hwd]
  unfold criticalWeight
  rw [hc, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert n1, Finset.sum_insert n2,
    Finset.sum_insert n3, Finset.sum_insert n4, Finset.sum_insert n5, Finset.sum_singleton]
  congr 2
  unfold wt6 wt3
  simp only [radV_pair, crit_half]
  split_ifs <;> rfl

end Kepler.Sample
