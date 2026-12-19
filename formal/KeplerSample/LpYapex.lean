/-
Sample port, stage 27 of `linear_programming_results`: two triangles with a common edge
(`local/lp_details.hl`: `WLOG_8673686234`, `LEMMA_8673686234`;
`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`, section `Yapex_sup_flat`:
`yapex_sup_flat_fan`).

* `lemma_8673686234`: the inequality `8673686234`, from the inequalities `6170936724`,
  `8673686234 a`, `8673686234 b` and `8673686234 c`;
* `yapex_sup_flat_fan`.

As for `lemma_5691615370`, Flyspeck deforms the simplex with the intermediate value theorem,
and here `delta_y_le_three` is enough.  `yapex_sup_flat_list` is the same statement for the
darts of a list, with definitions (`ye_list`, `y5_list`) that are not ported yet.
-/
import KeplerSample.LpPerimZ

namespace Kepler.Sample
open Set Function Real

/-! ### The inequality `8673686234` -/

/-- `LEMMA_8673686234`, where the second edge is the longest of the four. -/
theorem lemma_8673686234_aux (i1 : Flyspeck.r_6170936724) (ia : Flyspeck.r_8673686234_a)
    (ib : Flyspeck.r_8673686234_b) (ic : Flyspeck.r_8673686234_c) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : Flyspeck.sqrt8 ≤ y1 ∧ y1 ≤ 3) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (b4 : Flyspeck.sqrt8 ≤ y4 ∧ y4 ≤ 4 * Flyspeck.h0)
    (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (m3 : y3 ≤ y2) (m5 : y5 ≤ y2) (m6 : y6 ≤ y2) :
    y2 + y3 + y5 + y6 - 799 / 100 > 11 / 4 * (y1 - Flyspeck.sqrt8) ∨
      Flyspeck.delta_y y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1 := by
  by_cases hδ : Flyspeck.delta_y y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inr (Or.inl hδ)
  by_cases h41 : y4 < y1
  · exact Or.inr (Or.inr h41)
  left
  have hδ' := not_lt.1 hδ
  have h41' := not_lt.1 h41
  have hh : 2 * Flyspeck.h0 = 63 / 25 := by
    unfold Flyspeck.h0
    norm_num
  have h3 : (3 : ℝ) ≤ 4 * Flyspeck.h0 := by
    unfold Flyspeck.h0
    norm_num
  have cv : ∀ y : ℝ, (2 ≤ y ∧ y ≤ 63 / 25) → (2 ≤ y ∧ y ≤ 2 * Flyspeck.h0) :=
    fun y hy => ⟨hy.1, by rw [hh]; exact hy.2⟩
  by_cases ha : y2 ≤ 207 / 100
  · have k := ia y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq] at k
    have k' := k b1 ⟨b2.1, ha⟩ ⟨b3.1, m3.trans ha⟩ b4 ⟨b5.1, m5.trans ha⟩ ⟨b6.1, m6.trans ha⟩
    linarith
  have ha' : 207 / 100 ≤ y2 := (not_le.1 ha).le
  have c2 : 207 / 100 ≤ y2 ∧ y2 ≤ 2 * Flyspeck.h0 := ⟨ha', (cv y2 b2).2⟩
  by_cases hc : y4 ≤ 3
  · have k := ic y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.ineq] at k
    rcases k b1 c2 (cv y3 b3) ⟨b4.1, hc⟩ (cv y5 b5) (cv y6 b6) with q | q | q
    · linarith
    · linarith
    · linarith
  · have k := ib y1 y2 y3 3 y5 y6
    simp only [Flyspeck.ineq] at k
    have s := delta_y_le_three i1 (y1 := y4) (y2 := y2) (y3 := y6) (y4 := y1) (y5 := y5)
      (y6 := y3) (not_le.1 hc).le b2 b6 ⟨b1.1, b1.2.trans h3⟩ b5 b3
    rw [← delta_y_sym14 y1 y2 y3 y4 y5 y6, ← delta_y_sym14 y1 y2 y3 3 y5 y6] at s
    rcases k b1 c2 (cv y3 b3) ⟨le_refl _, le_refl _⟩ (cv y5 b5) (cv y6 b6) with q | q
    · exact q
    · linarith

/-- `LEMMA_8673686234`. -/
theorem lemma_8673686234 (i1 : Flyspeck.r_6170936724) (ia : Flyspeck.r_8673686234_a)
    (ib : Flyspeck.r_8673686234_b) (ic : Flyspeck.r_8673686234_c) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : Flyspeck.sqrt8 ≤ y1 ∧ y1 ≤ 3) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (b4 : Flyspeck.sqrt8 ≤ y4 ∧ y4 ≤ 4 * Flyspeck.h0)
    (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    y2 + y3 + y5 + y6 - 799 / 100 > 11 / 4 * (y1 - Flyspeck.sqrt8) ∨
      Flyspeck.delta_y y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1 := by
  have e3 : Flyspeck.delta_y y1 y3 y2 y4 y6 y5 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have e5 : Flyspeck.delta_y y1 y5 y6 y4 y2 y3 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have e6 : Flyspeck.delta_y y1 y6 y5 y4 y3 y2 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have hmax : (y3 ≤ y2 ∧ y5 ≤ y2 ∧ y6 ≤ y2) ∨ (y2 ≤ y3 ∧ y6 ≤ y3 ∧ y5 ≤ y3) ∨
      (y6 ≤ y5 ∧ y2 ≤ y5 ∧ y3 ≤ y5) ∨ (y5 ≤ y6 ∧ y3 ≤ y6 ∧ y2 ≤ y6) := by
    rcases le_total y2 y3 with h1 | h1 <;> rcases le_total y2 y5 with h2 | h2 <;>
      rcases le_total y2 y6 with h3 | h3 <;> rcases le_total y3 y5 with h4 | h4 <;>
      rcases le_total y3 y6 with h5 | h5 <;> rcases le_total y5 y6 with h6 | h6 <;>
      first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  rcases hmax with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
  · exact lemma_8673686234_aux i1 ia ib ic b1 b2 b3 b4 b5 b6 m1 m2 m3
  · rcases lemma_8673686234_aux i1 ia ib ic b1 b3 b2 b4 b6 b5 m1 m2 m3 with q | q | q
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by rw [← e3]; exact q))
    · exact Or.inr (Or.inr q)
  · rcases lemma_8673686234_aux i1 ia ib ic b1 b5 b6 b4 b2 b3 m1 m2 m3 with q | q | q
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by rw [← e5]; exact q))
    · exact Or.inr (Or.inr q)
  · rcases lemma_8673686234_aux i1 ia ib ic b1 b6 b5 b4 b3 b2 m1 m2 m3 with q | q | q
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by rw [← e6]; exact q))
    · exact Or.inr (Or.inr q)

/-! ### The fan -/

variable {V : Set Space} {E : Set (Set Space)}

/-- `yapex_sup_flat_fan`. -/
theorem yapex_sup_flat_fan (i1 : Flyspeck.r_6170936724) (ia : Flyspeck.r_8673686234_a)
    (ib : Flyspeck.r_8673686234_b) (ic : Flyspeck.r_8673686234_c) (h : lpFan V E)
    {d d2 : Space × Space} (hd : d ∈ dartsOfHyp E V)
    (hd2 : d2 = fInvFan V E ((hypermapOfFan V E).edgeMap (fFan V E d)))
    (h3 : ((hypermapOfFan V E).face d).ncard = 3)
    (h3' : ((hypermapOfFan V E).face d2).ncard = 3)
    (b6 : y6Fan d ≤ 252 / 100) (b5 : y5Fan V E d ≤ 252 / 100)
    (c6 : y6Fan d2 ≤ 252 / 100) (c5 : y5Fan V E d2 ≤ 252 / 100)
    (hdiag : y4Fan V E d ≤ yeFan (d.1, d2.1)) (lo : Flyspeck.sqrt8 ≤ y4Fan V E d)
    (hi : y4Fan V E d ≤ 3) :
    y5Fan V E d + y6Fan d + y5Fan V E d2 + y6Fan d2 - 799 / 100 ≥
      11 / 4 * (y4Fan V E d - Flyspeck.sqrt8) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨hdart, hedge, -, -⟩ := fan_elms h.1
  obtain ⟨c, hwc, hcv, f1, -, -, i1', -, -⟩ := tri_struct h hd h3
  have hcw : (c, w) ∈ dartsOfHyp E V := by
    have h2 := (hypermapOfFan V E).edge_permutes.mem (x := (w, c)) (by rw [hdart]; exact hwc)
    rw [hdart, hedge, ee_dart hwc] at h2
    exact h2
  have ee : (hypermapOfFan V E).edgeMap (fFan V E (v, w)) = (c, w) := by
    rw [f1, hedge, ee_dart hwc]
  rw [ee] at hd2
  obtain ⟨eu, hum, -⟩ := fInvFan_eq h.1 h.2.1 hcw
  obtain ⟨u, hu⟩ : ∃ u, u = azimCycle (EE c E) 0 c w := ⟨_, rfl⟩
  rw [← hu] at eu hum
  rw [eu] at hd2
  subst hd2
  obtain ⟨c', -, -, g1, -, -, j1, -, -⟩ := tri_struct h hum h3'
  have hcc : (c, c') = (c, w) := by rw [← g1, ← eu, fFan_fInv]
  rw [(Prod.mk.inj hcc).2] at j1
  have a4 : y4Fan V E (v, w) = dist w c := by
    unfold y4Fan
    rw [f1]
    rfl
  have a5 : y5Fan V E (v, w) = dist c v := by
    unfold y5Fan
    rw [i1']
    rfl
  have a6 : y6Fan (v, w) = dist v w := rfl
  have a5' : y5Fan V E (u, c) = dist w u := by
    unfold y5Fan
    rw [j1]
    rfl
  have a6' : y6Fan (u, c) = dist u c := rfl
  have ad : yeFan ((v, w).1, (u, c).1) = dist v u := rfl
  rw [a4] at hdiag lo hi
  rw [a5] at b5
  rw [a6] at b6
  rw [a5'] at c5
  rw [a6'] at c6
  rw [ad] at hdiag
  rw [a4, a5, a6, a5', a6']
  have D := delta_y_nonneg4 w c u v
  rw [dist_comm c w, dist_comm u w, dist_comm u v, dist_comm c u] at D
  have ye : ∀ a b : Space, yeFan (a, b) = dist a b := fun _ _ => rfl
  have l1 := ye_lo h (fInvFan_mem h.1 h.2.1 hum)
  rw [j1, ye] at l1
  have l2 := ye_lo h hd
  rw [ye] at l2
  have l3 := ye_lo h hcv
  rw [ye] at l3
  have l4 := ye_lo h hum
  rw [ye] at l4
  have nv := norm_bounds h.2.2.2.1 (dart_V h hd).1
  have nu := norm_bounds h.2.2.2.1 (dart_V h hum).1
  have hvu : dist v u ≤ 4 * Flyspeck.h0 := by
    have := dist_le_norm_add_norm v u
    have nv' : ‖v‖ ≤ 252 / 100 := nv.2
    have nu' : ‖u‖ ≤ 252 / 100 := nu.2
    unfold Flyspeck.h0
    linarith
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have L : dist w u + dist v w + dist c v + dist u c - 799 / 100 >
        11 / 4 * (dist w c - Flyspeck.sqrt8) ∨
      Flyspeck.delta_y (dist w c) (dist w u) (dist v w) (dist v u) (dist c v) (dist u c) < 0 ∨
      dist v u < dist w c :=
    lemma_8673686234 i1 ia ib ic ⟨lo, hi⟩ ⟨l1, c5.trans k⟩ ⟨l2, b6.trans k⟩
      ⟨lo.trans hdiag, hvu⟩ ⟨l3, b5.trans k⟩ ⟨l4, c6.trans k⟩
  rcases L with q | q | q
  · linarith
  · linarith
  · linarith

end Kepler.Sample
