/-
Sample port, stage 31 of `restricted_hypermaps_are_planegraphs_v4`: the node map of a good list
(`tame/AQ1.hl`: `all_uniq_node1`, `EQ_LIST_NODE_HY`, `uniq_flatten_map_upt_betwn`).

The loop that one step of the transformation adds to the family goes through the darts
`n_list L ^ i` of the new darts `d`, for `1 ≤ i < sizel (filter (\t. t = FST d) (flatten L))`.
The node map goes around the darts at a vertex, and the number of these darts is the number of
times that the vertex is in the lists of `L`.

* `nList_pr`, `fe_nList` (`f (e (n d)) = d`), `nList_fList` (`n (f d) = e d`), `nList_inj`;
* `nodeMap_iter`, `node_mem_iff`: the darts at the vertex of `d` are the `n_list L ^ k` of `d`;
* `fst_count`, `node_period`: the period of `d` under the node map;
* `nList_count`, `nList_count_inj`, `nd_nodup`, `nList_last`.
-/
import KeplerSample.NewLoopForm
import KeplerSample.OrbitList

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

theorem nList_pr (hg : GoodList L) {l : List ℕ} (hl : l ∈ L) (j : ℤ) :
    nList L (pr l j) = eList (pr l (j - 1)) := by
  show eList (gList L (pr l j)) = _
  rw [gList_pr hg hl]

/-- `f (e (n d)) = d`. -/
theorem fe_nList (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    fList L (eList (nList L d)) = d := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  rw [nList_pr hg hl, eList_eList, fList_pr hg hl, sub_add_cancel]

/-- `n (f d) = e d`. -/
theorem nList_fList (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    nList L (fList L d) = eList d := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  rw [fList_pr hg hl, nList_pr hg hl, add_sub_cancel_right]

theorem nList_inj (hg : GoodList L) {d d' : ℕ × ℕ} (hd : d ∈ dartsOfList L)
    (hd' : d' ∈ dartsOfList L) (h : nList L d = nList L d') : d = d' := by
  rw [← fe_nList hg hd, ← fe_nList hg hd', h]

theorem nodeMap_iter (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) (k : ℕ) :
    (hypermapOfList L).nodeMap^[k] d = (nList L)^[k] d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, (good_elms hg).2.2.1,
      res_mem (nList_iter hg hd k).1]

/-- The darts at the vertex of `d` are the `n_list L ^ k` of `d`. -/
theorem node_mem_iff (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) (y : ℕ × ℕ) :
    (∃ k, (nList L)^[k] d = y) ↔ y ∈ dartsOfList L ∧ y.1 = d.1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact nList_iter hg hd k
  · intro h
    have hy : y ∈ (hypermapOfList L).node d := by
      rw [list_node_eq hg hn hd]
      exact h
    obtain ⟨k, -, rfl⟩ := hy
    exact ⟨k, (nodeMap_iter hg hd k).symm⟩

theorem nList_periodic (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    d ∈ periodicPts (nList L) := by
  obtain ⟨K, hK, hper⟩ := exists_period_inj (σ := nList L) (S := dartsOfList L)
    (listOfDarts L) (fun x hx => hx) (fun x hx => (nList_facts hg hx).1)
    (fun x hx y hy h => nList_inj hg hx hy h) hd
  exact mk_mem_periodicPts hK hper

theorem fst_count_aux (v : ℕ) : ∀ D : List (ℕ × ℕ),
    (D.filter fun y => decide (y.1 = v)).length = (D.map Prod.fst).count v := by
  intro D
  induction D with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a.1 = v
    · simp [h, ih]
    · simp [h, ih]

/-- The number of darts at a vertex is the number of times that the vertex is in the lists. -/
theorem fst_count (L : List (List ℕ)) (v : ℕ) :
    ((listOfDarts L).filter fun y => decide (y.1 = v)).length = L.flatten.count v := by
  rw [fst_count_aux]
  have e : (listOfDarts L).map Prod.fst = L.flatten := by
    unfold listOfDarts
    rw [List.map_flatten, List.map_map]
    have : (List.map Prod.fst ∘ listPairs) = (id : List ℕ → List ℕ) :=
      funext map_fst_listPairs
    rw [this, List.map_id]
  rw [e]

/-- The period of a dart under the node map. -/
theorem node_period (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) : minimalPeriod (nList L) d = L.flatten.count d.1 := by
  obtain ⟨hnd, -, -, -, hmem⟩ := orbList_facts (nList_periodic hg hd)
  have hfn : ((listOfDarts L).filter fun y => decide (y.1 = d.1)).Nodup := hg.1.filter _
  have hperm : (orbList (nList L) d).Perm
      ((listOfDarts L).filter fun y => decide (y.1 = d.1)) := by
    refine (List.perm_ext_iff_of_nodup hnd hfn).2 fun y => ?_
    rw [hmem, node_mem_iff hg hn hd, List.mem_filter, decide_eq_true_eq]
    rfl
  have hlen : (orbList (nList L) d).length = minimalPeriod (nList L) d := by simp [orbList]
  rw [← hlen, hperm.length_eq, fst_count]

theorem nList_count (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) : (nList L)^[L.flatten.count d.1] d = d := by
  rw [← node_period hg hn hd]
  exact iterate_minimalPeriod

theorem count_pos (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) : 0 < L.flatten.count d.1 := by
  rw [← node_period hg hn hd]
  exact minimalPeriod_pos_of_mem_periodicPts (nList_periodic hg hd)

theorem nList_count_inj (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) {i j : ℕ} (hi : i < L.flatten.count d.1)
    (hj : j < L.flatten.count d.1) (h : (nList L)^[i] d = (nList L)^[j] d) : i = j := by
  rw [← node_period hg hn hd] at hi hj
  exact iterate_injOn_Iio_minimalPeriod (mem_Iio.2 hi) (mem_Iio.2 hj) h

/-- The darts at the node of `d` other than `d`. -/
theorem nd_nodup (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) :
    ((Tame.upt 1 (L.flatten.count d.1)).map fun i => (nList L)^[i] d).Nodup ∧
      d ∉ (Tame.upt 1 (L.flatten.count d.1)).map fun i => (nList L)^[i] d := by
  have hpos := count_pos hg hn hd
  have hmem : ∀ i ∈ Tame.upt 1 (L.flatten.count d.1), 1 ≤ i ∧ i < L.flatten.count d.1 := by
    intro i hi
    have := List.mem_range'_1.1 hi
    omega
  constructor
  · refine List.Nodup.map_on (fun a ha b hb h => ?_) (List.nodup_range' (step := 1))
    exact nList_count_inj hg hn hd (hmem a ha).2 (hmem b hb).2 h
  · intro h
    obtain ⟨i, hi, e⟩ := List.mem_map.1 h
    have := nList_count_inj hg hn hd (i := i) (j := 0) (hmem i hi).2 hpos e
    have := (hmem i hi).1
    omega

/-- The last dart at the node of `d` before `d`. -/
theorem nList_last (hg : GoodList L) (hn : GoodListNodes L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) :
    (nList L)^[L.flatten.count d.1 - 1] d = fList L (eList d) := by
  have hpos := count_pos hg hn hd
  have h := fe_nList hg (nList_iter hg hd (L.flatten.count d.1 - 1)).1
  rw [← iterate_succ_apply' (nList L), show (L.flatten.count d.1 - 1).succ = L.flatten.count d.1
    by omega, nList_count hg hn hd] at h
  exact h.symm

end

end Kepler.Sample
