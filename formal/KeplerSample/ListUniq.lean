/-
Sample port, stage 2 of `restricted_hypermaps_are_planegraphs_v4`: two lemmas of
`tame/tame_list.hl` that the last step of `tame/reduction1.hl` cites.

* `simple_hypermap_uniq`: the hypermap of a good list is simple exactly when no face has a
  repeated entry;
* `nextEl_map`: `next_el` commutes with a map that is injective on the list;
* `isoList_finalList_eq` (`iso_list_final_list_eq`).

Not Flyspeck's proofs.
-/
import KeplerSample.IsoListLemmas

namespace Kepler.Sample
open Set Function

section
variable {L L' : List (List ℕ)} {N N' : List (List (ℕ × ℕ))}

theorem map_fst_listPairs (l : List ℕ) : (listPairs l).map Prod.fst = l := by
  unfold listPairs
  exact List.map_fst_zip (by simp)

/-- `simple_hypermap_uniq`. -/
theorem simple_hypermap_uniq (hg : GoodList L) (hn : GoodListNodes L) :
    (hypermapOfList L).Simple ↔ ∀ l ∈ L, l.Nodup := by
  have hD := (good_elms hg).1
  constructor
  · intro hs l hl
    have hne := hg.2.1 l hl
    rw [← map_fst_listPairs l]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (pairs_nodup hg hl)
    obtain ⟨i, rfl⟩ := (mem_listPairs hne).1 hx
    obtain ⟨j, rfl⟩ := (mem_listPairs hne).1 hy
    have hxd : pr l i ∈ dartsOfList L := pr_mem hg hl i
    have h1 := hs (pr l i) (by rw [hD]; exact hxd)
    have h2 : pr l j ∈ (hypermapOfList L).node (pr l i) ∩ (hypermapOfList L).face (pr l i) := by
      rw [list_node_eq hg hn hxd, face_orbit hg hl]
      exact ⟨⟨pr_mem hg hl j, hxy.symm⟩, (mem_listPairs hne).2 ⟨j, rfl⟩⟩
    rw [h1] at h2
    exact h2.symm
  · intro hu x hx
    rw [hD] at hx
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
    have hne := hg.2.1 l hl
    rw [list_node_eq hg hn hx, face_orbit hg hl]
    ext d
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      obtain ⟨i, rfl⟩ := (mem_listPairs hne).1 h2
      exact pr_eq_of_cyc hne (hu l hl) h1
    · rintro rfl
      exact ⟨⟨hx, rfl⟩, (mem_listPairs hne).2 ⟨j, rfl⟩⟩

end

section nextEl
variable {γ δ : Type*}

/-- The value of `next_el` at an entry of a list without repetition. -/
theorem nextEl_spec {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) :
    ∃ (i : ℕ) (hi : i < s.length), s[i] = x ∧
      nextEl s x = s[(i + 1) % s.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, rfl, ?_⟩
  exact nextEl_of hs hi (List.getElem?_eq_getElem hi)
    (List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)))

theorem nextEl_mem {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) : nextEl s x ∈ s := by
  obtain ⟨i, hi, -, e⟩ := nextEl_spec hs hx
  rw [e]
  exact List.getElem_mem _

/-- `next_el` commutes with a map that is injective on the list. -/
theorem nextEl_map {s : List γ} (hs : s.Nodup) {f : γ → δ}
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) {x : γ} (hx : x ∈ s) :
    nextEl (s.map f) (f x) = f (nextEl s x) := by
  obtain ⟨i, hi, rfl, e⟩ := nextEl_spec hs hx
  rw [e]
  refine nextEl_of (hs.map_on hf) (by rw [List.length_map]; exact hi) ?_ ?_
  · rw [List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · rw [List.length_map, List.getElem?_map,
      List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
    rfl

end nextEl

section
variable {L L' : List (List ℕ)} {N N' : List (List (ℕ × ℕ))}

/-- `iso_list_final_list_eq`. -/
theorem isoList_finalList_eq {r r' : List (ℕ × ℕ)} (h : IsoList L (r :: N) L' (r' :: N'))
    (hr : r ∈ N) (hg : GoodList L) (hnorm : NormalList L N) :
    FinalList L' r' ↔ FinalList L r := by
  have hg' := isoList_goodList h hg
  obtain ⟨φ, hφ, rfl, e⟩ := h
  obtain ⟨hb, hc⟩ := isoList_maps hφ hg hg'
  have hD := (good_elms hg).1
  have hD' := (good_elms hg').1
  rw [List.map_cons] at e
  obtain rfl := (List.cons.inj e).1
  have hrd : ∀ d ∈ r, d ∈ dartsOfList L := fun d hd => (hnorm.2.2.2.1 r hr d hd).1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hr
  have hinj : ∀ a ∈ r, ∀ b ∈ r, Prod.map φ φ a = Prod.map φ φ b → a = b := fun a ha b hb' hab =>
    hb.injOn (by rw [hD]; exact hrd a ha) (by rw [hD]; exact hrd b hb') hab
  have key : ∀ d ∈ r, (fList (L.map (List.map φ)) (Prod.map φ φ d) =
      nextEl (r.map (Prod.map φ φ)) (Prod.map φ φ d) ↔ fList L d = nextEl r d) := by
    intro d hd
    have hdd := hrd d hd
    have hfd : fList L d ∈ dartsOfList L := by
      have := (hypermapOfList L).face_permutes.mem (by rw [hD]; exact hdd)
      rwa [(good_elms hg).2.2.2, res_mem hdd, hD] at this
    have e1 : fList (L.map (List.map φ)) (Prod.map φ φ d) = Prod.map φ φ (fList L d) := by
      have := (hc d (by rw [hD]; exact hdd)).2.2
      rwa [(good_elms hg).2.2.2, (good_elms hg').2.2.2, res_mem hdd,
        res_mem (by rw [← hD']; exact hb.mapsTo (by rw [hD]; exact hdd))] at this
    rw [e1, nextEl_map hrn hinj hd]
    constructor
    · intro h
      exact hb.injOn (by rw [hD]; exact hfd) (by rw [hD]; exact hrd _ (nextEl_mem hrn hd)) h
    · intro h
      rw [h]
  constructor
  · intro hf d hd
    exact (key d hd).1 (hf _ (List.mem_map_of_mem hd))
  · intro hf d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact (key d hd).2 (hf d hd)

end

end Kepler.Sample
