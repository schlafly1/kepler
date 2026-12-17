/-
Sample port, stage 1 of `restricted_hypermaps_are_planegraphs_v4`: the lemmas of
`tame/tame_list.hl` on `iso_list` that the last step of `tame/reduction1.hl` cites.

* `isoList_symm_nil` (`iso_list_sym_nil`);
* `isoList_goodList` (`iso_list_good_list`, `PEUTLZH`);
* `isoList_iso` (`GNBEVVU`);
* `isoList_restricted` (`iso_list_restricted`);
* `isoList_goodListNodes` (`iso_list_good_list_nodes`, `OISRWOF`).

Not Flyspeck's proofs.  The map `Prod.map φ φ` takes the dart `pr l j` of the face `l` to the
dart `pr (l.map φ) j` of the face `l.map φ`; so it commutes with the three maps, and the node of
the image is the image of the node.
-/
import KeplerSample.PlaneDefs
import KeplerSample.ListTame

namespace Kepler.Sample
open Set Function

section
variable {L L' : List (List ℕ)} {N N' : List (List (ℕ × ℕ))}

/-- `iso_list_sym_nil`. -/
theorem isoList_symm_nil (h : IsoList L N L' N') : IsoList L' [] L [] := by
  classical
  obtain ⟨φ, hφ, e, -⟩ := h
  refine ⟨Function.invFunOn φ (elementsOfList L), ?_, ?_, rfl⟩
  · intro a ha b hb hab
    obtain ⟨l, hl, hal⟩ := mem_elements.1 ha
    obtain ⟨m, hm, hbm⟩ := mem_elements.1 hb
    rw [e] at hl hm
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.1 hm
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 hal
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hbm
    have ea := hφ.leftInvOn_invFunOn (mem_elements.2 ⟨l0, hl0, ha0⟩)
    have eb := hφ.leftInvOn_invFunOn (mem_elements.2 ⟨m0, hm0, hb0⟩)
    rw [ea, eb] at hab
    rw [hab]
  · rw [e, List.map_map]
    symm
    calc L.map (List.map (Function.invFunOn φ (elementsOfList L)) ∘ List.map φ)
        = L.map id := by
          refine List.map_congr_left fun l hl => ?_
          show (l.map φ).map _ = l
          rw [List.map_map]
          conv_rhs => rw [← List.map_id l]
          refine List.map_congr_left fun a ha => ?_
          exact hφ.leftInvOn_invFunOn (mem_elements.2 ⟨l, hl, ha⟩)
      _ = L := List.map_id _

theorem listPairs_map (φ : ℕ → ℕ) (l : List ℕ) :
    listPairs (l.map φ) = (listPairs l).map (Prod.map φ φ) := by
  unfold listPairs
  rw [← List.map_rotate, List.zip_map]

theorem listOfDarts_map (φ : ℕ → ℕ) (L : List (List ℕ)) :
    listOfDarts (L.map (List.map φ)) = (listOfDarts L).map (Prod.map φ φ) := by
  unfold listOfDarts
  rw [List.map_flatten, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  exact listPairs_map φ l

theorem injOnList_of_injOn {φ : ℕ → ℕ} (hφ : InjOn φ (elementsOfList L)) :
    Tame.InjOnList φ L.flatten := by
  intro u hu v hv h
  obtain ⟨l, hl, hul⟩ := List.mem_flatten.1 hu
  obtain ⟨m, hm, hvm⟩ := List.mem_flatten.1 hv
  exact hφ (mem_elements.2 ⟨l, hl, hul⟩) (mem_elements.2 ⟨m, hm, hvm⟩) h

theorem dartsOfList_map (φ : ℕ → ℕ) (L : List (List ℕ)) :
    dartsOfList (L.map (List.map φ)) = Prod.map φ φ '' dartsOfList L := by
  ext d
  simp only [dartsOfList, listOfDarts_map, mem_ofPred_eq, List.mem_map, mem_image]

/-- `iso_list_good_list`. -/
theorem isoList_goodList (h : IsoList L N L' N') (hg : GoodList L) : GoodList L' := by
  obtain ⟨φ, hφ, rfl, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [listOfDarts_map]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hg.1
    exact phi_injOn hg (injOnList_of_injOn hφ) hx hy hxy
  · intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    simpa using hg.2.1 l0 hl0
  · intro d hd
    rw [listOfDarts_map] at hd ⊢
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    exact List.mem_map.2 ⟨(d0.2, d0.1), hg.2.2 d0 hd0, rfl⟩

theorem map_pr (φ : ℕ → ℕ) {l : List ℕ} (hl : l ≠ []) (j : ℤ) :
    Prod.map φ φ (pr l j) = pr (l.map φ) j := by
  unfold pr
  rw [cyc_map φ hl, cyc_map φ hl]
  rfl

/-- The map `Prod.map φ φ` of the darts is a bijection that commutes with the three maps. -/
theorem isoList_maps {φ : ℕ → ℕ} (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L)
    (hg' : GoodList (L.map (List.map φ))) :
    BijOn (Prod.map φ φ) (hypermapOfList L).dart (hypermapOfList (L.map (List.map φ))).dart ∧
      ∀ x ∈ (hypermapOfList L).dart,
        (hypermapOfList (L.map (List.map φ))).edgeMap (Prod.map φ φ x) =
            Prod.map φ φ ((hypermapOfList L).edgeMap x) ∧
          (hypermapOfList (L.map (List.map φ))).nodeMap (Prod.map φ φ x) =
            Prod.map φ φ ((hypermapOfList L).nodeMap x) ∧
          (hypermapOfList (L.map (List.map φ))).faceMap (Prod.map φ φ x) =
            Prod.map φ φ ((hypermapOfList L).faceMap x) := by
  have dx := (good_elms hg).1
  have dy := (good_elms hg').1
  rw [dx, dy, dartsOfList_map]
  refine ⟨⟨fun d hd => mem_image_of_mem _ hd, phi_injOn hg (injOnList_of_injOn hφ),
    fun d hd => hd⟩, ?_⟩
  intro d hd
  have hd' : Prod.map φ φ d ∈ dartsOfList (L.map (List.map φ)) := by
    rw [dartsOfList_map]
    exact mem_image_of_mem _ hd
  refine ⟨?_, ?_, ?_⟩
  · rw [edge_dart hg hd, edge_dart hg' hd']
    rfl
  · obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
    have hl' : l.map φ ∈ L.map (List.map φ) := List.mem_map_of_mem hl
    rw [map_pr φ (hg.2.1 l hl), node_pr hg hl, node_pr hg' hl', ← map_pr φ (hg.2.1 l hl)]
    rfl
  · obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
    have hl' : l.map φ ∈ L.map (List.map φ) := List.mem_map_of_mem hl
    rw [map_pr φ (hg.2.1 l hl), face_pr hg hl, face_pr hg' hl', map_pr φ (hg.2.1 l hl)]

/-- `GNBEVVU`. -/
theorem isoList_iso (hg : GoodList L) (h : IsoList L N L' N') :
    (hypermapOfList L).Iso (hypermapOfList L') := by
  have hg' := isoList_goodList h hg
  obtain ⟨φ, hφ, rfl, -⟩ := h
  obtain ⟨hb, hc⟩ := isoList_maps hφ hg hg'
  exact ⟨_, hb, hc⟩

/-- `iso_list_restricted`. -/
theorem isoList_restricted (hg' : GoodList L') (h : IsoList L' N' L N)
    (hr : (hypermapOfList L).IsRestricted) : (hypermapOfList L').IsRestricted := by
  have h2 := isoList_symm_nil h
  exact Hypermap.iso_restricted hr (isoList_iso (isoList_goodList h hg') h2)

theorem mem_nodesOfList {s : Set (ℕ × ℕ)} :
    s ∈ nodesOfList L ↔ ∃ x ∈ elementsOfList L, s = {d | d ∈ dartsOfList L ∧ d.1 = x} := by
  simp only [nodesOfList, listOfNodes, List.mem_map, exists_exists_and_eq_and, elementsOfList,
    mem_ofPred_eq, dartsOfList, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- `iso_list_good_list_nodes`. -/
theorem isoList_goodListNodes (h : IsoList L N L' N') (hg : GoodList L)
    (hn : GoodListNodes L) : GoodListNodes L' := by
  have hg' := isoList_goodList h hg
  obtain ⟨φ, hφ, rfl, -⟩ := h
  obtain ⟨hb, hc⟩ := isoList_maps hφ hg hg'
  have key := setOfOrbits_image (hypermapOfList L).node_permutes (fun x hx => (hc x hx).2.1) hb
  unfold GoodListNodes
  show setOfOrbits _ _ = _
  rw [key]
  have hn' : setOfOrbits (hypermapOfList L).dart (hypermapOfList L).nodeMap =
      {s | s ∈ nodesOfList L} := hn
  rw [hn']
  ext s
  simp only [mem_image, mem_ofPred_eq, mem_nodesOfList]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨l, hl, hxl⟩ := mem_elements.1 hx
    refine ⟨φ x, mem_elements.2 ⟨l.map φ, List.mem_map_of_mem hl, List.mem_map_of_mem hxl⟩, ?_⟩
    rw [dartsOfList_map]
    ext d
    constructor
    · rintro ⟨d0, ⟨hd0, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hd0, rfl⟩
    · rintro ⟨⟨d0, hd0, rfl⟩, he⟩
      refine ⟨d0, ⟨hd0, ?_⟩, rfl⟩
      obtain ⟨m, hm, j, rfl⟩ := (mem_darts hg).1 hd0
      exact hφ (mem_elements.2 ⟨m, hm, cyc_mem (hg.2.1 m hm) j⟩) hx he
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨l', hl', hxl'⟩ := mem_elements.1 hx'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨x, hxl, rfl⟩ := List.mem_map.1 hxl'
    have hx : x ∈ elementsOfList L := mem_elements.2 ⟨l, hl, hxl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [dartsOfList_map]
    ext d
    constructor
    · rintro ⟨d0, ⟨hd0, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hd0, rfl⟩
    · rintro ⟨⟨d0, hd0, rfl⟩, he⟩
      refine ⟨d0, ⟨hd0, ?_⟩, rfl⟩
      obtain ⟨m, hm, j, rfl⟩ := (mem_darts hg).1 hd0
      exact hφ (mem_elements.2 ⟨m, hm, cyc_mem (hg.2.1 m hm) j⟩) hx he

end

end Kepler.Sample
