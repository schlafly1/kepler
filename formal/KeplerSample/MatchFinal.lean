/-
Sample port, stage 2 of `restricted_hypermaps_are_planegraphs_v4`:
`restricted_match_finalGraph` (`tame/reduction1.hl`, with `poioj` and
`match_quotient_list_finalGraph`): when the graph is final, the hypermap of its faces is the
hypermap of the list.

Not Flyspeck's proof.  Every loop of the family is final, so each of its darts is the last dart
of its atom, and the loops are the faces of the quotient.  The darts of the loops are closed
under the three maps, so they are all the darts, because the hypermap is connected.  The face
maps agree, hence the node maps.
-/
import KeplerSample.PartsNodes

namespace Kepler.Sample
open Set Function

theorem Hypermap.ext' {α : Type*} {H K : Hypermap α} (h1 : H.dart = K.dart)
    (h2 : H.edgeMap = K.edgeMap) (h3 : H.nodeMap = K.nodeMap) (h4 : H.faceMap = K.faceMap) :
    H = K := by
  cases H
  cases K
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- The node map is determined by the edge map and the face map. -/
theorem Hypermap.nodeMap_eq_of {α : Type*} {H K : Hypermap α} (he : H.edgeMap = K.edgeMap)
    (hf : H.faceMap = K.faceMap) : H.nodeMap = K.nodeMap := by
  funext y
  obtain ⟨x, rfl⟩ := H.face_permutes.2.2 y
  apply H.edge_permutes.2.1
  have h1 := congrFun H.comp_eq x
  have h2 := congrFun K.comp_eq x
  simp only [comp_apply, id] at h1 h2
  rw [h1, he, hf, h2]

/-- A set of darts that is closed under the three maps and meets a connected hypermap contains
all its darts. -/
theorem Hypermap.connected_closed {α : Type*} (H : Hypermap α) (hc : H.Connected) {S : Set α}
    (hcl : ∀ d ∈ S, H.edgeMap d ∈ S ∧ H.nodeMap d ∈ S ∧ H.faceMap d ∈ S) {x0 : α}
    (hx0 : x0 ∈ S) (hx0d : x0 ∈ H.dart) : H.dart ⊆ S := by
  have hcomp : ∀ y ∈ H.combComponent x0, y ∈ S := by
    rintro y ⟨p, n, h0, rfl, hp⟩
    induction n with
    | zero => rw [h0]; exact hx0
    | succ n ih =>
      obtain ⟨hp1, hstep⟩ := hp
      have := hcl _ (ih hp1)
      rcases hstep with h | h | h
      · rw [h]; exact this.1
      · rw [h]; exact this.2.1
      · rw [h]; exact this.2.2
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 hc
  intro y hy
  have e1 : H.combComponent y = c := by
    have : H.combComponent y ∈ H.setOfComponents := ⟨y, hy, rfl⟩
    rw [hc] at this
    exact this
  have e2 : H.combComponent x0 = c := by
    have : H.combComponent x0 ∈ H.setOfComponents := ⟨x0, hx0d, rfl⟩
    rw [hc] at this
    exact this
  apply hcomp
  rw [e2, ← e1]
  exact ⟨fun _ => y, 0, rfl, rfl, True.intro⟩

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

/-- `poioj`: if the faces of the quotient are final loops of the family, then all loops are
final, and every dart of a loop is the last dart of its atom. -/
theorem poioj (hg : GoodList L) (hnorm : NormalList L N)
    (h : ∀ r ∈ N, listPairs (core L r) ∈ N ∧ FinalList L (listPairs (core L r)))
    {r : List (ℕ × ℕ)} (hr : r ∈ N) : lastsA (fList L ∘ eList) r = r ∧ FinalList L r := by
  obtain ⟨h1, h2⟩ := h r hr
  rw [core_pairs hg hnorm hr] at h1 h2
  have hne := hnorm.2.1 r hr
  have hl := lasts_last (fList L ∘ eList) r hne
  have e := loop_unique hnorm.1 h1 hr hl ((lasts_sublist _ r).subset hl)
  rw [e] at h2
  exact ⟨e, h2⟩

/-- `restricted_match_finalGraph`. -/
theorem restricted_match_finalGraph {g : Tame.Graph} (hg : GoodList L) (hnorm : NormalList L N)
    (hr : (hypermapOfList L).IsRestricted) (hmatch : MatchQuotientList g L N)
    (hfinal : g.final = true) (hN : N ≠ []) :
    hypermapOfList (Tame.fgraph g) = hypermapOfList L := by
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hgQ := good_list_quotient hnorm hend hg
  have hD := (good_elms hg).1
  -- all loops are final
  have hall : ∀ r ∈ N, lastsA (fList L ∘ eList) r = r ∧ FinalList L r := by
    intro r hr'
    refine poioj hg hnorm (fun s hs => ?_) hr'
    have hc : core L s ∈ Tame.fgraph g := by
      rw [hmatch.2]
      exact List.mem_map_of_mem hs
    obtain ⟨f, hf, e⟩ := List.mem_map.1 hc
    have hff : f ∈ g.finals := by
      refine List.mem_filter.2 ⟨hf, ?_⟩
      by_contra hnf
      have : f ∈ g.nonFinals := List.mem_filter.2 ⟨hf, by simpa using hnf⟩
      have hnil : g.nonFinals = [] := by simpa [Tame.Graph.final] using hfinal
      rw [hnil] at this
      cases this
    rw [← e]
    exact hmatch.1 f hff
  rw [hmatch.2]
  have hdq : listOfDarts (quotientList L N) = N.flatten := by
    rw [listOfDarts_quotient hg hnorm]
    congr 1
    conv_rhs => rw [← List.map_id N]
    exact List.map_congr_left fun r hr' => (hall r hr').1
  -- the darts of the loops are all the darts
  have hsub : ∀ d ∈ N.flatten, d ∈ dartsOfList L := by
    intro d hd
    obtain ⟨r, hr', hdr⟩ := List.mem_flatten.1 hd
    exact (loop_facts hnorm hr').1 d hdr
  have hdarts : dartsOfList (quotientList L N) = dartsOfList L := by
    apply Subset.antisymm
    · intro d hd
      exact hsub d (by rw [← hdq]; exact hd)
    · obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil N hN
      obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil r0 (hnorm.2.1 r0 hr0)
      have hx0N : x0 ∈ N.flatten := List.mem_flatten.2 ⟨r0, hr0, hx0⟩
      have hface : ∀ d ∈ N.flatten, fList L d ∈ N.flatten := by
        intro d hd
        obtain ⟨r, hr', hdr⟩ := List.mem_flatten.1 hd
        rw [(hall r hr').2 d hdr]
        exact List.mem_flatten.2 ⟨r, hr', nextEl_mem (loop_facts hnorm hr').2.1 hdr⟩
      have hnodeN : ∀ d ∈ N.flatten, (hypermapOfList L).nodeMap d ∈ N.flatten := fun d hd =>
        hnorm.2.2.2.2 d hd ⟨1, Nat.zero_le _, rfl⟩
      have := (hypermapOfList L).connected_closed hr.2.2.2.1 (S := {d | d ∈ N.flatten})
        (fun d hd => by
          have hdd := hsub d hd
          refine ⟨?_, hnodeN d hd, ?_⟩
          · rw [edge_dart hg hdd, ← node_fList hg hdd]
            exact hnodeN _ (hface d hd)
          · rw [(good_elms hg).2.2.2, res_mem hdd]
            exact hface d hd) hx0N (by rw [hD]; exact hsub x0 hx0N)
      intro d hd
      rw [← hD] at hd
      have := this hd
      show d ∈ listOfDarts (quotientList L N)
      rw [hdq]
      exact this
  have hedge : (hypermapOfList (quotientList L N)).edgeMap = (hypermapOfList L).edgeMap := by
    rw [(good_elms hgQ).2.1, (good_elms hg).2.1, hdarts]
  have hfaceMap : (hypermapOfList (quotientList L N)).faceMap = (hypermapOfList L).faceMap := by
    rw [(good_elms hgQ).2.2.2, (good_elms hg).2.2.2, hdarts]
    funext d
    by_cases hd : d ∈ dartsOfList L
    · rw [res_mem hd, res_mem hd]
      have hd' : d ∈ N.flatten := by
        rw [← hdarts] at hd
        rw [← hdq]
        exact hd
      obtain ⟨r, hr', hdr⟩ := List.mem_flatten.1 hd'
      have hl : d ∈ lastsA (fList L ∘ eList) r := by rw [(hall r hr').1]; exact hdr
      rw [fList_quotient hg hend hnorm hr' hl, (hall r hr').1, (hall r hr').2 d hdr]
    · rw [res_not_mem hd, res_not_mem hd]
  refine Hypermap.ext' ?_ hedge (Hypermap.nodeMap_eq_of hedge hfaceMap) hfaceMap
  rw [(good_elms hgQ).1, hD, hdarts]

end

end Kepler.Sample
