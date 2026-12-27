/-
Sample port, stage 32 of `linear_programming_results`: the entry point of the linear programs
(`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`: `contravening_lp_cond_alt`).

* `goodListNodes_of_check`: the check `Tame.goodNodesB` implies `GoodListNodes`;
* `good_list_nodes_archive`: every graph of the archive satisfies `good_list_nodes`;
* `contravening_lp_cond_archive`: a contravening packing whose hypermap is isomorphic to the
  hypermap of a graph of the archive satisfies `lp_cond`, and `lp_tau`.

Flyspeck derives `good_list_nodes` from an equation between the numbers of elements, faces and
darts of the list and the planarity of the fan.  Here it is checked on the archive
(`Tame.archive_goodNodesB`, by `native_decide`).
-/
import KeplerSample.LpCrossdiag
import KeplerSample.GoodArchive
import KeplerSample.NodePeriod
import KeplerTame.Computation.GoodNodes

namespace Kepler.Sample
open Set Function

/-- Two lawful `BEq` instances are equal. -/
theorem beq_inst_eq {α : Type*} (i1 i2 : BEq α) [h1 : @LawfulBEq α i1] [h2 : @LawfulBEq α i2] :
    i1 = i2 := by
  obtain ⟨b1⟩ := i1
  obtain ⟨b2⟩ := i2
  congr
  funext a b
  have e1 : b1 a b = true ↔ a = b := @beq_iff_eq α ⟨b1⟩ h1 a b
  have e2 : b2 a b = true ↔ a = b := @beq_iff_eq α ⟨b2⟩ h2 a b
  rw [Bool.eq_iff_iff, e1, e2]

theorem findListB_eq (F : List (List (ℕ × ℕ))) (x : ℕ × ℕ) :
    Tame.findListB F x = findList F x := by
  induction F with
  | nil => rfl
  | cons h t ih =>
    unfold Tame.findListB findList
    by_cases hx : x ∈ h
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      exact ih

theorem prevElB_eq (s : List (ℕ × ℕ)) (x : ℕ × ℕ) : Tame.prevElB s x = prevEl s x := by
  unfold Tame.prevElB prevEl
  congr!

theorem facePairs_eq (l : List ℕ) : Tame.facePairs l = listPairs l := by
  unfold Tame.facePairs listPairs
  rw [rotateLeft_eq_rotate]

theorem nListB_eq (L : List (List ℕ)) (d : ℕ × ℕ) : Tame.nListB L d = nList L d := by
  unfold Tame.nListB nList findFace listOfFaces
  have e : L.map Tame.facePairs = L.map listPairs :=
    List.map_congr_left fun l _ => facePairs_eq l
  rw [e, findListB_eq, prevElB_eq]
  rfl

theorem reachB_sound (L : List (List ℕ)) :
    ∀ (k : ℕ) (d d' : ℕ × ℕ), Tame.reachB L k d d' = true → ∃ n, (nList L)^[n] d = d'
  | 0, d, d', h => by
    simp only [Tame.reachB, beq_iff_eq] at h
    exact ⟨0, h⟩
  | k + 1, d, d', h => by
    simp only [Tame.reachB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨n, hn⟩ := reachB_sound L k _ _ h
      rw [nListB_eq] at hn
      exact ⟨n + 1, (iterate_succ_apply _ _ _).trans hn⟩

variable {L : List (List ℕ)}

/-- The check implies the property. -/
theorem goodListNodes_of_check (hg : GoodList L) (h : Tame.goodNodesB L = true) :
    GoodListNodes L := by
  have GE := good_elms hg
  unfold Tame.goodNodesB at h
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, dartList_eq] at h
  have step : ∀ x ∈ dartsOfList L,
      (hypermapOfList L).node x = {d | d ∈ dartsOfList L ∧ d.1 = x.1} := by
    intro x hx
    ext d
    constructor
    · intro hd
      obtain ⟨n, rfl⟩ := mem_orbitMap.1 hd
      rw [nodeMap_iter hg hx]
      exact nList_iter hg hx n
    · rintro ⟨hd, he⟩
      rcases h x hx d hd with h1 | h1
      · exact absurd he h1
      · obtain ⟨n, hn⟩ := reachB_sound L _ _ _ h1
        refine mem_orbitMap.2 ⟨n, ?_⟩
        rw [nodeMap_iter hg hx, hn]
  unfold GoodListNodes
  ext s
  show s ∈ (hypermapOfList L).nodeSet ↔ s ∈ nodesOfList L
  rw [mem_nodesOfList]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [GE.1] at hx
    exact ⟨x.1, dart_fst_elem hg hx, step x hx⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨d, hd, rfl⟩ := elem_dart hg he
    exact ⟨d, by rw [GE.1]; exact hd, (step d hd).symm⟩

/-- Every graph of the archive satisfies `good_list_nodes`. -/
theorem good_list_nodes_archive : ∀ L ∈ Tame.Archive, GoodListNodes L := fun L hL =>
  goodListNodes_of_check (good_list_archive L hL)
    (List.all_eq_true.1 Tame.archive_goodNodesB L hL)

variable {V : Set Space}

/-- `contravening_lp_cond_alt`, for the graphs of the archive, with `contravening_lp_tau`: the
entry point of the linear programs. -/
theorem contravening_lp_cond_archive (cV : contravening V) (hmain : lpMainEstimate)
    (hL : L ∈ Tame.Archive) (hiso : (hypermapOfFan V (ESTD V)).Iso (hypermapOfList L)) :
    (∃ g h, lpCond L g h V (ESTD V)) ∧ lpTau V (ESTD V) := by
  obtain ⟨f, hf⟩ := hiso
  exact ⟨contravening_lp_cond cV (good_list_archive L hL) (good_list_nodes_archive L hL) hf,
    contravening_lp_tau cV hmain⟩

end Kepler.Sample
