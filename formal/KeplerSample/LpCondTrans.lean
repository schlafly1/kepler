/-
Sample port, stage 24 of `linear_programming_results`: `lp_cond` for the split list and the fan
with the diagonal (`formal_lp/hypermap/ssreflect/list_hypermap_iso.vhl`:
`hypermap_of_split_list_eq3`, `iso_imp_good_list_nodes_split`;
`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`: `lp_cond_trans1`, `lp_cond_trans`).

* `goodListNodes_of_iso`: a good list whose hypermap is isomorphic to the hypermap of a fan, by
  a map `(h a, h b)` with `h` injective, satisfies `good_list_nodes`;
* `hypermapOfList_split_short` (`hypermap_of_split_list_eq3`);
* `addDiag_short`, `addDiag_not_dart`: `add_diag` does nothing at a dart of a face with three
  darts, and at a pair that is not a dart;
* `lp_cond_trans1`, `lp_cond_trans`.

Flyspeck proves `good_list_nodes` of the split list by counting the nodes; here it follows from
the isomorphism, because a node of a fully surrounded fan is the set of the darts with the same
first entry.
-/
import KeplerSample.LpSplitIso
import KeplerSample.IsoListLemmas

namespace Kepler.Sample
open Set Function

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- A good list whose hypermap is isomorphic to the hypermap of a fan, by a map `(h a, h b)`
with `h` injective on the elements, satisfies `good_list_nodes`. -/
theorem goodListNodes_of_iso (hlp : lpFan V E) (hg : GoodList L)
    (hi : Hypermap.HypIso g (hypermapOfList L) (hypermapOfFan V E))
    (hge : ∀ d, g d = (h d.1, h d.2)) (hinj : InjOn h (elementsOfList L)) :
    GoodListNodes L := by
  have hfan := hlp.1
  have hfs := hlp.2.1
  have GE := good_elms hg
  have KE := fan_elms hfan
  have hD : ∀ x ∈ dartsOfList L, x ∈ (hypermapOfList L).dart := fun x hx => by
    rw [GE.1]
    exact hx
  have hfd : ∀ x ∈ dartsOfList L, (h x.1, h x.2) ∈ dartsOfHyp E V := by
    intro x hx
    have := hi.1.mapsTo (hD x hx)
    rw [KE.1, hge] at this
    exact this
  have step : ∀ x ∈ dartsOfList L,
      (hypermapOfList L).node x = {d | d ∈ dartsOfList L ∧ d.1 = x.1} := by
    intro x hx
    ext d
    constructor
    · intro hd
      obtain ⟨n, rfl⟩ := mem_orbitMap.1 hd
      have hm : (hypermapOfList L).nodeMap^[n] x ∈ dartsOfList L := by
        have := iterate_orbit (hypermapOfList L).node_permutes n (hD x hx)
        rw [GE.1] at this
        exact this
      refine ⟨hm, ?_⟩
      have h1 := hi.node_iter (hD x hx) n
      rw [hge x, (fan_node_iter hfan hfs (hfd x hx) n).1, hge] at h1
      exact hinj (dart_fst_elem hg hm) (dart_fst_elem hg hx) (Prod.mk.inj h1).1
    · rintro ⟨hd, he⟩
      have hb : (h x.1, h d.2) ∈ dartsOfHyp E V := by
        rw [← he]
        exact hfd d hd
      obtain ⟨n, hn⟩ := azimCycle_orbit (fan_cyclicAt hfan (h x.1))
        (dart_facts hfan hfs (hfd x hx)).1 (dart_facts hfan hfs hb).1
      have h1 := hi.node_iter (hD x hx) n
      rw [hge x, (fan_node_iter hfan hfs (hfd x hx) n).1, hn, ← he, ← hge d] at h1
      have h2 := hi.1.injOn (iterate_orbit (hypermapOfList L).node_permutes n (hD x hx))
        (hD d hd) h1
      exact mem_orbitMap.2 ⟨n, h2⟩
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
    exact ⟨d, hD d hd, (step d hd).symm⟩

/-- `hypermap_of_split_list_eq3`. -/
theorem hypermapOfList_split_short (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ listOfDarts L)
    (h3 : (findFace L d).length ≤ 3) :
    hypermapOfList (splitListHyp L d) = hypermapOfList L := by
  have hg' := goodList_split hg (d := d) (Or.inl h3)
  obtain ⟨L1, l, L2, n, e, hs⟩ := splitListHyp_short hg hd h3
  have hD : dartsOfList (splitListHyp L d) = dartsOfList L :=
    Set.ext fun x => (darts_split_short hg hd h3).mem_iff
  have hl : l ∈ L := by
    rw [e]
    simp
  have hlne := hg.2.1 l hl
  have hR : ∀ i : ℤ, pr (l.rotate n) i = pr l (i + n) := by
    intro i
    unfold pr
    rw [cyc_rotate hlne, cyc_rotate hlne]
    have e2 : i + 1 + (n : ℤ) = i + n + 1 := by ring
    rw [e2]
  have hf : ∀ x ∈ dartsOfList (splitListHyp L d),
      fList (splitListHyp L d) x = fList L x ∧ gList (splitListHyp L d) x = gList L x := by
    intro x hx
    obtain ⟨l', hl', j, rfl⟩ := (mem_darts hg').1 hx
    rw [fList_pr hg' hl', gList_pr hg' hl']
    rw [hs] at hl'
    simp only [List.mem_append, List.mem_cons] at hl'
    rcases hl' with hq | hq | hq
    · have hm : l' ∈ L := by
        rw [e]
        exact List.mem_append_left _ hq
      rw [fList_pr hg hm, gList_pr hg hm]
      exact ⟨rfl, rfl⟩
    · subst hq
      rw [hR (j + 1), hR j, hR (j - 1), fList_pr hg hl, gList_pr hg hl]
      exact ⟨congrArg (pr l) (by ring), congrArg (pr l) (by ring)⟩
    · have hm : l' ∈ L := by
        rw [e]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
      rw [fList_pr hg hm, gList_pr hg hm]
      exact ⟨rfl, rfl⟩
  have e1 : res (fList (splitListHyp L d)) (dartsOfList L) = res (fList L) (dartsOfList L) := by
    funext x
    by_cases hx : x ∈ dartsOfList L
    · rw [res_mem hx, res_mem hx]
      exact (hf x (by rw [hD]; exact hx)).1
    · rw [res_not_mem hx, res_not_mem hx]
  have e2 : res (nList (splitListHyp L d)) (dartsOfList L) = res (nList L) (dartsOfList L) := by
    funext x
    by_cases hx : x ∈ dartsOfList L
    · rw [res_mem hx, res_mem hx]
      show eList (gList (splitListHyp L d) x) = eList (gList L x)
      rw [(hf x (by rw [hD]; exact hx)).2]
    · rw [res_not_mem hx, res_not_mem hx]
  unfold hypermapOfList
  rw [hD, e1, e2]

/-- `add_diag` does nothing at a dart of a face with three darts. -/
theorem addDiag_short (hlp : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face (v, w)).ncard ≤ 3) : addDiag V E (v, w) = E := by
  have hge3 : 3 ≤ ((hypermapOfFan V E).face (v, w)).ncard := by
    rw [lp_face_eq hlp.1]
    exact face_card_ge hlp.1 hlp.2.1 hd
  obtain ⟨c, hwc, -, -, -, -, ei, -, -⟩ := tri_struct hlp hd (by omega)
  obtain ⟨e, -, -⟩ := fInvFan_eq hlp.1 hlp.2.1 hd
  have hin : ((v, w) : Space × Space) ∈ dart1OfFan E := (dart_edge hlp.1 hlp.2.1 hd).1
  have hsig := sigmaFan_eq hlp.1 (show w ∈ EE v E from hin)
  have hc : azimCycle (EE v E) 0 v w = c := (Prod.mk.inj (e.symm.trans ei)).1
  simp only [addDiag, hin, ↓reduceIte, hsig, hc]
  exact Set.insert_eq_of_mem (dart_edge hlp.1 hlp.2.1 hwc).1

/-- `add_diag` does nothing at a pair that is not a dart. -/
theorem addDiag_not_dart {p : Space × Space} (hp : p ∉ dart1OfFan E) : addDiag V E p = E := by
  simp only [addDiag, hp, ↓reduceIte]

/-- `lp_cond_trans1`. -/
theorem lp_cond_trans1 (hc : lpCond L g h V E) (d : ℕ × ℕ) :
    lpCond (splitListHyp L d) g h V (addDiag V E (g d)) := by
  have ⟨hlp, hg, _, hiso, hbij, hge, hel⟩ := hc
  by_cases hd : d ∈ dartsOfList L
  · have hels := elements_split hg d
    by_cases h3 : (findFace L d).length ≤ 3
    · have hH := hypermapOfList_split_short hg hd h3
      have hdart := lpCond_dart hc hd
      have hk : ((hypermapOfFan V E).face (g d)).ncard ≤ 3 := by
        rw [lpCond_card hc hd]
        exact h3
      have hA : addDiag V E (g d) = E := by
        rw [hge d] at hdart hk ⊢
        exact addDiag_short hlp hdart hk
      rw [hA]
      have hg' := goodList_split hg (d := d) (Or.inl h3)
      have hiso' : Hypermap.HypIso g (hypermapOfList (splitListHyp L d))
          (hypermapOfFan V E) := by
        rw [hH]
        exact hiso
      exact ⟨hlp, hg', goodListNodes_of_iso hlp hg' hiso' hge (by rw [hels]; exact hbij.injOn),
        hiso', by rw [hels]; exact hbij, hge, fun x => by rw [hels]; exact hel x⟩
    · have h3' : 3 < (findFace L d).length := by omega
      obtain ⟨hn, hne⟩ := iso_imp_good_conditions hc hd h3'
      have hg' := goodList_split hg (Or.inr ⟨hn, hne⟩)
      have hiso' := split_iso_long hc hd h3'
      have hlp' : lpFan V (addDiag V E (g d)) := by
        have hdart := lpCond_dart hc hd
        have hk : 3 < ((hypermapOfFan V E).face (g d)).ncard := by
          rw [lpCond_card hc hd]
          exact h3'
        rw [hge d] at hdart hk ⊢
        exact lpFan_add_diag hlp hdart hk
      exact ⟨hlp', hg', goodListNodes_of_iso hlp' hg' hiso' hge
        (by rw [hels]; exact hbij.injOn), hiso', by rw [hels]; exact hbij, hge,
        fun x => by rw [hels]; exact hel x⟩
  · have h1 : splitListHyp L d = L := splitListHyp_not_mem hd
    have h2 : g d ∉ dart1OfFan E := by
      intro hq
      have hq' : g d ∈ (hypermapOfFan V E).dart := by
        rw [(fan_elms hlp.1).1]
        exact Or.inl hq
      obtain ⟨x, hx, hxe⟩ := hiso.1.surjOn hq'
      rw [(good_elms hg).1] at hx
      rw [hge x, hge d] at hxe
      obtain ⟨e1, e2⟩ := Prod.mk.inj hxe
      have m1 := dart_fst_elem hg hx
      have m2 : x.2 ∈ elementsOfList L := dart_fst_elem hg (hg.2.2 x hx)
      have d1 : d.1 ∈ elementsOfList L := (hel d.1).2 (by rw [← e1]; exact hbij.mapsTo m1)
      have d2 : d.2 ∈ elementsOfList L := (hel d.2).2 (by rw [← e2]; exact hbij.mapsTo m2)
      have hxd : x = d := Prod.ext (hbij.injOn m1 d1 e1) (hbij.injOn m2 d2 e2)
      rw [hxd] at hx
      exact hd hx
    rw [h1, addDiag_not_dart h2]
    exact hc

/-- `lp_cond_trans`. -/
theorem lp_cond_trans (hc : lpCond L g h V E) (ds : List (ℕ × ℕ)) :
    lpCond (splitListList L ds) g h V (addDiagList g V E ds) := by
  induction ds with
  | nil => exact hc
  | cons d t ih => exact lp_cond_trans1 ih d

end Kepler.Sample
