/-
Sample port, stage 23 of `linear_programming_results`: the isomorphism of the hypermap of a
list with the hypermap of a fan, and the diagonal of a face
(`formal_lp/hypermap/ssreflect/list_hypermap_iso.vhl`, section `FanAndList`:
`fan_list_diag_eq`, `iso_imp_good_conditions`, `split_list_hyp_iso`).

* `Hypermap.HypIso.of_edge_face`: a bijection of the darts that commutes with the edge maps
  and the face maps is an isomorphism;
* `lpCond_dart`, `lpCond_face`, `lpCond_inv`, `lpCond_card`: the isomorphism of `lp_cond` takes
  darts to darts, the face map and its inverse to the face map of the fan and its inverse, and
  a face to a face with the same number of darts;
* `iso_imp_good_conditions`: the diagonal of a face with more than three darts is not a dart of
  the list, and its ends are different;
* `split_iso_long` (`split_list_hyp_iso`, for a face with more than three darts): the
  isomorphism of the hypermap of the split list with the hypermap of the fan with the diagonal.

Flyspeck has an isomorphism `f` from the fan to the list, and the map `fan_list_iso` made of
it.  Here the isomorphism is the map `g` of `lp_cond`, from the list to the fan, which is
`(h a, h b)` at `(a, b)`.
-/
import KeplerSample.LpSplitFace
import KeplerSample.LpSplit6

namespace Kepler.Sample
open Set Function

/-- A bijection of the darts that commutes with the edge maps and the face maps is an
isomorphism. -/
theorem Hypermap.HypIso.of_edge_face {α β : Type*} {H : Hypermap α} {K : Hypermap β}
    {θ : α → β} (hb : BijOn θ H.dart K.dart)
    (ce : ∀ x ∈ H.dart, K.edgeMap (θ x) = θ (H.edgeMap x))
    (cf : ∀ x ∈ H.dart, K.faceMap (θ x) = θ (H.faceMap x)) : Hypermap.HypIso θ H K := by
  refine ⟨hb, fun x hx => ⟨ce x hx, ?_, cf x hx⟩⟩
  obtain ⟨d, rfl⟩ := H.face_permutes.2.2 x
  have hd : d ∈ H.dart := by
    by_contra hd
    rw [H.face_permutes.1 d hd] at hx
    exact hd hx
  apply K.edge_permutes.2.1
  rw [ce _ (H.node_permutes.mem hx), ← cf d hd]
  have h1 := congrFun K.comp_eq (θ d)
  have h2 := congrFun H.comp_eq d
  simp only [comp_apply, id] at h1 h2
  rw [h1, h2]

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)} {x : ℕ × ℕ}

theorem lpCond_dart (hc : lpCond L g h V E) (hx : x ∈ dartsOfList L) :
    g x ∈ dartsOfHyp E V := by
  have h1 : x ∈ (hypermapOfList L).dart := by
    rw [(good_elms hc.2.1).1]
    exact hx
  have h2 := hc.2.2.2.1.1.mapsTo h1
  rwa [(fan_elms hc.1.1).1] at h2

/-- The isomorphism of `lp_cond` and the face maps. -/
theorem lpCond_face (hc : lpCond L g h V E) (hx : x ∈ dartsOfList L) :
    fFan V E (g x) = g (fList L x) := by
  have h1 : x ∈ (hypermapOfList L).dart := by
    rw [(good_elms hc.2.1).1]
    exact hx
  have h2 := (hc.2.2.2.1.2 x h1).2.2
  rw [(good_elms hc.2.1).2.2.2, res_mem hx] at h2
  exact h2

/-- The isomorphism of `lp_cond` and the inverses of the face maps. -/
theorem lpCond_inv (hc : lpCond L g h V E) (hx : x ∈ dartsOfList L) :
    fInvFan V E (g x) = g (gList L x) := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hc.2.1).1 hx
  apply fInv_of_fFan
  rw [gList_pr hc.2.1 hl, lpCond_face hc (pr_mem hc.2.1 hl _), fList_pr hc.2.1 hl,
    sub_add_cancel]

/-- The number of darts of the face of the image of a dart. -/
theorem lpCond_card (hc : lpCond L g h V E) (hx : x ∈ dartsOfList L) :
    ((hypermapOfFan V E).face (g x)).ncard = (findFace L x).length := by
  have h1 : x ∈ (hypermapOfList L).dart := by
    rw [(good_elms hc.2.1).1]
    exact hx
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hc.2.1).1 hx
  rw [Hypermap.face_card (show Hypermap.IsoMap _ _ g from hc.2.2.2.1) h1,
    face_orbit hc.2.1 hl, faceDarts_ncard hc.2.1 hl, findFace_pr hc.2.1 hl, listPairs_length]

/-- `iso_imp_good_conditions`. -/
theorem iso_imp_good_conditions (hc : lpCond L g h V E) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L)
    (h3 : 3 < (findFace L d).length) :
    listHypDiag L d ∉ listOfDarts L ∧ (listHypDiag L d).1 ≠ (listHypDiag L d).2 := by
  have hlp := hc.1
  have hdart := lpCond_dart hc hd
  have hk : 3 < ((hypermapOfFan V E).face (g d)).ncard := by
    rw [lpCond_card hc hd]
    exact h3
  have hgd : g d = (h d.1, h d.2) := hc.2.2.2.2.2.1 d
  rw [hgd] at hdart hk
  obtain ⟨u, e, hm, -, -, hnE, -, -, hadd⟩ := add_diag_facts hlp hdart hk
  have hl' := lpFan_add_diag hlp hdart hk
  rw [hadd] at hl'
  have hwu : h d.2 ≠ u := graph_pair_ne hl'.1.2.1 (Or.inl rfl)
  have hinv := lpCond_inv hc hd
  rw [hgd, e, hc.2.2.2.2.2.1 (gList L d)] at hinv
  have hu : u = h (listHypDiag L d).2 := (Prod.mk.inj hinv).1
  constructor
  · intro hmem
    have hdd := lpCond_dart hc (x := listHypDiag L d) hmem
    rw [hc.2.2.2.2.2.1] at hdd
    have hE := (dart_edge hlp.1 hlp.2.1 hdd).1
    apply hnE
    rw [hu, Set.pair_comm]
    exact hE
  · intro hq
    apply hwu
    rw [hu]
    exact congrArg h hq

/-- `split_list_hyp_iso`, for a face with more than three darts: the isomorphism of `lp_cond`
is an isomorphism of the hypermap of the split list with the hypermap of the fan with the
diagonal. -/
theorem split_iso_long (hc : lpCond L g h V E) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L)
    (h3 : 3 < (findFace L d).length) :
    Hypermap.HypIso g (hypermapOfList (splitListHyp L d))
      (hypermapOfFan V (addDiag V E (g d))) := by
  obtain ⟨hn, hne⟩ := iso_imp_good_conditions hc hd h3
  have hlp := hc.1
  have hg := hc.2.1
  have hge := hc.2.2.2.2.2.1
  have hg' := goodList_split hg (Or.inr ⟨hn, hne⟩)
  have hfs := f_split_list hg hd h3 hn hne
  have hperm := darts_split_long hg hd h3
  have hk : 3 < ((hypermapOfFan V E).face (g d)).ncard := by
    rw [lpCond_card hc hd]
    exact h3
  have hdart := lpCond_dart hc hd
  have hface := lpCond_face hc hd
  have hinv := lpCond_inv hc hd
  have hels := elements_split hg d
  obtain ⟨a, b⟩ := d
  obtain ⟨L', hL'⟩ : ∃ L', L' = splitListHyp L (a, b) := ⟨_, rfl⟩
  rw [← hL'] at hg' hfs hperm hels ⊢
  have hgab : g (a, b) = (h a, h b) := hge _
  rw [hgab] at hk hdart hface hinv ⊢
  -- the list
  obtain ⟨l, hl, j, hj⟩ := (mem_darts hg).1 hd
  have hlne := hg.2.1 l hl
  have hnd := pairs_nodup hg hl
  have hff : findFace L (a, b) = listPairs l := by
    rw [hj]
    exact findFace_pr hg hl j
  have hP1 : prevEl (listPairs l) (a, b) = pr l (j - 1) := by
    rw [hj]
    exact prevEl_pr hlne hnd j
  have hP2 : prevEl (listPairs l) (pr l (j - 1)) = pr l (j - 2) := by
    rw [prevEl_pr hlne hnd]
    exact congrArg (pr l) (by ring)
  have hP1full : prevEl (findFace L (a, b)) (a, b) = pr l (j - 1) := by
    rw [hff]
    exact hP1
  obtain ⟨y, hyv⟩ : ∃ y, y = cyc l (j - 1) := ⟨_, rfl⟩
  have hy' : (listHypDiag L (a, b)).2 = y := by
    rw [hyv]
    exact congrArg Prod.fst hP1full
  have hdg : listHypDiag L (a, b) = (b, y) := Prod.ext rfl hy'
  have hsnd : (pr l (j - 1)).2 = a := by
    have := congrArg Prod.fst hj
    show cyc l (j - 1 + 1) = a
    rw [sub_add_cancel]
    exact this.symm
  have hP1' : pr l (j - 1) = (y, a) := Prod.ext hyv.symm hsnd
  have ee : eList (b, y) = (y, b) := rfl
  rw [hdg, hff, hP1, hP2, hP1', ee] at hfs
  rw [hdg, ee] at hperm
  have hm' : (y, a) ∈ dartsOfList L := by
    rw [← hP1']
    exact pr_mem hg hl _
  have hP2m : pr l (j - 2) ∈ dartsOfList L := pr_mem hg hl _
  -- the fan
  have hu : fInvFan V E (h a, h b) = (h y, h a) := by
    rw [show gList L (a, b) = (y, a) from hP1full.trans hP1', hge] at hinv
    exact hinv
  have hmf : (h y, h a) ∈ dartsOfHyp E V := by
    have := lpCond_dart hc hm'
    rw [hge] at this
    exact this
  have ht0 : fInvFan V E (h y, h a) = g (pr l (j - 2)) := by
    have := lpCond_inv hc hm'
    have e2 : gList L (y, a) = pr l (j - 2) := by
      rw [← hP1', gList_pr hg hl]
      exact congrArg (pr l) (by ring)
    rw [hge (y, a), e2] at this
    exact this
  obtain ⟨et, -, -⟩ := fInvFan_eq hlp.1 hlp.2.1 hmf
  have hsnd2 : (fInvFan V E (h y, h a)).2 = h y := congrArg Prod.snd et
  have ht : fInvFan V E (h y, h a) = ((fInvFan V E (h y, h a)).1, h y) :=
    Prod.ext rfl hsnd2
  obtain ⟨t, htd⟩ : ∃ t, t = (fInvFan V E (h y, h a)).1 := ⟨_, rfl⟩
  rw [← htd] at ht
  have hgP2 : g (pr l (j - 2)) = (t, h y) := ht0.symm.trans ht
  obtain ⟨c, hcd⟩ : ∃ c, c = (fFan V E (h a, h b)).2 := ⟨_, rfl⟩
  have hcf : fFan V E (h a, h b) = (h b, c) := Prod.ext (fFan_fst hlp hdart) hcd.symm
  have hl' := lpFan_add_diag hlp hdart hk
  obtain ⟨hadd, -, -, -, -, G1, G2, -, G4, G5, gen, -⟩ := add_diag_maps hlp hdart hk hu ht hcf
  obtain ⟨E', hE'⟩ : ∃ E', E' = addDiag V E (h a, h b) := ⟨_, rfl⟩
  rw [← hE'] at hl' G1 G2 G4 G5 gen ⊢
  have hdE' : dartsOfHyp E' V = dartsOfHyp E V ∪ {(h b, h y), (h y, h b)} := by
    rw [hE', hadd]
    exact darts_insert hlp.1 hlp.2.1 _ _
  -- the darts
  have hdL' : ∀ x, x ∈ dartsOfList L' ↔ x = (b, y) ∨ x = (y, b) ∨ x ∈ dartsOfList L :=
    fun x => hperm.mem_iff.trans (List.mem_cons.trans (or_congr Iff.rfl List.mem_cons))
  have hel : ∀ x ∈ dartsOfList L', x.1 ∈ elementsOfList L ∧ x.2 ∈ elementsOfList L := by
    intro x hx
    rw [← hels]
    exact ⟨dart_fst_elem hg' hx, dart_fst_elem hg' (hg'.2.2 x hx)⟩
  have hinj : InjOn g (dartsOfList L') := by
    intro x hx x' hx' hxx
    rw [hge x, hge x'] at hxx
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxx
    exact Prod.ext (hc.2.2.2.2.1.injOn (hel x hx).1 (hel x' hx').1 e1)
      (hc.2.2.2.2.1.injOn (hel x hx).2 (hel x' hx').2 e2)
  have hmaps : ∀ x ∈ dartsOfList L', g x ∈ dartsOfHyp E' V := by
    intro x hx
    rw [hdE']
    rcases (hdL' x).1 hx with rfl | rfl | hq
    · rw [hge]
      exact Or.inr (Or.inl rfl)
    · rw [hge]
      exact Or.inr (Or.inr rfl)
    · exact Or.inl (lpCond_dart hc hq)
  have habL' : (a, b) ∈ dartsOfList L' := (hdL' _).2 (Or.inr (Or.inr hd))
  have hP2L' : pr l (j - 2) ∈ dartsOfList L' := (hdL' _).2 (Or.inr (Or.inr hP2m))
  have GE := good_elms hg'
  have KE := fan_elms hl'.1
  apply Hypermap.HypIso.of_edge_face
  · rw [GE.1, KE.1]
    refine ⟨hmaps, hinj, ?_⟩
    intro p hp
    rw [hdE'] at hp
    rcases hp with hp | hp | hp
    · have hp' : p ∈ (hypermapOfFan V E).dart := by
        rw [(fan_elms hlp.1).1]
        exact hp
      obtain ⟨x, hx, rfl⟩ := hc.2.2.2.1.1.surjOn hp'
      rw [(good_elms hg).1] at hx
      exact ⟨x, (hdL' x).2 (Or.inr (Or.inr hx)), rfl⟩
    · exact ⟨(b, y), (hdL' _).2 (Or.inl rfl), (hge (b, y)).trans hp.symm⟩
    · exact ⟨(y, b), (hdL' _).2 (Or.inr (Or.inl rfl)), (hge (y, b)).trans hp.symm⟩
  · intro x hx
    rw [GE.1] at hx
    rw [GE.2.1, KE.2.1, res_mem hx]
    unfold eeOfHyp
    simp only [hmaps x hx, ↓reduceIte]
    exact (congrArg (fun p : Space × Space => (p.2, p.1)) (hge x)).trans (hge (eList x)).symm
  · intro x hx
    rw [GE.1] at hx
    rw [GE.2.2.2, res_mem hx]
    show fFan V E' (g x) = g (fList L' x)
    by_cases c1 : x = (a, b)
    · rw [c1, hfs.1, hge (a, b), hge (b, y)]
      exact G1
    by_cases c2 : x = (b, y)
    · rw [c2, hfs.2.1, hge (b, y), hge (y, a)]
      exact G2
    by_cases c3 : x = (y, b)
    · rw [c3, hfs.2.2.1, hge (y, b), ← hface]
      exact G4.trans hcf.symm
    by_cases c4 : x = pr l (j - 2)
    · rw [c4, hfs.2.2.2.1, hgP2, hge (y, b)]
      exact G5
    · have hxL : x ∈ dartsOfList L := (((hdL' x).1 hx).resolve_left c2).resolve_left c3
      rw [hfs.2.2.2.2 x hx c1 c2 c3 c4, ← lpCond_face hc hxL]
      refine gen (g x) (lpCond_dart hc hxL) ?_ ?_
      · intro hq
        exact c1 (hinj hx habL' (hq.trans hgab.symm))
      · intro hq
        exact c4 (hinj hx hP2L' (hq.trans hgP2.symm))

end Kepler.Sample
