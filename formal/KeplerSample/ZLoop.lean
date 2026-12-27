/-
Sample port, stage 39 of `restricted_hypermaps_are_planegraphs_v4`: `HQYMRTX1_list`
(`tame/tame_list.hl`), from the proof of `lemmaHQYMRTX` (`hypermap/hypermap.hl`): the dart `l'z`
is a dart of the loop, and it is not one of the darts of the face from `x` to `l'y`.

The proof of `lemmaHQYMRTX` uses the planarity of the hypermap once, by `lemmaLoopSeparation`: a
contour that leaves a loop by the face map and that does not meet the loop again does not end at
a node of the loop, unless it is the node where it starts.  This statement on lists is
`LoopSep`; it is not proved here.

* `face_conn`, `loop_conn`: contours along a face and along a loop;
* `part_end`: the last dart of the part of a dart of a loop;
* `LoopSep`: `lemmaLoopSeparation` for the hypermap of a list.  Not proved here;
* `z_in_loop`: `HQYMRTX1_list` from `LoopSep`;
* `zinloop`, `reduction_AE`.
-/
import KeplerSample.FinalConn

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- The contour along the face of a dart. -/
theorem face_conn {X : ℕ × ℕ → Prop} (hg : GoodList L) : ∀ (k : ℕ) (d : ℕ × ℕ),
    d ∈ dartsOfList L → (∀ j ≤ k, X ((fList L)^[j] d)) → Conn L X d ((fList L)^[k] d) := by
  intro k
  induction k with
  | zero =>
    intro d hd h
    exact conn_refl hd (h 0 (Nat.le_refl _))
  | succ k ih =>
    intro d hd h
    have := ih (fList L d) (fList_mem hg hd)
      (fun j hj => (iterate_succ_apply (fList L) j d).symm ▸ h (j + 1) (by omega))
    exact conn_cons hd (h 0 (Nat.zero_le _)) (Or.inl rfl)
      ((iterate_succ_apply (fList L) k d).symm ▸ this)

/-- The contour along a loop. -/
theorem loop_conn {s : List (ℕ × ℕ)} (hs : s.Nodup) (hl : LoopList L s) :
    ∀ (k : ℕ) (z : ℕ × ℕ), z ∈ s → Conn L (fun d => d ∈ s) z ((nextEl s)^[k] z) := by
  intro k
  induction k with
  | zero =>
    intro z hz
    exact conn_refl (hl z hz).1 hz
  | succ k ih =>
    intro z hz
    exact conn_cons (hl z hz).1 hz (hl z hz).2
      ((iterate_succ_apply (nextEl s) k z).symm ▸ ih (nextEl s z) (nextEl_mem hs hz))

/-- The last dart of the part of a dart of a loop: it is a dart at the same node. -/
theorem part_end (hg : GoodList L) {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N)
    {s : List (ℕ × ℕ)} (hs : s ∈ N) {z : ℕ × ℕ} (hz : z ∈ s) :
    ∃ k, nextEl s ((nextEl s)^[k] z) = fList L ((nextEl s)^[k] z) ∧
      ((nextEl s)^[k] z).1 = z.1 := by
  obtain ⟨hsd, hsn, hne, -, -⟩ := loop_facts hnorm hs
  have hlast : s.getLastD default ∈ s :=
    (lasts_sublist _ _).subset (lasts_last (fList L ∘ eList) s hne)
  obtain ⟨k0, -, hk0⟩ := nextEl_iter_exists hsn hz hlast
  have hex : ∃ k, nextEl s ((nextEl s)^[k] z) = fList L ((nextEl s)^[k] z) :=
    ⟨k0, by rw [hk0]; exact hnorm.2.2.1 s hs⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have key : ∀ j ≤ Nat.find hex, ((nextEl s)^[j] z).1 = z.1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      have hmem := nextEl_iter_mem hsn hz j
      have hnot := Nat.find_min hex (show j < Nat.find hex by omega)
      rcases (hnorm.2.2.2.1 s hs _ hmem).2 with e | e
      · exact absurd e hnot
      · rw [iterate_succ_apply', e, fList_fst hg (eList_mem hg (hsd _ hmem))]
        exact ih (by omega)
  exact key _ (Nat.le_refl _)

/-- `lemmaLoopSeparation` for the hypermap of a list: in a planar hypermap, a contour from the
image by the face map of a dart `a` of a loop, without darts of the loop, does not end at a node
of a dart of the loop other than the node of `a`.  Not proved here. -/
def LoopSep (L : List (List ℕ)) : Prop :=
  (hypermapOfList L).Planar → ∀ (s : List (ℕ × ℕ)) (a c : ℕ × ℕ), s.Nodup → LoopList L s →
    a ∈ s → Conn L (fun d => d ∉ s) (fList L a) c → c.1 ≠ a.1 → (∃ d ∈ s, d.1 = c.1) → False

/-- `HQYMRTX1_list` from `LoopSep`. -/
theorem z_in_loop (hg : GoodList L) (hn : GoodListNodes L) (hsep : LoopSep L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x)
    (hnf : ¬ FinalList L r) :
    lZ L N r x ∈ r ∧ ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x := by
  obtain ⟨hres, hnorm, hrN, hxr, -, hnext, hfin, -, hsf⟩ := id hm
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hres.2.2.2.2.2.2.1
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hres.2.2.2.2.1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hnf
  have hy : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyr : lY L r x ∈ r := by
    rw [← hy]
    exact nextEl_iter_mem hrn hxr _
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  have hyd : lY L r x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN _ hyr).1
  have hxN : x ∈ N.flatten := List.mem_flatten.2 ⟨r, hrN, hxr⟩
  have hrsub : ∀ d ∈ r, d ∈ N.flatten := fun d hd => List.mem_flatten.2 ⟨r, hrN, hd⟩
  have hxy : x ≠ lY L r x := by
    intro e
    have := nextEl_iter_inj hrn hxr (k := 0) (k' := lM L r x + 1) (by omega) (by omega)
      (by rw [hy]; exact e)
    omega
  obtain ⟨-, hxF, hFf, hit⟩ := face_iter hg hxd
  have hFy : findFace L (lY L r x) = findFace L x := (hFf _ (hit (lM L r x + 1)).2).2
  have hxFy : x ∈ findFace L (lY L r x) := by rw [hFy]; exact hxF
  obtain ⟨hFyn, hyF, hFfy, -⟩ := face_iter hg hyd
  obtain ⟨hzN, hzy, l, mm, hrotF, hl, -, hlk, hlz⟩ :=
    z_facts (z := lZ L N r x) hg hyd hxFy hxN hxy rfl
  -- `l'z` is not a dart of the face from `x` to `l'y`
  have ha : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x := by
    intro i h1 h2 e
    obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
    have e1 : fList L ((fList L)^[l.length] (lY L r x)) = fList L ((fList L)^[d] x) :=
      ((iterate_succ_apply' _ _ _).symm.trans (hlz.trans e)).trans (iterate_succ_apply' _ _ _)
    have e2 := fList_inj hg (iter_dart hg hyd _) (iter_dart hg hxd _) e1
    have hdr : (fList L)^[d] x ∈ r := by
      rw [← hch d (by omega)]
      exact nextEl_iter_mem hrn hxr d
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · rw [h0] at e2
      have := nextEl_iter_inj hrn hxr (k := d) (k' := lM L r x + 1) (by omega) (by omega)
        ((hch d (by omega)).trans (e2.symm.trans hy.symm))
      omega
    · have hm' : (fList L)^[l.length] (lY L r x) ∈ l := by
        have := l_get hlk (l.length - 1) (by omega)
        rw [show l.length - 1 + 1 = l.length by omega] at this
        rw [← this]
        exact List.getElem_mem _
      exact hl _ hm' (hrsub _ (by rw [e2]; exact hdr))
  refine ⟨?_, ha⟩
  by_contra hzr
  obtain ⟨L', hL', hzL⟩ := List.mem_flatten.1 hzN
  have hLr : L' ≠ r := fun e => hzr (e ▸ hzL)
  obtain ⟨hLd, hLn, -, -, -⟩ := loop_facts hnorm hL'
  have hzd := hLd _ hzL
  have hdisj : ∀ d, d ∈ L' → d ∉ r :=
    fun d hd hdr => hLr (loop_unique hnorm.1 hL' hrN hd hdr)
  have hzF : lZ L N r x ∈ findFace L (lY L r x) := hrotF.mem_iff.2 (by simp)
  by_cases hfL : FinalList L L'
  · -- a final loop with `l'z` has `l'y`
    have hall := final_face hg hLn hzL hzd hfL
    have hFz : findFace L (lZ L N r x) = findFace L (lY L r x) := (hFfy _ hzF).2
    exact hdisj _ (hall _ (by rw [hFz]; exact hyF)) hyr
  · obtain ⟨k, hpe, hfst⟩ := part_end hg hnorm hL' hzL
    have hcu := loop_conn hLn (hnorm.2.2.2.1 L' hL') k _ hzL
    have huL := nextEl_iter_mem hLn hzL k
    generalize (nextEl L')^[k] (lZ L N r x) = u at hpe hfst hcu huL
    have hud := hLd u huL
    have huS : u ∉ sList L r x := by
      intro h
      obtain ⟨i, hi, e⟩ := List.mem_map.1 h
      have := List.mem_range'_1.1 hi
      apply hdisj u huL
      rw [← e, ← hch i (by omega)]
      exact nextEl_iter_mem hrn hxr i
    have hne : nextEl L' u ≠ (fList L ∘ eList) u := by
      rw [hpe]
      intro e
      exact eList_ne hg hend hud (fList_inj hg hud (eList_mem hg hud) e).symm
    obtain ⟨p, hp, hpl⟩ := lasts_part (mem_lasts_of_next hLn huL hne)
    have hflag := (hsf hnf).2 L' p u hpl hp hL' hfL huS
    -- the contour from the image of `l'y` to `l'z`
    have h1 : ∀ j ≤ l.length, (fList L)^[j] (fList L (lY L r x)) ∉ r := by
      intro j hj hjr
      rcases Nat.lt_or_ge j l.length with h | h
      · have hjl : (fList L)^[j + 1] (lY L r x) ∈ l := by
          rw [← l_get hlk j h]
          exact List.getElem_mem _
        exact hl _ hjl (hrsub _ ((iterate_succ_apply (fList L) j (lY L r x)).symm ▸ hjr))
      · have hj' : j = l.length := by omega
        subst hj'
        have hz' : (fList L)^[l.length + 1] (lY L r x) ∈ r :=
          (iterate_succ_apply (fList L) l.length (lY L r x)).symm ▸ hjr
        rw [hlz] at hz'
        exact hzr hz'
    have hX0 := face_conn (X := fun d => d ∉ r) hg l.length _ (fList_mem hg hyd) h1
    have hX1 : Conn L (fun d => d ∉ r) (fList L (lY L r x)) (lZ L N r x) := by
      have e : (fList L)^[l.length] (fList L (lY L r x)) = lZ L N r x :=
        (iterate_succ_apply (fList L) l.length (lY L r x)).symm.trans hlz
      rw [e] at hX0
      exact hX0
    have hzy1 : (lZ L N r x).1 ≠ (lY L r x).1 :=
      fun e => hzy (face_fst_inj hg hu hyd hzF hyF e)
    rcases List.mem_append.1 hflag with hS | hF
    · -- the reverse of `u` is a dart of the face from `x` to `l'y`
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hS
      have hib := List.mem_range'_1.1 hi
      have e' : eList u = (fList L)^[i] x := e.symm
      have hv : fList L (eList u) ∈ r := by
        have e3 : fList L (eList u) = (nextEl r)^[i + 1] x := by
          rw [e', hch (i + 1) (by omega)]
          exact (iterate_succ_apply' _ _ _).symm
        rw [e3]
        exact nextEl_iter_mem hrn hxr _
      refine hsep hres.2.1 r _ _ hrn (hnorm.2.2.2.1 r hrN) hyr hX1 hzy1 ⟨_, hv, ?_⟩
      rw [fList_fst hg (eList_mem hg hud)]
      exact hfst
    · -- the reverse of `u` is a dart of a final loop
      obtain ⟨K, hK, hfK, heK⟩ := mem_finalDartList.1 hF
      obtain ⟨-, hKn, -, -, -⟩ := loop_facts hnorm hK
      have hfeK : fList L (eList u) ∈ K := by
        rw [hfK _ heK]
        exact nextEl_mem hKn heK
      have hfr : fList L x ∈ r := by
        rw [← hnext]
        exact nextEl_mem hrn hxr
      have hex : eList x ∈ (hypermapOfList L).node (fList L x) := by
        rw [list_node_eq hg hn (fList_mem hg hxd)]
        exact ⟨eList_mem hg hxd, (fList_fst hg hxd).symm⟩
      have hexN : eList x ∈ N.flatten :=
        hnorm.2.2.2.2 _ (List.mem_flatten.2 ⟨r, hrN, hfr⟩) hex
      obtain ⟨s0, hs0, hexs⟩ := List.mem_flatten.1 hexN
      rw [findList_eq hnorm.1 hs0 hexs] at hfin
      obtain ⟨-, hsn0, -, -, -⟩ := loop_facts hnorm hs0
      have hfex : fList L (eList x) ∈ s0 := by
        rw [hfin _ hexs]
        exact nextEl_mem hsn0 hexs
      have hfinout : ∀ d, d ∈ finalDartList L N → d ∉ r := by
        intro d hd hdr
        obtain ⟨K', hK', hf', hdK⟩ := mem_finalDartList.1 hd
        exact hnf (loop_unique hnorm.1 hK' hrN hdK hdr ▸ hf')
      have c3 := conn_mono (X := fun d => d ∈ finalDartList L N) hfinout
        ((hsf hnf).1 _ (mem_finalDartList.2 ⟨K, hK, hfK, hfeK⟩) _
          (mem_finalDartList.2 ⟨s0, hs0, hfin, hfex⟩))
      have c2 := conn_mono (X := fun d => d ∈ L') hdisj hcu
      have c := conn_trans hX1 (conn_trans c2 (conn_cons hud (hdisj u huL) (Or.inr rfl) c3))
      refine hsep hres.2.1 r _ _ hrn (hnorm.2.2.2.1 r hrN) hyr c ?_ ⟨x, hxr, ?_⟩
      · rw [fList_fst hg (eList_mem hg hxd)]
        show x.1 ≠ (lY L r x).1
        intro e
        exact hxy (face_fst_inj hg hu hyd hxFy hyF e)
      · rw [fList_fst hg (eList_mem hg hxd)]
        rfl

/-- `ZInLoop` from `LoopSep`. -/
theorem zinloop (hsep : LoopSep L) : ZInLoop L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  exact z_in_loop hg hn hsep hm hf

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `LoopSep` for good lists. -/
theorem reduction_AE (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → LoopSep L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_AD fun L hg hn => zinloop (h L hg hn)

end Kepler.Sample
