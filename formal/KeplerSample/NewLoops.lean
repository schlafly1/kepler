/-
Sample port, stage 24 of `restricted_hypermaps_are_planegraphs_v4`: the two loops that the
first step of the transformation makes (conclusions of `assumption_setK10`,
`tame/reduction4.hl`, `tame/reduction5.hl`).

* `prev_z_fst`: the dart of the loop before `l'z` is at the node of `l'z`;
* `mem_of_replace`, `pairs_filter`, `core_new_of_dart`;
* `step_split`: the two loops of a step as the two parts of `split_normal_list`;
* `new_cores`: the cores of the two loops are not cores of the loops before the step;
* `new_fst_not_old`: a vertex of a new dart is not a vertex of a dart before the step;
* `new_fst_set`: the vertices that the step adds are the vertices of the new darts.
-/
import KeplerSample.FaceSeg

namespace Kepler.Sample
open Set Function

theorem mem_of_replace {γ : Type} [DecidableEq γ] {r s : γ} {ys : List γ} :
    ∀ N : List γ, s ∈ Tame.replace r ys N → s ∈ ys ∨ s ∈ N := by
  intro N
  induction N with
  | nil =>
    intro h
    cases h
  | cons a t ih =>
    intro h
    by_cases e : a = r
    · simp only [Tame.replace, e, ↓reduceIte] at h
      rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · simp only [Tame.replace, e, ↓reduceIte] at h
      rcases List.mem_cons.1 h with h | h
      · exact Or.inr (h ▸ List.mem_cons_self)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

/-- The dart of the loop before `l'z` is at the node of `l'z`. -/
theorem prev_z_fst (hg : GoodList L) (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    (prevEl r (lZ L N r x)).1 = (lZ L N r x).1 := by
  obtain ⟨A, B, l, s1, hT, hrot, -, -, -, hlN, hlk, hlz, -⟩ := trans_form_full hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, hdep, -⟩ := lM_facts hrn hxr hnext hnf
  have hyx : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyn : nextEl r (lY L r x) ≠ fList L (lY L r x) := by
    have e : (nextEl r)^[lM L r x + 2] x = nextEl r ((nextEl r)^[lM L r x + 1] x) :=
      iterate_succ_apply' _ _ _
    rw [e, hyx] at hdep
    exact hdep
  have hzr : lZ L N r x ∈ r := hrot.mem_iff.2 (by simp)
  have hz1 : nextEl r (prevEl r (lZ L N r x)) = lZ L N r x :=
    nextEl_prevEl' hrn (List.ne_nil_of_mem hxr) _
  have hb1r : prevEl r (lZ L N r x) ∈ r := prevEl_mem hrn hzr
  have hd := hnorm.2.2.2.1 r hrN _ hb1r
  rcases hd.2 with e | e
  · exfalso
    rw [hT] at hm'
    have hnorm' : NormalList L
        (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1]) := hm'.2.1
    have hRN' : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
        Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] :=
      List.mem_append_left _ (mem_replace_new (by simp) N hrN)
    have hfc : fList L ((fList L)^[l.length] (lY L r x)) = lZ L N r x :=
      (iterate_succ_apply' _ _ _).symm.trans hlz
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · rw [h0] at hfc
      have hyd := (loop_facts hnorm' hRN').1 (lY L r x) (by simp)
      have := fList_inj hg hd.1 hyd (e.symm.trans (hz1.trans hfc.symm))
      rw [this] at e
      exact hyn e
    · have hc := hlk (l.length - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at hc
      have hcl := List.mem_of_getElem? hc
      have hcd := (loop_facts hnorm' hRN').1 _ (List.mem_append_right _ hcl)
      have := fList_inj hg hd.1 hcd (e.symm.trans (hz1.trans hfc.symm))
      rw [← this] at hcl
      exact hlN _ hcl (List.mem_flatten.2 ⟨r, hrN, hb1r⟩)
  · have : (nextEl r (prevEl r (lZ L N r x))).1 = (prevEl r (lZ L N r x)).1 := by
      rw [e, fList_fst hg (eList_mem hg hd.1)]
      rfl
    rw [hz1] at this
    exact this.symm

/-- The pairs of the core of a loop are the darts of the loop whose next dart is the next dart
of the face. -/
theorem pairs_filter (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {s : List (ℕ × ℕ)} (hs : s ∈ N) {d : ℕ × ℕ} :
    d ∈ listPairs (core L s) ↔ d ∈ s ∧ nextEl s d = fList L d := by
  rw [core_pairs hg hnorm hs, lasts_eq_filter hg hend hnorm hs, List.mem_filter,
    decide_eq_true_eq]

/-- A loop with a dart that follows its face, where the loop of `N` with that dart does not,
has a core that is not a core of a loop of `N`. -/
theorem core_new_of_dart (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {N' : List (List (ℕ × ℕ))} (hnorm' : NormalList L N')
    {s' : List (ℕ × ℕ)} (hs' : s' ∈ N') (hr : r ∈ N) {d : ℕ × ℕ} (hd' : d ∈ s')
    (hn' : nextEl s' d = fList L d) (hdr : d ∈ r) (hnr : nextEl r d ≠ fList L d) :
    core L s' ∉ quotientList L N := by
  intro h
  obtain ⟨s, hs, e⟩ := List.mem_map.1 h
  have h1 : d ∈ listPairs (core L s') := (pairs_filter hg hend hnorm' hs').2 ⟨hd', hn'⟩
  rw [← e] at h1
  obtain ⟨h2, h3⟩ := (pairs_filter hg hend hnorm hs).1 h1
  have := loop_unique hnorm.1 hs hr h2 hdr
  rw [this] at h3
  exact hnr h3

/-- The two loops of a step of the transformation. -/
theorem step_split (hg : GoodList L) (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    ∃ A B l s1 : List (ℕ × ℕ),
      transformList L x (N, r) =
        (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1],
          [lZ L N r x] ++ (A ++ [lY L r x]) ++ l) ∧
      Tame.Rot r (lZ L N r x :: (A ++ lY L r x :: B)) ∧
      (∀ d ∈ l, d ∉ N.flatten) ∧
      Tame.between (findFace L x) (lY L r x) (lZ L N r x) = l ∧
      (splitNormalList L r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))).1 = s1 ∧
      (splitNormalList L r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))).2 =
        [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∧
      s1 = ((l.map fun d => (Tame.upt 1 (L.flatten.count d.1)).map
          fun i => (nList L)^[i] d).flatten).reverse ++
        ([nextEl r (lY L r x)] ++
          (Tame.between r (nextEl r (lY L r x)) (prevEl r (lZ L N r x)) ++
            [prevEl r (lZ L N r x)])) := by
  obtain ⟨A, B, l, s1, hT, hrot, -, -, -, hlN, -, -, hbet⟩ := trans_form_full hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, -, -, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  obtain ⟨-, -, hFf, hit⟩ := face_iter hg hxd
  have hFy : findFace L (lY L r x) = findFace L x := (hFf _ (hit (lM L r x + 1)).2).2
  have hTs := transformList_split (L := L) (N := N) (x := x) hnf
  rw [hFy] at hTs
  have hpair := hTs.symm.trans hT
  have hsp1 : (splitNormalList L r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))).1 = s1 :=
    (List.cons.inj (List.append_inj_right' (congrArg Prod.fst hpair) rfl)).1
  have hsp2 := congrArg Prod.snd hpair
  have hz1 : nextEl r (prevEl r (lZ L N r x)) = lZ L N r x :=
    nextEl_prevEl' hrn (List.ne_nil_of_mem hxr) _
  have hs1 := splitNormalList_fst (L := L) r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))
  rw [hsp1, hz1, hbet] at hs1
  exact ⟨A, B, l, s1, hT, hrot, hlN, hbet, hsp1, hsp2, hs1⟩

/-- The cores of the two loops of a step are not cores of the loops before the step. -/
theorem new_cores (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    core L (splitNormalList L r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))).1 ∉
        quotientList L N ∧
      core L (splitNormalList L r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))).2 ∉
        quotientList L N := by
  obtain ⟨A, B, l, s1, hT, hrot, -, -, hsp1, hsp2, hs1⟩ := step_split hg hm hnf hm'
  obtain ⟨-, -, q, key, -⟩ := trans_chain2 hg hm hnf hm'
  have hp1 := prev_z_fst hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, hdep, -⟩ := lM_facts hrn hxr hnext hnf
  have hyx : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyn : nextEl r (lY L r x) ≠ fList L (lY L r x) := by
    have e : (nextEl r)^[lM L r x + 2] x = nextEl r ((nextEl r)^[lM L r x + 1] x) :=
      iterate_succ_apply' _ _ _
    rw [e, hyx] at hdep
    exact hdep
  have hyr : lY L r x ∈ r := hrot.mem_iff.2 (by simp)
  have hzr : lZ L N r x ∈ r := hrot.mem_iff.2 (by simp)
  have hpr : prevEl r (lZ L N r x) ∈ r := prevEl_mem hrn hzr
  have hz1 : nextEl r (prevEl r (lZ L N r x)) = lZ L N r x :=
    nextEl_prevEl' hrn (List.ne_nil_of_mem hxr) _
  rw [hT] at hm' key
  have hnorm' : NormalList L
      (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1]) := hm'.2.1
  have hRN' : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
      Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] :=
    List.mem_append_left _ (mem_replace_new (by simp) N hrN)
  have hs1N : s1 ∈ Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] := by simp
  rw [hsp1, hsp2]
  constructor
  · obtain ⟨-, hs1n, hs1ne, -, hlast⟩ := loop_facts hnorm' hs1N
    have hl1 : s1.getLastD default = prevEl r (lZ L N r x) := by
      rw [hs1, ← List.append_assoc, ← List.append_assoc]
      exact List.getLastD_concat
    have hn1 : nextEl s1 (prevEl r (lZ L N r x)) = fList L (prevEl r (lZ L N r x)) := by
      have := nextEl_last hs1n hs1ne default
      rw [hlast, hl1] at this
      exact this
    have hmem : prevEl r (lZ L N r x) ∈ s1 := by
      rw [hs1]
      simp
    refine core_new_of_dart hg hend hnorm hnorm' hs1N hrN hmem hn1 hpr ?_
    rw [hz1]
    intro e
    have hpd := (hnorm.2.2.2.1 r hrN _ hpr).1
    have h2 := fList_fst hg hpd
    rw [← e, ← hp1] at h2
    exact dart_ne hg hend hpd h2
  · have hy1 : (nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[lM L r x + 1] x =
        lY L r x := key _ (by omega)
    have hn1 : nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l) (lY L r x) =
        fList L (lY L r x) := by
      have h2 := key (lM L r x + 2) (by omega)
      rw [iterate_succ_apply', hy1] at h2
      exact h2.trans (iterate_succ_apply' _ _ _)
    exact core_new_of_dart hg hend hnorm hnorm' hRN' hrN (by simp) hn1 hyr hyn

/-- A vertex of a new dart of a step is not a vertex of a dart before the step. -/
theorem new_fst_not_old (hg : GoodList L) (hn : GoodListNodes L) (hm : MarkedList L N r x)
    (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    ∀ i ∈ N.flatten.map Prod.fst,
      i ∉ (Tame.between (findFace L x) (lY L r x) (lZ L N r x)).map Prod.fst := by
  obtain ⟨A, B, l, s1, hT, -, hlN, hbet, -⟩ := step_split hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, -⟩ := id hm
  rw [hT] at hm'
  have hnorm' : NormalList L
      (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1]) := hm'.2.1
  have hRN' : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
      Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] :=
    List.mem_append_left _ (mem_replace_new (by simp) N hrN)
  rw [hbet]
  intro i hi hil
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hi
  obtain ⟨d, hd, e⟩ := List.mem_map.1 hil
  obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd'
  have hdd' : d' ∈ dartsOfList L := (hnorm.2.2.2.1 s hs d' hds).1
  have hdd : d ∈ dartsOfList L :=
    (loop_facts hnorm' hRN').1 d (List.mem_append_right _ hd)
  have hnode : d ∈ (hypermapOfList L).node d' := by
    rw [list_node_eq hg hn hdd']
    exact ⟨hdd, e⟩
  exact hlN d hd (hnorm.2.2.2.2 d' hd' hnode)

/-- The vertices that a step adds are the vertices of the new darts. -/
theorem new_fst_set (hg : GoodList L) (hn : GoodListNodes L) (hm : MarkedList L N r x)
    (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    {i | i ∈ (transformList L x (N, r)).1.flatten.map Prod.fst} \
        {i | i ∈ N.flatten.map Prod.fst} =
      {i | i ∈ (Tame.between (findFace L x) (lY L r x) (lZ L N r x)).map Prod.fst} := by
  have hold := new_fst_not_old hg hn hm hnf hm'
  obtain ⟨A, B, l, s1, hT, hrot, hlN, hbet, -, -, hs1⟩ := step_split hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hm2 := hm'
  rw [hT] at hm2
  have hnorm' : NormalList L
      (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1]) := hm2.2.1
  have hRM : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
      Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N :=
    mem_replace_new (by simp) N hrN
  have hRN' : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
      Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] :=
    List.mem_append_left _ hRM
  have hyr : lY L r x ∈ r := hrot.mem_iff.2 (by simp)
  have hzr : lZ L N r x ∈ r := hrot.mem_iff.2 (by simp)
  have hpr : prevEl r (lZ L N r x) ∈ r := prevEl_mem hrn hzr
  have hrfst : ∀ d ∈ r, d.1 ∈ N.flatten.map Prod.fst := fun d hd =>
    List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hrN, hd⟩)
  rw [hbet] at hold ⊢
  rw [hT]
  ext i
  simp only [mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h1
    rw [List.flatten_append, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd
      rcases mem_of_replace N hs with h | h
      · rw [List.mem_singleton.1 h] at hds
        rcases List.mem_append.1 hds with h3 | h3
        · exfalso
          apply h2
          refine hrfst d (hrot.mem_iff.2 ?_)
          rcases List.mem_append.1 h3 with h4 | h4
          · rw [List.mem_singleton.1 h4]
            exact List.mem_cons_self
          · rcases List.mem_append.1 h4 with h5 | h5
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h5)
            · rw [List.mem_singleton.1 h5]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        · exact List.mem_map_of_mem h3
      · exact absurd (List.mem_map_of_mem (List.mem_flatten.2 ⟨s, h, hds⟩)) h2
    · have hd1 : d ∈ s1 := by simpa using hd
      rw [hs1] at hd1
      rcases List.mem_append.1 hd1 with h3 | h3
      · obtain ⟨blk, hblk, hdb⟩ := List.mem_flatten.1 (List.mem_reverse.1 h3)
        obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hblk
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hdb
        have hdd : d0 ∈ dartsOfList L :=
          (loop_facts hnorm' hRN').1 d0 (List.mem_append_right _ hd0)
        rw [(nList_iter hg hdd j).2]
        exact List.mem_map_of_mem hd0
      · exfalso
        apply h2
        refine hrfst d ?_
        rcases List.mem_append.1 h3 with h4 | h4
        · rw [List.mem_singleton.1 h4]
          exact nextEl_mem hrn hyr
        · rcases List.mem_append.1 h4 with h5 | h5
          · exact Tame.between_sub h5
          · rw [List.mem_singleton.1 h5]
            exact hpr
  · intro h
    refine ⟨?_, fun h2 => hold i h2 h⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (List.mem_flatten.2 ⟨_, hRN', List.mem_append_right _ hd⟩)

end

end Kepler.Sample
