/-
Sample port, stage 20 of `restricted_hypermaps_are_planegraphs_v4`: the core of the new loop
that one step of the transformation adds at the end of the normal list is the list of the
vertices of the new face that `splitFace` adds at the end of the list of faces.

The loop `r` is a rotation of `z :: A ++ y :: B`.  The new loop is the list of the other darts
at the nodes of the darts `l` of the face between `y` and `z`, in the opposite order, and then
`B`.

* `mem_replace_new`;
* `splitNormalList_fst`: the first part of `split_normal_list`;
* `split_core`: its core;
* `mainStepS`: `MainStepS`;
* `mainStepQ`, `reduction_T`: `restricted_hypermaps_are_planegraphs_v4` from
  `AssumptionSetK10` and `TransformAssumption` for good lists.

Not Flyspeck's proof (`core_split_normal_list_assumption`).
-/
import KeplerSample.Compress

namespace Kepler.Sample
open Set Function

theorem mem_replace_new {γ : Type} [DecidableEq γ] {r s : γ} {ys : List γ} (hs : s ∈ ys) :
    ∀ N : List γ, r ∈ N → s ∈ Tame.replace r ys N := by
  intro N
  induction N with
  | nil =>
    intro h
    cases h
  | cons a t ih =>
    intro h
    by_cases e : a = r
    · simp only [Tame.replace, e, ↓reduceIte]
      exact List.mem_append_left _ hs
    · simp only [Tame.replace, e, ↓reduceIte]
      rcases List.mem_cons.1 h with h' | h'
      · exact absurd h'.symm e
      · exact List.mem_cons_of_mem _ (ih h')

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem splitNormalList_fst (r f : List (ℕ × ℕ)) (a b : ℕ × ℕ) :
    (splitNormalList L r f a b).1 =
      (((Tame.between f a (nextEl r b)).map fun d => (Tame.upt 1 (L.flatten.count d.1)).map
        fun i => (nList L)^[i] d).flatten).reverse ++
        ([nextEl r a] ++ (Tame.between r (nextEl r a) b ++ [b])) := rfl

/-- The core of the first part of `split_normal_list`. -/
theorem split_core (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnn : (hypermapOfList L).IsNodeNondegenerate) {r : List (ℕ × ℕ)} {x y z : ℕ × ℕ}
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)
    (hy : lY L r x = y) (hz : lZ L N r x = z) {A B l s1 : List (ℕ × ℕ)}
    (hT : transformList L x (N, r) =
      (Tame.replace r [[z] ++ (A ++ [y]) ++ l] N ++ [s1], [z] ++ (A ++ [y]) ++ l))
    (hrot : Tame.Rot r (z :: (A ++ y :: B)))
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y))
    (hlz : (fList L)^[l.length + 1] y = z)
    (hbet : Tame.between (findFace L x) y z = l) {l' : List ℕ}
    (hfy : ((y :: B).filter fun d => decide (nextEl r d = fList L d)).map Prod.fst = y.1 :: l')
    (hlf : ((l.map Prod.fst).reverse ++ [y.1]).Nodup) :
    core L (splitNormalList L r (findFace L y) y (prevEl r z)).1 =
      (l.map Prod.fst).reverse ++ (y.1 :: l' ++ [z.1]) := by
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, hdep, -⟩ := lM_facts hrn hxr hnext hnf
  have hyx : (nextEl r)^[lM L r x + 1] x = y := (hch _ (Nat.le_refl _)).trans hy
  have hyn : nextEl r y ≠ fList L y := by
    have e : (nextEl r)^[lM L r x + 2] x = nextEl r ((nextEl r)^[lM L r x + 1] x) :=
      iterate_succ_apply' _ _ _
    rw [e, hyx] at hdep
    exact hdep
  -- the new normal list
  have hTs := transformList_split (L := L) (N := N) (x := x) hnf
  rw [hy, hz] at hTs
  have hpair := hTs.symm.trans hT
  have hsp1 : (splitNormalList L r (findFace L y) y (prevEl r z)).1 = s1 :=
    (List.cons.inj (List.append_inj_right' (congrArg Prod.fst hpair) rfl)).1
  rw [hT] at hm'
  have hnorm' : NormalList L (Tame.replace r [[z] ++ (A ++ [y]) ++ l] N ++ [s1]) := hm'.2.1
  have hRM : [z] ++ (A ++ [y]) ++ l ∈ Tame.replace r [[z] ++ (A ++ [y]) ++ l] N :=
    mem_replace_new (by simp) N hrN
  have hRN' : [z] ++ (A ++ [y]) ++ l ∈ Tame.replace r [[z] ++ (A ++ [y]) ++ l] N ++ [s1] :=
    List.mem_append_left _ hRM
  have hs1N : s1 ∈ Tame.replace r [[z] ++ (A ++ [y]) ++ l] N ++ [s1] := by simp
  have hs1n : s1.Nodup := (loop_facts hnorm' hs1N).2.1
  have hdis : ∀ d ∈ [z] ++ (A ++ [y]) ++ l, d ∉ s1 := by
    intro d hd hds
    have hfn := hnorm'.1
    rw [List.flatten_append, List.nodup_append] at hfn
    exact hfn.2.2 d (List.mem_flatten.2 ⟨_, hRM, hd⟩) d (by simpa using hds) rfl
  -- the old loop
  have rotT : Tame.Rot r (y :: (B ++ z :: A)) :=
    hrot.trans (Tame.rot_append (z :: A) (y :: B))
  have hTn := rotT.nodup hrn
  have hzr : z ∈ r := hrot.mem_iff.2 (by simp)
  have hyr : y ∈ r := hrot.mem_iff.2 (by simp)
  have hz1 : nextEl r (prevEl r z) = z := nextEl_prevEl' hrn (List.ne_nil_of_mem hxr) z
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  obtain ⟨-, -, hFf, hit⟩ := face_iter hg hxd
  have hFy : findFace L (lY L r x) = findFace L x := (hFf _ (hit (lM L r x + 1)).2).2
  rw [hy] at hFy
  have hs1 := splitNormalList_fst (L := L) r (findFace L y) y (prevEl r z)
  rw [hsp1] at hs1 ⊢
  rw [hz1, hFy, hbet] at hs1
  have hny_mem : nextEl r y ∈ s1 := by
    rw [hs1]
    simp
  rcases List.eq_nil_or_concat B with eB | ⟨B0, b1, eB⟩
  · subst eB
    have e : nextEl r y = z := by
      rw [← nextEl_rot hrn rotT hyr]
      exact nextEl_head hTn
    rw [e] at hny_mem
    exact absurd hny_mem (hdis z (by simp))
  rw [List.concat_eq_append] at eB
  subst eB
  have hb1r : b1 ∈ r := rotT.mem_iff.2 (by simp)
  have eT : y :: ((B0 ++ [b1]) ++ z :: A) = (y :: B0) ++ b1 :: z :: A := by simp
  have hb1n : nextEl r b1 = z := by
    rw [← nextEl_rot hrn rotT hb1r, eT]
    exact nextEl_mid (eT ▸ hTn)
  have hp : prevEl r z = b1 :=
    nextEl_inj hrn (prevEl_mem hrn hzr) hb1r (hz1.trans hb1n.symm)
  rw [hp] at hs1
  cases B0 with
  | nil =>
    have e : nextEl r y = b1 := by
      rw [← nextEl_rot hrn rotT hyr]
      exact nextEl_head hTn
    rw [e] at hs1
    rw [hs1] at hs1n
    exact absurd (List.nodup_append.1 hs1n).2.1 (by simp)
  | cons b0 M =>
    have hny : nextEl r y = b0 := by
      rw [← nextEl_rot hrn rotT hyr]
      exact nextEl_head hTn
    have hr2 : Tame.Rot r (b0 :: M ++ b1 :: (z :: A ++ [y])) := by
      have h := rotT.trans (Tame.rot_append [y] ((b0 :: M ++ [b1]) ++ z :: A))
      simpa using h
    rw [hny, Tame.between_of_rot hrn hr2] at hs1
    have hb1s : b1 ∈ s1 := by
      rw [hs1]
      simp
    -- the vertices of the first and the last dart of `B`
    have hb0 : b0.1 = y.1 := by
      have hd := hnorm.2.2.2.1 r hrN y hyr
      rcases hd.2 with e | e
      · exact absurd e hyn
      · rw [← hny, e, fList_fst hg (eList_mem hg hd.1)]
        rfl
    have hb1 : b1.1 = z.1 := by
      have hd := hnorm.2.2.2.1 r hrN b1 hb1r
      rcases hd.2 with e | e
      · exfalso
        have hfc : fList L ((fList L)^[l.length] y) = z :=
          (iterate_succ_apply' _ _ _).symm.trans hlz
        have hc : (fList L)^[l.length] y ∈ [z] ++ (A ++ [y]) ++ l := by
          rcases Nat.eq_zero_or_pos l.length with h0 | hpos
          · rw [h0]
            show y ∈ _
            simp
          · have := hlk (l.length - 1) (by omega)
            rw [Nat.sub_add_cancel hpos] at this
            exact List.mem_append_right _ (List.mem_of_getElem? this)
        have hcd := (loop_facts hnorm' hRN').1 _ hc
        have := fList_inj hg hd.1 hcd (e.symm.trans (hb1n.trans hfc.symm))
        rw [← this] at hc
        exact hdis b1 hc hb1s
      · have : z.1 = b1.1 := by
          rw [← hb1n, e, fList_fst hg (eList_mem hg hd.1)]
          rfl
        exact this.symm
    -- the core of the old loop between `y` and `z`
    have hcy : cmp (b0.1 :: (M.map Prod.fst ++ [b1.1])) = y.1 :: l' := by
      have hc := cmp_filter Prod.fst (y :: (b0 :: M ++ [b1])) [] z A hTn
      have hQ : ((y :: (b0 :: M ++ [b1])).filter fun d =>
            decide ((nextEl ([] ++ y :: (b0 :: M ++ [b1]) ++ z :: A) d).1 ≠ d.1)) =
          (y :: (b0 :: M ++ [b1])).filter fun d => decide (nextEl r d = fList L d) :=
        List.filter_congr fun d hd => by
          have hdr : d ∈ r := rotT.mem_iff.2 (by
            rcases List.mem_cons.1 hd with h | h
            · simp [h]
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
          rw [decide_eq_decide]
          have e : nextEl ([] ++ y :: (b0 :: M ++ [b1]) ++ z :: A) d = nextEl r d :=
            nextEl_rot hrn rotT hdr
          rw [e]
          exact (last_iff hg hend hnorm hrN hdr).symm
      rw [hQ, hfy] at hc
      have e1 : (y :: (b0 :: M ++ [b1])).map Prod.fst ++ [z.1] =
          y.1 :: y.1 :: (M.map Prod.fst ++ [z.1, z.1]) := by
        simp [hb0, hb1]
      have e2 : y.1 :: (M.map Prod.fst ++ [z.1, z.1]) = (y.1 :: M.map Prod.fst) ++ [z.1, z.1] :=
        rfl
      rw [e1, cmp_same, e2, cmp_snoc] at hc
      rw [hb0, hb1]
      exact hc.symm
    -- the core of the new loop
    have hl1 : s1.getLastD default = b1 := by
      rw [hs1, show ∀ G : List (ℕ × ℕ), G ++ ([b0] ++ (M ++ [b1])) = (G ++ b0 :: M) ++ [b1]
        from fun G => by simp]
      exact List.getLastD_concat
    have hld : ∀ d ∈ l, d ∈ dartsOfList L := fun d hd =>
      (loop_facts hnorm' hRN').1 d (List.mem_append_right _ hd)
    have hG := nd_block hg l hld
    have hks : ((l.map Prod.fst).reverse.map fun v =>
          List.replicate (L.flatten.count v - 1) v) =
        (l.map Prod.fst).reverse.map fun v => List.replicate (L.flatten.count v - 2 + 1) v :=
      List.map_congr_left fun v hv => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hv)
        have := count_ge_two hg hnn (hld d hd)
        rw [show L.flatten.count d.1 - 2 + 1 = L.flatten.count d.1 - 1 by omega]
    rw [hks] at hG
    have hmap : s1.map Prod.fst =
        ((l.map Prod.fst).reverse.map fun v =>
          List.replicate (L.flatten.count v - 2 + 1) v).flatten ++
          b0.1 :: (M.map Prod.fst ++ [b1.1]) := by
      rw [hs1, List.map_append, hG]
      simp
    rw [core_cmp hg hend hnorm' hs1N, hl1, hmap,
      cmp_blocks (fun v => L.flatten.count v - 2) b0.1 _ _ (by rw [hb0]; exact hlf), hcy, hb1]
    simp

end

/-- `MainStepS`: the core of the new loop at the end of the normal list is the list of the
vertices of the new face at the end of the list of faces. -/
theorem mainStepS (k10 : AssumptionSetK10)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    MainStepS := by
  intro i L N g p fs f v r x h hle hi hW hfi
  obtain ⟨hg, hn, hr, -, hmark, -⟩ := id h
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hnn : (hypermapOfList L).IsNodeNondegenerate := hr.2.2.2.2.2.2.2.1
  have hmi := AQIUNPP3 (ta L hg hn) hg hn hmark i
  have hmi' := AQIUNPP3 (ta L hg hn) hg hn hmark (i + 1)
  have e1 : ntrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have e2 : rtrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  rw [e1, e2] at hmi'
  have hnfi : ¬ FinalList L (rtrans L N r x i) := by
    intro hfin
    have : transformCount L N r x ≤ i := Nat.sInf_le hfin
    omega
  have hne := yz_fst_ne hg hmi hnfi hmi'
  obtain ⟨A, B, l, s1, hT, hrotR, -, -, hxzA, -, hlk, hlz, hbet⟩ :=
    trans_form_full hg hmi hnfi hmi'
  obtain ⟨-, hnormi, hrNi, -, -, hnexti, -⟩ := id hmi
  have c1 := hi.1
  have c3 := hi.2.2.1
  have c6 := hi.2.2.2.2.2
  obtain ⟨m', l', -, hro, hfy⟩ := core_old hg hend hnormi hrNi hrotR hne hxzA hnexti
  have hrot : Tame.Rot (nfgtrans g f g.countVertices L N r x i).1.vertices
      ((ytrans L N r x i).1 :: l' ++ (ztrans L N r x i).1 :: m') := by
    rw [← c6]
    exact hro
  obtain ⟨f₁, f₂, g', hsp, hv1, -⟩ := Tame.splitFace_weak hW hfi hrot
    (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length
  have hl : l.map Prod.fst =
      Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
        ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length) := by
    rw [← hbet]
    exact between_fst k10 ta h hle hi
  have hyr : ytrans L N r x i ∈ rtrans L N r x i :=
    hrotR.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have hylt : (ytrans L N r x i).1 < (nfgtrans g f g.countVertices L N r x i).2.countVertices :=
    (flatten_fst_lt hg hend hnormi c1 c3 _).1
      (List.mem_map_of_mem (List.mem_flatten.2 ⟨_, hrNi, hyr⟩))
  have hlf : ((l.map Prod.fst).reverse ++ [(ytrans L N r x i).1]).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.2 ?_, List.nodup_singleton _, fun a ha b hb => ?_⟩
    · rw [hl, Tame.upt_eq]
      exact List.nodup_range'
    · rw [List.mem_singleton.1 hb]
      intro e
      have ha' := List.mem_reverse.1 ha
      rw [hl, Tame.upt_eq, List.mem_range'_1] at ha'
      omega
  have hsc := split_core hg hend hnn hmi hnfi hmi' rfl rfl hT hrotR hlk hlz hbet hfy hlf
  rw [hsp]
  show _ = f₁.vertices
  rw [hv1, ← hl]
  exact hsc

/-- `fgraph_quotient_list_transform`. -/
theorem mainStepQ (k10 : AssumptionSetK10)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    MainStepQ :=
  q_of_s k10 (mainStepS k10 ta) ta

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10` and `TransformAssumption`
for good lists. -/
theorem reduction_T (k10 : AssumptionSetK10)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_S k10 (mainStepS k10 ta) ta

end Kepler.Sample
