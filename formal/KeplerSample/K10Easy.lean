/-
Sample port, stage 21 of `restricted_hypermaps_are_planegraphs_v4`: the conclusions of
`assumption_setK10` (`tame/reduction4.hl`, `tame/reduction5.hl`) that follow at once from the
marked lists of the steps of the transformation.

* `marked_step`: the marked list after one more step;
* `two_mem_length`;
* `prev_z_fst`: the dart of the loop before `l'z` is at the node of `l'z`;
* `not_next_zero`: the cut of the loop is not empty;
* `AssumptionSetK10Hard`: the 15 conclusions that are left.  Not proved here;
* `k10_of_hard`: `AssumptionSetK10` from `AssumptionSetK10Hard` and `TransformAssumption` for
  good lists;
* `reduction_U`.
-/
import KeplerSample.SplitStep

namespace Kepler.Sample
open Set Function

theorem marked_step {L : List (List ℕ)} (ta : TransformAssumption L) (hg : GoodList L)
    (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (i : ℕ) :
    MarkedList L (transformList L x (ntrans L N r x i, rtrans L N r x i)).1
        (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 x ∧
      rtrans L N r x (i + 1) = (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
  have hmi' := AQIUNPP3 ta hg hn hm (i + 1)
  have e1 : ntrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have e2 : rtrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  rw [e1, e2] at hmi'
  exact ⟨hmi', e2⟩

theorem two_mem_length {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    1 < l.length := by
  match l, ha, hb with
  | [c], ha, hb =>
    exact absurd ((List.mem_singleton.1 ha).trans (List.mem_singleton.1 hb).symm) hne
  | _ :: _ :: _, _, _ => simp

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

/-- The cut of the loop is not empty: either the core of the loop has a vertex between the two
ends, or there is a new dart. -/
theorem not_next_zero (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    ¬ (nextEl (core L r) (lY L r x).1 = (lZ L N r x).1 ∧
      (Tame.between (findFace L x) (lY L r x) (lZ L N r x)).length = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨A, B, l, s1, -, hrot, -, -, -, -, -, hlz, hbet⟩ := trans_form_full hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, hsimple, hnext, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, hdep, -⟩ := lM_facts hrn hxr hnext hnf
  have hyx : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyn : nextEl r (lY L r x) ≠ fList L (lY L r x) := by
    have e : (nextEl r)^[lM L r x + 2] x = nextEl r ((nextEl r)^[lM L r x + 1] x) :=
      iterate_succ_apply' _ _ _
    rw [e, hyx] at hdep
    exact hdep
  have hyr : lY L r x ∈ r := hrot.mem_iff.2 (by simp)
  have hyd := (hnorm.2.2.2.1 r hrN _ hyr).1
  rw [hbet] at h2
  rw [h2] at hlz
  have hfz : fList L (lY L r x) = lZ L N r x := hlz
  have hz2 : (lZ L N r x).1 = (lY L r x).2 := by rw [← hfz, fList_fst hg hyd]
  have hcn : (core L r).Nodup := hsimple.1 _ (List.mem_map_of_mem hrN)
  have hmem : ((lY L r x).1, (lZ L N r x).1) ∈ listPairs (core L r) :=
    (mem_listPairs_next hcn).2 ⟨fst_mem_core hg hnorm hrN hyr, h1⟩
  rw [core_pairs hg hnorm hrN, lasts_eq_filter hg hend hnorm hrN, hz2] at hmem
  exact hyn (of_decide_eq_true (List.mem_filter.1 hmem).2)

end

/-- The conclusions of `assumption_setK10` that are left.  Not proved here. -/
def AssumptionSetK10Hard : Prop :=
  ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (k : ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (vs : List (Option ℕ)) (vs' : List ℕ) (fx : List (ℕ × ℕ))
    (v : ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ ElementPre L N ∧
      NewvertexPrepped L N r x ∧ MarkedList L N r x ∧ ¬ FinalList L r ∧
      coreTriple L N r x = uvns ∧ destTripleFull (core L r) v uvns = vs ∧
      vs.filterMap id = vs' ∧ transformCount L N r x = k ∧ findFace L x = fx ∧
      (prevEl (core L r) v, v) = x →
    ((ztrans L N r x (k - 1)).1 ≠ x.1 →
        Tame.between (core L (rtrans L N r x k)) (ztrans L N r x (k - 1)).1 x.1 =
          Tame.between (core L r) (ztrans L N r x (k - 1)).1 x.1) ∧
      (∀ i < k, List.range' ((ntrans L N r x i).flatten.map Prod.fst).dedup.length
          (Tame.between fx (ytrans L N r x i) (ztrans L N r x i)).length =
        (Tame.between fx (ytrans L N r x i) (ztrans L N r x i)).map Prod.fst) ∧
      (∀ i < k, (prevEl (core L (rtrans L N r x i)) v, v) = x) ∧
      (∀ i, 0 < i ∧ i < transformCount L N r x →
        ((ztrans L N r x (i - 1)).1 ≠ (ytrans L N r x i).1 →
          Tame.between (core L r) (ztrans L N r x (i - 1)).1 (ytrans L N r x i).1 =
            Tame.between (core L (rtrans L N r x i)) (ztrans L N r x (i - 1)).1
              (ytrans L N r x i).1) ∧
        (nextEl (core L (rtrans L N r x i)) (ztrans L N r x (i - 1)).1 = (ytrans L N r x i).1 ↔
          nextEl (core L r) (ztrans L N r x (i - 1)).1 = (ytrans L N r x i).1) ∧
        (∀ i' < transformCount L N r x, (ytrans L N r x i').1 ∈ core L (rtrans L N r x i)) ∧
        (∀ i' < transformCount L N r x, (ztrans L N r x i').1 ∈ core L (rtrans L N r x i))) ∧
      {i | i ∈ (ntrans L N r x 1).flatten.map Prod.fst} \ {i | i ∈ N.flatten.map Prod.fst} =
        {i | i ∈ (Tame.between fx (ytrans L N r x 0) (ztrans L N r x 0)).map Prod.fst} ∧
      (∀ i ∈ N.flatten.map Prod.fst,
        i ∉ (Tame.between fx (ytrans L N r x 0) (ztrans L N r x 0)).map Prod.fst) ∧
      (core L (splitNormalList L r fx (ytrans L N r x 0) (prevEl r (ztrans L N r x 0))).1 ∉
          quotientList L N ∧
        core L (splitNormalList L r fx (ytrans L N r x 0) (prevEl r (ztrans L N r x 0))).2 ∉
          quotientList L N) ∧
      (∀ i, i + 1 < k → indexf (ytrans L N r x 0) (ztrans L N r x i) fx ≤
        indexf (ytrans L N r x 0) (ytrans L N r x (i + 1)) fx) ∧
      (∀ i, i + 1 < k → indexf (ytrans L N r x 0) (ytrans L N r x (i + 1)) fx ≤
        indexf (ytrans L N r x 0) (ztrans L N r x (i + 1)) fx) ∧
      indexf (nextEl fx x) (ztrans L N r x (k - 1)) fx ≤ indexf (nextEl fx x) x fx ∧
      indexf (nextEl fx x) (ytrans L N r x 0) fx ≤
        indexf (nextEl fx x) (ztrans L N r x (k - 1)) fx ∧
      indexf v (ytrans L N r x 0).1 (core L r) = indexf (nextEl fx x) (ytrans L N r x 0) fx ∧
      indexf (ztrans L N r x (k - 1)).1 x.1 (core L r) =
        indexf (ztrans L N r x (k - 1)) x fx ∧
      (∀ i, i + 1 < k →
        indexf (ztrans L N r x i).1 (ytrans L N r x (i + 1)).1 (core L r) =
          indexf (ztrans L N r x i) (ytrans L N r x (i + 1)) fx) ∧
      (∀ (j : ℕ) (h : j + 1 < vs'.length),
        indexf v vs'[j] (core L r) < indexf v vs'[j + 1] (core L r)) ∧
      ∀ (j a b : ℕ), vs[j]? = some (some a) → vs[j + 1]? = some (some b) →
        (a, b) ∈ listOfDarts (quotientList L N) → (a, b) ∈ listPairs (core L r)

/-- `assumption_setK10`, from the conclusions that are left. -/
theorem k10_of_hard
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    (hard : AssumptionSetK10Hard) : AssumptionSetK10 := by
  rintro L N r x k uvns vs vs' fx v ⟨hg, hn, hr, hE, hprep, hmark, hnf, h8, h9, h10, hk, hfx, hxv⟩
  obtain ⟨b1, b2, b3, b5, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩ :=
    hard L N r x k uvns vs vs' fx v
      ⟨hg, hn, hr, hE, hprep, hmark, hnf, h8, h9, h10, hk, hfx, hxv⟩
  subst hk hfx
  have hT := ta L hg hn
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hM := AQIUNPP3 hT hg hn hmark
  have hNF : ∀ i < transformCount L N r x, ¬ FinalList L (rtrans L N r x i) := by
    intro i hi hfin
    have : transformCount L N r x ≤ i := Nat.sInf_le hfin
    omega
  have htc : 0 < transformCount L N r x := by
    rcases Nat.eq_zero_or_pos (transformCount L N r x) with h0 | h0
    · have hf := final_list_transform_count hT hg hn hmark
      rw [h0] at hf
      exact absurd hf hnf
    · exact h0
  have hcoreN : ∀ i, (core L (rtrans L N r x i)).Nodup := fun i =>
    (hM i).2.2.2.2.1.1 _ (List.mem_map_of_mem (hM i).2.2.1)
  have hmemc : ∀ i, ∀ d ∈ rtrans L N r x i, d.1 ∈ core L (rtrans L N r x i) := fun i d hd =>
    fst_mem_core hg (hM i).2.1 (hM i).2.2.1 hd
  have hyr : ∀ i < transformCount L N r x, ytrans L N r x i ∈ r := fun i hi =>
    ytrans_mem hT hg hn hmark (hNF i hi)
  have hzr : ∀ i < transformCount L N r x, ztrans L N r x i ∈ r := fun i hi =>
    ztrans_mem hT hg hn hmark (hNF i hi)
  have hstep : ∀ i < transformCount L N r x, ztrans L N r x i ∈ rtrans L N r x (i + 1) := by
    intro i hi
    obtain ⟨hmi', e2⟩ := marked_step hT hg hn hmark i
    obtain ⟨A, B, l, s1, hTf, -⟩ := trans_form hg (hM i) (hNF i hi) hmi'
    rw [e2, hTf]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hne : ∀ i < transformCount L N r x, (ytrans L N r x i).1 ≠ (ztrans L N r x i).1 :=
    fun i hi => yz_fst_ne hg (hM i) (hNF i hi) (marked_step hT hg hn hmark i).1
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -⟩ := id hmark
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  have k9 : ∀ i < transformCount L N r x, (ytrans L N r x i).1 ∈ core L r := fun i hi =>
    hmemc 0 _ (hyr i hi)
  have k10 : ∀ i < transformCount L N r x, (ztrans L N r x i).1 ∈ core L r := fun i hi =>
    hmemc 0 _ (hzr i hi)
  have k3 : (ztrans L N r x (transformCount L N r x - 1)).1 ∈
      core L (rtrans L N r x (transformCount L N r x)) := by
    have := hstep (transformCount L N r x - 1) (by omega)
    rw [Nat.sub_add_cancel htc] at this
    exact hmemc _ _ this
  have k8 : ∀ i < transformCount L N r x,
      ¬ (nextEl (core L (rtrans L N r x i)) (ytrans L N r x i).1 = (ztrans L N r x i).1 ∧
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length = 0) :=
    fun i hi => not_next_zero hg hend (hM i) (hNF i hi) (marked_step hT hg hn hmark i).1
  refine ⟨hcoreN _, hmemc _ x (hM _).2.2.2.1, k3, b1, b2, b3, hcoreN 0, k8 0 htc, k9, k10,
    fun i hi => ⟨hcoreN i, k8 i hi.2, (b5 i hi).1, (b5 i hi).2.1, k9, k10,
      (b5 i hi).2.2.1, (b5 i hi).2.2.2⟩,
    prev_z_fst hg (hM 0) (hNF 0 htc) (marked_step hT hg hn hmark 0).1, b7, b8, hne 0 htc, b9, by omega, htc, (congrArg Prod.fst hxv).symm, hxF, hFn,
    List.length_pos_of_mem hxF, two_mem_length (k9 0 htc) (k10 0 htc) (hne 0 htc),
    b10, b11, b12, b13, ?_, fun i hi e => hne i hi (congrArg Prod.fst e), hzr, hyr,
    nextEl_mem hFn hxF, fun i _ => (hit _).2, fun i _ => ?_, hcoreN 0,
    (fList_fst hg hxd).trans (congrArg Prod.snd hxv).symm, hmemc 0, b14, b15, b16, b17, b18⟩
  · show fList L x ∈ r
    rw [← hnext]
    exact nextEl_mem hrn hxr
  · have e : ztrans L N r x i =
        (fList L)^[lP L (ntrans L N r x i) (rtrans L N r x i) x + 1 +
          (lM L (rtrans L N r x i) x + 1)] x := (iterate_add_apply _ _ _ _).symm
    rw [e]
    exact (hit _).2

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10Hard` and
`TransformAssumption` for good lists. -/
theorem reduction_U (hard : AssumptionSetK10Hard)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_T (k10_of_hard ta hard) ta

end Kepler.Sample
