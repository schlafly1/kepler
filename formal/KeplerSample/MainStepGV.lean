/-
Sample port, stage 17 of `restricted_hypermaps_are_planegraphs_v4`: two of the four conclusions
of the induction step of `main_induction` (`tame/reduction3.hl`): the faces of the graph after
one more step are good, and its vertices are the elements of its faces.

Both follow from the weak invariant `Tame.WInv`, which `splitFace` keeps.  For that the two
vertices at which the face is split have to be different vertices of the face:

* `first_last`: in a loop of a normal list, the first dart after a given place at which the
  loop goes on along the face has the same first entry as the dart at that place;
* `yz_fst_ne`: `FST (l'y L r x) ≠ FST (l'z L N r x)`;
* `MainStepQC`: the two conclusions that are left: the faces of the graph are the quotient
  list, and the core of the loop.  Not proved here;
* `main_all`: `main_induction` with the weak invariant, from `MainStepQC`;
* `reduction_QC`.

Not Flyspeck's proofs (`good_faces_transform_lemma`, `splitFace_good_vertices_set2`).
-/
import TameProofs.Completeness
import KeplerSample.SplitWeak
import KeplerSample.MainStep

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

theorem first_last (hg : GoodList L) {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N)
    {R : List (ℕ × ℕ)} (hR : R ∈ N) :
    ∀ (d j : ℕ) (hj : j + d + 1 = R.length), ∃ t, ∃ ht : t < R.length, j ≤ t ∧
      nextEl R R[t] = fList L R[t] ∧ R[t].1 = (R[j]'(by omega)).1 ∧
      ∀ s (hs : s < R.length), j ≤ s → s < t → nextEl R R[s] ≠ fList L R[s] := by
  have hrn : R.Nodup := (loop_facts hnorm hR).2.1
  intro d
  induction d with
  | zero =>
    intro j hj
    refine ⟨j, by omega, Nat.le_refl _, ?_, rfl, fun s hs h1 h2 => by omega⟩
    have h := hnorm.2.2.1 R hR
    have e : R.getLastD default = R[j]'(by omega) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, show R.length - 1 = j by omega,
        List.getElem?_eq_getElem (by omega)]
      rfl
    unfold FLast at h
    rw [e] at h
    exact h
  | succ d ih =>
    intro j hj
    by_cases hl : nextEl R (R[j]'(by omega)) = fList L (R[j]'(by omega))
    · exact ⟨j, by omega, Nat.le_refl _, hl, rfl, fun s hs h1 h2 => by omega⟩
    · obtain ⟨t, ht, h1, h2, h3, h4⟩ := ih (j + 1) (by omega)
      have hnext : nextEl R (R[j]'(by omega)) = R[j + 1]'(by omega) :=
        nextEl_of hrn (by omega) (List.getElem?_eq_getElem _)
          (by rw [Nat.mod_eq_of_lt (by omega)]; exact List.getElem?_eq_getElem _)
      have hd := hnorm.2.2.2.1 R hR (R[j]'(by omega)) (List.getElem_mem _)
      have hstep : R[j + 1]'(by omega) = fList L (eList (R[j]'(by omega))) := by
        rcases hd.2 with h | h
        · exact absurd h hl
        · exact hnext.symm.trans h
      have hfst : (R[j + 1]'(by omega)).1 = (R[j]'(by omega)).1 := by
        rw [hstep, fList_fst hg (eList_mem hg hd.1)]
        rfl
      refine ⟨t, ht, by omega, h2, h3.trans hfst, fun s hs a b => ?_⟩
      rcases Nat.eq_or_lt_of_le a with e | e
      · subst e
        exact hl
      · exact h4 s hs (by omega) b

/-- The two darts at which the loop is cut are at different vertices. -/
theorem yz_fst_ne (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    (lY L r x).1 ≠ (lZ L N r x).1 := by
  obtain ⟨A, B, l, s1, hT, -, -, -, hxzA, -, -, -⟩ := trans_form hg hm hnf hm'
  obtain ⟨-, -, q, key, -⟩ := trans_chain2 hg hm hnf hm'
  have hR : (transformList L x (N, r)).2 = (lZ L N r x :: A) ++ (lY L r x :: l) := by
    rw [hT]
    simp
  generalize (transformList L x (N, r)).2 = R at hm' key hR
  obtain ⟨hres, hnorm', hRN, -, hsimple, -⟩ := hm'
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hres.2.2.2.2.2.2.1
  have hrn : R.Nodup := (loop_facts hnorm' hRN).2.1
  have hlen : R.length = A.length + 1 + (l.length + 1) := by
    rw [hR]
    simp only [List.length_append, List.length_cons]
  have hx1 : nextEl R x = fList L x := key 1 (by omega)
  have hy1 : nextEl R (lY L r x) = fList L (lY L r x) := by
    have e1 : (nextEl R)^[lM L r x + 1] x = lY L r x := key _ (by omega)
    have e2 : (nextEl R)^[lM L r x + 1 + 1] x = (fList L)^[lM L r x + 1 + 1] x :=
      key _ (by omega)
    have e3 : nextEl R ((nextEl R)^[lM L r x + 1] x) =
        fList L ((fList L)^[lM L r x + 1] x) :=
      (iterate_succ_apply' _ _ _).symm.trans (e2.trans (iterate_succ_apply' _ _ _))
    rw [e1] at e3
    exact e3
  have hz0 : R[0]? = some (lZ L N r x) := by
    rw [hR]
    rfl
  have hyA : R[A.length + 1]? = some (lY L r x) := by
    rw [hR]
    simp
  obtain ⟨ix, hix, ex⟩ := List.getElem_of_mem hxzA
  have hix' : ix < A.length + 1 := by simpa using hix
  have hxR : R[ix]? = some x := by
    rw [hR, List.getElem?_append_left hix, List.getElem?_eq_getElem hix, ex]
  have ex' : R[ix]'(by omega) = x :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hxR)
  have e0 : R[0]'(by omega) = lZ L N r x :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hz0)
  have ey : R[A.length + 1]'(by omega) = lY L r x :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hyA)
  obtain ⟨t, ht, -, hlt, hfst, hmin⟩ := first_last hg hnorm' hRN (R.length - 1) 0 (by omega)
  have htx : t ≤ ix := by
    by_contra hc
    have := hmin ix (by omega) (Nat.zero_le _) (by omega)
    rw [ex'] at this
    exact this hx1
  intro heq
  have hmemt : R[t] ∈ R.filter fun d => decide (nextEl R d = fList L d) :=
    List.mem_filter.2 ⟨List.getElem_mem _, decide_eq_true hlt⟩
  have hmemy : lY L r x ∈ R.filter fun d => decide (nextEl R d = fList L d) :=
    List.mem_filter.2 ⟨List.mem_of_getElem? hyA, decide_eq_true hy1⟩
  have hnd : ((R.filter fun d => decide (nextEl R d = fList L d)).map Prod.fst).Nodup := by
    have := hsimple.1 (core L R) (List.mem_map_of_mem hRN)
    rwa [core_eq_lasts hg hnorm' hRN, lasts_eq_filter hg hend hnorm' hRN] at this
  have e := List.inj_on_of_nodup_map hnd hmemt hmemy
    ((hfst.trans (congrArg Prod.fst e0)).trans heq.symm)
  have := (hrn.getElem_inj_iff).1 (e.trans ey.symm)
  omega

end

/-- The two conclusions of the induction step of `main_induction` that are left.  Not proved
here. -/
def MainStepQC : Prop :=
  ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    MainHyp L N g p fs f v r x → i + 1 ≤ transformCount L N r x →
    MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2 →
    Tame.WInv (nfgtrans g f g.countVertices L N r x i).2 →
    (nfgtrans g f g.countVertices L N r x i).1 ∈
      (nfgtrans g f g.countVertices L N r x i).2.faces →
    Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2 =
        quotientList L (ntrans L N r x (i + 1)) ∧
      core L (rtrans L N r x (i + 1)) = (nfgtrans g f g.countVertices L N r x (i + 1)).1.vertices

/-- `main_induction` with the weak invariant, from `MainStepQC`. -/
theorem main_all (k10 : AssumptionSetK10) (qc : MainStepQC)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
      (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
      MainHyp L N g p fs f v r x → i ≤ transformCount L N r x →
      MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
          (nfgtrans g f g.countVertices L N r x i).2 ∧
        Tame.WInv (nfgtrans g f g.countVertices L N r x i).2 ∧
        (nfgtrans g f g.countVertices L N r x i).1 ∈
          (nfgtrans g f g.countVertices L N r x i).2.faces := by
  intro i
  induction i with
  | zero =>
    intro L N g p fs f v r x h _
    rw [nfgtrans_zero]
    refine ⟨main_zero h, ?_, ?_⟩
    · exact (Tame.RTranCl_inv (P := Tame.Inv) (fun _ _ h hg => Tame.inv_nextPlane h hg)
        h.2.2.2.2.2.2.2.2.1 (Tame.inv_Seed p)).weak
    · obtain ⟨-, -, -, -, -, -, -, hgf, -, -, -, -, hfs, hf, -, -⟩ := h
      have hne : g.nonFinals ≠ [] := by
        intro e
        apply hgf
        simp [Tame.Graph.final, e]
      rw [hf, hfs]
      exact Tame.nonFinals_mem (Tame.minimalFace_mem hne)
  | succ i ih =>
    intro L N g p fs f v r x h hle
    obtain ⟨hi, hW, hfi⟩ := ih L N g p fs f v r x h (by omega)
    obtain ⟨q1, q2⟩ := qc i L N g p fs f v r x h hle hi hW hfi
    obtain ⟨hg, hn, -, -, hmark, -⟩ := id h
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
    have hzr : ztrans L N r x i ∈ rtrans L N r x i := (trans_chain2 hg hmi hnfi hmi').1
    obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := hmi
    have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
    have hyr : ytrans L N r x i ∈ rtrans L N r x i := by
      obtain ⟨hch, -, -⟩ := lM_facts hrn hxri hnexti hnfi
      have hy : (nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 1] x =
          ytrans L N r x i := hch _ (Nat.le_refl _)
      rw [← hy]
      exact nextEl_iter_mem hrn hxri _
    have c3 := hi.2.2.1
    have c6 := hi.2.2.2.2.2
    have hyc : (ytrans L N r x i).1 ∈ (nfgtrans g f g.countVertices L N r x i).1.vertices := by
      rw [← c6]
      exact fst_mem_core hg hnormi hrNi hyr
    have hzc : (ztrans L N r x i).1 ∈ (nfgtrans g f g.countVertices L N r x i).1.vertices := by
      rw [← c6]
      exact fst_mem_core hg hnormi hrNi hzr
    obtain ⟨l, m, hrot, -⟩ := split_form (hW.nodup _ hfi) hyc hzc (Ne.symm hne)
    obtain ⟨f₁, f₂, g', hsp, hv1, hv2, hfaces, hcount, hW'⟩ := Tame.splitFace_weak hW hfi hrot
      (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length
    have hnf' : nfgtrans g f g.countVertices L N r x (i + 1) = (f₂, g') := by
      rw [nfgtrans_succ g f (by omega), hsp]
    have hf1 : f₁ ∈ g'.faces := by
      rw [hfaces]
      simp
    have hf2 : f₂ ∈ g'.faces := by
      rw [hfaces]
      exact List.mem_append_left _ (Tame.mem_replace_of_mem hfi (by simp))
    have hgood : goodFaces g' := fun w hw => (hW'.facesAt w (List.mem_range.1 hw)).symm
    have hvert : {w | w ∈ g'.vertices} = elementsOfList (Tame.fgraph g') := by
      ext w
      rw [mem_elements]
      show w ∈ g'.vertices ↔ _
      have face_to : ∀ f' ∈ g'.faces, w ∈ f'.vertices → ∃ l ∈ Tame.fgraph g', w ∈ l :=
        fun f' hf' hwf => ⟨f'.vertices, List.mem_map_of_mem hf', hwf⟩
      constructor
      · intro hw
        have hw' : w < g'.countVertices := List.mem_range.1 hw
        rw [hcount] at hw'
        by_cases hlt : w < (nfgtrans g f g.countVertices L N r x i).2.countVertices
        · have hwe : w ∈ elementsOfList
              (Tame.fgraph (nfgtrans g f g.countVertices L N r x i).2) := by
            rw [← c3]
            exact List.mem_range.2 hlt
          obtain ⟨l0, hl0, hwl0⟩ := mem_elements.1 hwe
          obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hl0
          by_cases e : f0 = (nfgtrans g f g.countVertices L N r x i).1
          · rw [e] at hwl0
            have hc := hrot.mem_iff.1 hwl0
            simp only [List.mem_cons, List.mem_append] at hc
            rcases hc with h1 | h1 | h1 | h1
            · exact face_to f₁ hf1 (by rw [hv1]; simp [h1])
            · exact face_to f₁ hf1 (by rw [hv1]; simp [h1])
            · exact face_to f₁ hf1 (by rw [hv1]; simp [h1])
            · exact face_to f₂ hf2 (by rw [hv2]; simp [h1])
          · exact face_to f0
              (by rw [hfaces]; exact List.mem_append_left _ (Tame.mem_replace_of_ne hf0 e)) hwl0
        · refine face_to f₂ hf2 ?_
          have : w ∈ Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
              ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
                (Tame.between (findFace L x) (ytrans L N r x i)
                  (ztrans L N r x i)).length) := by
            rw [Tame.upt_eq, List.mem_range'_1]
            omega
          rw [hv2]
          simp [this]
      · rintro ⟨l0, hl0, hwl0⟩
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hl0
        exact List.mem_range.2 (hW'.subset f0 hf0 w hwl0)
    have hp : Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2 =
          quotientList L (ntrans L N r x (i + 1)) ∧
        goodFaces (nfgtrans g f g.countVertices L N r x (i + 1)).2 ∧
        {v | v ∈ (nfgtrans g f g.countVertices L N r x (i + 1)).2.vertices} =
          elementsOfList (Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2) ∧
        core L (rtrans L N r x (i + 1)) =
          (nfgtrans g f g.countVertices L N r x (i + 1)).1.vertices := by
      refine ⟨q1, ?_, ?_, q2⟩
      · rw [hnf']
        exact hgood
      · rw [hnf']
        exact hvert
    refine ⟨mainStep_core k10 h hle hi hp, ?_, ?_⟩
    · rw [hnf']
      exact hW'
    · rw [hnf']
      exact hf2

/-- `main_induction`, from `MainStepQC`. -/
theorem subdiv7_of_qc (k10 : AssumptionSetK10) (qc : MainStepQC)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    SubdivFaceReduction7 := by
  rintro i L N g p fs f v r x gi fi ⟨h, hgi, hfi, hle⟩
  rw [hgi, hfi]
  exact (main_all k10 qc ta i L N g p fs f v r x h hle).1

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`, `MainStepQC` and
`TransformAssumption` for good lists. -/
theorem reduction_QC (k10 : AssumptionSetK10) (qc : MainStepQC)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_E k10 (subdiv7_of_qc k10 qc ta) ta

end Kepler.Sample
