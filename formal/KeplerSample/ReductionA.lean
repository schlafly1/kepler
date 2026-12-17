/-
Sample port, stage 12 of `restricted_hypermaps_are_planegraphs_v4`: the reduction `reduction_A`
of `tame/reduction3.hl`.

Three more conditions on the list `vs = dest_triple_full (FST f) v uvns` are taken out of the
statement about `subdivFace`: the places of its vertices on the face increase, it is as long
as the face of `x`, and its pairs of consecutive vertices that are darts of the graph are darts
of the face.  They follow from `AssumptionSet3` (`assumption_set3`), a statement about the
transformation of marked lists with no graph in it, and from `size_vs`.

* `ElementPre` (`element_pre`), `elementPre_of_marked` (`marked_list_element_pre`);
* `AssumptionSet3`: `assumption_set3`.  Not proved here;
* `SubdivFaceReduction3`: the second hypothesis of `reduction_A`.  Not proved here;
* `subdiv2_of_subdiv3`, `reduction_A`.
-/
import KeplerSample.SizeVs

namespace Kepler.Sample
open Set Function

/-- `element_pre`. -/
def ElementPre (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) : Prop :=
  elementsOfList (quotientList L N) = {w | w ≤ (N.flatten.map Prod.fst).dedup.length - 1}

/-- `marked_list_element_pre`. -/
theorem elementPre_of_marked {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} {g : Tame.Graph} (hg : GoodList L) (hm : MarkedList L N r x)
    (hmatch : MatchQuotientList g L N)
    (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g)) : ElementPre L N := by
  have hnorm : NormalList L N := hm.2.1
  have hcnt : (N.flatten.map Prod.fst).dedup.length = g.countVertices :=
    dedup_length_of_mem_iff fun w => by
      rw [List.mem_map]
      exact fst_flatten_iff hg hnorm hmatch hvert w
  have hpos : x.1 < g.countVertices :=
    (fst_flatten_iff hg hnorm hmatch hvert x.1).1
      ⟨x, List.mem_flatten.2 ⟨r, hm.2.2.1, hm.2.2.2.1⟩, rfl⟩
  unfold ElementPre
  rw [hcnt, ← hmatch.2, ← hvert]
  ext w
  have h1 : w ∈ g.vertices ↔ w < g.countVertices :=
    List.mem_range (n := g.countVertices) (m := w)
  show w ∈ g.vertices ↔ w ≤ g.countVertices - 1
  rw [h1]
  omega

/-- `assumption_set3`.  Not proved here. -/
def AssumptionSet3 : Prop :=
  ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (k : ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (vs : List (Option ℕ)) (vs' : List ℕ) (fx : List (ℕ × ℕ))
    (v : ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ElementPre L N ∧ ¬ FinalList L r ∧ coreTriple L N r x = uvns ∧
      destTripleFull (core L r) v uvns = vs ∧ vs.filterMap id = vs' ∧
      transformCount L N r x = k ∧ findFace L x = fx ∧ (prevEl (core L r) v, v) = x →
    transformCount L N r x ≠ 0 ∧ 0 < transformCount L N r x ∧ x.1 = prevEl (core L r) v ∧
      x ∈ fx ∧ fx.Nodup ∧ 1 ≤ fx.length ∧ 1 < (core L r).length ∧
      (∀ i, i + 1 < k → indexf (ytrans L N r x 0) (ztrans L N r x i) fx ≤
        indexf (ytrans L N r x 0) (ytrans L N r x (i + 1)) fx) ∧
      (∀ i, i + 1 < k → indexf (ytrans L N r x 0) (ytrans L N r x (i + 1)) fx ≤
        indexf (ytrans L N r x 0) (ztrans L N r x (i + 1)) fx) ∧
      indexf (nextEl fx x) (ztrans L N r x (k - 1)) fx ≤ indexf (nextEl fx x) x fx ∧
      indexf (nextEl fx x) (ytrans L N r x 0) fx ≤
        indexf (nextEl fx x) (ztrans L N r x (k - 1)) fx ∧
      nextEl fx x ∈ r ∧
      (∀ i < k, ytrans L N r x i ≠ ztrans L N r x i) ∧
      (∀ i < k, ztrans L N r x i ∈ r) ∧
      (∀ i < k, ytrans L N r x i ∈ r) ∧
      nextEl fx x ∈ fx ∧
      (∀ i < k, ytrans L N r x i ∈ fx) ∧
      (∀ i < k, ztrans L N r x i ∈ fx) ∧
      (core L r).Nodup ∧ (nextEl fx x).1 = v ∧
      (∀ u ∈ r, u.1 ∈ core L r) ∧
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

/-- The second hypothesis of `reduction_A`.  Not proved here. -/
def SubdivFaceReduction3 : Prop :=
  ∀ (L : List (List ℕ)) (N N' : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (g' : Tame.Graph) (vs : List (Option ℕ)) (vs' : List ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ uvns = coreTriple L N r x ∧
      vs = destTripleFull f.vertices v uvns ∧ vs' = vs.filterMap id ∧
      g' = Tame.subdivFaceFinal2 g f uvns ∧ k = transformCount L N r x ∧
      N' = ntrans L N r x k →
    Tame.fgraph g' = quotientList L N' ∧ goodFaces g' ∧
      {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧
      Tame.subdivFace g f vs = g' ∧
      listPairs (Tame.subdivFace0Alt2 g f g.countVertices uvns).1.vertices = rtrans L N r x k

theorem coreTriple_eq (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) : coreTriple L N r x = (List.range (transformCount L N r x)).map fun i =>
      ((ytrans L N r x i).1, (ztrans L N r x i).1,
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length) := by
  unfold coreTriple tripleData
  rw [List.map_map]
  rfl

/-- `reduction_A`, as a statement about `SubdivFaceReduction2`. -/
theorem subdiv2_of_subdiv3 (a3 : AssumptionSet3) (sr : SubdivFaceReduction3) :
    SubdivFaceReduction2 := by
  rintro L N N' g p fs f v k r x uvns g' i vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hg', hk, hN', hi⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := sr L N N' g p fs f v k r x uvns g' vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hg', hk, hN'⟩
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hnorm : NormalList L N := hmark.2.1
  have hu : ∀ l ∈ quotientList L N, l.Nodup := hmark.2.2.2.2.1.1
  have hfF : f = Tame.minimalFace g.nonFinals := by rw [hf, hfs]
  have hcore : core L r = f.vertices := by
    rw [hfF]
    exact minimalFace_core hg hnorm hend hgf hmatch hu hrx
  have hxe : x = choiceDart g := by
    obtain ⟨l, -, j, -, r0, -, -, e⟩ := loopChoice_eq hg hnorm hend hgf hmatch hu
    rw [e] at hrx
    exact (Prod.mk.inj hrx).2
  have hxv : (prevEl (core L r) v, v) = x := by
    rw [hxe, hcore, hv, hfF]
    rfl
  obtain ⟨-, a2, a3', a4, a5, -, -, a8, a9, a10, a11, a12, a13, a14, a15, -, a17, a18, a19, a20,
      a21, a22, a23, a24, a25, a26⟩ :=
    a3 L N r x k uvns vs vs' (findFace L x) v
      ⟨hg, hn, hr, hprep, hmark, elementPre_of_marked hg hmark hmatch hvert, hnf, huv.symm,
        by rw [hcore]; exact hvs.symm, hvs'.symm, hk.symm, rfl, hxv⟩
  have hvc : v ∈ core L r := by
    rw [← a20]
    exact a21 _ a12
  refine ⟨c1, c2, c3, ?_, ?_, ?_, c4, c5⟩
  · rw [← hcore]
    exact a25
  · rw [hi, hvs, ← hcore, huv, coreTriple_eq, ← hk]
    rw [a3'] at a23
    exact (size_vs (by omega) a5 a19 a4 hvc a17 a18 (fun i hi => a21 _ (a15 i hi))
      (fun i hi => a21 _ (a14 i hi)) a13 a8 a9 a10 a11 a22 a23 a24).symm
  · rw [← hcore, hmatch.2]
    exact a26

/-- `reduction_A`: `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSet3`,
`SubdivFaceReduction3` and `TransformAssumption` for good lists. -/
theorem reduction_A (a3 : AssumptionSet3) (sr : SubdivFaceReduction3)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_subdivFace2 (subdiv2_of_subdiv3 a3 sr) ta

end Kepler.Sample
