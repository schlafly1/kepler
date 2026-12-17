/-
Sample port, stage 10 of `restricted_hypermaps_are_planegraphs_v4`: the reduction
`reduction_subdivFace` of `tame/reduction3.hl`.

The new graph `subdivFaceFinal2 g f uvns` is to be one of the graphs of `generatePolygon`.  By
`generatePolygon_criteria` it is enough that it is `subdivFace g f vs` for the list of vertices
`vs = dest_triple_full (FST f) v uvns`, and that `vs` meets the conditions of that lemma.

* `destTriple0`, `destTripleFull`: `dest_triple0`, `dest_triple_full` (`tame/tame_defs2.hl`);
* `SubdivFaceReduction`: the statement that is left, the hypothesis of `reduction_subdivFace`.
  Not proved here;
* `generateNonfinal_of_subdiv`: `GenerateNonfinalPolygon` from `SubdivFaceReduction`;
* `reduction_subdivFace`: `RestrictedHypermapsArePlanegraphs` from `SubdivFaceReduction` and
  `TransformAssumption` for good lists.

Where HOL Light's value is unspecified a default is taken: `the NONE` is `0`, and `HD`, `LAST`
of the empty list of triples are `(0, 0, 0)`.
-/
import KeplerSample.GenPolyCriteria

namespace Kepler.Sample
open Set Function

/-- `dest_triple0`. -/
noncomputable def destTriple0 (f : List ℕ) : List (Option ℕ) → List (ℕ × ℕ × ℕ) →
    List (Option ℕ)
  | sofar, [] => sofar
  | sofar, (u, v, n) :: uvns =>
    let ns : List (Option ℕ) := List.replicate n none
    let u0 := (sofar.getLastD none).getD 0
    let b := (Tame.between f u0 u).map some
    if sofar = [] then destTriple0 f (sofar ++ [some u] ++ ns ++ [some v]) uvns
    else if u0 = u then destTriple0 f (sofar ++ ns ++ [some v]) uvns
    else if nextEl f u0 = u then destTriple0 f (sofar ++ [some u] ++ ns ++ [some v]) uvns
    else destTriple0 f (sofar ++ b ++ [some u] ++ ns ++ [some v]) uvns

/-- `dest_triple_full`. -/
noncomputable def destTripleFull (f : List ℕ) (v0 : ℕ) (uvns : List (ℕ × ℕ × ℕ)) :
    List (Option ℕ) :=
  let u := (uvns.headD (0, 0, 0)).1
  let initialSeg : List (Option ℕ) :=
    if v0 = u then [] else some v0 :: (Tame.between f v0 u).map some
  let v' := (uvns.getLastD (0, 0, 0)).2.1
  let u0 := prevEl f v0
  let finalSeg : List (Option ℕ) :=
    if v' = u0 then [] else (Tame.between f v' u0).map some ++ [some u0]
  initialSeg ++ destTriple0 f [] uvns ++ finalSeg

/-- The hypothesis of `reduction_subdivFace`.  Not proved here. -/
def SubdivFaceReduction : Prop :=
  ∀ (L : List (List ℕ)) (N N' : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (g' : Tame.Graph) (i : ℕ) (vs : List (Option ℕ)) (vs' : List ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ uvns = coreTriple L N r x ∧
      vs = destTripleFull f.vertices v uvns ∧ vs' = vs.filterMap id ∧
      g' = Tame.subdivFaceFinal2 g f uvns ∧ k = transformCount L N r x ∧
      N' = ntrans L N r x k ∧ i = (findFace L x).length →
    Tame.fgraph g' = quotientList L N' ∧ goodFaces g' ∧
      {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧ 3 ≤ vs.length ∧
      vs.head? = some (some v) ∧ vs.getLast? = some (some (prevEl f.vertices v)) ∧
      (∀ t ∈ vs', t ∈ f.vertices) ∧
      (∀ (j : ℕ) (h : j + 1 < vs'.length),
        indexf v vs'[j] f.vertices < indexf v vs'[j + 1] f.vertices) ∧
      i = vs.length ∧
      (∀ (j a b : ℕ), vs[j]? = some (some a) → vs[j + 1]? = some (some b) →
        (a, b) ∈ listOfDarts (Tame.fgraph g) → (a, b) ∈ listPairs f.vertices) ∧
      Tame.subdivFace g f vs = g' ∧
      listPairs (Tame.subdivFace0Alt2 g f g.countVertices uvns).1.vertices = rtrans L N r x k

/-- `reduction_subdivFace`, as a statement about `GenerateNonfinalPolygon`. -/
theorem generateNonfinal_of_subdiv (sr : SubdivFaceReduction) : GenerateNonfinalPolygon := by
  rintro L N N' g p fs f v k r x uvns g' i
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, huv, hg', hfs, hf, hv,
      hrx, hk, hN', hi⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    sr L N N' g p fs f v k r x uvns g' i _ _
      ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
        rfl, rfl, hg', hk, hN', hi⟩
  refine ⟨h12, h1, h2, h3, ?_⟩
  have hne : g.nonFinals ≠ [] := by
    intro e
    apply hgf
    simp [Tame.Graph.final, e]
  have hfm : f ∈ g.nonFinals := by
    rw [hf, hfs]
    exact Tame.minimalFace_mem hne
  have hfg : f.vertices ∈ Tame.fgraph g :=
    List.mem_map.2 ⟨f, Tame.nonFinals_mem hfm, rfl⟩
  have hu : ∀ l ∈ Tame.fgraph g, l.Nodup := by
    rw [hmatch.2]
    exact hmark.2.2.2.2.1.1
  rw [← h11, h9]
  exact generatePolygon_criteria h4 h5 h6 hfg hu hgood hvert h7 h8 h10

/-- `restricted_hypermaps_are_planegraphs_v4` from `SubdivFaceReduction` and
`TransformAssumption` for good lists. -/
theorem reduction_subdivFace (sr : SubdivFaceReduction)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_nonfinal (generateNonfinal_of_subdiv sr) ta

end Kepler.Sample
