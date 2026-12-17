/-
Sample port, stage 13 of `restricted_hypermaps_are_planegraphs_v4`: the reductions
`reduction_B` and `reduction_C` of `tame/reduction3.hl`.

`reduction_B` states the hypothesis for the face `fk` and the graph `gk` before the face is
made final, and for the function `subdivFace0_beta` in place of `subdivFace`.  `reduction_C`
replaces the equation `list_pairs (FST fk) = rtrans L N r x k` by
`core L (rtrans L N r x k) = FST fk`.

* `Tame.subdivFace0Beta` (`subdivFace0_beta`), `Tame.subdivFace'_beta`,
  `Tame.subdivFace_beta` (`subdivFace_subdivFace0_beta`);
* `vs_head` (`hd_vs_some_v`), `final_pairs_core` (`final_list_pairs_core`);
* `SubdivFaceReduction4`, `SubdivFaceReduction5`: the second hypotheses of `reduction_B` and
  `reduction_C`.  Not proved here;
* `reduction_B`, `reduction_C`.

The conclusion `sizel (faceListAt gk) = countVertices gk` of Flyspeck's hypotheses is left
out: it is used there for `good_faces_makeFaceFinal`, and `goodFaces_makeFaceFinal` here needs
only that `fk` is a face of `gk`.
-/
import KeplerSample.ReductionA

namespace Tame

/-- `subdivFace0_beta`. -/
def subdivFace0Beta : Graph → Face → Option Nat → Nat → List (Option Nat) →
    (Option Nat × Nat) × Face × Graph
  | g, f, uo, n, [] => ((uo, n), f, g)
  | g, f, none, _, vo :: vos => subdivFace0Beta g f vo 0 vos
  | g, f, some u, n, none :: vos => subdivFace0Beta g f (some u) (n + 1) vos
  | g, f, some u, n, some v :: vos =>
    if nextVertex f u = v ∧ n = 0 then subdivFace0Beta g f (some v) 0 vos
    else
      subdivFace0Beta (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.2
        (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.1 (some v) 0 vos

/-- `subdivFace0_beta_subdivFace0_alt`. -/
theorem subdivFace'_beta : ∀ (vos : List (Option Nat)) (g : Graph) (f : Face) (u n : Nat),
    subdivFace' g f u n vos =
      makeFaceFinal (subdivFace0Beta g f (some u) n vos).2.1
        (subdivFace0Beta g f (some u) n vos).2.2 := by
  intro vos
  induction vos with
  | nil => intro g f u n; rfl
  | cons vo vos ih =>
    intro g f u n
    cases vo with
    | none => exact ih g f u (n + 1)
    | some v =>
      by_cases h : nextVertex f u = v ∧ n = 0
      · have e1 : subdivFace' g f u n (some v :: vos) = subdivFace' g f v 0 vos := by
          simp only [subdivFace', h, and_self, ↓reduceIte]
        have e2 : subdivFace0Beta g f (some u) n (some v :: vos) =
            subdivFace0Beta g f (some v) 0 vos := by
          simp only [subdivFace0Beta, h, and_self, ↓reduceIte]
        rw [e1, e2]
        exact ih g f v 0
      · have e1 : subdivFace' g f u n (some v :: vos) =
            subdivFace' (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.2
              (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.1 v 0 vos := by
          simp only [subdivFace', h, ↓reduceIte]
        have e2 : subdivFace0Beta g f (some u) n (some v :: vos) =
            subdivFace0Beta (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.2
              (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.1
              (some v) 0 vos := by
          simp only [subdivFace0Beta, h, ↓reduceIte]
        rw [e1, e2]
        exact ih _ _ v 0

/-- `subdivFace_subdivFace0_beta`. -/
theorem subdivFace_beta (g : Graph) (f : Face) {vos : List (Option Nat)} {v : Nat}
    (h : vos.head? = some (some v)) :
    subdivFace g f vos = makeFaceFinal (subdivFace0Beta g f none 0 vos).2.1
      (subdivFace0Beta g f none 0 vos).2.2 := by
  cases vos with
  | nil => cases h
  | cons a t =>
    have ha : a = some v := Option.some.inj h
    subst ha
    exact subdivFace'_beta t g f v 0

end Tame

namespace Kepler.Sample
open Set Function

/-- `hd_vs_some_v`. -/
theorem vs_head (f : List ℕ) (v : ℕ) {uvns : List (ℕ × ℕ × ℕ)} (h : uvns ≠ []) :
    (destTripleFull f v uvns).head? = some (some v) := by
  obtain ⟨⟨u, w, n⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [dtf_eq, List.append_assoc]
  have e : (((u, w, n) :: rest).headD (0, 0, 0)).1 = u := rfl
  rw [e]
  by_cases h1 : v = u
  · simp only [h1, ↓reduceIte, List.nil_append]
    exact head_app (dt_head_nil f u w n rest)
  · simp only [h1, ↓reduceIte]
    rfl

theorem coreTriple_ne_nil {L : List (List ℕ)} (ta : TransformAssumption L) (hg : GoodList L)
    (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r) : coreTriple L N r x ≠ [] := by
  intro e
  have hlen : (coreTriple L N r x).length = transformCount L N r x := by
    rw [coreTriple_eq, List.length_map, List.length_range]
  rw [e] at hlen
  have := final_list_transform_count ta hg hn hm
  rw [← hlen] at this
  exact hnf this

/-- `final_list_pairs_core`. -/
theorem final_pairs_core {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} (hg : GoodList L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hnorm : NormalList L N)
    {r : List (ℕ × ℕ)} (hr : r ∈ N) (hf : FinalList L r) : listPairs (core L r) = r := by
  rw [core_pairs hg hnorm hr, lasts_eq_filter hg hend hnorm hr]
  exact List.filter_eq_self.2 fun a ha => decide_eq_true (hf a ha).symm

/-- The second hypothesis of `reduction_B`.  Not proved here. -/
def SubdivFaceReduction4 : Prop :=
  ∀ (L : List (List ℕ)) (N Nk : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (gk : Tame.Graph) (fk : Tame.Face) (vs : List (Option ℕ))
    (vs' : List ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ uvns = coreTriple L N r x ∧
      vs = destTripleFull f.vertices v uvns ∧ vs' = vs.filterMap id ∧
      gk = (Tame.subdivFace0Alt2 g f g.countVertices uvns).2 ∧
      fk = (Tame.subdivFace0Alt2 g f g.countVertices uvns).1 ∧
      k = transformCount L N r x ∧ Nk = ntrans L N r x k →
    Tame.fgraph gk = quotientList L Nk ∧ goodFaces gk ∧
      {v | v ∈ gk.vertices} = elementsOfList (Tame.fgraph gk) ∧
      gk = (Tame.subdivFace0Beta g f none 0 vs).2.2 ∧
      fk = (Tame.subdivFace0Beta g f none 0 vs).2.1 ∧
      listPairs fk.vertices = rtrans L N r x k

/-- The second hypothesis of `reduction_C`.  Not proved here. -/
def SubdivFaceReduction5 : Prop :=
  ∀ (L : List (List ℕ)) (N Nk : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (gk : Tame.Graph) (fk : Tame.Face) (vs : List (Option ℕ))
    (vs' : List ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ uvns = coreTriple L N r x ∧
      vs = destTripleFull f.vertices v uvns ∧ vs' = vs.filterMap id ∧
      gk = (Tame.subdivFace0Alt2 g f g.countVertices uvns).2 ∧
      fk = (Tame.subdivFace0Alt2 g f g.countVertices uvns).1 ∧
      k = transformCount L N r x ∧ Nk = ntrans L N r x k →
    Tame.fgraph gk = quotientList L Nk ∧ goodFaces gk ∧
      {v | v ∈ gk.vertices} = elementsOfList (Tame.fgraph gk) ∧
      gk = (Tame.subdivFace0Beta g f none 0 vs).2.2 ∧
      fk = (Tame.subdivFace0Beta g f none 0 vs).2.1 ∧
      core L (rtrans L N r x k) = fk.vertices

/-- `reduction_B`, as a statement about `SubdivFaceReduction3`. -/
theorem subdiv3_of_subdiv4
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    (sr : SubdivFaceReduction4) : SubdivFaceReduction3 := by
  rintro L N N' g p fs f v k r x uvns g' vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hg', hk, hN'⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := sr L N N' g p fs f v k r x uvns
    (Tame.subdivFace0Alt2 g f g.countVertices uvns).2
    (Tame.subdivFace0Alt2 g f g.countVertices uvns).1 vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', rfl, rfl, hk, hN'⟩
  have hne : g.nonFinals ≠ [] := by
    intro e
    apply hgf
    simp [Tame.Graph.final, e]
  have hfm : f ∈ g.nonFinals := by
    rw [hf, hfs]
    exact Tame.minimalFace_mem hne
  have hfk := (Tame.subdivFace0Alt2_finals uvns g f g.countVertices (Tame.nonFinals_mem hfm)
    (Tame.nonFinals_final hfm)).2.1
  have eg : g' = Tame.makeFaceFinal (Tame.subdivFace0Alt2 g f g.countVertices uvns).1
      (Tame.subdivFace0Alt2 g f g.countVertices uvns).2 := hg'
  have hhead : vs.head? = some (some v) := by
    rw [hvs]
    exact vs_head _ v (by rw [huv]; exact coreTriple_ne_nil (ta L hg hn) hg hn hmark hnf)
  refine ⟨?_, ?_, ?_, ?_, c6⟩
  · rw [eg, Tame.fgraph_makeFaceFinal]
    exact c1
  · rw [eg]
    exact goodFaces_makeFaceFinal hfk c2
  · rw [eg, Tame.fgraph_makeFaceFinal]
    exact c3
  · rw [eg, Tame.subdivFace_beta g f hhead, ← c4, ← c5]

/-- `reduction_C`, as a statement about `SubdivFaceReduction4`. -/
theorem subdiv4_of_subdiv5
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    (sr : SubdivFaceReduction5) : SubdivFaceReduction4 := by
  rintro L N Nk g p fs f v k r x uvns gk fk vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hgk, hfk, hk, hNk⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := sr L N Nk g p fs f v k r x uvns gk fk vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hgk, hfk, hk, hNk⟩
  refine ⟨c1, c2, c3, c4, c5, ?_⟩
  have hm := AQIUNPP3 (ta L hg hn) hg hn hmark k
  have hfin : FinalList L (rtrans L N r x k) := by
    rw [hk]
    exact final_list_transform_count (ta L hg hn) hg hn hmark
  rw [← c6]
  exact final_pairs_core hg hr.2.2.2.2.2.2.1 hm.2.1 hm.2.2.1 hfin

/-- `reduction_B`. -/
theorem reduction_B (a3 : AssumptionSet3) (sr : SubdivFaceReduction4)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_A a3 (subdiv3_of_subdiv4 ta sr) ta

/-- `reduction_C`: `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSet3`,
`SubdivFaceReduction5` and `TransformAssumption` for good lists. -/
theorem reduction_C (a3 : AssumptionSet3) (sr : SubdivFaceReduction5)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_B a3 (subdiv4_of_subdiv5 ta sr) ta

end Kepler.Sample
