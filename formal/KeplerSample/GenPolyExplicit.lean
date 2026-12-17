/-
Sample port, stage 9 of `restricted_hypermaps_are_planegraphs_v4`: the first two reductions of
`tame/reduction3.hl`, `generatePolygon_explicit_reduction` and
`generateNonfinalPolygon_reduction`.

`generatePolygon_reduction_v7` asks for some graph `g'` and some `i`.  Here they are given
explicitly: `i` is the size of the face of `x`, and `g'` is `subdivFaceFinal2 g f uvns`, the
graph `g` with the face `f` split along the triples `uvns = core_triple_v4 L N r x` that the
transformation of the marked list produces, and the last face made final.

* `Tame.subdivFace0Alt2`, `Tame.subdivFaceFinal2`, `tripleData`, `coreTriple`: the definitions
  (`tame/tame_defs2.hl`, `tame/reduction3.hl`);
* `GenerateNonfinalPolygon`: the statement that is left, the hypothesis of
  `generateNonfinalPolygon_reduction`.  Not proved here;
* `final_mem_ntrans` (`ntrans_final_list`): a final loop stays in the family;
* `generatePolygonReduction_of_nonfinal`: `GeneratePolygonReduction` from
  `GenerateNonfinalPolygon` and `TransformAssumption`;
* `reduction_nonfinal`: `RestrictedHypermapsArePlanegraphs` from the same two.
-/
import KeplerSample.Reduction1

namespace Tame

/-- `subdivFace0_alt2`. -/
def subdivFace0Alt2 : Graph → Face → Nat → List (Nat × Nat × Nat) → Face × Graph
  | g, f, _, [] => (f, g)
  | g, f, n0, (u, v, n) :: rest =>
    subdivFace0Alt2 (splitFace g u v f (upt n0 (n0 + n))).2.2
      (splitFace g u v f (upt n0 (n0 + n))).2.1 (n + n0) rest

/-- `subdivFaceFinal2`. -/
def subdivFaceFinal2 (g : Graph) (f : Face) (uvns : List (Nat × Nat × Nat)) : Graph :=
  makeFaceFinal (subdivFace0Alt2 g f g.countVertices uvns).1
    (subdivFace0Alt2 g f g.countVertices uvns).2

/-- `subdivFace0_alt2_finals`. -/
theorem subdivFace0Alt2_finals : ∀ (uvns : List (Nat × Nat × Nat)) (g : Graph) (f : Face)
    (n0 : Nat), f ∈ g.faces → f.final = false →
    (subdivFace0Alt2 g f n0 uvns).2.finals = g.finals ∧
      (subdivFace0Alt2 g f n0 uvns).1 ∈ (subdivFace0Alt2 g f n0 uvns).2.faces ∧
      (subdivFace0Alt2 g f n0 uvns).1.final = false := by
  intro uvns
  induction uvns with
  | nil => intro g f n0 hf hn; exact ⟨rfl, hf, hn⟩
  | cons t rest ih =>
    obtain ⟨u, v, n⟩ := t
    intro g f n0 hf hn
    simp only [subdivFace0Alt2]
    have := ih _ _ (n + n0) (splitFace_snd_mem g u v hf (upt n0 (n0 + n)))
      (splitFace_snd_nonfinal g u v f _)
    rwa [splitFace_finals g u v hn] at this

theorem mem_finals_makeFaceFinal {f h : Face} {g : Graph} (hh : h ∈ (makeFaceFinal f g).finals) :
    h = f.setFinal ∨ h ∈ g.finals := by
  simp only [Graph.finals, makeFaceFinal, makeFaceFinalFaceList, List.mem_filter] at hh ⊢
  rcases mem_replace hh.1 with e | e
  · exact Or.inl (by simpa using e)
  · exact Or.inr ⟨e, hh.2⟩

/-- `subdivFaceFinal2_finals`. -/
theorem subdivFaceFinal2_finals {g : Graph} {f h : Face} (uvns : List (Nat × Nat × Nat))
    (hf : f ∈ g.faces) (hn : f.final = false) (hh : h ∈ (subdivFaceFinal2 g f uvns).finals) :
    h = (subdivFace0Alt2 g f g.countVertices uvns).1.setFinal ∨ h ∈ g.finals := by
  rcases mem_finals_makeFaceFinal hh with e | e
  · exact Or.inl e
  · rw [(subdivFace0Alt2_finals uvns g f g.countVertices hf hn).1] at e
    exact Or.inr e

end Tame

namespace Kepler.Sample
open Set Function

section defs
variable {β : Type} [DecidableEq β]

/-- `triple_data_v4`. -/
noncomputable def tripleData (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) : List ((β × β) × (β × β) × List (β × β)) :=
  (List.range (transformCount L N r x)).map fun i =>
    (ytrans L N r x i, ztrans L N r x i,
      Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i))

/-- `core_triple_v4`. -/
noncomputable def coreTriple (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) : List (β × β × ℕ) :=
  (tripleData L N r x).map fun t => (t.1.1, t.2.1.1, t.2.2.length)

end defs

/-- The hypothesis of `generateNonfinalPolygon_reduction`.  Not proved here. -/
def GenerateNonfinalPolygon : Prop :=
  ∀ (L : List (List ℕ)) (N N' : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (g' : Tame.Graph) (i : ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ uvns = coreTriple L N r x ∧
      g' = Tame.subdivFaceFinal2 g f uvns ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ k = transformCount L N r x ∧
      N' = ntrans L N r x k ∧ i = (findFace L x).length →
    listPairs (Tame.subdivFace0Alt2 g f g.countVertices uvns).1.vertices = rtrans L N r x k ∧
      Tame.fgraph g' = quotientList L N' ∧ goodFaces g' ∧
      {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧
      g' ∈ Tame.generatePolygon i v f g

section
variable {L : List (List ℕ)}

theorem transformList_final {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} (x : ℕ × ℕ)
    (h : FinalList L r) : transformList L x (N, r) = (N, r) := by
  unfold transformList
  simp only [h, ↓reduceIte]

/-- `ntrans_final_list`: a final loop of the family stays in the family. -/
theorem final_mem_ntrans (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x)
    {s : List (ℕ × ℕ)} (hs : s ∈ N) (hf : FinalList L s) (j : ℕ) : s ∈ ntrans L N r x j := by
  induction j with
  | zero => exact hs
  | succ j ih =>
    have e1 : ntrans L N r x (j + 1) =
        (transformList L x (ntrans L N r x j, rtrans L N r x j)).1 := by
      simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
    have e2 : rtrans L N r x (j + 1) =
        (transformList L x (ntrans L N r x j, rtrans L N r x j)).2 := by
      simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
    rw [e1]
    by_cases hfin : FinalList L (rtrans L N r x j)
    · rw [transformList_final x hfin]
      exact ih
    · have h' := AQIUNPP3 ta hg hn hm (j + 1)
      rw [e1, e2] at h'
      exact (trans_step hg (AQIUNPP3 ta hg hn hm j) hfin h').2.2 s ih
        fun e => hfin (e ▸ hf)

/-- The size of the face of a dart of a restricted list. -/
theorem face_size (hg : GoodList L) (hr : (hypermapOfList L).IsRestricted) {x : ℕ × ℕ}
    (hx : x ∈ dartsOfList L) :
    3 ≤ (findFace L x).length ∧ (findFace L x).length ≤ (L.map List.length).foldr max 0 := by
  obtain ⟨l, hl, a, rfl⟩ := (mem_darts hg).1 hx
  have h3 := hr.2.2.2.2.2.2.2.2 (pr l a) (by rw [(good_elms hg).1]; exact hx)
  rw [face_orbit hg hl a, faceDarts_ncard hg hl] at h3
  rw [findFace_pr hg hl a, listPairs_length]
  exact ⟨h3, foldr_max_le L l hl⟩

/-- `generatePolygon_explicit_reduction` and `generateNonfinalPolygon_reduction`. -/
theorem generatePolygonReduction_of_nonfinal
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    (gn : GenerateNonfinalPolygon) : GeneratePolygonReduction := by
  rintro L N N' g p fs f v k r x
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, hk, hN'⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := gn L N N' g p fs f v k r x _ _ _
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, rfl, rfl, hfs, hf, hv,
      hrx, hk, hN', rfl⟩
  have hxd : x ∈ dartsOfList L := (hmark.2.1.2.2.2.1 r hmark.2.2.1 x hmark.2.2.2.1).1
  obtain ⟨hs3, hsmax⟩ := face_size hg hr hxd
  have hne : g.nonFinals ≠ [] := by
    intro e
    apply hgf
    simp [Tame.Graph.final, e]
  have hfm : f ∈ g.nonFinals := by
    rw [hf, hfs]
    exact Tame.minimalFace_mem hne
  refine ⟨_, (findFace L x).length, ⟨fun h hh => ?_, h2⟩, hs3, ?_, h3, h4, h5⟩
  · rcases Tame.subdivFaceFinal2_finals _ (Tame.nonFinals_mem hfm) (Tame.nonFinals_final hfm) hh
      with e | e
    · have ev : h.vertices =
          (Tame.subdivFace0Alt2 g f g.countVertices (coreTriple L N r x)).1.vertices := by
        rw [e]
        rfl
      rw [ev, h1, hN', hk]
      exact ⟨(AQIUNPP3 (ta L hg hn) hg hn hmark _).2.2.1,
        final_list_transform_count (ta L hg hn) hg hn hmark⟩
    · obtain ⟨hN, hfin⟩ := hmatch.1 h e
      rw [hN']
      exact ⟨final_mem_ntrans (ta L hg hn) hg hn hmark hN hfin k, hfin⟩
  · rw [hp]
    unfold Tame.maxGon
    omega

/-- `restricted_hypermaps_are_planegraphs_v4` from `GenerateNonfinalPolygon` and
`TransformAssumption` for good lists. -/
theorem reduction_nonfinal (gn : GenerateNonfinalPolygon)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction1 (generatePolygonReduction_of_nonfinal ta gn) ta

end

end Kepler.Sample
