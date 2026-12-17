/-
Sample port, stage 11 of `restricted_hypermaps_are_planegraphs_v4`: the reduction
`reduction_subdivFace2` of `tame/reduction3.hl`.

Four of the conditions on the list `vs = dest_triple_full (FST f) v uvns` are proved: it has at
least three entries, it starts with `v`, it ends with the vertex before `v`, and its vertices
are vertices of the face `f`.

* `Tame.between_sub`: the vertices between two vertices of a list are in the list;
* `dt_step`, `dt_head`, `dt_head_nil`, `dt_last`, `dt_mem`: `dest_triple0`
  (`hd_dest_triple0`, `last_dest_triple0`, `dest_triple0_mem`);
* `SubdivFaceReduction2`: the statement that is left, the hypothesis of
  `reduction_subdivFace2`.  Not proved here;
* `subdiv_of_subdiv2`: `SubdivFaceReduction` from `SubdivFaceReduction2` and
  `TransformAssumption`;
* `reduction_subdivFace2`: `RestrictedHypermapsArePlanegraphs` from the same two.
-/
import KeplerSample.TransOrder

namespace Tame

theorem splitAtRec_sub {α : Type} [DecidableEq α] (c : α) : ∀ (as bs : List α),
    (∀ x ∈ (splitAtRec c bs as).1, x ∈ bs ∨ x ∈ as) ∧ ∀ x ∈ (splitAtRec c bs as).2, x ∈ as := by
  intro as
  induction as with
  | nil => intro bs; exact ⟨fun x hx => Or.inl hx, fun x hx => hx⟩
  | cons a t ih =>
    intro bs
    by_cases h : a = c
    · subst h
      simp only [splitAtRec, ↓reduceIte]
      exact ⟨fun x hx => Or.inl hx, fun x hx => List.mem_cons_of_mem _ hx⟩
    · simp only [splitAtRec, h, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (bs ++ [a])
      refine ⟨fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩
      rcases h1 x hx with h3 | h3
      · rcases List.mem_append.1 h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (by rw [List.mem_singleton.1 h4]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h3)

theorem splitAt_sub {α : Type} [DecidableEq α] (c : α) (as : List α) :
    (∀ x ∈ (splitAt c as).1, x ∈ as) ∧ ∀ x ∈ (splitAt c as).2, x ∈ as := by
  obtain ⟨h1, h2⟩ := splitAtRec_sub c as []
  refine ⟨fun x hx => ?_, h2⟩
  rcases h1 x hx with h | h
  · cases h
  · exact h

/-- `betwn_mem`. -/
theorem between_sub {α : Type} [DecidableEq α] {vs : List α} {a b d : α}
    (h : d ∈ between vs a b) : d ∈ vs := by
  have e : splitAt a vs = ((splitAt a vs).1, (splitAt a vs).2) := rfl
  obtain ⟨h1, h2⟩ := splitAt_sub a vs
  unfold between at h
  rw [e] at h
  simp only [] at h
  split at h
  · exact h2 d ((splitAt_sub b _).1 d h)
  · rcases List.mem_append.1 h with h3 | h3
    · exact h2 d h3
    · exact h1 d ((splitAt_sub b _).1 d h3)

end Tame

namespace Kepler.Sample
open Set Function

/-! ### `dest_triple0` -/

theorem dt_step (f : List ℕ) (sofar : List (Option ℕ)) (u v n : ℕ) (uvns : List (ℕ × ℕ × ℕ)) :
    ∃ X : List (Option ℕ),
      destTriple0 f sofar ((u, v, n) :: uvns) = destTriple0 f (sofar ++ X ++ [some v]) uvns ∧
      (∀ a, some a ∈ X → a = u ∨ a ∈ Tame.between f ((sofar.getLastD none).getD 0) u) ∧
      (sofar = [] → ∃ X', X = some u :: X') := by
  by_cases h1 : sofar = []
  · refine ⟨[some u] ++ List.replicate n none, ?_, fun a ha => ?_, fun _ => ⟨_, rfl⟩⟩
    · subst h1
      simp [destTriple0]
    · left
      simpa using ha
  by_cases h2 : (sofar.getLastD none).getD 0 = u
  · refine ⟨List.replicate n none, ?_, fun a ha => ?_, fun h => absurd h h1⟩
    · simp only [destTriple0, h1, h2, ↓reduceIte, List.append_assoc]
    · simp at ha
  by_cases h3 : nextEl f ((sofar.getLastD none).getD 0) = u
  · refine ⟨[some u] ++ List.replicate n none, ?_, fun a ha => ?_, fun h => absurd h h1⟩
    · simp only [destTriple0, h1, h2, h3, ↓reduceIte, List.append_assoc]
    · left
      simpa using ha
  · refine ⟨(Tame.between f ((sofar.getLastD none).getD 0) u).map some ++ [some u] ++
      List.replicate n none, ?_, fun a ha => ?_, fun h => absurd h h1⟩
    · simp only [destTriple0, h1, h2, h3, ↓reduceIte, List.append_assoc]
    · simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_replicate,
        Option.some.injEq, reduceCtorEq, and_false, or_false, exists_eq_right] at ha
      rcases ha with h | h
      · exact Or.inr h
      · exact Or.inl h

/-- `hd_dest_triple0`. -/
theorem dt_head (f : List ℕ) : ∀ (uvns : List (ℕ × ℕ × ℕ)) (sofar : List (Option ℕ)),
    sofar ≠ [] → (destTriple0 f sofar uvns).head? = sofar.head? := by
  intro uvns
  induction uvns with
  | nil => intro sofar _; simp [destTriple0]
  | cons t rest ih =>
    intro sofar hs
    obtain ⟨u, v, n⟩ := t
    obtain ⟨X, e, -, -⟩ := dt_step f sofar u v n rest
    rw [e, ih _ (by simp), List.append_assoc, List.head?_append_of_ne_nil _ hs]

theorem dt_head_nil (f : List ℕ) (u v n : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    (destTriple0 f [] ((u, v, n) :: rest)).head? = some (some u) := by
  obtain ⟨X, e, -, h⟩ := dt_step f [] u v n rest
  obtain ⟨X', rfl⟩ := h rfl
  rw [e, dt_head f rest _ (by simp)]
  rfl

/-- `last_dest_triple0`. -/
theorem dt_last (f : List ℕ) : ∀ (uvns : List (ℕ × ℕ × ℕ)) (sofar : List (Option ℕ)),
    uvns ≠ [] →
    (destTriple0 f sofar uvns).getLast? = some (some (uvns.getLastD (0, 0, 0)).2.1) := by
  intro uvns
  induction uvns with
  | nil => intro _ h; exact absurd rfl h
  | cons t rest ih =>
    intro sofar _
    obtain ⟨u, v, n⟩ := t
    obtain ⟨X, e, -, -⟩ := dt_step f sofar u v n rest
    rw [e]
    cases rest with
    | nil =>
      have e2 : destTriple0 f (sofar ++ X ++ [some v]) [] = sofar ++ X ++ [some v] := by
        simp [destTriple0]
      rw [e2, List.getLast?_concat]
      rfl
    | cons t2 rest2 =>
      rw [ih _ (by simp)]
      rfl

/-- `dest_triple0_mem`. -/
theorem dt_mem (f : List ℕ) : ∀ (uvns : List (ℕ × ℕ × ℕ)) (sofar : List (Option ℕ)),
    (∀ a, some a ∈ sofar → a ∈ f) → (∀ t ∈ uvns, t.1 ∈ f ∧ t.2.1 ∈ f) →
    ∀ a, some a ∈ destTriple0 f sofar uvns → a ∈ f := by
  intro uvns
  induction uvns with
  | nil =>
    intro sofar hs _ a ha
    have e : destTriple0 f sofar [] = sofar := by simp [destTriple0]
    rw [e] at ha
    exact hs a ha
  | cons t rest ih =>
    intro sofar hs ht a ha
    obtain ⟨u, v, n⟩ := t
    obtain ⟨X, e, hX, -⟩ := dt_step f sofar u v n rest
    rw [e] at ha
    have htu := ht (u, v, n) List.mem_cons_self
    refine ih _ (fun b hb => ?_) (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) a ha
    simp only [List.mem_append, List.mem_singleton, Option.some.injEq] at hb
    rcases hb with (h | h) | h
    · exact hs b h
    · rcases hX b h with h2 | h2
      · rw [h2]
        exact htu.1
      · exact Tame.between_sub h2
    · rw [h]
      exact htu.2

theorem head_app {α : Type} {l m : List α} {a : α} (h : l.head? = some a) :
    (l ++ m).head? = some a := by
  cases l with
  | nil => cases h
  | cons b t => exact h

theorem last_app {α : Type} {l m : List α} {a : α} (h : l.getLast? = some a) :
    (m ++ l).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

/-! ### The reduction -/

/-- The hypothesis of `reduction_subdivFace2`.  Not proved here. -/
def SubdivFaceReduction2 : Prop :=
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
      {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧
      (∀ (j : ℕ) (h : j + 1 < vs'.length),
        indexf v vs'[j] f.vertices < indexf v vs'[j + 1] f.vertices) ∧
      i = vs.length ∧
      (∀ (j a b : ℕ), vs[j]? = some (some a) → vs[j + 1]? = some (some b) →
        (a, b) ∈ listOfDarts (Tame.fgraph g) → (a, b) ∈ listPairs f.vertices) ∧
      Tame.subdivFace g f vs = g' ∧
      listPairs (Tame.subdivFace0Alt2 g f g.countVertices uvns).1.vertices = rtrans L N r x k

/-- `reduction_subdivFace2`, as a statement about `SubdivFaceReduction`. -/
theorem subdiv_of_subdiv2
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    (sr : SubdivFaceReduction2) : SubdivFaceReduction := by
  rintro L N N' g p fs f v k r x uvns g' i vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hg', hk, hN', hi⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := sr L N N' g p fs f v k r x uvns g' i vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hg', hk, hN', hi⟩
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hnorm : NormalList L N := hmark.2.1
  have hu : ∀ l ∈ quotientList L N, l.Nodup := hmark.2.2.2.2.1.1
  have hfF : f = Tame.minimalFace g.nonFinals := by rw [hf, hfs]
  have hcore : core L r = f.vertices := by
    rw [hfF]
    exact minimalFace_core hg hnorm hend hgf hmatch hu hrx
  have hne : g.nonFinals ≠ [] := by
    intro e
    apply hgf
    simp [Tame.Graph.final, e]
  have hFQ : f.vertices ∈ quotientList L N := by
    rw [← hmatch.2, hfF]
    exact List.mem_map_of_mem (Tame.nonFinals_mem (Tame.minimalFace_mem hne))
  have hFn := hu _ hFQ
  have hFne : f.vertices ≠ [] := (good_list_quotient hnorm hend hg).2.1 _ hFQ
  have hvF : v ∈ f.vertices := by
    rw [hv]
    exact Tame.minimalVertex_mem hFne
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hmark.2.2.1 x hmark.2.2.2.1).1
  have hlen : uvns.length = transformCount L N r x := by
    rw [huv]
    simp [coreTriple, tripleData]
  have hcnt : transformCount L N r x ≠ 0 := by
    intro e
    have := final_list_transform_count (ta L hg hn) hg hn hmark
    rw [e] at this
    exact hnf this
  have htri : ∀ t ∈ uvns, t.1 ∈ f.vertices ∧ t.2.1 ∈ f.vertices := by
    intro t ht
    rw [huv] at ht
    rw [← hcore]
    exact coreTriple_mem (ta L hg hn) hg hn hmark ht
  cases huvns : uvns with
  | nil =>
    rw [huvns] at hlen
    exact absurd hlen.symm hcnt
  | cons t0 rest =>
    obtain ⟨u, w, n⟩ := t0
    have hD1 : (destTriple0 f.vertices [] uvns).head? = some (some u) := by
      rw [huvns]
      exact dt_head_nil _ u w n rest
    have hD2 : (destTriple0 f.vertices [] uvns).getLast? =
        some (some (uvns.getLastD (0, 0, 0)).2.1) :=
      dt_last _ uvns [] (by rw [huvns]; simp)
    have evs : vs = (if v = u then [] else some v :: (Tame.between f.vertices v u).map some) ++
        destTriple0 f.vertices [] uvns ++
        (if (uvns.getLastD (0, 0, 0)).2.1 = prevEl f.vertices v then []
          else (Tame.between f.vertices (uvns.getLastD (0, 0, 0)).2.1
            (prevEl f.vertices v)).map some ++ [some (prevEl f.vertices v)]) := by
      rw [hvs]
      unfold destTripleFull
      rw [huvns]
      rfl
    have h3 : 3 ≤ vs.length := by
      rw [← c5, hi]
      exact (face_size hg hr hxd).1
    have hhead : vs.head? = some (some v) := by
      rw [evs]
      by_cases h : v = u
      · simp only [h, ↓reduceIte, List.nil_append]
        exact head_app hD1
      · simp only [h, ↓reduceIte]
        rfl
    have hlast : vs.getLast? = some (some (prevEl f.vertices v)) := by
      rw [evs]
      by_cases h : (uvns.getLastD (0, 0, 0)).2.1 = prevEl f.vertices v
      · rw [h] at hD2
        simp only [h, ↓reduceIte, List.append_nil]
        exact last_app hD2
      · simp only [h, ↓reduceIte]
        rw [← List.append_assoc, List.getLast?_concat]
    have hall : ∀ t ∈ vs', t ∈ f.vertices := by
      intro t ht
      rw [hvs'] at ht
      have ht' : some t ∈ vs := by simpa using ht
      rw [evs] at ht'
      simp only [List.mem_append] at ht'
      rcases ht' with (h | h) | h
      · split at h
        · cases h
        · rcases List.mem_cons.1 h with h2 | h2
          · rw [Option.some.inj h2]
            exact hvF
          · obtain ⟨a, ha, e⟩ := List.mem_map.1 h2
            rw [← Option.some.inj e]
            exact Tame.between_sub ha
      · exact dt_mem _ uvns [] (fun a ha => by cases ha) htri t h
      · split at h
        · cases h
        · rcases List.mem_append.1 h with h2 | h2
          · obtain ⟨a, ha, e⟩ := List.mem_map.1 h2
            rw [← Option.some.inj e]
            exact Tame.between_sub ha
          · rw [Option.some.inj (List.mem_singleton.1 h2)]
            exact prevEl_mem hFn hvF
    rw [huvns] at c8
    exact ⟨c1, c2, c3, h3, hhead, hlast, hall, c4, c5, c6, c7, c8⟩

/-- `restricted_hypermaps_are_planegraphs_v4` from `SubdivFaceReduction2` and
`TransformAssumption` for good lists. -/
theorem reduction_subdivFace2 (sr : SubdivFaceReduction2)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_subdivFace (subdiv_of_subdiv2 ta sr) ta

end Kepler.Sample
