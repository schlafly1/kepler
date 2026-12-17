/-
Sample port, stage 19 of `restricted_hypermaps_are_planegraphs_v4`: the faces of the graph
after one more step of the transformation are the quotient list
(`fgraph_quotient_list_transform` of `tame/reduction3.hl`), from the core of the new loop that
is added at the end of the normal list.

* `map_replace`: `MAP` and `replace`;
* `map_nodup_of_flatten`, `quotient_nodup`: the cores of the loops of a normal list are
  distinct;
* `transformList_split`: `transform_list` for a loop that is not final;
* `MainStepS`: the conclusion that is left: the core of the first part of `split_normal_list`
  is the list of the vertices of the first face of `splitFace`.  Not proved here;
* `q_of_s`, `reduction_S`.
-/
import KeplerSample.CoreStep

namespace Kepler.Sample
open Set Function

theorem map_replace {α β : Type} [DecidableEq α] [DecidableEq β] (φ : α → β) (a : α)
    (ys : List α) : ∀ as : List α, (as.map φ).Nodup → a ∈ as →
      (Tame.replace a ys as).map φ = Tame.replace (φ a) (ys.map φ) (as.map φ) := by
  intro as
  induction as with
  | nil =>
    intro _ h
    cases h
  | cons z zs ih =>
    intro hn ha
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases e : z = a
    · simp [Tame.replace, e]
    · have ha' : a ∈ zs := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm e
        · exact h
      have e' : φ z ≠ φ a := fun h => hn.1 (h ▸ List.mem_map_of_mem ha')
      simp only [Tame.replace, List.map_cons, e, e', ↓reduceIte]
      rw [ih hn.2 ha']

theorem map_nodup_of_flatten {α β : Type} (φ : List α → β) (w : List α → α) :
    ∀ N : List (List α), N.flatten.Nodup → (∀ s ∈ N, w s ∈ s) →
      (∀ s ∈ N, ∀ s' ∈ N, φ s = φ s' → w s = w s') → (N.map φ).Nodup := by
  intro N
  induction N with
  | nil =>
    intro _ _ _
    exact List.nodup_nil
  | cons s M ih =>
    intro hn hw hφ
    rw [List.flatten_cons, List.nodup_append] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hn.2.1 (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      fun t ht t' ht' => hφ t (List.mem_cons_of_mem _ ht) t' (List.mem_cons_of_mem _ ht')⟩
    obtain ⟨s', hs', e⟩ := List.mem_map.1 hm
    have ew := hφ s List.mem_cons_self s' (List.mem_cons_of_mem _ hs') e.symm
    have h1 : w s ∈ s := hw s List.mem_cons_self
    have h2 : w s ∈ M.flatten :=
      List.mem_flatten.2 ⟨s', hs', ew ▸ hw s' (List.mem_cons_of_mem _ hs')⟩
    exact hn.2.2 _ h1 _ h2 rfl

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

/-- The cores of the loops of a normal list are distinct. -/
theorem quotient_nodup (hg : GoodList L) (hnorm : NormalList L N) :
    (quotientList L N).Nodup := by
  refine map_nodup_of_flatten (core L)
    (fun s => (lastsA (fList L ∘ eList) s).headD default) N hnorm.1 (fun s hs => ?_)
    fun s hs s' hs' e => ?_
  · show (lastsA (fList L ∘ eList) s).headD default ∈ s
    have hm := lasts_last (fList L ∘ eList) s (hnorm.2.1 s hs)
    have hsub := (lasts_sublist (fList L ∘ eList) s).subset
    cases hl : lastsA (fList L ∘ eList) s with
    | nil =>
      rw [hl] at hm
      cases hm
    | cons a t =>
      rw [hl] at hsub
      exact hsub List.mem_cons_self
  · show (lastsA (fList L ∘ eList) s).headD default = (lastsA (fList L ∘ eList) s').headD default
    rw [← core_pairs hg hnorm hs, ← core_pairs hg hnorm hs', e]

theorem transformList_split {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hnf : ¬ FinalList L r) :
    transformList L x (N, r) =
      (Tame.replace r [(splitNormalList L r (findFace L (lY L r x)) (lY L r x)
          (prevEl r (lZ L N r x))).2] N ++
        [(splitNormalList L r (findFace L (lY L r x)) (lY L r x) (prevEl r (lZ L N r x))).1],
        (splitNormalList L r (findFace L (lY L r x)) (lY L r x) (prevEl r (lZ L N r x))).2) := by
  unfold transformList
  simp only [hnf, ↓reduceIte]

end

/-- The conclusion of the induction step of `main_induction` that is left: the core of the new
loop at the end of the normal list is the list of the vertices of the new face at the end of
the list of faces.  Not proved here. -/
def MainStepS : Prop :=
  ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    MainHyp L N g p fs f v r x → i + 1 ≤ transformCount L N r x →
    MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2 →
    Tame.WInv (nfgtrans g f g.countVertices L N r x i).2 →
    (nfgtrans g f g.countVertices L N r x i).1 ∈
      (nfgtrans g f g.countVertices L N r x i).2.faces →
    core L (splitNormalList L (rtrans L N r x i) (findFace L (ytrans L N r x i))
        (ytrans L N r x i) (prevEl (rtrans L N r x i) (ztrans L N r x i))).1 =
      (Tame.splitFace (nfgtrans g f g.countVertices L N r x i).2 (ytrans L N r x i).1
        (ztrans L N r x i).1 (nfgtrans g f g.countVertices L N r x i).1
        (Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
          ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
            (Tame.between (findFace L x) (ytrans L N r x i)
              (ztrans L N r x i)).length))).1.vertices

/-- `fgraph_quotient_list_transform`, from `MainStepS`. -/
theorem q_of_s (k10 : AssumptionSetK10) (s : MainStepS)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    MainStepQ := by
  intro i L N g p fs f v r x h hle hi hW hfi
  have hs := s i L N g p fs f v r x h hle hi hW hfi
  have hcs := core_step k10 ta h hle hi hW hfi
  obtain ⟨hg, hn, -, -, hmark, -⟩ := id h
  have hmi := AQIUNPP3 (ta L hg hn) hg hn hmark i
  have hnfi : ¬ FinalList L (rtrans L N r x i) := by
    intro hfin
    have : transformCount L N r x ≤ i := Nat.sInf_le hfin
    omega
  have hTs : transformList L x (ntrans L N r x i, rtrans L N r x i) =
      (Tame.replace (rtrans L N r x i) [(splitNormalList L (rtrans L N r x i)
          (findFace L (ytrans L N r x i)) (ytrans L N r x i)
          (prevEl (rtrans L N r x i) (ztrans L N r x i))).2] (ntrans L N r x i) ++
        [(splitNormalList L (rtrans L N r x i) (findFace L (ytrans L N r x i))
          (ytrans L N r x i) (prevEl (rtrans L N r x i) (ztrans L N r x i))).1],
        (splitNormalList L (rtrans L N r x i) (findFace L (ytrans L N r x i))
          (ytrans L N r x i) (prevEl (rtrans L N r x i) (ztrans L N r x i))).2) :=
    transformList_split hnfi
  have e1 : ntrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have e2 : rtrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  rw [hTs] at e1 e2
  rw [e2] at hcs
  rw [nfgtrans_succ g f (by omega)] at hcs ⊢
  obtain ⟨-, hnormi, hrNi, -⟩ := hmi
  have hnd2 : ((ntrans L N r x i).map (core L)).Nodup := quotient_nodup hg hnormi
  have c1 : (nfgtrans g f g.countVertices L N r x i).2.faces.map (fun f => f.vertices) =
      (ntrans L N r x i).map (core L) := hi.1
  have c6 := hi.2.2.2.2.2
  have hnd1 : ((nfgtrans g f g.countVertices L N r x i).2.faces.map
      (fun f => f.vertices)).Nodup := by
    rw [c1]
    exact hnd2
  generalize hSF : Tame.splitFace (nfgtrans g f g.countVertices L N r x i).2
    (ytrans L N r x i).1 (ztrans L N r x i).1 (nfgtrans g f g.countVertices L N r x i).1
    (Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
      ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length)) = SF
    at hs hcs ⊢
  have hfaces : SF.2.2.faces =
      Tame.replace (nfgtrans g f g.countVertices L N r x i).1 [SF.2.1]
        (nfgtrans g f g.countVertices L N r x i).2.faces ++ [SF.1] := by
    rw [← hSF, Tame.splitFace_eq _ _ _ _ _ _ _ rfl rfl]
  show SF.2.2.faces.map (fun f => f.vertices) = (ntrans L N r x (i + 1)).map (core L)
  rw [hfaces, e1, List.map_append, List.map_append, map_replace _ _ _ _ hnd1 hfi,
    map_replace _ _ _ _ hnd2 hrNi]
  simp only [List.map_cons, List.map_nil]
  rw [hs, hcs, c6, c1]

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`, `MainStepS` and
`TransformAssumption` for good lists. -/
theorem reduction_S (k10 : AssumptionSetK10) (s : MainStepS)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_Q k10 (q_of_s k10 s ta) ta

end Kepler.Sample
