/-
Sample port, stage 14 of `restricted_hypermaps_are_planegraphs_v4`: the reduction `reduction_D`
of `tame/reduction3.hl`.

The hypothesis is now stated for the face and the graph after `k` steps of `subdivFace0_alt2`
(`nfgtrans'`), and for `b_nfgtrans0`, the function `subdivFace0_beta` run on the middle part
`dest_triple0` of the list `vs`.  The parts of `vs` before and after the middle part are dealt
with here.  `assumption_set3` is replaced by the longer `assumption_setK10`.

* `Tame.beta_append`, `beta_chain`, `beta_between` (`subdiv_single_step_betwn`),
  `beta_initial` (`subdiv_single_step_initial_seg`), `beta_final`
  (`subdiv_single_step_final_seg`), `beta_full` (`b_nfgtransk`);
* `nfgtrans` (`SND` of `nfgtrans'`), `batch0`, `bNfgtrans0` (`b_nfgtrans0`);
* `AssumptionSetK10`: `assumption_setK10`.  Not proved here;
* `assumptionSet3_of_K10` (`assumption_set3_assumption_setK10`);
* `SubdivFaceReduction6`: the second hypothesis of `reduction_D`.  Not proved here;
* `subdiv5_of_subdiv6`, `reduction_D`.

Flyspeck's `subdiv_single_step`, `subdiv_triple_step` and `dest_triple0_step` are steps of
folds; here the recursive functions `subdivFace0Beta`, `subdivFace0Alt2` and `destTriple0` are
used directly, on the first `i` triples.  As in `ReductionBC`, the conclusion on the length of
`faceListAt` is left out.
-/
import KeplerSample.ReductionBC

namespace Tame

/-- `Seq.foldl_cat` for `subdivFace0_beta`. -/
theorem beta_append : ∀ (l1 : List (Option Nat)) (g : Graph) (f : Face) (uo : Option Nat)
    (n : Nat) (l2 : List (Option Nat)),
    subdivFace0Beta g f uo n (l1 ++ l2) =
      subdivFace0Beta (subdivFace0Beta g f uo n l1).2.2 (subdivFace0Beta g f uo n l1).2.1
        (subdivFace0Beta g f uo n l1).1.1 (subdivFace0Beta g f uo n l1).1.2 l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro g f uo n l2
    simp only [List.nil_append, subdivFace0Beta]
  | cons vo vos ih =>
    intro g f uo n l2
    cases uo with
    | none =>
      simp only [List.cons_append, subdivFace0Beta]
      exact ih _ _ _ _ _
    | some u =>
      cases vo with
      | none =>
        simp only [List.cons_append, subdivFace0Beta]
        exact ih _ _ _ _ _
      | some v =>
        by_cases h : nextVertex f u = v ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := h
          simp only [List.cons_append, subdivFace0Beta, and_self, ↓reduceIte]
          exact ih _ _ _ _ _
        · simp only [List.cons_append, subdivFace0Beta, h, ↓reduceIte]
          exact ih _ _ _ _ _

end Tame

namespace Kepler.Sample
open Set Function

/-! ### `subdivFace0_beta` on vertices of the face in a row -/

theorem beta_chain {f : Tame.Face} (hn : f.vertices.Nodup) (g : Tame.Graph) :
    ∀ (l : List ℕ) (u : ℕ), u ∈ f.vertices →
    (∀ k < l.length, l[k]? = some ((nextEl f.vertices)^[k + 1] u)) →
    Tame.subdivFace0Beta g f (some u) 0 (l.map some) =
      ((some ((nextEl f.vertices)^[l.length] u), 0), f, g) := by
  intro l
  induction l with
  | nil =>
    intro u _ _
    simp only [List.map_nil, Tame.subdivFace0Beta]
    rfl
  | cons c t ih =>
    intro u hu h
    have h0 := h 0 (Nat.succ_pos _)
    rw [List.getElem?_cons_zero] at h0
    have hc : c = nextEl f.vertices u := Option.some.inj h0
    have e : Tame.subdivFace0Beta g f (some u) 0 (List.map some (c :: t)) =
        Tame.subdivFace0Beta g f (some c) 0 (t.map some) := by
      simp only [List.map_cons, Tame.subdivFace0Beta, nextVertex_eq_nextEl hn hu, hc, and_self,
        ↓reduceIte]
    rw [e, ih c (hc ▸ nextEl_mem hn hu) (fun k hk => by
      have h1 := h (k + 1) (Nat.succ_lt_succ hk)
      rw [List.getElem?_cons_succ] at h1
      rw [h1, hc]
      rw [iterate_succ_apply])]
    rw [hc]
    rw [List.length_cons, iterate_succ_apply]

/-- `subdiv_single_step_betwn`. -/
theorem beta_between {f : Tame.Face} (hn : f.vertices.Nodup) (g : Tame.Graph) {u v : ℕ}
    (hu : u ∈ f.vertices) (hv : v ∈ f.vertices) (hne : u ≠ v) :
    Tame.subdivFace0Beta g f (some u) 0 ((Tame.between f.vertices u v).map some) =
      ((some (prevEl f.vertices v), 0), f, g) := by
  obtain ⟨l, m, hrot, hG⟩ := split_form hn hu hv (Ne.symm hne)
  rw [Tame.between_of_rot hn hrot]
  have hlen : f.vertices.length = l.length + m.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hch : ∀ k < l.length, l[k]? = some ((nextEl f.vertices)^[k + 1] u) := by
    intro k hk
    have h1 := hG (k + 1) (by omega)
    have h2 : (u :: (l ++ v :: m))[k + 1]? = l[k]? := by
      simp [List.getElem?_append_left hk]
    rw [h2] at h1
    exact h1
  have hv' : (nextEl f.vertices)^[l.length + 1] u = v := by
    have h1 := hG (l.length + 1) (by omega)
    have h2 : (u :: (l ++ v :: m))[l.length + 1]? = some v := by simp
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  rw [beta_chain hn g l u hu hch]
  have e : prevEl f.vertices v = (nextEl f.vertices)^[l.length] u :=
    nextEl_inj hn (prevEl_mem hn hv) (nextEl_iter_mem hn hu _)
      ((nextEl_prevEl hn hv).trans (hv'.symm.trans (iterate_succ_apply' _ _ _)))
  rw [e]

/-- `subdiv_single_step_initial_seg`. -/
theorem beta_initial {f : Tame.Face} (hn : f.vertices.Nodup) (g : Tame.Graph) {v0 u : ℕ}
    (hv0 : v0 ∈ f.vertices) (hu : u ∈ f.vertices) :
    Tame.subdivFace0Beta g f none 0
        (if v0 = u then [] else some v0 :: (Tame.between f.vertices v0 u).map some) =
      ((if v0 = u then none else some (prevEl f.vertices u), 0), f, g) := by
  by_cases h : v0 = u
  · simp only [h, ↓reduceIte, Tame.subdivFace0Beta]
  · simp only [h, ↓reduceIte]
    have e : Tame.subdivFace0Beta g f none 0
        (some v0 :: (Tame.between f.vertices v0 u).map some) =
        Tame.subdivFace0Beta g f (some v0) 0 ((Tame.between f.vertices v0 u).map some) := by
      simp only [Tame.subdivFace0Beta]
    rw [e]
    exact beta_between hn g hv0 hu h

/-- `subdiv_single_step_final_seg`. -/
theorem beta_final {f : Tame.Face} (hn : f.vertices.Nodup) (g : Tame.Graph) {v' u0 : ℕ}
    (hv' : v' ∈ f.vertices) (hu0 : u0 ∈ f.vertices) :
    Tame.subdivFace0Beta g f (some v') 0
        (if v' = u0 then [] else (Tame.between f.vertices v' u0).map some ++ [some u0]) =
      ((some u0, 0), f, g) := by
  by_cases h : v' = u0
  · simp only [h, ↓reduceIte, Tame.subdivFace0Beta]
  · simp only [h, ↓reduceIte]
    rw [Tame.beta_append, beta_between hn g hv' hu0 h]
    simp only [Tame.subdivFace0Beta, nextVertex_eq_nextEl hn (prevEl_mem hn hu0),
      nextEl_prevEl hn hu0, and_self, ↓reduceIte]

/-- `b_nfgtransk`: `subdivFace0_beta` on the list `dest_triple_full`, from its value on the
middle part `dest_triple0`. -/
theorem beta_full {f f0 : Tame.Face} {g g0 : Tame.Graph} (hn : f.vertices.Nodup) {v u v' : ℕ}
    {uvns : List (ℕ × ℕ × ℕ)} (hv : v ∈ f.vertices) (hu : u ∈ f.vertices)
    (hhead : (uvns.headD (0, 0, 0)).1 = u) (hlast : (uvns.getLastD (0, 0, 0)).2.1 = v')
    (hmid : Tame.subdivFace0Beta g f (if v = u then none else some (prevEl f.vertices u)) 0
      (destTriple0 f.vertices [] uvns) = ((some v', 0), f0, g0))
    (hn0 : f0.vertices.Nodup) (h1 : prevEl f.vertices v ∈ f0.vertices) (h2 : v' ∈ f0.vertices)
    (h3 : v' ≠ prevEl f.vertices v → Tame.between f0.vertices v' (prevEl f.vertices v) =
      Tame.between f.vertices v' (prevEl f.vertices v)) :
    (Tame.subdivFace0Beta g f none 0 (destTripleFull f.vertices v uvns)).2 = (f0, g0) := by
  have e : (if v' = prevEl f.vertices v then ([] : List (Option ℕ))
      else (Tame.between f.vertices v' (prevEl f.vertices v)).map some ++
        [some (prevEl f.vertices v)]) =
      (if v' = prevEl f.vertices v then []
      else (Tame.between f0.vertices v' (prevEl f.vertices v)).map some ++
        [some (prevEl f.vertices v)]) := by
    by_cases h : v' = prevEl f.vertices v
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [h3 h]
  rw [dtf_eq, hhead, hlast, e, Tame.beta_append, Tame.beta_append, beta_initial hn g hv hu]
  dsimp only
  rw [hmid]
  dsimp only
  rw [beta_final hn0 g0 h2 h1]

/-! ### The graphs after `i` steps -/

/-- `SND (nfgtrans' (n0,f,g) L N r x i)`. -/
noncomputable def nfgtrans (g : Tame.Graph) (f : Tame.Face) (n0 : ℕ) (L : List (List ℕ))
    (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (i : ℕ) : Tame.Face × Tame.Graph :=
  Tame.subdivFace0Alt2 g f n0 ((coreTriple L N r x).take i)

/-- `batch0`. -/
noncomputable def batch0 (f0 : List ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ)))
    (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (i : ℕ) : List (Option ℕ) :=
  destTriple0 f0 [] ((coreTriple L N r x).take i)

/-- `b_nfgtrans0`. -/
noncomputable def bNfgtrans0 (f0 : Tame.Face) (g : Tame.Graph) (L : List (List ℕ))
    (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (i : ℕ) :
    (Option ℕ × ℕ) × Tame.Face × Tame.Graph :=
  Tame.subdivFace0Beta g f0
    (if (nextEl (findFace L x) x).1 = (ytrans L N r x 0).1 then none
      else some (prevEl f0.vertices (ytrans L N r x 0).1)) 0
    (batch0 f0.vertices L N r x i)

theorem coreTriple_length (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) : (coreTriple L N r x).length = transformCount L N r x := by
  rw [coreTriple_eq, List.length_map, List.length_range]

theorem coreTriple_take (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) : (coreTriple L N r x).take (transformCount L N r x) = coreTriple L N r x :=
  List.take_of_length_le (Nat.le_of_eq (coreTriple_length L N r x))

theorem coreTriple_head {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (h : 0 < transformCount L N r x) :
    ((coreTriple L N r x).headD (0, 0, 0)).1 = (ytrans L N r x 0).1 := by
  obtain ⟨k', hk'⟩ : ∃ k', transformCount L N r x = k' + 1 :=
    ⟨transformCount L N r x - 1, by omega⟩
  rw [coreTriple_eq, hk', List.range_succ_eq_map]
  rfl

theorem coreTriple_last {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (h : 0 < transformCount L N r x) :
    ((coreTriple L N r x).getLastD (0, 0, 0)).2.1 =
      (ztrans L N r x (transformCount L N r x - 1)).1 := by
  obtain ⟨k', hk'⟩ : ∃ k', transformCount L N r x = k' + 1 :=
    ⟨transformCount L N r x - 1, by omega⟩
  rw [coreTriple_eq, hk', List.range_succ, List.map_append, List.map_singleton,
    List.getLastD_concat, Nat.add_sub_cancel]

/-- `assumption_setK10`.  Not proved here. -/
def AssumptionSetK10 : Prop :=
  ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (k : ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (vs : List (Option ℕ)) (vs' : List ℕ) (fx : List (ℕ × ℕ))
    (v : ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ ElementPre L N ∧
      NewvertexPrepped L N r x ∧ MarkedList L N r x ∧ ¬ FinalList L r ∧
      coreTriple L N r x = uvns ∧ destTripleFull (core L r) v uvns = vs ∧
      vs.filterMap id = vs' ∧ transformCount L N r x = k ∧ findFace L x = fx ∧
      (prevEl (core L r) v, v) = x →
    (core L (rtrans L N r x k)).Nodup ∧ x.1 ∈ core L (rtrans L N r x k) ∧
      (ztrans L N r x (k - 1)).1 ∈ core L (rtrans L N r x k) ∧
      ((ztrans L N r x (k - 1)).1 ≠ x.1 →
        Tame.between (core L (rtrans L N r x k)) (ztrans L N r x (k - 1)).1 x.1 =
          Tame.between (core L r) (ztrans L N r x (k - 1)).1 x.1) ∧
      (∀ i < k, List.range' ((ntrans L N r x i).flatten.map Prod.fst).dedup.length
          (Tame.between fx (ytrans L N r x i) (ztrans L N r x i)).length =
        (Tame.between fx (ytrans L N r x i) (ztrans L N r x i)).map Prod.fst) ∧
      (∀ i < k, (prevEl (core L (rtrans L N r x i)) v, v) = x) ∧
      (core L r).Nodup ∧
      ¬ (nextEl (core L r) (ytrans L N r x 0).1 = (ztrans L N r x 0).1 ∧
        (Tame.between fx (ytrans L N r x 0) (ztrans L N r x 0)).length = 0) ∧
      (∀ i < transformCount L N r x, (ytrans L N r x i).1 ∈ core L r) ∧
      (∀ i < transformCount L N r x, (ztrans L N r x i).1 ∈ core L r) ∧
      (∀ i, 0 < i ∧ i < transformCount L N r x →
        (core L (rtrans L N r x i)).Nodup ∧
        ¬ (nextEl (core L (rtrans L N r x i)) (ytrans L N r x i).1 = (ztrans L N r x i).1 ∧
          (Tame.between fx (ytrans L N r x i) (ztrans L N r x i)).length = 0) ∧
        ((ztrans L N r x (i - 1)).1 ≠ (ytrans L N r x i).1 →
          Tame.between (core L r) (ztrans L N r x (i - 1)).1 (ytrans L N r x i).1 =
            Tame.between (core L (rtrans L N r x i)) (ztrans L N r x (i - 1)).1
              (ytrans L N r x i).1) ∧
        (nextEl (core L (rtrans L N r x i)) (ztrans L N r x (i - 1)).1 = (ytrans L N r x i).1 ↔
          nextEl (core L r) (ztrans L N r x (i - 1)).1 = (ytrans L N r x i).1) ∧
        (∀ i < transformCount L N r x, (ytrans L N r x i).1 ∈ core L r) ∧
        (∀ i < transformCount L N r x, (ztrans L N r x i).1 ∈ core L r) ∧
        (∀ i' < transformCount L N r x, (ytrans L N r x i').1 ∈ core L (rtrans L N r x i)) ∧
        (∀ i' < transformCount L N r x, (ztrans L N r x i').1 ∈ core L (rtrans L N r x i))) ∧
      (prevEl r (ztrans L N r x 0)).1 = (ztrans L N r x 0).1 ∧
      {i | i ∈ (ntrans L N r x 1).flatten.map Prod.fst} \ {i | i ∈ N.flatten.map Prod.fst} =
        {i | i ∈ (Tame.between fx (ytrans L N r x 0) (ztrans L N r x 0)).map Prod.fst} ∧
      (∀ i ∈ N.flatten.map Prod.fst,
        i ∉ (Tame.between fx (ytrans L N r x 0) (ztrans L N r x 0)).map Prod.fst) ∧
      (ytrans L N r x 0).1 ≠ (ztrans L N r x 0).1 ∧
      (core L (splitNormalList L r fx (ytrans L N r x 0) (prevEl r (ztrans L N r x 0))).1 ∉
          quotientList L N ∧
        core L (splitNormalList L r fx (ytrans L N r x 0) (prevEl r (ztrans L N r x 0))).2 ∉
          quotientList L N) ∧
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

/-- `assumption_set3_assumption_setK10`. -/
theorem assumptionSet3_of_K10 (k10 : AssumptionSetK10) : AssumptionSet3 := by
  rintro L N r x k uvns vs vs' fx v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    k10 L N r x k uvns vs vs' fx v ⟨h1, h2, h3, h6, h4, h5, h7, h8, h9, h10, h11, h12, h13⟩
  exact h

/-- The second hypothesis of `reduction_D`.  Not proved here. -/
def SubdivFaceReduction6 : Prop :=
  ∀ (L : List (List ℕ)) (N Nk : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (uvns : List (ℕ × ℕ × ℕ)) (gk : Tame.Graph) (fk : Tame.Face),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ uvns = coreTriple L N r x ∧
      gk = (nfgtrans g f g.countVertices L N r x k).2 ∧
      fk = (nfgtrans g f g.countVertices L N r x k).1 ∧
      k = transformCount L N r x ∧ Nk = ntrans L N r x k →
    Tame.fgraph gk = quotientList L Nk ∧ goodFaces gk ∧
      {v | v ∈ gk.vertices} = elementsOfList (Tame.fgraph gk) ∧
      ((some (ztrans L N r x (k - 1)).1, 0) : Option ℕ × ℕ) = (bNfgtrans0 f g L N r x k).1 ∧
      (fk, gk) = (bNfgtrans0 f g L N r x k).2 ∧
      core L (rtrans L N r x k) = fk.vertices

/-- `reduction_D`, as a statement about `SubdivFaceReduction5`. -/
theorem subdiv5_of_subdiv6 (k10 : AssumptionSetK10) (sr : SubdivFaceReduction6) :
    SubdivFaceReduction5 := by
  rintro L N Nk g p fs f v k r x uvns gk fk vs vs'
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      hvs, hvs', hgk, hfk, hk, hNk⟩
  have hfull : nfgtrans g f g.countVertices L N r x k =
      Tame.subdivFace0Alt2 g f g.countVertices uvns := by
    unfold nfgtrans
    rw [hk, coreTriple_take, huv]
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := sr L N Nk g p fs f v k r x uvns gk fk
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, huv,
      by rw [hfull]; exact hgk, by rw [hfull]; exact hfk, hk, hNk⟩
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
  obtain ⟨k1, k2, k3, k4, -, -, k7, -, k9, -, -, -, -, -, -, -,
      -, a2, a3', -, -, -, -, -, -, -, -, a12, -, -, -, -, -, -, -, a20, a21, -, -, -, -, -⟩ :=
    k10 L N r x k uvns vs vs' (findFace L x) v
      ⟨hg, hn, hr, elementPre_of_marked hg hmark hmatch hvert, hprep, hmark, hnf, huv.symm,
        by rw [hcore]; exact hvs.symm, hvs'.symm, hk.symm, rfl, hxv⟩
  rw [hcore] at k7 k4 a3'
  rw [d6] at k1 k2 k3 k4
  rw [a3'] at k2 k4
  have hvc : v ∈ f.vertices := by
    rw [← hcore, ← a20]
    exact a21 _ a12
  have hyc : (ytrans L N r x 0).1 ∈ f.vertices := by
    rw [← hcore]
    exact k9 0 a2
  have hB : bNfgtrans0 f g L N r x k = ((some (ztrans L N r x (k - 1)).1, 0), fk, gk) :=
    Prod.ext d4.symm d5.symm
  have hmid : Tame.subdivFace0Beta g f
      (if v = (ytrans L N r x 0).1 then none
        else some (prevEl f.vertices (ytrans L N r x 0).1)) 0
      (destTriple0 f.vertices [] uvns) = ((some (ztrans L N r x (k - 1)).1, 0), fk, gk) := by
    rw [← hB]
    unfold bNfgtrans0 batch0
    rw [a20, hk, coreTriple_take, huv]
  have hfin := beta_full k7 hvc hyc (by rw [huv]; exact coreTriple_head a2)
    (by rw [huv, hk]; exact coreTriple_last a2) hmid k1 k2 k3 k4
  rw [← hvs] at hfin
  refine ⟨d1, d2, d3, ?_, ?_, d6⟩
  · rw [hfin]
  · rw [hfin]

/-- `reduction_D`: `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`,
`SubdivFaceReduction6` and `TransformAssumption` for good lists. -/
theorem reduction_D (k10 : AssumptionSetK10) (sr : SubdivFaceReduction6)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_C (assumptionSet3_of_K10 k10) (subdiv5_of_subdiv6 k10 sr) ta

end Kepler.Sample
