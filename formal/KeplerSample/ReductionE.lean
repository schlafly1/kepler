/-
Sample port, stage 15 of `restricted_hypermaps_are_planegraphs_v4`: the reduction `reduction_E`
of `tame/reduction3.hl`, and the frame of `main_induction`.

`reduction_E` states the hypothesis for the face and the graph after `i` steps, for every `i`
up to `transform_count L N r x`.  `main_induction` proves that statement by induction on `i`.
Here the case `i = 0` is proved, and the induction step is the statement that is left.

* `MainHyp`: the hypotheses on `L`, `N`, `g`, `p`, `fs`, `f`, `v`, `r`, `x`;
* `MainConcl`: the conclusion of `main_induction` for `i`;
* `SubdivFaceReduction7`: the second hypothesis of `reduction_E`.  Not proved here;
* `subdiv6_of_subdiv7`, `reduction_E`;
* `main_zero`: the case `i = 0` of `main_induction`;
* `MainInductionStep`: the induction step of `main_induction`.  Not proved here;
* `subdiv7_of_step`, `reduction_E_step`.

As in `ReductionBC`, the conclusion on the length of `faceListAt` is left out.
-/
import KeplerSample.ReductionD

namespace Kepler.Sample
open Set Function

/-- The hypotheses of `main_induction` on the list and the graph. -/
abbrev MainHyp (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) : Prop :=
  GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
    MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
    PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
    p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
    v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N

/-- The conclusion of `main_induction` for the face `fi` and the graph `gi` after `i` steps. -/
abbrev MainConcl (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph)
    (f : Tame.Face) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (i : ℕ) (fi : Tame.Face)
    (gi : Tame.Graph) : Prop :=
  Tame.fgraph gi = quotientList L (ntrans L N r x i) ∧ goodFaces gi ∧
    {v | v ∈ gi.vertices} = elementsOfList (Tame.fgraph gi) ∧
    (0 < i → ((some (ztrans L N r x (i - 1)).1, 0) : Option ℕ × ℕ) =
      (bNfgtrans0 f g L N r x i).1) ∧
    (fi, gi) = (bNfgtrans0 f g L N r x i).2 ∧
    core L (rtrans L N r x i) = fi.vertices

/-- The second hypothesis of `reduction_E`.  Not proved here. -/
def SubdivFaceReduction7 : Prop :=
  ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (gi : Tame.Graph) (fi : Tame.Face),
    MainHyp L N g p fs f v r x ∧ gi = (nfgtrans g f g.countVertices L N r x i).2 ∧
      fi = (nfgtrans g f g.countVertices L N r x i).1 ∧ i ≤ transformCount L N r x →
    MainConcl L N g f r x i fi gi

/-- `reduction_E`, as a statement about `SubdivFaceReduction6`. -/
theorem subdiv6_of_subdiv7
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    (sr : SubdivFaceReduction7) : SubdivFaceReduction6 := by
  rintro L N Nk g p fs f v k r x uvns gk fk
    ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx, -,
      hgk, hfk, hk, hNk⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := sr k L N g p fs f v r x gk fk
    ⟨⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx⟩,
      hgk, hfk, Nat.le_of_eq hk⟩
  have hpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have := final_list_transform_count (ta L hg hn) hg hn hmark
      rw [← hk, h0] at this
      exact hnf this
    · exact h0
  rw [← hNk] at c1
  exact ⟨c1, c2, c3, c4 hpos, c5, c6⟩

/-- `reduction_E`: `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`,
`SubdivFaceReduction7` and `TransformAssumption` for good lists. -/
theorem reduction_E (k10 : AssumptionSetK10) (sr : SubdivFaceReduction7)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_D k10 (subdiv6_of_subdiv7 ta sr) ta

/-! ### The frame of `main_induction` -/

theorem nfgtrans_zero (g : Tame.Graph) (f : Tame.Face) (n0 : ℕ) (L : List (List ℕ))
    (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    nfgtrans g f n0 L N r x 0 = (f, g) := by
  simp [nfgtrans, Tame.subdivFace0Alt2]

/-- `b_nfgtrans0` for `i = 0`. -/
theorem bNfgtrans0_zero (f : Tame.Face) (g : Tame.Graph) (L : List (List ℕ))
    (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (bNfgtrans0 f g L N r x 0).2 = (f, g) := by
  simp [bNfgtrans0, batch0, destTriple0, Tame.subdivFace0Beta]

/-- The case `i = 0` of `main_induction`. -/
theorem main_zero {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {g : Tame.Graph} {p : ℕ}
    {fs : List Tame.Face} {f : Tame.Face} {v : ℕ} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (h : MainHyp L N g p fs f v r x) : MainConcl L N g f r x 0 f g := by
  obtain ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx⟩ := h
  refine ⟨hmatch.2, hgood, hvert, fun h0 => absurd h0 (Nat.lt_irrefl 0),
    (bNfgtrans0_zero f g L N r x).symm, ?_⟩
  have hfF : f = Tame.minimalFace g.nonFinals := by rw [hf, hfs]
  rw [hfF]
  exact minimalFace_core hg hmark.2.1 hr.2.2.2.2.2.2.1 hgf hmatch hmark.2.2.2.2.1.1 hrx

/-- The induction step of `main_induction`.  Not proved here. -/
def MainInductionStep : Prop :=
  ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    MainHyp L N g p fs f v r x → i + 1 ≤ transformCount L N r x →
    MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2 →
    MainConcl L N g f r x (i + 1) (nfgtrans g f g.countVertices L N r x (i + 1)).1
      (nfgtrans g f g.countVertices L N r x (i + 1)).2

/-- `main_induction`, from its induction step. -/
theorem subdiv7_of_step (step : MainInductionStep) : SubdivFaceReduction7 := by
  intro i
  induction i with
  | zero =>
    rintro L N g p fs f v r x gi fi ⟨h, hgi, hfi, -⟩
    rw [nfgtrans_zero] at hgi hfi
    rw [hgi, hfi]
    exact main_zero h
  | succ i ih =>
    rintro L N g p fs f v r x gi fi ⟨h, hgi, hfi, hle⟩
    rw [hgi, hfi]
    exact step i L N g p fs f v r x h hle
      (ih L N g p fs f v r x _ _ ⟨h, rfl, rfl, Nat.le_of_succ_le hle⟩)

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`, the induction step of
`main_induction` and `TransformAssumption` for good lists. -/
theorem reduction_E_step (k10 : AssumptionSetK10) (step : MainInductionStep)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_E k10 (subdiv7_of_step step) ta

end Kepler.Sample
