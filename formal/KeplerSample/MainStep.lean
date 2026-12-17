/-
Sample port, stage 16 of `restricted_hypermaps_are_planegraphs_v4`: the part of the induction
step of `main_induction` (`tame/reduction3.hl`) that is about `b_nfgtrans0`.

* `mainHyp_facts`: `core L r = FST f`, `prev_el (core L r) v,v = x` and `element_pre L N`;
* `MainStepParts`: the other four conclusions of the induction step: the faces of the graph are
  the quotient list, the faces are good, the vertices, and the core of the loop.  Not proved
  here;
* `mainStep_core`, `mainStep_of_parts`: the induction step from `MainStepParts` and
  `AssumptionSetK10`;
* `reduction_parts`.
-/
import KeplerSample.BatchStep

namespace Kepler.Sample
open Set Function

theorem mainHyp_facts {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {g : Tame.Graph} {p : ℕ}
    {fs : List Tame.Face} {f : Tame.Face} {v : ℕ} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (h : MainHyp L N g p fs f v r x) :
    core L r = f.vertices ∧ (prevEl (core L r) v, v) = x ∧ ElementPre L N := by
  obtain ⟨hg, hn, hr, hprep, hmark, hnf, hmatch, hgf, hP, hgood, hvert, hp, hfs, hf, hv, hrx⟩ := h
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
  refine ⟨hcore, ?_, elementPre_of_marked hg hmark hmatch hvert⟩
  rw [hxe, hcore, hv, hfF]
  rfl

/-- The conclusions of the induction step of `main_induction` that are not about
`b_nfgtrans0`.  Not proved here. -/
def MainStepParts : Prop :=
  ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    MainHyp L N g p fs f v r x → i + 1 ≤ transformCount L N r x →
    MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2 →
    Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2 =
        quotientList L (ntrans L N r x (i + 1)) ∧
      goodFaces (nfgtrans g f g.countVertices L N r x (i + 1)).2 ∧
      {v | v ∈ (nfgtrans g f g.countVertices L N r x (i + 1)).2.vertices} =
        elementsOfList (Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2) ∧
      core L (rtrans L N r x (i + 1)) = (nfgtrans g f g.countVertices L N r x (i + 1)).1.vertices

/-- The induction step of `main_induction` for one `i`, from the four conclusions that are not
about `b_nfgtrans0`. -/
theorem mainStep_core (k10 : AssumptionSetK10) {i : ℕ} {L : List (List ℕ)}
    {N : List (List (ℕ × ℕ))} {g : Tame.Graph} {p : ℕ} {fs : List Tame.Face} {f : Tame.Face}
    {v : ℕ} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : MainHyp L N g p fs f v r x)
    (hle : i + 1 ≤ transformCount L N r x)
    (hi : MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2)
    (hp : Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2 =
        quotientList L (ntrans L N r x (i + 1)) ∧
      goodFaces (nfgtrans g f g.countVertices L N r x (i + 1)).2 ∧
      {v | v ∈ (nfgtrans g f g.countVertices L N r x (i + 1)).2.vertices} =
        elementsOfList (Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2) ∧
      core L (rtrans L N r x (i + 1)) =
        (nfgtrans g f g.countVertices L N r x (i + 1)).1.vertices) :
    MainConcl L N g f r x (i + 1) (nfgtrans g f g.countVertices L N r x (i + 1)).1
      (nfgtrans g f g.countVertices L N r x (i + 1)).2 := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨hcore, hxv, hE⟩ := mainHyp_facts h
  obtain ⟨hg, hn, hr, hprep, hmark, hnf, -⟩ := h
  obtain ⟨-, -, -, -, -, -, k7, k8, k9, -, k11, -⟩ :=
    k10 L N r x (transformCount L N r x) (coreTriple L N r x)
      (destTripleFull (core L r) v (coreTriple L N r x))
      ((destTripleFull (core L r) v (coreTriple L N r x)).filterMap id) (findFace L x) v
      ⟨hg, hn, hr, hE, hprep, hmark, hnf, rfl, rfl, rfl, rfl, rfl, hxv⟩
  have hB : bNfgtrans0 f g L N r x (i + 1) = ((some (ztrans L N r x i).1, 0),
      nfgtrans g f g.countVertices L N r x (i + 1)) := by
    rw [nfgtrans_succ g f (by omega)]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [nfgtrans_zero]
      rw [hcore] at k7 k8 k9
      exact bNfgtrans0_one k7 g (by omega) (k9 0 (by omega)) k8
    · obtain ⟨-, -, -, c4, c5, c6⟩ := hi
      obtain ⟨n1, s1, b1, x1, -, -, my, mz⟩ := k11 i ⟨h0, by omega⟩
      rw [hcore] at b1 x1
      rw [c6] at n1 s1 b1 x1 my mz
      exact bNfgtrans0_succ h0 (by omega) n1 s1 b1 x1 (mz (i - 1) (by omega))
        (my i (by omega)) (Prod.ext (c4 h0).symm c5.symm)
  refine ⟨p1, p2, p3, fun _ => ?_, ?_, p4⟩
  · rw [hB, Nat.add_sub_cancel]
  · rw [hB]

/-- The induction step of `main_induction`, from `MainStepParts` and `AssumptionSetK10`. -/
theorem mainStep_of_parts (k10 : AssumptionSetK10) (parts : MainStepParts) :
    MainInductionStep := fun i L N g p fs f v r x h hle hi =>
  mainStep_core k10 h hle hi (parts i L N g p fs f v r x h hle hi)

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`, `MainStepParts` and
`TransformAssumption` for good lists. -/
theorem reduction_parts (k10 : AssumptionSetK10) (parts : MainStepParts)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_E_step k10 (mainStep_of_parts k10 parts) ta

end Kepler.Sample
