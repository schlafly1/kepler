/-
Sample port, stage 1 of `restricted_hypermaps_are_planegraphs_v4`: the last step of
`tame/reduction1.hl`, `restricted_hypermaps_are_planegraphs_reduction1`.

`reduction1`: `RestrictedHypermapsArePlanegraphs` follows from `GeneratePolygonReduction`,
`TransformAssumption` for good lists, and the lemmas of `Reduction1Lemmas`.

`Reduction1Lemmas` holds the statements of the lemmas that Flyspeck's proof of
`restricted_hypermaps_are_planegraphs_reduction1` cites and that are not proved yet in Lean:
from `tame/reduction1.hl` (`max_finals_g_exists`, `restricted_match_finalGraph`,
`mem_makeFaceFinal_planeGraphP_etc`, `iso_list_newvertex_lemma`, `HKBGWJI`,
`iso_list_loop_choice`, `generatePolygon_mono`), `tame/tame_list.hl` (`simple_hypermap_uniq`,
`good_list_quotient`, `good_list_nodes_quotient`, `iso_list_final_list_eq`), `tame/MEEIXJO.hl`
(`MEEIXJO`) and `tame/KBWPBHQ.hl` (`final_list_transform_count`).  They are hypotheses of `reduction1`.

Proved here: `iso_list_refl`, `iso_list_trans` for empty families, `iso_list_size`,
`iso_list_cons` (the two consequences that are used), `planegraphP_trans`, `AQIUNPP3`, and the
proof of `restricted_hypermaps_are_planegraphs_reduction1` from the statements above.
-/
import KeplerSample.IsoListLemmas

namespace Kepler.Sample
open Set Function

/-- The conditions on `g'`, `L'`, `N'` in `max_finals_g_exists`. -/
def MaxCand (L : List (List ℕ)) (p : ℕ) (g : Tame.Graph) (L' : List (List ℕ))
    (N' : List (List (ℕ × ℕ))) : Prop :=
  MatchQuotientList g L' N' ∧ NormalList L' N' ∧ SimpleList (quotientList L' N') ∧ N' ≠ [] ∧
    IsoList L [] L' [] ∧ PlanegraphP p g ∧
    {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧ goodFaces g ∧ FlagList L' N'

/-- The lemmas cited in the proof of `restricted_hypermaps_are_planegraphs_reduction1` that are
not proved yet. -/
structure Reduction1Lemmas : Prop where
  max_finals_g_exists : ∀ (L : List (List ℕ)) (p : ℕ), GoodList L → GoodListNodes L →
    (L.map List.length).foldr max 0 - 3 = p → (hypermapOfList L).IsRestricted →
    ∃ g' L' N', MaxCand L p g' L' N' ∧
      ∀ g'' L'' N'', MaxCand L p g'' L'' N'' → g''.finals.length ≤ g'.finals.length
  restricted_match_finalGraph : ∀ (g : Tame.Graph) (L : List (List ℕ))
    (N : List (List (ℕ × ℕ))), GoodList L → GoodListNodes L → NormalList L N →
    (hypermapOfList L).IsRestricted → MatchQuotientList g L N → g.final = true → N ≠ [] →
    hypermapOfList (Tame.fgraph g) = hypermapOfList L
  mem_makeFaceFinal_planeGraphP_etc : ∀ (g : Tame.Graph) (L : List (List ℕ))
    (N : List (List (ℕ × ℕ))) (p : ℕ), g.final ≠ true → (∀ l ∈ Tame.fgraph g, l.Nodup) →
    GoodList L → NormalList L N → N ≠ [] → PlanegraphP p g →
    (L.map List.length).foldr max 0 - 3 = p → MatchQuotientList g L N →
    (hypermapOfList L).IsRestricted → (∀ l ∈ quotientList L N, l.Nodup) →
    FinalList L (loopChoice2 g L N).1 → GoodListNodes L →
    {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) → goodFaces g →
    ∃ g', MatchQuotientList g' L N ∧ PlanegraphP p g' ∧
      {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧ goodFaces g' ∧
      g.finals.length < g'.finals.length
  iso_list_newvertex_lemma : ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ)))
    (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (g : Tame.Graph), GoodList L →
    (hypermapOfList L).IsEdgeNondegenerate → (∀ l ∈ L, l.Nodup) → GoodListNodes L →
    TransformAssumption L → MarkedList L N r x → MatchQuotientList g L N →
    {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) →
    ∃ (L' : List (List ℕ)) (N' : List (List (ℕ × ℕ))) (r' : List (ℕ × ℕ)) (x' : ℕ × ℕ),
      IsoList L ([x] :: r :: N) L' ([x'] :: r' :: N') ∧ MatchQuotientList g L' N' ∧
      NewvertexPrepped L' N' r' x'
  HKBGWJI : ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (g : Tame.Graph), GoodList L → GoodListNodes L → (hypermapOfList L).IsRestricted →
    NormalList L N → g.final ≠ true → ¬ FinalList L r → SimpleList (quotientList L N) →
    FlagList L N → MatchQuotientList g L N → (r, x) = loopChoice2 g L N → MarkedList L N r x
  iso_list_loop_choice : ∀ (g : Tame.Graph) (L : List (List ℕ)) (N : List (List (ℕ × ℕ)))
    (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (L' : List (List ℕ)) (N' : List (List (ℕ × ℕ)))
    (r' : List (ℕ × ℕ)) (x' : ℕ × ℕ), GoodList L → GoodListNodes L →
    (hypermapOfList L).IsRestricted → NormalList L N → g.final ≠ true →
    MatchQuotientList g L N → MatchQuotientList g L' N' → (∀ l ∈ quotientList L N, l.Nodup) →
    GoodList (quotientList L N) → MarkedList L N r x → MarkedList L' N' r' x' →
    IsoList L ([x] :: r :: N) L' ([x'] :: r' :: N') → (r, x) = loopChoice2 g L N →
    x = x' ∧ loopChoice2 g L' N' = (r', x')
  generatePolygon_mono : ∀ (i v : ℕ) (g : Tame.Graph) (f : Tame.Face) (fs : List Tame.Face)
    (g' : Tame.Graph), (∃ p, PlanegraphP p g) → g.final ≠ true → g.nonFinals = fs →
    Tame.minimalFace fs = f → g' ∈ Tame.generatePolygon i v f g →
    g.finals.length < g'.finals.length
  simple_hypermap_uniq : ∀ L : List (List ℕ), GoodList L → GoodListNodes L →
    ((hypermapOfList L).Simple ↔ ∀ l ∈ L, l.Nodup)
  good_list_quotient : ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))), NormalList L N →
    (hypermapOfList L).IsEdgeNondegenerate → GoodList L → (∀ l ∈ L, l.Nodup) →
    GoodList (quotientList L N)
  good_list_nodes_quotient : ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))), GoodList L →
    GoodListNodes L → NormalList L N → (hypermapOfList L).IsEdgeNondegenerate →
    (∀ l ∈ L, l.Nodup) → GoodListNodes (quotientList L N)
  iso_list_final_list_eq : ∀ (L L' : List (List ℕ)) (N N' : List (List (ℕ × ℕ)))
    (r r' : List (ℕ × ℕ)), IsoList L (r :: N) L' (r' :: N') → r ∈ N → GoodList L →
    NormalList L N → (FinalList L' r' ↔ FinalList L r)
  MEEIXJO : ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (L' : List (List ℕ))
    (N' : List (List (ℕ × ℕ))) (r r' : List (ℕ × ℕ)) (x x' : ℕ × ℕ), GoodList L →
    GoodListNodes L → IsoList L ([x] :: r :: N) L' ([x'] :: r' :: N') → MarkedList L N r x →
    MarkedList L' N' r' x'
  final_list_transform_count : ∀ (L : List (List ℕ)) (N : List (List (ℕ × ℕ)))
    (r : List (ℕ × ℕ)) (x : ℕ × ℕ), TransformAssumption L → GoodList L → GoodListNodes L →
    MarkedList L N r x → FinalList L (rtrans L N r x (transformCount L N r x))

/-! ### The small lemmas -/

/-- `iso_list_refl`. -/
theorem isoList_refl (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) : IsoList L N L N :=
  ⟨id, injOn_id _, by simp, by simp⟩

/-- `iso_list_trans`, for empty families. -/
theorem isoList_trans_nil {L L' L'' : List (List ℕ)} (h1 : IsoList L [] L' [])
    (h2 : IsoList L' [] L'' []) : IsoList L [] L'' [] := by
  obtain ⟨φ, hφ, e1, -⟩ := h1
  obtain ⟨ψ, hψ, e2, -⟩ := h2
  refine ⟨ψ ∘ φ, ?_, ?_, by simp⟩
  · refine hψ.comp hφ fun v hv => ?_
    obtain ⟨l, hl, hvl⟩ := mem_elements.1 hv
    exact mem_elements.2 ⟨l.map φ, by rw [e1]; exact List.mem_map_of_mem hl,
      List.mem_map_of_mem hvl⟩
  · rw [e2, e1]
    simp

/-- `iso_list_size`. -/
theorem isoList_size {L L' : List (List ℕ)} {N N' : List (List (ℕ × ℕ))}
    (h : IsoList L N L' N') : L'.map List.length = L.map List.length := by
  obtain ⟨φ, -, e, -⟩ := h
  rw [e]
  simp [Function.comp_def]

/-- `iso_list_cons`: the family can be shortened. -/
theorem isoList_tail {L L' : List (List ℕ)} {n n' : List (ℕ × ℕ)} {N N' : List (List (ℕ × ℕ))}
    (h : IsoList L (n :: N) L' (n' :: N')) : IsoList L N L' N' := by
  obtain ⟨φ, hφ, e, e'⟩ := h
  rw [List.map_cons] at e'
  exact ⟨φ, hφ, e, (List.cons.inj e').2⟩

theorem isoList_nil {L L' : List (List ℕ)} {N N' : List (List (ℕ × ℕ))}
    (h : IsoList L N L' N') : IsoList L [] L' [] := by
  obtain ⟨φ, hφ, e, -⟩ := h
  exact ⟨φ, hφ, e, by simp⟩

theorem RTranCl_snoc {α : Type} {f : α → List α} {a b c : α} (h : Tame.RTranCl f a b)
    (hc : c ∈ f b) : Tame.RTranCl f a c := by
  induction h with
  | refl g => exact .step hc (.refl c)
  | step h1 _ ih => exact .step h1 (ih hc)

/-- `planegraphP_trans`. -/
theorem planegraphP_trans {g g' : Tame.Graph} {p : ℕ} (h : PlanegraphP p g)
    (h' : g' ∈ Tame.nextPlane p g) : PlanegraphP p g' :=
  RTranCl_snoc h h'

/-- `AQIUNPP3`. -/
theorem AQIUNPP3 {L : List (List ℕ)} (ta : TransformAssumption L) (hg : GoodList L)
    (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (i : ℕ) :
    MarkedList L (ntrans L N r x i) (rtrans L N r x i) x := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have := ta _ _ _ ⟨hg, hn, ih⟩
    simpa only [ntrans, rtrans, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Prod.mk.eta] using this

/-! ### The reduction -/

/-- `restricted_hypermaps_are_planegraphs_reduction1`, with the lemmas that are not proved yet
as the hypothesis `lem`. -/
theorem reduction1 (lem : Reduction1Lemmas) (gp : GeneratePolygonReduction)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs := by
  rintro L0 ⟨hg0, hn0, hr0⟩
  obtain ⟨g, L, N, ⟨hmatch, hnorm, hsimp, hNne, hiso, hP, hvert, hfaces, hflag⟩, hmax⟩ :=
    lem.max_finals_g_exists L0 _ hg0 hn0 rfl hr0
  set p := (L0.map List.length).foldr max 0 - 3 with hp
  have hfg : Tame.fgraph g = quotientList L N := hmatch.2
  have hg : GoodList L := isoList_goodList hiso hg0
  have hn : GoodListNodes L := isoList_goodListNodes hiso hg0 hn0
  -- facts about a list isomorphic to `L0`
  have facts : ∀ L' : List (List ℕ), IsoList L0 [] L' [] → GoodList L' →
      (hypermapOfList L').IsRestricted ∧ (L'.map List.length).foldr max 0 - 3 = p := by
    intro L' h hg'
    exact ⟨isoList_restricted hg' (isoList_symm_nil h) hr0, by rw [hp, isoList_size h]⟩
  have hr : (hypermapOfList L).IsRestricted := (facts L hiso hg).1
  have hpL : (L.map List.length).foldr max 0 - 3 = p := (facts L hiso hg).2
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hu : ∀ l ∈ L, l.Nodup := (lem.simple_hypermap_uniq L hg hn).1 hr.2.2.2.2.1
  -- the graph is final
  have hfinal : g.final = true := by
    by_contra hnf
    obtain ⟨r, x, hrx⟩ : ∃ r x, (r, x) = loopChoice2 g L N := ⟨_, _, rfl⟩
    by_cases hfl : FinalList L r
    · obtain ⟨g', h1, h2, h3, h4, h5⟩ := lem.mem_makeFaceFinal_planeGraphP_etc g L N p hnf
        (by rw [hfg]; exact hsimp.1) hg hnorm hNne hP hpL hmatch hr hsimp.1
        (by rw [← hrx]; exact hfl) hn hvert hfaces
      have := hmax g' L N ⟨h1, hnorm, hsimp, hNne, hiso, h2, h3, h4, hflag⟩
      omega
    · have hmark : MarkedList L N r x :=
        lem.HKBGWJI L N r x g hg hn hr hnorm hnf hfl hsimp hflag hmatch hrx
      obtain ⟨L', N', r', x', hiso', hmatch', hprep⟩ :=
        lem.iso_list_newvertex_lemma L N r x g hg hend hu hn (ta L hg hn) hmark hmatch hvert
      have hisoLL' : IsoList L [] L' [] := isoList_nil hiso'
      have hiso0' : IsoList L0 [] L' [] := isoList_trans_nil hiso hisoLL'
      have hg' : GoodList L' := isoList_goodList hisoLL' hg
      have hn' : GoodListNodes L' := isoList_goodListNodes hisoLL' hg hn
      have hr' : (hypermapOfList L').IsRestricted := (facts L' hiso0' hg').1
      have hpL' : (L'.map List.length).foldr max 0 - 3 = p := (facts L' hiso0' hg').2
      have hmark' : MarkedList L' N' r' x' := lem.MEEIXJO L N L' N' r r' x x' hg hn hiso' hmark
      have hfl' : ¬ FinalList L' r' := by
        rw [lem.iso_list_final_list_eq L L' N N' r r' (isoList_tail hiso') hmark.2.2.1 hg hnorm]
        exact hfl
      obtain ⟨hxx, hlc⟩ := lem.iso_list_loop_choice g L N r x L' N' r' x' hg hn hr hnorm hnf
        hmatch hmatch' hsimp.1 (lem.good_list_quotient L N hnorm hend hg hu) hmark hmark' hiso'
        hrx
      subst hxx
      obtain ⟨g'', i, k1, k2, k3, k4, k5, k6⟩ := gp L' N' _ g p _ _ _ _ r' x
        ⟨hg', hn', hr', hprep, hmark', hfl', hmatch', hnf, hP, hfaces, hvert, hpL'.symm, rfl,
          rfl, rfl, hlc.symm, rfl, rfl⟩
      have hlt := lem.generatePolygon_mono i _ g _ _ g'' ⟨p, hP⟩ hnf rfl rfl k6
      have hP'' : PlanegraphP p g'' := by
        refine planegraphP_trans hP ?_
        have hne : g.nonFinals.isEmpty = false := by
          simpa [Tame.Graph.final] using hnf
        simp only [Tame.nextPlane, hne, Bool.false_eq_true, ite_false, List.mem_flatMap]
        refine ⟨i, ?_, k6⟩
        simp only [Tame.upt, List.mem_range'_1]
        unfold Tame.maxGon at k3 ⊢
        omega
      have hmk := AQIUNPP3 (ta L' hg' hn') hg' hn' hmark' (transformCount L' N' r' x)
      have hfin := lem.final_list_transform_count L' N' r' x (ta L' hg' hn') hg' hn' hmark'
      have := hmax g'' L' _ ⟨k1, hmk.2.1, hmk.2.2.2.2.1, List.ne_nil_of_mem hmk.2.2.1, hiso0',
        hP'', k5, k4, hmk.2.2.2.2.2.2.2.1 hfin⟩
      omega
  refine ⟨g, ⟨⟨p, hP, hfinal⟩, ?_, ?_, hfinal, ?_, hfaces, hvert⟩, ?_⟩
  · rw [hfg]
    exact lem.good_list_quotient L N hnorm hend hg hu
  · rw [hfg]
    exact lem.good_list_nodes_quotient L N hg hn hnorm hend hu
  · rw [hfg]
    exact hsimp.1
  · rw [lem.restricted_match_finalGraph g L N hg hn hnorm hr hmatch hfinal hNne]
    exact isoList_iso hg0 hiso

end Kepler.Sample
