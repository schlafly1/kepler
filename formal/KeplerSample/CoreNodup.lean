/-
Sample port, stage 35 of `restricted_hypermaps_are_planegraphs_v4`: the statement `AQ8`
(`tame/AQ8.hl`): the cores of the loops of the family after one step of the transformation have
distinct vertices.

The core of `r` is cut at the vertices of `l'y` and `l'z`.  The core of the loop
`rtrans L N r x 1` is one part and the vertices of the new darts, and the core of the new loop is
the other part and the vertices of the new darts in the other order.

* `face_part`: the darts of a part of a face;
* `step_cores`, `aq8`;
* `TransformHard6`: the statements `AQ9`, `AQ12`, `AQ13`.  Not proved here;
* `hard5_of_hard6`, `reduction_AA`.
-/
import KeplerSample.StepNormal

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- The darts of a part of a face are darts at different vertices. -/
theorem face_part (hg : GoodList L) (hu : ∀ l ∈ L, l.Nodup) {y : ℕ × ℕ}
    (hyd : y ∈ dartsOfList L) {l : List (ℕ × ℕ)}
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y)) (hln : l.Nodup) :
    (∀ d ∈ l, d ∈ dartsOfList L) ∧ (l.map Prod.fst).Nodup := by
  obtain ⟨-, -, -, hit⟩ := face_iter hg hyd
  have hfd : ∀ j, (fList L)^[j] y ∈ dartsOfList L := by
    intro j
    induction j with
    | zero => exact hyd
    | succ j ih =>
      rw [iterate_succ_apply']
      exact fList_mem hg ih
  have hlget : ∀ k (h : k < l.length), l[k] = (fList L)^[k + 1] y := fun k h =>
    Option.some.inj (by rw [← List.getElem?_eq_getElem h]; exact hlk k h)
  have hlF : ∀ d ∈ l, d ∈ findFace L y := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [hlget k hk]
    exact (hit _).2
  refine ⟨fun d hd => ?_, List.Nodup.map_on
    (fun a ha b hb h => face_fst_inj hg hu hyd (hlF a ha) (hlF b hb) h) hln⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  rw [hlget k hk]
  exact hfd _

/-- The cores of the loop `rtrans L N r x 1` and of the new loop. -/
theorem step_cores (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    ∃ (A l s1 : List (ℕ × ℕ)) (m' l' : List ℕ),
      transformList L x (N, r) =
        (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1],
          [lZ L N r x] ++ (A ++ [lY L r x]) ++ l) ∧
      Tame.Rot (core L r) ((lY L r x).1 :: l' ++ (lZ L N r x).1 :: m') ∧
      ([(lY L r x).1] ++ l' ++ ([(lZ L N r x).1] ++ m') ++ l.map Prod.fst).Nodup ∧
      core L ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l) =
        [(lZ L N r x).1] ++ m' ++ ([(lY L r x).1] ++ l.map Prod.fst) ∧
      core L s1 = (l.map Prod.fst).reverse ++ ([(lY L r x).1] ++ l' ++ [(lZ L N r x).1]) := by
  have hnorm' := normal_new hg hn hm hnf hzr hz2
  obtain ⟨A, M, l, s1, hT, hrot, hrn', hxzA, hl, hlk, hlz, hs1, -, -, hfne, hbet⟩ :=
    new_loop_form hg hn hm hnf hzr hz2
  obtain ⟨hres, hnorm, hrN, hxr, hsimple, hnext, -, -, -⟩ := id hm
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hres.2.2.2.2.2.2.1
  have hnn : (hypermapOfList L).IsNodeNondegenerate := hres.2.2.2.2.2.2.2.1
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hres.2.2.2.2.1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hloop := hnorm.2.2.2.1 r hrN
  have hclos := hnorm.2.2.2.2
  have hyr : lY L r x ∈ r := hrot.mem_iff.2 (by simp)
  have hyd : lY L r x ∈ dartsOfList L := (hloop _ hyr).1
  -- the new darts
  have hln : l.Nodup := List.Nodup.of_append_right hrn'
  obtain ⟨hld, hVn⟩ := face_part hg hu hyd hlk hln
  have hlr : ∀ d ∈ l, ∀ u ∈ r, d.1 ≠ u.1 := by
    intro d hd u hur e
    have hud : u ∈ dartsOfList L := (hloop u hur).1
    have hdn : d ∈ (hypermapOfList L).node u := by
      rw [list_node_eq hg hn hud]
      exact ⟨hld d hd, e⟩
    exact hl d hd (hclos u (List.mem_flatten.2 ⟨r, hrN, hur⟩) hdn)
  -- the core of `r`
  obtain ⟨m', l', h1, hrotc, hfy⟩ := core_old hg hend hnorm hrN hrot hfne hxzA hnext
  have hcr : (core L r).Nodup := hsimple.1 _ (List.mem_map_of_mem hrN)
  have hCn : ([(lY L r x).1] ++ l' ++ ([(lZ L N r x).1] ++ m')).Nodup := hrotc.nodup hcr
  have hTn : ([(lY L r x).1] ++ l' ++ ([(lZ L N r x).1] ++ m') ++ l.map Prod.fst).Nodup := by
    refine List.Nodup.append hCn hVn fun v hvC hvV => ?_
    have hvc : v ∈ core L r := hrotc.mem_iff.2 hvC
    rw [core_filter hg hend hnorm hrN] at hvc
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hvc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hvV
    exact hlr d hd u (List.mem_filter.1 hu').1 e
  -- the core of the new loop
  have hTs := transformList_split (L := L) (N := N) (x := x) hnf
  have hpair := hTs.symm.trans hT
  have hsp1 : (splitNormalList L r (findFace L (lY L r x)) (lY L r x)
      (prevEl r (lZ L N r x))).1 = s1 :=
    (List.cons.inj (List.append_inj_right' (congrArg Prod.fst hpair) rfl)).1
  have hlf : ((l.map Prod.fst).reverse ++ [(lY L r x).1]).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    have := List.nodup_iff_count_le_one.1 hTn a
    simp only [List.count_append, List.count_reverse] at this ⊢
    omega
  have hcs := split_core hg hend hnn hm hnf hnorm' rfl rfl hT hrot hlk hlz hbet hfy hlf
  rw [hsp1] at hcs
  -- the core of the loop `rtrans L N r x 1`
  rw [hT] at hnorm'
  have hnorm2 : NormalList L
      (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1]) := hnorm'
  have hRN' : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
      Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] :=
    List.mem_append_left _ (mem_replace_new (by simp) N hrN)
  have hcn := core_new hg hend hnorm2 hRN' hrn hrot hlk hlz
  rw [h1] at hcn
  have e1 : core L ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l) =
      [(lZ L N r x).1] ++ m' ++ ([(lY L r x).1] ++ l.map Prod.fst) := hcn
  have e2 : core L s1 =
      (l.map Prod.fst).reverse ++ ([(lY L r x).1] ++ l' ++ [(lZ L N r x).1]) := hcs
  exact ⟨A, l, s1, m', l', hT, hrotc, hTn, e1, e2⟩

/-- `AQ8`: the cores of the loops of the family after one step of the transformation have
distinct vertices. -/
theorem aq8 (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    ∀ c ∈ quotientList L (transformList L x (N, r)).1, c.Nodup := by
  obtain ⟨A, l, s1, m', l', hT, -, hTn, e1, e2⟩ := step_cores hg hn hm hnf hzr hz2
  have hsimple := hm.2.2.2.2.1
  intro c hc
  rw [hT] at hc
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
  rcases List.mem_append.1 hs with h | h
  · rcases mem_of_replace N h with h | h
    · rw [List.mem_singleton.1 h, e1, List.nodup_iff_count_le_one]
      intro a
      have := List.nodup_iff_count_le_one.1 hTn a
      simp only [List.count_append] at this ⊢
      omega
    · exact hsimple.1 _ (List.mem_map_of_mem h)
  · rw [List.mem_singleton.1 h, e2, List.nodup_iff_count_le_one]
    intro a
    have := List.nodup_iff_count_le_one.1 hTn a
    simp only [List.count_append, List.count_reverse] at this ⊢
    omega

/-- The statements `AQ9`, `AQ12`, `AQ13` on one step of the transformation of a marked list
whose loop is not final.  Not proved here. -/
def TransformHard6 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      (∀ v ∈ (quotientList L (transformList L x (N, r)).1).flatten,
        1 < ((quotientList L (transformList L x (N, r)).1).filter
          fun l => decide (v ∈ l)).length) ∧
        (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `TransformHard5` from `ZInLoop` and `TransformHard6`: the statement `AQ8`. -/
theorem hard5_of_hard6 (hz : ZInLoop L) (hh : TransformHard6 L) : TransformHard5 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨q9, q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
  exact ⟨⟨aq8 hg hn hm hf hzr hz2, q9⟩, q12, q13⟩

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard6` for good
lists. -/
theorem reduction_AA
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard6 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_Z fun L hg hn => ⟨(h L hg hn).1, hard5_of_hard6 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
