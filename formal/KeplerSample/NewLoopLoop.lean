/-
Sample port, stage 32 of `restricted_hypermaps_are_planegraphs_v4`: the statements `AQ3` and
`AQ4` (`tame/AQ23.hl`, `tame/AQ4.hl`) for the loop that one step of the transformation adds to
the family.

* `new_loop_ok`: the new loop has no repeated dart, it is a loop of the hypermap, and the face
  map takes its last dart to its first dart;
* `TransformHard3`: the statements `AQ1`, `AQ5`, `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13`.  Not
  proved here;
* `hard2_of_hard3`, `reduction_X`.
-/
import KeplerSample.NodeBlocks

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- The loop that one step of the transformation adds to the family has no repeated dart, the
face map takes its last dart to its first dart, and it is a loop of the hypermap. -/
theorem new_loop_ok (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    (newLoop L N r x).Nodup ∧ FLast L (newLoop L N r x) ∧ LoopList L (newLoop L N r x) := by
  obtain ⟨A, M, l, s1, hT, hrot, hrn', -, hl, hlk, hlz, hs1, hny, hpz, -⟩ :=
    new_loop_form hg hn hm hnf hzr hz2
  obtain ⟨hres, hnorm, hrN, -, -, -, -, -, -⟩ := hm
  have hnn : (hypermapOfList L).IsNodeNondegenerate := hres.2.2.2.2.2.2.2.1
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hres.2.2.2.2.1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hloop := hnorm.2.2.2.1 r hrN
  have hclos := hnorm.2.2.2.2
  have hnew : newLoop L N r x = s1 := by
    unfold newLoop
    rw [hT]
    exact List.getLastD_concat
  rw [hnew]
  clear hnew hT
  have hyd : lY L r x ∈ dartsOfList L := (hloop _ (hrot.mem_iff.2 (by simp))).1
  have hs1' : s1 = QL L l ++ (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) := hs1
  clear hs1
  generalize nextEl r (lY L r x) = y' at hrot hs1' hny
  generalize prevEl r (lZ L N r x) = z' at hrot hs1' hpz
  generalize lZ L N r x = z at hrot hrn' hlz hpz
  generalize lY L r x = y at hrot hrn' hlk hlz hny hyd
  subst hs1'
  -- the darts of the face
  obtain ⟨-, -, hFf, hit⟩ := face_iter hg hyd
  have hfd : ∀ j, (fList L)^[j] y ∈ dartsOfList L := by
    intro j
    induction j with
    | zero => exact hyd
    | succ j ih =>
      rw [iterate_succ_apply']
      exact fList_mem hg ih
  have hlget : ∀ k (h : k < l.length), l[k] = (fList L)^[k + 1] y := fun k h =>
    Option.some.inj (by rw [← List.getElem?_eq_getElem h]; exact hlk k h)
  have hld : ∀ d ∈ l, d ∈ dartsOfList L := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [hlget k hk]
    exact hfd _
  have hlF : ∀ d ∈ l, d ∈ findFace L y := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [hlget k hk]
    exact (hit _).2
  have hlch : ∀ k a b, l[k]? = some a → l[k + 1]? = some b → b = fList L a := by
    intro k a b ha hb
    have h1 : k + 1 < l.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
    rw [hlk k (by omega)] at ha
    rw [hlk (k + 1) h1] at hb
    rw [← Option.some.inj ha, ← Option.some.inj hb]
    exact iterate_succ_apply' _ _ _
  have hln : l.Nodup := List.Nodup.of_append_right hrn'
  have hlfst : (l.map Prod.fst).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => face_fst_inj hg hu hyd (hlF a ha) (hlF b hb) h) hln
  obtain ⟨q1, q2, q3, q4⟩ := q_chain hg hn hnn l hld hlch
  -- the part of the loop `r`
  have hWn := hrot.nodup hrn
  have hsplit : z :: (A ++ y :: (y' :: (M ++ [z']))) =
      (z :: (A ++ [y])) ++ (y' :: (M ++ [z'])) := by simp
  have hBn : (y' :: (M ++ [z'])).Nodup := by
    rw [hsplit] at hWn
    exact List.Nodup.of_append_right hWn
  have hBr : ∀ d ∈ y' :: (M ++ [z']), d ∈ r := fun d hd => hrot.mem_iff.2 (by
    rw [hsplit]
    exact List.mem_append_right _ hd)
  have hz'd : z' ∈ dartsOfList L := (hloop _ (hBr z' (by simp))).1
  -- no repeated dart
  have hs1n : (QL L l ++ (y' :: (M ++ [z']))).Nodup := by
    refine List.Nodup.append (q_nodup hg hn hld hlfst) hBn fun u hu1 hu2 => ?_
    obtain ⟨d, hd, i, rfl⟩ := q_mem hu1
    have hur := hBr _ hu2
    have hud : (nList L)^[i] d ∈ dartsOfList L := (hloop _ hur).1
    have hsub := hclos _ (List.mem_flatten.2 ⟨r, hrN, hur⟩)
    have hdn : d ∈ (hypermapOfList L).node ((nList L)^[i] d) := by
      rw [list_node_eq hg hn hud]
      exact ⟨hld d hd, (nList_iter hg (hld d hd) i).2.symm⟩
    exact hl d hd (hsub hdn)
  -- consecutive darts
  have hBadj : AdjL (OneStepList L) (y' :: (M ++ [z'])) := by
    intro i a b ha hb
    have har : a ∈ r := hBr a (List.mem_of_getElem? ha)
    have hWa : (z :: (A ++ y :: (y' :: (M ++ [z']))))[(z :: (A ++ [y])).length + i]? = some a := by
      rw [hsplit, get_app]
      exact ha
    have hWb : (z :: (A ++ y :: (y' :: (M ++ [z']))))[(z :: (A ++ [y])).length + i + 1]? =
        some b := by
      rw [hsplit, Nat.add_assoc, get_app]
      exact hb
    have e1 : nextEl r a = b := (nextEl_rot hrn hrot har).symm.trans (next_in_list hWn hWa hWb)
    rw [← e1]
    exact (hloop a har).2
  have hadj : AdjL (OneStepList L) (QL L l ++ (y' :: (M ++ [z']))) := by
    refine adjL_append q1 hBadj fun a b ha hb => ?_
    cases hb
    cases l with
    | nil =>
      rw [q4 rfl] at ha
      cases ha
    | cons d0 l'' =>
      rw [q2 d0 rfl] at ha
      cases ha
      have e0 : d0 = fList L y := hlget 0 (by simp)
      rw [e0, nList_fList hg hyd]
      exact Or.inl hny
  -- the last and the first dart
  have hlast : (QL L l ++ (y' :: (M ++ [z']))).getLast? = some z' := by
    rw [show QL L l ++ (y' :: (M ++ [z'])) = (QL L l ++ y' :: M) ++ [z'] by simp,
      List.getLast?_concat]
  have hhead : (QL L l ++ (y' :: (M ++ [z']))).head? = some (fList L z') := by
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · have hl0 : l = [] := List.length_eq_zero_iff.1 h0
      rw [q4 hl0]
      rw [h0] at hlz
      have e : y = eList z' :=
        fList_inj hg hyd (eList_mem hg hz'd) (hlz.trans hpz)
      show some y' = some (fList L z')
      rw [hny, e, eList_eList]
    · have hb : l.getLast? = some ((fList L)^[l.length] y) := by
        rw [List.getLast?_eq_getElem?, hlk (l.length - 1) (by omega),
          show l.length - 1 + 1 = l.length by omega]
      have e : (fList L)^[l.length] y = eList z' :=
        fList_inj hg (hfd _) (eList_mem hg hz'd)
          ((iterate_succ_apply' _ _ _).symm.trans (hlz.trans hpz))
      have := q3 _ hb
      rw [e, eList_eList] at this
      cases hq : QL L l with
      | nil =>
        rw [hq] at this
        cases this
      | cons h t' =>
        rw [hq] at this
        exact this
  have hwrap : ∀ a b, (QL L l ++ (y' :: (M ++ [z']))).getLast? = some a →
      (QL L l ++ (y' :: (M ++ [z']))).head? = some b → OneStepList L a b := by
    intro a b ha hb
    rw [hlast] at ha
    rw [hhead] at hb
    cases ha
    cases hb
    exact Or.inl rfl
  have hall := loop_of_adj hs1n hadj hwrap
  refine ⟨hs1n, ?_, fun d hd => ⟨?_, hall d hd⟩⟩
  · have hne : QL L l ++ (y' :: (M ++ [z'])) ≠ [] := by simp
    have hgl : (QL L l ++ (y' :: (M ++ [z']))).getLastD default = z' := by
      rw [List.getLastD_eq_getLast?, hlast]
      rfl
    have h1 := nextEl_last hs1n hne default
    rw [hgl] at h1
    show nextEl _ ((QL L l ++ (y' :: (M ++ [z']))).getLastD default) =
      fList L ((QL L l ++ (y' :: (M ++ [z']))).getLastD default)
    rw [hgl, h1]
    cases hs : QL L l ++ (y' :: (M ++ [z'])) with
    | nil => exact absurd hs hne
    | cons h t =>
      rw [hs] at hhead
      exact Option.some.inj hhead
  · rcases List.mem_append.1 hd with h | h
    · obtain ⟨d0, hd0, i, rfl⟩ := q_mem h
      exact (nList_iter hg (hld d0 hd0) i).1
    · exact (hloop d (hBr d h)).1

/-- The statements `AQ1`, `AQ5`, `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13` on one step of the
transformation of a marked list whose loop is not final.  Not proved here. -/
def TransformHard3 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      (transformList L x (N, r)).1.flatten.Nodup ∧
        (∀ d ∈ (transformList L x (N, r)).1.flatten,
          (hypermapOfList L).node d ⊆ {u | u ∈ (transformList L x (N, r)).1.flatten}) ∧
        SimpleList (quotientList L (transformList L x (N, r)).1) ∧
        FinalList L (findList (transformList L x (N, r)).1 (eList x)) ∧
        (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `TransformHard2` from `ZInLoop` and `TransformHard3`: the statements `AQ3` and `AQ4` for the
new loop. -/
theorem hard2_of_hard3 (hz : ZInLoop L) (hh : TransformHard3 L) : TransformHard2 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨q1, q5, q8, q11, q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨-, c3, c4⟩ := new_loop_ok hg hn hm hf hzr hz2
  exact ⟨q1, c3, c4, q5, q8, q11, q12, q13⟩

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard3` for good
lists. -/
theorem reduction_X
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard3 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_W fun L hg hn => ⟨(h L hg hn).1, hard2_of_hard3 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
