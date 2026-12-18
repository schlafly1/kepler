/-
Sample port, stage 29 of `restricted_hypermaps_are_planegraphs_v4`: the statements `AQ3` and
`AQ4` (`tame/AQ23.hl`, `tame/AQ4.hl`) for the loops of the family that are kept and for the loop
`rtrans L N r x 1`.

The loop `rtrans L N r x 1` follows the loop `r` from `l'z` to `l'y` and then the face of `x`
from `l'y` to `l'z`.

* `newLoop`: the loop that one step of the transformation adds to the family;
* `cut_loop`: the loop `rtrans L N r x 1` is a loop of the hypermap, and the face map takes its
  last dart to its first dart;
* `TransformHard2`: the statements `AQ1`, `AQ5`, `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13`, and `AQ3`
  and `AQ4` for the new loop.  Not proved here;
* `hard_of_hard2`, `reduction_W`.
-/
import KeplerSample.TransAQ

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- The loop that one step of the transformation adds to the family. -/
noncomputable def newLoop (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  (transformList L x (N, r)).1.getLastD []

/-- The loop `rtrans L N r x 1`: the face map takes its last dart to its first dart, and it is
a loop of the hypermap. -/
theorem cut_loop (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r) (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    FLast L (transformList L x (N, r)).2 ∧ LoopList L (transformList L x (N, r)).2 := by
  obtain ⟨A, B, l, s1, hT, hrot, hG, hrn', -, -, hlk, hlz, -, -⟩ :=
    step_shape hg hm hnf hzr hz2
  obtain ⟨-, hnorm, hrN, -, -, -, -, -, -⟩ := hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hyr : lY L r x ∈ r := hrot.mem_iff.2 (by simp)
  have hyd : lY L r x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN _ hyr).1
  have hloop := hnorm.2.2.2.1 r hrN
  rw [hT]
  show FLast L ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l) ∧
    LoopList L ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l)
  generalize lZ L N r x = z at hrot hG hrn' hlz ⊢
  generalize lY L r x = y at hrot hG hrn' hlk hlz hyd ⊢
  have hn : r.length = A.length + B.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hPl : ([z] ++ (A ++ [y])).length = A.length + 2 := by simp
  have hRl : ([z] ++ (A ++ [y]) ++ l).length = A.length + 2 + l.length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hfd : ∀ j, (fList L)^[j] y ∈ dartsOfList L := by
    intro j
    induction j with
    | zero => exact hyd
    | succ j ih =>
      rw [iterate_succ_apply']
      exact fList_mem hg ih
  have hRi : ∀ j ≤ l.length,
      ([z] ++ (A ++ [y]) ++ l)[A.length + 1 + j]? = some ((fList L)^[j] y) := by
    intro j hj
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by rw [hPl]; omega)]
      show (z :: (A ++ [y]))[A.length + 1]? = some y
      simp
    | succ j =>
      have := get_app ([z] ++ (A ++ [y])) l j
      rw [hPl] at this
      rw [show A.length + 1 + (j + 1) = A.length + 2 + j by omega, this, hlk j (by omega)]
  have hR0 : ([z] ++ (A ++ [y]) ++ l)[0]? = some z := rfl
  have key : ∀ j ≤ l.length, nextEl ([z] ++ (A ++ [y]) ++ l) ((fList L)^[j] y) =
      fList L ((fList L)^[j] y) := by
    intro j hj
    have hi : A.length + 1 + j < ([z] ++ (A ++ [y]) ++ l).length := by omega
    have hel : ([z] ++ (A ++ [y]) ++ l)[A.length + 1 + j] = (fList L)^[j] y := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hi]
      exact hRi j hj
    have h := nextEl_iter hrn' hi 1
    rw [hel] at h
    by_cases hjl : j < l.length
    · rw [Nat.mod_eq_of_lt (by omega), show A.length + 1 + j + 1 = A.length + 1 + (j + 1) by omega,
        hRi (j + 1) (by omega)] at h
      exact (Option.some.inj h).symm.trans (iterate_succ_apply' _ _ _)
    · have e : A.length + 1 + j + 1 = ([z] ++ (A ++ [y]) ++ l).length := by omega
      rw [e, Nat.mod_self, hR0] at h
      have hj' : j = l.length := by omega
      have hz' : z = fList L ((fList L)^[j] y) := by
        rw [hj']
        exact hlz.symm.trans (iterate_succ_apply' _ _ _)
      exact (Option.some.inj h).symm.trans hz'
  constructor
  · have e : ([z] ++ (A ++ [y]) ++ l).getLastD default = (fList L)^[l.length] y := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hRl,
        show A.length + 2 + l.length - 1 = A.length + 1 + l.length by omega,
        hRi _ (Nat.le_refl _)]
      rfl
    show nextEl _ (([z] ++ (A ++ [y]) ++ l).getLastD default) =
      fList L (([z] ++ (A ++ [y]) ++ l).getLastD default)
    rw [e]
    exact key _ (Nat.le_refl _)
  · have hA : ∀ d ∈ z :: A, d ∈ listOfDarts L ∧
        OneStepList L d (nextEl ([z] ++ (A ++ [y]) ++ l) d) := by
      intro d hd
      obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hd
      have hi' : i ≤ A.length := by
        have := hi
        simp only [List.length_cons] at this
        omega
      have hsplit : z :: (A ++ y :: B) = (z :: A) ++ (y :: B) := by simp
      have e1 : (nextEl r)^[i] z = d := by
        have := hG i (by omega)
        rw [hsplit, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hid] at this
        exact (Option.some.inj this).symm
      have e2 : (nextEl r)^[A.length + 1] z = y := by
        have := hG (A.length + 1) (by omega)
        have g2 : (z :: (A ++ y :: B))[A.length + 1]? = some y := by
          rw [show z :: (A ++ y :: B) = (z :: (A ++ [y])) ++ B by simp,
            List.getElem?_append_left (by simp)]
          simp
        rw [g2] at this
        exact (Option.some.inj this).symm
      have hmy : (nextEl r)^[A.length - i + 1] d = y := by
        rw [← e1, ← iterate_add_apply, show A.length - i + 1 + i = A.length + 1 by omega]
        exact e2
      have c := cut_chain hrn hrot hG hrn' hd hmy (by omega) 1 (by omega)
      have hdr : d ∈ r := hrot.mem_iff.2 (by
        rw [hsplit]
        exact List.mem_append_left _ hd)
      have c' : nextEl ([z] ++ (A ++ [y]) ++ l) d = nextEl r d := c
      rw [c']
      exact hloop d hdr
    intro d hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (h | h | h) | h
    · exact hA d (List.mem_cons.2 (Or.inl h))
    · exact hA d (List.mem_cons_of_mem _ h)
    · rw [h]
      exact ⟨hyd, Or.inl (key 0 (Nat.zero_le _))⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      have e : l[k] = (fList L)^[k + 1] y :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hk]; exact hlk k hk)
      rw [e]
      exact ⟨hfd _, Or.inl (key (k + 1) (by omega))⟩

/-- The statements `AQ1`, `AQ5`, `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13` on one step of the
transformation of a marked list whose loop is not final, and the statements `AQ3` and `AQ4` for
the new loop.  Not proved here. -/
def TransformHard2 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      (transformList L x (N, r)).1.flatten.Nodup ∧
        FLast L (newLoop L N r x) ∧ LoopList L (newLoop L N r x) ∧
        (∀ d ∈ (transformList L x (N, r)).1.flatten,
          (hypermapOfList L).node d ⊆ {u | u ∈ (transformList L x (N, r)).1.flatten}) ∧
        SimpleList (quotientList L (transformList L x (N, r)).1) ∧
        FinalList L (findList (transformList L x (N, r)).1 (eList x)) ∧
        (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `TransformHard` from `ZInLoop` and `TransformHard2`: the statements `AQ3` and `AQ4` for the
loops that are kept and for the loop `rtrans L N r x 1`. -/
theorem hard_of_hard2 (hz : ZInLoop L) (hh : TransformHard2 L) : TransformHard L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨q1, q3, q4, q5, q8, q11, q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨c3, c4⟩ := cut_loop hg hm hf hzr hz2
  obtain ⟨A, B, l, s1, hT, -⟩ := step_shape hg hm hf hzr hz2
  have hnorm := hm.2.1
  have hnew : newLoop L N r x = s1 := by
    unfold newLoop
    rw [hT]
    exact List.getLastD_concat
  rw [hnew] at q3 q4
  have hcase : ∀ s ∈ (transformList L x (N, r)).1,
      s = (transformList L x (N, r)).2 ∨ s ∈ N ∨ s = s1 := by
    intro s hs
    rw [hT] at hs ⊢
    rcases List.mem_append.1 hs with h | h
    · rcases mem_of_replace N h with h | h
      · exact Or.inl (List.mem_singleton.1 h)
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (List.mem_singleton.1 h))
  refine ⟨q1, fun s hs => ?_, fun s hs => ?_, q5, q8, q11, q12, q13⟩
  · rcases hcase s hs with h | h | h
    · rw [h]
      exact c3
    · exact hnorm.2.2.1 s h
    · rw [h]
      exact q3
  · rcases hcase s hs with h | h | h
    · rw [h]
      exact c4
    · exact hnorm.2.2.2.1 s h
    · rw [h]
      exact q4

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard2` for good
lists. -/
theorem reduction_W
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard2 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_V fun L hg hn => ⟨(h L hg hn).1, hard_of_hard2 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
