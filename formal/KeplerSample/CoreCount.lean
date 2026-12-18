/-
Sample port, stage 36 of `restricted_hypermaps_are_planegraphs_v4`: the statement `AQ9`
(`tame/AQ9.hl`): every vertex of the cores of the loops of the family after one step of the
transformation is in more than one core.

A vertex of the core of `r` is in the core of the loop `rtrans L N r x 1` or in the core of the
new loop, and the vertices of the new darts are in both.

* `count_two`: lists;
* `aq9`;
* `TransformHard7`: the statements `AQ12`, `AQ13`.  Not proved here;
* `hard6_of_hard7`, `reduction_AB`.
-/
import KeplerSample.CoreNodup

namespace Kepler.Sample
open Set Function

theorem count_two {Q1 Q2 : List (List ℕ)} {a b c : List ℕ} {v : ℕ}
    (hold : 1 < ((Q1 ++ c :: Q2).filter fun l => decide (v ∈ l)).length ∨ (v ∈ a ∧ v ∈ b))
    (hc : v ∈ c → v ∈ a ∨ v ∈ b) :
    1 < ((Q1 ++ [a] ++ Q2 ++ [b]).filter fun l => decide (v ∈ l)).length := by
  simp only [← List.countP_eq_length_filter, List.countP_append, List.countP_cons,
    List.countP_nil] at hold ⊢
  generalize List.countP (fun l => decide (v ∈ l)) Q1 = d at hold ⊢
  generalize List.countP (fun l => decide (v ∈ l)) Q2 = e at hold ⊢
  by_cases ha : v ∈ a <;> by_cases hb : v ∈ b <;> by_cases hc' : v ∈ c <;>
    simp [ha, hb, hc'] at hold hc ⊢ <;> omega

section
variable {L : List (List ℕ)}

/-- `AQ9`: every vertex of the cores of the loops of the family after one step of the
transformation is in more than one core. -/
theorem aq9 (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    ∀ v ∈ (quotientList L (transformList L x (N, r)).1).flatten,
      1 < ((quotientList L (transformList L x (N, r)).1).filter
        fun l => decide (v ∈ l)).length := by
  obtain ⟨A, l, s1, m', l', hT, hrotc, -, e1, e2⟩ := step_cores hg hn hm hnf hzr hz2
  have hrN := hm.2.2.1
  have hold := hm.2.2.2.2.1.2
  obtain ⟨N1, N2, hN, hrep⟩ :=
    replace_split (ys := [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l]) hrN
  rw [hT]
  dsimp only
  rw [hrep]
  clear hT hrep
  generalize [lZ L N r x] ++ (A ++ [lY L r x]) ++ l = R' at e1 ⊢
  have eo : quotientList L N = N1.map (core L) ++ core L r :: N2.map (core L) := by
    rw [hN]
    simp [quotientList]
  have en : quotientList L (N1 ++ [R'] ++ N2 ++ [s1]) =
      N1.map (core L) ++ [core L R'] ++ N2.map (core L) ++ [core L s1] := by
    simp [quotientList]
  rw [eo] at hold
  rw [en]
  have hcr : ∀ v, v ∈ core L r ↔
      v ∈ [(lY L r x).1] ++ l' ++ ([(lZ L N r x).1] ++ m') := fun v => hrotc.mem_iff
  intro v hv
  refine count_two (c := core L r) ?_ fun h => ?_
  · by_cases hvl : v ∈ l.map Prod.fst
    · refine Or.inr ⟨?_, ?_⟩
      · rw [e1]
        exact List.mem_append_right _ (List.mem_append_right _ hvl)
      · rw [e2]
        exact List.mem_append_left _ (List.mem_reverse.2 hvl)
    · refine Or.inl (hold v ?_)
      have hcv := hcr v
      rw [e1, e2] at hv
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.mem_append,
        List.mem_cons, List.mem_reverse, List.append_nil, List.not_mem_nil, or_false] at hv hcv ⊢
      tauto
  · have hcv := (hcr v).1 h
    rw [e1, e2]
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
      or_false] at hcv ⊢
    tauto

/-- The statements `AQ12`, `AQ13` on one step of the transformation of a marked list whose loop
is not final.  Not proved here. -/
def TransformHard7 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `TransformHard6` from `ZInLoop` and `TransformHard7`: the statement `AQ9`. -/
theorem hard6_of_hard7 (hz : ZInLoop L) (hh : TransformHard7 L) : TransformHard6 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
  exact ⟨aq9 hg hn hm hf hzr hz2, q12, q13⟩

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard7` for good
lists. -/
theorem reduction_AB
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard7 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_AA fun L hg hn => ⟨(h L hg hn).1, hard6_of_hard7 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
