/-
Sample port, stage 34 of `restricted_hypermaps_are_planegraphs_v4`: the family after one step
of the transformation is a normal family, and the statement `AQ11` (`tame/AQ11.hl`).

* `fam_cases`: a loop of the new family is the loop `rtrans L N r x 1`, a loop of the family,
  or the new loop;
* `normal_new`: the new family is a normal family (the statements `AQ1`, ..., `AQ5`);
* `aq11`: the loop of the new family with the dart `e_list x` is final;
* `TransformHard5`: the statements `AQ8`, `AQ9`, `AQ12`, `AQ13`.  Not proved here;
* `hard4_of_hard5`, `reduction_Z`.
-/
import KeplerSample.NewFamily

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- A loop of the new family is the loop `rtrans L N r x 1`, a loop of the family other than
`r`, or the new loop. -/
theorem fam_cases (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r) (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    (∀ s ∈ (transformList L x (N, r)).1,
      s = (transformList L x (N, r)).2 ∨ s ∈ N ∨ s = newLoop L N r x) ∧
      (∀ s ∈ N, s ≠ r → s ∈ (transformList L x (N, r)).1) ∧
      (transformList L x (N, r)).2 ∈ (transformList L x (N, r)).1 ∧
      (transformList L x (N, r)).2 ≠ [] ∧ newLoop L N r x ≠ [] := by
  obtain ⟨A, B, l, s1, hT, -, -, -, -, -, -, -, -, hs1⟩ := step_shape hg hm hnf hzr hz2
  have hrN := hm.2.2.1
  have hnew : newLoop L N r x = s1 := by
    unfold newLoop
    rw [hT]
    exact List.getLastD_concat
  rw [hnew, hT]
  refine ⟨fun s hs => ?_, fun s hs hne => List.mem_append_left _ (mem_replace_keep _ N hs hne),
    List.mem_append_left _ (mem_replace_new (by simp) N hrN), by simp, hs1⟩
  rcases List.mem_append.1 hs with h | h
  · rcases mem_of_replace N h with h | h
    · exact Or.inl (List.mem_singleton.1 h)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_singleton.1 h))

/-- The family after one step of the transformation is a normal family. -/
theorem normal_new (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    NormalList L (transformList L x (N, r)).1 := by
  obtain ⟨c1, c5⟩ := new_family_ok hg hn hm hnf hzr hz2
  obtain ⟨a3, a4⟩ := cut_loop hg hm hnf hzr hz2
  obtain ⟨-, b3, b4⟩ := new_loop_ok hg hn hm hnf hzr hz2
  obtain ⟨hcase, -, -, hne1, hne2⟩ := fam_cases hg hm hnf hzr hz2
  have hnorm := hm.2.1
  refine ⟨c1, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, c5⟩
  · rcases hcase s hs with h | h | h
    · rw [h]
      exact hne1
    · exact hnorm.2.1 s h
    · rw [h]
      exact hne2
  · rcases hcase s hs with h | h | h
    · rw [h]
      exact a3
    · exact hnorm.2.2.1 s h
    · rw [h]
      exact b3
  · rcases hcase s hs with h | h | h
    · rw [h]
      exact a4
    · exact hnorm.2.2.2.1 s h
    · rw [h]
      exact b4

/-- `AQ11`: the loop of the new family with the dart `e_list x` is final. -/
theorem aq11 (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    FinalList L (findList (transformList L x (N, r)).1 (eList x)) := by
  obtain ⟨c1, -⟩ := new_family_ok hg hn hm hnf hzr hz2
  obtain ⟨-, hkeep, -⟩ := fam_cases hg hm hnf hzr hz2
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, hfin, -, -⟩ := hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  have hfr : fList L x ∈ r := by
    rw [← hnext]
    exact nextEl_mem hrn hxr
  have hfd : fList L x ∈ dartsOfList L := fList_mem hg hxd
  have hex : eList x ∈ (hypermapOfList L).node (fList L x) := by
    rw [list_node_eq hg hn hfd]
    exact ⟨eList_mem hg hxd, (fList_fst hg hxd).symm⟩
  have hexN : eList x ∈ N.flatten :=
    hnorm.2.2.2.2 _ (List.mem_flatten.2 ⟨r, hrN, hfr⟩) hex
  obtain ⟨s, hs, hexs⟩ := List.mem_flatten.1 hexN
  rw [findList_eq hnorm.1 hs hexs] at hfin
  have hne : s ≠ r := fun e => hnf (e ▸ hfin)
  rw [findList_eq c1 (hkeep s hs hne) hexs]
  exact hfin

/-- The statements `AQ8`, `AQ9`, `AQ12`, `AQ13` on one step of the transformation of a marked
list whose loop is not final.  Not proved here. -/
def TransformHard5 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      SimpleList (quotientList L (transformList L x (N, r)).1) ∧
        (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `TransformHard4` from `ZInLoop` and `TransformHard5`: the statement `AQ11`. -/
theorem hard4_of_hard5 (hz : ZInLoop L) (hh : TransformHard5 L) : TransformHard4 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨q8, q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
  exact ⟨q8, aq11 hg hn hm hf hzr hz2, q12, q13⟩

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard5` for good
lists. -/
theorem reduction_Z
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard5 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_Y fun L hg hn => ⟨(h L hg hn).1, hard4_of_hard5 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
