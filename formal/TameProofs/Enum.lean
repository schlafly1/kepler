/-
The pruned successors are successors of the plane graph enumeration.
-/
import TameProofs.Invariants

namespace Tame

theorem enumTab_eq : ∀ i : Fin 9, ∀ j : Fin 9,
    (enumTab.getD i.val #[]).getD j.val [] = enumerator i.val j.val := by decide +kernel

/-- `enum_enumerator`. -/
theorem enum_enumerator (inner outer : Nat) : enum inner outer = enumerator inner outer := by
  unfold enum
  split
  · rename_i h
    exact enumTab_eq ⟨inner, h.1⟩ ⟨outer, h.2⟩
  · rfl

/-- `genPolyTame_spec`. -/
theorem genPolyTame_spec (n v : Nat) (f : Face) (g : Graph) :
    generatePolygonTame n v f g = (generatePolygon n v f g).filter (fun g' => !notame g') := by
  simp [generatePolygonTame, generatePolygon, enum_enumerator]

theorem mem_polysizes {p : Nat} {g : Graph} {n : Nat} :
    n ∈ polysizes p g ↔
      (3 ≤ n ∧ n < maxGon p + 1) ∧ squanderLowerBound g + squanderFace n < squanderTarget := by
  simp only [polysizes, upt, List.mem_filter, List.mem_range'_1, decide_eq_true_eq, maxGon]
  omega

/-- `next_tame0_subset_plane`. -/
theorem nextTame0_subset_plane {p : Nat} {g g' : Graph} (h : g' ∈ nextTame0 p g) :
    g' ∈ nextPlane p g := by
  unfold nextTame0 at h
  unfold nextPlane
  by_cases hfs : g.nonFinals.isEmpty = true
  · simp [hfs] at h
  · simp only [hfs] at h ⊢
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.1 h
    rw [genPolyTame_spec] at hg
    refine List.mem_flatMap.2 ⟨i, ?_, (List.mem_filter.1 hg).1⟩
    have := (mem_polysizes.1 hi).1
    simp only [upt, List.mem_range'_1, maxGon] at this ⊢
    omega

end Tame
