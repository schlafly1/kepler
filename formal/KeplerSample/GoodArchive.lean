/-
Sample port: `good_list_archive` (`tame/good_list_archive.hl`): every graph of the archive is a
good list.

The check `Tame.goodListB` runs over the archive as compiled code
(`Tame.archive_goodListB`, by `native_decide`); `goodList_of_check` proves that the check implies
`GoodList`.

With it, the hypothesis `GoodLinearProgrammingResults Tame.Archive` of `no_contravening` reduces
to `LinearProgrammingResults Tame.Archive`: the linear programs exclude every graph of the
archive (`no_contravening'`).
-/
import KeplerSample.Chain
import KeplerTame.Computation.GoodList

namespace Kepler.Sample

theorem nodupB_iff (l : List (ℕ × ℕ)) : Tame.nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [Tame.nodupB]
  | cons a l ih => simp [Tame.nodupB, ih]

theorem dartList_eq (L : List (List ℕ)) : Tame.dartList L = listOfDarts L := by
  unfold Tame.dartList listOfDarts
  congr 1
  apply List.map_congr_left
  intro l _
  unfold Tame.facePairs listPairs
  rw [rotateLeft_eq_rotate]

/-- The check implies the property. -/
theorem goodList_of_check {L : List (List ℕ)} (h : Tame.goodListB L = true) : GoodList L := by
  unfold Tame.goodListB at h
  simp only [Bool.and_eq_true, List.all_eq_true, dartList_eq, nodupB_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun l hl e => ?_, fun d hd => ?_⟩
  · have := h2 l hl
    rw [e] at this
    simp at this
  · have := h3 d hd
    simpa using this

/-- `good_list_archive`: every graph of the archive is a good list. -/
theorem good_list_archive : ∀ L ∈ Tame.Archive, GoodList L := fun L hL =>
  goodList_of_check (List.all_eq_true.1 Tame.archive_goodListB L hL)

/-- The second half of `good_linear_programming_results`: the linear programs exclude every
graph of the list.  Not proved here. -/
def LinearProgrammingResults (a : List (List (List ℕ))) : Prop :=
  ∀ V : Set Space, Flyspeck.P_lp_ineqs → lpMainEstimate →
    (∃ L ∈ a, (hypermapOfFan V (ESTD V)).Iso (hypermapOfList L)) → ¬ contravening V

theorem good_lp_archive (h : LinearProgrammingResults Tame.Archive) :
    GoodLinearProgrammingResults Tame.Archive := ⟨good_list_archive, h⟩

/-- `no_contravening`, with `good_list_archive`. -/
theorem no_contravening' (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (hmain : lpMainEstimate) (hclass : Tame.TameClassification)
    (hplane : RestrictedHypermapsArePlanegraphs) (hcorr : TameCorrespondenceIso)
    (hlp : LinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V :=
  no_contravening ineqs lp hmain hclass hplane hcorr (good_lp_archive hlp) V

end Kepler.Sample
