/-
The pruned enumeration loses no tame graph.
Port of `TameProps.thy` (the two lemmas on filtered successor functions), the end of
`GeneratorProps.thy` and `TameEnumProps.thy` (Bauer, Nipkow; AFP Flyspeck-Tame).
-/
import KeplerTame.Classification
import TameProofs.Enum
import TameProofs.Mono
import TameProofs.LowerBound
import TameProofs.Step

namespace Tame

/-- `filter_tame_succs`. -/
theorem filter_tame_succs {P : Graph → Prop} {succs : Graph → List Graph} {ok : Graph → Bool}
    (invP : ∀ g g', g' ∈ succs g → P g → P g')
    (fin : ∀ g, g.final = true → succs g = [])
    (okU : ∀ g, P g → ok g = false → g.final = true ∧ ¬ tame g)
    {g g' : Graph} (h : RTranCl succs g g') :
    P g → g'.final = true → tame g' → RTranCl (fun g => (succs g).filter ok) g g' := by
  induction h with
  | refl g => intro _ _ _; exact RTranCl.refl _
  | @step g g1 h hmem hr ih =>
    intro hP hf ht
    have hP1 := invP _ _ hmem hP
    cases hok : ok g1 with
    | true => exact RTranCl.step (List.mem_filter.2 ⟨hmem, hok⟩) (ih hP1 hf ht)
    | false =>
      obtain ⟨hfin, hnt⟩ := okU _ hP1 hok
      cases hr with
      | refl => exact absurd ht hnt
      | step hm _ => rw [fin _ hfin] at hm; cases hm

/-- `RTranCl_inv`. -/
theorem RTranCl_inv {α : Type} {P : α → Prop} {f : α → List α}
    (inv : ∀ g g', g' ∈ f g → P g → P g') {g g' : α} (h : RTranCl f g g') : P g → P g' := by
  induction h with
  | refl g => exact id
  | step hmem _ ih => exact fun hP => ih (inv _ _ hmem hP)

/-- `filterout_untame_succs`. -/
theorem filterout_untame_succs {P U : Graph → Prop} {f f' : Graph → List Graph}
    (invP : ∀ g g', g' ∈ f g → P g → P g')
    (invPU : ∀ g g', g' ∈ f g → P g ∧ U g → P g' ∧ U g')
    (untame : ∀ g, g.final = true → P g ∧ U g → ¬ tame g)
    (newU : ∀ g g', P g → g' ∈ f g → g' ∉ f' g → U g')
    {g g' : Graph} (h : RTranCl f g g') :
    P g → g'.final = true → tame g' → RTranCl f' g g' := by
  induction h with
  | refl g => intro _ _ _; exact RTranCl.refl _
  | @step g g1 h hmem hr ih =>
    intro hP hf ht
    have hP1 := invP _ _ hmem hP
    by_cases hm : g1 ∈ f' g
    · exact RTranCl.step hm (ih hP1 hf ht)
    · have hU := newU _ _ hP hmem hm
      exact absurd ht (untame _ hf (RTranCl_inv invPU hr ⟨hP1, hU⟩))

/-- `untame_notame`. -/
theorem untame_notame {g : Graph} (hf : g.final = true) (hi : Inv g) (hn : notame7 g) :
    ¬ tame g := by
  intro ht
  apply hn
  obtain ⟨_, h10, _, h11b, _, w, ha, hw⟩ := ht
  exact ⟨h10.2, h11b, Nat.lt_of_le_of_lt (total_weight_lowerbound hi hf
    ⟨‹_›, h10, ‹_›, h11b, ‹_›, w, ha, hw⟩ ha hw) hw⟩

/-- `untame_negFin`. -/
theorem untame_negFin {g : Graph} (hi : Inv g) (hf : g.final = true) (ht : tame g) :
    is_tame g = true := by
  have ht' := ht
  obtain ⟨_, h10, h11a, _, h12, w, ha, hw⟩ := ht
  have h13 := Nat.lt_of_le_of_lt (total_weight_lowerbound hi hf ht' ha hw) hw
  simp [is_tame, is_tame13a, h10, h11a, h12, h13]

/-- `next_tame0_comp`. -/
theorem nextTame0_comp {p : Nat} {g : Graph} (hr : RTranCl (nextPlane p) (Seed p) g)
    (hf : g.final = true) (ht : tame g) : RTranCl (nextTame0 p) (Seed p) g :=
  filterout_untame_succs (P := Inv) (U := notame7)
    (fun _ _ h hi => inv_nextPlane h hi)
    (fun _ _ h hi => ⟨inv_nextPlane h hi.1, notame7_nextPlane h hi.1 hi.2⟩)
    (fun _ hf h => untame_notame hf h.1 h.2)
    (fun _ _ hi h hn => excess_notame hi h hn)
    hr (inv_Seed p) hf ht

/-- `next_tame_comp`. -/
theorem nextTame_comp {p : Nat} {g : Graph} (hr : RTranCl (nextTame0 p) (Seed p) g)
    (hf : g.final = true) (ht : tame g) : RTranCl (nextTame p) (Seed p) g :=
  filter_tame_succs (P := Inv) (ok := fun g => !g.final || is_tame g)
    (fun _ _ h hi => inv_nextPlane (nextTame0_subset_plane h) hi)
    (fun g h => by unfold Graph.final at h; simp [nextTame0, h])
    (fun g hi hok => by
      have hfin : g.final = true := by
        cases hgf : g.final <;> simp [hgf] at hok ⊢
      refine ⟨hfin, fun ht => ?_⟩
      simp [untame_negFin hi hfin ht] at hok)
    hr (inv_Seed p) hf ht

/-- The pruned enumeration loses no tame graph (`TameEnum_comp`). -/
theorem tameEnumComplete : TameEnumComplete :=
  fun _ _ hr hf ht => nextTame_comp (nextTame0_comp hr hf ht) hf ht

end Tame
