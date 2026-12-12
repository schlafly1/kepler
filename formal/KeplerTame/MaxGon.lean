/-
A tame plane graph is generated from a seed with at most six vertices (`tame5` in Isabelle).

The final face of the seed, a polygon with `p + 3` vertices, is never changed by the enumeration:
every step replaces a nonfinal face only.  So it is a face of every generated graph, and a tame
graph has no face with more than six vertices.
-/
import KeplerTame.Classification

namespace Tame

theorem mem_replace_of_ne {x a : Face} {ys fs : List Face} (h : a ∈ fs) (hne : a ≠ x) :
    a ∈ replace x ys fs := by
  induction fs with
  | nil => cases h
  | cons z zs ih =>
    unfold replace
    split
    · rename_i hz
      rcases List.mem_cons.1 h with rfl | h'
      · exact absurd hz hne
      · exact List.mem_append_right _ h'
    · rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h')

theorem ne_of_final {a f : Face} (ha : a.final = true) (hf : f.final = false) : a ≠ f := by
  intro h; rw [h, hf] at ha; cases ha

theorem mem_makeFaceFinal {a f : Face} {g : Graph} (h : a ∈ g.faces) (ha : a.final = true)
    (hf : f.final = false) : a ∈ (makeFaceFinal f g).faces :=
  mem_replace_of_ne h (ne_of_final ha hf)

theorem mem_splitFace {a f : Face} {g : Graph} (u v : Nat) (ws : List Nat) (h : a ∈ g.faces)
    (hne : a ≠ f) : a ∈ (splitFace g u v f ws).2.2.faces := by
  simp only [splitFace]
  exact List.mem_append_left _ (mem_replace_of_ne h hne)

theorem splitFace_snd_nonfinal (g : Graph) (u v : Nat) (f : Face) (ws : List Nat) :
    (splitFace g u v f ws).2.1.final = false := by
  simp [splitFace, split_face]

theorem mem_subdivFace' {a : Face} (ha : a.final = true) :
    ∀ (vos : List (Option Nat)) (g : Graph) (f : Face) (u n : Nat), a ∈ g.faces → f.final = false →
      a ∈ (subdivFace' g f u n vos).faces := by
  intro vos
  induction vos with
  | nil => intro g f u n h hf; exact mem_makeFaceFinal h ha hf
  | cons vo vos ih =>
    intro g f u n h hf
    cases vo with
    | none => exact ih g f u (n + 1) h hf
    | some v =>
      simp only [subdivFace']
      split
      · exact ih g f v 0 h hf
      · exact ih _ _ v 0 (mem_splitFace u v _ h (ne_of_final ha hf))
          (splitFace_snd_nonfinal g u v f _)

theorem minimal_mem {α : Type} [Inhabited α] (m : α → Nat) :
    ∀ (xs : List α), xs ≠ [] → minimal m xs ∈ xs := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    unfold minimal
    split
    · exact List.mem_cons_self
    · rename_i hxs
      have hne : xs ≠ [] := by intro h; rw [h] at hxs; exact hxs rfl
      dsimp only
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hne)

theorem mem_nextPlane {a : Face} (ha : a.final = true) {p : Nat} {g g' : Graph}
    (hg' : g' ∈ nextPlane p g) (h : a ∈ g.faces) : a ∈ g'.faces := by
  unfold nextPlane at hg'
  by_cases hfs : g.nonFinals.isEmpty = true
  · simp [hfs] at hg'
  · simp only [hfs] at hg'
    have hne : g.nonFinals ≠ [] := by intro h; rw [h] at hfs; exact hfs rfl
    have hf : (minimalFace g.nonFinals).final = false := by
      have := minimal_mem (fun f : Face => f.vertices.length) g.nonFinals hne
      have := (List.mem_filter.1 this).2
      simpa [minimalFace] using this
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hg'
    unfold generatePolygon at hi
    obtain ⟨vs, _, rfl⟩ := List.mem_map.1 hi
    exact mem_subdivFace' ha _ g _ _ 0 h hf

/-- The final face of the seed. -/
def seedFace (p : Nat) : Face := ⟨List.range (maxGon p), true⟩

theorem seedFace_mem {p : Nat} {g h : Graph} (hr : RTranCl (nextPlane p) g h)
    (hg : seedFace p ∈ g.faces) : seedFace p ∈ h.faces := by
  induction hr with
  | refl => exact hg
  | step hmem _ ih => exact ih (mem_nextPlane rfl hmem hg)

/-- A tame plane graph is generated from a seed with at most six vertices. -/
theorem tameMaxGon : TameMaxGon := by
  intro p g hr _ ht
  have hmem : seedFace p ∈ g.faces :=
    seedFace_mem hr (by simp [Seed, graph, seedFace])
  have := (ht.1 _ hmem).2
  simp [seedFace, maxGon] at this
  omega

end Tame
