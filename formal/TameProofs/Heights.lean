/-
Every vertex of a graph of the enumeration has a height.

This is not used in the proof of the classification.  It supports the comparison of the Lean
definitions with those of Isabelle and HOL Light: there the height of a vertex is `heights g ! v`
(`EL v (heights g)`), which is unspecified for `v` out of range, and here it is
`g.heights.getD v 0`.  The lemmas below show that on the graphs of the enumeration the index is
always in range, so that the two agree.
-/
import TameProofs.Completeness

namespace Tame

/-- There is a height for each vertex. -/
def HeightsOk (g : Graph) : Prop := g.heights.length = g.countVertices

theorem heightsOk_makeFaceFinal {g : Graph} (f : Face) (h : HeightsOk g) :
    HeightsOk (makeFaceFinal f g) := h

theorem heightsOk_splitFace {g : Graph} (u v : Nat) (f : Face) (ws : List Nat) (h : HeightsOk g) :
    HeightsOk (splitFace g u v f ws).2.2 := by
  unfold HeightsOk at *
  simp [splitFace, heightsNewVertices, h]

theorem heightsOk_subdivFace' : ∀ (vos : List (Option Nat)) (g : Graph) (f : Face) (u n : Nat),
    HeightsOk g → HeightsOk (subdivFace' g f u n vos) := by
  intro vos
  induction vos with
  | nil => intro g f u n h; exact heightsOk_makeFaceFinal f h
  | cons vo vos ih =>
    intro g f u n h
    cases vo with
    | none => exact ih g f u (n + 1) h
    | some v =>
      simp only [subdivFace']
      split
      · exact ih g f v 0 h
      · exact ih _ _ v 0 (heightsOk_splitFace u v f _ h)

theorem heightsOk_nextPlane {p : Nat} {g g' : Graph} (h : g' ∈ nextPlane p g) (hg : HeightsOk g) :
    HeightsOk g' := by
  obtain ⟨_, i, _, _, hgp⟩ := nextPlane_cases h
  obtain ⟨is, _, _, rfl⟩ := generatePolygon_cases hgp
  exact heightsOk_subdivFace' _ g _ _ 0 hg

theorem heightsOk_Seed (p : Nat) : HeightsOk (Seed p) := by
  simp [HeightsOk, Seed, graph]

/-- A graph generated from the seed has a height for each vertex. -/
theorem heights_length {p : Nat} {g : Graph} (hr : RTranCl (nextPlane p) (Seed p) g) :
    g.heights.length = g.countVertices :=
  RTranCl_inv (P := HeightsOk) (fun _ _ h hg => heightsOk_nextPlane h hg) hr (heightsOk_Seed p)

/-- In a graph generated from the seed, every vertex of a face has a height and a face list. -/
theorem vertex_in_range {p : Nat} {g : Graph} (hr : RTranCl (nextPlane p) (Seed p) g)
    {f : Face} (hf : f ∈ g.faces) {v : Nat} (hv : v ∈ f.vertices) :
    v < g.heights.length ∧ v < g.faceListAt.length := by
  have hi : Inv g := RTranCl_inv (P := Inv) (fun _ _ h hg => inv_nextPlane h hg) hr (inv_Seed p)
  rw [heights_length hr, hi.len]
  exact ⟨hi.subset f hf v hv, hi.subset f hf v hv⟩

end Tame
