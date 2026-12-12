/-
Isomorphism of graphs given as lists of faces.
After `PlaneGraphIso.thy` (Nipkow; AFP Flyspeck-Tame).

The Isabelle definitions use quotient sets; the definitions below are equivalent formulations with
bounded quantifiers, so that they are decidable for a given vertex map.
* `Cong xs ys`: `ys` is a rotation of `xs` (Isabelle: `∃ n. ys = rotate n xs`; a rotation by `n` is
  a rotation by `n mod length xs`, so the bound loses nothing).
* `PrHom φ Fs₁ Fs₂`: the images of the faces of `Fs₁` and the faces of `Fs₂` are the same up to
  rotation (Isabelle: `(map φ ` Fs₁) // {≅} = Fs₂ // {≅}`).
-/
import KeplerTame.Graph

namespace Tame

/-- A graph as a list of faces, each a list of vertices. -/
abbrev Fgraph := List (List Nat)

def fgraph (g : Graph) : Fgraph := g.faces.map (fun f => f.vertices)

/-- `ys` is a rotation of `xs`. -/
def Cong (xs ys : List Nat) : Prop := ∃ n, n < xs.length + 1 ∧ ys = xs.rotateLeft n

/-- Every face of `Fs₁` is mapped to a face of `Fs₂` up to rotation, and every face of `Fs₂` is
obtained in this way. -/
def PrHom (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : Prop :=
  (∀ F ∈ Fs₁, ∃ F' ∈ Fs₂, Cong (F.map φ) F') ∧ (∀ F' ∈ Fs₂, ∃ F ∈ Fs₁, Cong (F.map φ) F')

/-- `φ` is injective on the vertices in the list. -/
def InjOnList (φ : Nat → Nat) (vs : List Nat) : Prop := ∀ u ∈ vs, ∀ v ∈ vs, φ u = φ v → u = v

/-- Proper (orientation preserving) isomorphism. -/
def PrIso (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : Prop :=
  PrHom φ Fs₁ Fs₂ ∧ InjOnList φ Fs₁.flatten

/-- Isomorphism: proper, or proper after reversing the orientation of `Fs₂`. -/
def IsIso (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : Prop :=
  PrIso φ Fs₁ Fs₂ ∨ PrIso φ Fs₁ (Fs₂.map List.reverse)

/-- `Fs₁ ≃ Fs₂`. -/
def Iso (Fs₁ Fs₂ : Fgraph) : Prop := ∃ φ : Nat → Nat, IsIso φ Fs₁ Fs₂

instance (xs ys : List Nat) : Decidable (Cong xs ys) := by unfold Cong; infer_instance
instance (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : Decidable (PrHom φ Fs₁ Fs₂) := by
  unfold PrHom; infer_instance
instance (φ : Nat → Nat) (vs : List Nat) : Decidable (InjOnList φ vs) := by
  unfold InjOnList; infer_instance
instance (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : Decidable (PrIso φ Fs₁ Fs₂) := by
  unfold PrIso; infer_instance
instance (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : Decidable (IsIso φ Fs₁ Fs₂) := by
  unfold IsIso; infer_instance

end Tame
