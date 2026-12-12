/-
The invariant of the plane graph enumeration.

`Inv` is internal to the proof that the pruned enumeration is complete: it does not occur in the
statement of the classification.  It is weaker than the invariant `inv` of `Invariants.thy`
(Bauer, Nipkow; AFP Flyspeck-Tame): it has just what the lower bound for the total weight of a
final graph needs.
-/
import KeplerTame.Generator

namespace Tame

/-- `(a, b) ∈ ℰ f`: `b` follows `a` in the face `f`. -/
def Face.Edge (f : Face) (a b : Nat) : Prop := a ∈ f.vertices ∧ b = nextVertex f a

/-- `(a, b) ∈ ℰ g`. -/
def Graph.Edge (g : Graph) (a b : Nat) : Prop := ∃ f ∈ g.faces, f.Edge a b

/-- The invariant of the enumeration. -/
structure Inv (g : Graph) : Prop where
  /-- A face has at least three vertices, all distinct. -/
  faces_ok : ∀ f ∈ g.faces, 3 ≤ f.vertices.length ∧ f.vertices.Nodup
  /-- There is a list of faces for each vertex. -/
  len : g.faceListAt.length = g.countVertices
  /-- The faces at a vertex are the faces that contain it, with multiplicity. -/
  facesAt : ∀ v, v < g.countVertices →
    (g.facesAt v).Perm (g.faces.filter (fun f => decide (v ∈ f.vertices)))
  /-- The vertices of the faces are vertices of the graph. -/
  subset : ∀ f ∈ g.faces, ∀ v ∈ f.vertices, v < g.countVertices
  /-- Each edge has an opposite edge. -/
  sym : ∀ a b, g.Edge a b → g.Edge b a

/-- `notame7` of `Generator.thy`: the negation of the three tests used for pruning. -/
def notame7 (g : Graph) : Prop :=
  ¬ (tame10ub g ∧ tame11b g ∧ squanderLowerBound g < squanderTarget)

end Tame
