/-
The enumeration of plane graphs.
Port of `Plane.thy` and `Plane1.thy` (Bauer, Nipkow; AFP Flyspeck-Tame).
-/
import KeplerTame.Graph

namespace Tame

def maxGon (p : Nat) : Nat := p + 3

def duplicateEdge (g : Graph) (f : Face) (a b : Nat) : Bool :=
  decide (2 ≤ directedLength f a b) && decide (2 ≤ directedLength f b a) &&
    decide (b ∈ g.neighbors a)

def containsUnacceptableEdgeSnd (N : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => false
  | v, w :: ws =>
    match ws with
    | [] => false
    | w' :: _ =>
      if v < w ∧ w < w' ∧ N w w' = true then true else containsUnacceptableEdgeSnd N w ws

def containsUnacceptableEdge (N : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: vs =>
    match vs with
    | [] => false
    | w :: _ => if v < w ∧ N v w = true then true else containsUnacceptableEdgeSnd N v vs

def containsDuplicateEdge (g : Graph) (f : Face) (v : Nat) (is : List Nat) : Bool :=
  containsUnacceptableEdge
    (fun i j => duplicateEdge g f (nextVertices f i v) (nextVertices f j v)) is

/-- All ways to add a final face with `n` vertices inside the nonfinal face `f`, along the edge
that starts at `v`. -/
def generatePolygon (n : Nat) (v : Nat) (f : Face) (g : Graph) : List Graph :=
  let enumeration := enumerator n f.vertices.length
  let enumeration := enumeration.filter (fun is => !containsDuplicateEdge g f v is)
  let vertexLists := enumeration.map (indexToVertexList f v)
  vertexLists.map (subdivFace g f)

def minimalFace (fs : List Face) : Face := minimal (fun f => f.vertices.length) fs

def minimalVertex (g : Graph) (f : Face) : Nat := minimal g.height f.vertices

/-- The successors of a graph: a fixed nonfinal face (a smallest one) and a fixed vertex of it are
chosen, and a final face with 3 to `p + 3` vertices is added there in all possible ways. -/
def nextPlane (p : Nat) (g : Graph) : List Graph :=
  let fs := g.nonFinals
  if fs.isEmpty then []
  else
    let f := minimalFace fs
    let v := minimalVertex g f
    (upt 3 (maxGon p + 1)).flatMap (fun i => generatePolygon i v f g)

/-- The seed graph: a polygon with `p + 3` vertices. -/
def Seed (p : Nat) : Graph := graph (maxGon p)

/-- `PlaneGraphs_p`: the final graphs generated from `Seed p`. -/
def PlaneGraphsP (p : Nat) (g : Graph) : Prop := RTranCl (nextPlane p) (Seed p) g ∧ g.final = true

/-- The plane graphs. -/
def PlaneGraphs (g : Graph) : Prop := ∃ p, PlaneGraphsP p g

end Tame
