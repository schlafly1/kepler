/-
The enumeration of tame plane graphs: the plane graph enumeration with pruning.
Port of `Generator.thy` and `TameEnum.thy` (Bauer, Nipkow; AFP Flyspeck-Tame).
-/
import KeplerTame.Plane
import KeplerTame.Tame

namespace Tame

/-! ### Lower bounds for the total weight -/

def faceSquanderLowerBound (g : Graph) : Nat :=
  listSum g.finals (fun f => squanderFace f.vertices.length)

def excessAtType (t q e : Nat) : Nat :=
  if e = 0 then
    if 7 < t + q then squanderTarget
    else squanderVertex t q - t * squanderFace 3 - q * squanderFace 4
  else if t + q + e ≠ 6 then 0
  else if t = 5 then excessTCount else squanderTarget

def ExcessAt (g : Graph) (v : Nat) : Nat :=
  if !g.finalVertex v then 0 else excessAtType (g.tri v) (g.quad v) (g.except v)

def ExcessTable (g : Graph) (vs : List Nat) : List (Nat × Nat) :=
  (vs.filter (fun v => 0 < ExcessAt g v)).map (fun v => (v, ExcessAt g v))

def deleteAround (g : Graph) (v : Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  let fs := g.facesAt v
  let ws := fs.flatMap (fun f =>
    if f.vertices.length = 4 then [nextVertex f v, nextVertices f 2 v] else [nextVertex f v])
  removeKeyList ws ps

theorem length_deleteAround (g : Graph) (v : Nat) (ps : List (Nat × Nat)) :
    (deleteAround g v ps).length ≤ ps.length :=
  length_removeKeyList _ _

def ExcessNotAtRec : List (Nat × Nat) → Graph → Nat
  | [], _ => 0
  | (x, y) :: ps, g =>
    max (ExcessNotAtRec ps g) (y + ExcessNotAtRec (deleteAround g x ps) g)
termination_by ps => ps.length
decreasing_by
  · simp
  · simp only [List.length_cons]
    exact Nat.lt_succ_of_le (length_deleteAround g x ps)

def ExcessNotAt (g : Graph) (vOpt : Option Nat) : Nat :=
  let ps := ExcessTable g g.vertices
  match vOpt with
  | none => ExcessNotAtRec ps g
  | some v => ExcessNotAtRec (deleteAround g v ps) g

def squanderLowerBound (g : Graph) : Nat := faceSquanderLowerBound g + ExcessNotAt g none

/-! ### Tame graph enumeration -/

def is_tame13a (g : Graph) : Bool := squanderLowerBound g < squanderTarget

def notame (g : Graph) : Bool := !(decide (tame10ub g) && decide (tame11b g))

def generatePolygonTame (n : Nat) (v : Nat) (f : Face) (g : Graph) : List Graph :=
  let enumeration := enum n f.vertices.length
  let enumeration := enumeration.filter (fun is => !containsDuplicateEdge g f v is)
  let vertexLists := enumeration.map (indexToVertexList f v)
  (vertexLists.map (subdivFace g f)).filter (fun g' => !notame g')

def polysizes (p : Nat) (g : Graph) : List Nat :=
  let lb := squanderLowerBound g
  (upt 3 (maxGon p + 1)).filter (fun n => lb + squanderFace n < squanderTarget)

def nextTame0 (p : Nat) (g : Graph) : List Graph :=
  let fs := g.nonFinals
  if fs.isEmpty then []
  else
    let f := minimalFace fs
    let v := minimalVertex g f
    (polysizes p g).flatMap (fun i => generatePolygonTame i v f g)

def is_tame (g : Graph) : Bool :=
  decide (tame10 g) && decide (tame11a g) && decide (tame12o g) && is_tame13a g

/-- The successors of a graph in the pruned enumeration. -/
def nextTame (p : Nat) (g : Graph) : List Graph :=
  (nextTame0 p g).filter (fun g => !g.final || is_tame g)

/-- `TameEnum_p`: the final graphs generated from `Seed p` by the pruned enumeration. -/
def TameEnumP (p : Nat) (g : Graph) : Prop := RTranCl (nextTame p) (Seed p) g ∧ g.final = true

theorem nextTame_of_final {p : Nat} {g : Graph} (h : g.final = true) : nextTame p g = [] := by
  unfold Graph.final at h
  simp [nextTame, nextTame0, h]

end Tame
