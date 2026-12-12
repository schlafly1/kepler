/-
Graphs as lists of faces, and the subdivision of a face.
Port of `Graph.thy`, `Enumerator.thy` and `FaceDivision.thy` (Bauer, Nipkow; AFP Flyspeck-Tame).
-/
import KeplerTame.ListAux

namespace Tame

/-- A face: a list of vertices and a flag (Isabelle: `Final | Nonfinal`). -/
structure Face where
  vertices : List Nat
  final : Bool
deriving DecidableEq, Repr, Inhabited

def Face.setFinal (f : Face) : Face := ⟨f.vertices, true⟩

/-- `f • v`: the successor of `v` in the face `f`. -/
def nextVertex (f : Face) (v : Nat) : Nat :=
  nextElem f.vertices (f.vertices.headD 0) v

/-- `f^n • v`. -/
def nextVertices (f : Face) (n : Nat) (v : Nat) : Nat := iter (nextVertex f) n v

/-- Isabelle: `Graph fs n f h` with faces, number of vertices, the faces at each vertex and the
height of each vertex. -/
structure Graph where
  faces : List Face
  countVertices : Nat
  faceListAt : List (List Face)
  heights : List Nat
deriving DecidableEq, Repr, Inhabited

namespace Graph

/-- `vertices g = [0 ..< countVertices g]`. -/
def vertices (g : Graph) : List Nat := List.range g.countVertices

def facesAt (g : Graph) (v : Nat) : List Face := g.faceListAt.getD v []

def height (g : Graph) (v : Nat) : Nat := g.heights.getD v 0

def finals (g : Graph) : List Face := g.faces.filter (fun f => f.final)

def nonFinals (g : Graph) : List Face := g.faces.filter (fun f => !f.final)

/-- A graph is final when it has no nonfinal face. -/
def final (g : Graph) : Bool := g.nonFinals.isEmpty

def finalVertex (g : Graph) (v : Nat) : Bool := (g.facesAt v).all (fun f => f.final)

def degree (g : Graph) (v : Nat) : Nat := (g.facesAt v).length

def tri (g : Graph) (v : Nat) : Nat :=
  ((g.facesAt v).filter (fun f => f.final && f.vertices.length == 3)).length

def quad (g : Graph) (v : Nat) : Nat :=
  ((g.facesAt v).filter (fun f => f.final && f.vertices.length == 4)).length

def except (g : Graph) (v : Nat) : Nat :=
  ((g.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length

def vertextype (g : Graph) (v : Nat) : Nat × Nat × Nat := (g.tri v, g.quad v, g.except v)

def neighbors (g : Graph) (v : Nat) : List Nat := (g.facesAt v).map (fun f => nextVertex f v)

end Graph

/-- The polygon with `n` vertices: one final face and one nonfinal face (the outside). -/
def graph (n : Nat) : Graph :=
  let vs := List.range n
  let fs : List Face := [⟨vs, true⟩, ⟨vs.reverse, false⟩]
  ⟨fs, n, List.replicate n fs, List.replicate n 0⟩

def directedLength (f : Face) (a b : Nat) : Nat :=
  if a = b then 0 else (between f.vertices a b).length + 1

/-! ### Enumeration of patches (`Enumerator.thy`) -/

def enumBase (nmax : Nat) : List (List Nat) := (List.range (nmax + 1)).map (fun i => [i])

def enumAppend (nmax : Nat) (iss : List (List Nat)) : List (List Nat) :=
  iss.flatMap (fun is => (upt (is.getLastD 0) (nmax + 1)).map (fun n => is ++ [n]))

/-- All index lists `[0, a₁, …, outer - 1]` of length `inner`, weakly increasing. -/
def enumerator (inner outer : Nat) : List (List Nat) :=
  let nmax := outer - 2
  let k := inner - 3
  (iter (enumAppend nmax) k (enumBase nmax)).map (fun is => [0] ++ is ++ [outer - 1])

/-- The table of `enumerator inner outer` for `inner, outer < 9`. -/
def enumTab : Array (Array (List (List Nat))) :=
  Array.ofFn (n := 9) (fun i => Array.ofFn (n := 9) (fun j => enumerator i.val j.val))

/-- `enumerator`, looked up in the table where possible (as `enum` in `Enumerator.thy`). -/
def enum (inner outer : Nat) : List (List Nat) :=
  if inner < 9 ∧ outer < 9 then (enumTab.getD inner #[]).getD outer []
  else enumerator inner outer

def hideDupsRec {α : Type} [DecidableEq α] : α → List α → List (Option α)
  | _, [] => []
  | a, b :: bs => if a = b then none :: hideDupsRec b bs else some b :: hideDupsRec b bs

def hideDups {α : Type} [DecidableEq α] : List α → List (Option α)
  | [] => []
  | b :: bs => some b :: hideDupsRec b bs

def indexToVertexList (f : Face) (v : Nat) (is : List Nat) : List (Option Nat) :=
  hideDups (is.map (fun k => nextVertices f k v))

/-! ### Subdividing a face (`FaceDivision.thy`) -/

def split_face (f : Face) (ram₁ ram₂ : Nat) (newVs : List Nat) : Face × Face :=
  let vs := f.vertices
  let f₁ := [ram₁] ++ between vs ram₁ ram₂ ++ [ram₂]
  let f₂ := [ram₂] ++ between vs ram₂ ram₁ ++ [ram₁]
  (⟨newVs.reverse ++ f₁, false⟩, ⟨f₂ ++ newVs, false⟩)

def replacefacesAt (ns : List Nat) (f : Face) (fs : List Face) (F : List (List Face)) :
    List (List Face) :=
  mapAt ns (replace f fs) F

def makeFaceFinalFaceList (f : Face) (fs : List Face) : List Face := replace f [f.setFinal] fs

def makeFaceFinal (f : Face) (g : Graph) : Graph :=
  ⟨makeFaceFinalFaceList f g.faces, g.countVertices,
   g.faceListAt.map (makeFaceFinalFaceList f), g.heights⟩

def heightsNewVertices (h₁ h₂ n : Nat) : List Nat :=
  (List.range n).map (fun i => min (h₁ + i + 1) (h₂ + n - i))

def splitFace (g : Graph) (ram₁ ram₂ : Nat) (oldF : Face) (newVs : List Nat) :
    Face × Face × Graph :=
  let fs := g.faces
  let n := g.countVertices
  let Fs := g.faceListAt
  let h := g.heights
  let vs₁ := between oldF.vertices ram₁ ram₂
  let vs₂ := between oldF.vertices ram₂ ram₁
  let (f₁, f₂) := split_face oldF ram₁ ram₂ newVs
  let Fs := replacefacesAt vs₁ oldF [f₁] Fs
  let Fs := replacefacesAt vs₂ oldF [f₂] Fs
  let Fs := replacefacesAt [ram₁] oldF [f₂, f₁] Fs
  let Fs := replacefacesAt [ram₂] oldF [f₁, f₂] Fs
  let Fs := Fs ++ List.replicate newVs.length [f₁, f₂]
  (f₁, f₂, ⟨replace oldF [f₂] fs ++ [f₁], n + newVs.length, Fs,
    h ++ heightsNewVertices (h.getD ram₁ 0) (h.getD ram₂ 0) newVs.length⟩)

def subdivFace' (g : Graph) (f : Face) (u : Nat) (n : Nat) : List (Option Nat) → Graph
  | [] => makeFaceFinal f g
  | none :: vos => subdivFace' g f u (n + 1) vos
  | some v :: vos =>
    if nextVertex f u = v ∧ n = 0 then subdivFace' g f v 0 vos
    else
      let ws := upt g.countVertices (g.countVertices + n)
      let (_, f₂, g') := splitFace g u v f ws
      subdivFace' g' f₂ v 0 vos

def subdivFace (g : Graph) (f : Face) (vos : List (Option Nat)) : Graph :=
  subdivFace' g f (vos.head?.join.getD 0) 0 vos.tail

end Tame
