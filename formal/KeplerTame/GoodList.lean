/-
A check that a graph, as a list of faces, is a good list (Flyspeck: `good_list`, in
`tame/tame_defs2.hl`): no dart occurs twice, no face is empty, and the reverse of every dart is a
dart.  `KeplerSample/GoodArchive.lean` proves that the check implies the property.
-/
import KeplerTame.Archive

namespace Tame

/-- The darts of a face: the pairs of consecutive vertices. -/
def facePairs (l : List Nat) : List (Nat × Nat) := l.zip (l.rotateLeft 1)

/-- The darts of a graph. -/
def dartList (L : Fgraph) : List (Nat × Nat) := (L.map facePairs).flatten

def nodupB : List (Nat × Nat) → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

def goodListB (L : Fgraph) : Bool :=
  let ds := dartList L
  nodupB ds && L.all (fun l => !l.isEmpty) && ds.all (fun d => ds.contains (d.2, d.1))

end Tame
