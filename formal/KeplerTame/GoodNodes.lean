/-
A check that the nodes of a graph, as a list of faces, are the sets of the darts with the same
first entry (Flyspeck: `good_list_nodes`, in `formal_lp/hypermap/ssreflect/list_hypermap.vhl`).

The node map `nListB` is Flyspeck's `n_list`: the reverse of the dart before `d` in its face.
The check follows the node map from every dart and looks for every dart with the same first
entry.  `KeplerSample/LpEntry.lean` proves that the check implies the property.
-/
import KeplerTame.GoodList

namespace Tame

/-- `find_list`. -/
def findListB : List (List (Nat × Nat)) → Nat × Nat → List (Nat × Nat)
  | [], _ => []
  | h :: t, x => if x ∈ h then h else findListB t x

/-- `prev_el`. -/
def prevElB (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  if x ∉ s then x else if s.idxOf x = 0 then s.getLastD x else s.getD (s.idxOf x - 1) x

/-- `n_list`. -/
def nListB (L : Fgraph) (d : Nat × Nat) : Nat × Nat :=
  let p := prevElB (findListB (L.map facePairs) d) d
  (p.2, p.1)

/-- `d'` is one of `d`, `n d`, ..., `n^k d`. -/
def reachB (L : Fgraph) : Nat → Nat × Nat → Nat × Nat → Bool
  | 0, d, d' => d == d'
  | k + 1, d, d' => d == d' || reachB L k (nListB L d) d'

def goodNodesB (L : Fgraph) : Bool :=
  let ds := dartList L
  ds.all fun d => ds.all fun d' => d'.1 != d.1 || reachB L ds.length d d'

end Tame
