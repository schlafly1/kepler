/-
The check of the case tree of a graph (`formal_lp/hypermap/main/prove_flyspeck_lp.hl`:
`verify_lp_case`).  The tree is a list of commands in preorder; the checker keeps the list of
the cases that are still open.  No Mathlib.

`KeplerSample/LpTree.lean` proves that a graph whose tree passes the check is not the graph of a
contravening packing.
-/
import KeplerTame.LpSplit
import KeplerTame.LpLeaf2

namespace Tame

/-- A command of the case tree; it applies to the first open case. -/
inductive Cmd where
  /-- The case is impossible: a certificate of its linear program. -/
  | leaf (y : FloatArray)
  /-- Two cases: the hypothesis `f`, or the opposite one. -/
  | hyp (f : Hyp)
  /-- The cases of the face `i` of the graph, with four darts. -/
  | s4 (i : Nat)
  /-- The cases of the face `i` of the graph, with five darts. -/
  | s5 (i : Nat)
  /-- The cases of the face `i` of the graph, with six darts. -/
  | s6 (i : Nat)

/-- The case with one more hypothesis. -/
def Case.add (c : Case) (f : Hyp) : Case := ⟨c.std, f :: c.hyps⟩

/-- The commands close all the open cases. -/
def run : List Cmd → List (Fgraph × Case) → Bool
  | [], s => s.isEmpty
  | _ :: _, [] => false
  | .leaf y :: r, p :: s => caseCheck2 p.1 p.2 y && run r s
  | .hyp f :: r, p :: s => run r ((p.1, p.2.add f) :: (p.1, p.2.add f.neg) :: s)
  | .s4 i :: r, p :: s =>
    match p.1[i]? with
    | some l => l.length == 4 && allE p.2 l && run r (split4 p.1 p.2 l ++ s)
    | none => false
  | .s5 i :: r, p :: s =>
    match p.1[i]? with
    | some l => l.length == 5 && allE p.2 l && run r (split5 p.1 p.2 l ++ s)
    | none => false
  | .s6 i :: r, p :: s =>
    match p.1[i]? with
    | some l => l.length == 6 && allE p.2 l && run r (split6 p.1 p.2 l ++ s)
    | none => false

/-- The case tree `cmds` shows that the graph `L` is impossible. -/
def treeCheck (L : Fgraph) (cmds : List Cmd) : Bool := run cmds [(L, ⟨true, []⟩)]

end Tame
