/-
The linear programs of Flyspeck (`formal_lp`, `glpk/tame_archive/head.mod`), generated from a
graph given as a list of faces.  No Mathlib: the rows are data with rational numbers, to be
checked by compiled code.

* `Var`: the variables.  Nodes are numbers, darts are pairs `(a, b)`, and a face is named by
  one of its darts.
* `SRow`: a row `Σ [aLo, aHi] x_v ≤ [lo, hi]` (or `=`), with rational interval coefficients and
  right side, as in the interval linear programs of realfp (`IRow`).
* The rows that hold for every graph and need no case: `headRows`.

`KeplerSample/LpRows.lean` proves that the rows hold at the values of a packing.
-/
import KeplerTame.GoodNodes

namespace Tame

/-- The variables of the linear programs. -/
inductive Var where
  | yn (i : Nat)
  | ln (i : Nat)
  | rho (i : Nat)
  | ye (a b : Nat)
  | azim (a b : Nat)
  | rhazim (a b : Nat)
  | sol (a b : Nat)
  | tau (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A row with interval coefficients `(v, aLo, aHi)` and right side `[lo, hi]`; an equation
when `eq`. -/
structure SRow where
  es : List (Var × Rat × Rat)
  lo : Rat
  hi : Rat
  eq : Bool
  deriving Repr, Inhabited

/-- `Σ a x ≤ t`. -/
def SRow.le (a : List (Var × Rat)) (t : Rat) : SRow :=
  ⟨a.map fun p => (p.1, p.2, p.2), t, t, false⟩

/-- `Σ a x = β` for some `β` in `[lo, hi]`. -/
def SRow.eqI (a : List (Var × Rat)) (lo hi : Rat) : SRow :=
  ⟨a.map fun p => (p.1, p.2, p.2), lo, hi, true⟩

/-- `Σ a x = t`. -/
def SRow.eqn (a : List (Var × Rat)) (t : Rat) : SRow := SRow.eqI a t t

/-- `undup`. -/
def dedupB : List Nat → List Nat
  | [] => []
  | a :: l => if a ∈ l then dedupB l else a :: dedupB l

/-- `list_of_elements`. -/
def elemList (L : Fgraph) : List Nat := dedupB L.flatten

/-- `3.141592 < π < 3.141593`. -/
def piLo : Rat := 3141592 / 1000000
def piHi : Rat := 3141593 / 1000000

/-- `yn_lo`, `yn_hi`, `ln_def`. -/
def rowsNode (L : Fgraph) : List SRow :=
  (elemList L).flatMap fun i =>
    [SRow.le [(Var.yn i, -1)] (-2), SRow.le [(Var.yn i, 1)] (252 / 100),
      SRow.eqn [(Var.ln i, 1), (Var.yn i, 100 / 52)] (252 / 52)]

/-- `ye_lo`, `edge_sym`, `azim_lo`, `azim_hi`, `RHA`. -/
def rowsDart (L : Fgraph) : List SRow :=
  (dartList L).flatMap fun d =>
    [SRow.le [(Var.ye d.1 d.2, -1)] (-2),
      SRow.eqn [(Var.ye d.1 d.2, 1), (Var.ye d.2 d.1, -1)] 0,
      SRow.le [(Var.azim d.1 d.2, -1)] 0,
      SRow.le [(Var.azim d.1 d.2, 1)] piHi,
      SRow.le [(Var.azim d.1 d.2, 1), (Var.rhazim d.1 d.2, -1)] 0]

/-- The darts at the node `i`. -/
def nodeDarts (L : Fgraph) (i : Nat) : List (Nat × Nat) :=
  (dartList L).filter fun d => d.1 == i

/-- `azim_sum`: the azimuth angles at a node add up to `2 π`. -/
def rowsAzimSum (L : Fgraph) : List SRow :=
  (elemList L).map fun i =>
    SRow.eqI ((nodeDarts L i).map fun d => (Var.azim d.1 d.2, 1)) (2 * piLo) (2 * piHi)

/-- `sol_sum`: the azimuth angles of a face with `k` darts add up to `sol + (k - 2) π`. -/
def rowSolSum (l : List Nat) : List SRow :=
  match l with
  | a :: b :: _ =>
    [SRow.eqI (((facePairs l).map fun d => (Var.azim d.1 d.2, (1 : Rat))) ++ [(Var.sol a b, -1)])
      (((l.length - 2 : Nat) : Rat) * piLo) (((l.length - 2 : Nat) : Rat) * piHi)]
  | _ => []

def rowsSolSum (L : Fgraph) : List SRow := L.flatMap rowSolSum

/-- `main`: `12 ≤ Σ ln`. -/
def rowMain (L : Fgraph) : SRow := SRow.le ((elemList L).map fun i => (Var.ln i, -1)) (-12)

/-- The rows of every case. -/
def headRows (L : Fgraph) : List SRow :=
  rowsNode L ++ rowsDart L ++ rowsAzimSum L ++ rowsSolSum L ++ [rowMain L]

end Tame
