/-
The linear programs of Flyspeck as interval linear programs of realfp
(https://github.com/schlafly1/realfp, `RealFP.LP.F.IntLP`), checked by compiled code.  No Mathlib.

* `lpVars L`: the variables of a graph, in the order of the columns;
* `varBox`: the bounds of a variable;
* `varIndex`: the columns of the variables (a hash table; the check `rowsOK` verifies every
  column that is used, so nothing has to be proved about the table);
* `mkLP L rs`: the interval linear program with the rows `rs`;
* `leafCheck L rs y`: the columns are right and `y` is a certificate of infeasibility.

`KeplerSample/LpRealfp.lean` proves that a successful `leafCheck` on rows that hold is absurd.
-/
import KeplerTame.LpRowsSol
import RealFPIntLP
import RealFPLPITree
import RealFPLPBatch
import Std.Data.HashMap

namespace Tame
open RealFP.LP.F

deriving instance Hashable for Var

/-- The variables of a face: it is named by its first dart. -/
def faceVars : List Nat → List Var
  | a :: b :: _ => [Var.sol a b, Var.tau a b]
  | _ => []

/-- The variables of a graph. -/
def lpVars (L : Fgraph) : List Var :=
  ((elemList L).flatMap fun i => [Var.yn i, Var.ln i, Var.rho i]) ++
    ((dartList L).flatMap fun d => [Var.ye d.1 d.2, Var.azim d.1 d.2, Var.rhazim d.1 d.2]) ++
    L.flatMap faceVars

/-- The bounds of a variable.  An edge is at most `2 * 2.52` long, whatever the fan. -/
def varBox : Var → Rat × Rat
  | .yn _ => (2, 252 / 100)
  | .ln _ => (0, 1)
  | .rho _ => (1, 1 + c1Hi)
  | .ye _ _ => (2, 504 / 100)
  | .azim _ _ => (0, piHi)
  | .rhazim _ _ => (0, piHi + sol0Hi)
  | .sol _ _ => (0, 4 * piHi)
  | .tau _ _ => (0, tgtQ)

/-- The table of the columns. -/
def varIndex (vs : List Var) : Std.HashMap Var Nat :=
  vs.zipIdx.foldl (fun m p => m.insert p.1 p.2) {}

/-- A row of realfp. -/
def SRow.toIRow (idx : Var → Nat) (r : SRow) : IRow :=
  { es := r.es.map fun e => (idx e.1, e.2.1, e.2.2), lo := r.lo, hi := r.hi, eq := r.eq }

/-- Every variable of the rows is in its column. -/
def rowsOK (vs : Array Var) (idx : Var → Nat) (rs : List SRow) : Bool :=
  rs.all fun r => r.es.all fun e => vs[idx e.1]? == some e.1

/-- The interval linear program of the rows `rs`, for the variables `vs` in the columns `idx`. -/
def mkLPv (vs : List Var) (idx : Var → Nat) (rs : List SRow) : IntLP :=
  IntLP.ofRows vs.length (vs.map fun v => (varBox v).1).toArray
    (vs.map fun v => (varBox v).2).toArray ((rs.map (SRow.toIRow idx)).toArray)

/-- The columns are right, and `y` is a certificate (Farkas multipliers) that the rows `rs`
have no solution in the box. -/
def leafCheckV (vs : List Var) (m : Std.HashMap Var Nat) (rs : List SRow) (y : FloatArray) :
    Bool :=
  rowsOK vs.toArray (fun v => m.getD v 0) rs && (mkLPv vs (fun v => m.getD v 0) rs).checkInf y

/-- The interval linear program of a graph with the rows `rs` (the table is made once). -/
def mkLP (L : Fgraph) (rs : List SRow) : IntLP :=
  let vs := lpVars L
  let m := varIndex vs
  mkLPv vs (fun v => m.getD v 0) rs

/-- The rows `rs` have no solution: the check of a case of a graph. -/
def leafCheck (L : Fgraph) (rs : List SRow) (y : FloatArray) : Bool :=
  let vs := lpVars L
  leafCheckV vs (varIndex vs) rs y

end Tame
