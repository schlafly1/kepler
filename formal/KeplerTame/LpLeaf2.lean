/-
The check of a case of the linear programs with all the rows that depend on the case
(`KeplerTame/LpCase.lean`, `LpCase2.lean`, `LpCase3.lean`) and the body inequalities at the
darts of the triangles (`LpBody.lean`, `LpBodyData.lean`) and the special ones (`LpBody2.lean`).  The
diagonals of the faces that occur in the hypotheses of the case are variables of the linear
program.  No Mathlib.
-/
import KeplerTame.LpBodyData
import KeplerTame.LpBody2
import KeplerTame.LpRealfp

namespace Tame

/-- The pairs of nodes whose distance occurs in a hypothesis. -/
def hypPairs : Hyp → List (Nat × Nat)
  | .yeLe a b _ => [(a, b)]
  | .yeGe a b _ => [(a, b)]
  | .yeLeS8 a b => [(a, b)]
  | .yeGeS8 a b => [(a, b)]
  | .perLe a b c _ => [(a, b), (b, c), (c, a)]
  | .perGe a b c _ => [(a, b), (b, c), (c, a)]
  | .yeLeYe a b c d => [(a, b), (c, d)]
  | _ => []

/-- The distances of the hypotheses that are not edges of the graph: variables for the
diagonals. -/
def diagVars (L : Fgraph) (c : Case) : List Var :=
  ((c.hyps.flatMap hypPairs).filter fun p =>
    p.1 != p.2 && (elemList L).contains p.1 && (elemList L).contains p.2 &&
      !(dartList L).contains p).map fun p => Var.ye p.1 p.2

/-- All the rows of the case `c` of the graph `L`. -/
def allRows2 (L : Fgraph) (c : Case) : List SRow :=
  headRowsAll L ++ (caseRows3 L c ++
    (rowsBody bodyIneqs L (closeCase L c) ++ rowsSpecial L (closeCase L c)))

/-- The variables of the case `c` of the graph `L`. -/
def caseVars (L : Fgraph) (c : Case) : List Var := lpVars L ++ diagVars L c

/-- The case `c` of the graph `L` is impossible: `y` is a certificate. -/
def caseCheck2 (L : Fgraph) (c : Case) (y : FloatArray) : Bool :=
  let vs := caseVars L c
  leafCheckV vs (varIndex vs) (allRows2 L c) y

/-- The linear program of the case, to print it. -/
def caseLP (L : Fgraph) (c : Case) : RealFP.LP.F.IntLP :=
  let vs := caseVars L c
  let m := varIndex vs
  mkLPv vs (fun v => m.getD v 0) (allRows2 L c)

end Tame
