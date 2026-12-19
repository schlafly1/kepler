/-
The cases of the linear programs of Flyspeck (`formal_lp`, `prove_flyspeck_lp.hl`), and the rows
that depend on the case (`lp_head_ineqs.hl`: `yy3` ... `yy15`, `ye_hi`, `yy10`, `RHBLO`, `RHBHI`,
`tau4`, `tau5`, `tau6`).  No Mathlib.

A case is a list of hypotheses on the heights of the nodes, the lengths of the edges and of
the diagonals of the faces, and the perimeters of the triangles, and
the flag `std`: the fan is the standard fan (no diagonal was added).  A split of the case tree
adds a hypothesis or its opposite (`Hyp.neg`).  A row with a condition is generated when the
hypotheses of the case give the condition.

`KeplerSample/LpCase.lean` proves that the rows hold when the hypotheses do.
-/
import KeplerTame.LpRowsSol

namespace Tame

/-- `2.8284271 ≤ sqrt 8 ≤ 2.8284272`. -/
def s8Lo : Rat := 28284271 / 10000000
def s8Hi : Rat := 28284272 / 10000000

/-- An enclosure of `rho218 = 1 + (9 / 26) (sol0 / π)`. -/
def r218Lo : Rat := 1 + 9 / 26 * c1Lo
def r218Hi : Rat := 1 + 9 / 26 * c1Hi

/-- A hypothesis of a case. -/
inductive Hyp where
  /-- `yn i ≤ q` -/
  | ynLe (i : Nat) (q : Rat)
  /-- `q ≤ yn i` -/
  | ynGe (i : Nat) (q : Rat)
  /-- `ye (a, b) ≤ q` -/
  | yeLe (a b : Nat) (q : Rat)
  /-- `q ≤ ye (a, b)` -/
  | yeGe (a b : Nat) (q : Rat)
  /-- `ye (a, b) ≤ sqrt 8` -/
  | yeLeS8 (a b : Nat)
  /-- `sqrt 8 ≤ ye (a, b)` -/
  | yeGeS8 (a b : Nat)
  /-- `ye (a, b) + ye (b, c) + ye (c, a) ≤ q` -/
  | perLe (a b c : Nat) (q : Rat)
  /-- `q ≤ ye (a, b) + ye (b, c) + ye (c, a)` -/
  | perGe (a b c : Nat) (q : Rat)
  /-- `ye (a, b) ≤ ye (c, d)` -/
  | yeLeYe (a b c d : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The other case of a split. -/
def Hyp.neg : Hyp → Hyp
  | .ynLe i q => .ynGe i q
  | .ynGe i q => .ynLe i q
  | .yeLe a b q => .yeGe a b q
  | .yeGe a b q => .yeLe a b q
  | .yeLeS8 a b => .yeGeS8 a b
  | .yeGeS8 a b => .yeLeS8 a b
  | .perLe a b c q => .perGe a b c q
  | .perGe a b c q => .perLe a b c q
  | .yeLeYe a b c d => .yeLeYe c d a b

/-- The row of a hypothesis (`sqrt 8` is replaced by a rational bound). -/
def Hyp.row : Hyp → SRow
  | .ynLe i q => SRow.le [(Var.yn i, 1)] q
  | .ynGe i q => SRow.le [(Var.yn i, -1)] (-q)
  | .yeLe a b q => SRow.le [(Var.ye a b, 1)] q
  | .yeGe a b q => SRow.le [(Var.ye a b, -1)] (-q)
  | .yeLeS8 a b => SRow.le [(Var.ye a b, 1)] s8Hi
  | .yeGeS8 a b => SRow.le [(Var.ye a b, -1)] (-s8Lo)
  | .perLe a b c q => SRow.le [(Var.ye a b, 1), (Var.ye b c, 1), (Var.ye c a, 1)] q
  | .perGe a b c q => SRow.le [(Var.ye a b, -1), (Var.ye b c, -1), (Var.ye c a, -1)] (-q)
  | .yeLeYe a b c d => SRow.le [(Var.ye a b, 1), (Var.ye c d, -1)] 0

/-- A case: the hypotheses, and whether the fan is the standard fan. -/
structure Case where
  std : Bool
  hyps : List Hyp
  deriving Repr, Inhabited

/-- The edges `(a', b')` and `(a, b)` are the same, up to the direction. -/
def sameEdge (a b a' b' : Nat) : Bool := (a' == a && b' == b) || (a' == b && b' == a)

/-- The hypotheses give `yn i ≤ q`. -/
def ynLeB (F : List Hyp) (i : Nat) (q : Rat) : Bool :=
  F.any fun f => match f with
    | .ynLe j q' => j == i && decide (q' ≤ q)
    | _ => false

/-- The hypotheses give `q ≤ yn i`. -/
def ynGeB (F : List Hyp) (i : Nat) (q : Rat) : Bool :=
  F.any fun f => match f with
    | .ynGe j q' => j == i && decide (q ≤ q')
    | _ => false

/-- The hypotheses give `ye (a, b) ≤ q`. -/
def yeLeB (F : List Hyp) (a b : Nat) (q : Rat) : Bool :=
  F.any fun f => match f with
    | .yeLe a' b' q' => sameEdge a b a' b' && decide (q' ≤ q)
    | .yeLeS8 a' b' => sameEdge a b a' b' && decide (s8Hi ≤ q)
    | _ => false

/-- The dart `d` of the graph is at most `2.52` long in the case `c`. -/
def edgeLe252 (c : Case) (d : Nat × Nat) : Bool := c.std || yeLeB c.hyps d.1 d.2 (252 / 100)

/-- `d_tame` for four, five and six darts. -/
def dTameQ (k : Nat) : Rat :=
  if k = 4 then 206 / 1000 else if k = 5 then 4819 / 10000 else 712 / 1000

/-- `ye_hi`, `yy10` for the standard fan: an edge is at most `2.52` long. -/
def rowsStd (L : Fgraph) (c : Case) : List SRow :=
  if c.std then (dartList L).map fun d => SRow.le [(Var.ye d.1 d.2, 1)] (252 / 100) else []

/-- `RHBLO`, `RHBHI`: `rhazim ≤ rho218 azim` at a node of height at most `2.18`, and the
opposite at a node of height at least `2.18`. -/
def rowsRHB218 (L : Fgraph) (c : Case) : List SRow :=
  (dartList L).flatMap fun d =>
    (if ynLeB c.hyps d.1 (218 / 100) then
      [⟨[(Var.rhazim d.1 d.2, 1, 1), (Var.azim d.1 d.2, -r218Hi, -r218Lo)], 0, 0, false⟩]
    else []) ++
    (if ynGeB c.hyps d.1 (218 / 100) then
      [⟨[(Var.azim d.1 d.2, r218Lo, r218Hi), (Var.rhazim d.1 d.2, -1, -1)], 0, 0, false⟩]
    else [])

/-- `tau4`, `tau5`, `tau6`: the main estimate for a face with four to six darts whose edges are
all at most `2.52` long. -/
def rowTauStd (c : Case) (l : List Nat) : List SRow :=
  match l with
  | a :: b :: _ =>
    if 4 ≤ l.length && l.length ≤ 6 && (facePairs l).all (edgeLe252 c) then
      [SRow.le [(Var.tau a b, -1)] (-(dTameQ l.length))]
    else []
  | _ => []

/-- The rows of a case: its hypotheses and the rows that they give. -/
def caseRows (L : Fgraph) (c : Case) : List SRow :=
  c.hyps.map Hyp.row ++ rowsStd L c ++ rowsRHB218 L c ++ L.flatMap (rowTauStd c)

end Tame
