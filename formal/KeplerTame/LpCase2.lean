/-
More rows of the linear programs of Flyspeck that depend on the case (`formal_lp`,
`lp_head_ineqs.hl`, `prove_flyspeck_lp.hl`).  No Mathlib.

* hypotheses that follow from the hypotheses of a case (`closeCase`): the edges of a triangle of
  perimeter at most `6.25` are at most `2.25` long (`extra_ineqs_std3_small`), and the bounds on
  the heights of the nodes of a graph with 13 nodes (`mid`, `high`: `lnsum13_mid`,
  `lnsum13_high`);
* rows with conditions on the diagonals of a face: `tauB4h`, `tauB5h`, `tau5h`, `perimZ`.

The nodes of a face `l` are numbered cyclically (`ix l m`); `edgeAt l m` is the edge from the
node `m` to the node `m + 1`, and `diagAt l m` joins the nodes `m + 2` and `m`.

`KeplerSample/LpCase2.lean` proves that the rows hold when the hypotheses do.
-/
import KeplerTame.LpCase

namespace Tame

/-! ### Bounds read from the hypotheses -/

/-- The hypotheses give `q ≤ ye (a, b)`. -/
def yeGeB (F : List Hyp) (a b : Nat) (q : Rat) : Bool :=
  F.any fun f => match f with
    | .yeGe a' b' q' => sameEdge a b a' b' && decide (q ≤ q')
    | .yeGeS8 a' b' => sameEdge a b a' b' && decide (q ≤ s8Lo)
    | _ => false

/-- The hypotheses give `sqrt 8 ≤ ye (a, b)`. -/
def yeGeS8B (F : List Hyp) (a b : Nat) : Bool :=
  F.any fun f => match f with
    | .yeGeS8 a' b' => sameEdge a b a' b'
    | .yeGe a' b' q' => sameEdge a b a' b' && decide (s8Hi ≤ q')
    | _ => false

/-- The hypotheses give `ye (a, b) ≤ sqrt 8`. -/
def yeLeS8B (F : List Hyp) (a b : Nat) : Bool :=
  F.any fun f => match f with
    | .yeLeS8 a' b' => sameEdge a b a' b'
    | .yeLe a' b' q' => sameEdge a b a' b' && decide (q' ≤ s8Lo)
    | _ => false

/-- The hypotheses give `ye (a, b) ≤ ye (c, d)`. -/
def yeLeYeB (F : List Hyp) (a b c d : Nat) : Bool :=
  F.any fun f => match f with
    | .yeLeYe a' b' c' d' => sameEdge a b a' b' && sameEdge c d c' d'
    | _ => false

/-- The triangles `(a', b', c')` and `(a, b, c)` are the same, up to a rotation. -/
def sameTri (a b c a' b' c' : Nat) : Bool :=
  (a' == a && b' == b && c' == c) || (a' == b && b' == c && c' == a) ||
    (a' == c && b' == a && c' == b)

/-- The hypotheses give `ye (a, b) + ye (b, c) + ye (c, a) ≤ q`. -/
def perLeB (F : List Hyp) (a b c : Nat) (q : Rat) : Bool :=
  F.any fun f => match f with
    | .perLe a' b' c' q' => sameTri a b c a' b' c' && decide (q' ≤ q)
    | _ => false

/-- The hypotheses give `q ≤ ye (a, b) + ye (b, c) + ye (c, a)`. -/
def perGeB (F : List Hyp) (a b c : Nat) (q : Rat) : Bool :=
  F.any fun f => match f with
    | .perGe a' b' c' q' => sameTri a b c a' b' c' && decide (q ≤ q')
    | _ => false

/-! ### Hypotheses that follow from the hypotheses -/

/-- `extra_ineqs_std3_small`: the edges of a triangle of perimeter at most `6.25`. -/
def smallHyps (L : Fgraph) (F : List Hyp) : List Hyp :=
  L.flatMap fun l => match l with
    | [a, b, c] =>
      if perLeB F a b c (625 / 100) then
        [Hyp.yeLe a b (225 / 100), Hyp.yeLe b c (225 / 100), Hyp.yeLe c a (225 / 100)]
      else []
    | _ => []

/-- `high`: in a graph with 13 nodes, a node of height at least `2.36` leaves the other nodes
at most `2.18` high. -/
def highHyps (L : Fgraph) (F : List Hyp) : List Hyp :=
  if (elemList L).length = 13 then
    (elemList L).flatMap fun i =>
      if ynGeB F i (236 / 100) then
        ((elemList L).filter fun j => j != i).map fun j => Hyp.ynLe j (218 / 100)
      else []
  else []

/-- `mid`: in a graph with 13 nodes, two nodes of height at least `2.18` are at most `2.36` high
and leave the other nodes at most `2.18` high. -/
def midHyps (L : Fgraph) (F : List Hyp) : List Hyp :=
  if (elemList L).length = 13 then
    (elemList L).flatMap fun i => (elemList L).flatMap fun j =>
      if i != j && ynGeB F i (218 / 100) && ynGeB F j (218 / 100) then
        Hyp.ynLe i (236 / 100) :: Hyp.ynLe j (236 / 100) ::
          ((elemList L).filter fun k => k != i && k != j).map fun k => Hyp.ynLe k (218 / 100)
      else []
  else []

/-- The case with the hypotheses that follow from its hypotheses. -/
def closeCase (L : Fgraph) (c : Case) : Case :=
  ⟨c.std, c.hyps ++ (smallHyps L c.hyps ++ (highHyps L c.hyps ++ midHyps L c.hyps))⟩

/-! ### Rows with conditions on the diagonals of a face -/

/-- The node `m` of a face, cyclically. -/
def ix (l : List Nat) (m : Nat) : Nat := l.getD (m % l.length) 0

/-- The edge from the node `m` to the node `m + 1`. -/
def edgeAt (l : List Nat) (m : Nat) : Nat × Nat := (ix l m, ix l (m + 1))

/-- The diagonal that joins the nodes `m + 2` and `m`. -/
def diagAt (l : List Nat) (m : Nat) : Nat × Nat := (ix l (m + 2), ix l m)

/-- The edge `m` is at most `2.52` long. -/
def eLe252 (c : Case) (l : List Nat) (m : Nat) : Bool := edgeLe252 c (edgeAt l m)

/-- The edge `m` is between `2.52` and `sqrt 8` long. -/
def eMid (c : Case) (l : List Nat) (m : Nat) : Bool :=
  yeGeB c.hyps (edgeAt l m).1 (edgeAt l m).2 (252 / 100) &&
    yeLeS8B c.hyps (edgeAt l m).1 (edgeAt l m).2

/-- The diagonal `m` is at least `sqrt 8` long. -/
def dGeS8 (c : Case) (l : List Nat) (m : Nat) : Bool :=
  yeGeS8B c.hyps (diagAt l m).1 (diagAt l m).2

/-- The diagonal `m` is at least `3` long. -/
def dGe3 (c : Case) (l : List Nat) (m : Nat) : Bool :=
  yeGeB c.hyps (diagAt l m).1 (diagAt l m).2 3

/-- `q ≤ tau` for the face `l`. -/
def tauRow (l : List Nat) (q : Rat) : List SRow :=
  match l with
  | a :: b :: _ => [SRow.le [(Var.tau a b, -1)] (-q)]
  | _ => []

/-- `tauB4h`: a face with four darts, three edges at most `2.52` long, one between `2.52` and
`sqrt 8`, and both diagonals at least `sqrt 8`. -/
def rowsTauB4 (c : Case) (l : List Nat) : List SRow :=
  if l.length = 4 then
    (List.range 4).flatMap fun j =>
      if eLe252 c l (j + 2) && eLe252 c l (j + 3) && eLe252 c l (j + 4) && eMid c l (j + 5) &&
          dGeS8 c l (j + 3) && dGeS8 c l (j + 4) then tauRow l (477 / 1000)
      else []
  else []

/-- `tauB5h`: a face with five darts, four edges at most `2.52` long and one between `2.52` and
`sqrt 8`. -/
def rowsTauB5 (c : Case) (l : List Nat) : List SRow :=
  if l.length = 5 then
    (List.range 5).flatMap fun j =>
      if eLe252 c l (j + 3) && eLe252 c l (j + 4) && eLe252 c l (j + 5) && eMid c l (j + 6) &&
          eLe252 c l (j + 7) then tauRow l (616 / 1000)
      else []
  else []

/-- `tau5h`: a face with five darts, the edges at most `2.52` long and the five diagonals at
least `sqrt 8`. -/
def rowsTau5h (c : Case) (l : List Nat) : List SRow :=
  if l.length = 5 && eLe252 c l 3 && eLe252 c l 4 && eLe252 c l 5 && eLe252 c l 6 &&
      eLe252 c l 7 && dGeS8 c l 3 && dGeS8 c l 4 && dGeS8 c l 5 && dGeS8 c l 6 && dGeS8 c l 7 then
    tauRow l (616 / 1000)
  else []

/-- `perimZ`: a face with four darts, the edges at most `2.52` long and both diagonals at least
`3`: the perimeter is at least `8.472`. -/
def rowsPerimZ (c : Case) (l : List Nat) : List SRow :=
  if l.length = 4 && eLe252 c l 2 && eLe252 c l 3 && eLe252 c l 4 && eLe252 c l 5 &&
      dGe3 c l 3 && dGe3 c l 4 then
    [SRow.le [(Var.ye (edgeAt l 2).1 (edgeAt l 2).2, -1), (Var.ye (edgeAt l 3).1 (edgeAt l 3).2, -1),
      (Var.ye (edgeAt l 4).1 (edgeAt l 4).2, -1), (Var.ye (edgeAt l 5).1 (edgeAt l 5).2, -1)]
      (-(1059 / 125))]
  else []

/-- The rows with conditions on the diagonals. -/
def diagRows (L : Fgraph) (c : Case) : List SRow :=
  L.flatMap fun l => rowsTauB4 c l ++ (rowsTauB5 c l ++ (rowsTau5h c l ++ rowsPerimZ c l))

/-- The rows of a case: with the hypotheses that follow from its hypotheses. -/
def caseRows2 (L : Fgraph) (c : Case) : List SRow :=
  caseRows L (closeCase L c) ++ diagRows L (closeCase L c)

end Tame
