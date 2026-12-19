/-
The body inequalities of the linear programs of Flyspeck (`formal_lp/hypermap/ineqs/
lp_body_ineqs.hl`) at the darts of a triangle: the form of an inequality, the bounds that the
case must give, and the rows.  The data is in `KeplerTame/LpBodyData.lean`.  No Mathlib.

`KeplerSample/LpBody.lean` proves that the rows hold.
-/
import KeplerTame.LpCase3

namespace Tame

/-- A bound of a domain: a rational number or `sqrt 8`. -/
inductive Bd where
  | q (r : Rat)
  | s8
  deriving Repr, Inhabited

/-- The functions of the body inequalities. -/
inductive Fn where
  | dih | dih2 | dih3 | rhz | rhz2 | rhz3 | sol | tau
  deriving DecidableEq, Repr, Inhabited

/-- A body inequality: for `li ≤ yi ≤ hi` (and `per ≤ y4 + y5 + y6`),
`k0 + k1 * sqrt 8 ≤ Σ c f(y) + Σ ai yi`. -/
structure BIneq where
  l1 : Bd
  h1 : Bd
  l2 : Bd
  h2 : Bd
  l3 : Bd
  h3 : Bd
  l4 : Bd
  h4 : Bd
  l5 : Bd
  h5 : Bd
  l6 : Bd
  h6 : Bd
  fs : List (Fn × Rat)
  a1 : Rat
  a2 : Rat
  a3 : Rat
  a4 : Rat
  a5 : Rat
  a6 : Rat
  k0 : Rat
  k1 : Rat
  per : Option Rat
  deriving Repr, Inhabited

/-- The function after the exchange of `y2`, `y3` and of `y5`, `y6`. -/
def Fn.sym : Fn → Fn
  | .dih2 => .dih3
  | .dih3 => .dih2
  | .rhz2 => .rhz3
  | .rhz3 => .rhz2
  | f => f

/-- The inequality after the exchange of `y2`, `y3` and of `y5`, `y6`. -/
def BIneq.sym (b : BIneq) : BIneq where
  l1 := b.l1
  h1 := b.h1
  l2 := b.l3
  h2 := b.h3
  l3 := b.l2
  h3 := b.h2
  l4 := b.l4
  h4 := b.h4
  l5 := b.l6
  h5 := b.h6
  l6 := b.l5
  h6 := b.h5
  fs := b.fs.map fun p => (p.1.sym, p.2)
  a1 := b.a1
  a2 := b.a3
  a3 := b.a2
  a4 := b.a4
  a5 := b.a6
  a6 := b.a5
  k0 := b.k0
  k1 := b.k1
  per := b.per

/-- The case gives the lower bound of a node. -/
def ynLoB (F : List Hyp) (i : Nat) : Bd → Bool
  | .q r => decide (r ≤ 2) || ynGeB F i r
  | .s8 => false

/-- The case gives the upper bound of a node. -/
def ynHiB (F : List Hyp) (i : Nat) : Bd → Bool
  | .q r => decide (252 / 100 ≤ r) || ynLeB F i r
  | .s8 => true

/-- The case gives the lower bound of an edge. -/
def yeLoB (F : List Hyp) (p : Nat × Nat) : Bd → Bool
  | .q r => decide (r ≤ 2) || yeGeB F p.1 p.2 r
  | .s8 => yeGeS8B F p.1 p.2

/-- The case gives the upper bound of the edge `edgeAt l m`. -/
def yeHiB (c : Case) (l : List Nat) (m : Nat) : Bd → Bool
  | .q r => (decide (252 / 100 ≤ r) && eLe252 c l m) ||
      yeLeB c.hyps (edgeAt l m).1 (edgeAt l m).2 r
  | .s8 => eLe252 c l m || yeLeS8B c.hyps (edgeAt l m).1 (edgeAt l m).2

/-- The case gives the lower bound of the perimeter of the triangle. -/
def perB (F : List Hyp) (l : List Nat) (m : Nat) : Option Rat → Bool
  | none => true
  | some q => perGeB F (ix l m) (ix l (m + 1)) (ix l (m + 2)) q

/-- The variable of a function at the dart `edgeAt l m` of the triangle `l`. -/
def fnVar (l : List Nat) (m : Nat) : Fn → Var
  | .dih => Var.azim (edgeAt l m).1 (edgeAt l m).2
  | .dih2 => Var.azim (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2
  | .dih3 => Var.azim (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2
  | .rhz => Var.rhazim (edgeAt l m).1 (edgeAt l m).2
  | .rhz2 => Var.rhazim (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2
  | .rhz3 => Var.rhazim (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2
  | .sol => Var.sol (edgeAt l 0).1 (edgeAt l 0).2
  | .tau => Var.tau (edgeAt l 0).1 (edgeAt l 0).2

/-- The case gives the domain of the inequality `b` at the dart `edgeAt l m`. -/
def domB (c : Case) (l : List Nat) (m : Nat) (b : BIneq) : Bool :=
  ynLoB c.hyps (ix l m) b.l1 && ynHiB c.hyps (ix l m) b.h1 &&
    ynLoB c.hyps (ix l (m + 1)) b.l2 && ynHiB c.hyps (ix l (m + 1)) b.h2 &&
    ynLoB c.hyps (ix l (m + 2)) b.l3 && ynHiB c.hyps (ix l (m + 2)) b.h3 &&
    yeLoB c.hyps (edgeAt l (m + 1)) b.l4 && yeHiB c l (m + 1) b.h4 &&
    yeLoB c.hyps (edgeAt l (m + 2)) b.l5 && yeHiB c l (m + 2) b.h5 &&
    yeLoB c.hyps (edgeAt l m) b.l6 && yeHiB c l m b.h6 && perB c.hyps l m b.per

/-- The linear form of the inequality `b` at the dart `edgeAt l m`, with the opposite sign. -/
def formB (l : List Nat) (m : Nat) (b : BIneq) : List (Var × Rat) :=
  (b.fs.map fun p => (fnVar l m p.1, -p.2)) ++
    [(Var.yn (ix l m), -b.a1), (Var.yn (ix l (m + 1)), -b.a2), (Var.yn (ix l (m + 2)), -b.a3),
      (Var.ye (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2, -b.a4),
      (Var.ye (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2, -b.a5),
      (Var.ye (edgeAt l m).1 (edgeAt l m).2, -b.a6)]

/-- The row of the inequality `b` at the dart `edgeAt l m` of the triangle `l`. -/
def rowB (c : Case) (l : List Nat) (m : Nat) (b : BIneq) : List SRow :=
  if domB c l m b then
    [SRow.leI (formB l m b) (-b.k0 - max (b.k1 * s8Lo) (b.k1 * s8Hi))
      (-b.k0 - min (b.k1 * s8Lo) (b.k1 * s8Hi))]
  else []

/-- The rows of the inequalities `bs` at the darts of the triangles. -/
def rowsBody (bs : List BIneq) (L : Fgraph) (c : Case) : List SRow :=
  L.flatMap fun l =>
    if l.length = 3 then (List.range 3).flatMap fun m => bs.flatMap (rowB c l m) else []

end Tame
