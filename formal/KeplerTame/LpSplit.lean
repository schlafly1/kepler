/-
The face splits of the linear programs of Flyspeck (`formal_lp/hypermap/main/
prove_flyspeck_lp.hl`: `verify_split4`, `verify_split5`, `verify_split6`): a face with four, five
or six darts whose edges are at most `2.52` long is cut by a diagonal, according to the lengths
of its diagonals.  The graph changes, and the fan is no longer the standard one.  No Mathlib.

`KeplerSample/LpSplit.lean` proves that one of the cases of a split holds.
-/
import KeplerTame.LpBody2

namespace Tame

/-- `rotate`. -/
def rotL (l : List Nat) (n : Nat) : List Nat := l.drop (n % l.length) ++ l.take (n % l.length)

/-- `split_list_face`: `[1, 2, 3, 4, …, n]` gives `[[1, 2, 3], [1, 3, 4, …, n]]`. -/
def splitFaceL (f : List Nat) : List (List Nat) :=
  if f.length ≤ 3 then [f] else [f.take 3, f.take 1 ++ f.drop 2]

/-- `split_list_hyp`: the face of the dart `d = (v, w)` is cut by the diagonal from `w` to the
node before `v`. -/
def splitHyp : Fgraph → Nat × Nat → Fgraph
  | [], _ => []
  | f :: t, d =>
    if (facePairs f).contains d then
      splitFaceL (rotL (rotL f ((facePairs f).idxOf d)) (f.length - 1)) ++ t
    else f :: splitHyp t d

/-- The case without the assumption that the fan is the standard one: the edges of the graph
are at most `2.52` long. -/
def unstd (L : Fgraph) (c : Case) : Case :=
  if c.std then
    ⟨false, ((dartList L).map fun d => Hyp.yeLe d.1 d.2 (252 / 100)) ++ c.hyps⟩
  else c

/-- The edges of the face `l` are at most `2.52` long. -/
def allE (c : Case) (l : List Nat) : Bool := (List.range l.length).all fun k => eLe252 c l k

/-- `ye p ≤ sqrt 8`. -/
def hLeS8 (p : Nat × Nat) : Hyp := Hyp.yeLeS8 p.1 p.2

/-- `sqrt 8 ≤ ye p`. -/
def hGeS8 (p : Nat × Nat) : Hyp := Hyp.yeGeS8 p.1 p.2

/-- `ye p ≤ q`. -/
def hLe (p : Nat × Nat) (q : Rat) : Hyp := Hyp.yeLe p.1 p.2 q

/-- `q ≤ ye p`. -/
def hGe (p : Nat × Nat) (q : Rat) : Hyp := Hyp.yeGe p.1 p.2 q

/-- `ye p ≤ ye p'`. -/
def hLeYe (p p' : Nat × Nat) : Hyp := Hyp.yeLeYe p.1 p.2 p'.1 p'.2

/-- The face `l` is cut at the dart `edgeAt l (m + 2)` by the diagonal `diagAt l (m + 1)`, with
the hypotheses `hs`. -/
def cutAt (L : Fgraph) (c : Case) (l : List Nat) (m : Nat) (hs : List Hyp) : Fgraph × Case :=
  (splitHyp L (edgeAt l (m + 2)), ⟨false, hs ++ hGe (diagAt l (m + 1)) (252 / 100) ::
    (unstd L c).hyps⟩)

/-- The face `l` is cut at the darts `edgeAt l (m + 2)` and `edgeAt l (m + 4)`. -/
def cutAt2 (L : Fgraph) (c : Case) (l : List Nat) (m : Nat) (hs : List Hyp) : Fgraph × Case :=
  (splitHyp (splitHyp L (edgeAt l (m + 2))) (edgeAt l (m + 4)),
    ⟨false, hs ++ hGe (diagAt l (m + 1)) (252 / 100) :: hGe (diagAt l (m + 3)) (252 / 100) ::
      (unstd L c).hyps⟩)

/-- The same graph with more hypotheses. -/
def addHyps (L : Fgraph) (c : Case) (hs : List Hyp) : Fgraph × Case := (L, ⟨c.std, hs ++ c.hyps⟩)

/-- `split4_lemma`: the cases of a face with four darts. -/
def split4 (L : Fgraph) (c : Case) (l : List Nat) : List (Fgraph × Case) :=
  [cutAt L c l 3 [hLeYe (diagAt l 4) (diagAt l 3), hLeS8 (diagAt l 4)],
    cutAt L c l 2 [hLeYe (diagAt l 3) (diagAt l 4), hLeS8 (diagAt l 3)],
    cutAt L c l 3 [hLeYe (diagAt l 4) (diagAt l 3), hGeS8 (diagAt l 4), hLe (diagAt l 4) 3],
    cutAt L c l 2 [hLeYe (diagAt l 3) (diagAt l 4), hGeS8 (diagAt l 3), hLe (diagAt l 3) 3],
    addHyps L c [hGe (diagAt l 4) 3, hGe (diagAt l 3) 3]]

/-- One diagonal of a face with five darts. -/
def split5one (L : Fgraph) (c : Case) (l : List Nat) (m : Nat) : Fgraph × Case :=
  cutAt L c l m [hLeS8 (diagAt l (m + 1)), hGeS8 (diagAt l (m + 3)), hGeS8 (diagAt l (m + 4))]

/-- Two diagonals of a face with five darts. -/
def split5two (L : Fgraph) (c : Case) (l : List Nat) (m : Nat) : Fgraph × Case :=
  cutAt2 L c l m [hLeS8 (diagAt l (m + 1)), hLeS8 (diagAt l (m + 3))]

/-- `split5_lemma`: the cases of a face with five darts. -/
def split5 (L : Fgraph) (c : Case) (l : List Nat) : List (Fgraph × Case) :=
  [addHyps L c [hGeS8 (diagAt l 1), hGeS8 (diagAt l 2), hGeS8 (diagAt l 3), hGeS8 (diagAt l 4),
      hGeS8 (diagAt l 5)],
    split5one L c l 0, split5one L c l 1, split5one L c l 2, split5one L c l 3, split5one L c l 4,
    split5two L c l 0, split5two L c l 1, split5two L c l 2, split5two L c l 3, split5two L c l 4]

/-- `split6_lemma`: the cases of a face with six darts. -/
def split6 (L : Fgraph) (c : Case) (l : List Nat) : List (Fgraph × Case) :=
  [addHyps L c [hGeS8 (diagAt l 1), hGeS8 (diagAt l 2), hGeS8 (diagAt l 3), hGeS8 (diagAt l 4),
      hGeS8 (diagAt l 5), hGeS8 (diagAt l 6)],
    cutAt L c l 0 [hLeS8 (diagAt l 1)], cutAt L c l 1 [hLeS8 (diagAt l 2)],
    cutAt L c l 2 [hLeS8 (diagAt l 3)], cutAt L c l 3 [hLeS8 (diagAt l 4)],
    cutAt L c l 4 [hLeS8 (diagAt l 5)], cutAt L c l 5 [hLeS8 (diagAt l 6)]]

end Tame
