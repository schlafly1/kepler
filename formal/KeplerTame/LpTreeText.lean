/-
The text form of the case trees (`KeplerTame/LpTree.lean`), read by the checker and written by
the search driver (`scripts/lp_search.py`).  One command per line, in preorder:

    leaf ys 12:3ff 40:bfb17e87 ...      a certificate, as a sparse line of realfp; the zeros
                                        at the end of the 16 hexadecimal digits may be left out
    hyp ynLe 3 218/100                  the hypothesis, then the opposite one
    s4 7                                the cases of the face 7, with four darts (also s5, s6)

No Mathlib.
-/
import KeplerTame.LpTree

namespace Tame

/-- The words of a line. -/
def wordsOf (s : String) : List String := (s.splitOn " ").filter fun w => w != ""

/-- `p` or `p/q`, natural numbers. -/
def parseQ (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [p] => p.toNat?.map fun n => (n : Rat)
  | [p, q] => do
    let a ← p.toNat?
    let b ← q.toNat?
    if b == 0 then none else some ((a : Rat) / (b : Rat))
  | _ => none

/-- A hypothesis: the name of the constructor and its arguments. -/
def parseHyp : List String → Option Hyp
  | ["ynLe", i, q] => do some (.ynLe (← i.toNat?) (← parseQ q))
  | ["ynGe", i, q] => do some (.ynGe (← i.toNat?) (← parseQ q))
  | ["yeLe", a, b, q] => do some (.yeLe (← a.toNat?) (← b.toNat?) (← parseQ q))
  | ["yeGe", a, b, q] => do some (.yeGe (← a.toNat?) (← b.toNat?) (← parseQ q))
  | ["yeLeS8", a, b] => do some (.yeLeS8 (← a.toNat?) (← b.toNat?))
  | ["yeGeS8", a, b] => do some (.yeGeS8 (← a.toNat?) (← b.toNat?))
  | ["perLe", a, b, c, q] => do
    some (.perLe (← a.toNat?) (← b.toNat?) (← c.toNat?) (← parseQ q))
  | ["perGe", a, b, c, q] => do
    some (.perGe (← a.toNat?) (← b.toNat?) (← c.toNat?) (← parseQ q))
  | ["yeLeYe", a, b, c, d] => do
    some (.yeLeYe (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?))
  | _ => none

/-- The text of a hypothesis. -/
def Hyp.toText : Hyp → String
  | .ynLe i q => s!"ynLe {i} {q}"
  | .ynGe i q => s!"ynGe {i} {q}"
  | .yeLe a b q => s!"yeLe {a} {b} {q}"
  | .yeGe a b q => s!"yeGe {a} {b} {q}"
  | .yeLeS8 a b => s!"yeLeS8 {a} {b}"
  | .yeGeS8 a b => s!"yeGeS8 {a} {b}"
  | .perLe a b c q => s!"perLe {a} {b} {c} {q}"
  | .perGe a b c q => s!"perGe {a} {b} {c} {q}"
  | .yeLeYe a b c d => s!"yeLeYe {a} {b} {c} {d}"

/-- The word `idx:hex` of a certificate, with the zeros that were left out at the end. -/
def padWord (w : String) : String :=
  match w.splitOn ":" with
  | [i, h] => i ++ ":" ++ h ++ String.ofList (List.replicate (16 - h.length) '0')
  | _ => w

/-- A command. -/
def parseCmd : List String → Option Cmd
  | "leaf" :: r => some (.leaf (RealFP.LP.F.certLine (" ".intercalate (r.map padWord))))
  | "hyp" :: r => (parseHyp r).map Cmd.hyp
  | ["s4", i] => i.toNat?.map Cmd.s4
  | ["s5", i] => i.toNat?.map Cmd.s5
  | ["s6", i] => i.toNat?.map Cmd.s6
  | _ => none

/-- The commands of a text: one per line; empty lines are skipped. -/
def parseTree (s : String) : Option (List Cmd) :=
  (((s.splitOn "\n").map wordsOf).filter fun ws => !ws.isEmpty).mapM parseCmd

/-- The text of the tree shows that the graph `L` is impossible. -/
def treeCheckText (L : Fgraph) (s : String) : Bool :=
  match parseTree s with
  | some cmds => treeCheck L cmds
  | none => false

/-- One step down the tree: `hyp f` adds the hypothesis `f`; `s4 i k` is the case `k` of the
split of the face `i` (also `s5`, `s6`). -/
def stepCase (p : Fgraph × Case) : List String → Option (Fgraph × Case)
  | "hyp" :: r => (parseHyp r).map fun f => (p.1, p.2.add f)
  | ["s4", i, k] => do
    let l ← p.1[← i.toNat?]?
    if l.length == 4 && allE p.2 l then (split4 p.1 p.2 l)[← k.toNat?]? else none
  | ["s5", i, k] => do
    let l ← p.1[← i.toNat?]?
    if l.length == 5 && allE p.2 l then (split5 p.1 p.2 l)[← k.toNat?]? else none
  | ["s6", i, k] => do
    let l ← p.1[← i.toNat?]?
    if l.length == 6 && allE p.2 l then (split6 p.1 p.2 l)[← k.toNat?]? else none
  | _ => none

/-- The case at the end of a path from the plain case of `L`. -/
def caseAt (L : Fgraph) (steps : List (List String)) : Option (Fgraph × Case) :=
  steps.foldlM stepCase (L, ⟨true, []⟩)

/-- The name of a variable. -/
def Var.toText : Var → String
  | .yn i => s!"yn.{i}"
  | .ln i => s!"ln.{i}"
  | .rho i => s!"rho.{i}"
  | .ye a b => s!"ye.{a}.{b}"
  | .azim a b => s!"azim.{a}.{b}"
  | .rhazim a b => s!"rhazim.{a}.{b}"
  | .sol a b => s!"sol.{a}.{b}"
  | .tau a b => s!"tau.{a}.{b}"

end Tame

namespace Tame

/-- The check of a batch of trees: `s` is the text of the trees of the `n` graphs of the archive
that start at the graph `a`, with a `#` between two trees. -/
def batchCheck (a n : Nat) (s : String) : Bool :=
  let ts := s.splitOn "#"
  (List.range n).all fun i =>
    match Archive[a + i]?, ts[i]? with
    | some L, some t => treeCheckText L t
    | _, _ => false

end Tame
