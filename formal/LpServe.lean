/-
The server of the search for the case trees of the linear programs (not part of the proof):
  lake exe lp_serve
It reads requests from the standard input, one per line, and answers each one with lines that
end with the line `end`:

  lp G STEP ; STEP ; ...     the linear program of a case of the graph `G` of the archive
                             (`Tame.stepCase` gives the steps): lines `face I ALLE NODES...`,
                             `std B`, `hyp ...` (the hypotheses of the case), `var J NAME`, then the
                             linear program in the format of realfp
  check G                    followed by the lines of a tree (`KeplerTame/LpTreeText.lean`) and
                             a line `end`: the answer is `ok` or `fail`
  shrink G                   followed by a tree and a line `end`: the answer is the tree with
                             shorter certificates (fewer digits, the small multipliers left
                             out; each one passes the check), or `fail`

`scripts/lp_search.py` is the client.
-/
import KeplerTame.LpTreeText
open Tame

/-- The lists of words between the words `;`. -/
def splitSteps (ws : List String) : List (List String) :=
  let (acc, cur) := ws.foldl (init := (([] : List (List String)), ([] : List String)))
    fun (acc, cur) w => if w == ";" then (cur.reverse :: acc, []) else (acc, w :: cur)
  (if cur.isEmpty then acc else cur.reverse :: acc).reverse

def answerLp (arch : Array Fgraph) (out : IO.FS.Stream) (g : String) (r : List String) :
    IO Unit := do
  match (g.toNat?.bind fun i => arch[i]?).bind fun L => caseAt L (splitSteps r) with
  | none => out.putStrLn "error"
  | some (L, c) =>
    let mut i := 0
    for l in L do
      out.putStrLn s!"face {i} {if allE c l then 1 else 0} {" ".intercalate (l.map toString)}"
      i := i + 1
    out.putStrLn s!"std {if c.std then 1 else 0}"
    for f in (closeCase L c).hyps do
      out.putStrLn s!"hyp {f.toText}"
    let mut j := 0
    for v in caseVars L c do
      out.putStrLn s!"var {j} {v.toText}"
      j := j + 1
    out.putStr (caseLP L c).toText

partial def readTree (inp : IO.FS.Stream) (acc : Array String) : IO (Array String) := do
  let line ← inp.getLine
  if line.isEmpty || wordsOf (line.replace "\n" "") == ["end"] then return acc
  readTree inp (acc.push (line.replace "\n" ""))

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87 else 0

/-- The word `idx:hex` with `d` hexadecimal digits, without the zeros at the end; `none` when
the number is below `2 ^ (-k)`. -/
def cutWord (d k : Nat) (w : String) : Option String :=
  match w.splitOn ":" with
  | [i, h] =>
    let e := ((h.toList.take 3).foldl (fun a c => 16 * a + hexVal c) 0) % 2048
    if e + k < 1023 then none
    else
      let t := ((h.toList.take d).reverse.dropWhile (· == '0')).reverse
      some (i ++ ":" ++ String.ofList t)
  | _ => some w

/-- The pairs (digits, exponent) that `shrink` tries, in order. -/
def cutLevels : List (Nat × Nat) :=
  [(4, 8), (5, 10), (6, 13), (7, 17), (8, 21), (10, 28), (13, 40), (16, 2000)]

/-- The first short form of the certificate that passes the check. -/
def shrinkLeaf (L : Fgraph) (c : Case) (ws : List String) : Option (List String) :=
  let vs := caseVars L c
  let m := varIndex vs
  let rows := allRows2 L c
  cutLevels.findSome? fun (d, k) =>
    let ws' := ws.filterMap (cutWord d k)
    if leafCheckV vs m rows (RealFP.LP.F.certLine (" ".intercalate ("ys" :: ws'.map padWord))) then
      some ws'
    else none

/-- `Tame.run`, with the certificates of the leaves replaced by shorter ones. -/
def shrinkRun (out : Array String) :
    List (List String) → List (Fgraph × Case) → Option (Array String)
  | [], s => if s.isEmpty then some out else none
  | _ :: _, [] => none
  | ws :: r, p :: s =>
    match ws with
    | "leaf" :: "ys" :: es =>
      match shrinkLeaf p.1 p.2 es with
      | some es' => shrinkRun (out.push (" ".intercalate ("leaf" :: "ys" :: es'))) r s
      | none => none
    | _ =>
      let out := out.push (" ".intercalate ws)
      match parseCmd ws with
      | some (.hyp f) => shrinkRun out r ((p.1, p.2.add f) :: (p.1, p.2.add f.neg) :: s)
      | some (.s4 i) =>
        match p.1[i]? with
        | some l => if l.length == 4 && allE p.2 l then shrinkRun out r (split4 p.1 p.2 l ++ s)
                    else none
        | none => none
      | some (.s5 i) =>
        match p.1[i]? with
        | some l => if l.length == 5 && allE p.2 l then shrinkRun out r (split5 p.1 p.2 l ++ s)
                    else none
        | none => none
      | some (.s6 i) =>
        match p.1[i]? with
        | some l => if l.length == 6 && allE p.2 l then shrinkRun out r (split6 p.1 p.2 l ++ s)
                    else none
        | none => none
      | _ => none

partial def serve (arch : Array Fgraph) (inp out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  match wordsOf ((line.replace "\n" "").replace "\r" "") with
  | "lp" :: g :: r => answerLp arch out g r
  | ["check", g] =>
    let ls ← readTree inp #[]
    match g.toNat?.bind fun i => arch[i]? with
    | some L => out.putStrLn (if treeCheckText L ("\n".intercalate ls.toList) then "ok" else "fail")
    | none => out.putStrLn "error"
  | ["shrink", g] =>
    let ls ← readTree inp #[]
    let ts := (ls.toList.map wordsOf).filter fun ws => !ws.isEmpty
    match (g.toNat?.bind fun i => arch[i]?).bind fun L => shrinkRun #[] ts [(L, ⟨true, []⟩)] with
    | some o => for l in o do out.putStrLn l
    | none => out.putStrLn "fail"
  | ["count"] => out.putStrLn s!"{arch.size}"
  | ["quit"] => return
  | _ => out.putStrLn "error"
  out.putStrLn "end"
  out.flush
  serve arch inp out

def main : IO Unit := do
  serve Archive.toArray (← IO.getStdin) (← IO.getStdout)
