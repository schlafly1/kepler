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
  | ["count"] => out.putStrLn s!"{arch.size}"
  | ["quit"] => return
  | _ => out.putStrLn "error"
  out.putStrLn "end"
  out.flush
  serve arch inp out

def main : IO Unit := do
  serve Archive.toArray (← IO.getStdin) (← IO.getStdout)
