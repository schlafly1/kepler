/-
Statistics for the choice of the pieces of the enumeration (not part of the proof):
  lake exe tame_split_stats p k        sizes of the frontiers after 0 .. k rounds
  lake exe tame_split_stats p k n      and the number of graphs generated from each of the n slices
  lake exe tame_split_stats p k w W each   for the graphs of the frontier after k rounds at the
                                           positions j with j % W = w: j and the number of graphs
                                           generated from it (run W of these side by side; from the
                                           output the slices can be weighed for any n)
-/
import KeplerTame.Split
open Tame

/-- The number of graphs generated from the work list (at most `n` more steps). -/
def countN (p : Nat) : Nat → List Graph → Nat → List Graph × Nat
  | 0, ws, c => (ws, c)
  | _ + 1, [], c => ([], c)
  | n + 1, g :: ws, c => if g.final then countN p n ws (c + 1) else countN p n (nextTame p g ++ ws) (c + 1)

def main (args : List String) : IO Unit := do
  let p := args[0]!.toNat!
  let k := args[1]!.toNat!
  if args.length == 5 then
    let w := args[2]!.toNat!
    let W := args[3]!.toNat!
    let mut j := 0
    let out ← IO.getStdout
    for g in frontier p k do
      if j % W == w then
        out.putStrLn s!"{j} {(countN p 100000000000 [g] 0).2}"
      j := j + 1
    out.flush
    return
  let t0 ← IO.monoMsNow
  for j in [0:k+1] do
    let f := frontier p j
    IO.println s!"p={p} rounds {j}: {f.length} graphs, {(f.filter (·.final)).length} final  {(← IO.monoMsNow) - t0} ms"
    (← IO.getStdout).flush
  if h : 2 < args.length then
    let n := args[2].toNat!
    let f := frontier p k
    for i in [0:n] do
      let t1 ← IO.monoMsNow
      let mut ws := slice n i 0 f
      let mut c := 0
      while !ws.isEmpty do
        let (ws', c') := countN p 1000000 ws c
        ws := ws'; c := c'
      IO.println s!"p={p} k={k} slice {i}/{n}: generated {c}  {(← IO.monoMsNow) - t1} ms"
      (← IO.getStdout).flush
