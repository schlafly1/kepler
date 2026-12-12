/-
Statistics of the tame graph enumeration (not part of the proof):
  lake exe tame_stats [p ...]
For each p it prints the number of graphs generated, the number of final graphs, how many of them
are found in the archive, and how many archive graphs are met.  Progress is printed every
million graphs.
-/
import KeplerTame.Archive
open Tame

structure Stats where
  nodes : Nat := 0
  finals : Nat := 0
  missed : Nat := 0
  hit : Std.HashMap Nat Unit := {}
  maxStack : Nat := 0

/-- Process at most `n` graphs of the work list. -/
def runN (p : Nat) (ix : ArchIndex) : Nat → List Graph → Stats → List Graph × Stats
  | 0, ws, s => (ws, s)
  | _ + 1, [], s => ([], s)
  | n + 1, g :: ws, s =>
    let s := { s with nodes := s.nodes + 1, maxStack := max s.maxStack (ws.length + 1) }
    if g.final then
      match candidate ix (fgraph g) with
      | some c =>
        if verified ix.arr (fgraph g) c then
          runN p ix n ws { s with finals := s.finals + 1, hit := s.hit.insert c.1 () }
        else runN p ix n ws { s with finals := s.finals + 1, missed := s.missed + 1 }
      | none => runN p ix n ws { s with finals := s.finals + 1, missed := s.missed + 1 }
    else runN p ix n (nextTame p g ++ ws) s

def ixOf (p : Nat) : ArchIndex :=
  match p with
  | 0 => ixTri
  | 1 => ixQuad
  | 2 => ixPent
  | _ => ixHex

def main (args : List String) : IO Unit := do
  let ps := if args.isEmpty then [0, 1, 2, 3] else args.map String.toNat!
  for p in ps do
    let t0 ← IO.monoMsNow
    let ix := ixOf p
    let mut ws := [Seed p]
    let mut s : Stats := {}
    while !ws.isEmpty do
      let (ws', s') := runN p ix 1000000 ws s
      ws := ws'; s := s'
      IO.println s!"  p={p}: generated {s.nodes}  final {s.finals}  not in archive {s.missed}  archive graphs met {s.hit.size}  stack {ws.length} (max {s.maxStack})  {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
    IO.println s!"p={p}: archive {ix.arr.size}  generated {s.nodes}  final {s.finals}  not in archive {s.missed}  archive graphs met {s.hit.size}  time {(← IO.monoMsNow) - t0} ms"
