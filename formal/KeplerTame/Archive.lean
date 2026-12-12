/-
The archive of tame graphs: 9 + 1,253 + 16,080 + 2,373 = 19,715 graphs.

The text files in `Archive/` are written by `scripts/mk_archive.py` from `Tri.ML`, `Quad.ML`,
`Pent.ML` and `Hex.ML` of Flyspeck (`formal_graph/archive`), which are copies of the archive of the
Isabelle classification.  One graph per line, faces separated by a blank, vertices by commas.
-/
import KeplerTame.Check

namespace Tame

def parseFace (s : String) : List Nat := (s.splitOn ",").map String.toNat!

def parseGraph (s : String) : Fgraph := ((s.splitOn " ").filter (fun t => t ≠ "")).map parseFace

def parseArchive (s : String) : Array Fgraph :=
  (((s.splitOn "\n").filter (fun t => t ≠ "")).map parseGraph).toArray

def archTri : Array Fgraph := parseArchive (include_str "Archive/Tri.txt")
def archQuad : Array Fgraph := parseArchive (include_str "Archive/Quad.txt")
def archPent : Array Fgraph := parseArchive (include_str "Archive/Pent.txt")
def archHex : Array Fgraph := parseArchive (include_str "Archive/Hex.txt")

/-- The archive for the graphs generated from `Seed p` (largest face with `p + 3` vertices). -/
def arch (p : Nat) : Array Fgraph :=
  match p with
  | 0 => archTri
  | 1 => archQuad
  | 2 => archPent
  | _ => archHex

def ixTri : ArchIndex := mkIndex archTri
def ixQuad : ArchIndex := mkIndex archQuad
def ixPent : ArchIndex := mkIndex archPent
def ixHex : ArchIndex := mkIndex archHex

/-- The archive: all 19,715 graphs. -/
def Archive : List Fgraph := archTri.toList ++ archQuad.toList ++ archPent.toList ++ archHex.toList

end Tame
