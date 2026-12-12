/-
Checking that every graph produced by the tame enumeration is isomorphic to a graph of an archive.

The search for the archive graph and for the vertex map is not trusted: the result is accepted only
if `decide (IsIso φ Fs a)` holds for the archive entry `a` it points to.
-/
import Std.Data.HashMap
import KeplerTame.Generator
import KeplerTame.Iso

namespace Tame

/-! ### Search for an isomorphism (not trusted) -/

/-- An isomorphism invariant used to index the archive (as `hash` in `ArchCompAux.thy`). -/
def hashKey (fs : Fgraph) : List Nat :=
  let n := fs.flatten.eraseDups.length
  let deg := (List.range n).map (fun i => ((fs.filter (fun f => i ∈ f)).map List.length).sum)
  [n, fs.length] ++ (deg.toArray.qsort (fun x y => x > y)).toList

def compat (I I' : List (Nat × Nat)) : Bool :=
  I.all (fun xy => I'.all (fun xy' => decide (xy.1 = xy'.1) == decide (xy.2 = xy'.2)))

def merge : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], I => I
  | xy :: xys, I => if I.all (fun xy' => xy.1 ≠ xy'.1) then xy :: merge xys I else merge xys I

/-- After `pr_iso_test_rec` of `PlaneGraphIso.thy`, returning the vertex map. -/
def prIsoRec (I : List (Nat × Nat)) : Fgraph → Fgraph → Option (List (Nat × Nat))
  | [], Fs₂ => if Fs₂.isEmpty then some I else none
  | F₁ :: Fs₁, Fs₂ =>
    Fs₂.findSome? (fun F₂ =>
      if F₁.length = F₂.length then
        (List.range F₂.length).findSome? (fun n =>
          let I' := F₁.zip (F₂.rotateLeft n)
          if compat I' I then prIsoRec (merge I' I) Fs₁ (Fs₂.erase F₂) else none)
      else none)

def findIso (Fs₁ Fs₂ : Fgraph) : Option (List (Nat × Nat)) :=
  match prIsoRec [] Fs₁ Fs₂ with
  | some I => some I
  | none => prIsoRec [] Fs₁ (Fs₂.map List.reverse)

/-- The vertex map of an association list. -/
def phi (I : List (Nat × Nat)) (v : Nat) : Nat := (I.lookup v).getD 0

/-- An archive with an index from `hashKey` to positions. -/
structure ArchIndex where
  arr : Array Fgraph
  idx : Std.HashMap (List Nat) (List Nat)

def mkIndex (arr : Array Fgraph) : ArchIndex :=
  ⟨arr, (List.range arr.size).foldl
    (fun m i => m.insert (hashKey (arr.getD i [])) (i :: (m.getD (hashKey (arr.getD i [])) [])))
    {}⟩

/-- A position in the archive and a vertex map (not trusted). -/
def candidate (ix : ArchIndex) (fs : Fgraph) : Option (Nat × List (Nat × Nat)) :=
  (ix.idx.getD (hashKey fs) []).findSome? (fun i =>
    (findIso fs (ix.arr.getD i [])).map (fun I => (i, I)))

/-! ### The checked test -/

/-- The candidate is accepted if its vertex map is an isomorphism onto the archive entry. -/
def verified (arr : Array Fgraph) (fs : Fgraph) (c : Nat × List (Nat × Nat)) : Bool :=
  if h : c.1 < arr.size then decide (IsIso (phi c.2) fs arr[c.1]) else false

def inArchive (ix : ArchIndex) (fs : Fgraph) : Bool :=
  match candidate ix fs with
  | some c => verified ix.arr fs c
  | none => false

theorem inArchive_sound {ix : ArchIndex} {fs : Fgraph} (h : inArchive ix fs = true) :
    ∃ a ∈ ix.arr.toList, Iso fs a := by
  unfold inArchive at h
  split at h
  · rename_i c _
    unfold verified at h
    split at h
    · rename_i hlt
      exact ⟨ix.arr[c.1], by simp, phi c.2, of_decide_eq_true h⟩
    · cases h
  · cases h

/-- Depth-first traversal of the graphs generated from the work list `ws`; `true` if every final
graph that is met passes `inArchive`.  `false` if the fuel runs out. -/
def checkFrom (p : Nat) (ix : ArchIndex) : Nat → List Graph → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | fuel + 1, g :: ws =>
    if g.final then
      if inArchive ix (fgraph g) then checkFrom p ix fuel ws else false
    else checkFrom p ix fuel (nextTame p g ++ ws)

theorem checkFrom_sound (p : Nat) (ix : ArchIndex) :
    ∀ (fuel : Nat) (ws : List Graph), checkFrom p ix fuel ws = true →
      ∀ g ∈ ws, ∀ h, RTranCl (nextTame p) g h → h.final = true →
        ∃ a ∈ ix.arr.toList, Iso (fgraph h) a := by
  intro fuel
  induction fuel with
  | zero => intro ws hc; simp [checkFrom] at hc
  | succ fuel ih =>
    intro ws hc g hg h hr hf
    match ws, hc, hg with
    | g₀ :: ws', hc, hg =>
      unfold checkFrom at hc
      by_cases hfin : g₀.final = true
      · simp only [hfin, ite_true] at hc
        by_cases hin : inArchive ix (fgraph g₀) = true
        · simp only [hin, ite_true] at hc
          rcases List.mem_cons.1 hg with rfl | hg'
          · cases hr with
            | refl => exact inArchive_sound hin
            | step hmem _ => rw [nextTame_of_final hfin] at hmem; cases hmem
          · exact ih ws' hc g hg' h hr hf
        · simp [hin] at hc
      · simp only [hfin] at hc
        rcases List.mem_cons.1 hg with rfl | hg'
        · cases hr with
          | refl => exact absurd hf hfin
          | step hmem hr' =>
            exact ih _ hc _ (List.mem_append_left _ hmem) h hr' hf
        · exact ih _ hc g (List.mem_append_right _ hg') h hr hf

end Tame
