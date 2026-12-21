/-
The enumeration in pieces, so that the pieces can be run in parallel.

`frontier p k` is the list of graphs reached from `Seed p` after `k` rounds, where a round replaces
every graph that is not final by its successors.  Every final graph of the enumeration is reached
from a graph of the frontier (`frontier_reach`).  `slice n i 0 ws` is every `n`-th graph of the
list `ws`, starting with the `i`-th; each graph of `ws` is in one of the `n` slices (`mem_slice`).
So `checkFrom` on the `n` slices of a frontier gives the same conclusion as `checkFrom` on the
seed (`checkSlices_sound`).

No Mathlib.
-/
import KeplerTame.Check

namespace Tame

/-- One round: the graphs that are not final are replaced by their successors. -/
def stepAll (p : Nat) : List Graph → List Graph
  | [] => []
  | g :: ws => if g.final then g :: stepAll p ws else nextTame p g ++ stepAll p ws

/-- The graphs after `k` rounds from the seed. -/
def frontier (p : Nat) : Nat → List Graph
  | 0 => [Seed p]
  | k + 1 => stepAll p (frontier p k)

/-- The graphs of `ws` at the positions `j'` with `(j + j') % n = i`. -/
def slice (n i : Nat) : Nat → List Graph → List Graph
  | _, [] => []
  | j, g :: ws => if j % n = i then g :: slice n i (j + 1) ws else slice n i (j + 1) ws

theorem stepAll_reach (p : Nat) : ∀ (ws : List Graph) (g : Graph), g ∈ ws →
    ∀ h, RTranCl (nextTame p) g h → h.final = true →
      ∃ g' ∈ stepAll p ws, RTranCl (nextTame p) g' h := by
  intro ws
  induction ws with
  | nil => intro g hg; cases hg
  | cons g₀ ws ih =>
    intro g hg h hr hf
    by_cases hfin : g₀.final = true
    · rcases List.mem_cons.1 hg with rfl | hg'
      · exact ⟨g, by simp [stepAll, hfin], hr⟩
      · obtain ⟨g', hg'', hr'⟩ := ih g hg' h hr hf
        exact ⟨g', by simp [stepAll, hfin, hg''], hr'⟩
    · rcases List.mem_cons.1 hg with rfl | hg'
      · cases hr with
        | refl => exact absurd hf hfin
        | step hmem hr' =>
          exact ⟨_, by simp only [stepAll, hfin]; exact List.mem_append_left _ hmem, hr'⟩
      · obtain ⟨g', hg'', hr'⟩ := ih g hg' h hr hf
        exact ⟨g', by simp only [stepAll, hfin]; exact List.mem_append_right _ hg'', hr'⟩

theorem frontier_reach (p : Nat) (h : Graph) (hr : RTranCl (nextTame p) (Seed p) h)
    (hf : h.final = true) : ∀ k, ∃ g ∈ frontier p k, RTranCl (nextTame p) g h := by
  intro k
  induction k with
  | zero => exact ⟨Seed p, List.mem_singleton.2 rfl, hr⟩
  | succ k ih =>
    obtain ⟨g, hg, hr'⟩ := ih
    exact stepAll_reach p _ g hg h hr' hf

theorem mem_slice (n : Nat) (hn : 0 < n) : ∀ (ws : List Graph) (j : Nat) (g : Graph), g ∈ ws →
    ∃ i, i < n ∧ g ∈ slice n i j ws := by
  intro ws
  induction ws with
  | nil => intro j g hg; cases hg
  | cons g₀ ws ih =>
    intro j g hg
    rcases List.mem_cons.1 hg with rfl | hg'
    · exact ⟨j % n, Nat.mod_lt _ hn, by simp [slice]⟩
    · obtain ⟨i, hi, hm⟩ := ih (j + 1) g hg'
      refine ⟨i, hi, ?_⟩
      by_cases hji : j % n = i
      · simp [slice, hji, hm]
      · simp [slice, hji, hm]

/-- If `checkFrom` accepts the `n` slices of the frontier after `k` rounds, then every final graph
of the enumeration from `Seed p` is isomorphic to a graph of the index. -/
theorem checkSlices_sound (p : Nat) (ix : ArchIndex) (fuel k n : Nat) (hn : 0 < n)
    (hc : ∀ i, i < n → checkFrom p ix fuel (slice n i 0 (frontier p k)) = true)
    (h : Graph) (hr : RTranCl (nextTame p) (Seed p) h) (hf : h.final = true) :
    ∃ a ∈ ix.arr.toList, Iso (fgraph h) a := by
  obtain ⟨g, hg, hr'⟩ := frontier_reach p h hr hf k
  obtain ⟨i, hi, hm⟩ := mem_slice n hn _ 0 g hg
  exact checkFrom_sound p ix fuel _ (hc i hi) g hm h hr' hf

end Tame
