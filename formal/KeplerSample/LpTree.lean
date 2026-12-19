/-
Sample port, stage 41 of `linear_programming_results`: the case tree of a graph
(`formal_lp/hypermap/main/prove_flyspeck_lp.hl`: `verify_lp_case`, `verify_lp_certificate`).

* `run_sound`: the cases that the commands close are impossible;
* `false_of_treeCheck`: a graph whose tree passes the check is not the graph of a contravening
  packing;
* `no_iso_of_treeCheck`: the same for a graph of the archive, with the isomorphism;
* `lp_results_of_trees`: `LinearProgrammingResults Tame.Archive` from a tree for each graph.
-/
import KeplerSample.LpSplit
import KeplerSample.LpLeaf2
import KeplerSample.LpEntry
import KeplerTame.LpTree

namespace Kepler.Sample
open Set Function Real

variable {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}

/-- A case with its invariant that passes the check of a leaf is impossible. -/
theorem false_of_inv_check (cV : contravening V) (hmain : lpMainEstimate)
    (P : Flyspeck.P_lp_ineqs) (K : Flyspeck.P_kcblrqc_ineq_def) {L : List (List ℕ)}
    {c : Tame.Case} {E : Set (Set Space)} (hinv : Inv L c g h V E) {y : FloatArray}
    (hy : Tame.caseCheck2 L c y = true) : False :=
  false_of_caseCheck2 hinv.1 hinv.2.1 cV hmain P K hinv.2.2.1 hinv.2.2.2 hy

/-- One more hypothesis. -/
theorem add_inv {L : List (List ℕ)} {c : Tame.Case} {E : Set (Set Space)}
    (hinv : Inv L c g h V E) {f : Tame.Hyp} (hf : HypHolds (lpVal g h V E) f) :
    Inv L (c.add f) g h V E := by
  obtain ⟨hc, ht, hstd, hF⟩ := hinv
  refine ⟨hc, ht, hstd, ?_⟩
  intro f' hf'
  rcases List.mem_cons.1 hf' with rfl | hf'
  · exact hf
  · exact hF f' hf'

/-- The cases that the commands close are impossible. -/
theorem run_sound (cV : contravening V) (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs)
    (K : Flyspeck.P_kcblrqc_ineq_def) :
    ∀ (cmds : List Tame.Cmd) (s : List (Tame.Fgraph × Tame.Case)), Tame.run cmds s = true →
      ∀ p ∈ s, ∀ E, ¬ Inv p.1 p.2 g h V E := by
  intro cmds
  induction cmds with
  | nil =>
    intro s hs p hp
    simp only [Tame.run, List.isEmpty_iff] at hs
    subst hs
    simp at hp
  | cons cmd r ih =>
    intro s hs p hp
    match s, hs, hp with
    | [], hs, hp => simp at hp
    | p0 :: s, hs, hp =>
      cases cmd with
      | leaf y =>
        simp only [Tame.run, Bool.and_eq_true] at hs
        rcases List.mem_cons.1 hp with rfl | hp
        · exact fun E hinv => false_of_inv_check cV hmain P K hinv hs.1
        · exact ih s hs.2 p hp
      | hyp f =>
        simp only [Tame.run] at hs
        have k := ih _ hs
        rcases List.mem_cons.1 hp with rfl | hp
        · intro E hinv
          rcases hyp_or_neg (lpVal g h V E) f with hf | hf
          · exact k (p.1, p.2.add f) List.mem_cons_self E (add_inv hinv hf)
          · exact k (p.1, p.2.add f.neg) (List.mem_cons_of_mem _ List.mem_cons_self) E
              (add_inv hinv hf)
        · exact k p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      | s4 i =>
        simp only [Tame.run] at hs
        split at hs
        · rename_i l hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨⟨hlen, hb⟩, hs⟩ := hs
          have k := ih _ hs
          rcases List.mem_cons.1 hp with rfl | hp
          · intro E hinv
            obtain ⟨q, hq, E', hinv'⟩ := split4_sound P hinv (List.mem_of_getElem? hl) hlen hb
            exact k q (List.mem_append_left _ hq) E' hinv'
          · exact k p (List.mem_append_right _ hp)
        · exact absurd hs Bool.false_ne_true
      | s5 i =>
        simp only [Tame.run] at hs
        split at hs
        · rename_i l hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨⟨hlen, hb⟩, hs⟩ := hs
          have k := ih _ hs
          rcases List.mem_cons.1 hp with rfl | hp
          · intro E hinv
            obtain ⟨q, hq, E', hinv'⟩ :=
              split5_sound hmain P hinv (List.mem_of_getElem? hl) hlen hb
            exact k q (List.mem_append_left _ hq) E' hinv'
          · exact k p (List.mem_append_right _ hp)
        · exact absurd hs Bool.false_ne_true
      | s6 i =>
        simp only [Tame.run] at hs
        split at hs
        · rename_i l hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨⟨hlen, hb⟩, hs⟩ := hs
          have k := ih _ hs
          rcases List.mem_cons.1 hp with rfl | hp
          · intro E hinv
            obtain ⟨q, hq, E', hinv'⟩ :=
              split6_sound hmain P hinv (List.mem_of_getElem? hl) hlen hb
            exact k q (List.mem_append_left _ hq) E' hinv'
          · exact k p (List.mem_append_right _ hp)
        · exact absurd hs Bool.false_ne_true

/-- A graph whose case tree passes the check is not the graph of a contravening packing. -/
theorem false_of_treeCheck (cV : contravening V) (hmain : lpMainEstimate)
    (P : Flyspeck.P_lp_ineqs) (K : Flyspeck.P_kcblrqc_ineq_def) {L : List (List ℕ)}
    (hc : lpCond L g h V (ESTD V)) {cmds : List Tame.Cmd}
    (hy : Tame.treeCheck L cmds = true) : False :=
  run_sound cV hmain P K cmds _ hy (L, ⟨true, []⟩) List.mem_cons_self (ESTD V)
    ⟨hc, contravening_lp_tau cV hmain, fun _ => rfl, fun _ hf => nomatch hf⟩

/-- The fan of a contravening packing is not isomorphic to a graph of the archive whose case
tree passes the check. -/
theorem no_iso_of_treeCheck (cV : contravening V) (hmain : lpMainEstimate)
    (P : Flyspeck.P_lp_ineqs) (K : Flyspeck.P_kcblrqc_ineq_def) {L : List (List ℕ)}
    (hL : L ∈ Tame.Archive) {cmds : List Tame.Cmd} (hy : Tame.treeCheck L cmds = true) :
    ¬ (hypermapOfFan V (ESTD V)).Iso (hypermapOfList L) := by
  intro hiso
  obtain ⟨⟨g, h, hc⟩, -⟩ := contravening_lp_cond_archive cV hmain hL hiso
  exact false_of_treeCheck cV hmain P K hc hy

/-- `linear_programming_results` for the archive, from a case tree for each graph. -/
theorem lp_results_of_trees (K : Flyspeck.P_kcblrqc_ineq_def)
    (ht : ∀ L ∈ Tame.Archive, ∃ cmds, Tame.treeCheck L cmds = true) :
    LinearProgrammingResults Tame.Archive := by
  intro V P hmain hex cV
  obtain ⟨L, hL, hiso⟩ := hex
  obtain ⟨cmds, hy⟩ := ht L hL
  exact no_iso_of_treeCheck cV hmain P K hL hy hiso

end Kepler.Sample
