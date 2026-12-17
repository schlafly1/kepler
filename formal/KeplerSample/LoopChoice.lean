/-
Sample port, stage 3 of `restricted_hypermaps_are_planegraphs_v4`: `iso_list_loop_choice`
(`tame/reduction1.hl`, with `loop_choice_props`, `loop_choice_crit`, `marked_list_x_quotient`,
`iso_list_x`).

* `prevEl_cyc`: `prev_el` in a list without repetition;
* `pia_flatten`: the atoms of a list, joined, give the list;
* `loopChoice_eq`: when the graph is not final, `loop_choice2 g L N` is the loop of the family
  that contains the dart `d = (prev_el f w, w)` of the smallest nonfinal face `f`, with `d`;
* `iso_list_loop_choice`;
* `HKBGWJI`: the loop and the dart of `loop_choice2` make a marked list.

Not Flyspeck's proofs.  The dart `d` depends on the graph only.  It is a dart of the quotient,
so the last dart of an atom.  An isomorphism of lists that carries a family with quotient
`fgraph g` to a family with the same quotient fixes the entries of the faces of `g`.
-/
import KeplerSample.IsoMarked
import TameProofs.Step

namespace Kepler.Sample
open Set Function

theorem prevEl_cyc {l : List ℕ} (hl : l ≠ []) (hu : l.Nodup) (j : ℤ) :
    prevEl l (cyc l j) = cyc l (j - 1) := by
  have hpos := List.length_pos_iff.2 hl
  obtain ⟨k, q, hk, hj⟩ := idx_exists hpos j
  have h3 : ((k + l.length - 1 : ℕ) : ℤ) = k + l.length - 1 := by omega
  have hmod : (((k + l.length - 1) % l.length : ℕ) : ℤ) +
      l.length * (((k + l.length - 1) / l.length : ℕ) : ℤ) = k + l.length - 1 := by
    rw [← h3]
    exact_mod_cast Nat.mod_add_div (k + l.length - 1) l.length
  have hk' : (k + l.length - 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [cyc_idx hk hj, cyc_idx (j := j - 1) (q := q - 1 + ((k + l.length - 1) / l.length : ℕ)) hk'
    (by rw [hj]; linear_combination (-1 : ℤ) * hmod), getD_lt hk, getD_lt hk']
  exact prevEl_of hu hk (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hk')

theorem pia_flatten {β : Type} [DecidableEq β] (n : β → β) :
    ∀ r : List β, (partitionIntoAtom n r).flatten = r := by
  refine list_ind2 ?_ ?_ ?_
  · simp [partitionIntoAtom_nil]
  · intro a
    simp [partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]
  · intro a b t ih
    obtain ⟨q, as, e1, e2⟩ := pia_cons_cons n a b t
    rw [e1] at ih
    rw [e2]
    split
    · simpa using ih
    · simpa using ih

theorem map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons b t ih =>
    intro h a ha
    rw [List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact ih h2 a ha

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

/-- The dart of the smallest nonfinal face that `loop_choice2` starts from. -/
noncomputable def choiceDart (g : Tame.Graph) : ℕ × ℕ :=
  (prevEl (Tame.minimalFace g.nonFinals).vertices
      (Tame.minimalVertex g (Tame.minimalFace g.nonFinals)),
    Tame.minimalVertex g (Tame.minimalFace g.nonFinals))

/-- `loop_choice_props`, `loop_choice_crit`. -/
theorem loopChoice_eq {g : Tame.Graph} (hg : GoodList L) (hnorm : NormalList L N)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hnf : g.final ≠ true)
    (hmatch : MatchQuotientList g L N) (hu : ∀ l ∈ quotientList L N, l.Nodup) :
    ∃ l ∈ Tame.fgraph g, ∃ j : ℤ, choiceDart g = pr l j ∧
      ∃ r0 ∈ N, choiceDart g ∈ r0 ∧ loopChoice2 g L N = (r0, choiceDart g) := by
  have hgQ := good_list_quotient hnorm hend hg
  have hne : g.nonFinals ≠ [] := by
    intro h
    apply hnf
    simp [Tame.Graph.final, h]
  have hf := Tame.nonFinals_mem (Tame.minimalFace_mem hne)
  have hl : (Tame.minimalFace g.nonFinals).vertices ∈ Tame.fgraph g := List.mem_map_of_mem hf
  have hlQ : (Tame.minimalFace g.nonFinals).vertices ∈ quotientList L N := by
    rw [← hmatch.2]
    exact hl
  have hlne := hgQ.2.1 _ hlQ
  obtain ⟨j, hj⟩ := exists_cyc (Tame.minimalVertex_mem (g := g) hlne)
  have hd : choiceDart g = pr (Tame.minimalFace g.nonFinals).vertices (j - 1) := by
    unfold choiceDart pr
    rw [← hj, prevEl_cyc hlne (hu _ hlQ), sub_add_cancel]
  refine ⟨_, hl, j - 1, hd, ?_⟩
  have hdQ : choiceDart g ∈ dartsOfList (quotientList L N) := by
    rw [hd]
    exact pr_mem hgQ hlQ _
  obtain ⟨r0, hr0, hdl⟩ := (mem_darts_quotient hg hnorm).1 hdQ
  have hdr : choiceDart g ∈ r0 := (lasts_sublist _ r0).subset hdl
  refine ⟨r0, hr0, hdr, ?_⟩
  obtain ⟨p0, hp0, e⟩ := List.mem_map.1 hdl
  have hp0ne := pia_ne _ r0 p0 hp0
  have hdp : choiceDart g ∈ p0 := by
    rw [← e]
    exact (lasts_sublist id p0).subset (lasts_last id p0 hp0ne)
  have hfl : findList N (choiceDart g) = r0 := findList_eq hnorm.1 hr0 hdr
  have hfp : findList (parts L r0) (choiceDart g) = p0 := by
    refine findList_eq ?_ hp0 hdp
    rw [pia_flatten]
    exact (loop_facts hnorm hr0).2.1
  have : loopChoice2 g L N = (findList N (choiceDart g),
      (findList (parts L (findList N (choiceDart g))) (choiceDart g)).getLastD default) := rfl
  rw [this, hfl, hfp, e]

/-- `iso_list_loop_choice`. -/
theorem iso_list_loop_choice {g : Tame.Graph} {L' : List (List ℕ)} {N' : List (List (ℕ × ℕ))}
    {r r' : List (ℕ × ℕ)} {x x' : ℕ × ℕ} (hg : GoodList L) (hnorm : NormalList L N)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hnf : g.final ≠ true)
    (hmatch : MatchQuotientList g L N) (hmatch' : MatchQuotientList g L' N')
    (hu : ∀ l ∈ quotientList L N, l.Nodup) (hmark' : MarkedList L' N' r' x')
    (hiso : IsoList L ([x] :: r :: N) L' ([x'] :: r' :: N'))
    (hrx : (r, x) = loopChoice2 g L N) : x = x' ∧ loopChoice2 g L' N' = (r', x') := by
  have hg' := isoList_goodList hiso hg
  obtain ⟨l, hl, j, hd, r0, hr0, hdr, e⟩ := loopChoice_eq hg hnorm hend hnf hmatch hu
  rw [e] at hrx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrx
  have hu' : ∀ l ∈ quotientList L' N', l.Nodup := by
    rw [← hmatch'.2, hmatch.2]
    exact hu
  obtain ⟨-, -, -, -, r0', hr0', hdr', e'⟩ := loopChoice_eq hg' hmark'.2.1
    hmark'.1.2.2.2.2.2.2.1 hnf hmatch' hu'
  -- the isomorphism fixes the entries of the faces of `g`
  obtain ⟨φ, hφ, rfl, e2⟩ := hiso
  change [x'] :: r' :: N' = ([choiceDart g] :: r :: N).map (List.map (Prod.map φ φ)) at e2
  simp only [List.map_cons, List.cons.injEq, List.map_nil, and_true] at e2
  obtain ⟨rfl, rfl, rfl⟩ := e2
  have hfix : (Tame.fgraph g).map (List.map φ) = Tame.fgraph g := by
    conv_lhs => rw [hmatch.2]
    rw [← quotientList_pm hφ hg hnorm, ← hmatch'.2]
  have hlfix := map_eq_self hfix l hl
  have hlne : l ≠ [] := by
    have hgQ := good_list_quotient hnorm hend hg
    rw [hmatch.2] at hl
    exact hgQ.2.1 l hl
  have hx : Prod.map φ φ (choiceDart g) = choiceDart g := by
    rw [hd]
    unfold pr
    exact Prod.ext (map_eq_self hlfix _ (cyc_mem hlne _)) (map_eq_self hlfix _ (cyc_mem hlne _))
  refine ⟨hx.symm, ?_⟩
  rw [e', hx]
  have : r0' = r.map (Prod.map φ φ) :=
    loop_unique hmark'.2.1.1 hr0' hmark'.2.2.1 hdr' (by rw [← hx]; exact hmark'.2.2.2.1)
  rw [this]

/-- The last dart of an atom, as the last entry of a part. -/
theorem lasts_part {r : List (ℕ × ℕ)} {y : ℕ × ℕ} (hy : y ∈ lastsA (fList L ∘ eList) r) :
    ∃ p ∈ parts L r, p.getLast? = some y := by
  obtain ⟨p0, hp0, e⟩ := List.mem_map.1 hy
  refine ⟨p0, hp0, ?_⟩
  rw [List.getLastD_eq_getLast?] at e
  cases h : p0.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (pia_ne _ r p0 hp0)
  | some a =>
    rw [h] at e
    exact congrArg some e

/-- `HKBGWJI`. -/
theorem HKBGWJI {g : Tame.Graph} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hg : GoodList L)
    (hr : (hypermapOfList L).IsRestricted) (hnorm : NormalList L N) (hnf : g.final ≠ true)
    (hfl : ¬ FinalList L r) (hsimp : SimpleList (quotientList L N)) (hflag : FlagList L N)
    (hmatch : MatchQuotientList g L N) (hrx : (r, x) = loopChoice2 g L N) :
    MarkedList L N r x := by
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  obtain ⟨l, hl, j, hd, r0, hr0, hdr, e⟩ := loopChoice_eq hg hnorm hend hnf hmatch hsimp.1
  rw [e] at hrx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrx
  have hgQ := good_list_quotient hnorm hend hg
  have hdQ : choiceDart g ∈ dartsOfList (quotientList L N) := by
    rw [hd]
    rw [hmatch.2] at hl
    exact pr_mem hgQ hl _
  obtain ⟨r1, hr1, hdl⟩ := (mem_darts_quotient hg hnorm).1 hdQ
  obtain rfl := loop_unique hnorm.1 hr0 hr1 hdr ((lasts_sublist _ r1).subset hdl)
  obtain ⟨p, hp, hpl⟩ := lasts_part hdl
  refine ⟨hr, hnorm, hr0, hdr, hsimp, lasts_next hnorm hr0 hdl, ?_, fun _ => hflag,
    fun _ => ⟨hflag.1, fun r' p' y hy hp' hr' hnf' _ =>
      List.mem_append_right _ (hflag.2 r' p' y hy hp' hr' hnf')⟩⟩
  have hfd := hflag.2 r p _ hpl hp hr0 hfl
  unfold finalDartList at hfd
  obtain ⟨r2, hr2, hx2⟩ := List.mem_flatten.1 hfd
  obtain ⟨hr2N, hr2f⟩ := List.mem_filter.1 hr2
  rw [findList_eq hnorm.1 hr2N hx2]
  classical
  exact of_decide_eq_true hr2f

end

end Kepler.Sample
