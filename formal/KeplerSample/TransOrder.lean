/-
Sample port, stage 11 of `restricted_hypermaps_are_planegraphs_v4`: the darts `ytrans`,
`ztrans` at which the loop is cut are darts of the loop `r` that the transformation starts
with (`PNXVWFS1`, `PNXVWFS2` of `tame/PNXVWFS.hl`), and the face chosen in the graph is the
core of `r` (`minimalFace_core` of `tame/reduction3.hl`).

* `cut_index`, `trans_chain2`: after one step the loop follows the face of `x` up to the dart
  `l'z`, and its darts are darts of the old loop or darts of the face of `x` on that way;
* `trans_inv`: a dart of the loop after `i` steps is a dart of `r` or a dart of the face of `x`
  before `ytrans i`;
* `ytrans_mem` (`PNXVWFS1`), `ztrans_mem` (`PNXVWFS2`);
* `minimalFace_core`, `coreTriple_mem` (`mem_core_triple_minimalFace`).

Not Flyspeck's proofs.
-/
import KeplerSample.SubdivReduction

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

theorem get_app (P Q : List γ) (t : ℕ) : (P ++ Q)[P.length + t]? = Q[t]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem prevEl_mem {s : List γ} (hs : s.Nodup) {v : γ} (hv : v ∈ s) : prevEl s v ∈ s := by
  have hpos : 0 < s.length := List.length_pos_of_mem hv
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  have hj : (i + s.length - 1) % s.length < s.length := Nat.mod_lt _ hpos
  have e := prevEl_of hs hi (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  rw [hiv] at e
  rw [e]
  exact List.getElem_mem _

/-- The place of `x` in the loop cut at `z` and `y`. -/
theorem cut_index {r : List γ} (hr : r.Nodup) {x y z : γ} {A B : List γ} {m : ℕ}
    (hrot : Tame.Rot r (z :: (A ++ y :: B)))
    (hG : ∀ k < r.length, (z :: (A ++ y :: B))[k]? = some ((nextEl r)^[k] z))
    (hx : x ∈ z :: A) (hm : (nextEl r)^[m + 1] x = y) (hlen : m + 2 ≤ r.length) :
    ∃ i, i + m = A.length ∧ (nextEl r)^[i] z = x ∧ r.length = A.length + B.length + 2 := by
  have hn : r.length = A.length + B.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hzr : z ∈ r := hrot.mem_iff.2 (by simp)
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  have hi' : i ≤ A.length := by
    have := hi
    simp only [List.length_cons] at this
    omega
  have hpl : (z :: (A ++ [y])).length = A.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hpre : ∀ j ≤ A.length + 1, (z :: (A ++ y :: B))[j]? = (z :: (A ++ [y]))[j]? := by
    intro j hj
    rw [show z :: (A ++ y :: B) = (z :: (A ++ [y])) ++ B by simp]
    exact List.getElem?_append_left (by omega)
  have hxi : (z :: (A ++ [y]))[i]? = some x := by
    rw [show z :: (A ++ [y]) = (z :: A) ++ [y] by simp, List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi, hix]
  have e1 : (nextEl r)^[i] z = x := by
    have := hG i (by omega)
    rw [hpre i (by omega), hxi] at this
    exact (Option.some.inj this).symm
  have e2 : (nextEl r)^[A.length + 1] z = y := by
    have := hG (A.length + 1) (by omega)
    have h2 : (z :: (A ++ [y]))[A.length + 1]? = some y := by simp
    rw [hpre _ (Nat.le_refl _), h2] at this
    exact (Option.some.inj this).symm
  have e3 : (nextEl r)^[m + 1 + i] z = y := by rw [iterate_add_apply, e1, hm]
  have hidx : m + 1 + i = A.length + 1 := by
    by_cases hlt : m + 1 + i < r.length
    · exact nextEl_iter_inj hr hzr hlt (by omega) (e3.trans e2.symm)
    · obtain ⟨q, hq⟩ : ∃ q, m + 1 + i = q + r.length := ⟨m + 1 + i - r.length, by omega⟩
      rw [hq, iterate_add_apply, nextEl_iter_len hr hzr] at e3
      have := nextEl_iter_inj hr hzr (k := q) (k' := A.length + 1) (by omega) (by omega)
        (e3.trans e2.symm)
      omega
  exact ⟨i, by omega, e1, hn⟩

end generic

section
variable {L : List (List ℕ)}

/-- After one step the loop follows the face of `x` up to the dart `l'z`. -/
theorem trans_chain2 (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    lZ L N r x ∈ r ∧
      (∀ k, 1 ≤ k → k ≤ lM L r x + 1 → (fList L)^[k] x ≠ lZ L N r x) ∧
      ∃ q, (∀ k ≤ lM L r x + 2 + q,
          (nextEl (transformList L x (N, r)).2)^[k] x = (fList L)^[k] x) ∧
        lZ L N r x = (fList L)^[lM L r x + 2 + q] x ∧
        (∀ k < q, (fList L)^[lM L r x + 2 + k] x ∉ N.flatten) ∧
        ∀ d ∈ (transformList L x (N, r)).2,
          d ∈ r ∨ ∃ k ≤ lM L r x + 1 + q, d = (fList L)^[k] x := by
  obtain ⟨A, B, l, s1, hT, hrotR, hGR, hrn', hxzA, hl, hlk, hlz⟩ := trans_form hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hnf
  have hy : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hy0 : lY L r x = (fList L)^[lM L r x + 1] x := rfl
  have hyr : lY L r x ∈ r := hrotR.mem_iff.2 (by simp)
  have hzr : lZ L N r x ∈ r := hrotR.mem_iff.2 (by simp)
  obtain ⟨i, hi, e1, hn⟩ := cut_index hrn hrotR hGR hxzA hy hlen
  have cut := cut_chain hrn hrotR hGR hrn' hxzA hy hlen
  have er : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l = (lZ L N r x :: A) ++ (lY L r x :: l) := by
    simp
  have hlen' : ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).length = A.length + 2 + l.length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hget : ∀ t, ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l)[A.length + 1 + t]? =
      (lY L r x :: l)[t]? := by
    intro t
    rw [er]
    exact get_app (lZ L N r x :: A) _ t
  have hyi : A.length + 1 < ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).length := by omega
  have hyget : ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l)[A.length + 1] = lY L r x := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hyi]
    exact hget 0
  have hY : ∀ t ≤ l.length + 1,
      (nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[t] (lY L r x) =
        (fList L)^[t] (lY L r x) := by
    intro t ht
    have h := nextEl_iter hrn' hyi t
    rw [hyget] at h
    cases t with
    | zero => rfl
    | succ t =>
      by_cases htl : t < l.length
      · rw [Nat.mod_eq_of_lt (by omega), hget (t + 1)] at h
        have h2 : (lY L r x :: l)[t + 1]? = l[t]? := rfl
        rw [h2, hlk t htl] at h
        exact (Option.some.inj h).symm
      · have e : A.length + 1 + (t + 1) = ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).length := by
          omega
        rw [e, Nat.mod_self] at h
        have h2 : ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l)[0]? = some (lZ L N r x) := rfl
        rw [h2] at h
        have e3 : t = l.length := by omega
        rw [← Option.some.inj h, e3, hlz]
  have key : ∀ k ≤ lM L r x + 2 + l.length,
      (nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[k] x = (fList L)^[k] x := by
    intro k hk
    by_cases hk1 : k ≤ lM L r x + 1
    · rw [cut k hk1, hch k hk1]
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + (lM L r x + 1) := ⟨k - (lM L r x + 1), by omega⟩
      rw [iterate_add_apply, cut _ (Nat.le_refl _), hy, hY t (by omega), iterate_add_apply,
        ← hy0]
  refine ⟨hzr, fun k h1 h2 e => ?_, l.length, ?_, ?_, ?_, ?_⟩
  · have h3 : (nextEl r)^[k + i] (lZ L N r x) = (nextEl r)^[0] (lZ L N r x) := by
      rw [iterate_add_apply, e1, hch k h2, e]
      rfl
    have := nextEl_iter_inj hrn hzr (by omega) (by omega) h3
    omega
  · rw [hT]
    exact key
  · rw [show lM L r x + 2 + l.length = l.length + 1 + (lM L r x + 1) by omega,
      iterate_add_apply, ← hy0]
    exact hlz.symm
  · intro k hk
    have h2 := (List.getElem?_eq_getElem hk).symm.trans (hlk k hk)
    rw [show lM L r x + 2 + k = k + 1 + (lM L r x + 1) by omega, iterate_add_apply, ← hy0,
      ← Option.some.inj h2]
    exact hl _ (List.getElem_mem _)
  · rw [hT]
    intro d hd
    have hd' : d ∈ [lZ L N r x] ++ (A ++ [lY L r x]) ++ l := hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with (h | h | h) | h
    · exact Or.inl (h ▸ hzr)
    · exact Or.inl (hrotR.mem_iff.2 (by simp [h]))
    · exact Or.inl (h ▸ hyr)
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem h
      refine Or.inr ⟨t + 1 + (lM L r x + 1), by omega, ?_⟩
      have h2 := (List.getElem?_eq_getElem ht).symm.trans (hlk t ht)
      rw [Option.some.inj h2, hy0, ← iterate_add_apply]

/-- A dart of the loop after `i` steps is a dart of `r`, or a dart of the face of `x` before
`ytrans i`. -/
theorem trans_inv (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) :
    ∀ i, ¬ FinalList L (rtrans L N r x i) → ∀ d ∈ rtrans L N r x i,
      d ∈ r ∨ ∃ k ≤ lM L (rtrans L N r x i) x, d = (fList L)^[k] x := by
  intro i
  induction i with
  | zero => intro _ d hd; exact Or.inl hd
  | succ i ih =>
    intro hnf d hd
    have e1 : ntrans L N r x (i + 1) =
        (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
      simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
    have e2 : rtrans L N r x (i + 1) =
        (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
      simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
    have hfi : ¬ FinalList L (rtrans L N r x i) := by
      intro h
      apply hnf
      rw [e2, transformList_final x h]
      exact h
    have h' := AQIUNPP3 ta hg hn hm (i + 1)
    obtain ⟨-, hnorm', hrN', hxr', -, hnext', -, -, -⟩ := AQIUNPP3 ta hg hn hm (i + 1)
    have hrn' := (List.nodup_flatten.1 hnorm'.1).1 _ hrN'
    obtain ⟨-, hbrk, -⟩ := lM_facts hrn' hxr' hnext' hnf
    rw [e1, e2] at h'
    obtain ⟨-, -, q, c1, -, -, c2⟩ := trans_chain2 hg (AQIUNPP3 ta hg hn hm i) hfi h'
    rw [e2] at hbrk hd ⊢
    have hmm : lM L (rtrans L N r x i) x + 1 + q ≤
        lM L (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 x := by
      by_contra hlt
      apply hbrk
      rw [c1 _ (by omega), c1 _ (by omega), iterate_succ_apply']
    rcases c2 d hd with h | ⟨k, hk, rfl⟩
    · rcases ih hfi d h with h2 | ⟨k, hk, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨k, by omega, rfl⟩
    · exact Or.inr ⟨k, by omega, rfl⟩

/-- `PNXVWFS1`. -/
theorem ytrans_mem (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) {i : ℕ}
    (hnf : ¬ FinalList L (rtrans L N r x i)) : ytrans L N r x i ∈ r := by
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := AQIUNPP3 ta hg hn hm i
  have hrn := (List.nodup_flatten.1 hnorm.1).1 _ hrN
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hnf
  have hy : (nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 1] x = ytrans L N r x i :=
    hch _ (Nat.le_refl _)
  have hyr : ytrans L N r x i ∈ rtrans L N r x i := by
    rw [← hy]
    exact nextEl_iter_mem hrn hxr _
  rcases trans_inv ta hg hn hm i hnf _ hyr with h | ⟨k, hk, e⟩
  · exact h
  · have e' : (nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 1] x =
        (nextEl (rtrans L N r x i))^[k] x := by
      rw [hy, e, hch k (by omega)]
    have := nextEl_iter_inj hrn hxr (by omega) (by omega) e'
    omega

/-- `PNXVWFS2`. -/
theorem ztrans_mem (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) {i : ℕ}
    (hnf : ¬ FinalList L (rtrans L N r x i)) : ztrans L N r x i ∈ r := by
  have e1 : ntrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have e2 : rtrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have h' := AQIUNPP3 ta hg hn hm (i + 1)
  rw [e1, e2] at h'
  obtain ⟨hz, c3, -⟩ := trans_chain2 hg (AQIUNPP3 ta hg hn hm i) hnf h'
  have hz' : ztrans L N r x i ∈ rtrans L N r x i := hz
  rcases trans_inv ta hg hn hm i hnf _ hz' with h | ⟨k, hk, e⟩
  · exact h
  · cases k with
    | zero =>
      have e' : ztrans L N r x i = x := e
      rw [e']
      exact hm.2.2.2.1
    | succ k => exact absurd e.symm (c3 (k + 1) (by omega) (by omega))

/-! ### The face chosen in the graph -/

theorem fst_mem_core (hg : GoodList L) {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N)
    {r : List (ℕ × ℕ)} (hr : r ∈ N) {d : ℕ × ℕ} (hd : d ∈ r) : d.1 ∈ core L r := by
  rw [core_eq_lasts hg hnorm hr]
  exact fst_mem_lasts _ r (fun a ha => nfun_fst hg ((loop_facts hnorm hr).1 a ha)) d hd

/-- `minimalFace_core`. -/
theorem minimalFace_core {g : Tame.Graph} {N : List (List (ℕ × ℕ))} (hg : GoodList L)
    (hnorm : NormalList L N) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnf : g.final ≠ true) (hmatch : MatchQuotientList g L N)
    (hu : ∀ l ∈ quotientList L N, l.Nodup) {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hrx : (r, x) = loopChoice2 g L N) :
    core L r = (Tame.minimalFace g.nonFinals).vertices := by
  obtain ⟨l, -, j, -, r0, hr0, hdr, e⟩ := loopChoice_eq hg hnorm hend hnf hmatch hu
  rw [e] at hrx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrx
  have hgQ := good_list_quotient hnorm hend hg
  have hne : g.nonFinals ≠ [] := by
    intro h
    apply hnf
    simp [Tame.Graph.final, h]
  have hf := Tame.nonFinals_mem (Tame.minimalFace_mem hne)
  have hFQ : (Tame.minimalFace g.nonFinals).vertices ∈ quotientList L N := by
    rw [← hmatch.2]
    exact List.mem_map_of_mem hf
  have hFn := hu _ hFQ
  have hv : Tame.minimalVertex g (Tame.minimalFace g.nonFinals) ∈
      (Tame.minimalFace g.nonFinals).vertices := Tame.minimalVertex_mem (hgQ.2.1 _ hFQ)
  have hdF : choiceDart g ∈ listPairs (Tame.minimalFace g.nonFinals).vertices :=
    (mem_listPairs_next hFn).2 ⟨prevEl_mem hFn hv, nextEl_prevEl hFn hv⟩
  have hdQ : choiceDart g ∈ listOfDarts (quotientList L N) :=
    List.mem_flatten.2 ⟨_, List.mem_map_of_mem hFQ, hdF⟩
  obtain ⟨r1, hr1, hdl⟩ := (mem_darts_quotient hg hnorm).1 hdQ
  have e1 : r1 = r := loop_unique hnorm.1 hr1 hr0 ((lasts_sublist _ r1).subset hdl) hdr
  subst e1
  have hdC : choiceDart g ∈ listPairs (core L r1) := by
    rw [core_pairs hg hnorm hr0]
    exact hdl
  have hCQ : core L r1 ∈ quotientList L N := List.mem_map_of_mem hr0
  have e2 : listPairs (core L r1) = listPairs (Tame.minimalFace g.nonFinals).vertices :=
    loop_unique (N := (quotientList L N).map listPairs) hgQ.1 (List.mem_map_of_mem hCQ)
      (List.mem_map_of_mem hFQ) hdC hdF
  have := congrArg (List.map Prod.fst) e2
  rwa [map_fst_listPairs, map_fst_listPairs] at this

/-- `mem_core_triple_minimalFace`: the vertices of the triples are first entries of darts of
the loop `r`. -/
theorem coreTriple_mem (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ coreTriple L N r x) : t.1 ∈ core L r ∧ t.2.1 ∈ core L r := by
  unfold coreTriple tripleData at ht
  simp only [List.map_map, List.mem_map, List.mem_range, comp_apply] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  have hnf : ¬ FinalList L (rtrans L N r x i) := by
    intro h
    have : transformCount L N r x ≤ i := Nat.sInf_le h
    omega
  exact ⟨fst_mem_core hg hm.2.1 hm.2.2.1 (ytrans_mem ta hg hn hm hnf),
    fst_mem_core (d := ztrans L N r x i) hg hm.2.1 hm.2.2.1 (ztrans_mem ta hg hn hm hnf)⟩

end

end Kepler.Sample
