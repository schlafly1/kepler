/-
Sample port, stage 28 of `restricted_hypermaps_are_planegraphs_v4`: the first steps of
`transform_assumption_v2` (`tame/reduction2.hl`, `transform_assumption_v2_lemma`).

One step of the transformation keeps a marked list marked.  In Flyspeck this is the statements
`AQ1`, ..., `AQ13` (`tame/more_tame_concl.hl`), which use `HQYMRTX1_list`
(`tame/tame_list.hl`): the dart `l'z` is on the loop `r`.

* `ZInLoop`: `HQYMRTX1_list`.  Not proved here;
* `transformList_eq2`;
* `step_shape`: the form of one step, from `ZInLoop` (`trans_form_full` without the marked list
  after the step);
* `TransformHard`: the statements `AQ1`, `AQ3`, `AQ4`, `AQ5`, `AQ8`, `AQ9`, `AQ11`, `AQ12`,
  `AQ13`.  Not proved here;
* `transform_of_hard`: `TransformAssumption` from `ZInLoop` and `TransformHard` (the statements
  `AQ2`, `AQ6`, `AQ7`, `AQ10` are proved);
* `reduction_V`.
-/
import KeplerSample.K10Easy

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- `HQYMRTX1_list`: the dart `l'z` is on the loop `r`, and it is not one of the darts of the
loop from `x` to `l'y`.  Not proved here. -/
def ZInLoop (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      lZ L N r x ∈ r ∧
        ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x

/-- `transformList_eq`, with the form of the new loop. -/
theorem transformList_eq2 {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hnf : ¬ FinalList L r) (hz : nextEl r (prevEl r (lZ L N r x)) = lZ L N r x) :
    ∃ (X Y : List (ℕ × ℕ)) (a : ℕ × ℕ), transformList L x (N, r) =
      (Tame.replace r [[lZ L N r x] ++ (Tame.between r (lZ L N r x) (lY L r x) ++ [lY L r x]) ++
        Tame.between (findFace L (lY L r x)) (lY L r x) (lZ L N r x)] N ++ [X ++ ([a] ++ Y)],
       [lZ L N r x] ++ (Tame.between r (lZ L N r x) (lY L r x) ++ [lY L r x]) ++
        Tame.between (findFace L (lY L r x)) (lY L r x) (lZ L N r x)) := by
  unfold transformList
  simp only [hnf, ↓reduceIte, splitNormalList, hz]
  exact ⟨_, _, _, rfl⟩

/-- The form of one step of the transformation of a marked list whose loop is not final, from
`HQYMRTX1_list`. -/
theorem step_shape (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r) (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    ∃ A B l s1 : List (ℕ × ℕ),
      transformList L x (N, r) =
        (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1],
          [lZ L N r x] ++ (A ++ [lY L r x]) ++ l) ∧
      Tame.Rot r (lZ L N r x :: (A ++ lY L r x :: B)) ∧
      (∀ k < r.length, (lZ L N r x :: (A ++ lY L r x :: B))[k]? =
        some ((nextEl r)^[k] (lZ L N r x))) ∧
      ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).Nodup ∧ x ∈ lZ L N r x :: A ∧
      (∀ d ∈ l, d ∉ N.flatten) ∧
      (∀ k < l.length, l[k]? = some ((fList L)^[k + 1] (lY L r x))) ∧
      (fList L)^[l.length + 1] (lY L r x) = lZ L N r x ∧
      Tame.between (findFace L x) (lY L r x) (lZ L N r x) = l ∧ s1 ≠ [] := by
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hrne : r ≠ [] := List.ne_nil_of_mem hxr
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hnf
  have hy : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyr : lY L r x ∈ r := by
    rw [← hy]
    exact nextEl_iter_mem hrn hxr _
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  have hyd : lY L r x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN _ hyr).1
  have hxN : x ∈ N.flatten := List.mem_flatten.2 ⟨r, hrN, hxr⟩
  have hxy : x ≠ lY L r x := by
    intro e
    have := nextEl_iter_inj hrn hxr (k := 0) (k' := lM L r x + 1) (by omega) (by omega)
      (by rw [hy]; exact e)
    omega
  obtain ⟨-, hxF, hFf, hit⟩ := face_iter hg hxd
  have hFy : findFace L (lY L r x) = findFace L x := (hFf _ (hit (lM L r x + 1)).2).2
  have hxFy : x ∈ findFace L (lY L r x) := by rw [hFy]; exact hxF
  have hFyn : (findFace L (lY L r x)).Nodup := (face_iter hg hyd).1
  obtain ⟨-, hzy, l, mm, hrotF, hl, -, hlk, hlz⟩ :=
    z_facts (z := lZ L N r x) hg hyd hxFy hxN hxy rfl
  obtain ⟨X, Y, a, hT⟩ := transformList_eq2 (N := N) (x := x) hnf (nextEl_prevEl' hrn hrne _)
  have hbet : Tame.between (findFace L x) (lY L r x) (lZ L N r x) = l := by
    rw [← hFy]
    exact Tame.between_of_rot hFyn hrotF
  rw [Tame.between_of_rot hFyn hrotF] at hT
  obtain ⟨A, B, hrotR, hGR⟩ := split_form hrn hzr hyr hzy.symm
  rw [Tame.between_of_rot hrn hrotR] at hT
  have hWn := hrotR.nodup hrn
  have hsplit : lZ L N r x :: (A ++ lY L r x :: B) = (lZ L N r x :: (A ++ [lY L r x])) ++ B := by
    simp
  have hPl : (lZ L N r x :: (A ++ [lY L r x])).length = A.length + 2 := by simp
  have hn : r.length = A.length + B.length + 2 := by
    rw [hrotR.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hPn : (lZ L N r x :: (A ++ [lY L r x])).Nodup := by
    rw [hsplit] at hWn
    exact List.Nodup.of_append_left hWn
  have hln : l.Nodup :=
    List.Nodup.of_append_left (List.Nodup.of_cons (hrotF.nodup hFyn))
  have hrn' : ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).Nodup := by
    refine List.Nodup.append hPn hln fun d hd1 hd2 => ?_
    have hdr : d ∈ r := hrotR.mem_iff.2 (by
      rw [hsplit]
      exact List.mem_append_left _ hd1)
    exact hl d hd2 (List.mem_flatten.2 ⟨r, hrN, hdr⟩)
  have hxzA : x ∈ lZ L N r x :: A := by
    have hxW := hrotR.mem_iff.1 hxr
    rw [hsplit] at hxW
    rcases List.mem_append.1 hxW with h | hB
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons_of_mem _ h
      · exact absurd h hxy
    · exfalso
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hB
      have g : ((lZ L N r x :: (A ++ [lY L r x])) ++ B)[(lZ L N r x ::
          (A ++ [lY L r x])).length + j]? = some x := by
        rw [get_app, List.getElem?_eq_getElem hj, hjx]
      rw [← hsplit, hPl] at g
      have e1 : (nextEl r)^[A.length + 2 + j] (lZ L N r x) = x := by
        have := hGR (A.length + 2 + j) (by omega)
        rw [g] at this
        exact (Option.some.inj this).symm
      have e2 : (nextEl r)^[A.length + 1] (lZ L N r x) = lY L r x := by
        have := hGR (A.length + 1) (by omega)
        have g2 : (lZ L N r x :: (A ++ lY L r x :: B))[A.length + 1]? = some (lY L r x) := by
          rw [hsplit, List.getElem?_append_left (by omega)]
          simp
        rw [g2] at this
        exact (Option.some.inj this).symm
      obtain ⟨t, ht⟩ : ∃ t, t = B.length - j := ⟨_, rfl⟩
      have e3 : (nextEl r)^[t] x = lZ L N r x := by
        have := nextEl_iter_len hrn hzr
        rw [show r.length = t + (A.length + 2 + j) by omega, iterate_add_apply, e1] at this
        exact this
      have e4 : (nextEl r)^[A.length + 1 + t] x = lY L r x := by
        rw [iterate_add_apply, e3, e2]
      have := nextEl_iter_inj hrn hxr (k := A.length + 1 + t) (k' := lM L r x + 1) (by omega)
        (by omega) (e4.trans hy.symm)
      exact hz2 t (by omega) (by omega) (e3.symm.trans (hch t (by omega)))
  exact ⟨A, B, l, _, hT, hrotR, hGR, hrn', hxzA, hl, hlk, hlz, hbet, by simp⟩

/-- The statements `AQ1`, `AQ3`, `AQ4`, `AQ5`, `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13` on one step
of the transformation of a marked list whose loop is not final.  Not proved here. -/
def TransformHard (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      (transformList L x (N, r)).1.flatten.Nodup ∧
        (∀ s ∈ (transformList L x (N, r)).1, FLast L s) ∧
        (∀ s ∈ (transformList L x (N, r)).1, LoopList L s) ∧
        (∀ d ∈ (transformList L x (N, r)).1.flatten,
          (hypermapOfList L).node d ⊆ {u | u ∈ (transformList L x (N, r)).1.flatten}) ∧
        SimpleList (quotientList L (transformList L x (N, r)).1) ∧
        FinalList L (findList (transformList L x (N, r)).1 (eList x)) ∧
        (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `transform_assumption_v2_lemma`, from the statements that are left. -/
theorem transform_of_hard (hz : ZInLoop L) (hh : TransformHard L) : TransformAssumption L := by
  rintro N r x ⟨hg, hn, hm⟩
  show MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x
  by_cases hf : FinalList L r
  · rw [transformList_final x hf]
    exact hm
  · obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
    obtain ⟨q1, q3, q4, q5, q8, q11, q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
    obtain ⟨A, B, l, s1, hT, hrot, hG, hrn', hxzA, -, -, -, -, hs1⟩ :=
      step_shape hg hm hf hzr hz2
    obtain ⟨hres, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := id hm
    have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
    obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hf
    rw [hT] at q1 q3 q4 q5 q8 q11 q12 q13 ⊢
    refine ⟨hres, ⟨q1, fun s hs => ?_, q3, q4, q5⟩,
      List.mem_append_left _ (mem_replace_new (by simp) N hrN), ?_, q8, ?_, q11, q12, q13⟩
    · rcases List.mem_append.1 hs with h | h
      · rcases mem_of_replace N h with h | h
        · rw [List.mem_singleton.1 h]
          simp
        · exact hnorm.2.1 s h
      · rw [List.mem_singleton.1 h]
        exact hs1
    · rcases List.mem_cons.1 hxzA with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 h))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))
    · have c := cut_chain hrn hrot hG hrn' hxzA (hch _ (Nat.le_refl _)) hlen 1 (by omega)
      exact c.trans hnext

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard` for good
lists. -/
theorem reduction_V
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_U fun L hg hn => transform_of_hard (h L hg hn).1 (h L hg hn).2

end Kepler.Sample
