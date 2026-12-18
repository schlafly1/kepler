/-
Sample port, stage 37 of `restricted_hypermaps_are_planegraphs_v4`: the last darts of the parts
of the loops of the family after one step of the transformation (`tame/AQ12.hl`, `tame/AQ13.hl`).

A dart of a loop is the last dart of a part of the loop when the next dart of the loop is its
image by the face map.  For such a dart `d` of a loop of the new family that is not final: `d` or
`e_list d` is one of the darts after `x` of the face of `x` up to the last new dart, or
`e_list d` is a dart of a final loop of the family.

* `next_common`, `blk_split`: lists;
* `iter_dart`, `q_split`, `l_get`, `yl_iff`;
* `q_ends`: the darts at the nodes of the new darts;
* `cut_next`: the loop `rtrans L N r x 1` follows the face from `l'y` to `l'z`;
* `flag_ends`: also for the new loop when it is final.
-/
import KeplerSample.CoreCount

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

/-- The next element of an element of a common segment of two lists. -/
theorem next_common {P1 P2 W S1 S2 : List γ} {d t : γ} (hd : d ∈ W)
    (n1 : (P1 ++ (W ++ t :: S1)).Nodup) (n2 : (P2 ++ (W ++ t :: S2)).Nodup) :
    nextEl (P1 ++ (W ++ t :: S1)) d = nextEl (P2 ++ (W ++ t :: S2)) d := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
  cases v with
  | nil =>
    have e1 : P1 ++ ((u ++ [d]) ++ t :: S1) = (P1 ++ u) ++ d :: t :: S1 := by simp
    have e2 : P2 ++ ((u ++ [d]) ++ t :: S2) = (P2 ++ u) ++ d :: t :: S2 := by simp
    rw [e1] at n1 ⊢
    rw [e2] at n2 ⊢
    rw [nextEl_mid n1, nextEl_mid n2]
  | cons c v =>
    have e1 : P1 ++ ((u ++ d :: c :: v) ++ t :: S1) = (P1 ++ u) ++ d :: c :: (v ++ t :: S1) := by
      simp
    have e2 : P2 ++ ((u ++ d :: c :: v) ++ t :: S2) = (P2 ++ u) ++ d :: c :: (v ++ t :: S2) := by
      simp
    rw [e1] at n1 ⊢
    rw [e2] at n2 ⊢
    rw [nextEl_mid n1, nextEl_mid n2]

/-- Two consecutive entries of the list `[g (c - 1), ..., g 1]`. -/
theorem blk_split (g : ℕ → γ) : ∀ c i, 2 ≤ i → i < c →
    ∃ u v, ((Tame.upt 1 c).map g).reverse = u ++ g i :: g (i - 1) :: v := by
  intro c
  induction c with
  | zero =>
    intro i _ h
    omega
  | succ c ih =>
    intro i h2 hi
    have e : Tame.upt 1 (c + 1) = Tame.upt 1 c ++ [c] := by
      unfold Tame.upt
      rw [show c + 1 - 1 = (c - 1) + 1 by omega, List.range'_1_concat,
        show 1 + (c - 1) = c by omega]
    rw [e, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append]
    by_cases hic : i = c
    · subst hic
      obtain ⟨t, ht⟩ := (blk_shape g h2).1
      exact ⟨[], t, by rw [ht]; rfl⟩
    · obtain ⟨u, v, h⟩ := ih i h2 (by omega)
      exact ⟨g c :: u, v, by rw [h]; rfl⟩

end generic

section
variable {L : List (List ℕ)}

theorem iter_dart (hg : GoodList L) {y : ℕ × ℕ} (hyd : y ∈ dartsOfList L) (j : ℕ) :
    (fList L)^[j] y ∈ dartsOfList L := by
  induction j with
  | zero => exact hyd
  | succ j ih =>
    rw [iterate_succ_apply']
    exact fList_mem hg ih

/-- Two consecutive darts of the block of a new dart. -/
theorem q_split : ∀ (l : List (ℕ × ℕ)) (d0 : ℕ × ℕ), d0 ∈ l → ∀ i, 2 ≤ i →
    i < L.flatten.count d0.1 →
    ∃ u v, QL L l = u ++ (nList L)^[i] d0 :: (nList L)^[i - 1] d0 :: v := by
  intro l
  induction l with
  | nil =>
    intro d0 h
    cases h
  | cons a t ih =>
    intro d0 hd i h2 hi
    rw [QL_cons]
    rcases List.mem_cons.1 hd with h | h
    · rw [← h]
      obtain ⟨u, v, e⟩ := blk_split (fun i => (nList L)^[i] d0) _ i h2 hi
      refine ⟨QL L t ++ u, v, ?_⟩
      show QL L t ++ ((Tame.upt 1 (L.flatten.count d0.1)).map
        fun i => (nList L)^[i] d0).reverse = _
      rw [e]
      simp
    · obtain ⟨u, v, e⟩ := ih d0 h i h2 hi
      exact ⟨u, v ++ (ndL L a).reverse, by rw [e]; simp⟩

theorem l_get {y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y)) (k : ℕ) (h : k < l.length) :
    l[k] = (fList L)^[k + 1] y :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem h]; exact hlk k h)

theorem yl_iff {y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y)) (d : ℕ × ℕ) :
    d ∈ y :: l ↔ ∃ j, j ≤ l.length ∧ d = (fList L)^[j] y := by
  constructor
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
      exact ⟨k + 1, hk, e.symm.trans (l_get hlk k hk)⟩
  · rintro ⟨j, hj, rfl⟩
    cases j with
    | zero => exact List.mem_cons.2 (Or.inl rfl)
    | succ k =>
      rw [← l_get hlk k hj]
      exact List.mem_cons_of_mem _ (List.getElem_mem _)

/-- A dart at the node of a new dart, other than the new dart: if the next dart of the new loop
is its image by the face map, then its reverse is `l'y` or a new dart. -/
theorem q_ends (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    {y : ℕ × ℕ} (hyd : y ∈ dartsOfList L) {l : List (ℕ × ℕ)}
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y)) {T : List (ℕ × ℕ)}
    (hsn : (QL L l ++ T).Nodup) {d : ℕ × ℕ} (hd : d ∈ QL L l)
    (hnx : nextEl (QL L l ++ T) d = fList L d) :
    ∃ j, j ≤ l.length ∧ eList d = (fList L)^[j] y := by
  obtain ⟨d0, hd0, hdn⟩ := q_mem' hd
  obtain ⟨i, hi, hdi⟩ := List.mem_map.1 hdn
  have hdi' : d = (nList L)^[i] d0 := hdi.symm
  subst hdi'
  obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem hd0
  have hk0 : d0 = (fList L)^[k + 1] y := hkd.symm.trans (l_get hlk k hk)
  have hdd : d0 ∈ dartsOfList L := by
    rw [hk0]
    exact iter_dart hg hyd _
  have hib : 1 ≤ i ∧ i < L.flatten.count d0.1 := by
    have := List.mem_range'_1.1 hi
    omega
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · have hi1 : i = 1 := by omega
    subst hi1
    refine ⟨k, by omega, ?_⟩
    show eList (nList L d0) = _
    rw [hk0, iterate_succ_apply', nList_fList hg (iter_dart hg hyd k), eList_eList]
  · exfalso
    obtain ⟨u, v, e⟩ := q_split l d0 hd0 i h2 hib.2
    have e' : QL L l ++ T =
        u ++ (nList L)^[i] d0 :: (nList L)^[i - 1] d0 :: (v ++ T) := by
      rw [e]
      simp
    rw [e'] at hsn hnx
    rw [nextEl_mid hsn] at hnx
    have hb := (nList_iter hg hdd (i - 1)).1
    have ha := (nList_iter hg hdd i).1
    have h1 := fe_nList hg hb
    have h3 : nList L ((nList L)^[i - 1] d0) = (nList L)^[i] d0 := by
      have := (iterate_succ_apply' (nList L) (i - 1) d0).symm
      rwa [show (i - 1).succ = i by omega] at this
    rw [h3] at h1
    exact eList_ne hg hend ha (fList_inj hg (eList_mem hg ha) ha (h1.trans hnx))

/-- The loop `rtrans L N r x 1` follows the face from `l'y` to `l'z`. -/
theorem cut_next {y z : ℕ × ℕ} {A l : List (ℕ × ℕ)}
    (hrn' : ([z] ++ (A ++ [y]) ++ l).Nodup)
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y))
    (hlz : (fList L)^[l.length + 1] y = z) :
    ∀ j ≤ l.length, nextEl ([z] ++ (A ++ [y]) ++ l) ((fList L)^[j] y) =
      fList L ((fList L)^[j] y) := by
  have hPl : ([z] ++ (A ++ [y])).length = A.length + 2 := by simp
  have hRl : ([z] ++ (A ++ [y]) ++ l).length = A.length + 2 + l.length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hRi : ∀ j ≤ l.length,
      ([z] ++ (A ++ [y]) ++ l)[A.length + 1 + j]? = some ((fList L)^[j] y) := by
    intro j hj
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by rw [hPl]; omega)]
      show (z :: (A ++ [y]))[A.length + 1]? = some y
      simp
    | succ j =>
      have := get_app ([z] ++ (A ++ [y])) l j
      rw [hPl] at this
      rw [show A.length + 1 + (j + 1) = A.length + 2 + j by omega, this, hlk j (by omega)]
  intro j hj
  by_cases hjl : j < l.length
  · have h := next_in_list hrn' (hRi j hj) (hRi (j + 1) hjl)
    exact h.trans (iterate_succ_apply' _ _ _)
  · have hj' : j = l.length := by omega
    subst hj'
    have hne : [z] ++ (A ++ [y]) ++ l ≠ [] := by simp
    have e : ([z] ++ (A ++ [y]) ++ l).getLastD default = (fList L)^[l.length] y := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hRl,
        show A.length + 2 + l.length - 1 = A.length + 1 + l.length by omega,
        hRi _ (Nat.le_refl _)]
      rfl
    have h := nextEl_last hrn' hne default
    rw [e] at h
    exact h.trans (hlz.symm.trans (iterate_succ_apply' _ _ _))

/-- The last darts of the parts of the loops of the family after one step of the
transformation. -/
theorem flag_ends (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    ∃ l : List (ℕ × ℕ),
      x ∈ (transformList L x (N, r)).2 ∧
      (∀ k ≤ lM L r x + 2 + l.length,
        (nextEl (transformList L x (N, r)).2)^[k] x = (fList L)^[k] x) ∧
      (∀ s ∈ (transformList L x (N, r)).1, ¬ FinalList L s ∨ s = newLoop L N r x → ∀ d ∈ s,
        nextEl s d = fList L d →
        (∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ d = (fList L)^[i] x) ∨
        (∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ eList d = (fList L)^[i] x) ∨
        eList d ∈ finalDartList L N) ∧
      ∀ d ∈ (transformList L x (N, r)).2, d ∉ newLoop L N r x := by
  have hnorm' := normal_new hg hn hm hnf hzr hz2
  obtain ⟨A, M, l, s1, hT, hrot, hrn', hxzA, -, hlk, hlz, hs1, -, hpz, -, -⟩ :=
    new_loop_form hg hn hm hnf hzr hz2
  obtain ⟨hres, hnorm, hrN, hxr, -, hnext, -, -, hsf⟩ := hm
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hres.2.2.2.2.2.2.1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hloop := hnorm.2.2.2.1 r hrN
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hnf
  have hyx : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyd : lY L r x ∈ dartsOfList L := (hloop _ (hrot.mem_iff.2 (by simp))).1
  -- the condition on the family
  have hold : ∀ r' ∈ N, ¬ FinalList L r' → ∀ d ∈ r', nextEl r' d = fList L d →
      d ∈ sList L r x ∨ eList d ∈ sList L r x ∨ eList d ∈ finalDartList L N := by
    intro r' hr' hnf' d hd hnx
    by_cases hS : d ∈ sList L r x
    · exact Or.inl hS
    · have hdd := (hnorm.2.2.2.1 r' hr' d hd).1
      have hrn2 := (List.nodup_flatten.1 hnorm.1).1 r' hr'
      have hne : nextEl r' d ≠ (fList L ∘ eList) d := by
        rw [hnx]
        intro e
        exact eList_ne hg hend hdd (fList_inj hg hdd (eList_mem hg hdd) e).symm
      obtain ⟨p, hp, hpl⟩ := lasts_part (mem_lasts_of_next hrn2 hd hne)
      exact Or.inr (List.mem_append.1 ((hsf hnf).2 r' p d hpl hp hr' hnf' hS))
  have hS : ∀ d ∈ sList L r x,
      ∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ d = (fList L)^[i] x := by
    intro d hd
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hd
    have := List.mem_range'_1.1 hi
    exact ⟨i, by omega, by omega, e.symm⟩
  have hYL : ∀ j ≤ l.length, ∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧
      (fList L)^[j] (lY L r x) = (fList L)^[i] x := fun j hj =>
    ⟨j + (lM L r x + 1), by omega, by omega, (iterate_add_apply _ _ _ _).symm⟩
  have fromOld : ∀ r' ∈ N, ¬ FinalList L r' → ∀ d ∈ r', nextEl r' d = fList L d →
      (∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ d = (fList L)^[i] x) ∨
      (∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ eList d = (fList L)^[i] x) ∨
      eList d ∈ finalDartList L N := by
    intro r' hr' hnf' d hd hnx
    rcases hold r' hr' hnf' d hd hnx with h | h | h
    · exact Or.inl (hS d h)
    · exact Or.inr (Or.inl (hS _ h))
    · exact Or.inr (Or.inr h)
  have hyl := yl_iff hlk
  have eR : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l =
      (lZ L N r x :: A) ++ (lY L r x :: l) := by simp
  have hs1q : s1 = QL L l ++ (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) := hs1
  have key := cut_next hrn' hlk hlz
  have hnew : newLoop L N r x = s1 := by
    unfold newLoop
    rw [hT]
    exact List.getLastD_concat
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    show x ∈ [lZ L N r x] ++ (A ++ [lY L r x]) ++ l
    rw [eR]
    exact List.mem_append_left _ hxzA
  · rw [hT]
    show ∀ k ≤ lM L r x + 2 + l.length,
      (nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[k] x = (fList L)^[k] x
    have hG : ∀ k < r.length, (lZ L N r x :: (A ++ lY L r x ::
        (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)]))))[k]? =
        some ((nextEl r)^[k] (lZ L N r x)) := fun k hk =>
      iter_prefix hrn (Q := []) (by rw [List.append_nil]; exact hrot) rfl k
        (by rw [← hrot.length_eq]; exact hk)
    have c1 := cut_chain hrn hrot hG hrn' hxzA hyx hlen
    have c2 : ∀ j ≤ l.length + 1,
        (nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[lM L r x + 1 + j] x =
          (fList L)^[j] (lY L r x) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact (c1 _ (Nat.le_refl _)).trans hyx
      | succ j ih =>
        intro hj
        have e0 : (nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[lM L r x + 1 + (j + 1)] x =
            nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l)
              ((nextEl ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l))^[lM L r x + 1 + j] x) :=
          iterate_succ_apply' _ _ _
        rw [e0, ih (by omega), key j (by omega)]
        exact (iterate_succ_apply' _ _ _).symm
    intro k hk
    by_cases hk1 : k ≤ lM L r x + 1
    · exact (c1 k hk1).trans (hch k hk1)
    · have h := c2 (k - (lM L r x + 1)) (by omega)
      rw [show lM L r x + 1 + (k - (lM L r x + 1)) = k by omega] at h
      have e := (iterate_add_apply (fList L) (k - (lM L r x + 1)) (lM L r x + 1) x).symm
      rw [show k - (lM L r x + 1) + (lM L r x + 1) = k by omega] at e
      exact h.trans e
  · intro s hs hcond d hd hnx
    have hsn : s.Nodup := (loop_facts hnorm' hs).2.1
    have brS1 : s = s1 →
        ((∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ d = (fList L)^[i] x) ∨
        (∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ eList d = (fList L)^[i] x) ∨
        eList d ∈ finalDartList L N) := by
      intro h
      have es : s = QL L l ++ (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) :=
        h.trans hs1q
      rw [es] at hd hnx hsn
      rcases List.mem_append.1 hd with h1 | h1
      · obtain ⟨j, hj, e⟩ := q_ends hg hend hyd hlk hsn h1 hnx
        obtain ⟨i, hi1, hi2, e5⟩ := hYL j hj
        exact Or.inr (Or.inl ⟨i, hi1, hi2, e.trans e5⟩)
      · have h1' : d ∈ (nextEl r (lY L r x) :: M) ++ [prevEl r (lZ L N r x)] := h1
        rcases List.mem_append.1 h1' with h2 | h2
        · have n2 : ((lZ L N r x :: (A ++ [lY L r x])) ++
              ((nextEl r (lY L r x) :: M) ++ prevEl r (lZ L N r x) :: [])).Nodup := by
            have := hrot.nodup hrn
            simpa using this
          have e1 := next_common (P1 := QL L l) (S1 := []) h2 hsn n2
          have eW : (lZ L N r x :: (A ++ [lY L r x])) ++
              ((nextEl r (lY L r x) :: M) ++ [prevEl r (lZ L N r x)]) =
              lZ L N r x :: (A ++ lY L r x ::
                (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)]))) := by simp
          rw [eW] at e1
          have hdr : d ∈ r := hrot.mem_iff.2 (by
            rw [← eW]
            exact List.mem_append_right _ (List.mem_append_left _ h2))
          exact fromOld r hrN hnf d hdr
            (((nextEl_rot hrn hrot hdr).symm.trans e1.symm).trans hnx)
        · have hdz : d = prevEl r (lZ L N r x) := List.mem_singleton.1 h2
          have hzd : prevEl r (lZ L N r x) ∈ dartsOfList L := (hloop _ (prevEl_mem hrn hzr)).1
          have e3 : fList L (eList (prevEl r (lZ L N r x))) =
              fList L ((fList L)^[l.length] (lY L r x)) :=
            (hpz.symm.trans hlz.symm).trans (iterate_succ_apply' _ _ _)
          have e4 := fList_inj hg (eList_mem hg hzd) (iter_dart hg hyd _) e3
          obtain ⟨i, hi1, hi2, e5⟩ := hYL l.length (Nat.le_refl _)
          exact Or.inr (Or.inl ⟨i, hi1, hi2, by rw [hdz]; exact e4.trans e5⟩)
    rcases hcond with hnfs | hnl
    · rw [hT] at hs
      rcases List.mem_append.1 hs with h | h
      · rcases mem_of_replace N h with h | h
        · have es : s = (lZ L N r x :: A) ++ (lY L r x :: l) := (List.mem_singleton.1 h).trans eR
          rw [es] at hd hnx hsn
          rcases List.mem_append.1 hd with h1 | h1
          · have e1 := next_common (P1 := []) (P2 := []) (S1 := l)
              (S2 := nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) h1 hsn (hrot.nodup hrn)
            have hdr : d ∈ r := hrot.mem_iff.2 (List.mem_append_left _ h1)
            exact fromOld r hrN hnf d hdr
              (((nextEl_rot hrn hrot hdr).symm.trans e1.symm).trans hnx)
          · obtain ⟨j, hj, rfl⟩ := (hyl d).1 h1
            exact Or.inl (hYL j hj)
        · exact fromOld s h hnfs d hd hnx
      · exact brS1 (List.mem_singleton.1 h)
    · exact brS1 (hnl.trans hnew)
  · intro d hd hds
    rw [hnew] at hds
    have hfn : (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++
        [s1]).flatten.Nodup := by
      have h := hnorm'.1
      rw [hT] at h
      exact h
    have hd' : d ∈ [lZ L N r x] ++ (A ++ [lY L r x]) ++ l := by
      rw [hT] at hd
      exact hd
    rw [List.flatten_append, List.nodup_append] at hfn
    exact hfn.2.2 d (List.mem_flatten.2 ⟨_, mem_replace_new (by simp) N hrN, hd'⟩) d
      (by simpa using hds) rfl

end

end Kepler.Sample
