/-
Sample port, stage 23 of `restricted_hypermaps_are_planegraphs_v4`: the loops of the
transformation follow the face of `x` between the cuts (for `assumption_setK10`,
`tame/reduction4.hl`, `tame/reduction5.hl`).

With `ytrans i = f^[yE i] x` and `ztrans i = f^[zE i] x`, the loop after `i` steps and the loop
`r` that the transformation starts with both follow the face of `x` from `ztrans (i - 1)` to
`ytrans i`, and from the last `ztrans` back to `x`.

* `nextEl_prefix`, `between_iter`: lists;
* `yE`, `zE`, `step_form`: one step of the transformation, by exponents;
* `zE_le_yE`, `yE_mono`, `zE_mono`;
* `down_all`: a dart of the face of `x` after the cuts made so far is a dart of the earlier
  loops, with the same next dart;
* `seg_first`, `seg_mid`, `seg_last`, `seg_final`: the stretches of the face of `x` that a loop
  follows;
* `core_idx`: what a stretch gives for the core of the loop;
* `core_prev`: the vertex of the core before the vertex after `x`;
* `core_len`: the vertices of the cut darts are in the core of each loop;
* `k_idx_first`, `k_idx_mid`, `k_idx_last`, `k_last_between`, `k_mid`: conclusions of
  `assumption_setK10`.
-/
import KeplerSample.FaceOrder

namespace Kepler.Sample
open Set Function

section lists
variable {γ : Type}

theorem nextEl_prefix {P B l : List γ} {y d : γ} (h1 : (P ++ y :: B).Nodup)
    (h2 : (P ++ y :: l).Nodup) (hd : d ∈ P) :
    nextEl (P ++ y :: l) d = nextEl (P ++ y :: B) d := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem hd
  cases w with
  | nil =>
    have e : ∀ Q : List γ, (u ++ [d]) ++ y :: Q = u ++ d :: y :: Q := fun Q => by simp
    rw [e] at h1 h2 ⊢
    rw [e, nextEl_mid h1, nextEl_mid h2]
  | cons c w =>
    have e : ∀ Q : List γ, (u ++ d :: c :: w) ++ y :: Q = u ++ d :: c :: (w ++ y :: Q) :=
      fun Q => by simp
    rw [e] at h1 h2 ⊢
    rw [e, nextEl_mid h1, nextEl_mid h2]

/-- The elements between `a` and the `m`-th element after `a`. -/
theorem between_iter [DecidableEq γ] {s : List γ} (hs : s.Nodup) {a : γ} (ha : a ∈ s) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < s.length) :
    Tame.between s a ((nextEl s)^[m] a) =
      (List.range (m - 1)).map fun j => (nextEl s)^[j + 1] a := by
  have hb : (nextEl s)^[m] a ∈ s := nextEl_iter_mem hs ha m
  have hne : (nextEl s)^[m] a ≠ a := by
    intro e
    have := nextEl_iter_inj hs ha (k := m) (k' := 0) hm (by omega) e
    omega
  obtain ⟨l, t, hrot, hG⟩ := split_form hs ha hb hne
  rw [Tame.between_of_rot hs hrot]
  have hn : s.length = l.length + t.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hl : l.length + 1 = m := by
    have h2 := hG (l.length + 1) (by omega)
    have h3 : (a :: (l ++ (nextEl s)^[m] a :: t))[l.length + 1]? = some ((nextEl s)^[m] a) := by
      simp
    rw [h3] at h2
    exact (nextEl_iter_inj hs ha hm (by omega) (Option.some.inj h2)).symm
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l.length
  · have h2 := hG (j + 1) (by omega)
    have h3 : (a :: (l ++ (nextEl s)^[m] a :: t))[j + 1]? = l[j]? := by
      rw [List.getElem?_cons_succ, List.getElem?_append_left hj]
    rw [h3] at h2
    rw [h2, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
    rw [List.length_map, List.length_range]
    omega

end lists

/-- The exponent of `ytrans i`. -/
noncomputable def yE (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) (i : ℕ) : ℕ :=
  lM L (rtrans L N r x i) x + 1

/-- The exponent of `ztrans i`. -/
noncomputable def zE (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) (i : ℕ) : ℕ :=
  (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length + 1 +
    yE L N r x i

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

theorem ytrans_exp (i : ℕ) : ytrans L N r x i = (fList L)^[yE L N r x i] x := rfl

/-- Two exponents of the same dart of the face of `x`. -/
theorem exp_inj (hg : GoodList L) (hxd : x ∈ dartsOfList L) {e e' : ℕ} (h : e ≤ e')
    (hlt : e' - e < (findFace L x).length) (heq : (fList L)^[e] x = (fList L)^[e'] x) :
    e = e' := by
  obtain ⟨hFn, -, -, hit⟩ := face_iter hg hxd
  have h1 := face_idx hg hxd h hlt
  rw [← heq, indexf_self hFn (hit e).2] at h1
  omega

theorem not_final_of_lt {i : ℕ} (hi : i < transformCount L N r x) :
    ¬ FinalList L (rtrans L N r x i) := by
  intro hfin
  have : transformCount L N r x ≤ i := Nat.sInf_le hfin
  omega

/-- A loop that is not final follows the face of `x` up to `l'y`. -/
theorem chain_seg {R : List (ℕ × ℕ)} (hrn : R.Nodup) (hx : x ∈ R)
    (hnext : nextEl R x = fList L x) (hnf : ¬ FinalList L R) {e : ℕ}
    (he : e ≤ lM L R x + 1) :
    (fList L)^[e] x ∈ R ∧
      (e < lM L R x + 1 → nextEl R ((fList L)^[e] x) = (fList L)^[e + 1] x) := by
  obtain ⟨hch, -, -⟩ := lM_facts hrn hx hnext hnf
  refine ⟨?_, fun h => ?_⟩
  · rw [← hch e he]
    exact nextEl_iter_mem hrn hx _
  · rw [← hch e he, ← hch (e + 1) (by omega)]
    exact (iterate_succ_apply' _ _ _).symm

/-- One step of the transformation, by exponents. -/
theorem step_form (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i : ℕ} (hi : i < transformCount L N r x) :
    ztrans L N r x i = (fList L)^[zE L N r x i] x ∧
      yE L N r x i < (findFace L x).length ∧ zE L N r x i ≤ (findFace L x).length ∧
      ztrans L N r x i ∈ rtrans L N r x i ∧
      (∀ k ≤ zE L N r x i, (nextEl (rtrans L N r x (i + 1)))^[k] x = (fList L)^[k] x) ∧
      (∀ d ∈ rtrans L N r x (i + 1), d ∈ rtrans L N r x i ∨
        ∃ e, yE L N r x i < e ∧ e < zE L N r x i ∧ d = (fList L)^[e] x) ∧
      ∀ d ∈ rtrans L N r x (i + 1), d ≠ ytrans L N r x i →
        (∀ e, yE L N r x i < e → e < zE L N r x i → d ≠ (fList L)^[e] x) →
        d ∈ rtrans L N r x i ∧
          nextEl (rtrans L N r x (i + 1)) d = nextEl (rtrans L N r x i) d := by
  have hmi := AQIUNPP3 ta hg hn hm i
  have hnfi := not_final_of_lt hi
  obtain ⟨hmi', e2⟩ := marked_step ta hg hn hm i
  obtain ⟨A, B, l, s1, hT, hrot, -, hrn', -, hlN, hlk, hlz, hbet⟩ :=
    trans_form_full hg hmi hnfi hmi'
  obtain ⟨-, -, q, key, hzq, hnew, -⟩ := trans_chain2 hg hmi hnfi hmi'
  obtain ⟨_, -, -, -, han0, -⟩ := chain_exp ta hg hn hm hi
  have han : yE L N r x i < (findFace L x).length := han0
  obtain ⟨-, hnormi, hrNi, hxri, -, -, -⟩ := hmi
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  have hxd : x ∈ dartsOfList L := (hnormi.2.2.2.1 _ hrNi x hxri).1
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  have hxn : (fList L)^[(findFace L x).length] x = x := by
    rw [(hit _).1]
    exact nextEl_iter_len hFn hxF
  have hzE : zE L N r x i = l.length + 1 + yE L N r x i := by
    unfold zE
    rw [← hbet]
    rfl
  have hzr : ztrans L N r x i ∈ rtrans L N r x i := hrot.mem_iff.2 List.mem_cons_self
  have hflat : ∀ d ∈ rtrans L N r x i, d ∈ (ntrans L N r x i).flatten := fun d hd =>
    List.mem_flatten.2 ⟨_, hrNi, hd⟩
  have hlexp : ∀ j < l.length, l[j]? = some ((fList L)^[yE L N r x i + 1 + j] x) := by
    intro j hj
    have e : (fList L)^[yE L N r x i + 1 + j] x =
        (fList L)^[j + 1] (lY L (rtrans L N r x i) x) := by
      rw [show yE L N r x i + 1 + j = j + 1 + yE L N r x i by omega]
      exact iterate_add_apply _ _ _ _
    rw [hlk j hj, e]
  have hz : ztrans L N r x i = (fList L)^[zE L N r x i] x := by
    rw [hzE, iterate_add_apply]
    exact hlz.symm
  have hql : q = l.length := by
    rcases Nat.lt_trichotomy q l.length with h | h | h
    · exfalso
      have h1 := hlexp q h
      have h2 : (fList L)^[yE L N r x i + 1 + q] x = ztrans L N r x i := hzq.symm
      rw [h2] at h1
      exact hlN _ (List.mem_of_getElem? h1) (hflat _ hzr)
    · exact h
    · exfalso
      have h1 := hnew l.length h
      have h2 : (fList L)^[lM L (rtrans L N r x i) x + 2 + l.length] x = ztrans L N r x i := by
        rw [hz, hzE, show lM L (rtrans L N r x i) x + 2 + l.length =
          l.length + 1 + yE L N r x i by unfold yE; omega]
      rw [h2] at h1
      exact h1 (hflat _ hzr)
  have hzn : zE L N r x i ≤ (findFace L x).length := by
    by_contra hc
    have hj : (findFace L x).length - yE L N r x i - 1 < l.length := by omega
    have h1 := hlexp _ hj
    rw [show yE L N r x i + 1 + ((findFace L x).length - yE L N r x i - 1) =
      (findFace L x).length by omega, hxn] at h1
    exact hlN _ (List.mem_of_getElem? h1) (hflat _ hxri)
  have eR : rtrans L N r x (i + 1) = (ztrans L N r x i :: A) ++ ytrans L N r x i :: l := by
    rw [e2, hT]
    show _ = (lZ L (ntrans L N r x i) (rtrans L N r x i) x :: A) ++
      lY L (rtrans L N r x i) x :: l
    simp
  have hrn2 : ((ztrans L N r x i :: A) ++ ytrans L N r x i :: l).Nodup := by
    rw [← eR, e2, hT]
    exact hrn'
  have hrot2 : Tame.Rot (rtrans L N r x i) ((ztrans L N r x i :: A) ++ ytrans L N r x i :: B) :=
    hrot
  have hlmem : ∀ d ∈ l, ∃ e, yE L N r x i < e ∧ e < zE L N r x i ∧ d = (fList L)^[e] x := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    refine ⟨yE L N r x i + 1 + j, by omega, by omega, ?_⟩
    have := hlexp j hj
    rw [List.getElem?_eq_getElem hj] at this
    exact Option.some.inj this
  have hold : ∀ d ∈ (ztrans L N r x i :: A) ++ [ytrans L N r x i], d ∈ rtrans L N r x i := by
    intro d hd
    refine hrot2.mem_iff.2 ?_
    rcases List.mem_append.1 hd with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]
      exact List.mem_append_right _ List.mem_cons_self
  have hsplit : ∀ d ∈ rtrans L N r x (i + 1),
      d ∈ ztrans L N r x i :: A ∨ d = ytrans L N r x i ∨ d ∈ l := by
    intro d hd
    rw [eR] at hd
    rcases List.mem_append.1 hd with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons.1 h)
  refine ⟨hz, han, hzn, hzr, ?_, ?_, ?_⟩
  · intro k hk
    rw [e2]
    refine key k ?_
    rw [hql]
    unfold yE at hzE
    omega
  · intro d hd
    rcases hsplit d hd with h | h | h
    · exact Or.inl (hold d (List.mem_append_left _ h))
    · exact Or.inl (hold d (List.mem_append_right _ (List.mem_singleton.2 h)))
    · exact Or.inr (hlmem d h)
  · intro d hd hdy hde
    rcases hsplit d hd with h | h | h
    · refine ⟨hold d (List.mem_append_left _ h), ?_⟩
      rw [eR, nextEl_prefix (hrot2.nodup hrn) hrn2 h]
      exact nextEl_rot hrn hrot2 (hold d (List.mem_append_left _ h))
    · exact absurd h hdy
    · obtain ⟨e, h1, h2, h3⟩ := hlmem d h
      exact absurd h3 (hde e h1 h2)

theorem yE_lt_zE (i : ℕ) : yE L N r x i < zE L N r x i := by
  unfold zE
  omega

theorem yE_pos (i : ℕ) : 1 ≤ yE L N r x i := by
  unfold yE
  omega

theorem zE_le_yE (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i : ℕ} (hi : i + 1 < transformCount L N r x) :
    zE L N r x i ≤ yE L N r x (i + 1) := by
  obtain ⟨-, -, -, -, hchain, -⟩ := step_form ta hg hn hm (i := i) (by omega)
  exact (lM_mono ta hg hn hm (i + 1) hi).2 _ hchain

theorem zE_mono (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {j : ℕ} : ∀ i, j ≤ i → i < transformCount L N r x →
    zE L N r x j ≤ zE L N r x i ∧ yE L N r x j ≤ yE L N r x i := by
  intro i
  induction i with
  | zero =>
    intro hj _
    rw [Nat.le_zero.1 hj]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ i ih =>
    intro hj hi
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have h1 := ih (by omega) (by omega)
      have h2 := zE_le_yE ta hg hn hm hi
      have h3 := yE_lt_zE (L := L) (N := N) (r := r) (x := x) (i + 1)
      have h4 := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i
      omega

/-- A dart of the face of `x` after the cuts of the steps `i, ..., i' - 1` that is in the loop
after `i'` steps is in the loop after `i` steps, with the same next dart. -/
theorem down_all (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i e : ℕ} (he : e ≤ (findFace L x).length) :
    ∀ i', i ≤ i' → i' ≤ transformCount L N r x → (∀ j, i ≤ j → j < i' → zE L N r x j ≤ e) →
      (fList L)^[e] x ∈ rtrans L N r x i' →
      (fList L)^[e] x ∈ rtrans L N r x i ∧
        nextEl (rtrans L N r x i') ((fList L)^[e] x) =
          nextEl (rtrans L N r x i) ((fList L)^[e] x) := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  intro i'
  induction i' with
  | zero =>
    intro hi _ _ hmem
    rw [Nat.le_zero.1 hi]
    exact ⟨hmem, rfl⟩
  | succ i' ih =>
    intro hi htc hz hmem
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [h]
      exact ⟨hmem, rfl⟩
    · obtain ⟨-, hyn, -, -, -, -, hF2⟩ := step_form ta hg hn hm (i := i') (by omega)
      have hze := hz i' (by omega) (by omega)
      have hyz := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i'
      have hyp := yE_pos (L := L) (N := N) (r := r) (x := x) i'
      obtain ⟨h1, h2⟩ := hF2 _ hmem
        (fun heq => by
          rw [ytrans_exp] at heq
          have := exp_inj hg hxd (by omega) (by omega) heq.symm
          omega)
        (fun e' h3 h4 heq => by
          have := exp_inj hg hxd (by omega) (by omega) heq.symm
          omega)
      obtain ⟨h5, h6⟩ := ih (by omega) (by omega) (fun j hj hj' => hz j hj (by omega)) h1
      exact ⟨h5, h2.trans h6⟩

/-- The loop `r` follows the face of `x` from `ztrans i` to `ytrans (i + 1)`. -/
theorem seg_mid (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i e : ℕ} (hi : i + 1 < transformCount L N r x)
    (h1 : zE L N r x i ≤ e) (h2 : e ≤ yE L N r x (i + 1)) :
    (fList L)^[e] x ∈ r ∧
      (e < yE L N r x (i + 1) → nextEl r ((fList L)^[e] x) = (fList L)^[e + 1] x) := by
  obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := AQIUNPP3 ta hg hn hm (i + 1)
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  obtain ⟨h3, h4⟩ := chain_seg hrn hxri hnexti (not_final_of_lt hi) h2
  obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm hi
  obtain ⟨h5, h6⟩ := down_all ta hg hn hm (i := 0) (e := e) (by omega) (i + 1) (by omega)
    (by omega) (fun j _ hj => by
      have := (zE_mono ta hg hn hm (j := j) i (by omega) (by omega)).1
      omega) h3
  exact ⟨h5, fun h => h6.symm.trans (h4 h)⟩

/-- The final loop is the face of `x`. -/
theorem seg_final (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) (e : ℕ) :
    (fList L)^[e] x ∈ rtrans L N r x (transformCount L N r x) ∧
      nextEl (rtrans L N r x (transformCount L N r x)) ((fList L)^[e] x) =
        (fList L)^[e + 1] x := by
  have hfin := final_list_transform_count ta hg hn hm
  obtain ⟨-, hnormi, hrNi, hxri, -, -, -⟩ := AQIUNPP3 ta hg hn hm (transformCount L N r x)
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  have hmem : ∀ e, (fList L)^[e] x ∈ rtrans L N r x (transformCount L N r x) := by
    intro e
    induction e with
    | zero => exact hxri
    | succ e ih =>
      rw [iterate_succ_apply', hfin _ ih]
      exact nextEl_mem hrn ih
  exact ⟨hmem e, ((hfin _ (hmem e)).symm.trans (iterate_succ_apply' _ _ _).symm)⟩

/-- The loop `r` follows the face of `x` from the last `ztrans` to `x`. -/
theorem seg_last (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {e : ℕ} (htc : 0 < transformCount L N r x)
    (h1 : zE L N r x (transformCount L N r x - 1) ≤ e) (h2 : e ≤ (findFace L x).length) :
    (fList L)^[e] x ∈ r ∧ nextEl r ((fList L)^[e] x) = (fList L)^[e + 1] x := by
  obtain ⟨h3, h4⟩ := seg_final ta hg hn hm e
  obtain ⟨h5, h6⟩ := down_all ta hg hn hm (i := 0) (e := e) h2 (transformCount L N r x)
    (by omega) (Nat.le_refl _) (fun j _ hj => by
      have := (zE_mono ta hg hn hm (j := j) (transformCount L N r x - 1) (by omega)
        (by omega)).1
      omega) h3
  exact ⟨h5, h6.symm.trans h4⟩

/-- The darts `ytrans i'` and `ztrans i'` are darts of the loop after `i` steps. -/
theorem yz_mem_rtrans (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i i' : ℕ} (hi : i < transformCount L N r x)
    (hi' : i' < transformCount L N r x) :
    ytrans L N r x i' ∈ rtrans L N r x i ∧ ztrans L N r x i' ∈ rtrans L N r x i := by
  obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := AQIUNPP3 ta hg hn hm i
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  obtain ⟨hz, hyn, hzn, hzr, -⟩ := step_form ta hg hn hm hi'
  rcases Nat.lt_or_ge i' i with h | h
  · have h1 := (zE_mono ta hg hn hm (j := i' + 1) i (by omega) hi).2
    have h2 := zE_le_yE ta hg hn hm (i := i') (by omega)
    have h3 := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i'
    constructor
    · rw [ytrans_exp]
      exact (chain_seg hrn hxri hnexti (not_final_of_lt hi) (e := yE L N r x i')
        (by unfold yE at *; omega)).1
    · rw [hz]
      exact (chain_seg hrn hxri hnexti (not_final_of_lt hi) (e := zE L N r x i')
        (by unfold yE at *; omega)).1
  · obtain ⟨-, hnormi', hrNi', hxri', -, hnexti', -⟩ := AQIUNPP3 ta hg hn hm i'
    have hrn' := (List.nodup_flatten.1 hnormi'.1).1 _ hrNi'
    have hy' := (chain_seg hrn' hxri' hnexti' (not_final_of_lt hi')
      (e := yE L N r x i') (Nat.le_refl _)).1
    have h3 := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i'
    constructor
    · rw [ytrans_exp]
      exact (down_all ta hg hn hm (i := i) (e := yE L N r x i') (by omega) i' h (by omega)
        (fun j hj hj' => by
          have h1 := (zE_mono ta hg hn hm (j := j) (i' - 1) (by omega) (by omega)).1
          have h2 := zE_le_yE ta hg hn hm (i := i' - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at h2
          omega) hy').1
    · rw [hz] at hzr ⊢
      exact (down_all ta hg hn hm (i := i) (e := zE L N r x i') hzn i' h (by omega)
        (fun j hj hj' => (zE_mono ta hg hn hm (j := j) i' (by omega) hi').1) hzr).1

/-- A dart of a loop whose next dart is the next dart of its face gives a step of the core. -/
theorem core_step_next (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) {d : ℕ × ℕ} (hd : d ∈ r) (h : nextEl r d = fList L d) :
    d.1 ∈ core L r ∧ nextEl (core L r) d.1 = (fList L d).1 := by
  obtain ⟨-, hnorm, hrN, -, hsimple, -, -⟩ := hm
  have hcn : (core L r).Nodup := hsimple.1 _ (List.mem_map_of_mem hrN)
  have hdd := (hnorm.2.2.2.1 r hrN d hd).1
  have hmem : (d.1, d.2) ∈ listPairs (core L r) := by
    rw [core_pairs hg hnorm hrN, lasts_eq_filter hg hend hnorm hrN]
    exact List.mem_filter.2 ⟨hd, decide_eq_true h⟩
  rw [fList_fst hg hdd]
  exact (mem_listPairs_next hcn).1 hmem

/-- What a stretch of the face of `x` that the loop follows gives for the core of the loop. -/
theorem core_idx (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) {e m : ℕ} (he : 1 ≤ e) (hem : e + m ≤ (findFace L x).length)
    (H : ∀ k ≤ m, (fList L)^[e + k] x ∈ r)
    (H2 : ∀ k < m, nextEl r ((fList L)^[e + k] x) = (fList L)^[e + k + 1] x) :
    (∀ k ≤ m, (nextEl (core L r))^[k] ((fList L)^[e] x).1 = ((fList L)^[e + k] x).1) ∧
      m < (core L r).length ∧
      indexf ((fList L)^[e] x).1 ((fList L)^[e + m] x).1 (core L r) = m ∧
      (1 ≤ m → Tame.between (core L r) ((fList L)^[e] x).1 ((fList L)^[e + m] x).1 =
        (List.range (m - 1)).map fun j => ((fList L)^[e + (j + 1)] x).1) := by
  have hm0 := hm
  obtain ⟨-, hnorm, hrN, hxr, hsimple, hnext, -⟩ := hm
  have hcn : (core L r).Nodup := hsimple.1 _ (List.mem_map_of_mem hrN)
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  have hec : ((fList L)^[e] x).1 ∈ core L r := fst_mem_core hg hnorm hrN (H 0 (Nat.zero_le _))
  have ha : ∀ k ≤ m, (nextEl (core L r))^[k] ((fList L)^[e] x).1 = ((fList L)^[e + k] x).1 := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [iterate_succ_apply', ih (by omega),
        (core_step_next hg hend hm0 (H k (by omega)) ((H2 k (by omega)).trans
          (iterate_succ_apply' _ _ _))).2]
      exact congrArg Prod.fst (iterate_succ_apply' (fList L) (e + k) x).symm
  have hb : m < (core L r).length := by
    have hD : (x :: (List.range m).map fun k => (fList L)^[e + k] x).Nodup := by
      refine List.nodup_cons.2 ⟨?_, ?_⟩
      · intro hx
        obtain ⟨k, hk, e1⟩ := List.mem_map.1 hx
        have hk' := List.mem_range.1 hk
        have := exp_inj hg hxd (e := 0) (e' := e + k) (by omega) (by omega) e1.symm
        omega
      · refine List.Nodup.map_on ?_ List.nodup_range
        intro k hk k' hk' e1
        have hk1 := List.mem_range.1 hk
        have hk2 := List.mem_range.1 hk'
        rcases Nat.le_total k k' with h | h
        · have := exp_inj hg hxd (e := e + k) (e' := e + k') (by omega) (by omega) e1
          omega
        · have := exp_inj hg hxd (e := e + k') (e' := e + k) (by omega) (by omega) e1.symm
          omega
    have hsub : (x :: (List.range m).map fun k => (fList L)^[e + k] x) ⊆
        r.filter fun d => decide (nextEl r d = fList L d) := by
      intro d hd
      rcases List.mem_cons.1 hd with h | h
      · rw [h]
        exact List.mem_filter.2 ⟨hxr, decide_eq_true hnext⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
        have hk' := List.mem_range.1 hk
        exact List.mem_filter.2 ⟨H k (by omega), decide_eq_true ((H2 k hk').trans
          (iterate_succ_apply' _ _ _))⟩
    have hlen := (List.subperm_of_subset hD hsub).length_le
    rw [← lasts_eq_filter hg hend hnorm hrN, ← core_pairs hg hnorm hrN, listPairs_length] at hlen
    simp only [List.length_cons, List.length_map, List.length_range] at hlen
    omega
  refine ⟨ha, hb, ?_, fun h1 => ?_⟩
  · rw [← ha m (Nat.le_refl _)]
    exact indexf_iter hcn hec hb
  · rw [← ha m (Nat.le_refl _), between_iter hcn hec h1 hb]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    exact ha (j + 1) (by omega)

/-- The vertex of the core before the vertex after `x` is the vertex of `x`. -/
theorem core_prev (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) : (prevEl (core L r) x.2, x.2) = x := by
  have hm0 := hm
  obtain ⟨-, hnorm, hrN, hxr, hsimple, hnext, -⟩ := hm
  have hcn : (core L r).Nodup := hsimple.1 _ (List.mem_map_of_mem hrN)
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  obtain ⟨h1, h2⟩ := core_step_next hg hend hm0 hxr hnext
  rw [fList_fst hg hxd] at h2
  have hv : x.2 ∈ core L r := by
    rw [← h2]
    exact nextEl_mem hcn h1
  have h3 : prevEl (core L r) x.2 = x.1 :=
    nextEl_inj hcn (prevEl_mem hcn hv) h1 ((nextEl_prevEl hcn hv).trans h2.symm)
  rw [h3]

theorem face_period (hg : GoodList L) (hxd : x ∈ dartsOfList L) :
    (fList L)^[(findFace L x).length] x = x := by
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  rw [(hit _).1]
  exact nextEl_iter_len hFn hxF

/-- The loop after `i` steps follows the face of `x` up to `ytrans i`. -/
theorem rt_seg (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i e : ℕ} (hi : i < transformCount L N r x) (he : e ≤ yE L N r x i) :
    (fList L)^[e] x ∈ rtrans L N r x i ∧
      (e < yE L N r x i →
        nextEl (rtrans L N r x i) ((fList L)^[e] x) = (fList L)^[e + 1] x) := by
  obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := AQIUNPP3 ta hg hn hm i
  exact chain_seg ((List.nodup_flatten.1 hnormi.1).1 _ hrNi) hxri hnexti (not_final_of_lt hi) he

/-- The vertices of the cut darts are in the core of each loop. -/
theorem core_len (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i : ℕ} (hi : i < transformCount L N r x) :
    1 < (core L (rtrans L N r x i)).length ∧ (core L (rtrans L N r x i)).Nodup ∧
      ∀ i' < transformCount L N r x, (ytrans L N r x i').1 ∈ core L (rtrans L N r x i) ∧
        (ztrans L N r x i').1 ∈ core L (rtrans L N r x i) := by
  have hmi := AQIUNPP3 ta hg hn hm i
  have hcn : (core L (rtrans L N r x i)).Nodup :=
    hmi.2.2.2.2.1.1 _ (List.mem_map_of_mem hmi.2.2.1)
  have hmem : ∀ i' < transformCount L N r x, (ytrans L N r x i').1 ∈ core L (rtrans L N r x i) ∧
      (ztrans L N r x i').1 ∈ core L (rtrans L N r x i) := fun i' hi' =>
    ⟨fst_mem_core hg hmi.2.1 hmi.2.2.1 (yz_mem_rtrans ta hg hn hm hi hi').1,
      fst_mem_core hg hmi.2.1 hmi.2.2.1 (yz_mem_rtrans ta hg hn hm hi hi').2⟩
  exact ⟨length_of_ne hcn (hmem i hi).1 (hmem i hi).2
    (yz_fst_ne hg hmi (not_final_of_lt hi) (marked_step ta hg hn hm i).1), hcn, hmem⟩

theorem k_idx_first (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) (htc : 0 < transformCount L N r x) :
    indexf x.2 (ytrans L N r x 0).1 (core L r) =
      indexf (nextEl (findFace L x) x) (ytrans L N r x 0) (findFace L x) := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm htc
  have hyp := yE_pos (L := L) (N := N) (r := r) (x := x) 0
  have hc := (core_idx hg hend hm (e := 1) (m := yE L N r x 0 - 1) (Nat.le_refl _) (by omega)
    (fun k hk => (rt_seg ta hg hn hm htc (e := 1 + k) (by omega)).1)
    (fun k hk => (rt_seg ta hg hn hm htc (e := 1 + k) (by omega)).2 (by omega))).2.2.1
  have e1 : ((fList L)^[1] x).1 = x.2 := fList_fst hg hxd
  rw [show 1 + (yE L N r x 0 - 1) = yE L N r x 0 by omega, e1] at hc
  have hfx : nextEl (findFace L x) x = (fList L)^[1] x := rfl
  rw [ytrans_exp, hc, hfx, face_idx hg hxd hyp (by omega)]

theorem k_idx_mid (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i + 1 < transformCount L N r x) :
    indexf (ztrans L N r x i).1 (ytrans L N r x (i + 1)).1 (core L r) =
      indexf (ztrans L N r x i) (ytrans L N r x (i + 1)) (findFace L x) := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  obtain ⟨hz, -⟩ := step_form ta hg hn hm (i := i) (by omega)
  obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm hi
  have hzy := zE_le_yE ta hg hn hm hi
  have hzp := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i
  have hc := (core_idx hg hend hm (e := zE L N r x i)
    (m := yE L N r x (i + 1) - zE L N r x i) (by omega) (by omega)
    (fun k hk => (seg_mid ta hg hn hm hi (e := zE L N r x i + k) (by omega) (by omega)).1)
    (fun k hk => (seg_mid ta hg hn hm hi (e := zE L N r x i + k) (by omega) (by omega)).2
      (by omega))).2.2.1
  rw [show zE L N r x i + (yE L N r x (i + 1) - zE L N r x i) = yE L N r x (i + 1)
    by omega] at hc
  rw [hz, ytrans_exp, hc, face_idx hg hxd hzy (by omega)]

theorem k_idx_last (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) (htc : 0 < transformCount L N r x) :
    indexf (ztrans L N r x (transformCount L N r x - 1)).1 x.1 (core L r) =
      indexf (ztrans L N r x (transformCount L N r x - 1)) x (findFace L x) := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  have hxn := face_period hg hxd
  obtain ⟨hz, -, hzn, -⟩ := step_form ta hg hn hm (i := transformCount L N r x - 1) (by omega)
  have hzp := yE_lt_zE (L := L) (N := N) (r := r) (x := x) (transformCount L N r x - 1)
  have hc := (core_idx hg hend hm (e := zE L N r x (transformCount L N r x - 1))
    (m := (findFace L x).length - zE L N r x (transformCount L N r x - 1)) (by omega) (by omega)
    (fun k hk => (seg_last ta hg hn hm htc (e := zE L N r x (transformCount L N r x - 1) + k) (by omega)
      (by omega)).1)
    (fun k hk => (seg_last ta hg hn hm htc (e := zE L N r x (transformCount L N r x - 1) + k) (by omega)
      (by omega)).2)).2.2.1
  rw [show zE L N r x (transformCount L N r x - 1) + ((findFace L x).length - zE L N r x (transformCount L N r x - 1)) =
    (findFace L x).length by omega, hxn] at hc
  have h2 := face_idx hg hxd hzn (by omega)
  rw [hxn] at h2
  rw [hz]
  exact hc.trans h2.symm

theorem k_last_between (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) (htc : 0 < transformCount L N r x)
    (hne : (ztrans L N r x (transformCount L N r x - 1)).1 ≠ x.1) :
    Tame.between (core L (rtrans L N r x (transformCount L N r x))) (ztrans L N r x (transformCount L N r x - 1)).1 x.1 =
      Tame.between (core L r) (ztrans L N r x (transformCount L N r x - 1)).1 x.1 := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  have hxn := face_period hg hxd
  obtain ⟨hz, -, hzn, -⟩ := step_form ta hg hn hm (i := transformCount L N r x - 1) (by omega)
  have hzp := yE_lt_zE (L := L) (N := N) (r := r) (x := x) (transformCount L N r x - 1)
  have hm1 : 1 ≤ (findFace L x).length - zE L N r x (transformCount L N r x - 1) := by
    by_contra hc
    apply hne
    rw [hz, show zE L N r x (transformCount L N r x - 1) = (findFace L x).length by omega, hxn]
  have c1 := (core_idx hg hend hm (e := zE L N r x (transformCount L N r x - 1))
    (m := (findFace L x).length - zE L N r x (transformCount L N r x - 1)) (by omega) (by omega)
    (fun k hk => (seg_last ta hg hn hm htc (e := zE L N r x (transformCount L N r x - 1) + k) (by omega)
      (by omega)).1)
    (fun k hk => (seg_last ta hg hn hm htc (e := zE L N r x (transformCount L N r x - 1) + k) (by omega)
      (by omega)).2)).2.2.2 hm1
  have c2 := (core_idx hg hend (AQIUNPP3 ta hg hn hm (transformCount L N r x)) (e := zE L N r x (transformCount L N r x - 1))
    (m := (findFace L x).length - zE L N r x (transformCount L N r x - 1)) (by omega) (by omega)
    (fun k _ => (seg_final ta hg hn hm _).1)
    (fun k _ => (seg_final ta hg hn hm _).2)).2.2.2 hm1
  rw [show zE L N r x (transformCount L N r x - 1) + ((findFace L x).length - zE L N r x (transformCount L N r x - 1)) =
    (findFace L x).length by omega, hxn] at c1 c2
  rw [hz]
  exact c2.trans c1.symm

theorem k_mid (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i + 1 < transformCount L N r x) :
    ((ztrans L N r x i).1 ≠ (ytrans L N r x (i + 1)).1 →
        Tame.between (core L r) (ztrans L N r x i).1 (ytrans L N r x (i + 1)).1 =
          Tame.between (core L (rtrans L N r x (i + 1))) (ztrans L N r x i).1
            (ytrans L N r x (i + 1)).1) ∧
      (nextEl (core L (rtrans L N r x (i + 1))) (ztrans L N r x i).1 =
          (ytrans L N r x (i + 1)).1 ↔
        nextEl (core L r) (ztrans L N r x i).1 = (ytrans L N r x (i + 1)).1) := by
  obtain ⟨hz, -⟩ := step_form ta hg hn hm (i := i) (by omega)
  obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm hi
  have hzy := zE_le_yE ta hg hn hm hi
  have hzp := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i
  have cr := core_idx hg hend hm (e := zE L N r x i)
    (m := yE L N r x (i + 1) - zE L N r x i) (by omega) (by omega)
    (fun k hk => (seg_mid ta hg hn hm hi (e := zE L N r x i + k) (by omega) (by omega)).1)
    (fun k hk => (seg_mid ta hg hn hm hi (e := zE L N r x i + k) (by omega) (by omega)).2
      (by omega))
  have cR := core_idx hg hend (AQIUNPP3 ta hg hn hm (i + 1)) (e := zE L N r x i)
    (m := yE L N r x (i + 1) - zE L N r x i) (by omega) (by omega)
    (fun k hk => (rt_seg ta hg hn hm hi (e := zE L N r x i + k) (by omega)).1)
    (fun k hk => (rt_seg ta hg hn hm hi (e := zE L N r x i + k) (by omega)).2 (by omega))
  have hem : zE L N r x i + (yE L N r x (i + 1) - zE L N r x i) = yE L N r x (i + 1) := by
    omega
  constructor
  · intro hne
    have hm1 : 1 ≤ yE L N r x (i + 1) - zE L N r x i := by
      by_contra hc
      apply hne
      rw [hz, ytrans_exp, show yE L N r x (i + 1) = zE L N r x i by omega]
    have c1 := cr.2.2.2 hm1
    have c2 := cR.2.2.2 hm1
    rw [hem] at c1 c2
    rw [hz, ytrans_exp]
    exact c1.trans c2.symm
  · rcases Nat.eq_zero_or_pos (yE L N r x (i + 1) - zE L N r x i) with h0 | hpos
    · have e : ztrans L N r x i = ytrans L N r x (i + 1) := by
        rw [hz, ytrans_exp, show yE L N r x (i + 1) = zE L N r x i by omega]
      rw [← e]
      obtain ⟨l1, n1, m1⟩ := core_len ta hg hn hm (i := i + 1) hi
      obtain ⟨l0, n0, m0⟩ := core_len ta hg hn hm (i := 0) (by omega)
      constructor
      · intro h
        have := nextEl_iter_inj n1 (m1 i (by omega)).2 (k := 1) (k' := 0) l1 (by omega) h
        omega
      · intro h
        have := nextEl_iter_inj n0 (m0 i (by omega)).2 (k := 1) (k' := 0) l0 (by omega) h
        omega
    · have h1 : nextEl (core L r) ((fList L)^[zE L N r x i] x).1 =
          ((fList L)^[zE L N r x i + 1] x).1 := cr.1 1 hpos
      have h2 : nextEl (core L (rtrans L N r x (i + 1))) ((fList L)^[zE L N r x i] x).1 =
          ((fList L)^[zE L N r x i + 1] x).1 := cR.1 1 hpos
      rw [hz, h1, h2]

end

end Kepler.Sample
