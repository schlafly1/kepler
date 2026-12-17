/-
Sample port, stage 25 of `restricted_hypermaps_are_planegraphs_v4`: the numbers of the new
vertices of the steps of the transformation (a conclusion of `assumption_setK10`,
`tame/reduction4.hl`).

The darts of the face of `x` that are not in `r` are the new darts of the steps, in the order of
the steps.  `newvertex_prepped` numbers their vertices from the number of vertices on, so the
new darts of step `i` get the numbers from the number of vertices after `i` steps on.

* `mid_cover`, `range'_split`, `range'_app_inv`, `dedup_add`: lists;
* `newQ`: the vertices of the darts `f^[e] x`, `a ≤ e < b`, that are not in `r`;
* `face_list`: `newvertex` is `newQ` of the whole face;
* `l_form`: the new darts of a step, by exponents;
* `flatten_step`, `flatten_mono`: a step keeps the darts of the loops;
* `count_step`: the number of vertices after a step;
* `nv_step`, `nv_main`, `new_numbering`.
-/
import KeplerSample.NewLoops

namespace Kepler.Sample
open Set Function

section lists
variable {γ : Type}

/-- The part of a loop that a cut takes away. -/
theorem mid_cover [DecidableEq γ] {r : List γ} (hr : r.Nodup) {y z : γ} {A B : List γ}
    (hrot : Tame.Rot r (z :: (A ++ y :: B))) :
    ∀ d ∈ B, d = nextEl r y ∨ d ∈ Tame.between r (nextEl r y) (prevEl r z) ∨
      d = prevEl r z := by
  have rotT : Tame.Rot r (y :: (B ++ z :: A)) :=
    hrot.trans (Tame.rot_append (z :: A) (y :: B))
  have hTn := rotT.nodup hr
  have hzr : z ∈ r := hrot.mem_iff.2 (by simp)
  have hyr : y ∈ r := hrot.mem_iff.2 (by simp)
  have hz1 : nextEl r (prevEl r z) = z := nextEl_prevEl hr hzr
  rcases List.eq_nil_or_concat B with eB | ⟨B0, b1, eB⟩
  · subst eB
    intro d hd
    cases hd
  rw [List.concat_eq_append] at eB
  subst eB
  have hb1r : b1 ∈ r := rotT.mem_iff.2 (by simp)
  have eT : y :: ((B0 ++ [b1]) ++ z :: A) = (y :: B0) ++ b1 :: z :: A := by simp
  have hb1n : nextEl r b1 = z := by
    rw [← nextEl_rot hr rotT hb1r, eT]
    exact nextEl_mid (eT ▸ hTn)
  have hp : prevEl r z = b1 := nextEl_inj hr (prevEl_mem hr hzr) hb1r (hz1.trans hb1n.symm)
  rw [hp]
  cases B0 with
  | nil =>
    intro d hd
    exact Or.inr (Or.inr (by simpa using hd))
  | cons b0 M =>
    have e : nextEl r y = b0 := by
      rw [← nextEl_rot hr rotT hyr]
      exact nextEl_head hTn
    have rot2 : Tame.Rot r (b0 :: M ++ b1 :: (z :: A ++ [y])) := by
      have := rotT.trans (Tame.rot_append [y] ((b0 :: M ++ [b1]) ++ z :: A))
      simpa using this
    rw [e, Tame.between_of_rot hr rot2]
    intro d hd
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hd
    tauto

theorem range'_split (a m n : ℕ) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n :=
  List.range'_append_1.symm

theorem range'_app_inv {X Y : List ℕ} {c m : ℕ} (h : X ++ Y = List.range' c m) :
    X = List.range' c X.length ∧ Y = List.range' (c + X.length) Y.length := by
  have hm : m = X.length + Y.length := by
    have := congrArg List.length h
    simpa using this.symm
  rw [hm, range'_split] at h
  exact List.append_inj h (by simp)

theorem dedup_add {A B C : List ℕ} (h1 : {i | i ∈ A} \ {i | i ∈ B} = {i | i ∈ C})
    (h2 : ∀ i ∈ B, i ∉ C) (h3 : ∀ i ∈ B, i ∈ A) (hC : C.Nodup) :
    A.dedup.length = B.dedup.length + C.length := by
  rw [← List.card_toFinset, ← List.card_toFinset, ← List.toFinset_card_of_nodup hC]
  have e : A.toFinset = B.toFinset ∪ C.toFinset := by
    ext v
    have := Set.ext_iff.1 h1 v
    simp only [mem_sdiff, mem_ofPred_eq] at this
    simp only [Finset.mem_union, List.mem_toFinset]
    constructor
    · intro hv
      by_cases hb : v ∈ B
      · exact Or.inl hb
      · exact Or.inr (this.1 ⟨hv, hb⟩)
    · rintro (hv | hv)
      · exact h3 v hv
      · exact (this.2 hv).1
  rw [e, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro v hv hc
  exact h2 v (List.mem_toFinset.1 hv) (List.mem_toFinset.1 hc)

end lists

/-- The vertices of the darts `f^[e] x`, `a ≤ e < b`, that are not in `r`. -/
noncomputable def newQ (L : List (List ℕ)) (r : List (ℕ × ℕ)) (x : ℕ × ℕ) (a b : ℕ) : List ℕ :=
  (((List.range (b - a)).map fun j => (fList L)^[a + j] x).filter
    fun d => decide (d ∉ r)).map Prod.fst

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

theorem newQ_split {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    newQ L r x a c = newQ L r x a b ++ newQ L r x b c := by
  unfold newQ
  have hr : List.range ((b - a) + (c - b)) =
      List.range (b - a) ++ (List.range (c - b)).map (b - a + ·) := List.range_add
  have e : ((List.range (c - b)).map (b - a + ·)).map (fun j => (fList L)^[a + j] x) =
      (List.range (c - b)).map fun j => (fList L)^[b + j] x := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    show (fList L)^[a + (b - a + j)] x = _
    rw [show a + (b - a + j) = b + j by omega]
  rw [show c - a = (b - a) + (c - b) by omega, hr, List.map_append, e, List.filter_append,
    List.map_append]

theorem newQ_nil {a b : ℕ} (h : ∀ e, a ≤ e → e < b → (fList L)^[e] x ∈ r) :
    newQ L r x a b = [] := by
  unfold newQ
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
  have := List.mem_range.1 hj
  simp only [decide_eq_true_eq, not_not]
  exact h _ (by omega) (by omega)

theorem newQ_all {a b : ℕ} (h : ∀ e, a ≤ e → e < b → (fList L)^[e] x ∉ r) :
    newQ L r x a b = ((List.range (b - a)).map fun j => (fList L)^[a + j] x).map Prod.fst := by
  unfold newQ
  rw [List.filter_eq_self.2]
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
  have := List.mem_range.1 hj
  exact decide_eq_true (h _ (by omega) (by omega))

/-- `newvertex` is `newQ` of the whole face. -/
theorem face_list (hg : GoodList L) (hxd : x ∈ dartsOfList L) (r : List (ℕ × ℕ)) :
    newvertex L r x = newQ L r x 0 (findFace L x).length := by
  obtain ⟨l, hl, j, p, q, -, e, hxp, hff, hnv⟩ := newvertex_form hg r hxd
  obtain ⟨hFn, hxF, hF3, hit⟩ := face_iter hg hxd
  have hrot : Tame.Rot (findFace L x) (x :: (q ++ p)) := by
    rw [hff, e]
    exact Tame.rot_append p (x :: q)
  have hWn := hrot.nodup hFn
  have hlen := hrot.length_eq
  have h2 : ∀ k, (nextEl (x :: (q ++ p)))^[k] x = (fList L)^[k] x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply', nextEl_rot hFn hrot (hit k).2]
      exact (hF3 _ (hit k).2).1.symm
  have hW : x :: (q ++ p) =
      (List.range ((findFace L x).length - 0)).map fun j => (fList L)^[0 + j] x := by
    rw [Nat.sub_zero]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < (findFace L x).length
    · have h1 := nextEl_iter hWn (i := 0) (by simp) k
      rw [Nat.zero_add, Nat.mod_eq_of_lt (hlen ▸ hk)] at h1
      rw [h1, List.getElem?_map, List.getElem?_range hk]
      show some _ = some ((fList L)^[0 + k] x)
      rw [Nat.zero_add]
      exact congrArg some (h2 k)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
      rw [List.length_map, List.length_range]
      omega
  rw [hnv, hW]
  rfl

theorem ntrans_succ (i : ℕ) : ntrans L N r x (i + 1) =
    (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
  simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]

/-- The new darts of a step, by exponents. -/
theorem l_form (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i : ℕ} (hi : i < transformCount L N r x) :
    Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i) =
        ((List.range (zE L N r x i - (yE L N r x i + 1))).map fun j =>
          (fList L)^[yE L N r x i + 1 + j] x) ∧
      ∀ d ∈ Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i),
        d ∉ (ntrans L N r x i).flatten := by
  have hmi := AQIUNPP3 ta hg hn hm i
  have hnfi := not_final_of_lt hi
  obtain ⟨hmi', -⟩ := marked_step ta hg hn hm i
  obtain ⟨A, B, l, s1, -, -, -, -, -, hlN, hlk, -, hbet⟩ := trans_form_full hg hmi hnfi hmi'
  have hb : Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i) = l := hbet
  have hzE : zE L N r x i = l.length + 1 + yE L N r x i := by
    unfold zE
    rw [hb]
  rw [hb]
  refine ⟨?_, hlN⟩
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l.length
  · have e : (fList L)^[yE L N r x i + 1 + j] x =
        (fList L)^[j + 1] (lY L (rtrans L N r x i) x) := by
      rw [show yE L N r x i + 1 + j = j + 1 + yE L N r x i by omega]
      exact iterate_add_apply _ _ _ _
    rw [hlk j hj, List.getElem?_map, List.getElem?_range (by omega), ← e]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
    rw [List.length_map, List.length_range]
    omega

/-- A step keeps the darts of the loops. -/
theorem flatten_step (hg : GoodList L) (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    ∀ d ∈ N.flatten, d ∈ (transformList L x (N, r)).1.flatten := by
  obtain ⟨A, B, l, s1, hT, hrot, -, -, -, -, hs1⟩ := step_split hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  rw [hT]
  intro d hd
  obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd
  by_cases e : s = r
  · rw [e] at hds
    have h1 := hrot.mem_iff.1 hds
    have hcase : d ∈ [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∨ d ∈ B := by
      rcases List.mem_cons.1 h1 with h | h
      · left
        rw [h]
        simp
      · rcases List.mem_append.1 h with h | h
        · left
          simp [h]
        · rcases List.mem_cons.1 h with h | h
          · left
            rw [h]
            simp
          · exact Or.inr h
    rcases hcase with h | h
    · exact List.mem_flatten.2 ⟨_, List.mem_append_left _ (mem_replace_new (by simp) N hrN), h⟩
    · refine List.mem_flatten.2 ⟨s1, by simp, ?_⟩
      rw [hs1]
      rcases mid_cover hrn hrot d h with h2 | h2 | h2
      · rw [h2]
        simp
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h2))
      · rw [h2]
        simp
  · exact List.mem_flatten.2 ⟨s, List.mem_append_left _ (mem_replace_keep _ N hs e), hds⟩

theorem flatten_mono (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) : ∀ i, i ≤ transformCount L N r x →
    ∀ d ∈ N.flatten, d ∈ (ntrans L N r x i).flatten := by
  intro i
  induction i with
  | zero => exact fun _ d hd => hd
  | succ i ih =>
    intro hi d hd
    rw [ntrans_succ]
    exact flatten_step hg (AQIUNPP3 ta hg hn hm i) (not_final_of_lt (by omega))
      (marked_step ta hg hn hm i).1 d (ih (by omega) d hd)

/-- The number of vertices after a step. -/
theorem count_step (hg : GoodList L) (hn : GoodListNodes L) (hm : MarkedList L N r x)
    (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)
    (hnd : ((Tame.between (findFace L x) (lY L r x) (lZ L N r x)).map Prod.fst).Nodup) :
    ((transformList L x (N, r)).1.flatten.map Prod.fst).dedup.length =
      (N.flatten.map Prod.fst).dedup.length +
        (Tame.between (findFace L x) (lY L r x) (lZ L N r x)).length := by
  have h := dedup_add (new_fst_set hg hn hm hnf hm') (new_fst_not_old hg hn hm hnf hm')
    (fun i hi => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hi
      exact List.mem_map_of_mem (flatten_step hg hm hnf hm' d hd)) hnd
  rw [List.length_map] at h
  exact h

/-- The numbers of the new vertices of step `i`, from the numbers of the new vertices of the
face of `x` after `ytrans i`. -/
theorem nv_step (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i : ℕ} (hi : i < transformCount L N r x)
    (J : newQ L r x (yE L N r x i + 1) (findFace L x).length =
      List.range' ((ntrans L N r x i).flatten.map Prod.fst).dedup.length
        (newQ L r x (yE L N r x i + 1) (findFace L x).length).length) :
    (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).map Prod.fst =
        List.range' ((ntrans L N r x i).flatten.map Prod.fst).dedup.length
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length ∧
      newQ L r x (zE L N r x i) (findFace L x).length =
        List.range' (((ntrans L N r x i).flatten.map Prod.fst).dedup.length +
            (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length)
          (newQ L r x (zE L N r x i) (findFace L x).length).length := by
  obtain ⟨hl, hlN⟩ := l_form ta hg hn hm hi
  obtain ⟨-, hyn, hzn, -⟩ := step_form ta hg hn hm hi
  have hyz := yE_lt_zE (L := L) (N := N) (r := r) (x := x) i
  have hall : newQ L r x (yE L N r x i + 1) (zE L N r x i) =
      (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).map Prod.fst := by
    rw [hl]
    refine newQ_all fun e h1 h2 hmem => ?_
    refine hlN ((fList L)^[e] x) ?_
      (flatten_mono ta hg hn hm i (by omega) _ (List.mem_flatten.2 ⟨r, hm.2.2.1, hmem⟩))
    rw [hl]
    refine List.mem_map.2 ⟨e - (yE L N r x i + 1), List.mem_range.2 (by omega), ?_⟩
    rw [show yE L N r x i + 1 + (e - (yE L N r x i + 1)) = e by omega]
  have hsp := newQ_split (L := L) (r := r) (x := x) (a := yE L N r x i + 1)
    (b := zE L N r x i) (c := (findFace L x).length) (by omega) hzn
  rw [hsp, hall] at J
  obtain ⟨j1, j2⟩ := range'_app_inv J
  rw [List.length_map] at j1 j2
  exact ⟨j1, j2⟩

theorem nv_main (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x)
    (hprep : newvertex L r x =
      List.range' ((N.flatten.map Prod.fst).dedup.length) (newvertex L r x).length) :
    ∀ i, i < transformCount L N r x →
      newQ L r x (yE L N r x i + 1) (findFace L x).length =
        List.range' ((ntrans L N r x i).flatten.map Prod.fst).dedup.length
          (newQ L r x (yE L N r x i + 1) (findFace L x).length).length := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  intro i
  induction i with
  | zero =>
    intro h0
    obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm h0
    rw [face_list hg hxd r] at hprep
    have hsp := newQ_split (L := L) (r := r) (x := x) (a := 0) (b := yE L N r x 0 + 1)
      (c := (findFace L x).length) (by omega) (by omega)
    have hnil := newQ_nil (L := L) (r := r) (x := x) (a := 0) (b := yE L N r x 0 + 1)
      (fun e _ h => (rt_seg ta hg hn hm h0 (e := e) (by omega)).1)
    rw [hsp, hnil, List.nil_append] at hprep
    exact hprep
  | succ i ih =>
    intro hi
    obtain ⟨j1, j2⟩ := nv_step ta hg hn hm (i := i) (by omega) (ih (by omega))
    obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm hi
    have hzy := zE_le_yE ta hg hn hm hi
    have hsp := newQ_split (L := L) (r := r) (x := x) (a := zE L N r x i)
      (b := yE L N r x (i + 1) + 1) (c := (findFace L x).length) (by omega) (by omega)
    have hnil := newQ_nil (L := L) (r := r) (x := x) (a := zE L N r x i)
      (b := yE L N r x (i + 1) + 1)
      (fun e h1 h2 => (seg_mid ta hg hn hm hi h1 (by omega)).1)
    rw [hsp, hnil, List.nil_append] at j2
    have hnd : ((Tame.between (findFace L x) (ytrans L N r x i)
        (ztrans L N r x i)).map Prod.fst).Nodup := by
      rw [j1]
      exact List.nodup_range'
    have hc : ((ntrans L N r x (i + 1)).flatten.map Prod.fst).dedup.length =
        ((ntrans L N r x i).flatten.map Prod.fst).dedup.length +
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length := by
      rw [ntrans_succ]
      exact count_step hg hn (AQIUNPP3 ta hg hn hm i) (not_final_of_lt (by omega))
        (marked_step ta hg hn hm i).1 hnd
    rw [hc]
    exact j2

/-- The new darts of step `i` have the numbers from the number of vertices after `i` steps
on. -/
theorem new_numbering (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r) (hprep : NewvertexPrepped L N r x) :
    ∀ i < transformCount L N r x,
      List.range' ((ntrans L N r x i).flatten.map Prod.fst).dedup.length
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length =
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).map Prod.fst :=
  fun i hi => (nv_step ta hg hn hm hi
    (nv_main ta hg hn hm (hprep.resolve_left hnf) i hi)).1.symm

end

end Kepler.Sample
