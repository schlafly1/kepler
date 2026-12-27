/-
Sample port, stage 2 of `restricted_hypermaps_are_planegraphs_v4`: `good_list_nodes_quotient`
(`tame/tame_list.hl`).

* `nextEl_rotate`, `filter_rotate`, `iter_nextEl`, `next_filter`: in a list without repetition,
  the successor of `y` in the sublist of the entries with a property is the first entry with
  the property that is met when going on from `y` in the list (cyclically);
* `sublist_eq_filter`, `lasts_eq_filter`: the last darts of the atoms of a loop `r` are the darts
  of `r` whose step is the face map;
* `quot_node_step`, `quot_orbit`: the node map of the quotient is the first return of the node
  map of the list to the darts of the quotient;
* `good_list_nodes_quotient`.

Not Flyspeck's proof.
-/
import KeplerSample.Parts

namespace Kepler.Sample
open Set Function

/-! ### Lists taken cyclically -/

section cyclic
variable {γ : Type*}

theorem nextEl_concat {c a : γ} {w : List γ} (hs : (c :: w ++ [a]).Nodup) :
    nextEl (c :: w ++ [a]) a = c := by
  refine nextEl_of hs (i := w.length + 1) (by simp) ?_ ?_
  · simp
  · simp

theorem nextEl_head {a b : γ} {v : List γ} (hs : (a :: b :: v).Nodup) :
    nextEl (a :: b :: v) a = b :=
  nextEl_mid (u := []) hs

theorem nextEl_single (y : γ) : nextEl [y] y = y :=
  nextEl_of (List.nodup_singleton y) (i := 0) (by simp) rfl (by simp)

theorem nextEl_rotate_one {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) :
    nextEl (s.rotate 1) x = nextEl s x := by
  cases s with
  | nil => cases hx
  | cons a t =>
    have hr : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
    have hs' : (t ++ [a]).Nodup := by
      rw [← hr]
      exact List.nodup_rotate.2 hs
    rw [hr]
    rcases List.mem_cons.1 hx with rfl | hxt
    · cases t with
      | nil => rfl
      | cons b v =>
        rw [nextEl_head hs]
        exact nextEl_concat hs'
    · obtain ⟨u, v, rfl⟩ := List.append_of_mem hxt
      cases v with
      | nil =>
        have e1 : a :: (u ++ [x]) = a :: u ++ [x] := rfl
        rw [e1] at hs ⊢
        rw [nextEl_concat hs]
        have e2 : u ++ [x] ++ [a] = u ++ x :: a :: [] := by simp
        rw [e2] at hs' ⊢
        exact nextEl_mid hs'
      | cons b v =>
        have e1 : a :: (u ++ x :: b :: v) = (a :: u) ++ x :: b :: v := rfl
        rw [e1] at hs ⊢
        rw [nextEl_mid hs]
        have e2 : u ++ x :: b :: v ++ [a] = u ++ x :: b :: (v ++ [a]) := by simp
        rw [e2] at hs' ⊢
        exact nextEl_mid hs'

theorem nextEl_rotate {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) (m : ℕ) :
    nextEl (s.rotate m) x = nextEl s x := by
  induction m with
  | zero => rw [List.rotate_zero]
  | succ m ih =>
    rw [← List.rotate_rotate, nextEl_rotate_one (List.nodup_rotate.2 hs)
      (List.mem_rotate.2 hx), ih]

theorem filter_rotate (p : γ → Bool) (s : List γ) (m : ℕ) :
    ∃ m', (s.rotate m).filter p = (s.filter p).rotate m' := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨m', e⟩ := ih
    rw [← List.rotate_rotate]
    cases h : s.rotate m with
    | nil => exact ⟨m', by rw [← e, h]; simp⟩
    | cons a t =>
      rw [h] at e
      have hr : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
      rw [hr, List.filter_append]
      by_cases hp : p a = true
      · refine ⟨m' + 1, ?_⟩
        rw [← List.rotate_rotate, ← e]
        simp [hp, List.rotate_cons_succ]
      · refine ⟨m', ?_⟩
        rw [← e]
        simp [hp]

theorem iter_nextEl {r : List γ} (hs : r.Nodup) (h0 : 0 < r.length) (j : ℕ) :
    r[j % r.length]? = some ((nextEl r)^[j] r[0]) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    have hlt : (j + 1) % r.length < r.length := Nat.mod_lt _ h0
    have hy : r[(j % r.length + 1) % r.length]? = some r[(j + 1) % r.length] := by
      rw [Nat.mod_add_mod, List.getElem?_eq_getElem hlt]
    rw [nextEl_of hs (Nat.mod_lt _ h0) ih hy]
    exact List.getElem?_eq_getElem hlt

theorem filter_first (p : γ → Bool) : ∀ (C : List γ) (c : γ) (F : List γ),
    C.filter p = c :: F → ∃ C1 C2, C = C1 ++ c :: C2 ∧ ∀ x ∈ C1, p x = false := by
  intro C
  induction C with
  | nil => intro c F h; simp at h
  | cons a C ih =>
    intro c F h
    by_cases hp : p a = true
    · rw [List.filter_cons, ite_eq_left hp] at h
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact ⟨[], C, rfl, by simp⟩
    · rw [List.filter_cons, ite_eq_right hp] at h
      obtain ⟨C1, C2, rfl, h1⟩ := ih c F h
      refine ⟨a :: C1, C2, rfl, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using hp
      · exact h1 x hx

theorem next_filter_head (p : γ → Bool) {y : γ} {C : List γ} (hs : (y :: C).Nodup)
    (hp : p y = true) :
    ∃ k, nextEl ((y :: C).filter p) y = (nextEl (y :: C))^[k + 1] y ∧
      ∀ j, 1 ≤ j → j ≤ k → p ((nextEl (y :: C))^[j] y) = false := by
  have hlen : 0 < (y :: C).length := by simp
  have hfs : ((y :: C).filter p).Nodup := hs.filter _
  have hf : (y :: C).filter p = y :: C.filter p := by rw [List.filter_cons, ite_eq_left hp]
  -- the entries met on the way
  have walk : ∀ j (hj : j < C.length), (nextEl (y :: C))^[j + 1] y = C[j] := by
    intro j hj
    have := iter_nextEl hs hlen (j + 1)
    rw [Nat.mod_eq_of_lt (by simp; omega)] at this
    simp only [List.getElem?_cons_succ, List.getElem_cons_zero] at this
    rw [List.getElem?_eq_getElem hj] at this
    exact (Option.some.inj this).symm
  cases hF : C.filter p with
  | nil =>
    refine ⟨C.length, ?_, ?_⟩
    · have := iter_nextEl hs hlen (C.length + 1)
      rw [show (C.length + 1) % (y :: C).length = 0 by simp] at this
      simp only [List.getElem?_cons_zero, List.getElem_cons_zero] at this
      rw [hf, hF, ← Option.some.inj this]
      exact nextEl_single y
    · intro j h1 h2
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [walk j (by omega)]
      have := List.filter_eq_nil_iff.1 hF C[j] (List.getElem_mem _)
      simpa using this
  | cons c F =>
    obtain ⟨C1, C2, rfl, h1⟩ := filter_first p C c F hF
    refine ⟨C1.length, ?_, ?_⟩
    · rw [walk C1.length (by simp)]
      rw [hf, hF] at hfs ⊢
      rw [nextEl_head hfs]
      simp
    · intro j hj1 hj2
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [walk j (by simp; omega)]
      have hj : j < C1.length := by omega
      rw [List.getElem_append_left hj]
      exact h1 _ (List.getElem_mem _)

/-- The successor in the sublist of the entries with the property `p`. -/
theorem next_filter (p : γ → Bool) {r : List γ} (hs : r.Nodup) {y : γ} (hy : y ∈ r)
    (hp : p y = true) :
    ∃ k, nextEl (r.filter p) y = (nextEl r)^[k + 1] y ∧
      ∀ j, 1 ≤ j → j ≤ k → p ((nextEl r)^[j] y) = false := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  have hrot : (A ++ y :: B).rotate A.length = y :: (B ++ A) := by
    rw [List.rotate_append_length_eq]
    rfl
  have hs' : (y :: (B ++ A)).Nodup := by
    rw [← hrot]
    exact List.nodup_rotate.2 hs
  have hmem : ∀ j, (nextEl (A ++ y :: B))^[j] y ∈ A ++ y :: B := by
    intro j
    induction j with
    | zero => exact hy
    | succ j ih =>
      rw [iterate_succ_apply']
      exact nextEl_mem hs ih
  have hiter : ∀ j, (nextEl (y :: (B ++ A)))^[j] y = (nextEl (A ++ y :: B))^[j] y := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, ← hrot, nextEl_rotate hs (hmem j)]
  obtain ⟨k, h1, h2⟩ := next_filter_head p hs' hp
  obtain ⟨m', e⟩ := filter_rotate p (A ++ y :: B) A.length
  refine ⟨k, ?_, fun j hj1 hj2 => by rw [← hiter]; exact h2 j hj1 hj2⟩
  rw [← hiter, ← h1, ← hrot, e]
  exact (nextEl_rotate (hs.filter _) (List.mem_filter.2 ⟨hy, hp⟩) m').symm

theorem sublist_eq_filter (p : γ → Bool) : ∀ (l l₁ : List γ), l₁.Sublist l → l.Nodup →
    (∀ x ∈ l, x ∈ l₁ ↔ p x = true) → l₁ = l.filter p := by
  intro l
  induction l with
  | nil =>
    intro l₁ h _ _
    simpa using h
  | cons a l ih =>
    intro l₁ h hn hiff
    have hal : a ∉ l := (List.nodup_cons.1 hn).1
    have hnl : l.Nodup := (List.nodup_cons.1 hn).2
    rcases List.sublist_cons_iff.1 h with h1 | ⟨t, rfl, h1⟩
    · have hp : ¬ p a = true := fun hp =>
        hal (h1.subset ((hiff a List.mem_cons_self).2 hp))
      rw [List.filter_cons, ite_eq_right hp]
      exact ih l₁ h1 hnl fun x hx => hiff x (List.mem_cons_of_mem _ hx)
    · have hp : p a = true := (hiff a List.mem_cons_self).1 List.mem_cons_self
      rw [List.filter_cons, ite_eq_left hp]
      congr 1
      refine ih t h1 hnl fun x hx => ?_
      rw [← hiff x (List.mem_cons_of_mem _ hx), List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact absurd hx hal
        · exact h

end cyclic

/-- `f (e (n y)) = y` in a hypermap. -/
theorem Hypermap.face_edge_node {α : Type*} (H : Hypermap α) (y : α) :
    H.faceMap (H.edgeMap (H.nodeMap y)) = y := by
  obtain ⟨x, rfl⟩ := H.face_permutes.2.2 y
  have := congrFun H.comp_eq x
  simp only [comp_apply, id] at this
  rw [this]

/-! ### The nodes of the quotient -/

section quotient
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem fList_mem (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    fList L d ∈ dartsOfList L := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  rw [fList_pr hg hl]
  exact pr_mem hg hl _

theorem fList_inj (hg : GoodList L) {d d' : ℕ × ℕ} (hd : d ∈ dartsOfList L)
    (hd' : d' ∈ dartsOfList L) (h : fList L d = fList L d') : d = d' := by
  apply (hypermapOfList L).face_permutes.2.1
  rw [(good_elms hg).2.2.2, res_mem hd, res_mem hd', h]

/-- `n (f x) = e x`. -/
theorem node_fList (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    (hypermapOfList L).nodeMap (fList L d) = eList d := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  rw [fList_pr hg hl, node_pr hg hl, add_sub_cancel_right]

theorem node_fst (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    ((hypermapOfList L).nodeMap d).1 = d.1 := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  rw [node_pr hg hl]
  show cyc l (j - 1 + 1) = cyc l j
  rw [sub_add_cancel]

/-- The last darts of the atoms of a loop are the darts whose step is the face map. -/
theorem lasts_eq_filter (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) :
    lastsA (fList L ∘ eList) r = r.filter fun x => decide (nextEl r x = fList L x) := by
  obtain ⟨hrd, hrn, -, -, -⟩ := loop_facts hnorm hr
  refine sublist_eq_filter _ r _ (lasts_sublist _ r) hrn fun x hx => ?_
  rw [decide_eq_true_eq]
  constructor
  · exact lasts_next hnorm hr
  · intro h
    refine mem_lasts_of_next hrn hx ?_
    rw [h]
    intro h2
    exact eList_ne hg hend (hrd x hx)
      (fList_inj hg (hrd x hx) (eList_mem hg (hrd x hx)) h2).symm

theorem darts_quotient_sub (hg : GoodList L) (hnorm : NormalList L N) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList (quotientList L N)) : d ∈ dartsOfList L := by
  obtain ⟨r, hr, hdl⟩ := (mem_darts_quotient hg hnorm).1 hd
  exact (loop_facts hnorm hr).1 d ((lasts_sublist _ r).subset hdl)

/-- The face map of the quotient at the last dart of an atom of `r`: the next last dart. -/
theorem fList_quotient (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) {y : ℕ × ℕ}
    (hy : y ∈ lastsA (fList L ∘ eList) r) :
    fList (quotientList L N) y = nextEl (lastsA (fList L ∘ eList) r) y := by
  have hgQ := good_list_quotient hnorm hend hg
  have hl : core L r ∈ quotientList L N := List.mem_map_of_mem hr
  rw [← core_pairs hg hnorm hr] at hy ⊢
  obtain ⟨j, rfl⟩ := (mem_listPairs (hgQ.2.1 _ hl)).1 hy
  unfold fList
  rw [findFace_pr hgQ hl]

/-- The node map of the list, iterated from `f_Q (e z)`, first returns to the darts of the
quotient at `z`. -/
theorem quot_node_step (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {z : ℕ × ℕ} (hz : z ∈ dartsOfList (quotientList L N)) :
    ∃ k, (hypermapOfList L).nodeMap^[k + 1] (fList (quotientList L N) (eList z)) = z ∧
      ∀ i, 1 ≤ i → i ≤ k →
        (hypermapOfList L).nodeMap^[i] (fList (quotientList L N) (eList z)) ∉
          dartsOfList (quotientList L N) := by
  have hgQ := good_list_quotient hnorm hend hg
  obtain ⟨r, hr, hyl⟩ := (mem_darts_quotient hg hnorm).1 (eList_mem hgQ hz)
  obtain ⟨hrd, hrn, -, -, -⟩ := loop_facts hnorm hr
  have hyr : eList z ∈ r := (lasts_sublist _ r).subset hyl
  have hfilt := lasts_eq_filter hg hend hnorm hr
  have hpy : decide (nextEl r (eList z) = fList L (eList z)) = true := by
    rw [decide_eq_true_eq]
    exact lasts_next hnorm hr hyl
  obtain ⟨k, hk1, hk2⟩ := next_filter (fun x => decide (nextEl r x = fList L x)) hrn hyr hpy
  rw [fList_quotient hg hend hnorm hr hyl, hfilt, hk1]
  have hX : ∀ j, (nextEl r)^[j] (eList z) ∈ r := by
    intro j
    induction j with
    | zero => exact hyr
    | succ j ih =>
      rw [iterate_succ_apply']
      exact nextEl_mem hrn ih
  -- a step that is not the face map goes back under the node map
  have hback : ∀ j, 1 ≤ j → j ≤ k → (hypermapOfList L).nodeMap ((nextEl r)^[j + 1] (eList z)) =
      (nextEl r)^[j] (eList z) := by
    intro j hj1 hj2
    have hp := hk2 j hj1 hj2
    rw [decide_eq_false_iff_not] at hp
    have hone := (hnorm.2.2.2.1 r hr _ (hX j)).2
    rw [iterate_succ_apply', hone.resolve_left hp,
      node_fList hg (eList_mem hg (hrd _ (hX j)))]
    rfl
  have hiter : ∀ i, i ≤ k → (hypermapOfList L).nodeMap^[i] ((nextEl r)^[k + 1] (eList z)) =
      (nextEl r)^[k + 1 - i] (eList z) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply', ih (by omega), show k + 1 - i = (k - i) + 1 by omega,
        hback (k - i) (by omega) (by omega), show k + 1 - (i + 1) = k - i by omega]
  refine ⟨k, ?_, ?_⟩
  · rw [iterate_succ_apply', hiter k le_rfl, show k + 1 - k = 1 by omega, iterate_one,
      (of_decide_eq_true hpy), node_fList hg (hrd _ hyr)]
    rfl
  · intro i hi1 hi2 hmem
    rw [hiter i hi2] at hmem
    obtain ⟨r', hr', hl'⟩ := (mem_darts_quotient hg hnorm).1 hmem
    obtain rfl := loop_unique hnorm.1 hr hr' (hX _) ((lasts_sublist _ r').subset hl')
    have hp := hk2 (k + 1 - i) (by omega) (by omega)
    rw [decide_eq_false_iff_not] at hp
    exact hp (lasts_next hnorm hr hl')

/-- A dart of the quotient in the node of `y` in the list is in the node of `y` in the
quotient. -/
theorem quot_orbit (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) : ∀ (m : ℕ) (y : ℕ × ℕ), y ∈ dartsOfList (quotientList L N) →
    (hypermapOfList L).nodeMap^[m] y ∈ dartsOfList (quotientList L N) →
    (hypermapOfList L).nodeMap^[m] y ∈ (hypermapOfList (quotientList L N)).node y := by
  have hgQ := good_list_quotient hnorm hend hg
  have hDQ := (good_elms hgQ).1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hy hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨0, le_rfl, rfl⟩
    · have hzQ : (hypermapOfList (quotientList L N)).nodeMap y ∈ dartsOfList (quotientList L N) := by
        have := (hypermapOfList (quotientList L N)).node_permutes.mem (by rw [hDQ]; exact hy)
        rwa [hDQ] at this
      have hfe : fList (quotientList L N)
          (eList ((hypermapOfList (quotientList L N)).nodeMap y)) = y := by
        have := (hypermapOfList (quotientList L N)).face_edge_node y
        rwa [edge_dart hgQ hzQ, (good_elms hgQ).2.2.2, res_mem (eList_mem hgQ hzQ)] at this
      obtain ⟨k, hk1, hk2⟩ := quot_node_step hg hend hnorm hzQ
      rw [hfe] at hk1 hk2
      have hmk : k < m := by
        by_contra hle
        exact hk2 m hpos (by omega) hm
      have e : (hypermapOfList L).nodeMap^[m] y = (hypermapOfList L).nodeMap^[m - (k + 1)]
          ((hypermapOfList (quotientList L N)).nodeMap y) := by
        rw [← hk1, ← iterate_add_apply]
        congr 1
        omega
      rw [e] at hm ⊢
      obtain ⟨n, -, hn⟩ := ih (m - (k + 1)) (by omega) _ hzQ hm
      exact ⟨n + 1, Nat.zero_le _, by rw [hn, iterate_succ_apply]⟩

/-- The node of a dart of the quotient: the darts with the same first entry. -/
theorem quot_node_eq (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hnorm : NormalList L N) {y : ℕ × ℕ}
    (hy : y ∈ dartsOfList (quotientList L N)) :
    (hypermapOfList (quotientList L N)).node y =
      {d | d ∈ dartsOfList (quotientList L N) ∧ d.1 = y.1} := by
  have hgQ := good_list_quotient hnorm hend hg
  have hDQ := (good_elms hgQ).1
  ext d
  constructor
  · rintro ⟨n, -, rfl⟩
    induction n with
    | zero => exact ⟨hy, rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      constructor
      · have := (hypermapOfList (quotientList L N)).node_permutes.mem (by rw [hDQ]; exact ih.1)
        rwa [hDQ] at this
      · rw [node_fst hgQ ih.1]
        exact ih.2
  · rintro ⟨hd, hdy⟩
    have hyL := darts_quotient_sub hg hnorm hy
    have : d ∈ (hypermapOfList L).node y := by
      rw [list_node_eq hg hn hyL]
      exact ⟨darts_quotient_sub hg hnorm hd, hdy⟩
    obtain ⟨m, -, rfl⟩ := this
    exact quot_orbit hg hend hnorm m y hy hd

/-- `good_list_nodes_quotient`. -/
theorem good_list_nodes_quotient (hg : GoodList L) (hn : GoodListNodes L)
    (hnorm : NormalList L N) (hend : (hypermapOfList L).IsEdgeNondegenerate) :
    GoodListNodes (quotientList L N) := by
  have hgQ := good_list_quotient hnorm hend hg
  have hDQ := (good_elms hgQ).1
  unfold GoodListNodes
  ext s
  simp only [mem_ofPred_eq, mem_nodesOfList]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hDQ] at hy
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hgQ).1 hy
    exact ⟨_, mem_elements.2 ⟨l, hl, cyc_mem (hgQ.2.1 l hl) j⟩, quot_node_eq hg hn hend hnorm hy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l, hl, hxl⟩ := mem_elements.1 hx
    obtain ⟨j, rfl⟩ := exists_cyc hxl
    have hy : pr l j ∈ dartsOfList (quotientList L N) := pr_mem hgQ hl j
    exact ⟨pr l j, by rw [hDQ]; exact hy, (quot_node_eq hg hn hend hnorm hy).symm⟩

end quotient

end Kepler.Sample
