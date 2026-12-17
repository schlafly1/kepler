/-
Sample port, stage 8 of `restricted_hypermaps_are_planegraphs_v4`: one step of the
transformation of a marked list, and its two consequences that
`restricted_hypermaps_are_planegraphs_reduction1` cites.

* `rotate_form`, `split_form`, `cut_chain`, `nextEl_prevEl'`: cyclic lists;
* `z_facts`: the dart `l'z`, the first dart of the family on the face after `l'y`;
* `trans_step`: after one step the loop follows the face of `x` one dart longer, its new darts
  are not in the family, and the other loops are kept;
* `AQIUNPP3`, `exists_final`, `final_list_transform_count`;
* `OBDATYB`: a dart of the face of `x` that is in the family is in the loop `r`.

`final_list_transform_count` is in `tame/KBWPBHQ.hl` and `OBDATYB` in `tame/OBDATYB.hl`; the
proofs here are direct and do not follow those files.
-/
import KeplerSample.TransChain

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

/-- A list without repetition, rotated to start at `a`. -/
theorem rotate_form {s : List γ} (hs : s.Nodup) {a : γ} (ha : a ∈ s) :
    ∃ T, Tame.Rot s (a :: T) ∧ ∀ k < s.length, (a :: T)[k]? = some ((nextEl s)^[k] a) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hG : ∀ k < s.length, (s.rotate i)[k]? = some ((nextEl s)^[k] s[i]) := by
    intro k hk
    rw [List.getElem?_rotate hk, Nat.add_comm]
    exact nextEl_iter hs hi k
  have hrot : Tame.Rot s (s.rotate i) :=
    ⟨s.take i, s.drop i, (List.take_append_drop i s).symm,
      List.rotate_eq_drop_append_take (le_of_lt hi)⟩
  cases hG' : s.rotate i with
  | nil =>
    have := hG 0 (by omega)
    rw [hG'] at this
    simp at this
  | cons b T =>
    have h0 := hG 0 (by omega)
    rw [hG'] at h0 hG hrot
    have hb : b = s[i] := by simpa using h0
    subst hb
    exact ⟨T, hrot, hG⟩

theorem split_form {s : List γ} (hs : s.Nodup) {a b : γ} (ha : a ∈ s) (hb : b ∈ s)
    (hne : b ≠ a) :
    ∃ l m, Tame.Rot s (a :: (l ++ b :: m)) ∧
      ∀ k < s.length, (a :: (l ++ b :: m))[k]? = some ((nextEl s)^[k] a) := by
  obtain ⟨T, hrot, hG⟩ := rotate_form hs ha
  have hbT : b ∈ T := by
    rcases List.mem_cons.1 (hrot.mem_iff.1 hb) with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨l, m, rfl⟩ := List.append_of_mem hbT
  exact ⟨l, m, hrot, hG⟩

theorem nextEl_prevEl' {s : List γ} (hs : s.Nodup) (hne : s ≠ []) (z : γ) :
    nextEl s (prevEl s z) = z := by
  classical
  by_cases hz : z ∈ s
  · exact nextEl_prevEl hs hz
  · have e : prevEl s z = z := by
      unfold prevEl
      simp [hz]
    have h0 : s.idxOf z = s.length := List.idxOf_eq_length_iff.2 hz
    have h1 : ¬ (s.length = s.length - 1) := by
      have := List.length_pos_iff.2 hne
      omega
    rw [e]
    unfold nextEl
    simp [h0, h1]

/-- The loop `r`, cut at `z` and `y`: the darts from `x` to `y` keep their places. -/
theorem cut_chain {r : List γ} (hr : r.Nodup) {x y z : γ} {A B l : List γ} {m : ℕ}
    (hrot : Tame.Rot r (z :: (A ++ y :: B)))
    (hG : ∀ k < r.length, (z :: (A ++ y :: B))[k]? = some ((nextEl r)^[k] z))
    (hr' : ([z] ++ (A ++ [y]) ++ l).Nodup) (hx : x ∈ z :: A)
    (hm : (nextEl r)^[m + 1] x = y) (hlen : m + 2 ≤ r.length) :
    ∀ k ≤ m + 1, (nextEl ([z] ++ (A ++ [y]) ++ l))^[k] x = (nextEl r)^[k] x := by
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
  have hpre' : ∀ j ≤ A.length + 1,
      ([z] ++ (A ++ [y]) ++ l)[j]? = (z :: (A ++ [y]))[j]? := by
    intro j hj
    have hpl' : ([z] ++ (A ++ [y])).length = A.length + 2 := hpl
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
  intro k hk
  have hlen' : ([z] ++ (A ++ [y]) ++ l).length = A.length + 2 + l.length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hi2 : i < ([z] ++ (A ++ [y]) ++ l).length := by omega
  have hxi' : ([z] ++ (A ++ [y]) ++ l)[i] = x := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi2, hpre' i (by omega), hxi]
  have h := nextEl_iter hr' hi2 k
  rw [Nat.mod_eq_of_lt (by omega), hxi', hpre' _ (by omega), ← hpre _ (by omega),
    hG _ (by omega)] at h
  rw [← Option.some.inj h, Nat.add_comm i k, iterate_add_apply, e1]

end generic

section
variable {L : List (List ℕ)}

/-- The dart `l'z`: the first dart of the family `N` on the face after `y`. -/
theorem z_facts (hg : GoodList L) {N : List (List (ℕ × ℕ))} {x y z : ℕ × ℕ}
    (hy : y ∈ dartsOfList L) (hx : x ∈ findFace L y) (hxN : x ∈ N.flatten) (hxy : x ≠ y)
    (hz : z = (fList L)^[sInf {p | (fList L)^[p + 1] y ∈ N.flatten} + 1] y) :
    z ∈ N.flatten ∧ z ≠ y ∧ ∃ l m, Tame.Rot (findFace L y) (y :: (l ++ z :: m)) ∧
      (∀ d ∈ l, d ∉ N.flatten) ∧ (l ++ z :: m).head? = some (fList L y) ∧
      (∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y)) ∧
      (fList L)^[l.length + 1] y = z := by
  obtain ⟨hFn, hyF, -, hit⟩ := face_iter hg hy
  obtain ⟨j, hj, hjx⟩ := nextEl_iter_exists hFn hyF hx
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hxy hjx.symm
  have hjS : j - 1 ∈ {p | (fList L)^[p + 1] y ∈ N.flatten} := by
    show (fList L)^[j - 1 + 1] y ∈ N.flatten
    rw [show j - 1 + 1 = j by omega, (hit j).1, hjx]
    exact hxN
  have hpS : (fList L)^[sInf {p | (fList L)^[p + 1] y ∈ N.flatten} + 1] y ∈ N.flatten :=
    Nat.sInf_mem ⟨_, hjS⟩
  have hpj : sInf {p | (fList L)^[p + 1] y ∈ N.flatten} ≤ j - 1 := Nat.sInf_le hjS
  have hmin : ∀ k < sInf {p | (fList L)^[p + 1] y ∈ N.flatten},
      (fList L)^[k + 1] y ∉ N.flatten := fun k hk h => by
    have : sInf {p | (fList L)^[p + 1] y ∈ N.flatten} ≤ k := Nat.sInf_le h
    omega
  generalize sInf {p | (fList L)^[p + 1] y ∈ N.flatten} = p at hz hpS hpj hmin
  have hzφ : z = (nextEl (findFace L y))^[p + 1] y := by rw [hz, (hit (p + 1)).1]
  have hzy : z ≠ y := by
    intro e
    have := nextEl_iter_inj hFn hyF (k := p + 1) (k' := 0) (by omega) (by omega)
      (by rw [← hzφ]; exact e)
    omega
  have hzF : z ∈ findFace L y := by
    rw [hz]
    exact (hit (p + 1)).2
  obtain ⟨l, m, hrot, hG⟩ := split_form hFn hyF hzF hzy
  have hlen : (findFace L y).length = l.length + m.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hlp : l.length = p := by
    have h1 := hG (l.length + 1) (by omega)
    have h2 : (y :: (l ++ z :: m))[l.length + 1]? = some z := by simp
    rw [h2] at h1
    have := nextEl_iter_inj hFn hyF (k := l.length + 1) (k' := p + 1) (by omega) (by omega)
      (by rw [← hzφ]; exact (Option.some.inj h1).symm)
    omega
  refine ⟨by rw [hz]; exact hpS, hzy, l, m, hrot, ?_, ?_, ?_, by rw [hlp]; exact hz.symm⟩
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have h1 := hG (k + 1) (by omega)
    have h2 : (y :: (l ++ z :: m))[k + 1]? = some l[k] := by
      simp [List.getElem?_append_left hk]
    rw [h2, ← (hit (k + 1)).1] at h1
    rw [Option.some.inj h1]
    exact hmin k (by omega)
  · have h1 := hG 1 (by omega)
    have e := (hit 1).1
    simp only [iterate_one] at e h1
    rw [List.head?_eq_getElem?, e]
    simpa using h1
  · intro k hk
    have h1 := hG (k + 1) (by omega)
    have h2 : (y :: (l ++ z :: m))[k + 1]? = l[k]? := by
      simp [List.getElem?_append_left hk]
    rw [h2, ← (hit (k + 1)).1] at h1
    exact h1

theorem transformList_eq {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hnf : ¬ FinalList L r) (hz : nextEl r (prevEl r (lZ L N r x)) = lZ L N r x) :
    ∃ s1, transformList L x (N, r) =
      (Tame.replace r [[lZ L N r x] ++ (Tame.between r (lZ L N r x) (lY L r x) ++ [lY L r x]) ++
        Tame.between (findFace L (lY L r x)) (lY L r x) (lZ L N r x)] N ++ [s1],
       [lZ L N r x] ++ (Tame.between r (lZ L N r x) (lY L r x) ++ [lY L r x]) ++
        Tame.between (findFace L (lY L r x)) (lY L r x) (lZ L N r x)) := by
  unfold transformList
  simp only [hnf, ↓reduceIte, splitNormalList, hz]
  exact ⟨_, rfl⟩

/-- The form of one step of the transformation of a marked list whose loop is not final: the
loop `r` is cut at `z = l'z` and `y = l'y`, and the part from `y` to `z` is replaced by the
darts `l` of the face between them. -/
theorem trans_form_full (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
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
      Tame.between (findFace L x) (lY L r x) (lZ L N r x) = l := by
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
  obtain ⟨hzN, hzy, l, mm, hrotF, hl, -, hlk, hlz⟩ :=
    z_facts (z := lZ L N r x) hg hyd hxFy hxN hxy rfl
  obtain ⟨s1, hT⟩ := transformList_eq (N := N) (x := x) hnf (nextEl_prevEl' hrn hrne _)
  have hbet : Tame.between (findFace L x) (lY L r x) (lZ L N r x) = l := by
    rw [← hFy]
    exact Tame.between_of_rot hFyn hrotF
  rw [Tame.between_of_rot hFyn hrotF] at hT
  rw [hT] at hm'
  obtain ⟨-, hnorm', hrN', hxr', -, -, -, -, -⟩ := hm'
  have hzr : lZ L N r x ∈ r := by
    by_contra hzr
    obtain ⟨s, hs, hzs⟩ := List.mem_flatten.1 hzN
    have hne : s ≠ r := fun e => hzr (e ▸ hzs)
    have e1 := loop_unique hnorm'.1
      (List.mem_append_left _ (mem_replace_keep _ N hs hne)) hrN' hzs (by simp)
    exact hne (loop_unique hnorm.1 hs hrN (e1 ▸ hxr') hxr)
  obtain ⟨A, B, hrotR, hGR⟩ := split_form hrn hzr hyr hzy.symm
  rw [Tame.between_of_rot hrn hrotR] at hnorm' hrN' hxr' hT
  have hrn' : ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).Nodup :=
    (List.nodup_flatten.1 hnorm'.1).1 _ hrN'
  have hxzA : x ∈ lZ L N r x :: A := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxr'
    rcases hxr' with (h | h | h) | h
    · exact List.mem_cons.2 (Or.inl h)
    · exact List.mem_cons_of_mem _ h
    · exact absurd h hxy
    · exact absurd hxN (hl x h)
  exact ⟨A, B, l, s1, hT, hrotR, hGR, hrn', hxzA, hl, hlk, hlz, hbet⟩

/-- `trans_form_full` without the last conclusion. -/
theorem trans_form (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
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
      (fList L)^[l.length + 1] (lY L r x) = lZ L N r x := by
  obtain ⟨A, B, l, s1, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := trans_form_full hg hm hnf hm'
  exact ⟨A, B, l, s1, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- One step of the transformation of a marked list whose loop is not final. -/
theorem trans_step (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    (∀ k ≤ lM L r x + 1, (nextEl (transformList L x (N, r)).2)^[k + 1] x =
        fList L ((nextEl (transformList L x (N, r)).2)^[k] x)) ∧
      (∀ d ∈ (transformList L x (N, r)).2, d ∈ r ∨ d ∉ N.flatten) ∧
      ∀ s ∈ N, s ≠ r → s ∈ (transformList L x (N, r)).1 := by
  obtain ⟨A, B, l, s1, hT, hrotR, hGR, hrn', hxzA, hl, hlk, hlz⟩ := trans_form hg hm hnf hm'
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxr hnext hnf
  have hy : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyr : lY L r x ∈ r := hrotR.mem_iff.2 (by simp)
  have hzr : lZ L N r x ∈ r := hrotR.mem_iff.2 (by simp)
  rw [hT]
  have cut := cut_chain hrn hrotR hGR hrn' hxzA hy hlen
  refine ⟨fun k hk => ?_, fun d hd => ?_,
    fun s hs hne => List.mem_append_left _ (mem_replace_keep _ N hs hne)⟩
  · rcases Nat.lt_or_ge k (lM L r x + 1) with hlt | hge
    · rw [cut (k + 1) (by omega), cut k (by omega), hch (k + 1) (by omega), hch k (by omega),
        iterate_succ_apply']
    · have hk' : k = lM L r x + 1 := by omega
      subst hk'
      rw [iterate_succ_apply', cut _ (Nat.le_refl _), hy]
      have hrot' : Tame.Rot (lY L r x :: (l ++ lZ L N r x :: A))
          ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l) :=
        ⟨lY L r x :: l, lZ L N r x :: A, by simp, by simp⟩
      have hn2 := hrot'.symm.nodup hrn'
      rw [nextEl_rot hn2 hrot' (by simp)]
      cases l with
      | nil =>
        have h1 : fList L (lY L r x) = lZ L N r x := hlz
        rw [h1]
        exact nextEl_head hn2
      | cons c l' =>
        have h1 : some c = some (fList L (lY L r x)) := hlk 0 (by simp)
        rw [← Option.some.inj h1]
        exact nextEl_head hn2
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (h | h | h) | h
    · exact Or.inl (h ▸ hzr)
    · exact Or.inl (hrotR.mem_iff.2 (by simp [h]))
    · exact Or.inl (h ▸ hyr)
    · exact Or.inr (hl d h)

/-! ### The transformation ends -/

/-- `AQIUNPP3`. -/
theorem AQIUNPP3 (ta : TransformAssumption L) (hg : GoodList L)
    (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (i : ℕ) :
    MarkedList L (ntrans L N r x i) (rtrans L N r x i) x := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have := ta _ _ _ ⟨hg, hn, ih⟩
    simpa only [ntrans, rtrans, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Prod.mk.eta] using this

theorem exists_final (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) :
    ∃ i, FinalList L (rtrans L N r x i) := by
  by_contra hno
  have hno' : ∀ i, ¬ FinalList L (rtrans L N r x i) := fun i h => hno ⟨i, h⟩
  have hM := fun i => AQIUNPP3 ta hg hn hm i
  have facts : ∀ i, lM L (rtrans L N r x i) x + 2 ≤ (listOfDarts L).length ∧
      (nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 2] x ≠
        fList L ((nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 1] x) := by
    intro i
    obtain ⟨-, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := hM i
    have hrn := (List.nodup_flatten.1 hnorm.1).1 _ hrN
    obtain ⟨-, hbrk, hlen⟩ := lM_facts hrn hxr hnext (hno' i)
    have := (List.subperm_of_subset hrn fun d hd => (hnorm.2.2.2.1 _ hrN d hd).1).length_le
    exact ⟨by omega, hbrk⟩
  have key : ∀ i, i ≤ lM L (rtrans L N r x i) x := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have e1 : ntrans L N r x (i + 1) =
          (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
        simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
      have e2 : rtrans L N r x (i + 1) =
          (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
        simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
      have h' := hM (i + 1)
      have hb := (facts (i + 1)).2
      rw [e1, e2] at h'
      rw [e2] at hb ⊢
      obtain ⟨h1, -, -⟩ := trans_step hg (hM i) (hno' i) h'
      by_contra hlt
      exact hb (h1 _ (by omega))
  have := (facts (listOfDarts L).length).1
  have := key (listOfDarts L).length
  omega

/-- `final_list_transform_count`. -/
theorem final_list_transform_count (ta : TransformAssumption L) (hg : GoodList L)
    (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) : FinalList L (rtrans L N r x (transformCount L N r x)) :=
  Nat.sInf_mem (s := {i | FinalList L (rtrans L N r x i)}) (exists_final ta hg hn hm)

/-! ### `OBDATYB` -/

theorem final_face (hg : GoodList L) {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hrn : r.Nodup)
    (hx : x ∈ r) (hxd : x ∈ dartsOfList L) (hf : FinalList L r) :
    ∀ d ∈ findFace L x, d ∈ r := by
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  have hall : ∀ k, (fList L)^[k] x ∈ r := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply', hf _ ih]
      exact nextEl_mem hrn ih
  intro d hd
  obtain ⟨k, -, rfl⟩ := nextEl_iter_exists hFn hxF hd
  rw [← (hit k).1]
  exact hall k

theorem marked_final_face (hg : GoodList L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    {x : ℕ × ℕ} (hm : MarkedList L N r x) (hf : FinalList L r) : ∀ d ∈ findFace L x, d ∈ r := by
  obtain ⟨-, hnorm, hrN, hxr, -, -, -, -, -⟩ := hm
  exact final_face hg ((List.nodup_flatten.1 hnorm.1).1 r hrN) hxr
    (hnorm.2.2.2.1 r hrN x hxr).1 hf

theorem obdatyb_aux (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {x : ℕ × ℕ} : ∀ (n : ℕ) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)), MarkedList L N r x →
      FinalList L (rtrans L N r x n) → ∀ d ∈ findFace L x, d ∈ N.flatten → d ∈ r := by
  intro n
  induction n with
  | zero =>
    intro N r hm hf d hd _
    exact marked_final_face hg hm hf d hd
  | succ n ih =>
    intro N r hm hf d hdF hdN
    by_cases hfr : FinalList L r
    · exact marked_final_face hg hm hfr d hdF
    · have hm1 : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x :=
        ta N r x ⟨hg, hn, hm⟩
      have e : rtrans L N r x (n + 1) =
          rtrans L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x n := by
        simp only [rtrans, iterate_succ_apply, Prod.mk.eta]
      rw [e] at hf
      obtain ⟨-, h2, h3⟩ := trans_step hg hm hfr hm1
      by_contra hdr
      obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hdN
      have hne : s ≠ r := fun e => hdr (e ▸ hds)
      rcases h2 d (ih _ _ hm1 hf d hdF (List.mem_flatten.2 ⟨s, h3 s hs hne, hds⟩)) with h | h
      · exact hdr h
      · exact h hdN

/-- `OBDATYB`. -/
theorem OBDATYB (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x)
    {d : ℕ × ℕ} (hd : d ∈ findFace L x) (hdN : d ∈ N.flatten) : d ∈ r :=
  obdatyb_aux ta hg hn _ N r hm (final_list_transform_count ta hg hn hm) d hd hdN

end

end Kepler.Sample
