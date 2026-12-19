/-
Sample port, stage 22 of `linear_programming_results`: the face map of the list of faces with
one face split by a diagonal (`formal_lp/hypermap/ssreflect/list_hypermap_iso.vhl`,
`f_split_list` of section `SplitListHyp`).

* `pA0`, …, `pBl`: the darts of the faces `[y, a, b]` and `y :: b :: c :: m`, and the darts of
  the face `y :: a :: b :: c :: m`;
* `f_split_list`.

Not Flyspeck's proof.
-/
import KeplerSample.LpSplitList

namespace Kepler.Sample
open Set Function

variable {β : Type*} [Inhabited β] {L : List (List β)} {d : β × β}

/-! ### The darts of the two faces -/

theorem cyc_at {l : List β} (k : ℕ) {j : ℤ} (hj : j = k) (hk : k < l.length) :
    cyc l j = l.getD k default :=
  cyc_idx hk (q := 0) (by rw [hj]; simp)

theorem pA0 (y a b : β) : pr [y, a, b] 0 = (y, a) := by
  apply Prod.ext
  · show cyc [y, a, b] 0 = y
    rw [cyc_at 0 (by simp) (by simp)]
    rfl
  · show cyc [y, a, b] (0 + 1) = a
    rw [cyc_at 1 (by norm_num) (by simp)]
    rfl

theorem pA1 (y a b : β) : pr [y, a, b] 1 = (a, b) := by
  apply Prod.ext
  · show cyc [y, a, b] 1 = a
    rw [cyc_at 1 (by simp) (by simp)]
    rfl
  · show cyc [y, a, b] (1 + 1) = b
    rw [cyc_at 2 (by norm_num) (by simp)]
    rfl

theorem pA2 (y a b : β) : pr [y, a, b] 2 = (b, y) := by
  apply Prod.ext
  · show cyc [y, a, b] 2 = b
    rw [cyc_at 2 (by simp) (by simp)]
    rfl
  · show cyc [y, a, b] (2 + 1) = y
    have hw : cyc [y, a, b] (2 + 1) = cyc [y, a, b] 0 := cyc_congr ⟨-1, by norm_num⟩
    rw [hw, cyc_at 0 (by simp) (by simp)]
    rfl

theorem pR0 (y a b c : β) (m : List β) : pr (y :: a :: b :: c :: m) 0 = (y, a) := by
  apply Prod.ext
  · show cyc (y :: a :: b :: c :: m) 0 = y
    rw [cyc_at 0 (by simp) (by simp)]
    rfl
  · show cyc (y :: a :: b :: c :: m) (0 + 1) = a
    rw [cyc_at 1 (by norm_num) (by simp)]
    rfl

theorem pR1 (y a b c : β) (m : List β) : pr (y :: a :: b :: c :: m) 1 = (a, b) := by
  apply Prod.ext
  · show cyc (y :: a :: b :: c :: m) 1 = a
    rw [cyc_at 1 (by simp) (by simp)]
    rfl
  · show cyc (y :: a :: b :: c :: m) (1 + 1) = b
    rw [cyc_at 2 (by norm_num) (by simp)]
    rfl

theorem pB0 (y b c : β) (m : List β) : pr (y :: b :: c :: m) 0 = (y, b) := by
  apply Prod.ext
  · show cyc (y :: b :: c :: m) 0 = y
    rw [cyc_at 0 (by simp) (by simp)]
    rfl
  · show cyc (y :: b :: c :: m) (0 + 1) = b
    rw [cyc_at 1 (by norm_num) (by simp)]
    rfl

/-- The darts of `y :: b :: c :: m`, but the first, are darts of `y :: a :: b :: c :: m`. -/
theorem pBk (y a b c : β) (m : List β) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ m.length + 2) :
    pr (y :: b :: c :: m) k = pr (y :: a :: b :: c :: m) (k + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  apply Prod.ext
  · show cyc (y :: b :: c :: m) ((k' + 1 : ℕ) : ℤ) =
      cyc (y :: a :: b :: c :: m) (((k' + 1 : ℕ) : ℤ) + 1)
    rw [cyc_at (k' + 1) rfl (by simp only [List.length_cons]; omega),
      cyc_at (k' + 2) (by push_cast; ring) (by simp only [List.length_cons]; omega)]
    rfl
  · show cyc (y :: b :: c :: m) (((k' + 1 : ℕ) : ℤ) + 1) =
      cyc (y :: a :: b :: c :: m) (((k' + 1 : ℕ) : ℤ) + 1 + 1)
    by_cases h : k' + 1 ≤ m.length + 1
    · rw [cyc_at (k' + 2) (by push_cast; ring) (by simp only [List.length_cons]; omega),
        cyc_at (k' + 3) (by push_cast; ring) (by simp only [List.length_cons]; omega)]
      rfl
    · have hB : cyc (y :: b :: c :: m) (((k' + 1 : ℕ) : ℤ) + 1) = cyc (y :: b :: c :: m) 0 :=
        cyc_congr ⟨-1, by simp only [List.length_cons]; omega⟩
      have hR : cyc (y :: a :: b :: c :: m) (((k' + 1 : ℕ) : ℤ) + 1 + 1) =
          cyc (y :: a :: b :: c :: m) 0 :=
        cyc_congr ⟨-1, by simp only [List.length_cons]; omega⟩
      rw [hB, hR, cyc_at 0 (by simp) (by simp), cyc_at 0 (by simp) (by simp)]
      rfl

theorem pBl (y a b c : β) (m : List β) :
    pr (y :: b :: c :: m) (-1) = pr (y :: a :: b :: c :: m) (-1) :=
  (pr_congr (b := ((m.length + 2 : ℕ) : ℤ)) ⟨1, by simp only [List.length_cons]; omega⟩).trans
    ((pBk y a b c m (m.length + 2) (by omega) le_rfl).trans
      (pr_congr ⟨-1, by simp only [List.length_cons]; omega⟩))

/-! ### The face map -/

/-- `f_split_list`: the face map of the split list. -/
theorem f_split_list (hg : GoodList L) (hd : d ∈ listOfDarts L)
    (h3 : 3 < (findFace L d).length) (hn : listHypDiag L d ∉ listOfDarts L)
    (hne : (listHypDiag L d).1 ≠ (listHypDiag L d).2) :
    fList (splitListHyp L d) d = listHypDiag L d ∧
      fList (splitListHyp L d) (listHypDiag L d) = prevEl (findFace L d) d ∧
      fList (splitListHyp L d) (eList (listHypDiag L d)) = fList L d ∧
      fList (splitListHyp L d) (prevEl (findFace L d) (prevEl (findFace L d) d)) =
        eList (listHypDiag L d) ∧
      ∀ x ∈ listOfDarts (splitListHyp L d), x ≠ d → x ≠ listHypDiag L d →
        x ≠ eList (listHypDiag L d) →
        x ≠ prevEl (findFace L d) (prevEl (findFace L d) d) →
        fList (splitListHyp L d) x = fList L x := by
  have hg' := goodList_split hg (Or.inr ⟨hn, hne⟩)
  obtain ⟨L1, l, L2, c, m, n, e, hr, hs⟩ := splitListHyp_long hg hd h3
  obtain ⟨a, b⟩ := d
  obtain ⟨y, hy⟩ : ∃ y, y = (listHypDiag L (a, b)).2 := ⟨_, rfl⟩
  rw [← hy] at hr hs
  have hdg : listHypDiag L (a, b) = (b, y) := Prod.ext rfl hy.symm
  obtain ⟨L', hL'⟩ : ∃ L', L' = splitListHyp L (a, b) := ⟨_, rfl⟩
  rw [← hL'] at hg' hs ⊢
  dsimp only at hr hs
  have hl : l ∈ L := by
    rw [e]
    simp
  have hlne := hg.2.1 l hl
  have hnd := pairs_nodup hg hl
  have hR : ∀ i : ℤ, pr (y :: a :: b :: c :: m) i = pr l (i + n) := by
    intro i
    rw [← hr]
    unfold pr
    rw [cyc_rotate hlne, cyc_rotate hlne]
    have e2 : i + 1 + (n : ℤ) = i + n + 1 := by ring
    rw [e2]
  have fR : ∀ i : ℤ, fList L (pr (y :: a :: b :: c :: m) i) =
      pr (y :: a :: b :: c :: m) (i + 1) := by
    intro i
    rw [hR i, hR (i + 1), fList_pr hg hl]
    exact congrArg (pr l) (by ring)
  have hab : (a, b) = pr l (1 + n) := (pR1 y a b c m).symm.trans (hR 1)
  have hff : findFace L (a, b) = listPairs l := by
    rw [hab]
    exact findFace_pr hg hl _
  have hp1 : prevEl (listPairs l) (a, b) = (y, a) := by
    rw [hab, prevEl_pr hlne hnd, ← pR0 y a b c m, hR 0]
    exact congrArg (pr l) (by ring)
  have hp2 : prevEl (listPairs l) (y, a) = pr (y :: a :: b :: c :: m) (-1) := by
    rw [← pR0 y a b c m, hR 0, prevEl_pr hlne hnd, hR (-1)]
    exact congrArg (pr l) (by ring)
  rw [hdg, hff, hp1, hp2]
  have hA : [y, a, b] ∈ L' := by
    rw [hs]
    simp
  have hB : y :: b :: c :: m ∈ L' := by
    rw [hs]
    simp
  have FA := fun j => fList_pr hg' hA j
  have FB := fun j => fList_pr hg' hB j
  have ee : eList (b, y) = (y, b) := rfl
  rw [ee]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← pA1 y a b, FA, ← pA2 y a b]
    exact congrArg (pr [y, a, b]) (by norm_num)
  · rw [← pA2 y a b, FA, ← pA0 y a b]
    exact pr_congr ⟨-1, by norm_num⟩
  · rw [← pB0 y b c m, FB, ← pR1 y a b c m, fR]
    have h1 := pBk y a b c m 1 le_rfl (by omega)
    simpa using h1
  · rw [← pBl y a b c m, FB, ← pB0 y b c m]
    exact congrArg (pr (y :: b :: c :: m)) (by norm_num)
  · intro x hx n1 n2 n3 n4
    obtain ⟨l', hl', j, rfl⟩ := (mem_darts hg').1 hx
    rw [fList_pr hg' hl']
    rw [hs] at hl'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with (hq | hq | hq) | hq
    · exact (fList_pr hg (by rw [e]; exact List.mem_append_left _ hq) j).symm
    · subst hq
      obtain ⟨k, q, hk, hj⟩ := idx_exists (n := 3) (by norm_num) j
      have hlenA : (([y, a, b] : List β).length : ℤ) = ((3 : ℕ) : ℤ) := rfl
      have ej : pr [y, a, b] j = pr [y, a, b] k := pr_congr ⟨-q, by rw [hj, hlenA]; ring⟩
      have ej1 : pr [y, a, b] (j + 1) = pr [y, a, b] (k + 1) :=
        pr_congr ⟨-q, by rw [hj, hlenA]; ring⟩
      rw [ej1, ej]
      rw [ej] at n1 n2
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk3 with rfl | rfl | rfl
      · have h0 : pr [y, a, b] ((0 : ℕ) : ℤ) = pr (y :: a :: b :: c :: m) 0 := by
          rw [Nat.cast_zero, pA0, pR0]
        rw [h0, fR]
        rw [Nat.cast_zero, zero_add, pA1, pR1]
      · exact absurd (by rw [Nat.cast_one]; exact pA1 y a b) n1
      · exact absurd (by rw [Nat.cast_ofNat]; exact pA2 y a b) n2
    · subst hq
      obtain ⟨k, q, hk, hj⟩ := idx_exists (n := m.length + 3) (by omega) j
      have hlenB : ((y :: b :: c :: m).length : ℤ) = ((m.length + 3 : ℕ) : ℤ) := rfl
      have ej : pr (y :: b :: c :: m) j = pr (y :: b :: c :: m) k :=
        pr_congr ⟨-q, by rw [hj, hlenB]; ring⟩
      have ej1 : pr (y :: b :: c :: m) (j + 1) = pr (y :: b :: c :: m) (k + 1) :=
        pr_congr ⟨-q, by rw [hj, hlenB]; ring⟩
      rw [ej1, ej]
      rw [ej] at n3 n4
      by_cases k0 : k = 0
      · subst k0
        exact absurd (by rw [Nat.cast_zero]; exact pB0 y b c m) n3
      by_cases kl : k = m.length + 2
      · subst kl
        refine absurd ?_ n4
        exact (pBk y a b c m _ (by omega) le_rfl).trans
          (pr_congr ⟨-1, by simp only [List.length_cons]; omega⟩)
      · have h1 := pBk y a b c m k (by omega) (by omega)
        have h2 := pBk y a b c m (k + 1) (by omega) (by omega)
        push_cast at h2
        rw [h1, fR, h2]
    · exact (fList_pr hg
        (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)) j).symm

end Kepler.Sample
