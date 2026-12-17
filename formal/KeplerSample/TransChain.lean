/-
Sample port, stage 8 of `restricted_hypermaps_are_planegraphs_v4`: lists and iterates of
`nextEl`, for the transformation of a marked list.

* `nextEl_iter`: the iterates of `nextEl` on a list without repetition, by places;
* `nextEl_iter_inj`, `nextEl_iter_len`, `nextEl_iter_exists`;
* `nextEl_rot`, `nextEl_prevEl`, `mem_replace_keep`;
* `final_of_chain`, `lM_facts`: the darts `x, f x, ..., f^(m+1) x` that a loop follows, for
  `m = l'm`;
* `face_iter`: the face map on the face of a dart.
-/
import KeplerSample.OuterLoop

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

theorem nextEl_iter {s : List γ} (hs : s.Nodup) {i : ℕ} (hi : i < s.length) (k : ℕ) :
    s[(i + k) % s.length]? = some ((nextEl s)^[k] s[i]) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
    rfl
  | succ k ih =>
    have hpos : 0 < s.length := by omega
    have hlt : (i + (k + 1)) % s.length < s.length := Nat.mod_lt _ hpos
    have e : ((i + k) % s.length + 1) % s.length = (i + (k + 1)) % s.length :=
      Nat.mod_add_mod _ _ _
    have h := nextEl_of hs (Nat.mod_lt (i + k) hpos) ih
      (by rw [e]; exact List.getElem?_eq_getElem hlt)
    rw [iterate_succ_apply', h]
    exact List.getElem?_eq_getElem hlt

theorem idx_unique {s : List γ} (hs : s.Nodup) {a b : ℕ} {v : γ} (ha : s[a]? = some v)
    (hb : s[b]? = some v) : a = b := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hb
  exact hs.getElem_inj_iff.1 (e1.trans e2.symm)

theorem nextEl_iter_inj {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) {k k' : ℕ}
    (hk : k < s.length) (hk' : k' < s.length)
    (h : (nextEl s)^[k] x = (nextEl s)^[k'] x) : k = k' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := nextEl_iter hs hi k
  have h2 := nextEl_iter hs hi k'
  rw [h] at h1
  have := idx_unique hs h1 h2
  exact (Nat.ModEq.add_left_cancel' i this).eq_of_lt_of_lt hk hk'

theorem nextEl_iter_len {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) :
    (nextEl s)^[s.length] x = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := nextEl_iter hs hi s.length
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi] at h1
  exact (Option.some.inj h1).symm

theorem nextEl_iter_exists {s : List γ} (hs : s.Nodup) {x d : γ} (hx : x ∈ s) (hd : d ∈ s) :
    ∃ k, k < s.length ∧ (nextEl s)^[k] x = d := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  refine ⟨(j + s.length - i) % s.length, Nat.mod_lt _ (by omega), ?_⟩
  have h1 := nextEl_iter hs hi ((j + s.length - i) % s.length)
  have e : (i + (j + s.length - i) % s.length) % s.length = j := by
    rw [Nat.add_mod_mod, show i + (j + s.length - i) = j + s.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [e, List.getElem?_eq_getElem hj] at h1
  exact (Option.some.inj h1).symm

theorem nextEl_iter_mem {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) (k : ℕ) :
    (nextEl s)^[k] x ∈ s :=
  iterate_mem (S := {d | d ∈ s}) (fun _ hd => nextEl_mem hs hd) hx k

theorem chain_eq {ν F : γ → γ} {x : γ} {K : ℕ} (h : ∀ k < K, ν^[k + 1] x = F (ν^[k] x)) :
    ∀ k ≤ K, ν^[k] x = F^[k] x := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [h k (by omega), ih (by omega), iterate_succ_apply']

theorem nextEl_rot {s s' : List γ} (hs : s.Nodup) (hrot : Tame.Rot s s') {x : γ}
    (hx : x ∈ s) : nextEl s' x = nextEl s x := by
  obtain ⟨p, q, rfl, rfl⟩ := hrot
  rw [← List.rotate_append_length_eq]
  exact nextEl_rotate hs hx _

theorem nextEl_prevEl {s : List γ} (hs : s.Nodup) {z : γ} (hz : z ∈ s) :
    nextEl s (prevEl s z) = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hj : (i + s.length - 1) % s.length < s.length := Nat.mod_lt _ (by omega)
  rw [prevEl_of hs hi (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)]
  refine nextEl_of hs hj (List.getElem?_eq_getElem hj) ?_
  have e : ((i + s.length - 1) % s.length + 1) % s.length = i := by
    rw [Nat.mod_add_mod, show i + s.length - 1 + 1 = i + s.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [e]
  exact List.getElem?_eq_getElem hi

theorem mem_replace_keep [DecidableEq γ] {r s : γ} (ys : List γ) :
    ∀ N : List γ, s ∈ N → s ≠ r → s ∈ Tame.replace r ys N := by
  intro N
  induction N with
  | nil => intro h _; cases h
  | cons a t ih =>
    intro hs hne
    by_cases ha : a = r
    · subst ha
      have : s ∈ t := by
        rcases List.mem_cons.1 hs with h | h
        · exact absurd h hne
        · exact h
      simp [Tame.replace, this]
    · rcases List.mem_cons.1 hs with h | h
      · simp [Tame.replace, ha, h]
      · simp [Tame.replace, ha, ih h hne]

end generic

/-! ### The darts that a loop follows -/

section
variable {L : List (List ℕ)}

theorem final_of_chain {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hrn : r.Nodup) (hx : x ∈ r) {K : ℕ}
    (h : ∀ k < K, (nextEl r)^[k + 1] x = fList L ((nextEl r)^[k] x)) (hK : r.length ≤ K) :
    FinalList L r := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := nextEl_iter_exists hrn hx hd
  rw [← h k (by omega), iterate_succ_apply']

/-- For a loop that is not final and follows the face map at `x`: it follows the face map
`l'm + 1` times from `x`, and not once more. -/
theorem lM_facts {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hrn : r.Nodup) (hx : x ∈ r)
    (hnext : nextEl r x = fList L x) (hnf : ¬ FinalList L r) :
    (∀ k ≤ lM L r x + 1, (nextEl r)^[k] x = (fList L)^[k] x) ∧
      (nextEl r)^[lM L r x + 2] x ≠ fList L ((nextEl r)^[lM L r x + 1] x) ∧
      lM L r x + 2 ≤ r.length := by
  have hne : {m | (nextEl r)^[m + 2] x ≠ fList L ((nextEl r)^[m + 1] x)}.Nonempty := by
    by_contra hemp
    apply hnf
    refine final_of_chain hrn hx (K := r.length) (fun k _ => ?_) (Nat.le_refl _)
    cases k with
    | zero => exact hnext
    | succ k =>
      by_contra hc
      exact hemp ⟨k, hc⟩
  have hmS : (nextEl r)^[lM L r x + 2] x ≠ fList L ((nextEl r)^[lM L r x + 1] x) :=
    Nat.sInf_mem hne
  have hstep : ∀ k < lM L r x + 1, (nextEl r)^[k + 1] x = fList L ((nextEl r)^[k] x) := by
    intro k hk
    cases k with
    | zero => exact hnext
    | succ k =>
      by_contra hc
      have : lM L r x ≤ k := Nat.sInf_le hc
      omega
  refine ⟨chain_eq hstep, hmS, ?_⟩
  by_contra hlen
  exact hnf (final_of_chain hrn hx hstep (by omega))

/-- The face map on the face of a dart. -/
theorem face_iter (hg : GoodList L) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    (findFace L x).Nodup ∧ x ∈ findFace L x ∧
      (∀ d ∈ findFace L x, fList L d = nextEl (findFace L x) d ∧
        findFace L d = findFace L x) ∧
      ∀ k, (fList L)^[k] x = (nextEl (findFace L x))^[k] x ∧
        (fList L)^[k] x ∈ findFace L x := by
  obtain ⟨l, hl, a, rfl⟩ := (mem_darts hg).1 hx
  have hne := hg.2.1 l hl
  have hF := finalList_face hg hl
  have e := findFace_pr hg hl a
  have hmem : pr l a ∈ listPairs l := (mem_listPairs hne).2 ⟨a, rfl⟩
  have hnd := pairs_nodup hg hl
  rw [e]
  refine ⟨hnd, hmem, fun d hd => ⟨hF d hd, ?_⟩, fun k => ?_⟩
  · obtain ⟨b, rfl⟩ := (mem_listPairs hne).1 hd
    exact findFace_pr hg hl b
  · induction k with
    | zero => exact ⟨rfl, hmem⟩
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih.1]
      refine ⟨hF _ ih.2, ?_⟩
      rw [hF _ ih.2]
      exact nextEl_mem hnd ih.2

end

end Kepler.Sample
