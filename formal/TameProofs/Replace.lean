/-
Replacing a face in a list of faces, and applying a function at some positions of a list.
-/
import KeplerTame.MaxGon
import TameProofs.Invariants

namespace Tame

theorem replace_of_not_mem {x : Face} (ys : List Face) :
    ∀ l : List Face, x ∉ l → replace x ys l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons z zs ih =>
    intro h
    have hz : z ≠ x := fun e => h (e ▸ List.mem_cons_self)
    unfold replace
    rw [if_neg hz, ih (fun e => h (List.mem_cons_of_mem _ e))]

theorem replace_perm {x : Face} (ys : List Face) :
    ∀ l : List Face, x ∈ l → (replace x ys l).Perm (ys ++ l.erase x) := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons z zs ih =>
    intro h
    unfold replace
    by_cases hz : z = x
    · subst hz
      simp
    · rw [if_neg hz]
      have hx : x ∈ zs := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hz
        · exact e
      have e : (z :: zs).erase x = z :: zs.erase x := by
        simp [List.erase_cons, hz]
      rw [e]
      exact ((ih hx).cons z).trans List.perm_middle.symm

theorem mem_replace {x : Face} {ys l : List Face} {y : Face} (h : y ∈ replace x ys l) :
    y ∈ ys ∨ y ∈ l := by
  by_cases hx : x ∈ l
  · rcases List.mem_append.1 ((replace_perm ys l hx).mem_iff.1 h) with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_of_mem_erase e)
  · rw [replace_of_not_mem ys l hx] at h
    exact Or.inr h

theorem mem_replace_of_mem {x : Face} {ys l : List Face} {y : Face} (hx : x ∈ l) (hy : y ∈ ys) :
    y ∈ replace x ys l :=
  (replace_perm ys l hx).mem_iff.2 (List.mem_append_left _ hy)

theorem filter_erase_of_neg {P : Face → Bool} {x : Face} (h : P x = false) :
    ∀ l : List Face, (l.erase x).filter P = l.filter P := by
  intro l
  induction l with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz : z = x
    · subst hz
      simp [h]
    · have e : (z :: zs).erase x = z :: zs.erase x := by simp [List.erase_cons, hz]
      rw [e, List.filter_cons, List.filter_cons, ih]

theorem filter_erase_of_pos {P : Face → Bool} {x : Face} (h : P x = true) :
    ∀ l : List Face, (l.erase x).filter P = (l.filter P).erase x := by
  intro l
  induction l with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz : z = x
    · subst hz
      simp [h]
    · have e : (z :: zs).erase x = z :: zs.erase x := by simp [List.erase_cons, hz]
      rw [e, List.filter_cons, List.filter_cons, ih]
      split
      · simp [hz]
      · rfl

/-- The faces with the property `P`, after replacing `x`. -/
theorem filter_replace_perm (P : Face → Bool) {x : Face} (ys : List Face) {l : List Face}
    (hx : x ∈ l) :
    ((replace x ys l).filter P).Perm (ys.filter P ++ (l.erase x).filter P) := by
  have := (replace_perm ys l hx).filter P
  simpa using this

/-- Replacing `x` in a list `F` that is a permutation of the faces with the property `P`. -/
theorem replace_filter_perm {P : Face → Bool} {x : Face} (hP : P x = true) {l F : List Face}
    (hx : x ∈ l) (hF : F.Perm (l.filter P)) (ys : List Face) :
    (replace x ys F).Perm (ys ++ (l.erase x).filter P) := by
  have hxF : x ∈ F := hF.mem_iff.2 (List.mem_filter.2 ⟨hx, hP⟩)
  refine (replace_perm ys F hxF).trans (List.Perm.append_left _ ?_)
  rw [filter_erase_of_pos hP]
  exact hF.erase x

theorem replace_filter_perm_neg {P : Face → Bool} {x : Face} (hP : P x = false) {l F : List Face}
    (hF : F.Perm (l.filter P)) (ys : List Face) :
    (replace x ys F).Perm ((l.erase x).filter P) := by
  have hxF : x ∉ F := fun h => by
    have := (List.mem_filter.1 (hF.mem_iff.1 h)).2
    rw [hP] at this
    cases this
  rw [replace_of_not_mem ys F hxF, filter_erase_of_neg hP]
  exact hF

/-- Replacing a nonfinal face by nonfinal faces does not change the list of final faces. -/
theorem filter_final_replace {x : Face} (hx : x.final = false) {ys : List Face}
    (hys : ∀ y ∈ ys, y.final = false) :
    ∀ l : List Face, (replace x ys l).filter (fun f => f.final) = l.filter (fun f => f.final) := by
  intro l
  induction l with
  | nil => rfl
  | cons z zs ih =>
    unfold replace
    by_cases hz : z = x
    · subst hz
      have e : ys.filter (fun f => f.final) = [] :=
        List.filter_eq_nil_iff.2 (fun y hy => by simp [hys y hy])
      simp [List.filter_append, e, hx]
    · rw [if_neg hz, List.filter_cons, List.filter_cons, ih]

/-! ### `mapAt` -/

theorem getD_append_left' {α : Type} (A B : List α) (d : α) {i : Nat} (h : i < A.length) :
    (A ++ B).getD i d = A.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_replicate {α : Type} (A : List α) (k : Nat) (x d : α) {i : Nat}
    (h1 : A.length ≤ i) (h2 : i < A.length + k) : (A ++ List.replicate k x).getD i d = x := by
  have h3 : i - A.length < k := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1, List.getElem?_replicate, h3]

theorem mapAt_getD {α : Type} [Inhabited α] (h : α → α) (d : α) :
    ∀ (ns : List Nat) (as : List α) (i : Nat), ns.Nodup → i < as.length →
      (mapAt ns h as).getD i d = if i ∈ ns then h (as.getD i d) else as.getD i d := by
  intro ns
  induction ns with
  | nil => intro as i _ _; simp [mapAt]
  | cons n ns ih =>
    intro as i hnd hi
    have hnn : n ∉ ns := (List.nodup_cons.1 hnd).1
    have hnd' : ns.Nodup := (List.nodup_cons.1 hnd).2
    unfold mapAt
    split
    · rename_i hn
      rw [ih _ i hnd' (by simpa using hi)]
      by_cases hin : i = n
      · subst hin
        have e1 : (as.set i (h (as.getD i default))).getD i d = h (as.getD i default) := by
          simp [List.getD_eq_getElem?_getD, hn]
        have e2 : as.getD i default = as.getD i d := by
          simp [List.getD_eq_getElem?_getD, hn]
        rw [if_neg hnn, if_pos List.mem_cons_self, e1, e2]
      · have e1 : (as.set n (h (as.getD n default))).getD i d = as.getD i d := by
          simp [List.getD_eq_getElem?_getD, Ne.symm hin]
        rw [e1]
        have hm : (i ∈ n :: ns) ↔ i ∈ ns := by simp [hin]
        simp only [hm]
    · rename_i hn
      have hin : i ≠ n := by omega
      rw [ih as i hnd' hi]
      simp [hin]

end Tame
