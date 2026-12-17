/-
Cyclic lists: rotations and the successor of an element.
-/
import KeplerTame.Graph
import TameProofs.Invariants

namespace Tame

/-- `ys` is a rotation of `xs`. -/
def Rot {α : Type} (xs ys : List α) : Prop := ∃ p q, xs = p ++ q ∧ ys = q ++ p

theorem Rot.refl {α : Type} (xs : List α) : Rot xs xs := ⟨[], xs, rfl, by simp⟩

theorem Rot.symm {α : Type} {xs ys : List α} (h : Rot xs ys) : Rot ys xs := by
  obtain ⟨p, q, h1, h2⟩ := h
  exact ⟨q, p, h2, h1⟩

/-- Rotation by one step. -/
theorem Rot.rotate1 {α : Type} {xs : List α} {a : α} {t : List α} (h : Rot xs (a :: t)) :
    Rot xs (t ++ [a]) := by
  obtain ⟨p, q, h1, h2⟩ := h
  cases q with
  | nil =>
    simp only [List.nil_append] at h2
    subst h2
    simp only [List.append_nil] at h1
    exact ⟨[a], t, by simpa using h1, rfl⟩
  | cons c q' =>
    simp only [List.cons_append, List.cons.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨p ++ [a], q', by simpa using h1, by simp⟩

theorem Rot.perm {α : Type} {xs ys : List α} (h : Rot xs ys) : xs.Perm ys := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact List.perm_append_comm

theorem Rot.length_eq {α : Type} {xs ys : List α} (h : Rot xs ys) : xs.length = ys.length :=
  h.perm.length_eq

theorem Rot.nodup {α : Type} {xs ys : List α} (h : Rot xs ys) (hn : xs.Nodup) : ys.Nodup :=
  h.perm.nodup_iff.1 hn

theorem Rot.mem_iff {α : Type} {xs ys : List α} (h : Rot xs ys) {a : α} : a ∈ xs ↔ a ∈ ys :=
  h.perm.mem_iff

theorem rot_of_mem {α : Type} {xs : List α} {a : α} (h : a ∈ xs) : ∃ t, Rot xs (a :: t) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h
  exact ⟨q ++ p, p, a :: q, rfl, by simp⟩

/-! ### The successor of an element -/

theorem nextElem_append_of_not_mem {α : Type} [DecidableEq α] {a : α} (d : α) (l : List α) :
    ∀ (p : List α), a ∉ p → nextElem (p ++ l) d a = nextElem l d a := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons c p ih =>
    intro h
    have hc : a ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hp : a ∉ p := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, nextElem, hc, ite_false]
    exact ih hp

theorem nextElem_cons_cons {α : Type} [DecidableEq α] (a b d : α) (l : List α) :
    nextElem (a :: b :: l) d a = b := by
  simp [nextElem]

/-- In a list without repetitions, `b` is the cyclic successor of `a` if the list is a rotation of
`a :: b :: t`. -/
theorem nextElem_of_rot {α : Type} [DecidableEq α] {xs : List α} {a b : α} {t : List α} (d : α)
    (hn : xs.Nodup) (h : Rot xs (a :: b :: t)) : nextElem xs (xs.headD d) a = b := by
  obtain ⟨p, q, rfl, h2⟩ := h
  cases q with
  | nil =>
    simp only [List.nil_append] at h2
    subst h2
    simp [nextElem]
  | cons c q' =>
    simp only [List.cons_append, List.cons.injEq] at h2
    obtain ⟨rfl, h3⟩ := h2
    have hp : a ∉ p := fun e => (List.nodup_append.1 hn).2.2 a e a List.mem_cons_self rfl
    rw [nextElem_append_of_not_mem _ _ p hp]
    cases q' with
    | nil =>
      simp only [List.nil_append] at h3
      subst h3
      simp [nextElem]
    | cons c' q'' =>
      simp only [List.cons_append, List.cons.injEq] at h3
      obtain ⟨rfl, _⟩ := h3
      exact nextElem_cons_cons _ _ _ _

theorem nextVertex_of_rot {f : Face} {a b : Nat} {t : List Nat} (hn : f.vertices.Nodup)
    (h : Rot f.vertices (a :: b :: t)) : nextVertex f a = b :=
  nextElem_of_rot 0 hn h

/-- Two distinct vertices of a triangle or quadrilateral are adjacent or opposite. -/
theorem small_face_cases {f : Face} (hn : f.vertices.Nodup) (h3 : 3 ≤ f.vertices.length)
    (h4 : f.vertices.length ≤ 4) {u v : Nat} (hu : u ∈ f.vertices) (hv : v ∈ f.vertices)
    (huv : u ≠ v) :
    v = nextVertex f u ∨ (f.vertices.length = 4 ∧ v = nextVertices f 2 u) ∨ u = nextVertex f v := by
  obtain ⟨t, ht⟩ := rot_of_mem hu
  have hl := ht.length_eq
  have hv' : v ∈ u :: t := ht.mem_iff.1 hv
  match t, ht, hl, hv' with
  | [a, b], ht, hl, hv' =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with e | e | e
    · exact absurd e.symm huv
    · exact Or.inl (e ▸ (nextVertex_of_rot hn ht).symm)
    · have h2 : Rot f.vertices [b, u, a] := by simpa using ht.rotate1.rotate1
      exact Or.inr (Or.inr (e ▸ (nextVertex_of_rot hn h2).symm))
  | [a, b, c], ht, hl, hv' =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    have h1 : Rot f.vertices [a, b, c, u] := by simpa using ht.rotate1
    rcases hv' with e | e | e | e
    · exact absurd e.symm huv
    · exact Or.inl (e ▸ (nextVertex_of_rot hn ht).symm)
    · refine Or.inr (Or.inl ⟨by simpa using hl, ?_⟩)
      simp only [nextVertices, iter]
      rw [nextVertex_of_rot hn ht, nextVertex_of_rot hn h1]
      exact e
    · have h2 : Rot f.vertices [c, u, a, b] := by simpa using h1.rotate1.rotate1
      exact Or.inr (Or.inr (e ▸ (nextVertex_of_rot hn h2).symm))
  | [], _, hl, _ => simp at hl; omega
  | [_], _, hl, _ => simp at hl; omega
  | _ :: _ :: _ :: _ :: _, _, hl, _ => simp at hl; omega

/-! ### More on rotations -/

theorem Rot.trans {α : Type} {xs ys zs : List α} (h1 : Rot xs ys) (h2 : Rot ys zs) : Rot xs zs := by
  obtain ⟨p, q, rfl, rfl⟩ := h1
  obtain ⟨r, s, h, rfl⟩ := h2
  rcases List.append_eq_append_iff.1 h with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
  · subst e1 e2
    exact ⟨a', s ++ q, by simp, by simp⟩
  · subst e1 e2
    exact ⟨p ++ r, c', by simp, by simp⟩

theorem rot_append {α : Type} (A B : List α) : Rot (A ++ B) (B ++ A) := ⟨A, B, rfl, rfl⟩

theorem snoc_cases {α : Type} (q : List α) : q = [] ∨ ∃ q0 y, q = q0 ++ [y] := by
  induction q with
  | nil => exact Or.inl rfl
  | cons x q ih =>
    rcases ih with rfl | ⟨q0, y, rfl⟩
    · exact Or.inr ⟨[], x, rfl⟩
    · exact Or.inr ⟨x :: q0, y, rfl⟩

theorem not_mem_left_of_nodup {α : Type} {A B : List α} {b : α} (h : (A ++ b :: B).Nodup) :
    b ∉ A :=
  fun hb => (List.nodup_append.1 h).2.2 b hb b List.mem_cons_self rfl

theorem not_mem_right_of_nodup {α : Type} {A B : List α} {b : α} (h : (A ++ b :: B).Nodup) :
    b ∉ B :=
  (List.nodup_cons.1 (List.nodup_append.1 h).2.1).1

/-! ### The part of a cyclic list between two elements -/

theorem splitAtRec_of_mem {α : Type} [DecidableEq α] (c : α) :
    ∀ (p bs q : List α), c ∉ p → splitAtRec c bs (p ++ c :: q) = (bs ++ p, q) := by
  intro p
  induction p with
  | nil => intro bs q _; simp [splitAtRec]
  | cons x p ih =>
    intro bs q h
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hp : c ∉ p := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, splitAtRec, hx, ite_false]
    rw [ih _ _ hp]
    simp

theorem splitAt_of_mem {α : Type} [DecidableEq α] {c : α} {p : List α} (q : List α) (h : c ∉ p) :
    splitAt c (p ++ c :: q) = (p, q) := by
  unfold splitAt
  rw [splitAtRec_of_mem c p [] q h]
  simp

theorem between_of_rot {α : Type} [DecidableEq α] {xs : List α} {a b : α} {l m : List α}
    (hn : xs.Nodup)
    (h : Rot xs (a :: l ++ b :: m)) : between xs a b = l := by
  have hn' : ((a :: l) ++ b :: m).Nodup := by simpa using h.nodup hn
  have hbl : b ∉ l := fun e => not_mem_left_of_nodup hn' (List.mem_cons_of_mem _ e)
  obtain ⟨p, q, rfl, h2⟩ := h
  cases q with
  | nil =>
    simp only [List.nil_append] at h2
    subst h2
    have e := splitAt_of_mem (c := a) (p := []) (l ++ b :: m) (by simp)
    simp only [List.nil_append] at e
    simp only [List.append_nil, List.cons_append]
    unfold between
    rw [e]
    simp only []
    rw [if_pos (by simp), splitAt_of_mem m hbl]
  | cons c q' =>
    simp only [List.cons_append, List.cons.injEq] at h2
    obtain ⟨rfl, h3⟩ := h2
    have hap : a ∉ p := not_mem_left_of_nodup hn
    unfold between
    rw [splitAt_of_mem q' hap]
    simp only []
    rcases List.append_eq_append_iff.1 h3 with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append, List.append_nil] at e1 e2
        subst e1 e2
        have e := splitAt_of_mem (c := b) (p := []) m (by simp)
        simp only [List.nil_append] at e
        rw [if_neg hbl, e]
        simp
      | cons x a'' =>
        simp only [List.cons_append, List.cons.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        subst e1
        rw [if_pos (by simp), splitAt_of_mem a'' hbl]
    · subst e1 e2
      have hb1 : b ∉ q' := fun e => hbl (List.mem_append_left _ e)
      have hb2 : b ∉ c' := fun e => hbl (List.mem_append_right _ e)
      rw [if_neg hb1, splitAt_of_mem m hb2]

/-! ### The edges of a face -/

/-- `b` follows `a` in the list `L`. -/
def PathEdge (L : List Nat) (a b : Nat) : Prop := ∃ p q, L = p ++ a :: b :: q

theorem pathEdge_append {A B : List Nat} {c a b : Nat} :
    PathEdge (A ++ c :: B) a b ↔ PathEdge (A ++ [c]) a b ∨ PathEdge (c :: B) a b := by
  constructor
  · intro ⟨p, q, h⟩
    rcases List.append_eq_append_iff.1 h with ⟨a', _, e2⟩ | ⟨c', e1, e2⟩
    · exact Or.inr ⟨a', q, e2⟩
    · match c', e1, e2 with
      | [], _, e2 => exact Or.inr ⟨[], q, by simpa using e2.symm⟩
      | [x], e1, e2 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e2
        obtain ⟨rfl, rfl, _⟩ := e2
        exact Or.inl ⟨p, [], by simp [e1]⟩
      | x :: y :: c'', e1, e2 =>
        simp only [List.cons_append, List.cons.injEq] at e2
        obtain ⟨rfl, rfl, _⟩ := e2
        exact Or.inl ⟨p, c'' ++ [c], by simp [e1]⟩
  · intro h
    rcases h with ⟨p, q, h⟩ | ⟨p, q, h⟩
    · exact ⟨p, q ++ B, by
        have : A ++ c :: B = (A ++ [c]) ++ B := by simp
        rw [this, h]; simp⟩
    · exact ⟨A ++ p, q, by rw [h]; simp⟩

theorem pathEdge_reverse {L : List Nat} {a b : Nat} : PathEdge L.reverse a b ↔ PathEdge L b a := by
  have key : ∀ (L : List Nat) (a b : Nat), PathEdge L b a → PathEdge L.reverse a b := by
    intro L a b ⟨p, q, h⟩
    exact ⟨q.reverse, p.reverse, by rw [h]; simp⟩
  constructor
  · intro h
    have := key _ _ _ h
    simpa using this
  · exact key L a b

theorem edge_iff_rot {f : Face} (hn : f.vertices.Nodup) (h2 : 2 ≤ f.vertices.length) {a b : Nat} :
    f.Edge a b ↔ ∃ t, Rot f.vertices (a :: b :: t) := by
  constructor
  · intro ⟨ha, hb⟩
    obtain ⟨t, ht⟩ := rot_of_mem ha
    cases t with
    | nil =>
      have := ht.length_eq
      simp at this
      omega
    | cons c t =>
      refine ⟨t, ?_⟩
      rw [hb, nextVertex_of_rot hn ht]
      exact ht
  · intro ⟨t, ht⟩
    exact ⟨ht.mem_iff.2 (by simp), (nextVertex_of_rot hn ht).symm⟩

theorem rot_iff_pathEdge {x : Nat} {K : List Nat} (hK : K ≠ []) {a b : Nat} :
    (∃ t, Rot (x :: K) (a :: b :: t)) ↔ PathEdge (x :: K ++ [x]) a b := by
  constructor
  · intro ⟨t, p, q, h1, h2⟩
    match q, h1, h2 with
    | [], h1, h2 =>
      simp only [List.nil_append, List.append_nil] at h1 h2
      subst h2
      exact ⟨[], t ++ [x], by rw [h1]; simp⟩
    | [c], h1, h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [List.cons_append, List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨x :: t, [], by simp⟩
    | c :: c' :: q'', h1, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, _⟩ := h2
      exact ⟨p, q'' ++ [x], by rw [h1]; simp⟩
  · intro ⟨p, q, h⟩
    rcases snoc_cases q with rfl | ⟨q0, y, rfl⟩
    · have h' : (x :: K) ++ [x] = (p ++ [a]) ++ [b] := by simpa using h
      obtain ⟨e1, e2⟩ := List.append_inj' h' rfl
      simp only [List.cons.injEq, and_true] at e2
      subst e2
      match p, e1 with
      | [], e1 =>
        simp only [List.nil_append, List.cons.injEq] at e1
        exact absurd e1.2 hK
      | z :: p', e1 =>
        simp only [List.cons_append, List.cons.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        exact ⟨p', x :: p', [a], by simp, by simp⟩
    · have h' : (x :: K) ++ [x] = (p ++ a :: b :: q0) ++ [y] := by simpa using h
      obtain ⟨e1, _⟩ := List.append_inj' h' rfl
      exact ⟨q0 ++ p, p, a :: b :: q0, e1, by simp⟩

/-- The edges of a face whose vertex list is a rotation of `x :: K`. -/
theorem face_edge_iff {f : Face} (hn : f.vertices.Nodup) {x : Nat} {K : List Nat} (hK : K ≠ [])
    (hr : Rot f.vertices (x :: K)) {a b : Nat} : f.Edge a b ↔ PathEdge (x :: K ++ [x]) a b := by
  have h2 : 2 ≤ f.vertices.length := by
    rw [hr.length_eq]
    cases K with
    | nil => exact absurd rfl hK
    | cons _ _ => simp
  rw [edge_iff_rot hn h2, ← rot_iff_pathEdge hK]
  exact ⟨fun ⟨t, h⟩ => ⟨t, hr.symm.trans h⟩, fun ⟨t, h⟩ => ⟨t, hr.trans h⟩⟩

end Tame
