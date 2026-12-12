/-
The lower bound for the total weight of a final tame graph (`total_weight_lowerbound` of
`LowerBound.thy`; Bauer, Nipkow; AFP Flyspeck-Tame).

    squanderLowerBound g ≤ ∑ f ∈ faces g, w f      for every admissible weight assignment w.

The proof is arranged differently from the Isabelle one.  `ExcessNotAt g none` is the sum of
`ExcessAt g v` over a list `V` of vertices such that no vertex of `V` is close to an earlier one.
Because every edge has an opposite edge, a triangle or quadrilateral then has at most one vertex
in `V`.  Each `ExcessAt g v` is bounded by the slack `w f - d |f|` of the triangles and
quadrilaterals at `v`, and each face is counted at most once.
-/
import TameProofs.Cyclic
import TameProofs.Mono

namespace Tame

/-! ### Sums over lists -/

theorem listSum_nil {α : Type} (w : α → Nat) : listSum [] w = 0 := rfl

theorem listSum_cons {α : Type} (x : α) (xs : List α) (w : α → Nat) :
    listSum (x :: xs) w = w x + listSum xs w := by simp [listSum]

theorem listSum_zero {α : Type} (xs : List α) : listSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [listSum_cons, ih]

theorem listSum_add {α : Type} (xs : List α) (a b : α → Nat) :
    listSum xs (fun x => a x + b x) = listSum xs a + listSum xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listSum_cons, ih]; omega

theorem listSum_le {α : Type} {xs : List α} {a b : α → Nat} (h : ∀ x ∈ xs, a x ≤ b x) :
    listSum xs a ≤ listSum xs b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [listSum_cons]; omega

theorem listSum_congr {α : Type} {xs : List α} {a b : α → Nat} (h : ∀ x ∈ xs, a x = b x) :
    listSum xs a = listSum xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem listSum_perm {α : Type} {xs ys : List α} (w : α → Nat) (h : xs.Perm ys) :
    listSum xs w = listSum ys w := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listSum_cons, ih]
  | swap x y l => simp only [listSum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listSum_ite {α : Type} (c : α → Bool) (a : Nat) (xs : List α) :
    listSum xs (fun x => if c x = true then a else 0) = (xs.filter c).length * a := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    rw [listSum_cons, ih]
    cases h : c x
    · simp [h]
    · simp [h, Nat.succ_mul]; omega

/-! ### The vertices that give the excess -/

/-- The vertices that are close to `v`: its neighbours, and the opposite vertices of the
quadrilaterals at `v`. -/
def closeList (g : Graph) (v : Nat) : List Nat :=
  (g.facesAt v).flatMap (fun f =>
    if f.vertices.length = 4 then [nextVertex f v, nextVertices f 2 v] else [nextVertex f v])

theorem deleteAround_eq (g : Graph) (v : Nat) (ps : List (Nat × Nat)) :
    deleteAround g v ps = removeKeyList (closeList g v) ps := rfl

theorem mem_removeKeyList {α β : Type} [DecidableEq α] {ws : List α} {ps : List (α × β)}
    {p : α × β} : p ∈ removeKeyList ws ps ↔ p ∈ ps ∧ p.1 ∉ ws := by
  induction ws with
  | nil => simp [removeKeyList]
  | cons w ws ih =>
    simp only [removeKeyList, removeKey, List.mem_filter, ih, List.mem_cons, decide_eq_true_eq]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun h => h.elim (fun e => h3 e.symm) h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun e => h2 (Or.inl e.symm)⟩

theorem ExcessNotAtRec_witness (g : Graph) : ∀ (n : Nat) (ps : List (Nat × Nat)), ps.length ≤ n →
    ∃ S : List (Nat × Nat), S.Sublist ps ∧ S.Pairwise (fun p q => q.1 ∉ closeList g p.1) ∧
      ExcessNotAtRec ps g = listSum S Prod.snd := by
  intro n
  induction n with
  | zero =>
    intro ps hn
    have : ps = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    subst this
    exact ⟨[], List.Sublist.refl _, List.Pairwise.nil, by simp [ExcessNotAtRec, listSum]⟩
  | succ m ih =>
    intro ps hn
    match ps, hn with
    | [], _ =>
      exact ⟨[], List.Sublist.refl _, List.Pairwise.nil, by simp [ExcessNotAtRec, listSum]⟩
    | (x, y) :: ps, hn =>
      have hlen : ps.length ≤ m := by simpa using hn
      obtain ⟨S1, hs1, hp1, he1⟩ := ih ps hlen
      obtain ⟨S2, hs2, hp2, he2⟩ :=
        ih (deleteAround g x ps) (Nat.le_trans (length_deleteAround g x ps) hlen)
      rw [ExcessNotAtRec.eq_2]
      by_cases hc : y + ExcessNotAtRec (deleteAround g x ps) g ≤ ExcessNotAtRec ps g
      · exact ⟨S1, hs1.cons _, hp1, by rw [Nat.max_eq_left hc, he1]⟩
      · refine ⟨(x, y) :: S2, (hs2.trans (removeKeyList_sublist_self _ _)).cons_cons _, ?_, ?_⟩
        · refine List.pairwise_cons.2 ⟨fun q hq => ?_, hp2⟩
          exact (mem_removeKeyList.1 (hs2.subset hq)).2
        · rw [Nat.max_eq_right (by omega), he2, listSum_cons]

theorem ExcessNotAt_witness (g : Graph) :
    ∃ V : List Nat, V.Sublist g.vertices ∧ V.Pairwise (fun u v => v ∉ closeList g u) ∧
      ExcessNotAt g none = listSum V (ExcessAt g) := by
  obtain ⟨S, hs, hp, he⟩ := ExcessNotAtRec_witness g _ (ExcessTable g g.vertices) (Nat.le_refl _)
  have hs' := hs
  unfold ExcessTable at hs'
  obtain ⟨V, hV, rfl⟩ := List.sublist_map_iff.1 hs'
  refine ⟨V, hV.trans List.filter_sublist, ?_, ?_⟩
  · simpa [List.pairwise_map] using hp
  · show ExcessNotAtRec (ExcessTable g g.vertices) g = _
    rw [he]
    simp [listSum, Function.comp_def]

/-- A triangle or quadrilateral has at most one vertex in `V`. -/
theorem separated_small {g : Graph} (hi : Inv g) {V : List Nat} (hV : V.Sublist g.vertices)
    (hp : V.Pairwise (fun u v => v ∉ closeList g u)) {f : Face} (hf : f ∈ g.faces)
    (h4 : f.vertices.length ≤ 4) :
    (V.filter (fun v => decide (v ∈ f.vertices))).length ≤ 1 := by
  match hW : V.filter (fun v => decide (v ∈ f.vertices)) with
  | [] => simp
  | [_] => simp
  | u :: v :: W =>
    exfalso
    have hsub : (u :: v :: W).Sublist V := hW ▸ List.filter_sublist
    have hmem : ∀ x ∈ u :: v :: W, x ∈ f.vertices := fun x hx => by
      have := (List.mem_filter.1 (hW ▸ hx)).2
      simpa using this
    have hu := hmem u (by simp)
    have hv := hmem v (by simp)
    have hVn : V.Nodup := by
      unfold Graph.vertices at hV
      exact List.Nodup.sublist hV List.nodup_range
    have hnd : (u :: v :: W).Nodup := List.Nodup.sublist hsub hVn
    have huv : u ≠ v := by
      intro e
      simp [e] at hnd
    have hpw := List.Pairwise.sublist hsub hp
    have hnc : v ∉ closeList g u := (List.pairwise_cons.1 hpw).1 v (by simp)
    have hun : u < g.countVertices := by
      have := hV.subset (hsub.subset (List.mem_cons_self : u ∈ u :: v :: W))
      simpa [Graph.vertices] using this
    obtain ⟨h3, hn⟩ := hi.faces_ok f hf
    have hat : ∀ f' ∈ g.faces, u ∈ f'.vertices → f' ∈ g.facesAt u := fun f' hf' hu' =>
      (hi.facesAt u hun).mem_iff.2 (List.mem_filter.2 ⟨hf', by simpa using hu'⟩)
    have key : ∀ f' ∈ g.faces, u ∈ f'.vertices → nextVertex f' u ∈ closeList g u :=
      fun f' hf' hu' => List.mem_flatMap.2 ⟨f', hat f' hf' hu', by split <;> simp⟩
    rcases small_face_cases hn h3 h4 hu hv huv with e | ⟨e4, e⟩ | e
    · exact hnc (e ▸ key f hf hu)
    · exact hnc (List.mem_flatMap.2 ⟨f, hat f hf hu, by simp [e4, e]⟩)
    · obtain ⟨f', hf', hu', e'⟩ := hi.sym v u ⟨f, hf, hv, e⟩
      exact hnc (e' ▸ key f' hf' hu')

/-! ### Counting the faces at a vertex -/

theorem count_tri_quad : ∀ (F : List Face),
    (∀ f ∈ F, f.final = true ∧ (f.vertices.length = 3 ∨ f.vertices.length = 4)) →
    listSum F (fun f => squanderFace f.vertices.length) =
      2058 * (F.filter (fun f => f.final && f.vertices.length == 4)).length := by
  intro F
  induction F with
  | nil => intro _; rfl
  | cons f F ih =>
    intro h
    have ih' := ih (fun f' hf' => h f' (List.mem_cons_of_mem _ hf'))
    obtain ⟨hfin, h34⟩ := h f List.mem_cons_self
    rw [listSum_cons, ih']
    rcases h34 with e | e
    · simp [hfin, e, squanderFace]
    · simp [hfin, e, squanderFace]; omega

theorem count_tqe : ∀ (F : List Face), (∀ f ∈ F, f.final = true ∧ 3 ≤ f.vertices.length) →
    F.length = (F.filter (fun f => f.final && f.vertices.length == 3)).length +
      (F.filter (fun f => f.final && f.vertices.length == 4)).length +
      (F.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length := by
  intro F
  induction F with
  | nil => intro _; rfl
  | cons f F ih =>
    intro h
    have ih' := ih (fun f' hf' => h f' (List.mem_cons_of_mem _ hf'))
    obtain ⟨hfin, h3⟩ := h f List.mem_cons_self
    by_cases e3 : f.vertices.length = 3
    · simp [hfin, e3]; omega
    · by_cases e4 : f.vertices.length = 4
      · simp [hfin, e4]; omega
      · have h5 : 5 ≤ f.vertices.length := by omega
        simp [hfin, e3, e4, h5]; omega

theorem excess_eq : ∀ t, t < 8 → ∀ q, q < 8 → t + q ≤ 7 →
    excessAtType t q 0 + q * 2058 = squanderVertex t q := by decide

theorem final_faces {g : Graph} (hf : g.final = true) : ∀ f ∈ g.faces, f.final = true := by
  intro f hmem
  unfold Graph.final Graph.nonFinals at hf
  have := List.filter_eq_nil_iff.1 (List.isEmpty_iff.1 hf) f hmem
  simpa using this

/-- The excess at a vertex is at most the slack of the triangles and quadrilaterals at it. -/
theorem excessAt_le {g : Graph} (hi : Inv g) (hf : g.final = true) (ht : tame g) {w : Face → Nat}
    (ha : admissible w g) {v : Nat} (hv : v < g.countVertices) :
    ExcessAt g v ≤ listSum ((g.facesAt v).filter (fun f => decide (f.vertices.length ≤ 4)))
      (fun f => w f - squanderFace f.vertices.length) := by
  have hfin := final_faces hf
  have hF : ∀ f ∈ g.facesAt v, f ∈ g.faces := fun f h =>
    (List.mem_filter.1 ((hi.facesAt v hv).mem_iff.1 h)).1
  have hFf : ∀ f ∈ g.facesAt v, f.final = true ∧ 3 ≤ f.vertices.length := fun f h =>
    ⟨hfin f (hF f h), (hi.faces_ok f (hF f h)).1⟩
  have hvm : v ∈ g.vertices := by simp [Graph.vertices, hv]
  obtain ⟨_, _, _, h11b, h12, _⟩ := ht
  have hfv : g.finalVertex v = true := by
    simp only [Graph.finalVertex, List.all_eq_true]
    exact fun f h => (hFf f h).1
  have hE : ExcessAt g v = excessAtType (g.tri v) (g.quad v) (g.except v) := by
    simp [ExcessAt, hfv]
  have hdeg : g.degree v = g.tri v + g.quad v + g.except v := count_tqe _ hFf
  have h6 := h11b v hvm
  by_cases he : g.except v = 0
  · have hsm : ∀ f ∈ g.facesAt v, f.vertices.length = 3 ∨ f.vertices.length = 4 := by
      intro f h
      by_cases h5 : 5 ≤ f.vertices.length
      · exfalso
        have hm : f ∈ (g.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length)) :=
          List.mem_filter.2 ⟨h, by simp [(hFf f h).1, h5]⟩
        unfold Graph.except at he
        rw [List.length_eq_zero_iff.1 he] at hm
        cases hm
      · have := (hFf f h).2
        omega
    have hfilt : (g.facesAt v).filter (fun f => decide (f.vertices.length ≤ 4)) = g.facesAt v :=
      List.filter_eq_self.2 (fun f h => by have := hsm f h; simp; omega)
    rw [hfilt]
    have hd : listSum (g.facesAt v) (fun f => squanderFace f.vertices.length) = 2058 * g.quad v :=
      count_tri_quad _ (fun f h => ⟨(hFf f h).1, hsm f h⟩)
    have hsplit : listSum (g.facesAt v) (fun f => w f - squanderFace f.vertices.length) +
        listSum (g.facesAt v) (fun f => squanderFace f.vertices.length) =
        listSum (g.facesAt v) w := by
      rw [← listSum_add]
      exact listSum_congr (fun f h => Nat.sub_add_cancel (ha.1 f (hF f h)))
    have hb := ha.2.1 v hvm he
    have h7 : g.tri v + g.quad v ≤ 7 := by
      simp only [he, ite_true] at h6
      omega
    have := excess_eq (g.tri v) (by omega) (g.quad v) (by omega) h7
    rw [hE, he]
    omega
  · rw [hE]
    unfold excessAtType
    simp only [he, ite_false]
    split
    · exact Nat.zero_le _
    · have hd6 : g.degree v = 6 := by omega
      have hty := h12 v hvm ⟨he, hd6⟩
      have hty' := hty
      simp only [Graph.vertextype, Prod.mk.injEq] at hty'
      obtain ⟨e1, e2, e3⟩ := hty'
      simp only [e1, ite_true]
      refine Nat.le_trans (ha.2.2 v hvm hty) ?_
      have e : (g.facesAt v).filter (fun f => f.vertices.length == 3) =
          ((g.facesAt v).filter (fun f => decide (f.vertices.length ≤ 4))).filter
            (fun f => f.vertices.length == 3) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro f _
        by_cases h : f.vertices.length = 3 <;> simp [h]
      rw [e]
      refine Nat.le_trans (Nat.le_of_eq (listSum_congr ?_)) (listSum_sublist _ List.filter_sublist)
      intro f hf'
      have : f.vertices.length = 3 := by simpa using (List.mem_filter.1 hf').2
      simp [this, squanderFace]

/-- Each face is counted at most once. -/
theorem double_count (s : Face → Nat) (c : Face → Bool) (V : List Nat) : ∀ L : List Face,
    (∀ f ∈ L, c f = true → (V.filter (fun v => decide (v ∈ f.vertices))).length ≤ 1) →
    listSum V (fun v => listSum ((L.filter (fun f => decide (v ∈ f.vertices))).filter c) s) ≤
      listSum L s := by
  intro L
  induction L with
  | nil => intro _; simp [listSum_nil, listSum_zero]
  | cons f L ih =>
    intro h
    have ih' := ih (fun f' hf' => h f' (List.mem_cons_of_mem _ hf'))
    have e : ∀ v, listSum (((f :: L).filter (fun f => decide (v ∈ f.vertices))).filter c) s =
        (if (decide (v ∈ f.vertices) && c f) = true then s f else 0) +
          listSum ((L.filter (fun f => decide (v ∈ f.vertices))).filter c) s := by
      intro v
      by_cases h1 : v ∈ f.vertices <;> cases h2 : c f <;>
        simp [h1, h2, listSum_cons]
    rw [listSum_congr (fun v _ => e v), listSum_add, listSum_ite, listSum_cons]
    have : (V.filter (fun v => decide (v ∈ f.vertices) && c f)).length * s f ≤ s f := by
      cases h2 : c f
      · have e0 : V.filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 (fun _ _ => by simp)
        simp [e0]
      · have := h f List.mem_cons_self h2
        simp only [Bool.and_true]
        exact Nat.le_trans (Nat.mul_le_mul_right _ this) (by simp)
    omega

/-- `total_weight_lowerbound`. -/
theorem total_weight_lowerbound {g : Graph} {w : Face → Nat} (hi : Inv g) (hf : g.final = true)
    (ht : tame g) (ha : admissible w g) (_hw : listSum g.faces w < squanderTarget) :
    squanderLowerBound g ≤ listSum g.faces w := by
  obtain ⟨V, hV, hp, he⟩ := ExcessNotAt_witness g
  have hfin : g.finals = g.faces :=
    List.filter_eq_self.2 (fun f h => final_faces hf f h)
  unfold squanderLowerBound faceSquanderLowerBound
  rw [hfin, he]
  have hVn : ∀ v ∈ V, v < g.countVertices := fun v hv => by
    simpa [Graph.vertices] using hV.subset hv
  have h1 : listSum V (ExcessAt g) ≤ listSum V (fun v =>
      listSum ((g.facesAt v).filter (fun f => decide (f.vertices.length ≤ 4)))
        (fun f => w f - squanderFace f.vertices.length)) :=
    listSum_le (fun v hv => excessAt_le hi hf ht ha (hVn v hv))
  have h2 : listSum V (fun v =>
      listSum ((g.facesAt v).filter (fun f => decide (f.vertices.length ≤ 4)))
        (fun f => w f - squanderFace f.vertices.length)) =
      listSum V (fun v => listSum ((g.faces.filter (fun f => decide (v ∈ f.vertices))).filter
        (fun f => decide (f.vertices.length ≤ 4))) (fun f => w f - squanderFace f.vertices.length)) :=
    listSum_congr (fun v hv => listSum_perm _ ((hi.facesAt v (hVn v hv)).filter _))
  have h3 := double_count (fun f => w f - squanderFace f.vertices.length)
    (fun f => decide (f.vertices.length ≤ 4)) V g.faces
    (fun f hf' hc => separated_small hi hV hp hf' (by simpa using hc))
  have h4 : listSum g.faces (fun f => w f - squanderFace f.vertices.length) +
      listSum g.faces (fun f => squanderFace f.vertices.length) = listSum g.faces w := by
    rw [← listSum_add]
    exact listSum_congr (fun f h => Nat.sub_add_cancel (ha.1 f h))
  omega

end Tame
