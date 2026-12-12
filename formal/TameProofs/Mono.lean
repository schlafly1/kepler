/-
Monotonicity of the pruning tests along the enumeration: a graph that fails one of the tests
`tame10ub`, `tame11b`, `squanderLowerBound g < squanderTarget` has only successors that fail one.

This is `inv_notame` of `GeneratorProps.thy`.  The proof here is more direct than the Isabelle one:
it needs of the invariant only that the list of face lists has one entry for each vertex.
-/
import KeplerTame.MaxGon
import TameProofs.Invariants

namespace Tame

/-! ### Steps of the enumeration -/

theorem minimalFace_mem {fs : List Face} (h : fs ≠ []) : minimalFace fs ∈ fs := by
  simpa [minimalFace] using minimal_mem (fun f : Face => f.vertices.length) fs h

theorem nextPlane_cases {p : Nat} {g g' : Graph} (h : g' ∈ nextPlane p g) :
    g.nonFinals ≠ [] ∧ ∃ i, 3 ≤ i ∧ i ≤ maxGon p ∧
      g' ∈ generatePolygon i (minimalVertex g (minimalFace g.nonFinals))
        (minimalFace g.nonFinals) g := by
  unfold nextPlane at h
  by_cases hfs : g.nonFinals.isEmpty = true
  · simp [hfs] at h
  · simp only [hfs] at h
    have hne : g.nonFinals ≠ [] := by intro h; rw [h] at hfs; exact hfs rfl
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.1 h
    simp only [upt, List.mem_range'_1] at hi
    exact ⟨hne, i, hi.1, by omega, hg⟩

theorem generatePolygon_cases {n v : Nat} {f : Face} {g g' : Graph}
    (h : g' ∈ generatePolygon n v f g) :
    ∃ is ∈ enumerator n f.vertices.length, containsDuplicateEdge g f v is = false ∧
      g' = subdivFace g f (indexToVertexList f v is) := by
  unfold generatePolygon at h
  obtain ⟨vs, hvs, rfl⟩ := List.mem_map.1 h
  obtain ⟨is, his, rfl⟩ := List.mem_map.1 hvs
  obtain ⟨h1, h2⟩ := List.mem_filter.1 his
  exact ⟨is, h1, by simpa using h2, rfl⟩

theorem nonFinals_final {g : Graph} {f : Face} (h : f ∈ g.nonFinals) : f.final = false := by
  simpa [Graph.nonFinals] using (List.mem_filter.1 h).2

theorem nonFinals_mem {g : Graph} {f : Face} (h : f ∈ g.nonFinals) : f ∈ g.faces :=
  (List.mem_filter.1 h).1

/-! ### Lists of faces -/

/-- `ys` is obtained from `xs` by replacing nonfinal faces. -/
def QF (xs ys : List Face) : Prop :=
  xs.length ≤ ys.length ∧
    (xs.filter (fun f => f.final)).Sublist (ys.filter (fun f => f.final)) ∧
    ((∀ f ∈ xs, f.final = true) → ys = xs)

theorem QF.refl (xs : List Face) : QF xs xs := ⟨Nat.le_refl _, List.Sublist.refl _, fun _ => rfl⟩

theorem QF.trans {xs ys zs : List Face} (h1 : QF xs ys) (h2 : QF ys zs) : QF xs zs :=
  ⟨Nat.le_trans h1.1 h2.1, h1.2.1.trans h2.2.1, fun h => by
    have e := h1.2.2 h
    subst e
    exact h2.2.2 h⟩

theorem QF_replace {f : Face} (hf : f.final = false) {fs : List Face} (hfs : fs ≠ []) :
    ∀ xs : List Face, QF xs (replace f fs xs) := by
  intro xs
  induction xs with
  | nil => exact QF.refl _
  | cons z zs ih =>
    unfold replace
    split
    · rename_i hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < fs.length := List.length_pos_iff.2 hfs
        simp only [List.length_cons, List.length_append]
        omega
      · simp only [List.filter_cons, hf, List.filter_append]
        exact List.sublist_append_right _ _
      · intro h
        have := h z List.mem_cons_self
        rw [hf] at this
        cases this
    · refine ⟨?_, ?_, ?_⟩
      · simpa using ih.1
      · simp only [List.filter_cons]
        split
        · exact ih.2.1.cons_cons _
        · exact ih.2.1
      · intro h
        rw [ih.2.2 (fun f hf => h f (List.mem_cons_of_mem _ hf))]

theorem mapAt_length {α : Type} [Inhabited α] (h : α → α) :
    ∀ (ns : List Nat) (as : List α), (mapAt ns h as).length = as.length := by
  intro ns
  induction ns with
  | nil => intro as; rfl
  | cons n ns ih =>
    intro as
    unfold mapAt
    split
    · rw [ih]; simp
    · exact ih as

theorem mapAt_rel {α : Type} [Inhabited α] {Q : α → α → Prop} (hrefl : ∀ x, Q x x)
    (htrans : ∀ x y z, Q x y → Q y z → Q x z) {h : α → α} (hQ : ∀ x, Q x (h x)) (d : α) :
    ∀ (ns : List Nat) (as : List α) (i : Nat), Q (as.getD i d) ((mapAt ns h as).getD i d) := by
  intro ns
  induction ns with
  | nil => intro as i; exact hrefl _
  | cons n ns ih =>
    intro as i
    unfold mapAt
    split
    · rename_i hn
      refine htrans _ _ _ ?_ (ih _ i)
      by_cases hi : i = n
      · subst hi
        have e1 : (as.set i (h (as.getD i default))).getD i d = h (as.getD i default) := by
          simp [List.getD_eq_getElem?_getD, hn]
        have e2 : as.getD i default = as.getD i d := by
          simp [List.getD_eq_getElem?_getD, hn]
        rw [e1, e2]
        exact hQ _
      · have e1 : (as.set n (h (as.getD n default))).getD i d = as.getD i d := by
          simp [List.getD_eq_getElem?_getD, Ne.symm hi]
        rw [e1]
        exact hrefl _
    · exact ih as i

/-! ### Graphs -/

/-- `g'` extends `g`: no vertex is lost and at each vertex of `g` only nonfinal faces are
replaced. -/
structure GExt (g g' : Graph) : Prop where
  count : g.countVertices ≤ g'.countVertices
  len : g.faceListAt.length ≤ g'.faceListAt.length
  faces : ∀ v, v < g.faceListAt.length → QF (g.facesAt v) (g'.facesAt v)
  finals : g.finals.Sublist g'.finals

theorem GExt.refl (g : Graph) : GExt g g :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => QF.refl _, List.Sublist.refl _⟩

theorem GExt.trans {g g' g'' : Graph} (h1 : GExt g g') (h2 : GExt g' g'') : GExt g g'' :=
  ⟨Nat.le_trans h1.count h2.count, Nat.le_trans h1.len h2.len,
    fun v hv => (h1.faces v hv).trans (h2.faces v (Nat.lt_of_lt_of_le hv h1.len)),
    h1.finals.trans h2.finals⟩

theorem GExt_makeFaceFinal {f : Face} (hf : f.final = false) (g : Graph) :
    GExt g (makeFaceFinal f g) := by
  refine ⟨Nat.le_refl _, by simp [makeFaceFinal], fun v hv => ?_, ?_⟩
  · have : (makeFaceFinal f g).facesAt v = replace f [f.setFinal] (g.facesAt v) := by
      simp [makeFaceFinal, Graph.facesAt, makeFaceFinalFaceList, List.getD_eq_getElem?_getD, hv]
    rw [this]
    exact QF_replace hf (by simp) _
  · exact (QF_replace hf (fs := [f.setFinal]) (by simp) g.faces).2.1

theorem GExt_splitFace {f : Face} (hf : f.final = false) (g : Graph) (u v : Nat) (ws : List Nat) :
    GExt g (splitFace g u v f ws).2.2 := by
  have hq : ∀ (fs : List Face), fs ≠ [] → ∀ (ns : List Nat) (as : List (List Face)) (i : Nat),
      QF (as.getD i []) ((replacefacesAt ns f fs as).getD i []) := fun fs hfs ns as i =>
    mapAt_rel QF.refl (fun _ _ _ => QF.trans) (fun x => QF_replace hf hfs x) [] ns as i
  refine ⟨by simp [splitFace], by simp [splitFace, replacefacesAt, mapAt_length], fun i hi => ?_, ?_⟩
  · simp only [splitFace, Graph.facesAt]
    have key : ∀ (A B : List (List Face)), i < A.length → (A ++ B).getD i [] = A.getD i [] := by
      intro A B h
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    rw [key _ _ (by simpa [replacefacesAt, mapAt_length] using hi)]
    exact (((hq _ (by simp) _ _ i).trans (hq _ (by simp) _ _ i)).trans
      (hq _ (by simp) _ _ i)).trans (hq _ (by simp) _ _ i)
  · simp only [splitFace, Graph.finals, List.filter_append]
    exact ((QF_replace hf (fs := [(split_face f u v ws).2]) (by simp) g.faces).2.1).trans
      (List.sublist_append_left _ _)

theorem GExt_subdivFace' : ∀ (vos : List (Option Nat)) (g : Graph) (f : Face) (u n : Nat),
    f.final = false → GExt g (subdivFace' g f u n vos) := by
  intro vos
  induction vos with
  | nil => intro g f u n hf; exact GExt_makeFaceFinal hf g
  | cons vo vos ih =>
    intro g f u n hf
    cases vo with
    | none => exact ih g f u (n + 1) hf
    | some v =>
      simp only [subdivFace']
      split
      · exact ih g f v 0 hf
      · exact (GExt_splitFace hf g u v _).trans
          (ih _ _ v 0 (splitFace_snd_nonfinal g u v f _))

theorem GExt_nextPlane {p : Nat} {g g' : Graph} (h : g' ∈ nextPlane p g) : GExt g g' := by
  obtain ⟨hne, i, _, _, hg⟩ := nextPlane_cases h
  obtain ⟨is, _, _, rfl⟩ := generatePolygon_cases hg
  exact GExt_subdivFace' _ g _ _ 0 (nonFinals_final (minimalFace_mem hne))

/-! ### Consequences -/

theorem filter_final_and (c : Face → Bool) (xs : List Face) :
    xs.filter (fun f => f.final && c f) = (xs.filter (fun f => f.final)).filter c := by
  rw [List.filter_filter]
  congr 1
  funext f
  exact Bool.and_comm _ _

theorem QF.count_le {xs ys : List Face} (h : QF xs ys) (c : Face → Bool) :
    (xs.filter (fun f => f.final && c f)).length ≤ (ys.filter (fun f => f.final && c f)).length := by
  rw [filter_final_and, filter_final_and]
  exact (h.2.1.filter c).length_le

theorem GExt.degree_le {g g' : Graph} (h : GExt g g') {v : Nat} (hv : v < g.faceListAt.length) :
    g.degree v ≤ g'.degree v := (h.faces v hv).1

theorem GExt.except_le {g g' : Graph} (h : GExt g g') {v : Nat} (hv : v < g.faceListAt.length) :
    g.except v ≤ g'.except v := (h.faces v hv).count_le _

theorem GExt.facesAt_eq {g g' : Graph} (h : GExt g g') {v : Nat} (hv : v < g.faceListAt.length)
    (hf : g.finalVertex v = true) : g'.facesAt v = g.facesAt v :=
  (h.faces v hv).2.2 (by simpa [Graph.finalVertex] using hf)

theorem ExcessAt_congr {g g' : Graph} {v : Nat} (h : g'.facesAt v = g.facesAt v) :
    ExcessAt g' v = ExcessAt g v := by
  simp [ExcessAt, Graph.finalVertex, Graph.tri, Graph.quad, Graph.except, h]

theorem deleteAround_congr {g g' : Graph} {v : Nat} (h : g'.facesAt v = g.facesAt v)
    (ps : List (Nat × Nat)) : deleteAround g v ps = deleteAround g' v ps := by
  simp [deleteAround, h]

theorem ExcessAt_pos_final {g : Graph} {v : Nat} (h : 0 < ExcessAt g v) :
    g.finalVertex v = true := by
  unfold ExcessAt at h
  cases hf : g.finalVertex v
  · simp [hf] at h
  · rfl

theorem listSum_sublist {α : Type} (w : α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    listSum xs w ≤ listSum ys w := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [listSum, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons a _ ih => simp only [listSum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem ExcessTable_sublist {g g' : Graph} :
    ∀ (l : List Nat), (∀ v ∈ l, 0 < ExcessAt g v → ExcessAt g' v = ExcessAt g v) →
      (ExcessTable g l).Sublist (ExcessTable g' l) := by
  intro l
  induction l with
  | nil => intro _; exact List.Sublist.refl _
  | cons v vs ih =>
    intro h
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    unfold ExcessTable at ih' ⊢
    by_cases hv : 0 < ExcessAt g v
    · have e := h v List.mem_cons_self hv
      have hv' : 0 < ExcessAt g' v := by rw [e]; exact hv
      simp only [List.filter_cons, hv, decide_true, ite_true, List.map_cons, e]
      exact ih'.cons_cons _
    · by_cases hv' : 0 < ExcessAt g' v
      · simp only [List.filter_cons, hv, hv', decide_false, decide_true, ite_true, List.map_cons]
        exact ih'.cons _
      · simp only [List.filter_cons, hv, hv', decide_false]
        exact ih'

theorem removeKeyList_sublist_self {α β : Type} [DecidableEq α] (ws : List α) (ps : List (α × β)) :
    (removeKeyList ws ps).Sublist ps := by
  induction ws with
  | nil => exact List.Sublist.refl _
  | cons w ws ih => exact (List.filter_sublist).trans ih

theorem removeKeyList_sublist {α β : Type} [DecidableEq α] (ws : List α) {ps qs : List (α × β)}
    (h : ps.Sublist qs) : (removeKeyList ws ps).Sublist (removeKeyList ws qs) := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact ih.filter _

theorem ExcessNotAtRec_mono (g g' : Graph) : ∀ (n : Nat) (ps ps' : List (Nat × Nat)),
    ps'.length ≤ n → ps.Sublist ps' →
    (∀ p ∈ ps, ∀ l, deleteAround g p.1 l = deleteAround g' p.1 l) →
    ExcessNotAtRec ps g ≤ ExcessNotAtRec ps' g' := by
  intro n
  induction n with
  | zero =>
    intro ps ps' hn hs _
    have : ps' = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    subst this
    have : ps = [] := List.eq_nil_of_sublist_nil hs
    subst this
    simp [ExcessNotAtRec]
  | succ m ih =>
    intro ps ps' hn hs hd
    cases hs with
    | slnil => simp [ExcessNotAtRec]
    | @cons _ qs q hs' =>
      obtain ⟨x, y⟩ := q
      have h1 := ih ps qs (by simpa using hn) hs' hd
      rw [ExcessNotAtRec.eq_2]
      exact Nat.le_trans h1 (Nat.le_max_left _ _)
    | @cons_cons ps0 qs q hs' =>
      obtain ⟨x, y⟩ := q
      have hlen : qs.length ≤ m := by simpa using hn
      have h1 := ih ps0 qs hlen hs' (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      have e := hd (x, y) List.mem_cons_self ps0
      have h2 := ih (deleteAround g x ps0) (deleteAround g' x qs)
        (Nat.le_trans (length_deleteAround g' x qs) hlen)
        (by rw [e]; exact removeKeyList_sublist _ hs')
        (fun p hp => hd p (List.mem_cons_of_mem _ ((removeKeyList_sublist_self _ _).subset hp)))
      rw [ExcessNotAtRec.eq_2, ExcessNotAtRec.eq_2]
      exact Nat.max_le.2 ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
        Nat.le_trans (Nat.add_le_add_left h2 y) (Nat.le_max_right _ _)⟩

theorem GExt.ExcessNotAt_le {g g' : Graph} (h : GExt g g')
    (hl : g.faceListAt.length = g.countVertices) : ExcessNotAt g none ≤ ExcessNotAt g' none := by
  have hfe : ∀ v, v < g.countVertices → 0 < ExcessAt g v → g'.facesAt v = g.facesAt v :=
    fun v hv hp => h.facesAt_eq (hl ▸ hv) (ExcessAt_pos_final hp)
  have hsub : (ExcessTable g g.vertices).Sublist (ExcessTable g' g'.vertices) := by
    have e : g'.vertices = g.vertices ++
        (List.range (g'.countVertices - g.countVertices)).map (g.countVertices + ·) := by
      unfold Graph.vertices
      rw [← List.range_add]
      congr 1
      have := h.count
      omega
    rw [e]
    have : ExcessTable g' (g.vertices ++
        (List.range (g'.countVertices - g.countVertices)).map (g.countVertices + ·)) =
        ExcessTable g' g.vertices ++ ExcessTable g'
          ((List.range (g'.countVertices - g.countVertices)).map (g.countVertices + ·)) := by
      simp [ExcessTable]
    rw [this]
    exact (ExcessTable_sublist g.vertices (fun v hv hp =>
      ExcessAt_congr (hfe v (by simpa [Graph.vertices] using hv) hp))).trans
      (List.sublist_append_left _ _)
  show ExcessNotAtRec (ExcessTable g g.vertices) g ≤ ExcessNotAtRec (ExcessTable g' g'.vertices) g'
  refine ExcessNotAtRec_mono g g' _ _ _ (Nat.le_refl _) hsub ?_
  intro p hp l
  unfold ExcessTable at hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hv1, hv2⟩ := List.mem_filter.1 hv
  exact deleteAround_congr (hfe v (by simpa [Graph.vertices] using hv1) (by simpa using hv2)) l

theorem GExt.squanderLowerBound_le {g g' : Graph} (h : GExt g g')
    (hl : g.faceListAt.length = g.countVertices) :
    squanderLowerBound g ≤ squanderLowerBound g' := by
  unfold squanderLowerBound faceSquanderLowerBound
  have := listSum_sublist (fun f : Face => squanderFace f.vertices.length) h.finals
  have := h.ExcessNotAt_le hl
  omega

theorem GExt.notame7 {g g' : Graph} (h : GExt g g') (hl : g.faceListAt.length = g.countVertices)
    (hn : notame7 g) : notame7 g' := by
  intro ⟨h10, h11, h13⟩
  apply hn
  refine ⟨Nat.le_trans h.count h10, fun v hv => ?_,
    Nat.lt_of_le_of_lt (h.squanderLowerBound_le hl) h13⟩
  have hv' : v < g.countVertices := by simpa [Graph.vertices] using hv
  have hd := h.degree_le (hl ▸ hv')
  have he := h.except_le (hl ▸ hv')
  have := h11 v (by simp only [Graph.vertices, List.mem_range]; exact Nat.lt_of_lt_of_le hv' h.count)
  split at this <;> split <;> omega

/-- `inv_notame`. -/
theorem notame7_nextPlane {p : Nat} {g g' : Graph} (h : g' ∈ nextPlane p g) (hi : Inv g)
    (hn : notame7 g) : notame7 g' :=
  (GExt_nextPlane h).notame7 hi.len hn

end Tame
