/-
Sample port, stage 21 of `linear_programming_results`: the list of faces with one face split by
a diagonal (`formal_lp/hypermap/ssreflect/list_hypermap_iso.vhl`, the definitions and the first
part of section `SplitListHyp`; the definitions `add_diag_list` and `split_list_list` of
`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`).

* `splitListFace`, `splitListHyp`, `listHypDiag`, `splitListList`, `addDiagList`;
* `splitListHyp_not_mem` (`d_not_in_dart_split_eq`), `splitListHyp_alt` (`split_list_hyp_alt`);
* `splitListHyp_long`, `splitListHyp_short` (`split_list_explicit`): the list, when the face
  of the dart has more than three darts, and when it has at most three;
* `darts_split_long`, `darts_split_short` (`darts_of_list_split`, `darts_of_list_split_same`);
* `elements_split` (`list_of_elements_split`);
* `goodList_split` (`good_list_split`).

Not Flyspeck's proofs.  The face `l` of the dart `d = (a, b)` is rotated to
`y :: a :: b :: c :: m`, and it is split to `[y, a, b]` and `y :: b :: c :: m`.
-/
import KeplerSample.Elllnyz
import KeplerSample.LpDefs

namespace Kepler.Sample
open Set Function

/-! ### Definitions -/

section defs
variable {β : Type*}

/-- `split_list_face`: `[1, 2, 3, 4, …, n]` gives `[[1, 2, 3], [1, 3, 4, …, n]]`. -/
def splitListFace (f : List β) : List (List β) :=
  if f.length ≤ 3 then [f] else [f.take 3, f.take 1 ++ f.drop 2]

open Classical in
/-- `split_list_hyp`. -/
noncomputable def splitListHyp : List (List β) → β × β → List (List β)
  | [], _ => []
  | f :: t, d =>
    if d ∈ listPairs f then
      splitListFace ((f.rotate ((listPairs f).idxOf d)).rotate (f.length - 1)) ++ t
    else f :: splitListHyp t d

/-- `list_hyp_diag`. -/
noncomputable def listHypDiag (L : List (List β)) (d : β × β) : β × β :=
  (d.2, (prevEl (findFace L d) d).1)

/-- `split_list_list`. -/
noncomputable def splitListList (L : List (List β)) (ds : List (β × β)) : List (List β) :=
  ds.foldr (fun d L => splitListHyp L d) L

/-- `add_diag_list`. -/
noncomputable def addDiagList (g : β × β → Space × Space) (V : Set Space) (E : Set (Set Space))
    (ds : List (β × β)) : Set (Set Space) :=
  ds.foldr (fun d E' => addDiag V E' (g d)) E

end defs

section
variable {β : Type*} [Inhabited β] {L : List (List β)} {d : β × β}

/-! ### Lists -/

omit [Inhabited β] in
theorem splitListFace_long (y a b c : β) (m : List β) :
    splitListFace (y :: a :: b :: c :: m) = [[y, a, b], y :: b :: c :: m] := by
  have h : ¬ (y :: a :: b :: c :: m).length ≤ 3 := by
    simp only [List.length_cons]
    omega
  unfold splitListFace
  simp only [h, ↓reduceIte]
  rfl

omit [Inhabited β] in
theorem splitListFace_short {f : List β} (h : f.length ≤ 3) : splitListFace f = [f] := by
  unfold splitListFace
  simp only [h, ↓reduceIte]

omit [Inhabited β] in
theorem listOfDarts_nil : listOfDarts ([] : List (List β)) = [] := rfl

omit [Inhabited β] in
theorem listOfDarts_cons (f : List β) (t : List (List β)) :
    listOfDarts (f :: t) = listPairs f ++ listOfDarts t := by
  simp [listOfDarts]

omit [Inhabited β] in
theorem listOfDarts_append (A B : List (List β)) :
    listOfDarts (A ++ B) = listOfDarts A ++ listOfDarts B := by
  simp [listOfDarts]

omit [Inhabited β] in
theorem listPairs_cons (x : β) (t : List β) : listPairs (x :: t) = (x :: t).zip (t ++ [x]) := by
  unfold listPairs
  rw [List.rotate_eq_drop_append_take (by simp)]
  rfl

omit [Inhabited β] in
theorem list_four {l : List β} (h : 3 < l.length) : ∃ y a b c m, l = y :: a :: b :: c :: m := by
  match l, h with
  | y :: a :: b :: c :: m, _ => exact ⟨y, a, b, c, m, rfl⟩
  | [], h => simp at h
  | [_], h => simp at h
  | [_, _], h => simp at h
  | [_, _, _], h => simp at h

/-- The darts of a rotated face. -/
theorem listPairs_rotate (l : List β) (n : ℕ) :
    listPairs (l.rotate n) = (listPairs l).rotate n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · have hpos : 0 < l.length := by omega
    have hl : l ≠ [] := List.length_pos_iff.1 hpos
    have hm : (i + n) % l.length < l.length := Nat.mod_lt _ hpos
    rw [listPairs_get (l := l.rotate n) (by rw [List.length_rotate]; exact hi),
      List.getElem?_rotate (by rw [listPairs_length]; exact hi), listPairs_length,
      listPairs_get hm]
    have hdiv : (((i + n) % l.length : ℕ) : ℤ) + l.length * (((i + n) / l.length : ℕ) : ℤ) =
        i + n := by exact_mod_cast Nat.mod_add_div (i + n) l.length
    have e : pr l (((i + n) % l.length : ℕ) : ℤ) = pr l ((i : ℤ) + n) :=
      pr_congr ⟨((i + n) / l.length : ℕ), by rw [← hdiv]; ring⟩
    rw [e]
    unfold pr
    rw [cyc_rotate hl, cyc_rotate hl]
    have e2 : (i : ℤ) + 1 + n = i + n + 1 := by ring
    rw [e2]
  · rw [List.getElem?_eq_none (by rw [listPairs_length, List.length_rotate]; omega),
      List.getElem?_eq_none (by rw [List.length_rotate, listPairs_length]; omega)]

open Classical in
/-- The rotation of the face of a dart `d` that `split_list_hyp` splits. -/
theorem split_rot {l : List β} (hd : d ∈ listPairs l) :
    ∃ j : ℤ, d = pr l j ∧
      ∀ i, cyc ((l.rotate ((listPairs l).idxOf d)).rotate (l.length - 1)) i =
        cyc l (i + j - 1) := by
  have hk0 : (listPairs l).idxOf d < (listPairs l).length := List.idxOf_lt_length_iff.2 hd
  have hk : (listPairs l).idxOf d < l.length := by
    rw [listPairs_length] at hk0
    exact hk0
  have hpos : 0 < l.length := by omega
  have hl : l ≠ [] := List.length_pos_iff.1 hpos
  have hl' : l.rotate ((listPairs l).idxOf d) ≠ [] := by
    intro hq
    exact hl (List.rotate_eq_nil_iff.1 hq)
  refine ⟨((listPairs l).idxOf d : ℕ), ?_, fun i => ?_⟩
  · have h1 := listPairs_get hk
    have h2 : (listPairs l)[(listPairs l).idxOf d]? = some d := by
      rw [List.getElem?_eq_getElem hk0, List.getElem_idxOf]
    exact Option.some.inj (h2.symm.trans h1)
  · rw [cyc_rotate hl', cyc_rotate hl]
    exact cyc_congr ⟨-1, by omega⟩

open Classical in
theorem split_face_long {l : List β} (hd : d ∈ listPairs l) (h3 : 3 < l.length) :
    ∃ (j : ℤ) (c : β) (m : List β), d = pr l j ∧
      (l.rotate ((listPairs l).idxOf d)).rotate (l.length - 1) =
        cyc l (j - 1) :: d.1 :: d.2 :: c :: m := by
  obtain ⟨j, hj, hc⟩ := split_rot hd
  have hlen : ((l.rotate ((listPairs l).idxOf d)).rotate (l.length - 1)).length = l.length := by
    rw [List.length_rotate, List.length_rotate]
  obtain ⟨y, a, b, c, m, hr⟩ := list_four (by rw [hlen]; exact h3)
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  rw [hr] at c0 c1 c2
  have e0 : cyc (y :: a :: b :: c :: m) 0 = y := by
    rw [cyc_idx (k := 0) (q := 0) (by simp) (by simp)]
    rfl
  have e1 : cyc (y :: a :: b :: c :: m) 1 = a := by
    rw [cyc_idx (k := 1) (q := 0) (by simp) (by simp)]
    rfl
  have e2 : cyc (y :: a :: b :: c :: m) 2 = b := by
    rw [cyc_idx (k := 2) (q := 0) (by simp) (by simp)]
    rfl
  have hy : y = cyc l (j - 1) := e0.symm.trans (c0.trans (congrArg (cyc l) (by ring)))
  have ha : a = d.1 := e1.symm.trans (c1.trans (by
    rw [hj]
    exact congrArg (cyc l) (by ring)))
  have hb : b = d.2 := e2.symm.trans (c2.trans (by
    rw [hj]
    exact congrArg (cyc l) (by ring)))
  refine ⟨j, c, m, hj, ?_⟩
  rw [hr, hy, ha, hb]

/-! ### The split list -/

/-- `d_not_in_dart_split_eq`. -/
theorem splitListHyp_not_mem (h : d ∉ listOfDarts L) : splitListHyp L d = L := by
  induction L with
  | nil => rfl
  | cons f t ih =>
    rw [listOfDarts_cons, List.mem_append] at h
    have h1 : d ∉ listPairs f := fun hm => h (Or.inl hm)
    have h2 : d ∉ listOfDarts t := fun hm => h (Or.inr hm)
    simp only [splitListHyp, h1, ↓reduceIte, ih h2]

open Classical in
/-- `split_list_hyp_alt`. -/
theorem splitListHyp_alt (h : d ∈ listOfDarts L) :
    ∃ L1 l L2, L = L1 ++ l :: L2 ∧ d ∈ listPairs l ∧ d ∉ listOfDarts L1 ∧
      splitListHyp L d = L1 ++
        splitListFace ((l.rotate ((listPairs l).idxOf d)).rotate (l.length - 1)) ++ L2 := by
  induction L with
  | nil => simp [listOfDarts] at h
  | cons f t ih =>
    by_cases h1 : d ∈ listPairs f
    · refine ⟨[], f, t, rfl, h1, by simp [listOfDarts], ?_⟩
      simp only [splitListHyp, h1, ↓reduceIte, List.nil_append]
    · have h2 : d ∈ listOfDarts t := by
        rw [listOfDarts_cons, List.mem_append] at h
        exact h.resolve_left h1
      obtain ⟨L1, l, L2, e, hm, hn, hs⟩ := ih h2
      refine ⟨f :: L1, l, L2, congrArg (f :: ·) e, hm, ?_, ?_⟩
      · rw [listOfDarts_cons, List.mem_append]
        exact fun hq => hq.elim h1 hn
      · simp only [splitListHyp, h1, ↓reduceIte, hs, List.cons_append, List.append_assoc]

/-- `split_list_explicit`: the split list, when the face of the dart has more than three
darts. -/
theorem splitListHyp_long (hg : GoodList L) (hd : d ∈ listOfDarts L)
    (h3 : 3 < (findFace L d).length) :
    ∃ L1 l L2 c m n, L = L1 ++ l :: L2 ∧
      l.rotate n = (listHypDiag L d).2 :: d.1 :: d.2 :: c :: m ∧
      splitListHyp L d = L1 ++
        [[(listHypDiag L d).2, d.1, d.2], (listHypDiag L d).2 :: d.2 :: c :: m] ++ L2 := by
  classical
  obtain ⟨L1, l, L2, e, hm, -, hs⟩ := splitListHyp_alt hd
  have hl : l ∈ L := by
    rw [e]
    simp
  have hne := hg.2.1 l hl
  obtain ⟨j0, hj0⟩ := (mem_listPairs hne).1 hm
  have hff : findFace L d = listPairs l := by
    rw [hj0]
    exact findFace_pr hg hl j0
  have h3' : 3 < l.length := by
    rw [hff, listPairs_length] at h3
    exact h3
  obtain ⟨j, c, m, hj, hr⟩ := split_face_long hm h3'
  have hp : prevEl (findFace L d) d = pr l (j - 1) := by
    rw [hff, hj]
    exact prevEl_pr hne (pairs_nodup hg hl) j
  have hy : (listHypDiag L d).2 = cyc l (j - 1) := congrArg Prod.fst hp
  refine ⟨L1, l, L2, c, m, (listPairs l).idxOf d + (l.length - 1), e, ?_, ?_⟩
  · rw [hy, ← hr]
    exact (List.rotate_rotate _ _ _).symm
  · rw [hs, hr, splitListFace_long, hy]

/-- The split list, when the face of the dart has at most three darts. -/
theorem splitListHyp_short (hg : GoodList L) (hd : d ∈ listOfDarts L)
    (h3 : (findFace L d).length ≤ 3) :
    ∃ L1 l L2 n, L = L1 ++ l :: L2 ∧ splitListHyp L d = L1 ++ l.rotate n :: L2 := by
  classical
  obtain ⟨L1, l, L2, e, hm, -, hs⟩ := splitListHyp_alt hd
  have hl : l ∈ L := by
    rw [e]
    simp
  have hne := hg.2.1 l hl
  obtain ⟨j0, hj0⟩ := (mem_listPairs hne).1 hm
  have hff : findFace L d = listPairs l := by
    rw [hj0]
    exact findFace_pr hg hl j0
  have h3' : l.length ≤ 3 := by
    rw [hff, listPairs_length] at h3
    exact h3
  refine ⟨L1, l, L2, (listPairs l).idxOf d + (l.length - 1), e, ?_⟩
  rw [hs, splitListFace_short (by rw [List.length_rotate, List.length_rotate]; exact h3'),
    List.rotate_rotate]
  simp

/-- `darts_of_list_split`. -/
theorem darts_split_long (hg : GoodList L) (hd : d ∈ listOfDarts L)
    (h3 : 3 < (findFace L d).length) :
    (listOfDarts (splitListHyp L d)).Perm
      (listHypDiag L d :: eList (listHypDiag L d) :: listOfDarts L) := by
  classical
  obtain ⟨L1, l, L2, c, m, n, e, hr, hs⟩ := splitListHyp_long hg hd h3
  obtain ⟨y, hy⟩ : ∃ y, y = (listHypDiag L d).2 := ⟨_, rfl⟩
  rw [← hy] at hr hs
  have hdg : listHypDiag L d = (d.2, y) := by
    subst hy
    rfl
  have hp : (listPairs l).Perm (listPairs (y :: d.1 :: d.2 :: c :: m)) := by
    rw [← hr, listPairs_rotate]
    exact (List.rotate_perm _ _).symm
  rw [hs, hdg]
  conv_rhs => rw [e]
  rw [List.perm_iff_count]
  intro x
  have hc := hp.count_eq x
  simp only [listPairs_cons, List.cons_append, List.zip_cons_cons] at hc
  simp only [listOfDarts_append, listOfDarts_cons, listOfDarts_nil, listPairs_cons, eList,
    List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.append_nil,
    List.count_append, List.count_cons]
  simp only [List.count_cons] at hc
  omega

/-- `darts_of_list_split_same`. -/
theorem darts_split_short (hg : GoodList L) (hd : d ∈ listOfDarts L)
    (h3 : (findFace L d).length ≤ 3) :
    (listOfDarts (splitListHyp L d)).Perm (listOfDarts L) := by
  obtain ⟨L1, l, L2, n, e, hs⟩ := splitListHyp_short hg hd h3
  rw [hs]
  conv_rhs => rw [e]
  simp only [listOfDarts_append, listOfDarts_cons]
  refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
  rw [listPairs_rotate]
  exact List.rotate_perm _ _

/-- The elements of the faces of the split list. -/
theorem mem_flatten_split (hg : GoodList L) (d : β × β) (x : β) :
    x ∈ (splitListHyp L d).flatten ↔ x ∈ L.flatten := by
  by_cases hd : d ∈ listOfDarts L
  · by_cases h3 : (findFace L d).length ≤ 3
    · obtain ⟨L1, l, L2, n, e, hs⟩ := splitListHyp_short hg hd h3
      rw [hs]
      conv_rhs => rw [e]
      simp only [List.flatten_append, List.flatten_cons, List.mem_append, List.mem_rotate]
    · obtain ⟨L1, l, L2, c, m, n, e, hr, hs⟩ := splitListHyp_long hg hd (by omega)
      have hx : x ∈ l ↔ x ∈ (listHypDiag L d).2 :: d.1 :: d.2 :: c :: m := by
        rw [← hr, List.mem_rotate]
      rw [hs]
      conv_rhs => rw [e]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.mem_append,
        List.append_nil, hx, List.mem_cons, List.not_mem_nil, or_false]
      tauto
  · rw [splitListHyp_not_mem hd]

/-- `list_of_elements_split`. -/
theorem elements_split (hg : GoodList L) (d : β × β) :
    elementsOfList (splitListHyp L d) = elementsOfList L := by
  ext x
  unfold elementsOfList listOfElements
  simp only [mem_setOf_eq]
  rw [@List.mem_dedup β (fun a b => Classical.propDecidable (a = b)),
    @List.mem_dedup β (fun a b => Classical.propDecidable (a = b))]
  exact mem_flatten_split hg d x

/-- `good_list_split`. -/
theorem goodList_split (hg : GoodList L)
    (h : (findFace L d).length ≤ 3 ∨
      (listHypDiag L d ∉ listOfDarts L ∧ (listHypDiag L d).1 ≠ (listHypDiag L d).2)) :
    GoodList (splitListHyp L d) := by
  by_cases hd : d ∈ listOfDarts L
  · by_cases h3 : (findFace L d).length ≤ 3
    · have perm := darts_split_short hg hd h3
      obtain ⟨L1, l, L2, n, e, hs⟩ := splitListHyp_short hg hd h3
      refine ⟨perm.nodup_iff.2 hg.1, ?_,
        fun x hx => perm.mem_iff.2 (hg.2.2 x (perm.mem_iff.1 hx))⟩
      intro l' hl'
      rw [hs] at hl'
      simp only [List.mem_append, List.mem_cons] at hl'
      rcases hl' with hq | hq | hq
      · exact hg.2.1 l' (by rw [e]; exact List.mem_append_left _ hq)
      · rw [hq]
        intro hnil
        exact hg.2.1 l (by rw [e]; simp) (List.rotate_eq_nil_iff.1 hnil)
      · exact hg.2.1 l' (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    · obtain ⟨hn, hne⟩ := h.resolve_left h3
      have perm := darts_split_long hg hd (by omega)
      obtain ⟨L1, l, L2, c, m, n, e, hr, hs⟩ := splitListHyp_long hg hd (by omega)
      have hn2 : eList (listHypDiag L d) ∉ listOfDarts L := fun hq => hn (hg.2.2 _ hq)
      refine ⟨perm.nodup_iff.2 (List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hn2, hg.1⟩⟩), ?_, ?_⟩
      · intro hq
        rcases List.mem_cons.1 hq with hq | hq
        · exact hne (show (listHypDiag L d).1 = (eList (listHypDiag L d)).1 from
            congrArg Prod.fst hq)
        · exact hn hq
      · intro l' hl'
        rw [hs] at hl'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with (hq | hq | hq) | hq
        · exact hg.2.1 l' (by rw [e]; exact List.mem_append_left _ hq)
        · rw [hq]
          exact List.cons_ne_nil _ _
        · rw [hq]
          exact List.cons_ne_nil _ _
        · exact hg.2.1 l' (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      · intro x hx
        rcases List.mem_cons.1 (perm.mem_iff.1 hx) with hq | hq
        · rw [hq]
          exact perm.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.1 hq with hq | hq
          · rw [hq]
            exact perm.mem_iff.2 List.mem_cons_self
          · exact perm.mem_iff.2
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hg.2.2 x hq)))
  · rw [splitListHyp_not_mem hd]
    exact hg

end

end Kepler.Sample
