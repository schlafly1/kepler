/-
Sample port, stage 2 of `restricted_hypermaps_are_planegraphs_v4`: the atoms of a loop of a
normal family, and `good_list_quotient` (`tame/tame_list.hl`).

* `partitionIntoAtom_cons`, `pia_cons_cons`: `partition_into_atom` by recursion on the list;
* `lastsA`, `headsA`: the last and the first darts of the atoms, with their recursion equations;
* `nextEl_mid`, `nextEl_last`, `nextEl_inj`;
* `core_pairs`: for a loop `r` of a normal family, the darts of the face `core L r` of the
  quotient are the last darts of the atoms of `r`;
* `lasts_next`, `mem_lasts_of_next`: a dart of `r` is the last dart of its atom exactly when the
  next dart of `r` is its image under the face map;
* `good_list_quotient`.

Not Flyspeck's proofs.  The atoms of `r` are the longest runs in which the step is `f ∘ e`
(the inverse of the node map), so all darts of an atom have the same first entry; the step
from the last dart `y` of an atom is the face map, so it leads to a dart with first entry
`y.2`.  Hence the dart of `core L r` at an atom is the last dart of the atom.
-/
import KeplerSample.ListUniq

namespace Kepler.Sample
open Set Function

/-! ### `partition_into_atom` by recursion on the list -/

section atom
variable {β : Type} [DecidableEq β]

/-- One step of `partition_into_atom0`. -/
def atomStep (n : β → β) (a : β) : List (List β) → List (List β)
  | [] => [[a]]
  | [] :: as => [a] :: [] :: as
  | (h :: t) :: as => if n a = h then (a :: h :: t) :: as else [a] :: (h :: t) :: as

theorem pia0_single (n : β → β) (acc : List (List β)) (a : β) :
    partitionIntoAtom0 n acc [a] = atomStep n a acc := by
  rcases acc with _ | ⟨_ | ⟨h, t⟩, as⟩
  · simp [partitionIntoAtom0, atomStep]
  · simp [partitionIntoAtom0, atomStep]
  · by_cases h' : n a = h <;> simp [partitionIntoAtom0, atomStep, h']

theorem pia0_append (n : β → β) : ∀ (xs ys : List β) (acc : List (List β)),
    partitionIntoAtom0 n acc (xs ++ ys) =
      partitionIntoAtom0 n (partitionIntoAtom0 n acc xs) ys := by
  intro xs
  induction xs with
  | nil => intro ys acc; simp [partitionIntoAtom0]
  | cons x xs ih =>
    intro ys acc
    rcases acc with _ | ⟨_ | ⟨h, t⟩, as⟩
    · simp only [List.cons_append, partitionIntoAtom0]
      exact ih _ _
    · simp only [List.cons_append, partitionIntoAtom0]
      exact ih _ _
    · simp only [List.cons_append, partitionIntoAtom0]
      split <;> exact ih _ _

theorem partitionIntoAtom_nil (n : β → β) : partitionIntoAtom n [] = [] := by
  simp [partitionIntoAtom, partitionIntoAtom0]

theorem partitionIntoAtom_cons (n : β → β) (a : β) (t : List β) :
    partitionIntoAtom n (a :: t) = atomStep n a (partitionIntoAtom n t) := by
  unfold partitionIntoAtom
  rw [List.reverse_cons, pia0_append, pia0_single]

theorem pia_form (n : β → β) : ∀ (t : List β) (b : β),
    ∃ q as, partitionIntoAtom n (b :: t) = (b :: q) :: as := by
  intro t
  induction t with
  | nil =>
    intro b
    exact ⟨[], [], by simp [partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]⟩
  | cons c t ih =>
    intro b
    obtain ⟨q, as, e⟩ := ih c
    rw [partitionIntoAtom_cons, e]
    simp only [atomStep]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem pia_cons_cons (n : β → β) (a b : β) (t : List β) :
    ∃ q as, partitionIntoAtom n (b :: t) = (b :: q) :: as ∧
      partitionIntoAtom n (a :: b :: t) =
        if n a = b then (a :: b :: q) :: as else [a] :: (b :: q) :: as := by
  obtain ⟨q, as, e⟩ := pia_form n t b
  refine ⟨q, as, e, ?_⟩
  rw [partitionIntoAtom_cons, e]
  rfl

variable [Inhabited β]

/-- The last elements of the atoms. -/
def lastsA (n : β → β) (r : List β) : List β :=
  (partitionIntoAtom n r).map fun p => p.getLastD default

/-- The first elements of the atoms. -/
def headsA (n : β → β) (r : List β) : List β :=
  (partitionIntoAtom n r).map fun p => p.headD default

theorem lastsA_single (n : β → β) (a : β) : lastsA n [a] = [a] := by
  simp [lastsA, partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]

theorem lastsA_cons_cons (n : β → β) (a b : β) (t : List β) :
    lastsA n (a :: b :: t) = if n a = b then lastsA n (b :: t) else a :: lastsA n (b :: t) := by
  obtain ⟨q, as, e1, e2⟩ := pia_cons_cons n a b t
  unfold lastsA
  rw [e2, e1]
  split <;> simp

theorem headsA_cons (n : β → β) (b : β) (t : List β) : ∃ hs, headsA n (b :: t) = b :: hs := by
  obtain ⟨q, as, e⟩ := pia_form n t b
  exact ⟨_, by unfold headsA; rw [e]; rfl⟩

theorem headsA_cons_cons (n : β → β) (a b : β) (t : List β) :
    ∃ hs, headsA n (b :: t) = b :: hs ∧
      headsA n (a :: b :: t) = if n a = b then a :: hs else a :: b :: hs := by
  obtain ⟨q, as, e1, e2⟩ := pia_cons_cons n a b t
  refine ⟨as.map fun p => p.headD default, by unfold headsA; rw [e1]; rfl, ?_⟩
  unfold headsA
  rw [e2]
  split <;> rfl

omit [DecidableEq β] [Inhabited β] in
theorem list_ind2 {P : List β → Prop} (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b t, P (b :: t) → P (a :: b :: t)) : ∀ r, P r := by
  intro r
  induction r with
  | nil => exact h0
  | cons a t ih =>
    cases t with
    | nil => exact h1 a
    | cons b t => exact h2 a b t ih

theorem lasts_sublist (n : β → β) : ∀ r : List β, (lastsA n r).Sublist r := by
  refine list_ind2 ?_ ?_ ?_
  · simp [lastsA, partitionIntoAtom_nil]
  · intro a
    rw [lastsA_single]
  · intro a b t ih
    rw [lastsA_cons_cons]
    split
    · exact ih.cons a
    · exact ih.cons_cons a

theorem lasts_last (n : β → β) : ∀ r : List β, r ≠ [] → r.getLastD default ∈ lastsA n r := by
  refine list_ind2 ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro a _
    simp [lastsA_single]
  · intro a b t ih _
    have e : (a :: b :: t).getLastD default = (b :: t).getLastD default := by simp
    rw [lastsA_cons_cons, e]
    split
    · exact ih (by simp)
    · exact List.mem_cons_of_mem _ (ih (by simp))

theorem lasts_mid (n : β → β) {a b : β} {v : List β} (h : n a ≠ b) :
    ∀ u : List β, a ∈ lastsA n (u ++ a :: b :: v) := by
  intro u
  induction u with
  | nil =>
    rw [List.nil_append, lastsA_cons_cons, ite_eq_right h]
    exact List.mem_cons_self
  | cons c u ih =>
    obtain ⟨b0, t, e⟩ : ∃ b0 t, u ++ a :: b :: v = b0 :: t := by cases u <;> simp
    rw [List.cons_append, e, lastsA_cons_cons]
    rw [e] at ih
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

theorem lasts_cases (n : β → β) {x : β} : ∀ r : List β, x ∈ lastsA n r →
    x = r.getLastD default ∨ ∃ u b v, r = u ++ x :: b :: v ∧ n x ≠ b := by
  refine list_ind2 ?_ ?_ ?_
  · intro h
    simp [lastsA, partitionIntoAtom_nil] at h
  · intro a h
    rw [lastsA_single] at h
    left
    simpa using h
  · intro a b t ih h
    have e : (a :: b :: t).getLastD default = (b :: t).getLastD default := by simp
    rw [e]
    have tail : x ∈ lastsA n (b :: t) →
        x = (b :: t).getLastD default ∨ ∃ u b' v, a :: b :: t = u ++ x :: b' :: v ∧ n x ≠ b' := by
      intro hx
      rcases ih hx with h1 | ⟨u, b', v, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨a :: u, b', v, by rw [h1]; rfl, h2⟩
    rw [lastsA_cons_cons] at h
    split at h
    · exact tail h
    · rename_i hne
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr ⟨[], b, t, rfl, hne⟩
      · exact tail h

omit [DecidableEq β] in
theorem mem_split_last {x : β} {r : List β} (h : x ∈ r) :
    x = r.getLastD default ∨ ∃ u b v, r = u ++ x :: b :: v := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  cases t with
  | nil => left; simp
  | cons b v => exact Or.inr ⟨s, b, v, rfl⟩

end atom

section pairs
variable {γ : Type} [DecidableEq γ] [Inhabited γ]

omit [DecidableEq γ] [Inhabited γ] in
theorem zip_fst_snd (l : List (γ × γ)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The darts of an atom have the same first entry. -/
theorem lasts_fst (n : γ × γ → γ × γ) : ∀ r : List (γ × γ), (∀ a ∈ r, (n a).1 = a.1) →
    (lastsA n r).map Prod.fst = (headsA n r).map Prod.fst := by
  refine list_ind2 ?_ ?_ ?_
  · intro _
    simp [lastsA, headsA, partitionIntoAtom_nil]
  · intro a _
    simp [lastsA, headsA, partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]
  · intro a b t ih h
    obtain ⟨hs, e1, e2⟩ := headsA_cons_cons n a b t
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [e1] at ih'
    rw [lastsA_cons_cons, e2]
    by_cases hab : n a = b
    · rw [ite_eq_left hab, ite_eq_left hab, ih']
      have := h a List.mem_cons_self
      rw [hab] at this
      simp [this]
    · rw [ite_eq_right hab, ite_eq_right hab, List.map_cons, ih']
      rfl

/-- The second entry of the last dart of an atom is the first entry of the next atom. -/
theorem lasts_snd (n : γ × γ → γ × γ) : ∀ r : List (γ × γ), r ≠ [] →
    (∀ u a b v, r = u ++ a :: b :: v → n a = b ∨ b.1 = a.2) →
    (lastsA n r).map Prod.snd =
      (headsA n r).tail.map Prod.fst ++ [(r.getLastD default).2] := by
  refine list_ind2 ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro a _ _
    simp [lastsA, headsA, partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]
  · intro a b t ih _ h
    obtain ⟨hs, e1, e2⟩ := headsA_cons_cons n a b t
    have ih' := ih (by simp) fun u a' b' v e => h (a :: u) a' b' v (by rw [e]; rfl)
    rw [e1] at ih'
    have e : (a :: b :: t).getLastD default = (b :: t).getLastD default := by simp
    rw [lastsA_cons_cons, e2, e]
    by_cases hab : n a = b
    · rw [ite_eq_left hab, ite_eq_left hab, ih']
      rfl
    · rw [ite_eq_right hab, ite_eq_right hab, List.map_cons, ih']
      have := (h [] a b t rfl).resolve_left hab
      simp [this]

end pairs

/-! ### `next_el` -/

section nextEl
variable {γ : Type*}

theorem nextEl_mid {u v : List γ} {a b : γ} (hs : (u ++ a :: b :: v).Nodup) :
    nextEl (u ++ a :: b :: v) a = b := by
  have hl : u.length + 1 < (u ++ a :: b :: v).length := by simp
  refine nextEl_of hs (i := u.length) (by simp) (by simp) ?_
  rw [Nat.mod_eq_of_lt hl, List.getElem?_append_right (by omega)]
  simp

theorem nextEl_last {s : List γ} (hs : s.Nodup) (hne : s ≠ []) (d : γ) :
    nextEl s (s.getLastD d) = s.headD d := by
  have hpos := List.length_pos_iff.2 hne
  refine nextEl_of hs (i := s.length - 1) (by omega) ?_ ?_
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · have e : (s.length - 1 + 1) % s.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [e]
    cases s with
    | nil => exact absurd rfl hne
    | cons a t => rfl

theorem nextEl_inj {s : List γ} (hs : s.Nodup) {x y : γ} (hx : x ∈ s) (hy : y ∈ s)
    (h : nextEl s x = nextEl s y) : x = y := by
  obtain ⟨i, hi, rfl, ei⟩ := nextEl_spec hs hx
  obtain ⟨j, hj, rfl, ej⟩ := nextEl_spec hs hy
  rw [ei, ej] at h
  have h2 : (i + 1) % s.length = (j + 1) % s.length := (hs.getElem_inj_iff).1 h
  have h3 : i = j := (Nat.ModEq.add_right_cancel' 1 h2).eq_of_lt_of_lt hi hj
  subst h3
  rfl

end nextEl

/-! ### The quotient of a good list by a normal family -/

section quotient
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem fList_fst (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    (fList L d).1 = d.2 := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  rw [fList_pr hg hl]
  rfl

theorem eList_mem (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    eList d ∈ dartsOfList L := hg.2.2 d hd

theorem nfun_fst (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    ((fList L ∘ eList) d).1 = d.1 := by
  rw [comp_apply, fList_fst hg (eList_mem hg hd)]
  rfl

theorem eList_ne (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) : eList d ≠ d := by
  have := hend d (by rw [(good_elms hg).1]; exact hd)
  rwa [edge_dart hg hd] at this

/-- Two loops of a normal family with a common dart are equal. -/
theorem loop_unique (hN : N.flatten.Nodup) {r r' : List (ℕ × ℕ)} (hr : r ∈ N) (hr' : r' ∈ N)
    {x : ℕ × ℕ} (hx : x ∈ r) (hx' : x ∈ r') : r = r' := by
  induction N with
  | nil => cases hr
  | cons s M ih =>
    rw [List.flatten_cons] at hN
    have hd : List.Disjoint s M.flatten := List.disjoint_of_nodup_append hN
    rcases List.mem_cons.1 hr with rfl | h1
    · rcases List.mem_cons.1 hr' with rfl | h2
      · rfl
      · exact (hd hx (List.mem_flatten.2 ⟨r', h2, hx'⟩)).elim
    · rcases List.mem_cons.1 hr' with rfl | h2
      · exact (hd hx' (List.mem_flatten.2 ⟨r, h1, hx⟩)).elim
      · exact ih hN.of_append_right h1 h2

theorem core_eq (r : List (ℕ × ℕ)) :
    core L r = (headsA (fList L ∘ eList) r).map Prod.fst := by
  simp [core, headsA, parts]

/-- The facts on a loop `r` of a normal family. -/
theorem loop_facts (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) :
    (∀ d ∈ r, d ∈ dartsOfList L) ∧ r.Nodup ∧ r ≠ [] ∧
      (∀ u a b v, r = u ++ a :: b :: v → b = fList L a ∨ b = (fList L ∘ eList) a) ∧
      r.headD default = fList L (r.getLastD default) := by
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hr
  have hne : r ≠ [] := hnorm.2.1 r hr
  refine ⟨fun d hd => (hnorm.2.2.2.1 r hr d hd).1, hrn, hne, ?_, ?_⟩
  · rintro u a b v rfl
    have := (hnorm.2.2.2.1 _ hr a (by simp)).2
    rw [nextEl_mid hrn] at this
    exact this
  · have := hnorm.2.2.1 r hr
    unfold FLast at this
    rw [nextEl_last hrn hne] at this
    exact this

/-- For a loop `r` of a normal family, the darts of the face `core L r` of the quotient are the
last darts of the atoms of `r`. -/
theorem core_pairs (hg : GoodList L) (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) :
    listPairs (core L r) = lastsA (fList L ∘ eList) r := by
  obtain ⟨hrd, hrn, hne, hstep, hlast⟩ := loop_facts hnorm hr
  have e1 : (lastsA (fList L ∘ eList) r).map Prod.fst = core L r := by
    rw [core_eq]
    exact lasts_fst _ r fun a ha => nfun_fst hg (hrd a ha)
  have hlm : r.getLastD default ∈ r := (lasts_sublist (fList L ∘ eList) r).subset (lasts_last (fList L ∘ eList) r hne)
  have e2 : (lastsA (fList L ∘ eList) r).map Prod.snd = (core L r).rotate 1 := by
    rw [lasts_snd _ r hne, core_eq]
    · obtain ⟨a0, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨hs, e⟩ := headsA_cons (fList L ∘ eList) a0 t
      rw [e]
      have h1 : ((a0 :: t).getLastD default).2 = a0.1 := by
        rw [← fList_fst hg (hrd _ hlm), ← hlast]
        rfl
      rw [h1]
      simp [List.rotate_cons_succ]
    · rintro u a b v rfl
      rcases hstep u a b v rfl with h | h
      · right
        rw [h]
        exact fList_fst hg (hrd a (by simp))
      · exact Or.inl h.symm
  unfold listPairs
  rw [← e2, ← e1]
  exact zip_fst_snd _

/-- The step from the last dart of an atom is the face map. -/
theorem lasts_next (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) {y : ℕ × ℕ}
    (hy : y ∈ lastsA (fList L ∘ eList) r) : nextEl r y = fList L y := by
  obtain ⟨hrd, hrn, hne, hstep, hlast⟩ := loop_facts hnorm hr
  rcases lasts_cases _ r hy with rfl | ⟨u, b, v, rfl, hb⟩
  · rw [nextEl_last hrn hne]
    exact hlast
  · rw [nextEl_mid hrn]
    rcases hstep u y b v rfl with h | h
    · exact h
    · exact absurd h.symm hb

/-- A dart of `r` whose step is not `f ∘ e` is the last dart of an atom. -/
theorem mem_lasts_of_next {r : List (ℕ × ℕ)} (hrn : r.Nodup) {x : ℕ × ℕ} (hx : x ∈ r)
    (h : nextEl r x ≠ (fList L ∘ eList) x) : x ∈ lastsA (fList L ∘ eList) r := by
  rcases mem_split_last hx with rfl | ⟨u, b, v, rfl⟩
  · exact lasts_last _ r (List.ne_nil_of_mem hx)
  · rw [nextEl_mid hrn] at h
    exact lasts_mid _ (fun e => h e.symm) u

theorem listOfDarts_quotient (hg : GoodList L) (hnorm : NormalList L N) :
    listOfDarts (quotientList L N) = (N.map (lastsA (fList L ∘ eList))).flatten := by
  unfold listOfDarts quotientList
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun r hr => core_pairs hg hnorm hr

theorem flatten_map_sublist {α : Type} (f : List α → List α) (hf : ∀ r, (f r).Sublist r) :
    ∀ M : List (List α), (M.map f).flatten.Sublist M.flatten := by
  intro M
  induction M with
  | nil => simp
  | cons r M ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (hf r).append ih

/-- The darts of the quotient: the last darts of the atoms of the loops. -/
theorem mem_darts_quotient (hg : GoodList L) (hnorm : NormalList L N) {d : ℕ × ℕ} :
    d ∈ listOfDarts (quotientList L N) ↔ ∃ r ∈ N, d ∈ lastsA (fList L ∘ eList) r := by
  rw [listOfDarts_quotient hg hnorm]
  simp [List.mem_flatten]

/-- `good_list_quotient`. -/
theorem good_list_quotient (hnorm : NormalList L N)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hg : GoodList L) :
    GoodList (quotientList L N) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [listOfDarts_quotient hg hnorm]
    exact (flatten_map_sublist _ (lasts_sublist _) N).nodup hnorm.1
  · intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    obtain ⟨a0, t, rfl⟩ := List.exists_cons_of_ne_nil (hnorm.2.1 r hr)
    obtain ⟨hs, e⟩ := headsA_cons (fList L ∘ eList) a0 t
    rw [core_eq, e]
    simp
  · intro d hd
    obtain ⟨r, hr, hdl⟩ := (mem_darts_quotient hg hnorm).1 hd
    obtain ⟨hrd, hrn, hne, -, -⟩ := loop_facts hnorm hr
    have hdr : d ∈ r := (lasts_sublist _ r).subset hdl
    have hdd := hrd d hdr
    have hnext := lasts_next hnorm hr hdl
    have hbr : fList L d ∈ r := by
      rw [← hnext]
      exact nextEl_mem hrn hdr
    -- `e d` is in the node of `f d`
    have hnode : eList d ∈ (hypermapOfList L).node (fList L d) := by
      obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hdd
      refine ⟨1, Nat.zero_le _, ?_⟩
      rw [fList_pr hg hl, iterate_one, node_pr hg hl, add_sub_cancel_right]
    have hed : eList d ∈ N.flatten :=
      hnorm.2.2.2.2 (fList L d) (List.mem_flatten.2 ⟨r, hr, hbr⟩) hnode
    obtain ⟨r', hr', hedr⟩ := List.mem_flatten.1 hed
    have hrn' : r'.Nodup := (List.nodup_flatten.1 hnorm.1).1 r' hr'
    refine (mem_darts_quotient hg hnorm).2 ⟨r', hr', mem_lasts_of_next hrn' hedr ?_⟩
    intro h
    replace h : nextEl r' (eList d) = fList L d := h
    have hbr' : fList L d ∈ r' := by
      rw [← h]
      exact nextEl_mem hrn' hedr
    obtain rfl := loop_unique hnorm.1 hr hr' hbr hbr'
    exact eList_ne hg hend hdd (nextEl_inj hrn hedr hdr (h.trans hnext.symm))

end quotient

end Kepler.Sample
