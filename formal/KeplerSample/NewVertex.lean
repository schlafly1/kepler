/-
Sample port, stage 4 of `restricted_hypermaps_are_planegraphs_v4`: `iso_list_newvertex_lemma`
(`tame/reduction1.hl`, with `oldvertex2`, `oldnew_vertex_disjoint`, `vertices_normal_list`,
`newvertex_uniq`, `rotate_to_map`, `map_newvertex`), from the statement of `OBDATYB`
(`tame/OBDATYB.hl`): a dart of the face of `x` that is in a loop of the family is in `r`.

* `relabel`: the vertices of the graph are kept, the new vertices get the next numbers, and
  the other entries are moved out of the way;
* `fst_flatten_iff`: the first entries of the darts of the loops are the vertices of the graph;
* `newvertex_form`, `newvertex_pm`;
* `iso_list_newvertex`.

Not Flyspeck's proof.  `OBDATYB` is a hypothesis here: Flyspeck proves it with
`final_list_transform_count` and the lemmas on the transformation of a marked list.
-/
import KeplerSample.LoopChoice
import TameProofs.Cyclic

namespace Kepler.Sample
open Set Function

/-! ### The new numbering -/

/-- The entries below `n` are kept, the entries of `news` get the numbers from `n` on, and the
others are moved above them. -/
def relabel (n : ℕ) (news : List ℕ) (v : ℕ) : ℕ :=
  if v < n then v else if v ∈ news then n + news.idxOf v else v + n + news.length + 1

theorem relabel_cases (n : ℕ) (news : List ℕ) (v : ℕ) :
    (v < n ∧ relabel n news v = v) ∨
      (¬ v < n ∧ v ∈ news ∧ relabel n news v = n + news.idxOf v ∧
        news.idxOf v < news.length) ∨
      (¬ v < n ∧ v ∉ news ∧ relabel n news v = v + n + news.length + 1) := by
  by_cases h1 : v < n
  · exact Or.inl ⟨h1, by simp [relabel, h1]⟩
  · by_cases h2 : v ∈ news
    · exact Or.inr (Or.inl ⟨h1, h2, by simp [relabel, h1, h2], List.idxOf_lt_length_iff.2 h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by simp [relabel, h1, h2]⟩)

theorem idxOf_eq {news : List ℕ} {a b : ℕ} (ha : a ∈ news) (hb : b ∈ news)
    (h : news.idxOf a = news.idxOf b) : a = b := by
  have ea : news[news.idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 ha), List.getElem_idxOf]
  have eb : news[news.idxOf b]? = some b := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hb), List.getElem_idxOf]
  rw [h, eb] at ea
  exact (Option.some.inj ea).symm

theorem relabel_injective (n : ℕ) (news : List ℕ) : Injective (relabel n news) := by
  intro a b h
  rcases relabel_cases n news a with ⟨_, ea⟩ | ⟨_, ha, ea, la⟩ | ⟨_, _, ea⟩ <;>
    rcases relabel_cases n news b with ⟨_, eb⟩ | ⟨_, hb, eb, lb⟩ | ⟨_, _, eb⟩ <;>
    rw [ea, eb] at h <;> first | omega | exact idxOf_eq ha hb (by omega)

theorem relabel_lt {n : ℕ} {news : List ℕ} {v : ℕ} (h : v < n) : relabel n news v = v := by
  simp [relabel, h]

theorem dedup_length_of_mem_iff {l : List ℕ} {n : ℕ} (h : ∀ v, v ∈ l ↔ v < n) :
    l.dedup.length = n := by
  have e : l.dedup.toFinset = Finset.range n := by
    ext v
    simp [h]
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup l), e, Finset.card_range]

/-! ### The new vertices -/

section
variable {β : Type} [DecidableEq β]

theorem rotateTo_eq {p q : List β} {x : β} (h : x ∉ p) :
    rotateTo (p ++ x :: q) x = x :: (q ++ p) := by
  unfold rotateTo
  rw [Tame.splitAt_of_mem q h]

end

section
variable {γ : Type} [DecidableEq γ] [Inhabited γ]

/-- Every dart has the first entry of the last dart of an atom. -/
theorem fst_mem_lasts (n : γ × γ → γ × γ) : ∀ r : List (γ × γ), (∀ a ∈ r, (n a).1 = a.1) →
    ∀ a ∈ r, a.1 ∈ (lastsA n r).map Prod.fst := by
  refine list_ind2 ?_ ?_ ?_
  · intro _ a ha
    cases ha
  · intro a _ c hc
    rw [lastsA_single]
    rw [List.mem_singleton.1 hc]
    simp
  · intro a b t ih h c hc
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [lastsA_cons_cons]
    by_cases hab : n a = b
    · rw [ite_eq_left hab]
      rcases List.mem_cons.1 hc with rfl | hc
      · have := h c List.mem_cons_self
        rw [hab] at this
        rw [← this]
        exact ih' b List.mem_cons_self
      · exact ih' c hc
    · rw [ite_eq_right hab, List.map_cons]
      rcases List.mem_cons.1 hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih' c hc)

end

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem core_eq_lasts (hg : GoodList L) (hnorm : NormalList L N) {s : List (ℕ × ℕ)}
    (hs : s ∈ N) : core L s = (lastsA (fList L ∘ eList) s).map Prod.fst := by
  rw [core_eq]
  exact (lasts_fst _ s fun a ha => nfun_fst hg ((loop_facts hnorm hs).1 a ha)).symm

/-- `vertices_normal_list`: the first entries of the darts of the loops are the vertices of the
graph. -/
theorem fst_flatten_iff {g : Tame.Graph} (hg : GoodList L) (hnorm : NormalList L N)
    (hmatch : MatchQuotientList g L N)
    (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g)) (v : ℕ) :
    (∃ d ∈ N.flatten, d.1 = v) ↔ v < g.countVertices := by
  have h1 : v < g.countVertices ↔ v ∈ elementsOfList (Tame.fgraph g) := by
    rw [← hvert]
    exact (List.mem_range (n := g.countVertices) (m := v)).symm
  rw [h1, mem_elements, hmatch.2]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd
    refine ⟨core L s, List.mem_map_of_mem hs, ?_⟩
    rw [core_eq_lasts hg hnorm hs]
    exact fst_mem_lasts _ s (fun a ha => nfun_fst hg ((loop_facts hnorm hs).1 a ha)) d hds
  · rintro ⟨l, hl, hvl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    rw [core_eq_lasts hg hnorm hs] at hvl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hvl
    exact ⟨d, List.mem_flatten.2 ⟨s, hs, (lasts_sublist _ s).subset hd⟩, rfl⟩

/-- `newvertex` by the face of the dart. -/
theorem newvertex_form (hg : GoodList L) (r : List (ℕ × ℕ)) {x : ℕ × ℕ}
    (hx : x ∈ dartsOfList L) :
    ∃ l ∈ L, ∃ (j : ℤ) (p q : List (ℕ × ℕ)), x = pr l j ∧ listPairs l = p ++ x :: q ∧ x ∉ p ∧
      findFace L x = listPairs l ∧
      newvertex L r x = ((x :: (q ++ p)).filter fun d => decide (d ∉ r)).map Prod.fst := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
  have hff := findFace_pr hg hl j
  have hm : pr l j ∈ listPairs l := (mem_listPairs (hg.2.1 l hl)).2 ⟨j, rfl⟩
  obtain ⟨p, q, e⟩ := List.append_of_mem hm
  have hnd := pairs_nodup hg hl
  rw [e] at hnd
  have hxp : pr l j ∉ p := fun h => (List.disjoint_of_nodup_append hnd) h List.mem_cons_self
  refine ⟨l, hl, j, p, q, rfl, e, hxp, hff, ?_⟩
  unfold newvertex
  rw [hff, e, rotateTo_eq hxp]

/-- `map_newvertex`. -/
theorem newvertex_pm {φ : ℕ → ℕ} (hφ : Injective φ) (hg : GoodList L) (r : List (ℕ × ℕ))
    {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    newvertex (L.map (List.map φ)) (r.map (Prod.map φ φ)) (Prod.map φ φ x) =
      (newvertex L r x).map φ := by
  have hg' := goodList_map hφ.injOn hg
  have hθ : Injective (Prod.map φ φ) := fun a b h =>
    Prod.ext (hφ (congrArg Prod.fst h)) (hφ (congrArg Prod.snd h))
  obtain ⟨l, hl, j, p, q, rfl, e, hxp, hff, hnv⟩ := newvertex_form hg r hx
  have hl' : l.map φ ∈ L.map (List.map φ) := List.mem_map_of_mem hl
  have hff' : findFace (L.map (List.map φ)) (Prod.map φ φ (pr l j)) =
      p.map (Prod.map φ φ) ++ Prod.map φ φ (pr l j) :: q.map (Prod.map φ φ) := by
    rw [map_pr φ (hg.2.1 l hl), findFace_pr hg' hl', listPairs_map, e, List.map_append,
      List.map_cons, map_pr φ (hg.2.1 l hl)]
  have hxp' : Prod.map φ φ (pr l j) ∉ p.map (Prod.map φ φ) := fun h =>
    hxp ((List.mem_map_of_injective hθ).1 h)
  rw [hnv]
  unfold newvertex
  rw [hff', rotateTo_eq hxp']
  have e2 : Prod.map φ φ (pr l j) :: (q.map (Prod.map φ φ) ++ p.map (Prod.map φ φ)) =
      (pr l j :: (q ++ p)).map (Prod.map φ φ) := by simp
  rw [e2, List.filter_map, List.map_map, List.map_map]
  have e3 : (pr l j :: (q ++ p)).filter
        ((fun d => decide (d ∉ r.map (Prod.map φ φ))) ∘ Prod.map φ φ) =
      (pr l j :: (q ++ p)).filter fun d => decide (d ∉ r) := by
    refine List.filter_congr fun d _ => ?_
    simp only [comp_apply]
    exact decide_eq_decide.2 (not_congr (List.mem_map_of_injective hθ))
  rw [e3]
  rfl

/-- `iso_list_newvertex_lemma`, from the statement of `OBDATYB` for the list. -/
theorem iso_list_newvertex {g : Tame.Graph} {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hg : GoodList L)
    (hn : GoodListNodes L) (hu : ∀ l ∈ L, l.Nodup) (hmark : MarkedList L N r x)
    (hmatch : MatchQuotientList g L N)
    (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g))
    (hob : ∀ d ∈ findFace L x, d ∈ N.flatten → d ∈ r) :
    ∃ (L' : List (List ℕ)) (N' : List (List (ℕ × ℕ))) (r' : List (ℕ × ℕ)) (x' : ℕ × ℕ),
      IsoList L ([x] :: r :: N) L' ([x'] :: r' :: N') ∧ MatchQuotientList g L' N' ∧
      NewvertexPrepped L' N' r' x' := by
  obtain ⟨-, hnorm, hrN, hxr, -⟩ := hmark
  have hNd : ∀ s ∈ N, ∀ d ∈ s, d ∈ dartsOfList L := fun s hs => (loop_facts hnorm hs).1
  have hNn : ∀ s ∈ N, s.Nodup := fun s hs => (loop_facts hnorm hs).2.1
  have hxd := hNd r hrN x hxr
  by_cases hfl : FinalList L r
  · exact ⟨L, N, r, x, ⟨id, injOn_id _, by simp, by simp⟩, hmatch, Or.inl hfl⟩
  have hV := fst_flatten_iff hg hnorm hmatch hvert
  obtain ⟨l, hl, j, p, q, hxj, e, hxp, hff, hnv⟩ := newvertex_form hg r hxd
  -- the new vertices are not vertices of the graph
  have hnew_ge : ∀ w ∈ newvertex L r x, ¬ w < g.countVertices := by
    intro w hw hlt
    rw [hnv] at hw
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hd1, hd2⟩ := List.mem_filter.1 hd
    have hdr : d ∉ r := by simpa using hd2
    have hdf : d ∈ listPairs l := by
      rw [e]
      rcases List.mem_cons.1 hd1 with rfl | h
      · simp
      · rcases List.mem_append.1 h with h | h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        · exact List.mem_append_left _ h
    have hdd : d ∈ dartsOfList L := by
      obtain ⟨i, rfl⟩ := (mem_listPairs (hg.2.1 l hl)).1 hdf
      exact pr_mem hg hl i
    obtain ⟨d0, hd0, e0⟩ := (hV d.1).2 hlt
    obtain ⟨s, hs, hd0s⟩ := List.mem_flatten.1 hd0
    have hnode : d ∈ (hypermapOfList L).node d0 := by
      rw [list_node_eq hg hn (hNd s hs d0 hd0s)]
      exact ⟨hdd, e0.symm⟩
    exact hdr (hob d (by rw [hff]; exact hdf) (hnorm.2.2.2.2 d0 hd0 hnode))
  have hnew_nd : (newvertex L r x).Nodup := by
    rw [hnv]
    refine ((List.filter_sublist).map Prod.fst).nodup ?_
    have hperm : (x :: (q ++ p)).Perm (p ++ x :: q) :=
      ((List.perm_append_comm).cons x).trans List.perm_middle.symm
    refine (hperm.map Prod.fst).nodup_iff.2 ?_
    rw [← e, map_fst_listPairs]
    exact hu l hl
  have hφ := relabel_injective g.countVertices (newvertex L r x)
  have hfixv : ∀ m ∈ Tame.fgraph g, m.map (relabel g.countVertices (newvertex L r x)) = m := by
    intro m hm
    conv_rhs => rw [← List.map_id m]
    refine List.map_congr_left fun v hv => ?_
    have : v ∈ elementsOfList (Tame.fgraph g) := mem_elements.2 ⟨m, hm, hv⟩
    rw [← hvert] at this
    exact relabel_lt (List.mem_range.1 this)
  refine ⟨L.map (List.map (relabel g.countVertices (newvertex L r x))),
    N.map (List.map (Prod.map (relabel g.countVertices (newvertex L r x))
      (relabel g.countVertices (newvertex L r x)))),
    r.map (Prod.map (relabel g.countVertices (newvertex L r x))
      (relabel g.countVertices (newvertex L r x))),
    Prod.map (relabel g.countVertices (newvertex L r x))
      (relabel g.countVertices (newvertex L r x)) x, ⟨_, hφ.injOn, rfl, rfl⟩, ⟨?_, ?_⟩,
    Or.inr ?_⟩
  · intro f hf
    obtain ⟨h1, h2⟩ := hmatch.1 f hf
    have hfv : f.vertices ∈ Tame.fgraph g := List.mem_map_of_mem (List.mem_filter.1 hf).1
    have e1 : (listPairs f.vertices).map (Prod.map (relabel g.countVertices (newvertex L r x))
        (relabel g.countVertices (newvertex L r x))) = listPairs f.vertices := by
      rw [← listPairs_map, hfixv _ hfv]
    refine ⟨?_, ?_⟩
    · rw [← e1]
      exact List.mem_map_of_mem h1
    · rw [← e1]
      exact (finalList_pm hφ.injOn hg (hNd _ h1) (hNn _ h1)).2 h2
  · rw [quotientList_pm hφ.injOn hg hnorm, ← hmatch.2]
    conv_lhs => rw [← List.map_id (Tame.fgraph g)]
    exact List.map_congr_left fun m hm => (hfixv m hm).symm
  · rw [newvertex_pm hφ hg r hxd, List.length_map]
    have hcount : ((N.map (List.map (Prod.map (relabel g.countVertices (newvertex L r x))
        (relabel g.countVertices (newvertex L r x))))).flatten.map Prod.fst).dedup.length =
        g.countVertices := by
      refine dedup_length_of_mem_iff fun v => ?_
      rw [← List.map_flatten, List.map_map]
      constructor
      · intro hv
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
        have hlt := (hV d.1).1 ⟨d, hd, rfl⟩
        show relabel _ _ d.1 < _
        rw [relabel_lt hlt]
        exact hlt
      · intro hv
        obtain ⟨d, hd, rfl⟩ := (hV v).2 hv
        refine List.mem_map.2 ⟨d, hd, ?_⟩
        show relabel _ _ d.1 = d.1
        exact relabel_lt hv
    rw [hcount]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < (newvertex L r x).length := by simpa using h1
    have hm : (newvertex L r x)[i] ∈ newvertex L r x := List.getElem_mem hi
    rcases relabel_cases g.countVertices (newvertex L r x) (newvertex L r x)[i] with
      ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
    · exact absurd h (hnew_ge _ hm)
    · rw [List.getElem_map, h, hnew_nd.idxOf_getElem i hi]
      simp
    · exact absurd hm h

end

end Kepler.Sample
