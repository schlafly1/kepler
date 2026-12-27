/-
Sample port, stage 6 of `restricted_hypermaps_are_planegraphs_v4`: `max_finals_g_exists`
(`tame/reduction1.hl`, with `UYOUIXG`, `face_iota`, `flag_list_seed`, `bounded_size_finals`,
`seed_finals`, and the lemmas on `Seed` of `tame/tame_list.hl`), from the statement of
`AUQTZYZ_list` (`tame/AUQTZYZ_list.hl`): a face of the list has a loop on its other side, and
the two make a normal family with a dihedral quotient.

* `mem_listPairs_reverse`: the darts of the reversed list;
* `loop_connected`: two darts of a final loop are joined by a contour in the loop;
* `flag_seed` (`flag_list_seed`);
* `seedMap`: the numbering that sends the face to `0, 1, ...` (`face_iota`);
* `seed_cand` (`UYOUIXG`): the seed graph is a candidate;
* `finals_bound` (`bounded_size_finals`), `max_finals_g_exists`.

Not Flyspeck's proofs.  `AuqtzyzList` is a hypothesis here.
-/
import KeplerSample.MakeFinal

namespace Kepler.Sample
open Set Function

/-- The conditions on `g'`, `L'`, `N'` in `max_finals_g_exists`. -/
def MaxCand (L : List (List ℕ)) (p : ℕ) (g : Tame.Graph) (L' : List (List ℕ))
    (N' : List (List (ℕ × ℕ))) : Prop :=
  MatchQuotientList g L' N' ∧ NormalList L' N' ∧ SimpleList (quotientList L' N') ∧ N' ≠ [] ∧
    IsoList L [] L' [] ∧ PlanegraphP p g ∧
    {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧ goodFaces g ∧ FlagList L' N'

/-- The statement of `AUQTZYZ_list`. -/
def AuqtzyzList : Prop :=
  ∀ (L : List (List ℕ)) (l : List ℕ), GoodList L → GoodListNodes L →
    (hypermapOfList L).IsRestricted → l ∈ L →
    ∃ r, NormalList L [listPairs l, r] ∧
      ∃ u : List ℕ, u.Nodup ∧ quotientList L [listPairs l, r] = [u, u.reverse]

/-! ### The reversed list -/

theorem mem_listPairs_reverse {u : List ℕ} (hu : u ≠ []) {d : ℕ × ℕ}
    (h : d ∈ listPairs u.reverse) : eList d ∈ listPairs u := by
  obtain ⟨j, rfl⟩ := (mem_listPairs (by simpa using hu)).1 h
  refine (mem_listPairs hu).2 ⟨-1 - (j + 1), ?_⟩
  have e : (-1 : ℤ) - (j + 1) + 1 = -1 - j := by ring
  unfold pr
  rw [cyc_reverse hu, cyc_reverse hu, e]
  rfl

/-! ### Final loops -/

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

/-- `final_list_face`. -/
theorem finalList_face (hg : GoodList L) {l : List ℕ} (hl : l ∈ L) :
    FinalList L (listPairs l) := by
  intro d hd
  obtain ⟨i, rfl⟩ := (mem_listPairs (hg.2.1 l hl)).1 hd
  unfold fList
  rw [findFace_pr hg hl]

theorem lasts_final (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) (hf : FinalList L r) :
    lastsA (fList L ∘ eList) r = r := by
  rw [lasts_eq_filter hg hend hnorm hr]
  exact List.filter_eq_self.2 fun x hx => decide_eq_true (hf x hx).symm

theorem mem_finalDartList {d : ℕ × ℕ} :
    d ∈ finalDartList L N ↔ ∃ R ∈ N, FinalList L R ∧ d ∈ R := by
  unfold finalDartList
  simp only [List.mem_flatten, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨R, ⟨h1, h2⟩, h3⟩
    exact ⟨R, h1, h2, h3⟩
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ⟨h1, h2⟩, h3⟩

/-! ### Contours -/

theorem contour_single {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) : ContourList L [d] :=
  ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact hd, fun i h => absurd h (by simp)⟩

theorem contour_cons {a b : ℕ × ℕ} {t : List (ℕ × ℕ)} (ha : a ∈ listOfDarts L)
    (hab : OneStepList L a b) (h : ContourList L (b :: t)) : ContourList L (a :: b :: t) := by
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact h.1 x hx
  · cases i with
    | zero => exact hab
    | succ i => exact h.2 i (Nat.lt_of_succ_lt_succ hi)

/-- The path of `k` steps of the face map from a dart. -/
noncomputable def fpath (L : List (List ℕ)) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, u => [u]
  | k + 1, u => u :: fpath L k (fList L u)

theorem fpath_cons (k : ℕ) (u : ℕ × ℕ) : ∃ t, fpath L k u = u :: t := by
  cases k <;> exact ⟨_, rfl⟩

theorem fpath_spec {R : List (ℕ × ℕ)} (hRn : R.Nodup) (hRd : ∀ d ∈ R, d ∈ listOfDarts L)
    (hf : FinalList L R) : ∀ (k : ℕ) (u : ℕ × ℕ), u ∈ R →
    ContourList L (fpath L k u) ∧ (fpath L k u).getLast? = some ((fList L)^[k] u) ∧
      ∀ d ∈ fpath L k u, d ∈ R := by
  intro k
  induction k with
  | zero =>
    intro u hu
    refine ⟨contour_single (hRd u hu), rfl, fun d hd => ?_⟩
    have hd' : d ∈ [u] := hd
    rw [List.mem_singleton.1 hd']
    exact hu
  | succ k ih =>
    intro u hu
    have hfu : fList L u ∈ R := by
      rw [hf u hu]
      exact nextEl_mem hRn hu
    obtain ⟨c, l, m⟩ := ih (fList L u) hfu
    obtain ⟨t, e⟩ := fpath_cons (L := L) k (fList L u)
    show ContourList L (u :: fpath L k (fList L u)) ∧
      (u :: fpath L k (fList L u)).getLast? = some ((fList L)^[k + 1] u) ∧
      ∀ d ∈ u :: fpath L k (fList L u), d ∈ R
    rw [e] at c l m ⊢
    refine ⟨contour_cons (hRd u hu) (Or.inl rfl) c, ?_, fun d hd => ?_⟩
    · rw [List.getLast?_cons_cons, l]
      rw [iterate_succ_apply]
    · rcases List.mem_cons.1 hd with rfl | h
      · exact hu
      · exact m d h

/-- Two darts of a final loop are joined by a contour in the loop. -/
theorem loop_connected {R : List (ℕ × ℕ)} (hRn : R.Nodup) (hRd : ∀ d ∈ R, d ∈ listOfDarts L)
    (hf : FinalList L R) {u v : ℕ × ℕ} (hu : u ∈ R) (hv : v ∈ R) :
    ∃ s : List (ℕ × ℕ), ContourList L s ∧ s ≠ [] ∧ s.head? = some u ∧ s.getLast? = some v ∧
      ∀ d ∈ s, d ∈ R := by
  obtain ⟨k, hk⟩ := closed_all hRn hu (P := fun x => ∃ k, (fList L)^[k] u = x) ⟨0, rfl⟩
    (fun x hx ⟨k, hk⟩ => ⟨k + 1, by rw [iterate_succ_apply', hk, hf x hx]⟩) v hv
  obtain ⟨c, l, m⟩ := fpath_spec hRn hRd hf k u hu
  obtain ⟨t, e⟩ := fpath_cons (L := L) k u
  refine ⟨fpath L k u, c, ?_, ?_, by rw [l, hk], m⟩
  · rw [e]
    exact List.cons_ne_nil _ _
  · rw [e]
    rfl

/-! ### `flag_list_seed` -/

/-- `flag_list_seed`: a family of a final loop and a loop with the reversed core is a flag. -/
theorem flag_seed {F r : List (ℕ × ℕ)} {u : List ℕ} (hg : GoodList L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hnorm : NormalList L [F, r])
    (hF : FinalList L F) (hu : u ≠ []) (hcF : core L F = u) (hcr : core L r = u.reverse) :
    FlagList L [F, r] := by
  have hFN : F ∈ [F, r] := by simp
  have hrN : r ∈ [F, r] := by simp
  have hpF : listPairs u = F := by
    rw [← hcF, core_pairs hg hnorm hFN]
    exact lasts_final hg hend hnorm hFN hF
  have hpr : listPairs u.reverse = lastsA (fList L ∘ eList) r := by
    rw [← hcr]
    exact core_pairs hg hnorm hrN
  have key1 : ∀ y ∈ lastsA (fList L ∘ eList) r, eList y ∈ F := by
    intro y hy
    rw [← hpF]
    exact mem_listPairs_reverse hu (hpr ▸ hy)
  have key2 : ∀ d ∈ F, eList d ∈ r := by
    intro d hd
    refine (lasts_sublist (fList L ∘ eList) r).subset ?_
    rw [← hpr]
    exact mem_listPairs_reverse (u := u.reverse) (by simpa using hu)
      (by rw [List.reverse_reverse, hpF]; exact hd)
  have cross : ∀ A ∈ [F, r], ∀ B ∈ [F, r], FinalList L B → (∀ d ∈ A, eList d ∈ B) →
      ∀ a ∈ A, ∀ b ∈ B, ∃ s : List (ℕ × ℕ), ContourList L s ∧ s ≠ [] ∧ s.head? = some a ∧
        s.getLast? = some b ∧ ∀ d ∈ s, d ∈ A ∨ d ∈ B := by
    intro A hA B hB hfB hAB a ha b hb
    obtain ⟨hBd, hBn, -⟩ := loop_facts hnorm hB
    have hw : fList L (eList a) ∈ B := by
      rw [hfB _ (hAB a ha)]
      exact nextEl_mem hBn (hAB a ha)
    obtain ⟨s, c, hne, hh, hl, hm⟩ := loop_connected hBn hBd hfB hw hb
    obtain ⟨t, rfl⟩ : ∃ t, s = fList L (eList a) :: t := by
      cases s with
      | nil => exact absurd rfl hne
      | cons x t =>
        rw [List.head?_cons] at hh
        exact ⟨t, by rw [Option.some.inj hh]⟩
    refine ⟨a :: fList L (eList a) :: t,
      contour_cons ((loop_facts hnorm hA).1 a ha) (Or.inr rfl) c, List.cons_ne_nil _ _, rfl,
      by rw [List.getLast?_cons_cons]; exact hl, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | h
    · exact Or.inl ha
    · exact Or.inr (hm d h)
  have same : ∀ A ∈ [F, r], FinalList L A → ∀ a ∈ A, ∀ b ∈ A,
      ∃ s : List (ℕ × ℕ), ContourList L s ∧ s ≠ [] ∧ s.head? = some a ∧
        s.getLast? = some b ∧ ∀ d ∈ s, d ∈ A ∨ d ∈ A := by
    intro A hA hfA a ha b hb
    obtain ⟨hAd, hAn, -⟩ := loop_facts hnorm hA
    obtain ⟨s, c, hne, hh, hl, hm⟩ := loop_connected hAn hAd hfA ha hb
    exact ⟨s, c, hne, hh, hl, fun d hd => Or.inl (hm d hd)⟩
  refine ⟨?_, ?_⟩
  · intro a ha b hb
    obtain ⟨A, hA, hfA, haA⟩ := mem_finalDartList.1 ha
    obtain ⟨B, hB, hfB, hbB⟩ := mem_finalDartList.1 hb
    have conv : (∃ s : List (ℕ × ℕ), ContourList L s ∧ s ≠ [] ∧ s.head? = some a ∧
        s.getLast? = some b ∧ ∀ d ∈ s, d ∈ A ∨ d ∈ B) →
        ∃ s : List (ℕ × ℕ), ContourList L s ∧ s ≠ [] ∧ s.head? = some a ∧
          s.getLast? = some b ∧ ∀ d ∈ s, d ∈ finalDartList L [F, r] := by
      rintro ⟨s, c, hne, hh, hl, hm⟩
      exact ⟨s, c, hne, hh, hl, fun d hd => (hm d hd).elim
        (fun h => mem_finalDartList.2 ⟨A, hA, hfA, h⟩)
        (fun h => mem_finalDartList.2 ⟨B, hB, hfB, h⟩)⟩
    apply conv
    have hAc : A = F ∨ A = r := by simpa using hA
    have hBc : B = F ∨ B = r := by simpa using hB
    rcases hAc with e1 | e1 <;> rcases hBc with e2 | e2
    · rw [e2, ← e1]
      exact same A hA hfA a haA b (by rw [e1, ← e2]; exact hbB)
    · refine cross A hA B hB hfB (fun d hd => ?_) a haA b hbB
      rw [e2]
      exact key2 d (e1 ▸ hd)
    · refine cross A hA B hB hfB (fun d hd => ?_) a haA b hbB
      rw [e2]
      refine key1 d ?_
      rw [lasts_final hg hend hnorm hrN (e1 ▸ hfA)]
      exact e1 ▸ hd
    · rw [e2, ← e1]
      exact same A hA hfA a haA b (by rw [e1, ← e2]; exact hbB)
  · intro r' p y hy hp hr' hnf
    have hr'c : r' = F ∨ r' = r := by simpa using hr'
    have e : r' = r := by
      rcases hr'c with e | e
      · exact absurd (e ▸ hF) hnf
      · exact e
    rw [e] at hp
    have hyl : y ∈ lastsA (fList L ∘ eList) r :=
      List.mem_map.2 ⟨p, hp, by rw [List.getLastD_eq_getLast?, hy]; rfl⟩
    exact mem_finalDartList.2 ⟨F, hFN, hF, key1 y hyl⟩

end

/-! ### The seed graph -/

theorem foldr_max_exists : ∀ L : List (List ℕ), L ≠ [] →
    ∃ l ∈ L, l.length = (L.map List.length).foldr max 0 := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    by_cases ht : t = []
    · subst ht
      exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨l, hl, e⟩ := ih ht
      simp only [List.map_cons, List.foldr_cons]
      rcases le_total a.length ((t.map List.length).foldr max 0) with h | h
      · exact ⟨l, List.mem_cons_of_mem _ hl, by rw [max_eq_right h]; exact e⟩
      · exact ⟨a, List.mem_cons_self, by rw [max_eq_left h]⟩

/-- `face_iota`: the entries of the face get their places, the others are moved above. -/
def seedMap (l : List ℕ) (v : ℕ) : ℕ := if v ∈ l then l.idxOf v else v + l.length

theorem seedMap_injective (l : List ℕ) : Injective (seedMap l) := by
  intro a b h
  by_cases ha : a ∈ l <;> by_cases hb : b ∈ l <;> simp only [seedMap, ha, hb, reduceIte] at h
  · exact idxOf_eq ha hb h
  · have := List.idxOf_lt_length_iff.2 ha
    omega
  · have := List.idxOf_lt_length_iff.2 hb
    omega
  · omega

theorem seedMap_map {l : List ℕ} (hn : l.Nodup) : l.map (seedMap l) = List.range l.length := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, seedMap, List.getElem_mem, reduceIte]
  exact hn.idxOf_getElem i hi

theorem simple_seed (n : ℕ) : SimpleList [List.range n, (List.range n).reverse] := by
  refine ⟨fun l hl => ?_, fun v hv => ?_⟩
  · have : l = List.range n ∨ l = (List.range n).reverse := by simpa using hl
    rcases this with rfl | rfl
    · exact List.nodup_range
    · exact List.nodup_reverse.2 List.nodup_range
  · have hv' : v < n := by simpa using hv
    simp [hv']

theorem goodFaces_seed (p : ℕ) : goodFaces (Tame.Seed p) := by
  intro v hv
  have hv' : v < p + 3 := List.mem_range.1 hv
  have e1 : (Tame.Seed p).facesAt v = (Tame.Seed p).faces := by
    simp [Tame.Seed, Tame.graph, Tame.Graph.facesAt, Tame.maxGon, List.getD_eq_getElem?_getD,
      hv']
  have e2 : facesAtV2 (Tame.Seed p) v = (Tame.Seed p).faces := by
    simp [facesAtV2, Tame.Seed, Tame.graph, Tame.maxGon, hv']
  rw [e1, e2]

/-- `UYOUIXG`, with the other conditions of `max_finals_g_exists`: the seed graph is a
candidate. -/
theorem seed_cand (aq : AuqtzyzList) {L : List (List ℕ)} {p : ℕ} (hg : GoodList L)
    (hn : GoodListNodes L) (hp : (L.map List.length).foldr max 0 - 3 = p)
    (hr : (hypermapOfList L).IsRestricted) : ∃ L' N', MaxCand L p (Tame.Seed p) L' N' := by
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hr.2.2.2.2.1
  have hL : L ≠ [] := by
    intro hL
    apply hr.1
    rw [(good_elms hg).1, hL]
    ext d
    simp [dartsOfList, listOfDarts]
  obtain ⟨l, hl, hlen⟩ := foldr_max_exists L hL
  have h3 : 3 ≤ l.length := by
    have := hr.2.2.2.2.2.2.2.2 (pr l 0) (by rw [(good_elms hg).1]; exact pr_mem hg hl 0)
    rwa [face_orbit hg hl, faceDarts_ncard hg hl] at this
  have hlp : l.length = p + 3 := by omega
  obtain ⟨r, hnorm, u, -, hq⟩ := aq L l hg hn hr hl
  have hFN : listPairs l ∈ [listPairs l, r] := by simp
  have hF := finalList_face hg hl
  have hcF : core L (listPairs l) = l := by
    rw [core_eq_lasts hg hnorm hFN, lasts_final hg hend hnorm hFN hF, map_fst_listPairs]
  have hq' : [core L (listPairs l), core L r] = [u, u.reverse] := hq
  simp only [List.cons.injEq, and_true] at hq'
  obtain ⟨h1, hcr⟩ := hq'
  rw [← h1, hcF] at hcr
  -- the new numbering
  have hφ := seedMap_injective l
  have hmap : l.map (seedMap l) = List.range (p + 3) := by rw [seedMap_map (hu l hl), hlp]
  have hiso : IsoList L [] (L.map (List.map (seedMap l))) [] := ⟨_, hφ.injOn, rfl, rfl⟩
  have hg' := goodList_map hφ.injOn hg
  have hnorm' := normalList_pm hφ.injOn hg hnorm
  have hend' : (hypermapOfList (L.map (List.map (seedMap l)))).IsEdgeNondegenerate :=
    (isoList_restricted hg' (isoList_symm_nil hiso) hr).2.2.2.2.2.2.1
  have hQ : quotientList (L.map (List.map (seedMap l)))
      ([listPairs l, r].map (List.map (Prod.map (seedMap l) (seedMap l)))) =
      [List.range (p + 3), (List.range (p + 3)).reverse] := by
    rw [quotientList_pm hφ.injOn hg hnorm]
    show [(core L (listPairs l)).map (seedMap l), (core L r).map (seedMap l)] = _
    rw [hcF, hcr, List.map_reverse, hmap]
  have hF' : FinalList (L.map (List.map (seedMap l)))
      ((listPairs l).map (Prod.map (seedMap l) (seedMap l))) :=
    (finalList_pm hφ.injOn hg (loop_facts hnorm hFN).1 (loop_facts hnorm hFN).2.1).2 hF
  have hQ' : [core (L.map (List.map (seedMap l)))
        ((listPairs l).map (Prod.map (seedMap l) (seedMap l))),
      core (L.map (List.map (seedMap l))) (r.map (Prod.map (seedMap l) (seedMap l)))] =
      [List.range (p + 3), (List.range (p + 3)).reverse] := hQ
  simp only [List.cons.injEq, and_true] at hQ'
  have hflag : FlagList (L.map (List.map (seedMap l)))
      ([listPairs l, r].map (List.map (Prod.map (seedMap l) (seedMap l)))) :=
    flag_seed hg' hend' hnorm' hF' (by simp) hQ'.1 hQ'.2
  refine ⟨_, _, ⟨fun f hf => ?_, hQ.symm⟩, hnorm', ?_, List.cons_ne_nil _ _, hiso,
    Tame.RTranCl.refl _, ?_, goodFaces_seed p, hflag⟩
  · have hf' : f = ⟨List.range (p + 3), true⟩ := by
      simpa [Tame.Seed, Tame.graph, Tame.Graph.finals, Tame.maxGon] using hf
    rw [hf']
    show listPairs (List.range (p + 3)) ∈ _ ∧ FinalList _ (listPairs (List.range (p + 3)))
    have e : listPairs (List.range (p + 3)) =
        (listPairs l).map (Prod.map (seedMap l) (seedMap l)) := by
      rw [← hmap, listPairs_map]
    rw [e]
    exact ⟨List.mem_cons_self, hF'⟩
  · rw [hQ]
    exact simple_seed _
  · refine Set.ext fun v => ?_
    rw [mem_elements]
    show v ∈ List.range (p + 3) ↔
      ∃ l ∈ [List.range (p + 3), (List.range (p + 3)).reverse], v ∈ l
    simp

/-! ### `max_finals_g_exists` -/

theorem length_le_flatten {α : Type} : ∀ N : List (List α), (∀ s ∈ N, s ≠ []) →
    N.length ≤ N.flatten.length := by
  intro N
  induction N with
  | nil => intro _; exact Nat.le_refl _
  | cons s t ih =>
    intro h
    have h1 := List.length_pos_iff.2 (h s List.mem_cons_self)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- `bounded_size_finals`. -/
theorem finals_bound {L L' : List (List ℕ)} {N' : List (List (ℕ × ℕ))} {g : Tame.Graph}
    (hiso : IsoList L [] L' []) (hnorm : NormalList L' N') (hm : MatchQuotientList g L' N') :
    g.finals.length ≤ (listOfDarts L).length := by
  obtain ⟨φ, -, rfl, -⟩ := hiso
  have h1 : g.finals.length ≤ g.faces.length := List.length_filter_le _ _
  have h2 : g.faces.length = N'.length := by
    have := congrArg List.length hm.2
    simpa [Tame.fgraph, quotientList] using this
  have h3 := length_le_flatten N' hnorm.2.1
  have h4 : N'.flatten.length ≤ (listOfDarts (L.map (List.map φ))).length := by
    refine (List.subperm_of_subset hnorm.1 fun d hd => ?_).length_le
    obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd
    exact (loop_facts hnorm hs).1 d hds
  rw [listOfDarts_map, List.length_map] at h4
  omega

/-- `max_finals_g_exists`, from the statement of `AUQTZYZ_list`. -/
theorem max_finals_g_exists (aq : AuqtzyzList) {L : List (List ℕ)} {p : ℕ} (hg : GoodList L)
    (hn : GoodListNodes L) (hp : (L.map List.length).foldr max 0 - 3 = p)
    (hr : (hypermapOfList L).IsRestricted) :
    ∃ g' L' N', MaxCand L p g' L' N' ∧
      ∀ g'' L'' N'', MaxCand L p g'' L'' N'' → g''.finals.length ≤ g'.finals.length := by
  have hne : {n | ∃ g L' N', MaxCand L p g L' N' ∧ g.finals.length = n}.Nonempty := by
    obtain ⟨L', N', hc⟩ := seed_cand aq hg hn hp hr
    exact ⟨_, _, L', N', hc, rfl⟩
  have hbdd : BddAbove {n | ∃ g L' N', MaxCand L p g L' N' ∧ g.finals.length = n} := by
    refine ⟨(listOfDarts L).length, ?_⟩
    rintro n ⟨g, L', N', hc, rfl⟩
    exact finals_bound hc.2.2.2.2.1 hc.2.1 hc.1
  obtain ⟨g', L', N', hc, e⟩ := Nat.sSup_mem hne hbdd
  refine ⟨g', L', N', hc, fun g'' L'' N'' hc' => ?_⟩
  rw [e]
  exact le_csSup hbdd ⟨g'', L'', N'', hc', rfl⟩

end Kepler.Sample
