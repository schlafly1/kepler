/-
Sample port, stage 20 of `restricted_hypermaps_are_planegraphs_v4`: the core of a loop of a
normal list, from the list of the first entries of its darts.

A dart of a loop of a normal list is the last dart of its atom when the next dart of the loop
is at another vertex.  So the core of the loop is the list of the first entries of its darts
with every run of equal entries replaced by one entry.

* `cmp`: the entries of a list that differ from the next entry;
* `cmp_rep`, `cmp_blocks`, `cmp_snoc`;
* `cmp_filter`: `cmp` and the filter by "the next dart is at another vertex";
* `last_iff`, `core_cmp`: the core of a loop of a normal list;
* `nList_facts`, `nList_iter`, `nd_fst`, `nd_block`: the darts at the node of a dart;
* `count_ge_two`: a vertex of a dart is at least twice in the list.
-/
import KeplerSample.QuotStep

namespace Kepler.Sample
open Set Function

/-- The entries of a list that differ from the next entry. -/
def cmp : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: t => if a = b then cmp (b :: t) else a :: cmp (b :: t)

theorem cmp_cons_cons (a b : ℕ) (t : List ℕ) :
    cmp (a :: b :: t) = if a = b then cmp (b :: t) else a :: cmp (b :: t) := by
  rw [cmp]

theorem cmp_same (c : ℕ) (X : List ℕ) : cmp (c :: c :: X) = cmp (c :: X) := by
  rw [cmp_cons_cons]
  simp

theorem cmp_rep (c c' : ℕ) (t : List ℕ) (h : c ≠ c') : ∀ k,
    cmp (List.replicate (k + 1) c ++ c' :: t) = c :: cmp (c' :: t) := by
  intro k
  induction k with
  | zero =>
    show cmp (c :: c' :: t) = _
    rw [cmp_cons_cons]
    simp only [h, ↓reduceIte]
  | succ k ih =>
    have e : List.replicate (k + 1 + 1) c ++ c' :: t =
        c :: c :: (List.replicate k c ++ c' :: t) := by
      simp [List.replicate_succ]
    have e' : List.replicate (k + 1) c ++ c' :: t = c :: (List.replicate k c ++ c' :: t) := by
      simp [List.replicate_succ]
    rw [e, cmp_same, ← e', ih]

theorem cmp_blocks (ks : ℕ → ℕ) (c' : ℕ) (t : List ℕ) : ∀ vs : List ℕ, (vs ++ [c']).Nodup →
    cmp ((vs.map fun v => List.replicate (ks v + 1) v).flatten ++ c' :: t) =
      vs ++ cmp (c' :: t) := by
  intro vs
  induction vs with
  | nil =>
    intro _
    rfl
  | cons v vs ih =>
    intro hn
    have hn' : (vs ++ [c']).Nodup := (List.nodup_cons.1 hn).2
    have ih' := ih hn'
    rw [List.map_cons, List.flatten_cons, List.append_assoc]
    cases vs with
    | nil =>
      have hv : v ≠ c' := by
        intro e
        apply (List.nodup_cons.1 hn).1
        simp [e]
      exact cmp_rep v c' t hv (ks v)
    | cons v2 vs' =>
      have hv : v ≠ v2 := by
        intro e
        apply (List.nodup_cons.1 hn).1
        simp [e]
      have e2 : ((v2 :: vs').map fun v => List.replicate (ks v + 1) v).flatten ++ c' :: t =
          v2 :: ((List.replicate (ks v2) v2 ++
            (vs'.map fun v => List.replicate (ks v + 1) v).flatten) ++ c' :: t) := by
        simp [List.replicate_succ]
      rw [e2] at ih' ⊢
      rw [cmp_rep v v2 _ hv (ks v)]
      exact congrArg (v :: ·) ih'

theorem cmp_snoc (a : ℕ) : ∀ X : List ℕ, cmp (X ++ [a, a]) = cmp (X ++ [a]) := by
  intro X
  induction X with
  | nil => simp [cmp]
  | cons x X ih =>
    cases X with
    | nil => by_cases h : x = a <;> simp [cmp, h]
    | cons x2 X =>
      have ih' : cmp (x2 :: (X ++ [a, a])) = cmp (x2 :: (X ++ [a])) := ih
      show cmp (x :: x2 :: (X ++ [a, a])) = cmp (x :: x2 :: (X ++ [a]))
      rw [cmp_cons_cons, cmp_cons_cons, ih']

theorem cmp_filter (φ : ℕ × ℕ → ℕ) : ∀ (W U : List (ℕ × ℕ)) (v0 : ℕ × ℕ) (V : List (ℕ × ℕ)),
    (U ++ W ++ v0 :: V).Nodup →
    (W.filter fun d => decide (φ (nextEl (U ++ W ++ v0 :: V) d) ≠ φ d)).map φ =
      cmp (W.map φ ++ [φ v0]) := by
  intro W
  induction W with
  | nil =>
    intro U v0 V _
    simp [cmp]
  | cons a W ih =>
    intro U v0 V hs
    have e : U ++ a :: W ++ v0 :: V = (U ++ [a]) ++ W ++ v0 :: V := by simp
    have ih' := ih (U ++ [a]) v0 V (e ▸ hs)
    rw [← e] at ih'
    cases W with
    | nil =>
      have e2 : U ++ [a] ++ v0 :: V = U ++ a :: v0 :: V := by simp
      have hn : nextEl (U ++ a :: v0 :: V) a = v0 := nextEl_mid (e2 ▸ hs)
      by_cases h : φ a = φ v0
      · simp [cmp, hn, h]
      · have h' : ¬ φ v0 = φ a := fun e => h e.symm
        simp [cmp, hn, h, h']
    | cons b W =>
      have e2 : U ++ a :: b :: W ++ v0 :: V = U ++ a :: b :: (W ++ v0 :: V) := by simp
      have hn : nextEl (U ++ a :: b :: (W ++ v0 :: V)) a = b := nextEl_mid (e2 ▸ hs)
      have hc : cmp ((a :: b :: W).map φ ++ [φ v0]) =
          if φ a = φ b then cmp ((b :: W).map φ ++ [φ v0])
          else φ a :: cmp ((b :: W).map φ ++ [φ v0]) := cmp_cons_cons _ _ _
      rw [hc, List.filter_cons, ← ih']
      by_cases h : φ a = φ b
      · simp [hn, h]
      · have h' : ¬ φ b = φ a := fun e => h e.symm
        simp [hn, h, h']

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem dart_ne (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) : d.1 ≠ d.2 := by
  intro e
  apply eList_ne hg hend hd
  show (d.2, d.1) = d
  exact Prod.ext e.symm e

/-- A dart of a loop of a normal list is the last dart of its atom when the next dart is at
another vertex. -/
theorem last_iff (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {s : List (ℕ × ℕ)} (hs : s ∈ N) {d : ℕ × ℕ} (hd : d ∈ s) :
    nextEl s d = fList L d ↔ (nextEl s d).1 ≠ d.1 := by
  have h := hnorm.2.2.2.1 s hs d hd
  constructor
  · intro e
    rw [e, fList_fst hg h.1]
    exact (dart_ne hg hend h.1).symm
  · intro hne
    rcases h.2 with e | e
    · exact e
    · exfalso
      apply hne
      rw [e, fList_fst hg (eList_mem hg h.1)]
      rfl

theorem core_cmp (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {s : List (ℕ × ℕ)} (hs : s ∈ N) :
    core L s = cmp (s.map Prod.fst) ++ [(s.getLastD default).1] := by
  have hsn := (loop_facts hnorm hs).2.1
  have hfl : nextEl s (s.getLastD default) = fList L (s.getLastD default) := hnorm.2.2.1 s hs
  rw [core_filter hg hend hnorm hs]
  have hQ : (s.filter fun d => decide (nextEl s d = fList L d)) =
      s.filter fun d => decide ((nextEl s d).1 ≠ d.1) :=
    List.filter_congr fun d hd => by
      rw [decide_eq_decide]
      exact last_iff hg hend hnorm hs hd
  rw [hQ]
  rcases List.eq_nil_or_concat s with e | ⟨W, v0, e⟩
  · exact absurd e (hnorm.2.1 s hs)
  · rw [List.concat_eq_append] at e
    subst e
    have hl : (W ++ [v0]).getLastD default = v0 := by simp
    rw [hl] at hfl ⊢
    have hq0 : decide ((nextEl (W ++ [v0]) v0).1 ≠ v0.1) = true :=
      decide_eq_true ((last_iff hg hend hnorm hs (by simp)).1 hfl)
    have hc : (W.filter fun d => decide ((nextEl (W ++ [v0]) d).1 ≠ d.1)).map Prod.fst =
        cmp (W.map Prod.fst ++ [v0.1]) := cmp_filter Prod.fst W [] v0 [] hsn
    have hf0 : ([v0].filter fun d => decide ((nextEl (W ++ [v0]) d).1 ≠ d.1)) = [v0] :=
      List.filter_eq_self.2 fun d hd => by
        rw [List.mem_singleton.1 hd]
        exact hq0
    rw [List.filter_append, hf0, List.map_append, hc, List.map_append]
    rfl

theorem nList_facts (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    nList L d ∈ dartsOfList L ∧ (nList L d).1 = d.1 ∧
      ((hypermapOfList L).IsNodeNondegenerate → nList L d ≠ d) := by
  have e : (hypermapOfList L).nodeMap d = nList L d := by
    rw [(good_elms hg).2.2.1, res_mem hd]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
    rw [← e, node_pr hg hl]
    exact eList_mem hg (pr_mem hg hl _)
  · rw [← e]
    exact node_fst hg hd
  · intro hnn
    rw [← e]
    exact hnn d (by rw [(good_elms hg).1]; exact hd)

theorem nList_iter (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) (i : ℕ) :
    (nList L)^[i] d ∈ dartsOfList L ∧ ((nList L)^[i] d).1 = d.1 := by
  induction i with
  | zero => exact ⟨hd, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2, -⟩ := nList_facts hg ih.1
    have e : (nList L)^[i + 1] d = nList L ((nList L)^[i] d) := iterate_succ_apply' _ _ _
    rw [e]
    exact ⟨h1, h2.trans ih.2⟩

theorem nd_fst (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) (k : ℕ) :
    ((Tame.upt 1 k).map fun i => (nList L)^[i] d).map Prod.fst = List.replicate (k - 1) d.1 := by
  rw [List.map_map]
  have e : (Tame.upt 1 k).map (Prod.fst ∘ fun i => (nList L)^[i] d) =
      (Tame.upt 1 k).map fun _ => d.1 :=
    List.map_congr_left fun i _ => (nList_iter hg hd i).2
  rw [e, List.map_const']
  simp [Tame.upt]

theorem nd_block (hg : GoodList L) : ∀ l : List (ℕ × ℕ), (∀ d ∈ l, d ∈ dartsOfList L) →
    (((l.map fun d => (Tame.upt 1 (L.flatten.count d.1)).map
      fun i => (nList L)^[i] d).flatten).reverse).map Prod.fst =
    (((l.map Prod.fst).reverse).map fun v => List.replicate (L.flatten.count v - 1) v).flatten := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons d l ih =>
    intro hl
    have ih' := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.flatten_cons, List.reverse_append, List.map_append,
      List.reverse_cons, List.flatten_append, List.flatten_nil, List.append_nil]
    have hnd := nd_fst hg (hl d List.mem_cons_self) (L.flatten.count d.1)
    have key : ∀ (X : List (ℕ × ℕ)) (k c : ℕ), X.map Prod.fst = List.replicate k c →
        X.reverse.map Prod.fst = List.replicate k c := fun X k c h => by
      rw [List.map_reverse, h, List.reverse_replicate]
    rw [ih', key _ _ _ hnd]
    simp

theorem count_ge_two (hg : GoodList L) (hnn : (hypermapOfList L).IsNodeNondegenerate)
    {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) : 2 ≤ L.flatten.count d.1 := by
  obtain ⟨h1, h2, h3⟩ := nList_facts hg hd
  have e0 : ∀ l : List ℕ, (listPairs l).map Prod.fst = l := fun l => by
    unfold listPairs
    apply List.map_fst_zip
    simp
  have e : (listOfDarts L).map Prod.fst = L.flatten := by
    unfold listOfDarts
    rw [List.map_flatten, List.map_map, List.map_congr_left (f := List.map Prod.fst ∘ listPairs) (g := id) (fun l _ => e0 l),
      List.map_id]
  have hsub : [d, nList L d].Subperm (listOfDarts L) := by
    refine List.subperm_of_subset (by simp [Ne.symm (h3 hnn)]) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hd
    · exact h1
  have hle := hsub.countP_le ((· == d.1) ∘ Prod.fst)
  rw [← e]
  show 2 ≤ List.countP (· == d.1) ((listOfDarts L).map Prod.fst)
  rw [List.countP_map]
  refine Nat.le_trans ?_ hle
  simp [List.countP_cons, h2]

end

end Kepler.Sample
