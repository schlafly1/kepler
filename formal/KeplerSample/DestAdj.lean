/-
Sample port, stage 27 of `restricted_hypermaps_are_planegraphs_v4`: consecutive vertices of
`dest_triple_full` of the core triples that are joined by a dart of the quotient list are
consecutive in the core (the last conclusion of `assumption_setK10`, `tame/reduction5.hl`).

Two consecutive entries `some a`, `some b` of `dest_triple_full c v uvns` are consecutive in `c`,
or `(a, b, 0)` is one of the triples.  For the core triples, a triple `(a, b, 0)` comes from a
step without new darts, and then `(a, b)` is the dart `ytrans i`, which is not a dart of the
quotient list.

* `Adj`, `optRel`, `adj_append`, `adj_snoc`: lists of entries whose consecutive entries are
  related;
* `adj_run`, `adj_tail`, `adj_nones`, `dt_adj`, `dtf_adj`: `dest_triple_full`;
* `no_new_not_dart`: a step without new darts;
* `vs_adj`.
-/
import KeplerSample.VsOrder

namespace Kepler.Sample
open Set Function

/-- Consecutive entries of `Y` are related by `R`. -/
def Adj (R : Option ℕ → Option ℕ → Prop) (Y : List (Option ℕ)) : Prop :=
  ∀ j o1 o2, Y[j]? = some o1 → Y[j + 1]? = some o2 → R o1 o2

/-- The relation on entries: two vertices are related by `P`. -/
def optRel (P : ℕ → ℕ → Prop) (o1 o2 : Option ℕ) : Prop :=
  ∀ a b, o1 = some a → o2 = some b → P a b

section
variable {R : Option ℕ → Option ℕ → Prop}

theorem adj_append {Y Z : List (Option ℕ)} (hY : Adj R Y) (hZ : Adj R Z)
    (hj : ∀ o1 o2, Y.getLast? = some o1 → Z.head? = some o2 → R o1 o2) : Adj R (Y ++ Z) := by
  intro j o1 o2 h1 h2
  rcases Nat.lt_trichotomy (j + 1) Y.length with h | h | h
  · rw [List.getElem?_append_left (by omega)] at h1 h2
    exact hY j o1 o2 h1 h2
  · rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getElem?_append_right (by omega), show j + 1 - Y.length = 0 by omega] at h2
    refine hj o1 o2 ?_ ?_
    · rw [List.getLast?_eq_getElem?, show Y.length - 1 = j by omega]
      exact h1
    · rw [List.head?_eq_getElem?]
      exact h2
  · rw [List.getElem?_append_right (by omega)] at h1
    rw [List.getElem?_append_right (by omega),
      show j + 1 - Y.length = j - Y.length + 1 by omega] at h2
    exact hZ (j - Y.length) o1 o2 h1 h2

theorem adj_single (o : Option ℕ) : Adj R [o] := by
  intro j o1 o2 _ h2
  rw [List.getElem?_eq_none (by simp)] at h2
  cases h2

theorem adj_snoc {Y : List (Option ℕ)} {o : Option ℕ} (hY : Adj R Y)
    (hj : ∀ o1, Y.getLast? = some o1 → R o1 o) : Adj R (Y ++ [o]) :=
  adj_append hY (adj_single o) fun o1 o2 h1 h2 => by
    have e : o = o2 := by simpa using h2
    rw [← e]
    exact hj o1 h1

end

section
variable {c : List ℕ} {P : ℕ → ℕ → Prop}

/-- A run of elements of `c` after the last entry. -/
theorem adj_run (hc : c.Nodup) (hnext : ∀ a ∈ c, P a (nextEl c a)) {sofar : List (Option ℕ)}
    {w : ℕ} (hs : Adj (optRel P) sofar) (hl : sofar.getLast? = some (some w)) (hw : w ∈ c) :
    ∀ k, Adj (optRel P) (sofar ++ (List.range k).map fun j => some ((nextEl c)^[j + 1] w)) ∧
      (sofar ++ (List.range k).map fun j => some ((nextEl c)^[j + 1] w)).getLast? =
        some (some ((nextEl c)^[k] w)) := by
  intro k
  induction k with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.append_nil]
    exact ⟨hs, hl⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    refine ⟨adj_snoc ih.1 fun o1 h1 => ?_, List.getLast?_concat⟩
    rw [ih.2] at h1
    cases h1
    intro a b ea eb
    cases ea
    cases eb
    rw [iterate_succ_apply']
    exact hnext _ (nextEl_iter_mem hc hw k)

/-- The stretch from the vertex after the last entry `w` up to `u`. -/
theorem adj_tail (hc : c.Nodup) (hnext : ∀ a ∈ c, P a (nextEl c a)) {sofar : List (Option ℕ)}
    {w u : ℕ} (hs : Adj (optRel P) sofar) (hl : sofar.getLast? = some (some w)) (hw : w ∈ c)
    (hu : u ∈ c) :
    Adj (optRel P)
        (sofar ++ (if w = u then [] else (Tame.between c w u).map some ++ [some u])) ∧
      (sofar ++ (if w = u then [] else (Tame.between c w u).map some ++ [some u])).getLast? =
        some (some u) := by
  by_cases e : w = u
  · subst e
    simp only [↓reduceIte, List.append_nil]
    exact ⟨hs, hl⟩
  · simp only [e, ↓reduceIte]
    obtain ⟨hm, em⟩ := indexf_spec hc hw hu
    have h1 : 1 ≤ indexf w u c := by
      by_contra hc0
      exact e (indexf_eq_zero hc hw hu (by omega))
    generalize indexf w u c = m at *
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst em
    rw [between_iter hc hw h1 hm, List.map_map, ← List.append_assoc]
    simp only [Nat.add_sub_cancel]
    obtain ⟨r1, r2⟩ := adj_run hc hnext hs hl hw m'
    refine ⟨adj_snoc r1 fun o1 h1' => ?_, List.getLast?_concat⟩
    have h1' := r2.symm.trans h1'
    cases h1'
    intro a b ea eb
    cases ea
    cases eb
    rw [iterate_succ_apply']
    exact hnext _ (nextEl_iter_mem hc hw m')

/-- The entries `none` of a triple and its second vertex. -/
theorem adj_nones {sofar : List (Option ℕ)} {u v0 n : ℕ} (hs : Adj (optRel P) sofar)
    (hl : sofar.getLast? = some (some u)) (h0 : n = 0 → P u v0) :
    Adj (optRel P) (sofar ++ List.replicate n none ++ [some v0]) ∧
      (sofar ++ List.replicate n none ++ [some v0]).getLast? = some (some v0) := by
  refine ⟨?_, List.getLast?_concat⟩
  have hk : ∀ k, Adj (optRel P) (sofar ++ List.replicate k none) ∧
      (0 < k → (sofar ++ List.replicate k none).getLast? = some none) := by
    intro k
    induction k with
    | zero =>
      simp only [List.replicate_zero, List.append_nil]
      exact ⟨hs, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc]
      refine ⟨adj_snoc ih.1 fun o1 _ => ?_, fun _ => List.getLast?_concat⟩
      intro a b _ eb
      cases eb
  cases n with
  | zero =>
    simp only [List.replicate_zero, List.append_nil]
    refine adj_snoc hs fun o1 h1 => ?_
    rw [hl] at h1
    cases h1
    intro a b ea eb
    cases ea
    cases eb
    exact h0 rfl
  | succ n =>
    refine adj_snoc (hk (n + 1)).1 fun o1 h1 => ?_
    rw [(hk (n + 1)).2 (Nat.succ_pos n)] at h1
    cases h1
    intro a b ea
    cases ea

theorem dt_adj (hc : c.Nodup) (hnext : ∀ a ∈ c, P a (nextEl c a)) :
    ∀ (uvns : List (ℕ × ℕ × ℕ)) (sofar : List (Option ℕ)) (w : ℕ), Adj (optRel P) sofar →
    sofar.getLast? = some (some w) → w ∈ c → (∀ t ∈ uvns, t.1 ∈ c ∧ t.2.1 ∈ c) →
    (∀ t ∈ uvns, t.2.2 = 0 → P t.1 t.2.1) → Adj (optRel P) (destTriple0 c sofar uvns) := by
  intro uvns
  induction uvns with
  | nil =>
    intro sofar w hs _ _ _ _
    have e : destTriple0 c sofar [] = sofar := by simp [destTriple0]
    rw [e]
    exact hs
  | cons t rest ih =>
    intro sofar w hs hl hw ht hP0
    obtain ⟨u, v0, n⟩ := t
    obtain ⟨hu, hv0⟩ := ht (u, v0, n) List.mem_cons_self
    have hu : u ∈ c := hu
    have hv0 : v0 ∈ c := hv0
    have h0 : n = 0 → P u v0 := fun hn => hP0 (u, v0, n) List.mem_cons_self hn
    have hne : ¬ sofar = [] := by
      intro e
      rw [e] at hl
      cases hl
    have hu0 : (sofar.getLastD none).getD 0 = w := by
      rw [List.getLastD_eq_getLast?, hl]
      rfl
    have key : ∃ S1 : List (Option ℕ), destTriple0 c sofar ((u, v0, n) :: rest) =
        destTriple0 c (S1 ++ List.replicate n none ++ [some v0]) rest ∧
        Adj (optRel P) S1 ∧ S1.getLast? = some (some u) := by
      by_cases h2 : w = u
      · refine ⟨sofar, ?_, hs, h2 ▸ hl⟩
        simp only [destTriple0, hne, hu0, h2, ↓reduceIte, List.append_assoc]
      by_cases h3 : nextEl c w = u
      · refine ⟨sofar ++ [some u], ?_, adj_snoc hs fun o1 h1 => ?_, List.getLast?_concat⟩
        · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
        · rw [hl] at h1
          cases h1
          intro a b ea eb
          cases ea
          cases eb
          rw [← h3]
          exact hnext _ hw
      · have := adj_tail hc hnext hs hl hw hu
        simp only [h2, ↓reduceIte] at this
        refine ⟨sofar ++ ((Tame.between c w u).map some ++ [some u]), ?_, this.1, this.2⟩
        simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
    obtain ⟨S1, e, hS1, hL1⟩ := key
    obtain ⟨a1, a2⟩ := adj_nones (n := n) (v0 := v0) hS1 hL1 h0
    rw [e]
    exact ih _ v0 a1 a2 hv0 (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hP0 t' (List.mem_cons_of_mem _ ht'))

/-- Two consecutive vertices of `dest_triple_full` are consecutive in `c`, or they are the
vertices of a triple without new vertices. -/
theorem dtf_adj (hc : c.Nodup) (hnext : ∀ a ∈ c, P a (nextEl c a)) {v : ℕ} (hv : v ∈ c)
    {u v0 n : ℕ} {rest : List (ℕ × ℕ × ℕ)} (hu : u ∈ c) (hv0 : v0 ∈ c) (h0 : n = 0 → P u v0)
    (hrest : ∀ t ∈ rest, t.1 ∈ c ∧ t.2.1 ∈ c) (hrest0 : ∀ t ∈ rest, t.2.2 = 0 → P t.1 t.2.1) :
    Adj (optRel P) (destTripleFull c v ((u, v0, n) :: rest)) := by
  have e0 : destTriple0 c [] ((u, v0, n) :: rest) =
      destTriple0 c ([some u] ++ List.replicate n none ++ [some v0]) rest := by
    simp [destTriple0]
  -- the middle part
  obtain ⟨m1, m2⟩ := adj_nones (P := P) (sofar := [some u]) (n := n) (v0 := v0)
    (adj_single _) rfl h0
  have hmid : Adj (optRel P) (destTriple0 c [] ((u, v0, n) :: rest)) := by
    rw [e0]
    exact dt_adj hc hnext rest _ v0 m1 m2 hv0 hrest hrest0
  have hhead := dt_head_nil c u v0 n rest
  have hlast := dt_last c ((u, v0, n) :: rest) [] (by simp)
  -- the first part
  have hinit : Adj (optRel P) ((if v = u then ([] : List (Option ℕ))
      else some v :: (Tame.between c v u).map some) ++ destTriple0 c [] ((u, v0, n) :: rest)) := by
    by_cases e : v = u
    · simp only [e, ↓reduceIte, List.nil_append]
      exact hmid
    · simp only [e, ↓reduceIte]
      obtain ⟨hm, em⟩ := indexf_spec hc hv hu
      have h1 : 1 ≤ indexf v u c := by
        by_contra hc0
        exact e (indexf_eq_zero hc hv hu (by omega))
      generalize indexf v u c = m at *
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      subst em
      rw [between_iter hc hv h1 hm, List.map_map]
      simp only [Nat.add_sub_cancel]
      obtain ⟨r1, r2⟩ := adj_run hc hnext (sofar := [some v]) (adj_single _) rfl hv m'
      refine adj_append r1 hmid fun o1 o2 h1' h2' => ?_
      rw [hhead] at h2'
      rw [show (some v :: List.map (some ∘ fun j => (nextEl c)^[j + 1] v) (List.range m')) =
        [some v] ++ (List.range m').map fun j => some ((nextEl c)^[j + 1] v) from rfl, r2] at h1'
      cases h1'
      cases h2'
      intro a b ea eb
      cases ea
      cases eb
      rw [iterate_succ_apply']
      exact hnext _ (nextEl_iter_mem hc hv m')
  -- the last part
  have hLm : (((u, v0, n) :: rest).getLastD (0, 0, 0)).2.1 ∈ c := by
    rw [List.getLastD_cons]
    have := List.getLastD_mem_cons (l := rest) (a := (u, v0, n))
    rcases List.mem_cons.1 this with h | h
    · rw [h]
      exact hv0
    · exact (hrest _ h).2
  have hfin := adj_tail hc hnext hinit (last_app hlast) hLm (prevEl_mem hc hv)
  rw [dtf_eq]
  exact hfin.1

end

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

/-- The vertices of the cut darts of a step without new darts are not joined by a dart of the
quotient list. -/
theorem no_new_not_dart (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i < transformCount L N r x)
    (h0 : (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length = 0) :
    ((ytrans L N r x i).1, (ztrans L N r x i).1) ∉ listOfDarts (quotientList L N) := by
  obtain ⟨hz, hyn, -, -⟩ := step_form ta hg hn hm hi
  have hzE : zE L N r x i = yE L N r x i + 1 := by
    unfold zE
    rw [h0]
    omega
  have hfy : fList L (ytrans L N r x i) = ztrans L N r x i := by
    rw [hz, hzE, ytrans_exp]
    exact (iterate_succ_apply' _ _ _).symm
  obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := AQIUNPP3 ta hg hn hm i
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  obtain ⟨hch, hdep, -⟩ := lM_facts hrn hxri hnexti (not_final_of_lt hi)
  have hyx : (nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 1] x =
      ytrans L N r x i := hch _ (Nat.le_refl _)
  have hynn : nextEl (rtrans L N r x i) (ytrans L N r x i) ≠ fList L (ytrans L N r x i) := by
    have e : (nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 2] x =
        nextEl (rtrans L N r x i) ((nextEl (rtrans L N r x i))^[lM L (rtrans L N r x i) x + 1] x) :=
      iterate_succ_apply' _ _ _
    rw [e, hyx] at hdep
    exact hdep
  have hyRi : ytrans L N r x i ∈ rtrans L N r x i :=
    (rt_seg ta hg hn hm hi (e := yE L N r x i) (Nat.le_refl _)).1
  have hyd : ytrans L N r x i ∈ dartsOfList L := (hnormi.2.2.2.1 _ hrNi _ hyRi).1
  obtain ⟨d1, d2⟩ := down_all ta hg hn hm (i := 0) (e := yE L N r x i) (by omega) i
    (Nat.zero_le _) (by omega)
    (fun j _ hj => by
      have h1 := zE_le_yE ta hg hn hm (i := j) (by omega)
      have h2 := (zE_mono ta hg hn hm (j := j + 1) i (by omega) hi).2
      omega) hyRi
  have hyr : ytrans L N r x i ∈ r := d1
  have hnr : nextEl (rtrans L N r x i) (ytrans L N r x i) = nextEl r (ytrans L N r x i) := d2
  obtain ⟨-, hnorm, hrN, -⟩ := id hm
  intro hdart
  have ey : ((ytrans L N r x i).1, (ztrans L N r x i).1) = ytrans L N r x i :=
    Prod.ext rfl ((congrArg Prod.fst hfy).symm.trans (fList_fst hg hyd))
  rw [ey] at hdart
  unfold listOfDarts quotientList at hdart
  obtain ⟨lp, hlp, hd⟩ := List.mem_flatten.1 hdart
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hlp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hcs
  obtain ⟨h2, h3⟩ := (pairs_filter hg hend hnorm hs).1 hd
  have := loop_unique hnorm.1 hs hrN h2 hyr
  rw [this] at h3
  exact hynn (hnr.trans h3)

/-- Consecutive vertices of `dest_triple_full` of the core triples that are joined by a dart of
the quotient list are consecutive in the core. -/
theorem vs_adj (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x)
    (htc : 0 < transformCount L N r x) :
    ∀ (j a b : ℕ),
      (destTripleFull (core L r) x.2 (coreTriple L N r x))[j]? = some (some a) →
      (destTripleFull (core L r) x.2 (coreTriple L N r x))[j + 1]? = some (some b) →
      (a, b) ∈ listOfDarts (quotientList L N) → (a, b) ∈ listPairs (core L r) := by
  obtain ⟨k', hk'⟩ : ∃ k', transformCount L N r x = k' + 1 :=
    ⟨transformCount L N r x - 1, by omega⟩
  obtain ⟨-, hc0, hmem0⟩ := core_len ta hg hn hm htc
  have hc0 : (core L r).Nodup := hc0
  have hmem : ∀ i < transformCount L N r x,
      (ytrans L N r x i).1 ∈ core L r ∧ (ztrans L N r x i).1 ∈ core L r := hmem0
  have hv : x.2 ∈ core L r := (to_x hg hend hm).1
  have hU1 : ((List.range (k' + 1)).map fun i =>
      ((ytrans L N r x i).1, (ztrans L N r x i).1,
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length)) =
      ((ytrans L N r x 0).1, (ztrans L N r x 0).1,
        (Tame.between (findFace L x) (ytrans L N r x 0) (ztrans L N r x 0)).length) ::
        (List.range' (0 + 1) k').map fun i =>
          ((ytrans L N r x i).1, (ztrans L N r x i).1,
            (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length) := by
    rw [List.range_eq_range']
    rfl
  have hadj := dtf_adj
    (P := fun a b => (a, b) ∈ listOfDarts (quotientList L N) → (a, b) ∈ listPairs (core L r))
    (n := (Tame.between (findFace L x) (ytrans L N r x 0) (ztrans L N r x 0)).length)
    (rest := (List.range' (0 + 1) k').map fun i =>
      ((ytrans L N r x i).1, (ztrans L N r x i).1,
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length))
    hc0 (fun a ha _ => (mem_listPairs_next hc0).2 ⟨ha, rfl⟩) hv (hmem 0 htc).1 (hmem 0 htc).2
    (fun h0 hd => absurd hd (no_new_not_dart ta hg hn hend hm htc h0))
    (by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      have := List.mem_range'_1.1 hi
      exact hmem i (by omega))
    (by
      intro t ht h0 hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      have := List.mem_range'_1.1 hi
      exact absurd hd (no_new_not_dart ta hg hn hend hm (i := i) (by omega) h0))
  rw [← hU1, ← hk', ← coreTriple_eq] at hadj
  intro j a b h1 h2
  exact hadj j _ _ h1 h2 a b rfl rfl

end

end Kepler.Sample
