/-
Sample port, stage 32 of `restricted_hypermaps_are_planegraphs_v4`: the darts at the nodes of
the new darts, in the order of the loop that one step of the transformation adds to the family
(`tame/AQ1.hl`, `tame/AQ4.hl`).

* `AdjL`, `adjL_append`, `loop_of_adj`: a list without repetitions whose consecutive entries,
  and whose last and first entry, are related, is related along `nextEl`;
* `next_in_list`;
* `blk_get`, `blk_shape`: the list `[g (c - 1), ..., g 1]`;
* `ndL`, `QL`, `blk_facts`, `q_chain`, `q_nodup`, `q_mem`: the darts at the nodes
  of the darts of a part of a face.
-/
import KeplerSample.NodePeriod

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

/-- Consecutive entries of `s` are related by `R`. -/
def AdjL (R : γ → γ → Prop) (s : List γ) : Prop :=
  ∀ i a b, s[i]? = some a → s[i + 1]? = some b → R a b

theorem adjL_nil (R : γ → γ → Prop) : AdjL R [] := by
  intro i a b ha _
  cases ha

theorem adjL_append {R : γ → γ → Prop} {Y Z : List γ} (hY : AdjL R Y) (hZ : AdjL R Z)
    (hj : ∀ a b, Y.getLast? = some a → Z.head? = some b → R a b) : AdjL R (Y ++ Z) := by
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

/-- A list without repetitions whose consecutive entries, and whose last and first entry, are
related, is related along `nextEl`. -/
theorem loop_of_adj {R : γ → γ → Prop} {s : List γ} (hs : s.Nodup) (hadj : AdjL R s)
    (hwrap : ∀ a b, s.getLast? = some a → s.head? = some b → R a b) :
    ∀ d ∈ s, R d (nextEl s d) := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  by_cases h : i + 1 < s.length
  · have e := nextEl_of hs hi (List.getElem?_eq_getElem hi)
      (by rw [Nat.mod_eq_of_lt h]; exact List.getElem?_eq_getElem h)
    rw [e]
    exact hadj i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h)
  · have hl : i + 1 = s.length := by omega
    have h0 : 0 < s.length := by omega
    have e := nextEl_of hs hi (List.getElem?_eq_getElem hi)
      (by rw [hl, Nat.mod_self]; exact List.getElem?_eq_getElem h0)
    rw [e]
    refine hwrap _ _ ?_ ?_
    · rw [List.getLast?_eq_getElem?, show s.length - 1 = i by omega]
      exact List.getElem?_eq_getElem hi
    · rw [List.head?_eq_getElem?]
      exact List.getElem?_eq_getElem h0

theorem next_in_list {W : List γ} (hW : W.Nodup) {i : ℕ} {a b : γ} (ha : W[i]? = some a)
    (hb : W[i + 1]? = some b) : nextEl W a = b := by
  have h1 : i + 1 < W.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  exact nextEl_of hW (by omega) ha (by rw [Nat.mod_eq_of_lt h1]; exact hb)

/-- The list `[g (c - 1), ..., g 1]`. -/
theorem blk_get (c : ℕ) (g : ℕ → γ) :
    (((Tame.upt 1 c).map g).reverse).length = c - 1 ∧
      ∀ j, j + 1 < c → (((Tame.upt 1 c).map g).reverse)[j]? = some (g (c - 1 - j)) := by
  have hlen : ((Tame.upt 1 c).map g).length = c - 1 := by simp [Tame.upt]
  refine ⟨by rw [List.length_reverse, hlen], fun j hj => ?_⟩
  rw [List.getElem?_reverse (by rw [hlen]; omega), hlen, List.getElem?_map]
  have : (Tame.upt 1 c)[c - 1 - 1 - j]? = some (c - 1 - j) := by
    unfold Tame.upt
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_range']
    congr 1
    omega
  rw [this]
  rfl

theorem blk_shape {c : ℕ} (g : ℕ → γ) (hc : 2 ≤ c) :
    (∃ t, ((Tame.upt 1 c).map g).reverse = g (c - 1) :: t) ∧
      (∃ t0, ((Tame.upt 1 c).map g).reverse = t0 ++ [g 1]) ∧
      ∀ i a b, (((Tame.upt 1 c).map g).reverse)[i]? = some a →
        (((Tame.upt 1 c).map g).reverse)[i + 1]? = some b →
        ∃ k, 1 ≤ k ∧ k + 1 < c ∧ a = g (k + 1) ∧ b = g k := by
  obtain ⟨hlen, hget⟩ := blk_get c g
  generalize ((Tame.upt 1 c).map g).reverse = B at hlen hget ⊢
  refine ⟨?_, ?_, ?_⟩
  · cases B with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons h t =>
      have := hget 0 (by omega)
      exact ⟨t, by rw [show h = g (c - 1) from Option.some.inj this]⟩
  · rcases Tame.snoc_cases B with rfl | ⟨t0, x, rfl⟩
    · simp only [List.length_nil] at hlen
      omega
    · have hl : t0.length + 1 = c - 1 := by simpa using hlen
      have := hget t0.length (by omega)
      rw [List.getElem?_concat_length] at this
      rw [Option.some.inj this, show c - 1 - t0.length = 1 by omega]
      exact ⟨t0, rfl⟩
  · intro i a b ha hb
    have hi : i + 1 < c - 1 := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
    rw [hget i (by omega)] at ha
    rw [hget (i + 1) (by omega)] at hb
    refine ⟨c - 1 - (i + 1), by omega, by omega, ?_, ?_⟩
    · rw [← Option.some.inj ha]
      congr 1
      omega
    · exact (Option.some.inj hb).symm

end generic

section
variable {L : List (List ℕ)}

/-- The darts at the node of `d` other than `d`, as in `split_normal_list`. -/
noncomputable def ndL (L : List (List ℕ)) (d : ℕ × ℕ) : List (ℕ × ℕ) :=
  (Tame.upt 1 (L.flatten.count d.1)).map fun i => (nList L)^[i] d

/-- The first part of the loop that `split_normal_list` adds. -/
noncomputable def QL (L : List (List ℕ)) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((l.map (ndL L)).flatten).reverse

theorem QL_cons (d : ℕ × ℕ) (l : List (ℕ × ℕ)) : QL L (d :: l) = QL L l ++ (ndL L d).reverse := by
  unfold QL
  rw [List.map_cons, List.flatten_cons, List.reverse_append]

theorem blk_facts (hg : GoodList L) (hn : GoodListNodes L)
    (hnn : (hypermapOfList L).IsNodeNondegenerate) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    (∃ t, (ndL L d).reverse = fList L (eList d) :: t) ∧
      (∃ t0, (ndL L d).reverse = t0 ++ [nList L d]) ∧ AdjL (OneStepList L) (ndL L d).reverse := by
  obtain ⟨⟨t, ht⟩, ⟨t0, ht0⟩, hadj⟩ :=
    blk_shape (fun i => (nList L)^[i] d) (count_ge_two hg hnn hd)
  refine ⟨⟨t, ?_⟩, ⟨t0, ht0⟩, ?_⟩
  · rw [← nList_last hg hn hd]
    exact ht
  · intro i a b ha hb
    obtain ⟨k, -, -, rfl, rfl⟩ := hadj i a b ha hb
    refine Or.inr ?_
    have e : (nList L)^[k + 1] d = nList L ((nList L)^[k] d) := iterate_succ_apply' _ _ _
    show (nList L)^[k] d = fList L (eList ((nList L)^[k + 1] d))
    rw [e, fe_nList hg (nList_iter hg hd k).1]

/-- The darts at the nodes of the darts of a part of a face: consecutive darts are a step of
the hypermap; the last dart and the first dart. -/
theorem q_chain (hg : GoodList L) (hn : GoodListNodes L)
    (hnn : (hypermapOfList L).IsNodeNondegenerate) : ∀ l : List (ℕ × ℕ),
    (∀ d ∈ l, d ∈ dartsOfList L) →
    (∀ k a b, l[k]? = some a → l[k + 1]? = some b → b = fList L a) →
    AdjL (OneStepList L) (QL L l) ∧
      (∀ a, l.head? = some a → (QL L l).getLast? = some (nList L a)) ∧
      (∀ b, l.getLast? = some b → (QL L l).head? = some (fList L (eList b))) ∧
      (l = [] → QL L l = []) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨adjL_nil _, fun a ha => ?_, fun b hb => ?_, fun _ => rfl⟩
    · cases ha
    · cases hb
  | cons d l' ih =>
    intro hd hch
    have hdd : d ∈ dartsOfList L := hd d List.mem_cons_self
    obtain ⟨⟨t, ht⟩, ⟨t0, ht0⟩, hadj⟩ := blk_facts hg hn hnn hdd
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun d' h => hd d' (List.mem_cons_of_mem _ h))
      (fun k a b ha hb => hch (k + 1) a b (by rw [List.getElem?_cons_succ]; exact ha)
        (by rw [List.getElem?_cons_succ]; exact hb))
    rw [QL_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine adjL_append i1 hadj fun a b ha hb => ?_
      cases l' with
      | nil =>
        rw [i4 rfl] at ha
        cases ha
      | cons d' l'' =>
        rw [i2 d' rfl] at ha
        cases ha
        rw [ht] at hb
        cases hb
        have e1 : d' = fList L d := hch 0 d d' rfl rfl
        exact Or.inl (by rw [e1, nList_fList hg hdd])
    · intro a ha
      cases ha
      rw [ht0, ← List.append_assoc, List.getLast?_concat]
    · intro b hb
      cases l' with
      | nil =>
        cases hb
        rw [i4 rfl, ht]
        rfl
      | cons d' l'' =>
        have hb' : (d' :: l'').getLast? = some b := by
          rw [← hb]
          exact (List.getLast?_cons_cons).symm
        have := i3 b hb'
        cases hq : QL L (d' :: l'') with
        | nil =>
          rw [hq] at this
          cases this
        | cons h t' =>
          rw [hq] at this
          exact this
    · intro h
      cases h

theorem q_mem {l : List (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ QL L l) :
    ∃ d ∈ l, ∃ i, x = (nList L)^[i] d := by
  unfold QL at hx
  rw [List.mem_reverse] at hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxb
  exact ⟨d, hd, i, rfl⟩

theorem q_nodup (hg : GoodList L) (hn : GoodListNodes L) {l : List (ℕ × ℕ)}
    (hd : ∀ d ∈ l, d ∈ dartsOfList L) (hfst : (l.map Prod.fst).Nodup) : (QL L l).Nodup := by
  unfold QL
  rw [List.nodup_reverse, List.nodup_flatten]
  constructor
  · intro b hb
    obtain ⟨d, hdl, rfl⟩ := List.mem_map.1 hb
    exact (nd_nodup hg hn (hd d hdl)).1
  · rw [List.pairwise_map]
    have hp : l.Pairwise (fun a b => a.1 ≠ b.1) :=
      List.pairwise_map.1 (hfst : (l.map Prod.fst).Pairwise (· ≠ ·))
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hp
    intro x hxa hxb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨j, -, e⟩ := List.mem_map.1 hxb
    exact hab ((nList_iter hg (hd a ha) i).2.symm.trans
      ((congrArg Prod.fst e).symm.trans (nList_iter hg (hd b hb) j).2))

end

end Kepler.Sample
