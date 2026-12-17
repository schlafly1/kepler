/-
Sample port, stage 7 of `restricted_hypermaps_are_planegraphs_v4`: lists of orbits, for
`AUQTZYZ_list`.

* `exists_period_inj`: a point of a finite set that a map sends into itself, one to one, comes back;
* `orbList`: the list of the orbit of a periodic point; `nextEl` on it is the map;
* `pairs_unique`: two lists without repetition with the same pairs of consecutive entries and
  the same first entry are equal.
-/
import KeplerSample.SeedCand
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

theorem iterate_mem {σ : γ → γ} {S : Set γ} (hmap : ∀ x ∈ S, σ x ∈ S) {x : γ} (hx : x ∈ S) :
    ∀ k, σ^[k] x ∈ S := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [iterate_succ_apply']
    exact hmap _ ih

theorem iterate_inj {σ : γ → γ} {S : Set γ} (hmap : ∀ x ∈ S, σ x ∈ S)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, σ x = σ y → x = y) :
    ∀ k, ∀ x ∈ S, ∀ y ∈ S, σ^[k] x = σ^[k] y → x = y := by
  intro k
  induction k with
  | zero => intro x _ y _ h; exact h
  | succ k ih =>
    intro x hx y hy h
    rw [iterate_succ_apply', iterate_succ_apply'] at h
    exact ih x hx y hy (hinj _ (iterate_mem hmap hx k) _ (iterate_mem hmap hy k) h)

theorem exists_period_inj [DecidableEq γ] {σ : γ → γ} {S : Set γ} (D : List γ)
    (hD : ∀ x ∈ S, x ∈ D) (hmap : ∀ x ∈ S, σ x ∈ S)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, σ x = σ y → x = y) {x : γ} (hx : x ∈ S) :
    ∃ K, 0 < K ∧ σ^[K] x = x := by
  have hc : D.toFinset.card < (Finset.range (D.length + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le D)
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun k => σ^[k] x) (fun k _ => List.mem_toFinset.2 (hD _ (iterate_mem hmap hx k)))
  have key : ∀ a b : ℕ, a < b → σ^[a] x = σ^[b] x → ∃ K, 0 < K ∧ σ^[K] x = x := by
    intro a b hab h
    refine ⟨b - a, by omega, ?_⟩
    have h2 : σ^[a] x = σ^[a] (σ^[b - a] x) := by
      rw [← iterate_add_apply, Nat.add_sub_cancel' hab.le]
      exact h
    exact (iterate_inj hmap hinj a _ hx _ (iterate_mem hmap hx _) h2).symm
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h e
  · exact key j i h e.symm

/-- The list of the orbit of a point. -/
noncomputable def orbList (σ : γ → γ) (x0 : γ) : List γ :=
  (List.range (minimalPeriod σ x0)).map fun j => σ^[j] x0

theorem orbList_facts {σ : γ → γ} {x0 : γ} (hp : x0 ∈ periodicPts σ) :
    (orbList σ x0).Nodup ∧ orbList σ x0 ≠ [] ∧ (orbList σ x0).head? = some x0 ∧
      (∀ y ∈ orbList σ x0, σ y ∈ orbList σ x0 ∧ nextEl (orbList σ x0) y = σ y) ∧
      ∀ y, y ∈ orbList σ x0 ↔ ∃ k, σ^[k] x0 = y := by
  have hK := minimalPeriod_pos_of_mem_periodicPts hp
  have hnd : (orbList σ x0).Nodup := by
    refine List.nodup_range.map_on fun a ha b hb h => ?_
    exact iterate_injOn_Iio_minimalPeriod (mem_Iio.2 (List.mem_range.1 ha))
      (mem_Iio.2 (List.mem_range.1 hb)) h
  have hmem : ∀ y, y ∈ orbList σ x0 ↔ ∃ k, σ^[k] x0 = y := by
    intro y
    constructor
    · intro h
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
      exact ⟨j, rfl⟩
    · rintro ⟨k, rfl⟩
      exact List.mem_map.2 ⟨k % minimalPeriod σ x0, List.mem_range.2 (Nat.mod_lt _ hK),
        iterate_mod_minimalPeriod_eq⟩
  have hlen : (orbList σ x0).length = minimalPeriod σ x0 := by simp [orbList]
  have hget : ∀ j, j < minimalPeriod σ x0 → (orbList σ x0)[j]? = some (σ^[j] x0) := by
    intro j hj
    unfold orbList
    rw [List.getElem?_map, List.getElem?_range hj]
    rfl
  refine ⟨hnd, ?_, ?_, ?_, hmem⟩
  · intro e
    rw [e] at hlen
    simp at hlen
    omega
  · have := hget 0 hK
    rw [List.head?_eq_getElem?]
    exact this
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have hj' := List.mem_range.1 hj
    refine ⟨(hmem _).2 ⟨j + 1, iterate_succ_apply' _ _ _⟩, ?_⟩
    refine nextEl_of hnd (i := j) (by rw [hlen]; exact hj') (hget j hj') ?_
    rw [hlen, hget _ (Nat.mod_lt _ hK), iterate_mod_minimalPeriod_eq, iterate_succ_apply']

end generic

/-! ### Lists with the same pairs -/

theorem cyc_nat {u : List ℕ} {i : ℕ} (hi : i < u.length) : cyc u (i : ℤ) = u[i] := by
  rw [cyc_idx (q := 0) hi (by simp), getD_lt hi]

theorem pairs_unique {c c' : List ℕ} (hc : c ≠ []) (hc' : c' ≠ []) (hn : c.Nodup)
    (hn' : c'.Nodup) (hp : ∀ d, d ∈ listPairs c ↔ d ∈ listPairs c')
    (h0 : cyc c 0 = cyc c' 0) : c = c' := by
  have step : ∀ {a b : List ℕ}, a ≠ [] → b ≠ [] → b.Nodup →
      (∀ d, d ∈ listPairs a → d ∈ listPairs b) → cyc a 0 = cyc b 0 →
      ∀ k : ℕ, cyc a (k : ℤ) = cyc b (k : ℤ) := by
    intro a b ha hb hbn hab h0 k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h1 : pr a k ∈ listPairs b := hab _ ((mem_listPairs ha).2 ⟨k, rfl⟩)
      obtain ⟨j, hj⟩ := (mem_listPairs hb).1 h1
      have h2 : cyc b j = cyc b k := by
        rw [← ih]
        exact (congrArg Prod.fst hj).symm
      have h3 := congrArg Prod.snd (hj.trans (pr_eq_of_cyc hb hbn h2))
      push_cast
      exact h3
  have len : ∀ {a b : List ℕ}, a ≠ [] → b.Nodup → (∀ k : ℕ, cyc a (k : ℤ) = cyc b (k : ℤ)) →
      cyc a 0 = cyc b 0 → ¬ a.length < b.length := by
    intro a b ha hb hk h0 hlt
    have hpos := List.length_pos_iff.2 ha
    have e1 : cyc a (a.length : ℤ) = cyc a 0 := cyc_congr ⟨-1, by ring⟩
    have e2 := hk a.length
    have h5 : b[a.length] = b[0] := by
      rw [← cyc_nat hlt, ← cyc_nat (by omega : 0 < b.length), ← e2, e1, Nat.cast_zero]
      exact h0
    have := hb.getElem_inj_iff.1 h5
    omega
  have key := step hc hc' hn' (fun d => (hp d).1) h0
  have hl : c.length = c'.length := by
    have h1 := len hc hn' key h0
    have h2 := len hc' hn (fun k => (key k).symm) h0.symm
    omega
  refine List.ext_getElem hl fun i h1 h2 => ?_
  rw [← cyc_nat h1, ← cyc_nat h2]
  exact key i

end Kepler.Sample
