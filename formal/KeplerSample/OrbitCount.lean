/-
Sample port, stage 42 of `restricted_hypermaps_are_planegraphs_v4`: the numbers of orbits of the
maps of a walkup (`hypermap/hypermap.hl`, `lemma_walkup_nodes`, `lemma_walkup_faces`,
`lemma_edge_split`, `lemma_edge_merge`), for a permutation of a finite set.

The node map and the face map of the edge walkup of a hypermap at a dart `x` are the maps that
skip `x` (`skipAt`), and its edge map is the map that skips `x`, composed with a transposition
(`swp`).  The orbits of the map that skips `x` are the orbits without `x`; the transposition of
two points of an orbit splits it in two orbits, and the transposition of two points of two orbits
merges them.

* `mem_orbitMap`, `orbitMap_self`, `orbitMap_step`, `orbitMap_trans`, `orbitMap_subset`;
* `PerPerm`, `perm_perPerm`, `orbitMap_symm`, `orbitMap_eq`: the orbits of a permutation of a
  finite set;
* `swp`, `swp_left`, `swp_right`, `swp_of_ne`, `swp_swp`, `swp_comm`, `perm_swp`, `perm_comp`;
* `skipAt`, `skipAt_self`, `skipAt_of_eq`, `skipAt_of_ne`, `skipAt_ne`, `skipAt_eq_swp`,
  `skipAt_fix`, `perm_skipAt`, `skipAt_orbit`;
* `orbits_finite`, `skipAt_orbits`, `count_skipAt_fix`, `count_skipAt_move`;
* `swp_split_aux`, `swp_split`, `swp_merge_aux`, `swp_merge`.
-/
import KeplerSample.Hypermap

namespace Kepler.Sample
open Function Set

variable {α : Type*}

theorem mem_orbitMap {f : α → α} {x y : α} : y ∈ orbitMap f x ↔ ∃ n, f^[n] x = y := by
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Nat.zero_le n, rfl⟩

theorem orbitMap_self (f : α → α) (x : α) : x ∈ orbitMap f x := mem_orbitMap.2 ⟨0, rfl⟩

theorem orbitMap_step (f : α → α) {x y : α} (h : y ∈ orbitMap f x) : f y ∈ orbitMap f x := by
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 h
  exact mem_orbitMap.2 ⟨n + 1, iterate_succ_apply' _ _ _⟩

theorem orbitMap_trans {f : α → α} {x y z : α} (h1 : y ∈ orbitMap f x)
    (h2 : z ∈ orbitMap f y) : z ∈ orbitMap f x := by
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 h1
  obtain ⟨m, rfl⟩ := mem_orbitMap.1 h2
  exact mem_orbitMap.2 ⟨m + n, iterate_add_apply _ _ _ _⟩

/-- A set with `x` that is closed under `f` has the orbit of `x`. -/
theorem orbitMap_subset {f : α → α} {x : α} {S : Set α} (hx : x ∈ S)
    (hS : ∀ z ∈ S, f z ∈ S) : orbitMap f x ⊆ S := by
  intro y hy
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 hy
  clear hy
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact hS _ ih

/-- An injective map whose points are periodic. -/
def PerPerm (p : α → α) : Prop := Injective p ∧ ∀ x, ∃ m, 0 < m ∧ p^[m] x = x

theorem perm_perPerm {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) :
    PerPerm p := by
  refine ⟨hp.2.1, fun x => ?_⟩
  by_cases hx : x ∈ D
  · have key : ∀ i j, i < j → p^[i] x = p^[j] x → ∃ m, 0 < m ∧ p^[m] x = x := by
      intro i j hij h
      refine ⟨j - i, by omega, ?_⟩
      have e : p^[j] x = p^[i] (p^[j - i] x) := by
        rw [← iterate_add_apply, show i + (j - i) = j by omega]
      exact ((hp.2.1.iterate i) (h.trans e)).symm
    by_contra hc
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => p^[n] x) ?_
      (fun n => iterate_orbit hp n hx)) hD
    intro i j h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact hc (key i j h' h)
    · exact hc (key j i h' h.symm)
  · exact ⟨1, one_pos, hp.1 x hx⟩

theorem orbitMap_symm {p : α → α} (hp : PerPerm p) {x y : α} (h : y ∈ orbitMap p x) :
    x ∈ orbitMap p y := by
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 h
  obtain ⟨m, hm, e⟩ := hp.2 x
  have e' : IsPeriodicPt p m x := e
  have e2 : p^[n * m] x = x := e'.const_mul n
  have hle : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  refine mem_orbitMap.2 ⟨n * m - n, ?_⟩
  rw [← iterate_add_apply, show n * m - n + n = n * m by omega]
  exact e2

theorem orbitMap_eq {p : α → α} (hp : PerPerm p) {x y : α} (h : y ∈ orbitMap p x) :
    orbitMap p y = orbitMap p x :=
  Set.ext fun _ => ⟨fun hz => orbitMap_trans h hz, fun hz => orbitMap_trans (orbitMap_symm hp h) hz⟩

/-! ### Transpositions -/

open Classical in
/-- The transposition of `a` and `b`. -/
noncomputable def swp (a b : α) : α → α := fun y => if y = a then b else if y = b then a else y

theorem swp_left (a b : α) : swp a b a = b := by simp [swp]

theorem swp_right (a b : α) : swp a b b = a := by
  unfold swp
  by_cases h : b = a <;> simp [h]

theorem swp_of_ne {a b y : α} (h1 : y ≠ a) (h2 : y ≠ b) : swp a b y = y := by
  simp [swp, h1, h2]

theorem swp_swp (a b y : α) : swp a b (swp a b y) = y := by
  by_cases h1 : y = a
  · rw [h1, swp_left, swp_right]
  · by_cases h2 : y = b
    · rw [h2, swp_right, swp_left]
    · rw [swp_of_ne h1 h2, swp_of_ne h1 h2]

theorem swp_comm (a b : α) : swp a b = swp b a := by
  funext y
  by_cases h1 : y = a
  · rw [h1, swp_left, swp_right]
  · by_cases h2 : y = b
    · rw [h2, swp_right, swp_left]
    · rw [swp_of_ne h1 h2, swp_of_ne h2 h1]

theorem perm_swp {D : Set α} {a b : α} (ha : a ∈ D) (hb : b ∈ D) : Permutes (swp a b) D :=
  ⟨fun _ hy => swp_of_ne (fun h => hy (h ▸ ha)) (fun h => hy (h ▸ hb)),
    (show Involutive (swp a b) from swp_swp a b).bijective⟩

theorem perm_comp {D : Set α} {f g : α → α} (hf : Permutes f D) (hg : Permutes g D) :
    Permutes (f ∘ g) D :=
  ⟨fun y hy => by rw [comp_apply, hg.1 y hy, hf.1 y hy], hf.2.comp hg.2⟩

/-! ### The map that skips a point -/

open Classical in
/-- The map `p` that skips `x`: the node map and the face map of the edge walkup at `x`. -/
noncomputable def skipAt (p : α → α) (x : α) : α → α :=
  fun y => if y = x then x else if p y = x then p x else p y

theorem skipAt_self (p : α → α) (x : α) : skipAt p x x = x := by simp [skipAt]

theorem skipAt_of_eq {p : α → α} {x y : α} (hy : y ≠ x) (h : p y = x) :
    skipAt p x y = p x := by
  simp [skipAt, hy, h]

theorem skipAt_of_ne {p : α → α} {x y : α} (hy : y ≠ x) (h : p y ≠ x) :
    skipAt p x y = p y := by
  simp [skipAt, hy, h]

theorem skipAt_ne {p : α → α} (hinj : Injective p) {x y : α} (hy : y ≠ x) :
    skipAt p x y ≠ x := by
  by_cases h : p y = x
  · rw [skipAt_of_eq hy h]
    intro e
    exact hy (hinj (h.trans e.symm))
  · rw [skipAt_of_ne hy h]
    exact h

theorem skipAt_eq_swp {p : α → α} (hinj : Injective p) (x : α) :
    skipAt p x = swp x (p x) ∘ p := by
  funext y
  rw [comp_apply]
  by_cases hy : y = x
  · rw [hy, skipAt_self, swp_right]
  · by_cases h : p y = x
    · rw [skipAt_of_eq hy h, h, swp_left]
    · rw [skipAt_of_ne hy h, swp_of_ne h (fun e => hy (hinj e))]

theorem skipAt_fix {p : α → α} (hinj : Injective p) {x : α} (h : p x = x) : skipAt p x = p := by
  funext y
  by_cases hy : y = x
  · rw [hy, skipAt_self, h]
  · rw [skipAt_of_ne hy (fun e => hy (hinj (e.trans h.symm)))]

theorem perm_skipAt {p : α → α} {D : Set α} (hp : Permutes p D) {x : α} (hx : x ∈ D) :
    Permutes (skipAt p x) (D \ {x}) := by
  have hpx : p x ∈ D := iterate_orbit hp 1 hx
  have h1 : Permutes (skipAt p x) D := by
    rw [skipAt_eq_swp hp.2.1]
    exact perm_comp (perm_swp hx hpx) hp
  refine ⟨fun y hy => ?_, h1.2⟩
  by_cases hyx : y = x
  · rw [hyx, skipAt_self]
  · exact h1.1 y (fun hyD => hy ⟨hyD, hyx⟩)

/-- The orbits of the map that skips `x` (`lemma_walkup_nodes`, `lemma_walkup_faces`). -/
theorem skipAt_orbit {p : α → α} (hinj : Injective p) {x y : α} (hy : y ≠ x) :
    orbitMap (skipAt p x) y = orbitMap p y \ {x} := by
  apply Set.Subset.antisymm
  · have h : ∀ n, (skipAt p x)^[n] y ≠ x ∧ ∃ k, p^[k] y = (skipAt p x)^[n] y := by
      intro n
      induction n with
      | zero => exact ⟨hy, 0, rfl⟩
      | succ n ih =>
        obtain ⟨h1, k, hk⟩ := ih
        rw [iterate_succ_apply']
        refine ⟨skipAt_ne hinj h1, ?_⟩
        by_cases hc : p ((skipAt p x)^[n] y) = x
        · refine ⟨k + 2, ?_⟩
          rw [skipAt_of_eq h1 hc, iterate_succ_apply', iterate_succ_apply', hk, hc]
        · refine ⟨k + 1, ?_⟩
          rw [skipAt_of_ne h1 hc, iterate_succ_apply', hk]
    intro z hz
    obtain ⟨n, rfl⟩ := mem_orbitMap.1 hz
    obtain ⟨h1, k, hk⟩ := h n
    exact ⟨mem_orbitMap.2 ⟨k, hk⟩, fun e => h1 e⟩
  · have h : ∀ k, p^[k] y ≠ x → ∃ j, (skipAt p x)^[j] y = p^[k] y := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact ⟨0, rfl⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [iterate_succ_apply'] at hk ⊢
        by_cases hc : p^[k'] y = x
        · have hk0 : k' ≠ 0 := by
            rintro rfl
            exact hy hc
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          have e1 : p^[k'' + 1] y = p (p^[k''] y) := iterate_succ_apply' _ _ _
          rw [e1] at hc
          have hpx : p x ≠ x := by
            rw [e1, hc] at hk
            exact hk
          have hw : p^[k''] y ≠ x := by
            intro e
            rw [e] at hc
            exact hpx hc
          obtain ⟨j, hj⟩ := ih k'' (by omega) hw
          refine ⟨j + 1, ?_⟩
          rw [iterate_succ_apply', hj, skipAt_of_eq hw hc, e1, hc]
        · obtain ⟨j, hj⟩ := ih k' (by omega) hc
          exact ⟨j + 1, by rw [iterate_succ_apply', hj, skipAt_of_ne hc hk]⟩
    rintro z ⟨hz, hzx⟩
    obtain ⟨k, rfl⟩ := mem_orbitMap.1 hz
    obtain ⟨j, hj⟩ := h k (fun e => hzx e)
    exact mem_orbitMap.2 ⟨j, hj⟩

/-! ### The numbers of orbits -/

theorem orbits_finite {D : Set α} (hD : D.Finite) (f : α → α) : (setOfOrbits D f).Finite :=
  (hD.image (orbitMap f)).subset (by
    rintro o ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩)

/-- The set of the orbits of the map that skips `x`. -/
theorem skipAt_orbits {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) (x : α) :
    setOfOrbits (D \ {x}) (skipAt p x) = (fun o => o \ {x}) '' (setOfOrbits D p \ {{x}}) ∧
      InjOn (fun o : Set α => o \ {x}) (setOfOrbits D p \ {{x}}) := by
  have hpp := perm_perPerm hD hp
  have key : ∀ o, o ∈ setOfOrbits D p \ {{x}} ↔ ∃ y ∈ D, y ≠ x ∧ o = orbitMap p y := by
    intro o
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      by_cases hzx : z = x
      · rw [hzx] at hne hz ⊢
        have hpx : p x ≠ x := fun e => hne ((orbit_one_point p x).1 e)
        exact ⟨p x, iterate_orbit hp 1 hz, hpx,
          (orbitMap_eq hpp (orbitMap_step p (orbitMap_self p x))).symm⟩
      · exact ⟨z, hz, hzx, rfl⟩
    · rintro ⟨y, hy, hyx, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun e => hyx ?_⟩
      have e' : orbitMap p y = {x} := e
      have h1 := orbitMap_self p y
      rw [e'] at h1
      exact h1
  constructor
  · ext o
    constructor
    · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
      have hyx' : y ≠ x := fun e => hyx e
      exact ⟨orbitMap p y, (key _).2 ⟨y, hy, hyx', rfl⟩, (skipAt_orbit hp.2.1 hyx').symm⟩
    · rintro ⟨o', ho', rfl⟩
      obtain ⟨y, hy, hyx, rfl⟩ := (key _).1 ho'
      exact ⟨y, ⟨hy, fun e => hyx e⟩, (skipAt_orbit hp.2.1 hyx).symm⟩
  · intro o1 h1 o2 h2 e
    obtain ⟨y1, -, hy1, rfl⟩ := (key _).1 h1
    obtain ⟨y2, -, -, rfl⟩ := (key _).1 h2
    have e' : orbitMap p y1 \ {x} = orbitMap p y2 \ {x} := e
    have h3 : y1 ∈ orbitMap p y1 \ {x} := ⟨orbitMap_self p y1, fun e => hy1 e⟩
    rw [e'] at h3
    exact orbitMap_eq hpp h3.1

/-- The number of orbits of the map that skips a fixed point. -/
theorem count_skipAt_fix {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) {x : α}
    (hx : x ∈ D) (h : p x = x) :
    numberOfOrbits (D \ {x}) (skipAt p x) + 1 = numberOfOrbits D p := by
  obtain ⟨e, hinj⟩ := skipAt_orbits hD hp x
  unfold numberOfOrbits
  rw [e, hinj.ncard_image]
  exact Set.ncard_sdiff_singleton_add_one ⟨x, hx, ((orbit_one_point p x).1 h).symm⟩
    (orbits_finite hD p)

/-- The number of orbits of the map that skips a point that is not fixed. -/
theorem count_skipAt_move {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) {x : α}
    (h : p x ≠ x) :
    numberOfOrbits (D \ {x}) (skipAt p x) = numberOfOrbits D p := by
  obtain ⟨e, hinj⟩ := skipAt_orbits hD hp x
  unfold numberOfOrbits
  rw [e, hinj.ncard_image, Set.sdiff_singleton_eq_self]
  rintro ⟨z, hz, e⟩
  have hzx : z = x := by
    have h1 := orbitMap_self p z
    rw [← e] at h1
    exact h1
  rw [hzx] at e
  exact h ((orbit_one_point p x).2 e.symm)

/-! ### Transpositions and orbits -/

/-- After the transposition of two points of an orbit, the points are in two orbits. -/
theorem swp_split_aux {p : α → α} {a b : α} (hab : a ≠ b)
    (hb : b ∈ orbitMap p a) : a ∉ orbitMap (p ∘ swp a b) b := by
  classical
  have hex : ∃ k, p^[k] a = b := mem_orbitMap.1 hb
  obtain ⟨k, hk, hmin⟩ : ∃ k, p^[k] a = b ∧ ∀ i < k, p^[i] a ≠ b :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd hk hab
    · exact h
  have hna : ∀ i, 0 < i → i < k → p^[i] a ≠ a := by
    intro i h0 hi e
    apply hmin (k - i) (by omega)
    have h1 : p^[k] a = p^[k - i] (p^[i] a) := by
      rw [← iterate_add_apply, show k - i + i = k by omega]
    rw [e] at h1
    exact h1.symm.trans hk
  have hsub : orbitMap (p ∘ swp a b) b ⊆ {z | ∃ i, 1 ≤ i ∧ i ≤ k ∧ p^[i] a = z} := by
    refine orbitMap_subset ⟨k, hk0, le_rfl, hk⟩ ?_
    rintro z ⟨i, h1, h2, rfl⟩
    rcases Nat.lt_or_ge i k with h | h
    · exact ⟨i + 1, by omega, by omega, by
        rw [comp_apply, swp_of_ne (hna i h1 h) (hmin i h), iterate_succ_apply']⟩
    · obtain rfl : i = k := by omega
      exact ⟨1, le_rfl, hk0, by rw [comp_apply, hk, swp_right]; rfl⟩
  intro ha
  obtain ⟨i, h1, h2, e⟩ := hsub ha
  rcases Nat.lt_or_ge i k with h | h
  · exact hna i h1 h e
  · obtain rfl : i = k := by omega
    exact hab (e.symm.trans hk)

/-- The transposition of two points of an orbit splits the orbit (`lemma_edge_split`). -/
theorem swp_split {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) {a b : α}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (h : b ∈ orbitMap p a) :
    numberOfOrbits D (p ∘ swp a b) = numberOfOrbits D p + 1 := by
  have hpp := perm_perPerm hD hp
  have hqq := perm_perPerm hD (perm_comp hp (perm_swp ha hb))
  have hba : a ∈ orbitMap p b := orbitMap_symm hpp h
  have hanb : a ∉ orbitMap (p ∘ swp a b) b := swp_split_aux hab h
  have hbna : b ∉ orbitMap (p ∘ swp a b) a := by
    rw [swp_comm]
    exact swp_split_aux hab.symm hba
  obtain ⟨q, hqdef⟩ : ∃ q, q = p ∘ swp a b := ⟨_, rfl⟩
  rw [← hqdef] at hqq hanb hbna ⊢
  have hq_ap : ∀ z, q z = p (swp a b z) := fun z => by rw [hqdef]; rfl
  have hne : orbitMap q a ≠ orbitMap q b := by
    intro e
    apply hanb
    rw [← e]
    exact orbitMap_self q a
  have hunion : orbitMap p a ⊆ {z | z ∈ orbitMap q a ∨ z ∈ orbitMap q b} := by
    refine orbitMap_subset (Or.inl (orbitMap_self q a)) ?_
    intro z hz
    by_cases h1 : z = a
    · have e : q b = p a := by rw [hq_ap, swp_right]
      rw [h1, ← e]
      exact Or.inr (orbitMap_step q (orbitMap_self q b))
    · by_cases h2 : z = b
      · have e : q a = p b := by rw [hq_ap, swp_left]
        rw [h2, ← e]
        exact Or.inl (orbitMap_step q (orbitMap_self q a))
      · have e : q z = p z := by rw [hq_ap, swp_of_ne h1 h2]
        rw [← e]
        rcases hz with h3 | h3
        · exact Or.inl (orbitMap_step q h3)
        · exact Or.inr (orbitMap_step q h3)
  have hout : ∀ y, y ∉ orbitMap p a → orbitMap q y = orbitMap p y := by
    intro y hy
    have it : ∀ n, q^[n] y = p^[n] y := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have h1 : p^[n] y ≠ a := fun e =>
          hy (orbitMap_symm hpp (mem_orbitMap.2 ⟨n, e⟩))
        have h2 : p^[n] y ≠ b := fun e =>
          hy (orbitMap_trans h (orbitMap_symm hpp (mem_orbitMap.2 ⟨n, e⟩)))
        rw [iterate_succ_apply', iterate_succ_apply', ih, hq_ap, swp_of_ne h1 h2]
    ext z
    simp only [mem_orbitMap, it]
  have heq : setOfOrbits D q = insert (orbitMap q a)
      (insert (orbitMap q b) (setOfOrbits D p \ {orbitMap p a})) := by
    ext o
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyO : y ∈ orbitMap p a
      · rcases hunion hyO with h1 | h1
        · exact Or.inl (orbitMap_eq hqq h1)
        · exact Or.inr (Or.inl (orbitMap_eq hqq h1))
      · refine Or.inr (Or.inr ⟨⟨y, hy, hout y hyO⟩, fun e => hyO ?_⟩)
        have e' : orbitMap q y = orbitMap p a := e
        rw [hout y hyO] at e'
        rw [← e']
        exact orbitMap_self p y
    · rintro (rfl | rfl | ⟨⟨y, hy, rfl⟩, hne'⟩)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
      · have hyO : y ∉ orbitMap p a := fun hh => hne' (orbitMap_eq hpp hh)
        exact ⟨y, hy, (hout y hyO).symm⟩
  have hfin : (setOfOrbits D p \ {orbitMap p a}).Finite :=
    (orbits_finite hD p).subset sdiff_subset
  have hb_notin : orbitMap q b ∉ setOfOrbits D p \ {orbitMap p a} := by
    rintro ⟨⟨z, -, e⟩, hne'⟩
    have h1 : b ∈ orbitMap p z := by
      rw [← e]
      exact orbitMap_self q b
    exact hne' (e.trans ((orbitMap_eq hpp h1).symm.trans (orbitMap_eq hpp h)))
  have ha_notin : orbitMap q a ∉ insert (orbitMap q b) (setOfOrbits D p \ {orbitMap p a}) := by
    rintro (e | ⟨⟨z, -, e⟩, hne'⟩)
    · exact hne e
    · have h1 : a ∈ orbitMap p z := by
        rw [← e]
        exact orbitMap_self q a
      exact hne' (e.trans (orbitMap_eq hpp h1).symm)
  have hcard := Set.ncard_sdiff_singleton_add_one
    (show orbitMap p a ∈ setOfOrbits D p from ⟨a, ha, rfl⟩) (orbits_finite hD p)
  unfold numberOfOrbits
  rw [heq, Set.ncard_insert_of_notMem ha_notin (hfin.insert _),
    Set.ncard_insert_of_notMem hb_notin hfin, ← hcard]

/-- After the transposition of two points of two orbits, the points are in one orbit. -/
theorem swp_merge_aux {p : α → α} (hpp : PerPerm p) {a b : α} (h : b ∉ orbitMap p a) :
    b ∈ orbitMap (p ∘ swp a b) a := by
  classical
  have hex := hpp.2 b
  obtain ⟨l, ⟨hl0, hl⟩, hmin⟩ : ∃ l, (0 < l ∧ p^[l] b = b) ∧
      ∀ i < l, ¬ (0 < i ∧ p^[i] b = b) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have chain : ∀ i, 1 ≤ i → i ≤ l → (p ∘ swp a b)^[i] a = p^[i] b := by
    intro i
    induction i with
    | zero =>
      intro h0
      omega
    | succ i ih =>
      intro _ hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · show p (swp a b a) = p b
        rw [swp_left]
      · have h1 : p^[i] b ≠ a := fun e =>
          h (orbitMap_symm hpp (mem_orbitMap.2 ⟨i, e⟩))
        have h2 : p^[i] b ≠ b := fun e => hmin i (by omega) ⟨hpos, e⟩
        rw [iterate_succ_apply', ih hpos (by omega), comp_apply, swp_of_ne h1 h2]
        exact (iterate_succ_apply' _ _ _).symm
  exact mem_orbitMap.2 ⟨l, (chain l hl0 le_rfl).trans hl⟩

/-- The transposition of two points of two orbits merges the orbits (`lemma_edge_merge`). -/
theorem swp_merge {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) {a b : α}
    (ha : a ∈ D) (hb : b ∈ D) (h : b ∉ orbitMap p a) :
    numberOfOrbits D (p ∘ swp a b) + 1 = numberOfOrbits D p := by
  have hab : a ≠ b := fun e => h (by rw [← e]; exact orbitMap_self p a)
  have hq := perm_comp hp (perm_swp ha hb)
  have e : (p ∘ swp a b) ∘ swp a b = p := by
    funext z
    simp only [comp_apply, swp_swp]
  have h1 := swp_split hD hq ha hb hab (swp_merge_aux (perm_perPerm hD hp) h)
  rw [e] at h1
  exact h1.symm

end Kepler.Sample
