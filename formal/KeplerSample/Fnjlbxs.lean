/-
The first half of the main statement, stage 5: Flyspeck's `FNJLBXS`
(`tame/ssreflect/FNJLBXS.vhl`).  A packing in the annulus can be rearranged, with the same
norms, so that every node of the standard fan is isolated or surrounded.

As in Flyspeck, the new packing is a largest one for an order on the tuples of points with the
given norms, and a node that is neither isolated nor surrounded could be turned away from its
nearest neighbours (`perturbation`, `one_side`), which gives a larger tuple.  The order here is
the lexicographic order on the sorted list of the distances `dist (x i) (x j)` of all pairs,
where Flyspeck sorts the distances `min_dist_k` from each point to its nearest neighbour.  With
all the pairs the comparison of the two tuples is immediate: the distances that are at most the
distance `dy` to the nearest neighbours do not decrease, the others stay above `dy`, and one
distance `dy` increases.

* `ordStat a j`: the `j`-th smallest value of a finite family `a`, as a minimum of maxima, so
  that it is continuous (`continuousOn_ordStat`); `ordStat_le_iff` counts the values below a
  bound;
* `ordStat_lex`: the comparison of the sorted lists (`real_sorted_lt2`);
* `exists_lexMax`: a largest point of a compact set for the lexicographic order of finitely
  many continuous functions (the sets `C i` of the proof of Flyspeck);
* `fnjlbxs : FNJLBXS_concl`.
-/
import KeplerSample.Perturb

namespace Kepler.Sample
open Metric Set Real

/-! ### Order statistics -/

/-- The minimum of a finite family, `0` if it is empty. -/
noncomputable def fmin {α : Type*} (F : Finset α) (g : α → ℝ) : ℝ :=
  if h : F.Nonempty then F.inf' h g else 0

/-- The maximum of a finite family, `0` if it is empty. -/
noncomputable def fmax {α : Type*} (F : Finset α) (g : α → ℝ) : ℝ :=
  if h : F.Nonempty then F.sup' h g else 0

theorem fmin_le_iff {α : Type*} {F : Finset α} (h : F.Nonempty) (g : α → ℝ) (s : ℝ) :
    fmin F g ≤ s ↔ ∃ b ∈ F, g b ≤ s := by
  unfold fmin
  rw [dif_pos h, Finset.inf'_le_iff]

theorem fmax_le_iff {α : Type*} {F : Finset α} (h : F.Nonempty) (g : α → ℝ) (s : ℝ) :
    fmax F g ≤ s ↔ ∀ b ∈ F, g b ≤ s := by
  unfold fmax
  rw [dif_pos h, Finset.sup'_le_iff]

theorem continuousOn_fmin {X α : Type*} [TopologicalSpace X] {R : Set X} (F : Finset α)
    (g : α → X → ℝ) (hg : ∀ b ∈ F, ContinuousOn (g b) R) :
    ContinuousOn (fun x => fmin F fun b => g b x) R := by
  by_cases h : F.Nonempty
  · simp only [fmin, dif_pos h]
    exact ContinuousOn.finset_inf'_apply h hg
  · simp only [fmin, dif_neg h]
    exact continuousOn_const

theorem continuousOn_fmax {X α : Type*} [TopologicalSpace X] {R : Set X} (F : Finset α)
    (g : α → X → ℝ) (hg : ∀ b ∈ F, ContinuousOn (g b) R) :
    ContinuousOn (fun x => fmax F fun b => g b x) R := by
  by_cases h : F.Nonempty
  · simp only [fmax, dif_pos h]
    exact ContinuousOn.finset_sup'_apply h hg
  · simp only [fmax, dif_neg h]
    exact continuousOn_const

section
variable {ι : Type*} [Fintype ι]

/-- The `j`-th smallest value of a finite family, counted from `0`. -/
noncomputable def ordStat (a : ι → ℝ) (j : ℕ) : ℝ :=
  fmin (Finset.powersetCard (j + 1) Finset.univ) fun T => fmax T a

theorem ordStat_le_iff (a : ι → ℝ) {j : ℕ} (s : ℝ) (hj : j < Fintype.card ι) :
    ordStat a j ≤ s ↔ j + 1 ≤ (Finset.univ.filter fun i => a i ≤ s).card := by
  have hne : (Finset.powersetCard (j + 1) (Finset.univ : Finset ι)).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ]
    omega
  unfold ordStat
  rw [fmin_le_iff hne]
  constructor
  · rintro ⟨T, hT, hTs⟩
    rw [Finset.mem_powersetCard] at hT
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [fmax_le_iff hTne] at hTs
    rw [← hT.2]
    exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hTs i hi⟩
  · intro h
    obtain ⟨T, hTs, hTc⟩ := Finset.le_card_iff_exists_subset_card.1 h
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos]
      omega
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩, ?_⟩
    rw [fmax_le_iff hTne]
    exact fun i hi => (Finset.mem_filter.1 (hTs hi)).2

theorem continuousOn_ordStat {X : Type*} [TopologicalSpace X] {R : Set X} (a : X → ι → ℝ)
    (ha : ∀ i, ContinuousOn (fun x => a x i) R) (j : ℕ) :
    ContinuousOn (fun x => ordStat (a x) j) R := by
  unfold ordStat
  exact continuousOn_fmin _ (fun T x => fmax T (a x)) fun T _ =>
    continuousOn_fmax T (fun i x => a x i) fun i _ => ha i

/-- `real_sorted_lt2`: if the values up to `t` do not decrease, the values above `t` stay above
`t`, and a value `t` increases, then the sorted list increases in the lexicographic order. -/
theorem ordStat_lex {a b : ι → ℝ} {t : ℝ} {r : ι} (h1 : ∀ i, a i ≤ t → a i ≤ b i)
    (h2 : ∀ i, t < a i → t < b i) (h3 : a r = t) (h4 : t < b r) :
    ∃ n, n < Fintype.card ι ∧ (∀ j < n, ordStat a j ≤ ordStat b j) ∧
      ordStat a n < ordStat b n := by
  classical
  set B := Finset.univ.filter fun i => b i ≤ t with hB
  have hrB : r ∉ B := by
    intro h
    have := (Finset.mem_filter.1 h).2
    linarith
  have hBa : ∀ i ∈ B, a i ≤ b i ∧ a i ≤ t := by
    intro i hi
    have hb := (Finset.mem_filter.1 hi).2
    have hat : a i ≤ t := by
      by_contra hc
      have := h2 i (not_le.1 hc)
      linarith
    exact ⟨h1 i hat, hat⟩
  have hn : B.card < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.subset_univ _, fun h => hrB (h ▸ Finset.mem_univ r)⟩)
  refine ⟨B.card, hn, fun j hj => ?_, ?_⟩
  · have hjn : j < Fintype.card ι := hj.trans hn
    have hbt : ordStat b j ≤ t := (ordStat_le_iff b t hjn).2 (Nat.succ_le_of_lt hj)
    rw [ordStat_le_iff a _ hjn]
    have := (ordStat_le_iff b (ordStat b j) hjn).1 le_rfl
    refine this.trans (Finset.card_le_card fun i hi => ?_)
    have hb := (Finset.mem_filter.1 hi).2
    have hiB : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.trans hbt⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hBa i hiB).1.trans hb⟩
  · have hle : ordStat a B.card ≤ t := by
      rw [ordStat_le_iff a t hn, ← Finset.card_insert_of_notMem hrB]
      refine Finset.card_le_card fun i hi => ?_
      rcases Finset.mem_insert.1 hi with hir | hi
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hir, h3]⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hBa i hi).2⟩
    have hgt : t < ordStat b B.card := by
      by_contra hc
      have h5 : B.card + 1 ≤ B.card := by
        convert (ordStat_le_iff b t hn).1 (not_lt.1 hc)
      omega
    linarith

end

/-! ### A largest point for a lexicographic order -/

theorem exists_lexMax {X : Type*} [TopologicalSpace X] [T2Space X] (k : ℕ) :
    ∀ (c : ℕ → X → ℝ) (R : Set X), IsCompact R → R.Nonempty → (∀ j, ContinuousOn (c j) R) →
      ∃ w ∈ R, ∀ y ∈ R, ∀ n < k, (∀ i < n, c i w ≤ c i y) → c n y ≤ c n w := by
  induction k with
  | zero =>
    rintro c R - ⟨x, hx⟩ -
    exact ⟨x, hx, fun y _ n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    intro c R hR hne hc
    obtain ⟨x0, hx0, hmax⟩ := hR.exists_isMaxOn hne (hc 0)
    have hcl : IsClosed (R ∩ c 0 ⁻¹' Ici (c 0 x0)) :=
      (hc 0).preimage_isClosed_of_isClosed hR.isClosed isClosed_Ici
    have hR' : IsCompact (R ∩ c 0 ⁻¹' Ici (c 0 x0)) :=
      hR.of_isClosed_subset hcl inter_subset_left
    obtain ⟨w, hw, hwmax⟩ := ih (fun i => c (i + 1)) _ hR' ⟨x0, hx0, le_refl (c 0 x0)⟩
      (fun j => (hc (j + 1)).mono inter_subset_left)
    have hw0 : c 0 x0 ≤ c 0 w := hw.2
    refine ⟨w, hw.1, fun y hy n hn hpre => ?_⟩
    rcases n with _ | n
    · exact (isMaxOn_iff.1 hmax y hy).trans hw0
    · have h0 := hpre 0 (Nat.succ_pos n)
      have hy' : y ∈ R ∩ c 0 ⁻¹' Ici (c 0 x0) := ⟨hy, show c 0 x0 ≤ c 0 y from hw0.trans h0⟩
      exact hwmax y hy' n (Nat.lt_of_succ_lt_succ hn) fun i hi =>
        hpre (i + 1) (Nat.succ_lt_succ hi)

/-! ### Tuples with given norms -/

theorem tuple_injective {k : ℕ} {x : Fin k → Space} (hx : x ∈ tuples k) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have := hx.2 i j hne
  rw [hij, dist_self] at this
  linarith

/-- The distance of a pair of points of a tuple. -/
noncomputable def pairDist {k : ℕ} (x : Fin k → Space) (p : Fin k × Fin k) : ℝ :=
  dist (x p.1) (x p.2)

theorem continuous_pairDist {k : ℕ} (p : Fin k × Fin k) :
    Continuous fun x : Fin k → Space => pairDist x p := by
  unfold pairDist
  fun_prop

/-- The packings in the annulus, as tuples, with the norms of a given tuple. -/
def normTuples {k : ℕ} (x0 : Fin k → Space) : Set (Fin k → Space) :=
  tuples k ∩ {x | ∀ i, ‖x i‖ = ‖x0 i‖}

theorem isCompact_normTuples {k : ℕ} (x0 : Fin k → Space) : IsCompact (normTuples x0) := by
  refine (isCompact_tuples k).inter_right ?_
  have : {x : Fin k → Space | ∀ i, ‖x i‖ = ‖x0 i‖} = ⋂ i, {x | ‖x i‖ = ‖x0 i‖} := by
    ext x
    simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const

/-- The values of a finite family above `d` are at least `d + ε`. -/
theorem exists_gap_fin {ι : Type*} [Fintype ι] (g : ι → ℝ) (d : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, d < g j → d + ε ≤ g j := by
  classical
  by_cases hne : (Finset.univ.filter fun j => d < g j).Nonempty
  · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _ g hne
    refine ⟨g j0 - d, ?_, fun j hj => ?_⟩
    · have := (Finset.mem_filter.1 hj0).2
      linarith
    · have := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      linarith
  · refine ⟨1, one_pos, fun j hj => ?_⟩
    exact absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩ hne

/-- `Ckqowsa_3_points.dot_pos_lemma`. -/
theorem dot_pos' {v w : Space} (hv : 2 ≤ ‖v‖) (hw : 2 ≤ ‖w‖) (hd : dist v w ≤ 2.52) :
    0 < inner ℝ w v := by
  have h := norm_sub_sq_real v w
  rw [← dist_eq_norm] at h
  have hc := real_inner_comm v w
  have hv2 : 4 ≤ ‖v‖ ^ 2 := by nlinarith
  have hw2 : 4 ≤ ‖w‖ ^ 2 := by nlinarith
  have hd2 : dist v w ^ 2 ≤ 2.52 ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  nlinarith

/-! ### The theorem -/

/-- `FNJLBXS`. -/
theorem fnjlbxs : FNJLBXS_concl := by
  intro V hP hV
  obtain ⟨k, x0, hx0, hr⟩ : ∃ k, ∃ x0 ∈ tuples k, range x0 = V := ⟨_, exists_tuple hP hV⟩
  subst hr
  have hinj0 : Function.Injective x0 := tuple_injective hx0
  obtain ⟨w, hwR, hwmax⟩ := exists_lexMax (Fintype.card (Fin k × Fin k))
    (fun j x => ordStat (pairDist x) j) (normTuples x0) (isCompact_normTuples x0)
    ⟨x0, hx0, fun _ => rfl⟩
    (fun j => continuousOn_ordStat _ (fun p => (continuous_pairDist p).continuousOn) j)
  obtain ⟨hwt, hwn⟩ := hwR
  have hinj : Function.Injective w := tuple_injective hwt
  obtain ⟨hPW, hVW, -⟩ := tuple_range hwt
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : Space → Space, ∀ i, φ (x0 i) = w i := by
    refine ⟨fun v => if h : ∃ i, x0 i = v then w h.choose else v, fun i => ?_⟩
    have h : ∃ j, x0 j = x0 i := ⟨i, rfl⟩
    dsimp only
    rw [dif_pos h]
    exact congrArg w (hinj0 h.choose_spec)
  refine ⟨range w, φ, ⟨?_, ?_, ?_⟩, hPW, hVW, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [hφ]
    exact mem_range_self i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hφ, hφ] at h
    rw [hinj h]
  · rintro _ ⟨i, rfl⟩
    exact ⟨x0 i, mem_range_self i, hφ i⟩
  · rintro _ ⟨i, rfl⟩
    rw [hφ]
    exact (hwn i).symm
  -- a node that is neither isolated nor surrounded
  rintro _ ⟨r, rfl⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hiso, hns⟩ := hcon
  obtain ⟨n, hn0, hvn, hside⟩ := one_side hPW hVW subset_rfl hiso hns
  -- the nearest neighbours
  obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.2 hiso
  obtain ⟨-, ⟨j0, rfl⟩, hne0, hd0⟩ := pair_mem_ESTD.1 hu0.1
  have hj0 : j0 ≠ r := fun h => hne0 (by rw [h])
  obtain ⟨j1, hj1, hmin⟩ := (Finset.univ.erase r).exists_min_image
    (fun j => dist (w j) (w r)) ⟨j0, Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩⟩
  have hj1r : j1 ≠ r := (Finset.mem_erase.1 hj1).1
  have hdmin : ∀ j, j ≠ r → dist (w j1) (w r) ≤ dist (w j) (w r) := fun j hj =>
    hmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have hdy2 : 2 ≤ dist (w j1) (w r) := hwt.2 j1 r hj1r
  have hdyh : dist (w j1) (w r) ≤ 2.52 := by
    have := hdmin j0 hj0
    rw [dist_comm, h0_eq] at hd0
    linarith
  obtain ⟨ε, hε, hgap⟩ := exists_gap_fin (fun j => dist (w j) (w r)) (dist (w j1) (w r))
  have hnr := mem_ballAnnulus.1 (hwt.1 r)
  have hr0 : w r ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnr
    linarith [hnr.1]
  obtain ⟨v2, hnv2, hfar, hnear⟩ := perturbation
    (S := {u | ∃ j, j ≠ r ∧ dist (w j) (w r) = dist (w j1) (w r) ∧ u = w j})
    hε hr0 hn0 hvn (by
      rintro _ ⟨j, hj, hdj, rfl⟩
      have hle : dist (w r) (w j) ≤ 2.52 := by
        rw [dist_comm, hdj]
        exact hdyh
      refine ⟨hside _ ⟨pair_mem_ESTD.2 ⟨mem_range_self r, mem_range_self j,
        fun h => hj (hinj h).symm, by rw [h0_eq]; exact hle⟩, mem_range_self j⟩, ?_⟩
      exact dot_pos' hnr.1 (mem_ballAnnulus.1 (hwt.1 j)).1 hle)
  -- the distances from the new point
  have key : ∀ j, j ≠ r → dist (w j1) (w r) < dist (w j) v2 := by
    intro j hj
    by_cases h : dist (w j) (w r) = dist (w j1) (w r)
    · have := hfar (w j) ⟨j, hj, h, rfl⟩
      rw [dist_comm (w r), dist_comm v2] at this
      linarith
    · have h1 := hgap j (lt_of_le_of_ne (hdmin j hj) (Ne.symm h))
      have h2 := dist_triangle (w j) v2 (w r)
      rw [dist_comm v2 (w r)] at h2
      linarith
  -- the new tuple
  obtain ⟨u, hur, hune⟩ : ∃ u : Fin k → Space, u r = v2 ∧ ∀ j, j ≠ r → u j = w j :=
    ⟨Function.update w r v2, Function.update_self _ _ _,
      fun j hj => Function.update_of_ne hj _ _⟩
  have hpair : ∀ i j, (dist (w i) (w j) ≤ dist (w j1) (w r) →
        dist (w i) (w j) ≤ dist (u i) (u j)) ∧
      (dist (w j1) (w r) < dist (w i) (w j) → dist (w j1) (w r) < dist (u i) (u j)) := by
    intro i j
    by_cases hi : i = r <;> by_cases hj : j = r
    · rw [hi, hj, dist_self, dist_self]
      exact ⟨fun _ => le_rfl, fun h => h⟩
    · have hk := key j hj
      have hm := hdmin j hj
      rw [hi, hur, hune j hj, dist_comm (w r) (w j), dist_comm v2 (w j)]
      exact ⟨fun h => by linarith, fun _ => hk⟩
    · have hk := key i hi
      rw [hj, hur, hune i hi]
      exact ⟨fun h => by linarith, fun _ => hk⟩
    · rw [hune i hi, hune j hj]
      exact ⟨fun _ => le_rfl, fun h => h⟩
  have huR : u ∈ normTuples x0 := by
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
    · by_cases hi : i = r
      · rw [hi, hur, mem_ballAnnulus, hnv2]
        exact hnr
      · rw [hune i hi]
        exact hwt.1 i
    · have h2 := hwt.2 i j hij
      obtain ⟨p1, p2⟩ := hpair i j
      rcases le_or_gt (dist (w i) (w j)) (dist (w j1) (w r)) with h | h
      · linarith [p1 h]
      · linarith [p2 h]
    · by_cases hi : i = r
      · rw [hi, hur, hnv2]
        exact hwn r
      · rw [hune i hi]
        exact hwn i
  obtain ⟨m, hm, hpre, hlt⟩ := ordStat_lex (a := pairDist w) (b := pairDist u)
    (t := dist (w j1) (w r)) (r := (j1, r)) (fun p => (hpair p.1 p.2).1)
    (fun p => (hpair p.1 p.2).2) rfl (by
      show dist (w j1) (w r) < dist (u j1) (u r)
      rw [hur, hune j1 hj1r]
      exact key j1 hj1r)
  exact absurd (hwmax u huR m hm hpre) (not_le.2 hlt)

end Kepler.Sample
