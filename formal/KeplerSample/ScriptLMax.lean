/-
The first half of the main statement, stage 3: `scriptL` attains its maximum on the packings in
the annulus (`tame/ssreflect/FNJLBXS.vhl`: `card_packing_ball_annulus`, `lmfun_continuous`,
`scriptL_attains_max_in_ball_annulus`).

* `card_le_of_packing`: a finite part of a packing in the annulus has at most 43 points (the
  balls of radius 1 at its points are disjoint and lie in the ball of radius 3.52);
* `finite_packing_annulus`, `ncard_packing_annulus`;
* `continuous_lmfun`;
* `tuples k`: the `k`-tuples of points of the annulus at mutual distance at least 2, a compact
  set; `tupleL x`, the sum of `lmfun (‖x i‖ / 2)`, is `scriptL` of the set of the points;
* `scriptLMax : ScriptLMax`.

Not Flyspeck's proof, which codes a list of `k` points as a vector of `ℝ¹⁵⁰`: here the tuples
are functions on `Fin k`, and the maximum over `k ≤ 43` is taken by induction.
-/
import KeplerSample.Fcdjdot

namespace Kepler.Sample
open Metric Set Real MeasureTheory

/-! ### At most 43 points -/

theorem card_le_of_packing {V : Set Space} (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (F : Finset Space) (hF : ↑F ⊆ V) : F.card ≤ 43 := by
  have hk : (0 : ℝ) < π * 4 / 3 := by positivity
  have hsub : (⋃ v ∈ F, ball v (1 : ℝ)) ⊆ ball (0 : Space) 3.52 := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have h1 : dist x v < 1 := hxv
    have h2 := (annulus_bounds hV (hF hv)).2
    have := dist_triangle x v 0
    exact mem_ball.2 (by linarith)
  have hb : volume (ball (0 : Space) 3.52) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hle : vol (⋃ v ∈ F, ball v (1 : ℝ)) ≤ vol (ball (0 : Space) 3.52) :=
    ENNReal.toReal_mono hb (measure_mono hsub)
  rw [vol_balls hP F hF, vol_ball 0 (by norm_num)] at hle
  have h3 : (F.card : ℝ) ≤ 3.52 ^ 3 := le_of_mul_le_mul_right hle hk
  by_contra hc
  have h44 : (44 : ℝ) ≤ F.card := by exact_mod_cast (not_le.1 hc)
  norm_num at h3
  linarith

/-- `finite_packing_ball_annulus`. -/
theorem finite_packing_annulus {V : Set Space} (hP : Packing V) (hV : V ⊆ ballAnnulus) :
    V.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf 44
  have := card_le_of_packing hP hV t ht
  omega

/-- `card_packing_ball_annulus`. -/
theorem ncard_packing_annulus {V : Set Space} (hP : Packing V) (hV : V ⊆ ballAnnulus) :
    V.ncard ≤ 43 := by
  have hfin := finite_packing_annulus hP hV
  rw [Set.ncard_eq_toFinset_card V hfin]
  exact card_le_of_packing hP hV _ (by simp)

/-! ### Continuity -/

theorem lmfun_eq_max (h : ℝ) : lmfun h = max ((h0 - h) / (h0 - 1)) 0 := by
  have hp : (0 : ℝ) < h0 - 1 := by unfold h0; norm_num
  unfold lmfun
  split_ifs with hh
  · rw [max_eq_left (div_nonneg (by linarith) hp.le)]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)]

/-- `lmfun_continuous`. -/
theorem continuous_lmfun : Continuous lmfun := by
  have h : lmfun = fun h => max ((h0 - h) / (h0 - 1)) 0 := funext lmfun_eq_max
  rw [h]
  exact (by fun_prop : Continuous fun h : ℝ => (h0 - h) / (h0 - 1)).max continuous_const

theorem isCompact_ballAnnulus : IsCompact ballAnnulus :=
  (isCompact_closedBall (0 : Space) _).diff isOpen_ball

/-! ### Tuples of points -/

/-- The `k`-tuples of points of the annulus at mutual distance at least 2. -/
def tuples (k : ℕ) : Set (Fin k → Space) :=
  {x | (∀ i, x i ∈ ballAnnulus) ∧ ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)}

/-- `scriptL` of a tuple. -/
noncomputable def tupleL {k : ℕ} (x : Fin k → Space) : ℝ := ∑ i, lmfun (‖x i‖ / 2)

theorem isCompact_tuples (k : ℕ) : IsCompact (tuples k) := by
  have h1 : IsCompact (univ.pi fun _ : Fin k => ballAnnulus) :=
    isCompact_univ_pi fun _ => isCompact_ballAnnulus
  have h2 : IsClosed {x : Fin k → Space | ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have h3 : tuples k = (univ.pi fun _ : Fin k => ballAnnulus) ∩
      {x : Fin k → Space | ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)} := by
    ext x
    simp [tuples]
  rw [h3]
  exact h1.inter_right h2

theorem continuous_tupleL (k : ℕ) : Continuous (tupleL : (Fin k → Space) → ℝ) := by
  unfold tupleL
  exact continuous_finsetSum _ fun i _ => continuous_lmfun.comp (by fun_prop)

/-- The set of the points of a tuple. -/
theorem tuple_range {k : ℕ} {x : Fin k → Space} (hx : x ∈ tuples k) :
    Packing (range x) ∧ range x ⊆ ballAnnulus ∧ scriptL (range x) = tupleL x := by
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have := hx.2 i j hne
    rw [hij, dist_self] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩ huv
    exact hx.2 i j fun hij => huv (by rw [hij])
  · rintro u ⟨i, rfl⟩
    exact hx.1 i
  · unfold scriptL tupleL
    rw [finsum_mem_range hinj, finsum_eq_sum_of_fintype]

/-- A packing in the annulus is the set of the points of a tuple. -/
theorem exists_tuple {V : Set Space} (hP : Packing V) (hV : V ⊆ ballAnnulus) :
    ∃ x ∈ tuples V.ncard, range x = V := by
  have hfin := finite_packing_annulus hP hV
  let _ := hfin.fintype
  have hc : Fintype.card ↥V = V.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i : Space), ⟨fun i => hV (e.symm i).2, ?_⟩, ?_⟩
  · intro i j hij
    apply hP _ (e.symm i).2 _ (e.symm j).2
    intro h
    exact hij (e.symm.injective (Subtype.ext h))
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hv
      exact ⟨e ⟨v, hv⟩, by simp⟩

/-! ### The maximum -/

theorem scriptL_max_le (n : ℕ) :
    ∃ W : Set Space, Packing W ∧ W ⊆ ballAnnulus ∧
      ∀ V : Set Space, Packing V → V ⊆ ballAnnulus → V.ncard ≤ n → scriptL V ≤ scriptL W := by
  induction n with
  | zero =>
    refine ⟨∅, fun u hu => absurd hu (notMem_empty u), empty_subset _, ?_⟩
    intro V hP hV hn
    have : V = ∅ := (Set.ncard_eq_zero (finite_packing_annulus hP hV)).1 (Nat.le_zero.1 hn)
    rw [this]
  | succ n ih =>
    obtain ⟨W, hPW, hW, hmaxW⟩ := ih
    by_cases hne : (tuples (n + 1)).Nonempty
    · obtain ⟨x, hx, hmax⟩ :=
        (isCompact_tuples (n + 1)).exists_isMaxOn hne (continuous_tupleL _).continuousOn
      obtain ⟨hPx, hxA, hLx⟩ := tuple_range hx
      have key : ∀ (k : ℕ) (y : Fin k → Space), k = n + 1 → y ∈ tuples k → tupleL y ≤ tupleL x := by
        intro k y hk hy
        subst hk
        exact isMaxOn_iff.1 hmax y hy
      by_cases hc : scriptL W ≤ tupleL x
      · refine ⟨range x, hPx, hxA, ?_⟩
        intro V hP hV hn
        rw [hLx]
        by_cases hle : V.ncard ≤ n
        · exact (hmaxW V hP hV hle).trans hc
        · obtain ⟨y, hy, hyV⟩ := exists_tuple hP hV
          rw [← hyV, (tuple_range hy).2.2]
          exact key _ y (by omega) hy
      · refine ⟨W, hPW, hW, ?_⟩
        intro V hP hV hn
        by_cases hle : V.ncard ≤ n
        · exact hmaxW V hP hV hle
        · obtain ⟨y, hy, hyV⟩ := exists_tuple hP hV
          rw [← hyV, (tuple_range hy).2.2]
          exact (key _ y (by omega) hy).trans (not_le.1 hc).le
    · refine ⟨W, hPW, hW, ?_⟩
      intro V hP hV hn
      by_cases hle : V.ncard ≤ n
      · exact hmaxW V hP hV hle
      · exfalso
        have key : ∀ (k : ℕ) (y : Fin k → Space), k = n + 1 → y ∈ tuples k → False := by
          intro k y hk hy
          subst hk
          exact hne ⟨y, hy⟩
        obtain ⟨y, hy, _⟩ := exists_tuple hP hV
        exact key _ y (by omega) hy

/-- `scriptL_attains_max_in_ball_annulus`. -/
theorem scriptLMax : ScriptLMax := by
  obtain ⟨W, hPW, hW, hmax⟩ := scriptL_max_le 43
  exact ⟨W, hPW, hW, fun V hV => hmax V hV.1 hV.2 (ncard_packing_annulus hV.1 hV.2)⟩

end Kepler.Sample
