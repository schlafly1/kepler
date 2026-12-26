/-
The first half of the main statement, stage 17: `KIZHLTL2` (`packing/KIZHLTL.hl`).

* `sol_sum_ge`: the solid angles at a point of the packing, of the cells that have the point,
  add up to at least `4 π`;
* `totalSolid_sum_ge`: the sum of `total_solid` over the cells in the ball of radius `r` is at
  least `4 π` times the number of points of the packing in the ball of radius `r - 8`;
* `shell_count`: the number of points of the packing in the ball of radius `r` and not in the
  ball of radius `r - 8` is at most `760 r ^ 2`;
* `KIZHLTL2`: `KIZHLTL2_concl`, with the constant `- 6080 mm1`;
* `kepler_conjecture_of_four`: the Kepler conjecture from the statements that are left.
The proofs are not Flyspeck's.
-/
import KeplerSample.Kizhltl2b
import KeplerSample.Gltvhum

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem exists_common_radius {ι : Type*} (G : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ X ∈ G, ∃ ε > 0, ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → P X ε') :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∀ X ∈ G, P X ε' := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε1, h1, h1', hs⟩ := ih fun X hX => h X (Finset.mem_insert_of_mem hX)
    obtain ⟨ε2, h2, ha2⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min ε1 ε2, lt_min h1 h2, (min_le_left _ _).trans h1', fun ε' hε' hle X hX => ?_⟩
    rcases Finset.mem_insert.1 hX with rfl | hX
    · exact ha2 ε' hε' (hle.trans (min_le_right _ _))
    · exact hs ε' hε' (hle.trans (min_le_left _ _)) X hX

open Classical in
/-- The solid angles at a point of the packing, of the cells that have the point, add up to at
least `4 π`. -/
theorem sol_sum_ge {V : Set Space} (hP : Packing V) (hS : Saturated V) {u : Space} (hu : u ∈ V)
    (Fs : Finset (Set Space)) (hFs : ∀ X ∈ Fs, X ∈ mcellSet V)
    (hall : ∀ X ∈ mcellSet V, u ∈ X → X ∈ Fs) :
    4 * π ≤ ∑ X ∈ Fs, if u ∈ X ∧ ¬ NullSet X then sol u X else 0 := by
  classical
  rw [← Finset.sum_filter]
  obtain ⟨ε, hε, hε1, hsol⟩ := exists_common_radius (Fs.filter fun X => u ∈ X ∧ ¬ NullSet X)
    (fun X ε' => sol u X = 3 * holVol (X ∩ ball u ε') / ε' ^ 3) (fun X hX => by
      obtain ⟨hXF, huX, hn⟩ := Finset.mem_filter.1 hX
      exact sol_cell hP (hFs X hXF) hn hu huX)
  have hsol' := hsol ε hε le_rfl
  rw [Finset.sum_congr rfl hsol']
  have h12 : (1 : ℝ) ≤ √2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at this
  have hNnull : volume (⋃ X ∈ Fs.filter fun X => NullSet X, X) = 0 :=
    nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le _ _).trans (by
      rw [Finset.sum_eq_zero]
      intro X hX
      exact (Finset.mem_filter.1 hX).2))
  have hcover : ball u ε ⊆ (⋃ X ∈ Fs.filter fun X => NullSet X, X) ∪
      ⋃ X ∈ Fs.filter fun X => u ∈ X ∧ ¬ NullSet X, X ∩ ball u ε := by
    intro x hx
    have hx1 : x ∈ ball u 1 := ball_subset_ball hε1 hx
    obtain ⟨vl, hbv, hxr, htr⟩ := (GLTVHUM hP hS hu x).1 (ball_subset_voronoiClosed hP hu hx1)
    obtain ⟨i, hi, hxi⟩ := SLTSTLO1 hP hbv hxr
    have hhead : vl.headI = u := by
      obtain ⟨a, b, c, d, rfl⟩ := Marchal1.BARV_3_EXPLICIT V vl hbv
      rw [truncateSimplex_eq_take (by simp)] at htr
      have : [a] = [u] := htr
      simpa using this
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [mcell_zero] at hxi
      exact hxi.2 (by rw [hhead]; exact ball_subset_ball h12 hx1)
    have huX : u ∈ mcell i V vl := by
      rw [← hhead]; exact head_mem_mcell hbv hi0 ⟨x, hxi⟩
    have hXm : mcell i V vl ∈ mcellSet V := ⟨i, vl, rfl, hbv⟩
    have hXF := hall _ hXm huX
    by_cases hn : NullSet (mcell i V vl)
    · left
      simp only [mem_iUnion, exists_prop]
      exact ⟨_, Finset.mem_filter.2 ⟨hXF, hn⟩, hxi⟩
    · right
      simp only [mem_iUnion, exists_prop]
      exact ⟨_, Finset.mem_filter.2 ⟨hXF, huX, hn⟩, hxi, hx⟩
  have htop : ∀ X ∈ Fs.filter fun X => u ∈ X ∧ ¬ NullSet X, volume (X ∩ ball u ε) ≠ ⊤ :=
    fun X _ => ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hle : volume (ball u ε) ≤
      ∑ X ∈ Fs.filter fun X => u ∈ X ∧ ¬ NullSet X, volume (X ∩ ball u ε) :=
    calc volume (ball u ε) ≤ _ := measure_mono hcover
      _ ≤ volume (⋃ X ∈ Fs.filter fun X => NullSet X, X) +
          volume (⋃ X ∈ Fs.filter fun X => u ∈ X ∧ ¬ NullSet X, X ∩ ball u ε) :=
        measure_union_le _ _
      _ ≤ 0 + _ := by
        rw [hNnull]; exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ = _ := zero_add _
  have hreal : ε ^ 3 * (π * 4 / 3) ≤
      ∑ X ∈ Fs.filter fun X => u ∈ X ∧ ¬ NullSet X, holVol (X ∩ ball u ε) := by
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 htop) hle
    rw [ENNReal.toReal_sum htop] at this
    have hb : (volume (ball u ε)).toReal = ε ^ 3 * (π * 4 / 3) := vol_ball u hε.le
    rw [hb] at this
    exact this
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  rw [← Finset.sum_div, ← Finset.mul_sum, le_div_iff₀ hε3]
  nlinarith

/-- The sum of `total_solid` over the cells in a ball. -/
theorem totalSolid_sum_ge {V : Set Space} (hP : Packing V) (hS : Saturated V) (r : ℝ) :
    4 * π * ((V ∩ ball 0 (r - 8)).ncard : ℝ) ≤ ∑ᶠ X ∈ cellsIn V r, totalSolid V X := by
  classical
  have hF : (cellsIn V r).Finite := finiteMcellSet V r hP hS
  have hA : (V ∩ ball 0 (r - 8)).Finite := KIUMVTC 0 (r - 8) hP
  have hmem : ∀ X ∈ hF.toFinset, X ⊆ ball 0 r ∧ X ∈ mcellSet V := fun X hX =>
    hF.mem_toFinset.1 hX
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Set.ncard_eq_toFinset_card _ hA]
  have h1 : ∀ X ∈ hF.toFinset,
      ∑ u ∈ hA.toFinset, (if u ∈ X ∧ ¬ NullSet X then sol u X else 0) ≤ totalSolid V X := by
    intro X hX
    obtain ⟨hXb, hXm⟩ := hmem X hX
    unfold totalSolid
    by_cases hn : NullSet X
    · have e : VX V X = ∅ := by unfold VX; rw [if_pos hn]
      rw [e, finsum_mem_empty, Finset.sum_eq_zero]
      intro u _
      rw [if_neg (fun h => h.2 hn)]
    · rw [VX_eq hP hXm hn]
      have hfin : (V ∩ X).Finite :=
        (KIUMVTC 0 r hP).subset fun u hu => ⟨hu.1, hXb hu.2⟩
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      have e : ∀ u ∈ hA.toFinset, (if u ∈ X ∧ ¬ NullSet X then sol u X else 0) =
          if u ∈ X then sol u X else 0 := by
        intro u _
        by_cases huX : u ∈ X
        · rw [if_pos ⟨huX, hn⟩, if_pos huX]
        · rw [if_neg (fun h => huX h.1), if_neg huX]
      rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro u hu
        obtain ⟨huA, huX⟩ := Finset.mem_filter.1 hu
        exact hfin.mem_toFinset.2 ⟨(hA.mem_toFinset.1 huA).1, huX⟩
      · intro u hu _
        obtain ⟨huV, huX⟩ := hfin.mem_toFinset.1 hu
        obtain ⟨ε, hε, hsol⟩ := sol_cell hP hXm hn huV huX
        rw [hsol ε hε le_rfl]
        exact div_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (pow_pos hε 3).le
  have h2 : ∀ u ∈ hA.toFinset,
      4 * π ≤ ∑ X ∈ hF.toFinset, (if u ∈ X ∧ ¬ NullSet X then sol u X else 0) := by
    intro u hu
    obtain ⟨huV, hub⟩ := hA.mem_toFinset.1 hu
    refine sol_sum_ge hP hS huV _ (fun X hX => (hmem X hX).2) fun X hXm huX => ?_
    refine hF.mem_toFinset.2 ⟨fun x hx => ?_, hXm⟩
    have := mcell_diam hP hS hXm hx huX
    rw [mem_ball] at hub ⊢
    linarith [dist_triangle x u 0]
  calc 4 * π * (hA.toFinset.card : ℝ) = ∑ _u ∈ hA.toFinset, 4 * π := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ u ∈ hA.toFinset, ∑ X ∈ hF.toFinset,
          (if u ∈ X ∧ ¬ NullSet X then sol u X else 0) := Finset.sum_le_sum h2
    _ = ∑ X ∈ hF.toFinset, ∑ u ∈ hA.toFinset,
          (if u ∈ X ∧ ¬ NullSet X then sol u X else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum h1

/-- The points of the packing in a shell. -/
theorem shell_count {V : Set Space} (hP : Packing V) {r : ℝ} (hr : 1 ≤ r) :
    ((V ∩ ball 0 r).ncard : ℝ) ≤ ((V ∩ ball 0 (r - 8)).ncard : ℝ) + 760 * r ^ 2 := by
  classical
  have hT : (V ∩ ball 0 r).Finite := KIUMVTC 0 r hP
  have hsub : V ∩ ball 0 (r - 8) ⊆ V ∩ ball 0 r := fun u hu =>
    ⟨hu.1, ball_subset_ball (by linarith) hu.2⟩
  have hG : ((V ∩ ball 0 r) \ (V ∩ ball 0 (r - 8))).Finite := hT.subset diff_subset
  have hcard := Set.ncard_diff_add_ncard_of_subset hsub hT
  have hcard' : ((V ∩ ball 0 r).ncard : ℝ) =
      (((V ∩ ball 0 r) \ (V ∩ ball 0 (r - 8))).ncard : ℝ) + ((V ∩ ball 0 (r - 8)).ncard : ℝ) := by
    rw [← hcard]; push_cast; ring
  rw [hcard', Set.ncard_eq_toFinset_card _ hG]
  have hGm : ∀ v ∈ hG.toFinset, v ∈ V ∧ dist v 0 < r ∧ r - 8 ≤ dist v 0 := by
    intro v hv
    obtain ⟨⟨hvV, hvb⟩, hnot⟩ := hG.mem_toFinset.1 hv
    refine ⟨hvV, mem_ball.1 hvb, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hnot ⟨hvV, mem_ball.2 hcon⟩
  have hvb := vol_balls hP hG.toFinset (fun v hv => (hGm v hv).1)
  have hvb' : (volume (⋃ v ∈ hG.toFinset, ball v (1 : ℝ))).toReal =
      (hG.toFinset.card : ℝ) * (π * 4 / 3) := hvb
  have hUsub : (⋃ v ∈ hG.toFinset, ball v (1 : ℝ)) ⊆ ball (0 : Space) (r + 1) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    rw [mem_ball] at hxv ⊢
    linarith [dist_triangle x v 0, (hGm v hv).2.1]
  have hUtop : volume (⋃ v ∈ hG.toFinset, ball v (1 : ℝ)) ≠ ⊤ :=
    ((measure_mono hUsub).trans_lt measure_ball_lt_top).ne
  have hpi := Real.pi_pos
  have hbig : (volume (ball (0 : Space) (r + 1))).toReal = (r + 1) ^ 3 * (π * 4 / 3) :=
    vol_ball 0 (by linarith)
  have hc3 : (0 : ℝ) < π * 4 / 3 := by positivity
  have key : (hG.toFinset.card : ℝ) ≤ 760 * r ^ 2 := by
    rcases le_or_gt 9 r with h9 | h9
    · have hdisj : Disjoint (⋃ v ∈ hG.toFinset, ball v (1 : ℝ)) (ball (0 : Space) (r - 9)) := by
        rw [Set.disjoint_left]
        intro x hx hx0
        simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨v, hv, hxv⟩ := hx
        rw [mem_ball] at hxv hx0
        linarith [dist_triangle v x 0, dist_comm v x, (hGm v hv).2.2]
      have h1 : volume (⋃ v ∈ hG.toFinset, ball v (1 : ℝ)) + volume (ball (0 : Space) (r - 9)) ≤
          volume (ball (0 : Space) (r + 1)) := by
        rw [← measure_union hdisj measurableSet_ball]
        refine measure_mono (union_subset hUsub (ball_subset_ball (by linarith)))
      have h2 := ENNReal.toReal_mono measure_ball_lt_top.ne h1
      have hsmall : (volume (ball (0 : Space) (r - 9))).toReal = (r - 9) ^ 3 * (π * 4 / 3) :=
        vol_ball 0 (by linarith)
      rw [ENNReal.toReal_add hUtop measure_ball_lt_top.ne, hvb', hbig, hsmall] at h2
      have h3 : (hG.toFinset.card : ℝ) + (r - 9) ^ 3 ≤ (r + 1) ^ 3 := by
        have : ((hG.toFinset.card : ℝ) + (r - 9) ^ 3) * (π * 4 / 3) ≤
            (r + 1) ^ 3 * (π * 4 / 3) := by linarith
        exact le_of_mul_le_mul_right this hc3
      nlinarith
    · have hbt : volume (ball (0 : Space) (r + 1)) ≠ ⊤ := measure_ball_lt_top.ne
      have h1 := ENNReal.toReal_mono hbt (measure_mono hUsub)
      rw [hvb', hbig] at h1
      have h3 : (hG.toFinset.card : ℝ) ≤ (r + 1) ^ 3 := le_of_mul_le_mul_right h1 hc3
      have h4 : (r + 1) ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      nlinarith [sq_nonneg r]
  linarith

theorem mm1_nonneg : 0 ≤ Flyspeck.mm1 := by
  have hs : Flyspeck.sol0 = sol0 := rfl
  obtain ⟨hlo, hhi⟩ := sol0_bounds
  have hlo' : (5512849 / 10000000 : ℝ) < sol0 := by
    have : ((Tame.sol0Lo : ℚ) : ℝ) = 5512849 / 10000000 := by unfold Tame.sol0Lo; norm_num
    rwa [this] at hlo
  have hhi' : sol0 < (5512865 / 10000000 : ℝ) := by
    have : ((Tame.sol0Hi : ℚ) : ℝ) = 5512865 / 10000000 := by unfold Tame.sol0Hi; norm_num
    rwa [this] at hhi
  have hp1 := pi_gt_d2
  have ht : 0 < 4 * π - 20 * sol0 := by linarith
  unfold Flyspeck.mm1 Flyspeck.tau0
  rw [hs, hsqrt_of_nonneg (by norm_num)]
  exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ht.le

/-- `KIZHLTL2`: the points of the packing in a ball against the solid angles of the cells. -/
theorem KIZHLTL2 : KIZHLTL2_concl := by
  intro V
  refine ⟨-(6080 * Flyspeck.mm1), fun r hS hP hr => ?_⟩
  have hm := mm1_nonneg
  have hpi := Real.pi_pos
  have hT := totalSolid_sum_ge hP hS r
  have hc := shell_count hP hr
  have h1 : 2 * Flyspeck.mm1 / π * (4 * π * ((V ∩ ball 0 (r - 8)).ncard : ℝ)) ≤
      2 * Flyspeck.mm1 / π * ∑ᶠ X ∈ cellsIn V r, totalSolid V X :=
    mul_le_mul_of_nonneg_left hT (div_nonneg (by linarith) hpi.le)
  have e : 2 * Flyspeck.mm1 / π * (4 * π * ((V ∩ ball 0 (r - 8)).ncard : ℝ)) =
      8 * Flyspeck.mm1 * ((V ∩ ball 0 (r - 8)).ncard : ℝ) := by
    field_simp
    ring
  have h2 := mul_nonneg hm (sub_nonneg.2 hc)
  nlinarith

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the four statements of the packing chapter that are proved in later files. -/
theorem kepler_conjecture_of_four (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (k4 : KIZHLTL4_concl) (sg : SumGammaX_concl)
    (ox : OXLZLEZ_concl) (ts : TSKAJXY_concl) : KeplerConjecture :=
  kepler_conjecture_of_five h hclass KIZHLTL2 k4 sg ox ts

end Kepler.Sample
