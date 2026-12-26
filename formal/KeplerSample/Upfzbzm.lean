/-
The first half of the main statement, stage 9: Lemma [UPFZBZM] (`packing/UPFZBZM.hl`).

`marchal_of`: `MarchalConclusion` (a saturated packing with the inequality of `lmfun` has a
negligible FCC-compatible function) from seven statements of the packing chapter.  The fifth
is proved in `CellFinite.lean`; the others in later files:

* `KIZHLTL1_concl`, `KIZHLTL2_concl`, `KIZHLTL4_concl` (`packing/KIZHLTL.hl`): the sums over
  the cells in a ball of the volumes, the solid angles and the dihedral angles, against the
  sums over the points of the packing, up to terms of order `r ^ 2`;
* `SumGammaX_concl` (`packing/sum_gamma.hl`, `SUM_GAMMAX_LMFUN_ESTIMATE`);
* `FiniteMcellSet_concl` (`packing/marchal3.hl`, `FINITE_MCELL_SET_LEMMA`);
* `OXLZLEZ_concl` (`packing/OXLZLEZ3.hl`), the cell cluster inequality;
* `TSKAJXY_concl` (`packing/TSKAJXY3.hl`).

The function is `G u = - vol (voronoi_open V u) + 8 mm1 - 8 mm2 ∑ lmfun (hl [u; v])`.
Also `hl_pair`: `hl [u; v] = dist u v / 2`.
-/
import KeplerSample.PackDefs
import KeplerSample.LpConst

noncomputable section

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `hl [u; v]` is half the distance. -/
theorem hl_pair {u v : Space} : hl [u, v] = dist u v / 2 := by
  have hS : {x : Space | x ∈ [u, v]} = {u, v} := by ext x; simp
  have hc : IsCC ({u, v} : Set Space) (midpoint ℝ u v) (dist u v / 2) := by
    refine ⟨?_, ?_⟩
    · exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · intro w hw
      rcases hw with rfl | rfl
      · rw [dist_comm, dist_left_midpoint]; simp; ring
      · rw [dist_comm, dist_right_midpoint]; simp; ring
  rw [hl, hS]
  exact hc.radV_eq ⟨u, by simp⟩

/-- The sets of cells in a ball. -/
def cellsIn (V : Set Space) (r : ℝ) : Set (Set Space) := {X | X ⊆ ball 0 r ∧ X ∈ mcellSet V}

/-- The sum of `lmfun` over the points near `u`. -/
def nbrSum (V : Set Space) (u : Space) : ℝ :=
  ∑ᶠ v ∈ {v | v ∈ V ∧ u ≠ v ∧ dist u v ≤ 2 * h0}, lmfun (hl [u, v])

/-- `Pack_concl.KIZHLTL1_concl`.  Proved in a later file. -/
def KIZHLTL1_concl : Prop :=
  ∀ V : Set Space, ∃ c : ℝ, ∀ r : ℝ, Saturated V → Packing V → 1 ≤ r →
    ∑ᶠ X ∈ cellsIn V r, vol X + c * r ^ 2 ≤ ∑ᶠ u ∈ V ∩ ball 0 r, vol (voronoiOpen V u)

/-- `Pack_concl.KIZHLTL2_concl`.  Proved in a later file. -/
def KIZHLTL2_concl : Prop :=
  ∀ V : Set Space, ∃ c : ℝ, ∀ r : ℝ, Saturated V → Packing V → 1 ≤ r →
    ((V ∩ ball 0 r).ncard : ℝ) * 8 * Flyspeck.mm1 + c * r ^ 2 ≤
      2 * Flyspeck.mm1 / π * ∑ᶠ X ∈ cellsIn V r, totalSolid V X

/-- `Kizhltl.KIZHLTL4_concl`.  Proved in a later file. -/
def KIZHLTL4_concl : Prop :=
  ∀ V : Set Space, ∃ c : ℝ, ∀ r : ℝ, Saturated V → Packing V → 1 ≤ r →
    8 * Flyspeck.mm2 / π * ∑ᶠ X ∈ cellsIn V r, edgeSum V X lmfun + c * r ^ 2 ≤
      8 * Flyspeck.mm2 * ∑ᶠ u ∈ V ∩ ball 0 r, nbrSum V u

/-- `Sum_gammax_lmfun_estimate.SUM_GAMMAX_LMFUN_ESTIMATE_concl`.  Proved in a later file. -/
def SumGammaX_concl : Prop :=
  ∀ V : Set Space, ∃ c : ℝ, ∀ r : ℝ, Saturated V → Packing V → 1 ≤ r →
    CellClusterInequality V → TSKAJXY_statement →
    c * r ^ 2 ≤ ∑ᶠ X ∈ cellsIn V r, gammaX V X lmfun

/-- `Marchal_cells_3.FINITE_MCELL_SET_LEMMA`.  Proved in `CellFinite.lean`
(`finiteMcellSet`). -/
def FiniteMcellSet_concl : Prop :=
  ∀ (V : Set Space) (r : ℝ), Packing V → Saturated V → (cellsIn V r).Finite

/-- `Oxlzlez.OXLZLEZ`, the cell cluster inequality.  Proved in a later file. -/
def OXLZLEZ_concl : Prop :=
  Flyspeck.P_pack_nonlinear_non_ox3q1h → Flyspeck.P_ox3q1h →
    ∀ V : Set Space, Packing V → Saturated V → CellClusterInequality V

/-- `Tskajxy.TSKAJXY`.  Proved in `Tskajxy2.lean` (`TSKAJXY`). -/
def TSKAJXY_concl : Prop := Flyspeck.P_pack_nonlinear_non_ox3q1h → TSKAJXY_statement

/-- `ZERO_LE_MM2_LEMMA` and `m1_minus_12m2`: `0 ≤ mm2` and `8 (mm1 - 12 mm2) = √32`. -/
theorem mm_facts : 0 ≤ Flyspeck.mm2 ∧ 8 * (Flyspeck.mm1 - 12 * Flyspeck.mm2) = √32 := by
  have hs : Flyspeck.sol0 = sol0 := rfl
  obtain ⟨hlo, hhi⟩ := sol0_bounds
  have hlo' : (5512849 / 10000000 : ℝ) < sol0 := by
    have : ((Tame.sol0Lo : ℚ) : ℝ) = 5512849 / 10000000 := by unfold Tame.sol0Lo; norm_num
    rwa [this] at hlo
  have hhi' : sol0 < (5512865 / 10000000 : ℝ) := by
    have : ((Tame.sol0Hi : ℚ) : ℝ) = 5512865 / 10000000 := by unfold Tame.sol0Hi; norm_num
    rwa [this] at hhi
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have ht : 0 < 4 * π - 20 * sol0 := by linarith
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h32 : √32 = 4 * √2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold Flyspeck.mm1 Flyspeck.mm2 Flyspeck.tau0
  rw [hs, hsqrt_of_nonneg (by norm_num), hsqrt_of_nonneg (by norm_num), h8, h32]
  constructor
  · apply div_nonneg
    · exact mul_nonneg (by linarith) h2.le
    · linarith
  · have ht' : 4 * π - 20 * sol0 ≠ 0 := ht.ne'
    have key : ∀ t : ℝ, t ≠ 0 → t = 4 * π - 20 * sol0 → sol0 * (2 * √2) / t -
        12 * ((6 * sol0 - π) * √2 / (6 * t)) = √2 / 2 := by
      intro t ht0 htd
      have e1 : sol0 * (2 * √2) / t - 12 * ((6 * sol0 - π) * √2 / (6 * t)) =
          √2 * (2 * π - 10 * sol0) / t := by
        field_simp
        ring
      rw [e1, div_eq_div_iff ht0 two_ne_zero, htd]
      ring
    rw [key _ ht' rfl]; ring

/-- Lemma [UPFZBZM], from the statements of the packing chapter that it uses. -/
theorem marchal_of (k1 : KIZHLTL1_concl) (k2 : KIZHLTL2_concl) (k4 : KIZHLTL4_concl)
    (sg : SumGammaX_concl) (fin : FiniteMcellSet_concl) (ox : OXLZLEZ_concl)
    (ts : TSKAJXY_concl) :
    Flyspeck.P_pack_nonlinear_non_ox3q1h → Flyspeck.P_ox3q1h → MarchalConclusion := by
  intro hn1 hn2 V hP hS hL
  obtain ⟨hm2, hm12⟩ := mm_facts
  have hnbr : ∀ u ∈ V, nbrSum V u ≤ 12 := by
    intro u hu
    have e : nbrSum V u =
        ∑ᶠ v ∈ {v | v ∈ V ∧ u ≠ v ∧ dist u v ≤ 2 * h0}, lmfun (dist u v / 2) :=
      finsum_mem_congr rfl fun v _ => by rw [hl_pair]
    rw [e]; exact hL u hu
  refine ⟨fun u => -vol (voronoiOpen V u) + 8 * Flyspeck.mm1 - 8 * Flyspeck.mm2 * nbrSum V u,
    ?_, ?_⟩
  · -- negligible
    obtain ⟨c1, h1⟩ := k1 V
    obtain ⟨c2, h2⟩ := k2 V
    obtain ⟨c4, h4⟩ := k4 V
    obtain ⟨cs, hs⟩ := sg V
    refine ⟨max 0 (-cs - c1 - c2 - c4), le_max_left _ _, fun r hr => ?_⟩
    have hfin := KIUMVTC 0 r hP
    have hB := fin V r hP hS
    have a1 := h1 r hS hP hr
    have a2 := h2 r hS hP hr
    have a4 := h4 r hS hP hr
    have as := hs r hS hP hr (ox hn1 hn2 V hP hS) (ts hn1)
    have eG : ∑ᶠ u ∈ V ∩ ball 0 r,
        (-vol (voronoiOpen V u) + 8 * Flyspeck.mm1 - 8 * Flyspeck.mm2 * nbrSum V u) =
        -(∑ᶠ u ∈ V ∩ ball 0 r, vol (voronoiOpen V u)) +
          ((V ∩ ball 0 r).ncard : ℝ) * 8 * Flyspeck.mm1 -
          8 * Flyspeck.mm2 * ∑ᶠ u ∈ V ∩ ball 0 r, nbrSum V u := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
        finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
      ring
    have eX : ∑ᶠ X ∈ cellsIn V r, gammaX V X lmfun =
        ∑ᶠ X ∈ cellsIn V r, vol X -
          2 * Flyspeck.mm1 / π * ∑ᶠ X ∈ cellsIn V r, totalSolid V X +
          8 * Flyspeck.mm2 / π * ∑ᶠ X ∈ cellsIn V r, edgeSum V X lmfun := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
        finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rfl
    rw [eG]
    rw [eX] at as
    have hmax : (-cs - c1 - c2 - c4) * r ^ 2 ≤ max 0 (-cs - c1 - c2 - c4) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
    linarith
  · -- FCC-compatible
    intro u hu
    have := mul_le_mul_of_nonneg_left (hnbr u hu) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hm2)
    linarith

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the seven statements of the packing chapter above (proved in later files). -/
theorem kepler_conjecture_of_cells (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (k1 : KIZHLTL1_concl) (k2 : KIZHLTL2_concl)
    (k4 : KIZHLTL4_concl) (sg : SumGammaX_concl) (fin : FiniteMcellSet_concl)
    (ox : OXLZLEZ_concl) (ts : TSKAJXY_concl) : KeplerConjecture :=
  kepler_conjecture_of_marchal h hclass (marchal_of k1 k2 k4 sg fin ox ts)

end Kepler.Sample
