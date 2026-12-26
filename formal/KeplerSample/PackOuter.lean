/-
The first half of the main statement, stage 8: the outer layer of the packing chapter
(`packing/pack1.hl`: `JGXZYGW`; `packing/RDWKARC.hl`: `RDWKARC`).

* `NegligibleFun0`, `FccCompatible` (`Pack_defs.negligible_fun_0`, `fcc_compatible`) and
  `LmfunInequality` (`Pack_defs.lmfun_inequality`, with `dist u v / 2` for `hl [u; v]`);
* `jgxzygw` (Lemma [JGXZYGW]): a saturated packing with a negligible FCC-compatible function
  has density at most `π / √18`;
* `annulus_of`: a point of a packing where the inequality of `lmfun` fails gives, by a
  translation, a packing in the annulus with `scriptL > 12`;
* `MarchalConclusion`: every saturated packing with the inequality of `lmfun` has a negligible
  FCC-compatible function (`UPFZBZM`, with `OXLZLEZ` and `TSKAJXY`).  Proved in a later file.
* `packing_chapter_of`: `PackingChapterMainConclusion` from `MarchalConclusion`;
* `kepler_conjecture_of_marchal`: the Kepler conjecture from the nonlinear inequalities, the
  classification of tame graphs and `MarchalConclusion`.
-/
import KeplerSample.CellProof

namespace Kepler.Sample
open Metric Set MeasureTheory Real

/-- `Pack_defs.negligible_fun_0`. -/
def NegligibleFun0 (f : Space → ℝ) (S : Set Space) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∑ᶠ v ∈ S ∩ ball 0 r, f v ≤ C * r ^ 2

/-- `Pack_defs.fcc_compatible`. -/
def FccCompatible (f : Space → ℝ) (S : Set Space) : Prop :=
  ∀ v ∈ S, √32 ≤ vol (voronoiOpen S v) + f v

/-- `Pack_defs.lmfun_inequality`; `hl [u; v]` is `dist u v / 2` (`hl_pair`, in
`Upfzbzm.lean`). -/
def LmfunInequality (V : Set Space) : Prop :=
  ∀ u ∈ V, ∑ᶠ v ∈ {v | v ∈ V ∧ u ≠ v ∧ dist u v ≤ 2 * h0}, lmfun (dist u v / 2) ≤ 12

/-- The Voronoi cells of the points of a saturated packing in a ball of radius `R` have total
volume at most that of the ball of radius `R + 2`. -/
theorem sum_vol_voronoi_le {S : Set Space} (hp : Packing S) (hs : Saturated S)
    (F : Finset Space) (hF : ↑F ⊆ S) {R : ℝ} (hR : 0 ≤ R) (hFR : ∀ v ∈ F, dist v 0 < R) :
    ∑ v ∈ F, vol (voronoiOpen S v) ≤ (R + 2) ^ 3 * (π * 4 / 3) := by
  have hd : (F : Set Space).PairwiseDisjoint fun v => voronoiOpen S v := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    exact lt_asymm (hxu v (hF hv) (Ne.symm huv)) (hxv u (hF hu) huv)
  have hm := measure_biUnion_finset (μ := (volume : Measure Space)) hd
    (fun v _ => (DRUQUFE hp hs v).2.2.2.1)
  have hsub : (⋃ v ∈ F, voronoiOpen S v) ⊆ ball (0 : Space) (R + 2) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have h1 := voronoiOpen_subset_ball hs v hxv
    rw [mem_ball] at h1 ⊢
    have := dist_triangle x v 0
    have := hFR v hv
    linarith
  have hb : volume (ball (0 : Space) (R + 2)) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hle : vol (⋃ v ∈ F, voronoiOpen S v) ≤ vol (ball (0 : Space) (R + 2)) :=
    ENNReal.toReal_mono hb (measure_mono hsub)
  rw [vol_ball 0 (by linarith)] at hle
  have : vol (⋃ v ∈ F, voronoiOpen S v) = ∑ v ∈ F, vol (voronoiOpen S v) := by
    rw [vol, hm, ENNReal.toReal_sum (fun v _ => (DRUQUFE hp hs v).2.2.2.2.ne)]
    rfl
  linarith

/-- Lemma [JGXZYGW]. -/
theorem jgxzygw {S : Set Space} (hp : Packing S) (hs : Saturated S) {A : Space → ℝ}
    (hA : FccCompatible A S) (hN : NegligibleFun0 A S) :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      vol ((⋃ v ∈ S, ball v 1) ∩ ball 0 r) / vol (ball 0 r) ≤ π / √18 + c / r := by
  obtain ⟨C, hC, hN⟩ := hN
  refine ⟨π / √18 * 63 + C * 4 / √32, fun r hr => ?_⟩
  have hfin := KIUMVTC 0 (r + 1) hp
  set F := hfin.toFinset with hFdef
  have hFmem : ∀ v, v ∈ F ↔ v ∈ S ∧ dist v 0 < r + 1 := by intro v; simp [hFdef]
  have hFS : (↑F : Set Space) ⊆ S := fun v hv => ((hFmem v).1 (by simpa using hv)).1
  have hk : (0 : ℝ) < π * 4 / 3 := by positivity
  have hsub : (⋃ v ∈ S, ball v (1 : ℝ)) ∩ ball 0 r ⊆ ⋃ v ∈ F, ball v (1 : ℝ) := by
    rintro x ⟨hx, hxr⟩
    simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨v, hv, hxv⟩ := hx
    refine ⟨v, (hFmem v).2 ⟨hv, ?_⟩, hxv⟩
    rw [mem_ball] at hxv hxr
    have := dist_triangle_left v 0 x
    linarith
  have hfinU : volume (⋃ v ∈ F, ball v (1 : ℝ)) ≠ ⊤ := by
    refine ((measure_biUnion_finset_le F _).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.2 (fun v _ => measure_ball_lt_top)
  have h1 : vol ((⋃ v ∈ S, ball v (1 : ℝ)) ∩ ball 0 r) ≤ F.card * (π * 4 / 3) := by
    rw [← vol_balls hp F hFS]
    exact ENNReal.toReal_mono hfinU (measure_mono hsub)
  have h2 : √32 * F.card ≤ ∑ v ∈ F, A v + ∑ v ∈ F, vol (voronoiOpen S v) := by
    rw [← Finset.sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => by
      have := hA v (hFS (by simpa using hv)); linarith
  have h3 : ∑ v ∈ F, A v ≤ C * (r + 1) ^ 2 := by
    have := hN (r + 1) (by linarith)
    rwa [finsum_mem_eq_finite_toFinset_sum _ hfin] at this
  have h4 := sum_vol_voronoi_le hp hs F hFS (R := r + 1) (by linarith)
    (fun v hv => ((hFmem v).1 hv).2)
  have hr0 : 0 < r := by linarith
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √32 = 4 * √2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h18 : √18 = 3 * √2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [vol_ball 0 hr0.le, div_le_iff₀ (by positivity), h32, h18]
  rw [h32] at h2
  have b1 : C * (r + 1) ^ 2 ≤ C * (4 * r ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hC
  have b2 : (r + 1 + 2) ^ 3 * (π * 4 / 3) ≤ (r ^ 3 + 63 * r ^ 2) * (π * 4 / 3) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (r - 1)]) hk.le
  have hN' : (F.card : ℝ) ≤ (C * (4 * r ^ 2) + (r ^ 3 + 63 * r ^ 2) * (π * 4 / 3)) / (4 * √2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have e : (π / (3 * √2) + (π / (3 * √2) * 63 + C * 4 / (4 * √2)) / r) * (r ^ 3 * (π * 4 / 3)) =
      (C * (4 * r ^ 2) + (r ^ 3 + 63 * r ^ 2) * (π * 4 / 3)) / (4 * √2) * (π * 4 / 3) := by
    field_simp
    ring
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_right hN' hk.le)

/-- A point of a packing where the inequality of `lmfun` fails gives a packing in the annulus
with `scriptL > 12` (the second part of `RDWKARC`). -/
theorem annulus_of {V : Set Space} (hP : Packing V) {u : Space} (hu : u ∈ V)
    (h : 12 < ∑ᶠ v ∈ {v | v ∈ V ∧ u ≠ v ∧ dist u v ≤ 2 * h0}, lmfun (dist u v / 2)) :
    ∃ W : Set Space, Packing W ∧ W ⊆ ballAnnulus ∧ 12 < scriptL W := by
  have hd : ∀ v : Space, dist u (v + u) = ‖v‖ := by
    intro v; rw [dist_eq_norm, show u - (v + u) = -v by abel, norm_neg]
  refine ⟨{v | v + u ∈ V} ∩ ballAnnulus, ?_, inter_subset_right, ?_⟩
  · intro a ha b hb hab
    have := hP (a + u) ha.1 (b + u) hb.1 (by simpa using hab)
    simpa using this
  · have e : scriptL ({v | v + u ∈ V} ∩ ballAnnulus) =
        ∑ᶠ v ∈ {v | v ∈ V ∧ u ≠ v ∧ dist u v ≤ 2 * h0}, lmfun (dist u v / 2) := by
      rw [scriptL]
      refine finsum_mem_eq_of_bijOn (fun v => v + u) ⟨?_, ?_, ?_⟩ ?_
      · rintro v ⟨hv, hva⟩
        simp only [ballAnnulus, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
          at hva
        refine ⟨hv, ?_, ?_⟩
        · intro huv
          have : v = 0 := by simpa using huv.symm
          rw [this, norm_zero] at hva
          linarith [hva.2]
        · rw [hd, h0]; exact hva.1
      · intro a _ b _ hab
        exact add_right_cancel hab
      · rintro y ⟨hy, huy, hdy⟩
        refine ⟨y - u, ⟨by simpa using hy, ?_⟩, by simp⟩
        simp only [ballAnnulus, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
        rw [← dist_eq_norm, dist_comm]
        exact ⟨by rw [h0] at hdy; exact hdy, hP u hu y hy huy⟩
      · intro v _
        simp only [hd]
    rw [e]; exact h

/-- The conclusion of `UPFZBZM`, with the cell cluster inequality (`OXLZLEZ`) and `TSKAJXY`:
a saturated packing with the inequality of `lmfun` has a negligible FCC-compatible function.
Reduced in `Upfzbzm.lean` (`marchal_of`) to seven statements, proved in later files. -/
def MarchalConclusion : Prop :=
  ∀ V : Set Space, Packing V → Saturated V → LmfunInequality V →
    ∃ G : Space → ℝ, NegligibleFun0 G V ∧ FccCompatible G V

/-- `Oxlzlez.PACKING_CHAPTER_MAIN_CONCLUSION`, from `MarchalConclusion` (`RDWKARC`). -/
theorem packing_chapter_of
    (h : Flyspeck.P_pack_nonlinear_non_ox3q1h → Flyspeck.P_ox3q1h → MarchalConclusion) :
    PackingChapterMainConclusion := by
  intro hk h1 h2
  by_contra hcon
  apply hk
  intro V hP hS
  have hL : LmfunInequality V := by
    intro u hu
    by_contra hlt
    exact hcon (annulus_of hP hu (not_le.1 hlt))
  obtain ⟨G, hN, hA⟩ := h h1 h2 V hP hS hL
  exact jgxzygw hP hS hA hN

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and `MarchalConclusion` (proved in later files). -/
theorem kepler_conjecture_of_marchal (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification)
    (hm : Flyspeck.P_pack_nonlinear_non_ox3q1h → Flyspeck.P_ox3q1h → MarchalConclusion) :
    KeplerConjecture :=
  kepler_conjecture_of_packing h hclass (packing_chapter_of hm)

end Kepler.Sample
