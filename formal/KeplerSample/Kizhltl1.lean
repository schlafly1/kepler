/-
The first half of the main statement, stage 16: `KIZHLTL1` (`packing/KIZHLTL.hl`).

* `nullMeasurableSet_mcell`: the cells are null measurable;
* `mcell_aedisjoint`: two different cells meet in a null set (from `AJRIPQN`);
* `cells_vol_le`: the sum of the volumes of the cells in the ball of radius `r` is at most the
  volume of the ball;
* `voronoi_vol_ge`: the sum of the volumes of the Voronoi cells of the points of the packing in
  the ball of radius `r` is at least the volume of the ball of radius `r - 2`;
* `KIZHLTL1`: `KIZHLTL1_concl`, with the constant `- 8 π`;
* `kepler_conjecture_of_five`: the Kepler conjecture from the statements that are left.
The proofs are not Flyspeck's.
-/
import KeplerSample.Ajripqn
import KeplerSample.CellFinite

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-! ### The cells are null measurable -/

theorem nullMeasurableSet_rogers (V : Set Space) (ul : List Space) :
    NullMeasurableSet (rogers V ul) volume :=
  Convex.nullMeasurableSet (μ := volume) (convex_convexHull ℝ _)

theorem measurableSet_rconeGt (v w : Space) (h : ℝ) : MeasurableSet (rconeGt v w h) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem measurableSet_rconeGe (v w : Space) (h : ℝ) : MeasurableSet (rconeGe v w h) :=
  (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem nullMeasurableSet_mcell (i : ℕ) (V : Set Space) (ul : List Space) :
    NullMeasurableSet (mcell i V ul) volume := by
  have h0 : NullMeasurableSet (mcell0 V ul) volume :=
    (nullMeasurableSet_rogers V ul).diff measurableSet_ball.nullMeasurableSet
  have h1 : NullMeasurableSet (mcell1 V ul) volume := by
    unfold mcell1
    split_ifs
    · exact ((nullMeasurableSet_rogers V ul).inter
        measurableSet_closedBall.nullMeasurableSet).diff
          (measurableSet_rconeGt _ _ _).nullMeasurableSet
    · exact MeasurableSet.empty.nullMeasurableSet
  have h2 : NullMeasurableSet (mcell2 V ul) volume := by
    unfold mcell2
    split_ifs
    · exact (((measurableSet_rconeGe _ _ _).inter
        (measurableSet_rconeGe _ _ _)).nullMeasurableSet).inter
          (Convex.nullMeasurableSet (μ := volume) (convex_affGe (Set.toFinite _)))
    · exact MeasurableSet.empty.nullMeasurableSet
  have h3 : NullMeasurableSet (mcell3 V ul) volume := by
    unfold mcell3
    split_ifs
    · exact Convex.nullMeasurableSet (μ := volume) (convex_convexHull ℝ _)
    · exact MeasurableSet.empty.nullMeasurableSet
  have h4 : NullMeasurableSet (mcell4 V ul) volume := by
    unfold mcell4
    split_ifs
    · exact Convex.nullMeasurableSet (μ := volume) (convex_convexHull ℝ _)
    · exact MeasurableSet.empty.nullMeasurableSet
  unfold mcell
  split_ifs <;> assumption

/-- Two different cells meet in a null set. -/
theorem mcell_aedisjoint {V : Set Space} (hP : Packing V) {X Y : Set Space}
    (hX : X ∈ mcellSet V) (hY : Y ∈ mcellSet V) (hne : X ≠ Y) : volume (X ∩ Y) = 0 := by
  obtain ⟨i, ul, rfl, hu⟩ := hX
  obtain ⟨j, vl, rfl, hv⟩ := hY
  have red : ∀ (k : ℕ) (l : List Space), mcell k V l = mcell (min k 4) V l := by
    intro k l
    rcases le_total k 4 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mcell_ge_four h V l, mcell_ge_four le_rfl V l]
  by_contra hcon
  apply hne
  rw [red i ul, red j vl] at hcon ⊢
  exact (AJRIPQN hP hu hv (min_le_right _ _) (min_le_right _ _) hcon).2 ▸ rfl

/-! ### The cells in a ball -/

theorem cells_vol_le {V : Set Space} (hP : Packing V) (hS : Saturated V) {r : ℝ}
    (hr : 0 ≤ r) : ∑ᶠ X ∈ cellsIn V r, vol X ≤ r ^ 3 * (π * 4 / 3) := by
  have hfin : (cellsIn V r).Finite := finiteMcellSet V r hP hS
  have hmem : ∀ X ∈ hfin.toFinset, X ⊆ ball 0 r ∧ X ∈ mcellSet V := fun X hX =>
    hfin.mem_toFinset.1 hX
  have htop : ∀ X ∈ hfin.toFinset, volume X ≠ ⊤ := fun X hX =>
    ((measure_mono (hmem X hX).1).trans_lt measure_ball_lt_top).ne
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  unfold vol
  rw [← ENNReal.toReal_sum htop]
  have hU : volume (⋃ X ∈ hfin.toFinset, (X : Set Space)) = ∑ X ∈ hfin.toFinset, volume X := by
    refine measure_biUnion_finset₀ (f := fun X : Set Space => X) ?_ ?_
    · intro X hX Y hY hne
      exact mcell_aedisjoint hP (hmem X hX).2 (hmem Y hY).2 hne
    · intro X hX
      obtain ⟨i, ul, rfl, -⟩ := (hmem X hX).2
      exact nullMeasurableSet_mcell i V ul
  rw [← hU, ← vol_ball 0 hr]
  unfold vol
  refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono ?_)
  intro x hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨X, hX, hxX⟩ := hx
  exact (hmem X hX).1 hxX

/-! ### The Voronoi cells of the points in a ball -/

theorem bis_plane_null {u w : Space} (hne : u ≠ w) : volume {x : Space | bis u w x = 0} = 0 := by
  refine measure_mono_null ?_ (plane_null (n := w - u) (sub_ne_zero.2 hne.symm)
    (-(‖u‖ ^ 2 - ‖w‖ ^ 2) / 2))
  intro x hx
  have hx' : 2 * inner ℝ (w - u) x + (‖u‖ ^ 2 - ‖w‖ ^ 2) = 0 := hx
  show inner ℝ (w - u) x = -(‖u‖ ^ 2 - ‖w‖ ^ 2) / 2
  linarith

theorem voronoi_vol_ge {V : Set Space} (hP : Packing V) (hS : Saturated V) {r : ℝ}
    (hr : 2 ≤ r) :
    (r - 2) ^ 3 * (π * 4 / 3) ≤ ∑ᶠ u ∈ V ∩ ball 0 r, vol (voronoiOpen V u) := by
  have hfin : (V ∩ ball 0 r).Finite := KIUMVTC 0 r hP
  have htop : ∀ u ∈ hfin.toFinset, volume (voronoiOpen V u) ≠ ⊤ := fun u _ =>
    ((measure_mono (voronoiOpen_subset_ball hS u)).trans_lt measure_ball_lt_top).ne
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  unfold vol
  rw [← ENNReal.toReal_sum htop, ← vol_ball 0 (sub_nonneg.2 hr)]
  unfold vol
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 htop) ?_
  obtain ⟨B, hB⟩ : ∃ B : Set Space, B = ⋃ u ∈ V ∩ ball 0 r, ⋃ w ∈ V ∩ ball 0 r,
      {x : Space | u ≠ w ∧ bis u w x = 0} := ⟨_, rfl⟩
  have hBnull : volume B = 0 := by
    rw [hB]
    refine (measure_biUnion_null_iff hfin.countable).2 fun u _ =>
      (measure_biUnion_null_iff hfin.countable).2 fun w _ => ?_
    by_cases huw : u = w
    · have : {x : Space | u ≠ w ∧ bis u w x = 0} = ∅ := by
        ext x; simp [huw]
      rw [this]; exact measure_empty
    · exact measure_mono_null (fun x hx => hx.2) (bis_plane_null huw)
  have hcover : ball (0 : Space) (r - 2) ⊆ B ∪ ⋃ u ∈ hfin.toFinset, voronoiOpen V u := by
    intro x hx
    rw [mem_ball] at hx
    obtain ⟨y, hyV, hy⟩ := hS x
    have hN : (V ∩ ball x 3).Finite := KIUMVTC x 3 hP
    obtain ⟨u, hu, hmin⟩ := Set.exists_min_image _ (fun v => dist x v) hN
      ⟨y, hyV, by rw [mem_ball, dist_comm]; linarith⟩
    have hu2 : dist x u < 2 :=
      (hmin y ⟨hyV, by rw [mem_ball, dist_comm]; linarith⟩).trans_lt hy
    have inT : ∀ w ∈ V, dist x w < 2 → w ∈ V ∩ ball 0 r := fun w hw hd =>
      ⟨hw, by rw [mem_ball]; linarith [dist_triangle w x 0, dist_comm w x]⟩
    by_cases hvo : x ∈ voronoiOpen V u
    · right
      simp only [mem_iUnion, exists_prop]
      exact ⟨u, hfin.mem_toFinset.2 (inT u hu.1 hu2), hvo⟩
    · left
      unfold voronoiOpen at hvo
      simp only [mem_setOf_eq, not_forall, not_lt] at hvo
      obtain ⟨w, hw, hwu, hle⟩ := hvo
      have hw2 : dist x w < 2 := hle.trans_lt hu2
      have hge := hmin w ⟨hw, by rw [mem_ball, dist_comm]; linarith⟩
      have heq : dist x u = dist x w := le_antisymm hge hle
      rw [hB]
      simp only [mem_iUnion, exists_prop]
      exact ⟨u, inT u hu.1 hu2, w, inT w hw hw2, Ne.symm hwu, (bis_eq_zero_iff u w x).2 heq⟩
  calc volume (ball (0 : Space) (r - 2))
      ≤ volume (B ∪ ⋃ u ∈ hfin.toFinset, voronoiOpen V u) := measure_mono hcover
    _ ≤ volume B + volume (⋃ u ∈ hfin.toFinset, voronoiOpen V u) := measure_union_le _ _
    _ ≤ 0 + ∑ u ∈ hfin.toFinset, volume (voronoiOpen V u) := by
        rw [hBnull]; exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ = _ := zero_add _

/-- `KIZHLTL1`: the volumes of the cells in a ball against the volumes of the Voronoi cells. -/
theorem KIZHLTL1 : KIZHLTL1_concl := by
  intro V
  refine ⟨-(8 * π), fun r hS hP hr => ?_⟩
  have hc := cells_vol_le hP hS (r := r) (by linarith)
  have hpi := Real.pi_pos
  rcases le_or_gt 2 r with h2 | h2
  · have hv := voronoi_vol_ge hP hS h2
    have : r ^ 3 * (π * 4 / 3) - (r - 2) ^ 3 * (π * 4 / 3) ≤ 8 * π * r ^ 2 := by
      have e : 8 * π * r ^ 2 - (r ^ 3 * (π * 4 / 3) - (r - 2) ^ 3 * (π * 4 / 3)) =
          π * (16 * r - 32 / 3) := by ring
      have : 0 ≤ π * (16 * r - 32 / 3) := mul_nonneg hpi.le (by linarith)
      linarith
    linarith
  · have hv : 0 ≤ ∑ᶠ u ∈ V ∩ ball 0 r, vol (voronoiOpen V u) :=
      finsum_nonneg fun u => finsum_nonneg fun _ => ENNReal.toReal_nonneg
    have : r ^ 3 * (π * 4 / 3) ≤ 8 * π * r ^ 2 := by
      have e : 8 * π * r ^ 2 - r ^ 3 * (π * 4 / 3) = π * r ^ 2 * (8 - 4 / 3 * r) := by ring
      have : 0 ≤ π * r ^ 2 * (8 - 4 / 3 * r) :=
        mul_nonneg (mul_nonneg hpi.le (sq_nonneg r)) (by linarith)
      linarith
    linarith

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the five statements of the packing chapter that are proved in later files. -/
theorem kepler_conjecture_of_five (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (k2 : KIZHLTL2_concl) (k4 : KIZHLTL4_concl)
    (sg : SumGammaX_concl) (ox : OXLZLEZ_concl) (ts : TSKAJXY_concl) : KeplerConjecture :=
  kepler_conjecture_of_six h hclass KIZHLTL1 k2 k4 sg ox ts

end Kepler.Sample
