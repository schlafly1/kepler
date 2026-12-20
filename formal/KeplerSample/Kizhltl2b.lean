/-
The first half of the main statement, stage 17: a cell is a cone near each of its vertices
(towards `KIZHLTL2` of `packing/KIZHLTL.hl`).

* `ConicAt u K`: the set `K` is a union of open rays from `u`; the cones `rcone_ge`,
  `rcone_gt` and `aff_ge` are of this kind;
* `mem_of_far_hull`: a point of the convex hull of a finite set that is at least as far from a
  point `c` as the points of the set, is in the set;
* `radial_hull`: the convex hull of a finite set on a sphere is radial at each of its points;
* `mcell_radial`: a cell that is not null is radial at each of its first `i` points;
* `sol_cell`: the solid angle of a cell at a point of the packing in the cell is given by the
  volume in every small ball.
The proofs are not Flyspeck's.
-/
import KeplerSample.Kizhltl2a
import KeplerSample.SolidAngle

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-! ### Conic sets -/

/-- The set `K` is a union of open rays from `u`. -/
def ConicAt (u : Space) (K : Set Space) : Prop :=
  ∀ w : Space, ∀ t : ℝ, 0 < t → u + w ∈ K → u + t • w ∈ K

theorem ConicAt.inter {u : Space} {K L : Set Space} (h1 : ConicAt u K) (h2 : ConicAt u L) :
    ConicAt u (K ∩ L) := fun w t ht h => ⟨h1 w t ht h.1, h2 w t ht h.2⟩

theorem ConicAt.compl {u : Space} {K : Set Space} (h : ConicAt u K) : ConicAt u Kᶜ := by
  intro w t ht hw hc
  apply hw
  have := h (t • w) t⁻¹ (inv_pos.2 ht) hc
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

theorem radial_inter_conic {ε : ℝ} {u : Space} {C K : Set Space} (h : radial ε u C)
    (hK : ConicAt u K) : radial ε u (C ∩ K) :=
  ⟨fun _ hx => h.1 hx.1, fun w hw t ht htw => ⟨h.2 w hw.1 t ht htw, hK w t ht hw.2⟩⟩

theorem radial_ball (u : Space) (ε : ℝ) : radial ε u (ball u ε) :=
  ⟨Subset.rfl, fun w _ t ht htw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact htw⟩

theorem conic_rconeGe (v w : Space) (h : ℝ) : ConicAt v (rconeGe v w h) := by
  intro y t ht hy
  have hy' : inner ℝ (v + y - v) (w - v) ≥ dist (v + y) v * dist w v * h := hy
  show inner ℝ (v + t • y - v) (w - v) ≥ dist (v + t • y) v * dist w v * h
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left] at hy'
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg ht.le]
  have := mul_le_mul_of_nonneg_left hy' ht.le
  linarith

theorem conic_rconeGt (v w : Space) (h : ℝ) : ConicAt v (rconeGt v w h) := by
  intro y t ht hy
  have hy' : inner ℝ (v + y - v) (w - v) > dist (v + y) v * dist w v * h := hy
  show inner ℝ (v + t • y - v) (w - v) > dist (v + t • y) v * dist w v * h
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left] at hy'
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg ht.le]
  have := mul_lt_mul_of_pos_left hy' ht
  linarith

theorem conic_affGe {s t : Set Space} (hfin : (s ∪ t).Finite) {a : Space} (ha : a ∈ s)
    (hat : a ∉ t) : ConicAt a (affGe s t) := by
  classical
  rintro w τ hτ ⟨f, hx, hf, hf1⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hx hf1
  have haF : a ∈ hfin.toFinset := hfin.mem_toFinset.2 (Or.inl ha)
  refine ⟨fun z => τ * f z + (if z = a then 1 - τ else 0), ?_, ?_, ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [add_smul, mul_smul, ite_smul, zero_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← hx, Finset.sum_ite_eq' _ a, if_pos haF]
    module
  · intro z hz
    have hza : z ≠ a := fun h => hat (h ▸ hz)
    show 0 ≤ τ * f z + (if z = a then 1 - τ else 0)
    rw [if_neg hza, add_zero]
    exact mul_nonneg hτ.le (hf z hz)
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib, ← Finset.mul_sum, hf1,
      Finset.sum_ite_eq' _ a, if_pos haF]
    ring

/-! ### Convex hulls -/

/-- A point of the convex hull of a finite set that is at least as far from `c` as the points
of the set, is in the set. -/
theorem mem_of_far_hull {S : Set Space} (hfin : S.Finite) {c w : Space}
    (h : ∀ p ∈ S, dist p c ≤ dist w c) (hw : w ∈ convexHull ℝ S) : w ∈ S := by
  by_contra hwS
  have hne : S.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, convexHull_empty] at hw
    exact hw
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image S (fun p => inner ℝ (w - c) p) hfin hne
  have h1 := inner_le_of_mem_convexHull (v := w - c) (fun y hy => hmax y hy) hw
  have hqw : q ≠ w := fun e => hwS (e ▸ hq)
  have hpos : 0 < ‖q - w‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hqw)) 2
  have h2 := h q hq
  rw [dist_eq_norm, dist_eq_norm] at h2
  have h3 : ‖q - c‖ ^ 2 ≤ ‖w - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have e : ‖q - w‖ ^ 2 = ‖q - c‖ ^ 2 - 2 * inner ℝ (q - c) (w - c) + ‖w - c‖ ^ 2 := by
    rw [show q - w = (q - c) - (w - c) by abel, norm_sub_sq_real]
  have e2 : inner ℝ (w - c) w - inner ℝ (w - c) q =
      ‖w - c‖ ^ 2 - inner ℝ (w - c) (q - c) := by
    rw [← inner_sub_right, show w - q = (w - c) - (q - c) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
  have hcm := real_inner_comm (w - c) (q - c)
  have h1' : inner ℝ (w - c) w ≤ inner ℝ (w - c) q := h1
  linarith

theorem radial_cone {u : Space} {T : Set Space} {ε : ℝ} (hT : ∀ p ∈ T, ε ≤ dist p u) :
    radial ε u (convexJoin ℝ {u} T ∩ ball u ε) := by
  refine ⟨inter_subset_right, fun w hw t ht htw => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha, p, hp, hseg⟩ := mem_convexJoin.1 hw.1
    rw [mem_singleton_iff.1 ha, segment_eq_image'] at hseg
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hseg
    have hw' : w = s • (p - u) := by
      have : u + s • (p - u) = u + w := hs
      exact (add_left_cancel this).symm
    refine mem_convexJoin.2 ⟨u, rfl, p, hp, ?_⟩
    rw [segment_eq_image']
    have hts : t * s ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h1 := hT p hp
      rw [dist_eq_norm] at h1
      rw [hw', norm_smul, Real.norm_of_nonneg hs0] at htw
      have := mul_le_mul_of_nonneg_right hcon.le (norm_nonneg (p - u))
      linarith
    refine ⟨t * s, ⟨mul_nonneg ht.le hs0, hts⟩, ?_⟩
    show u + (t * s) • (p - u) = u + t • w
    rw [hw', smul_smul]
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact htw

/-- The convex hull of a finite set is radial at a point of the set that is at least as far
from a point `c` as the others. -/
theorem radial_hull {S : Set Space} (hfin : S.Finite) {u c : Space} (hu : u ∈ S)
    (hc : ∀ p ∈ S, dist p c ≤ dist u c) (hvol : volume (convexHull ℝ S) ≠ 0) :
    ∃ ε > 0, radial ε u (convexHull ℝ S ∩ ball u ε) := by
  have hS' : (S \ {u}).Nonempty := by
    by_contra h0
    apply hvol
    have : S = {u} := by
      ext x
      constructor
      · intro hx
        by_contra hxu
        exact h0 ⟨x, hx, hxu⟩
      · intro hx
        rw [mem_singleton_iff.1 hx]
        exact hu
    rw [this, convexHull_singleton]
    exact measure_singleton u
  have hins : insert u (S \ {u}) = S := by
    ext x
    by_cases hx : x = u <;> simp [hx, hu]
  have hnot : u ∉ convexHull ℝ (S \ {u}) := fun h =>
    (mem_of_far_hull (hfin.subset diff_subset) (fun p hp => hc p hp.1) h).2 rfl
  have hcl : IsClosed (convexHull ℝ (S \ {u})) :=
    (hfin.subset diff_subset).isClosed_convexHull ℝ
  have hpos : 0 < infDist u (convexHull ℝ (S \ {u})) :=
    (infDist_pos_iff_notMem_closure (hS'.mono (subset_convexHull ℝ _))).1
      (by rwa [hcl.closure_eq])
  have e : convexHull ℝ S = convexJoin ℝ {u} (convexHull ℝ (S \ {u})) := by
    rw [← convexHull_insert hS', hins]
  refine ⟨_, hpos, ?_⟩
  rw [e]
  exact radial_cone fun p hp => by rw [dist_comm]; exact infDist_le_dist_of_mem hp

/-! ### The cells -/

theorem mxi_far {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h3 : √2 ≤ hl [u0, u1, u2, u3]) :
    √2 ≤ dist (mxi V [u0, u1, u2, u3]) u0 := by
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  obtain ⟨-, -, m2, -, -, -, -, -, -, -⟩ := tower hb
  by_cases h : hl [u0, u1, u2] < √2
  · exact (mxi_mem hP hb h h3).2.ge
  · have e : mxi V [u0, u1, u2, u3] = om2 V u0 u1 u2 := by
      rw [mxi_explicit, if_pos (not_lt.1 h)]
    rw [e]
    refine (not_lt.1 h).trans ?_
    exact hl_le_dist (V := V) (l := [u0, u1, u2]) (fun v hv => hV v (by
      have : v ∈ [u0, u1, u2] := hv
      simp at this ⊢
      tauto)) m2 (u0 := u0) (by simp)

theorem ball_sub_rconeGe {u0 u1 : Space} {a : ℝ} (ha0 : 0 ≤ a) :
    ball u0 (dist u0 u1 * (1 - a) / (1 + a)) ⊆ rconeGe u1 u0 a := by
  intro x hx
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by linarith)] at hx
  show inner ℝ (x - u1) (u0 - u1) ≥ dist x u1 * dist u0 u1 * a
  rw [dist_eq_norm, dist_eq_norm]
  rw [dist_eq_norm] at hx
  have e : x - u1 = (u0 - u1) + (x - u0) := by abel
  have h1 : ‖x - u1‖ ≤ ‖u0 - u1‖ + ‖x - u0‖ := by rw [e]; exact norm_add_le _ _
  have h2 : inner ℝ (x - u1) (u0 - u1) = ‖u0 - u1‖ ^ 2 + inner ℝ (x - u0) (u0 - u1) := by
    rw [e, inner_add_left, real_inner_self_eq_norm_sq]
  have h3 : -(‖x - u0‖ * ‖u0 - u1‖) ≤ inner ℝ (x - u0) (u0 - u1) := by
    have := abs_real_inner_le_norm (x - u0) (u0 - u1)
    exact (abs_le.1 this).1
  have hd := norm_nonneg (u0 - u1)
  have hy := norm_nonneg (x - u0)
  have h4 : ‖x - u1‖ * ‖u0 - u1‖ * a ≤ (‖u0 - u1‖ + ‖x - u0‖) * ‖u0 - u1‖ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd) ha0
  have h5 : 0 ≤ ‖u0 - u1‖ * (‖u0 - u1‖ * (1 - a) - ‖x - u0‖ * (1 + a)) :=
    mul_nonneg hd (by linarith)
  nlinarith

/-- The cell `mcell2` is radial at its first point. -/
theorem mcell2_radial_head {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (hne : (mcell2 V [u0, u1, u2, u3]).Nonempty) :
    ∃ ε > 0, radial ε u0 (mcell2 V [u0, u1, u2, u3] ∩ ball u0 ε) := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hc : hl [u0, u1] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc
    obtain ⟨x, hx⟩ := hne
    rw [mcell2_explicit, if_neg hc] at hx
    exact hx
  have hne01 := barV_ne hP hb
  have hd : 0 < dist u0 u1 := dist_pos.2 hne01
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = hl [u0, u1] / √2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha, hl_pair]; positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one h2pos]; exact hc.1
  have hε : 0 < dist u0 u1 * (1 - a) / (1 + a) :=
    div_pos (mul_pos hd (by linarith)) (by linarith)
  have hm := mxi_far hP hb hc.2
  have hw3tw : om3 V u0 u1 u2 u3 ∈ convexHull ℝ {om2 V u0 u1 u2, om3 V u0 u1 u2 u3} :=
    subset_convexHull ℝ _ (by simp)
  have h3 := equidist_tw2 hb hw3tw (w := u1) (by simp)
  have hnot : u0 ∉ ({mxi V [u0, u1, u2, u3], om3 V u0 u1 u2 u3} : Set Space) := by
    rintro (h | h)
    · rw [← h, dist_self] at hm
      linarith
    · rw [← h, dist_self] at h3
      exact hne01 (dist_eq_zero.1 h3)
  have hK3 : ConicAt u0 (affGe {u0, u1} {mxi V [u0, u1, u2, u3], om3 V u0 u1 u2 u3}) :=
    conic_affGe (Set.toFinite _) (by simp) hnot
  refine ⟨_, hε, ?_⟩
  have e : mcell2 V [u0, u1, u2, u3] ∩ ball u0 (dist u0 u1 * (1 - a) / (1 + a)) =
      ball u0 (dist u0 u1 * (1 - a) / (1 + a)) ∩ (rconeGe u0 u1 a ∩
        affGe {u0, u1} {mxi V [u0, u1, u2, u3], om3 V u0 u1 u2 u3}) := by
    rw [mcell2_explicit, if_pos hc, ← ha]
    ext x
    constructor
    · rintro ⟨⟨⟨k1, -⟩, k3⟩, hx⟩
      exact ⟨hx, k1, k3⟩
    · rintro ⟨hx, k1, k3⟩
      exact ⟨⟨⟨k1, ball_sub_rconeGe ha0 hx⟩, k3⟩, hx⟩
  rw [e]
  exact radial_inter_conic (radial_ball _ _) ((conic_rconeGe _ _ _).inter hK3)

set_option maxHeartbeats 1600000 in
/-- A cell that is not null is radial at each of its first `i` points. -/
theorem mcell_radial {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 4) (hn : ¬ NullSet (mcell i V ul)) {u : Space}
    (hu : u ∈ ul.take i) : ∃ ε > 0, radial ε u (mcell i V ul ∩ ball u ε) := by
  have hne : (mcell i V ul).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  have hm1 : ∀ l : List Space, mcell 1 V l = mcell1 V l := fun l => by simp [mcell]
  have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  interval_cases i
  · -- `mcell1`
    have hu0 : u = u0 := by simpa using hu
    subst hu0
    have ht1 : truncateSimplex 1 [u, u1, u2, u3] = [u, u1] := by
      rw [truncateSimplex_eq_take (by simp)]; rfl
    have e1 : mcell1 V [u, u1, u2, u3] = if √2 ≤ hl [u, u1, u2, u3] then
        (rogers V [u, u1, u2, u3] ∩ closedBall u √2) \ rconeGt u u1 (hl [u, u1] / √2)
        else ∅ := by
      unfold mcell1
      rw [ht1]
      rfl
    rw [hm1, e1] at hne ⊢
    have hc : √2 ≤ hl [u, u1, u2, u3] := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [if_neg hc] at hx
      exact hx
    rw [if_pos hc]
    obtain ⟨-, -, -, -, -, t1, -, -, -, -⟩ := tower hb
    have hT : ∀ p ∈ convexHull ℝ
        ({om1 V u u1, om2 V u u1 u2, om3 V u u1 u2 u3} : Set Space), (1 : ℝ) ≤ dist p u := by
      intro p hp
      have hp1 : p ∈ tw1 V u u1 u2 u3 := by
        refine convexHull_min ?_ (convex_convexHull ℝ _) hp
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (mem_insert _ _)
        · exact subset_convexHull ℝ _ (mem_insert_of_mem _
            (subset_convexHull ℝ _ (mem_insert _ _)))
        · exact subset_convexHull ℝ _ (mem_insert_of_mem _
            (subset_convexHull ℝ _ (mem_insert_of_mem _ rfl)))
      have q := equidist_of_mem_voronoiList (V := V) (vl := [u, u1])
        (fun v hv => hV v (by
          have : v ∈ [u, u1] := hv
          simp at this ⊢
          tauto)) (t1 hp1) (u0 := u) (by simp) u1 (by simp)
      have h2 := hP u (hV u (by simp)) u1 (hV u1 (by simp)) (barV_ne hP hb)
      have := dist_triangle u p u1
      rw [dist_comm u p] at this
      linarith
    have hr := radial_inter_conic (radial_cone hT) (conic_rconeGt u u1 (hl [u, u1] / √2)).compl
    have h12 : (1 : ℝ) ≤ √2 := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
      rwa [Real.sqrt_one] at this
    have e : ((rogers V [u, u1, u2, u3] ∩ closedBall u √2) \
        rconeGt u u1 (hl [u, u1] / √2)) ∩ ball u 1 =
        (convexJoin ℝ {u} (convexHull ℝ
          ({om1 V u u1, om2 V u u1 u2, om3 V u u1 u2 u3} : Set Space)) ∩ ball u 1) ∩
          (rconeGt u u1 (hl [u, u1] / √2))ᶜ := by
      rw [rogers_explicit, convexHull_insert ⟨om1 V u u1, by simp⟩]
      ext x
      constructor
      · rintro ⟨⟨⟨k1, -⟩, k3⟩, hx⟩
        exact ⟨⟨k1, hx⟩, k3⟩
      · rintro ⟨⟨k1, hx⟩, k3⟩
        exact ⟨⟨⟨k1, ball_subset_closedBall (ball_subset_ball h12 hx)⟩, k3⟩, hx⟩
    exact ⟨1, one_pos, by rw [e]; exact hr⟩
  · -- `mcell2`
    rw [hm2] at hne ⊢
    have hu' : u = u0 ∨ u = u1 := by simpa using hu
    rcases hu' with rfl | rfl
    · exact mcell2_radial_head hP hb hne
    · have hh : hl [u0, u] < √2 := by
        by_contra hc
        obtain ⟨x, hx⟩ := hne
        rw [mcell2_explicit, if_neg (fun h => hc h.1)] at hx
        exact hx
      have hbsw : BarV V 3 [u, u0, u2, u3] :=
        barV_rearr hP hb (i := 2) (by norm_num) (show hl [u0, u] < √2 from hh)
          (show [u, u0].Perm [u0, u] from List.Perm.swap u0 u []) rfl
      have e := mcell2_swap hP hb
      rw [← e] at hne ⊢
      exact mcell2_radial_head hP hbsw hne
  · -- `mcell3`
    rw [hm3, mcell3_explicit] at hn hne ⊢
    have hc : hl [u0, u1, u2] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3] := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [if_neg hc] at hx
      exact hx
    rw [if_pos hc] at hn ⊢
    obtain ⟨d0, d1, d2, -, -⟩ := mxi_facts hP hb hc.1 hc.2
    have hu' : u ∈ [u0, u1, u2] := hu
    refine radial_hull ((List.finite_toSet _).union (finite_singleton _))
      (c := mxi V [u0, u1, u2, u3]) (Or.inl hu') ?_ hn
    have hd : ∀ v ∈ [u0, u1, u2], dist v (mxi V [u0, u1, u2, u3]) = √2 := by
      intro v hv
      rw [dist_comm]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact d0
      · exact d1
      · exact d2
    rintro p (hp | hp)
    · rw [hd p hp, hd u hu']
    · rw [mem_singleton_iff.1 hp, dist_self, hd u hu']
      exact Real.sqrt_nonneg _
  · -- `mcell4`
    rw [mcell_ge_four le_rfl V _] at hn hne ⊢
    unfold mcell4 at hn hne ⊢
    have hh : hl [u0, u1, u2, u3] < √2 := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [if_neg hc] at hx
      exact hx
    rw [if_pos hh] at hn ⊢
    obtain ⟨c, R, hcc, -, -⟩ := hb.isCC hh
    have hu' : u ∈ [u0, u1, u2, u3] := hu
    refine radial_hull (List.finite_toSet _) (c := c) hu' ?_ hn
    intro p hp
    rw [dist_comm p c, dist_comm u c, hcc.2 p hp, hcc.2 u hu']

/-- The solid angle of a cell at a point of the packing in the cell. -/
theorem sol_cell {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (hn : ¬ NullSet X) {u : Space} (hu : u ∈ V) (huX : u ∈ X) :
    ∃ ε > 0, ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → sol u X = 3 * holVol (X ∩ ball u ε') / ε' ^ 3 := by
  obtain ⟨k, ul, rfl, hb⟩ := hX
  have red : mcell k V ul = mcell (min k 4) V ul := by
    rcases le_total k 4 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mcell_ge_four h V ul, mcell_ge_four le_rfl V ul]
  rw [red] at hn huX ⊢
  obtain ⟨h1, hut⟩ := mem_V_mcell hP hb (min_le_right _ _) hu huX
  obtain ⟨ε, hε, hrad⟩ := mcell_radial hP hb h1 (min_le_right _ _) hn hut
  refine ⟨ε, hε, fun ε' hε' hle => ?_⟩
  refine sol_spec hε' ⟨(nullMeasurableSet_mcell _ V ul).inter
    measurableSet_ball.nullMeasurableSet, ?_⟩ (radial_mono hle hrad)
  exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

end Kepler.Sample
