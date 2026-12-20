/-
The first half of the main statement, stage 27: the cells at an edge (for `OXLZLEZ`,
`packing/OXLZLEZ3.hl`).

* `cluster_reduce` (`CELL_CLUSTER_ESTIMATE_REDUCE`): the cell cluster inequality follows from
  the estimate for the cells at each critical edge.
* `dihX_sum_eq`: the angles of the cells at an edge `{u, v}` with `hl [u, v] < √2` add up to
  `2 π`.  (Flyspeck gets this from `GRUTOTI`.)  The proof is not Flyspeck's: the midpoint of
  the edge is nearer to `u` and `v` than to any other point of the packing (`mid_far`), so a
  Rogers simplex that contains it starts with `u, v` or `v, u` (`rogers_mid`); the Rogers
  simplices are closed and locally finite in number, so near the midpoint every point is in
  a cell with the edge `{u, v}` (`mid_cells`); and the part of such a cell in a small ball at
  the midpoint has the volume `2 / 3 * dihX * ε ^ 3` (`dihX_vol`).
-/
import KeplerSample.Tskajxy2

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `CELL_CLUSTER_ESTIMATE_REDUCE`. -/
theorem cluster_reduce {V : Set Space}
    (h : ∀ u0 u1 : Space, u0 ≠ u1 → Flyspeck.hminus ≤ hl [u0, u1] →
      hl [u0, u1] ≤ Flyspeck.hplus →
      0 ≤ ∑ᶠ X ∈ {X | ({u0, u1} : Set Space) ∈ edgeX V X ∧ X ∈ mcellSet V},
        (gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)) :
    CellClusterInequality V := by
  intro e
  unfold clusterGamma cellCluster
  by_cases hemp : {X | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} = ∅
  · rw [hemp, finsum_mem_empty]
  · obtain ⟨X, ⟨u, v, rfl, hedge, h1, h2⟩, -⟩ := Set.nonempty_iff_ne_empty.2 hemp
    have huv : u ≠ v := (mem_edgeX_iff.1 hedge).2.2
    have hset : {X | ({u, v} : Set Space) ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} =
        {X | ({u, v} : Set Space) ∈ edgeX V X ∧ X ∈ mcellSet V} := by
      ext Y
      constructor
      · rintro ⟨⟨u', v', he, hedge', -, -⟩, hY⟩
        exact ⟨by rw [he]; exact hedge', hY⟩
      · rintro ⟨hY, hYm⟩
        exact ⟨⟨u, v, rfl, hY, h1, h2⟩, hYm⟩
    rw [hset]
    exact h u v huv h1 h2

/-! ### The midpoint of an edge -/

theorem par_id (a b : Space) :
    ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 - ‖a - b‖ ^ 2 / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

theorem mid_dist_left (u v : Space) : dist (u + (1 / 2 : ℝ) • (v - u)) u = dist u v / 2 := by
  have e : u + (1 / 2 : ℝ) • (v - u) - u = (1 / 2 : ℝ) • (v - u) := by module
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    dist_comm u v, dist_eq_norm]
  ring

theorem mid_dist_right (u v : Space) : dist (u + (1 / 2 : ℝ) • (v - u)) v = dist u v / 2 := by
  have e : u + (1 / 2 : ℝ) • (v - u) - v = (1 / 2 : ℝ) • (u - v) := by module
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    dist_eq_norm]
  ring

/-- The other points of the packing are far from the midpoint. -/
theorem mid_far {V : Set Space} (hP : Packing V) {u v w : Space} (hu : u ∈ V) (hv : v ∈ V)
    (hw : w ∈ V) (hwu : w ≠ u) (hwv : w ≠ v) :
    4 - (dist u v / 2) ^ 2 ≤ dist (u + (1 / 2 : ℝ) • (v - u)) w ^ 2 := by
  have e : w - (u + (1 / 2 : ℝ) • (v - u)) = (1 / 2 : ℝ) • (w - u) + (1 / 2 : ℝ) • (w - v) := by
    module
  have e2 : (w - u) - (w - v) = v - u := by abel
  have h1 := hP w hw u hu hwu
  have h2 := hP w hw v hv hwv
  rw [dist_eq_norm] at h1 h2
  have e0 : dist (u + (1 / 2 : ℝ) • (v - u)) w = ‖w - (u + (1 / 2 : ℝ) • (v - u))‖ := by
    rw [dist_comm, dist_eq_norm]
  rw [e0, e, par_id, e2, dist_comm u v, dist_eq_norm]
  nlinarith [norm_nonneg (w - u), norm_nonneg (w - v)]

theorem mid_unique {V : Set Space} (hP : Packing V) {u v w : Space} (hu : u ∈ V) (hv : v ∈ V)
    (hlt : dist u v / 2 < √2) (hw : w ∈ V)
    (hle : dist (u + (1 / 2 : ℝ) • (v - u)) w ≤ dist u v / 2) : w = u ∨ w = v := by
  by_contra h
  push Not at h
  have h1 := mid_far hP hu hv hw h.1 h.2
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_nonneg 2
  have d0 : 0 ≤ dist u v / 2 := by positivity
  have h2 : (dist u v / 2) ^ 2 < 2 := by nlinarith
  have h3 : dist (u + (1 / 2 : ℝ) • (v - u)) w ^ 2 ≤ (dist u v / 2) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hle 2
  linarith

set_option maxHeartbeats 800000 in
/-- A Rogers simplex that contains the midpoint of `u` and `v` starts with these points. -/
theorem rogers_mid {V : Set Space} (hP : Packing V) {w0 a b c u v : Space}
    (hb : BarV V 3 [w0, a, b, c]) (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hlt : dist u v / 2 < √2) (hm : u + (1 / 2 : ℝ) • (v - u) ∈ rogers V [w0, a, b, c]) :
    (w0 = u ∧ a = v) ∨ (w0 = v ∧ a = u) := by
  have du := mid_dist_left u v
  have dv := mid_dist_right u v
  have hmu := fun w => mid_unique (w := w) hP hu hv hlt
  obtain ⟨m, hmd⟩ : ∃ m, m = u + (1 / 2 : ℝ) • (v - u) := ⟨_, rfl⟩
  rw [← hmd] at hm du dv hmu
  have hV : ∀ x ∈ [w0, a, b, c], x ∈ V := fun x hx => hb.subset hx
  have hw0 : w0 ∈ V := hV w0 (by simp)
  have ha : a ∈ V := hV a (by simp)
  have hvc : m ∈ voronoiClosed V w0 := rogers_subset_voronoiClosed hb hm
  have h0 : w0 = u ∨ w0 = v := hmu w0 hw0 (by have := hvc u hu; rw [du] at this; exact this)
  have dw0 : dist m w0 = dist u v / 2 := by
    rcases h0 with h | h <;> rw [h] <;> assumption
  obtain ⟨t, ht, hdt, htne⟩ : ∃ t ∈ V, dist m w0 = dist m t ∧ t ≠ w0 := by
    rcases h0 with h | h
    · exact ⟨v, hv, by rw [h, du, dv], by rw [h]; exact huv.symm⟩
    · exact ⟨u, hu, by rw [h, dv, du], by rw [h]; exact huv⟩
  have hane : w0 ≠ a := barV_ne hP hb
  obtain ⟨-, -, -, -, -, tw, rsub, -, -, -⟩ := tower hb
  have hm' := rsub hm
  obtain ⟨α, hαd⟩ : ∃ α, α = ‖t - w0‖ ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = ‖a - w0‖ ^ 2 / 2 := ⟨_, rfl⟩
  have hα : 0 < α := by
    rw [hαd]
    have : 0 < ‖t - w0‖ := norm_pos_iff.2 (sub_ne_zero.2 htne)
    positivity
  have hβ : 0 ≤ β := by rw [hβd]; positivity
  have A0 : inner ℝ (t - w0) w0 = (‖t‖ ^ 2 - ‖w0‖ ^ 2) / 2 - α := by
    rw [hαd, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have B0 : inner ℝ (a - w0) w0 = (‖a‖ ^ 2 - ‖w0‖ ^ 2) / 2 - β := by
    rw [hβd, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have key := inner_le_of_mem_convexHull (s := insert w0 (tw1 V w0 a b c))
    (v := β • (t - w0) - α • (a - w0))
    (c := β * ((‖t‖ ^ 2 - ‖w0‖ ^ 2) / 2) - α * ((‖a‖ ^ 2 - ‖w0‖ ^ 2) / 2)) (fun y hy => by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      rcases hy with hyw | hy
      · rw [hyw, A0, B0]
        apply le_of_eq
        ring
      · have hyv := tw hy
        have y1 : dist y w0 ≤ dist y t :=
          voronoiList_subset_closed (u := w0) (by simp) hyv t ht
        have y2 : dist y w0 ≤ dist y a :=
          voronoiList_subset_closed (u := w0) (by simp) hyv a ha
        have y3 : dist y a ≤ dist y w0 :=
          voronoiList_subset_closed (u := a) (by simp) hyv w0 hw0
        rw [dist_le_dist_iff] at y1 y2 y3
        have en : inner ℝ (w0 - a) y = -inner ℝ (a - w0) y := by
          rw [← inner_neg_left, neg_sub]
        rw [en] at y3
        have eB : inner ℝ (a - w0) y = (‖a‖ ^ 2 - ‖w0‖ ^ 2) / 2 := by linarith
        have := mul_le_mul_of_nonneg_left y1 hβ
        rw [eB]
        linarith) hm'
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at key
  have m1 := (dist_le_dist_iff m w0 t).1 hdt.le
  have m2 := (dist_le_dist_iff m t w0).1 hdt.ge
  have en : inner ℝ (w0 - t) m = -inner ℝ (t - w0) m := by rw [← inner_neg_left, neg_sub]
  rw [en] at m2
  have mA : inner ℝ (t - w0) m = (‖t‖ ^ 2 - ‖w0‖ ^ 2) / 2 := by linarith
  rw [mA] at key
  have k2 : α * ((‖a‖ ^ 2 - ‖w0‖ ^ 2) / 2) ≤ α * inner ℝ (a - w0) m := by linarith
  have k3 := le_of_mul_le_mul_left k2 hα
  have k4 : dist m a ≤ dist m w0 := by
    rw [dist_le_dist_iff]
    have en2 : inner ℝ (w0 - a) m = -inner ℝ (a - w0) m := by rw [← inner_neg_left, neg_sub]
    rw [en2]
    linarith
  have ha' : a = u ∨ a = v := hmu a ha (by rw [← dw0]; exact k4)
  rcases h0 with h | h <;> rcases ha' with h' | h'
  · exact absurd (h.trans h'.symm) hane
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) hane

/-- Every point is in the Voronoi cell of a point of the packing. -/
theorem exists_voronoi {V : Set Space} (hP : Packing V) (hS : Saturated V) (p : Space) :
    ∃ w ∈ V, p ∈ voronoiClosed V w := by
  classical
  have hfin : (V ∩ ball p 2).Finite := KIUMVTC p 2 hP
  obtain ⟨y, hy, hyd⟩ := hS p
  have hne : hfin.toFinset.Nonempty :=
    ⟨y, hfin.mem_toFinset.2 ⟨hy, by rw [mem_ball, dist_comm]; exact hyd⟩⟩
  obtain ⟨w, hw, hmin⟩ := hfin.toFinset.exists_min_image (fun z => dist p z) hne
  have hw' := hfin.mem_toFinset.1 hw
  refine ⟨w, hw'.1, fun z hz => ?_⟩
  by_cases hzb : z ∈ ball p 2
  · exact hmin z (hfin.mem_toFinset.2 ⟨hz, hzb⟩)
  · rw [mem_ball, not_lt, dist_comm] at hzb
    have := hw'.2
    rw [mem_ball, dist_comm] at this
    linarith

set_option maxHeartbeats 800000 in
/-- Near the midpoint of the first two points, a point of a cell is in a cell with `2 ≤ i`. -/
theorem near_cell {V : Set Space} {w0 a b c p : Space} {i : ℕ} {ε h : ℝ} (hne : w0 ≠ a)
    (hh : dist w0 a / 2 = h) (hε1 : h + ε < √2) (hε2 : ε < h)
    (hε3 : ε ≤ h * (1 - (h / √2 + 1) / 2) / (1 + (h / √2 + 1) / 2))
    (hp : p ∈ ball (w0 + (1 / 2 : ℝ) • (a - w0)) ε)
    (hpc : p ∈ mcell i V [w0, a, b, c]) : 2 ≤ i := by
  have h2pos : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have hpm : dist p (w0 + (1 / 2 : ℝ) • (a - w0)) < ε := mem_ball.1 hp
  have dm := mid_dist_left w0 a
  rw [hh] at dm
  have t1 := dist_triangle p (w0 + (1 / 2 : ℝ) • (a - w0)) w0
  have t2 := dist_triangle (w0 + (1 / 2 : ℝ) • (a - w0)) p w0
  rw [dist_comm _ p] at t2
  have d1 : dist p w0 < h + ε := by linarith
  have d2 : 0 < dist p w0 := by linarith
  have hlt : h < √2 := by linarith [dist_nonneg (x := p) (y := w0 + (1 / 2 : ℝ) • (a - w0))]
  have hpos : 0 < h := by linarith [dist_nonneg (x := p) (y := w0 + (1 / 2 : ℝ) • (a - w0))]
  by_contra hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · have e : mcell 0 V [w0, a, b, c] = mcell0 V [w0, a, b, c] := by simp [mcell]
    rw [e] at hpc
    exact hpc.2 (mem_ball.2 (by show dist p w0 < √2; linarith))
  · have e : mcell 1 V [w0, a, b, c] = mcell1 V [w0, a, b, c] := by simp [mcell]
    rw [e] at hpc
    unfold mcell1 at hpc
    split_ifs at hpc with hc
    · rw [(Marchal1.TRUNCATE_SIMPLEX_EXPLICIT_1 w0 a b c).2.2, hl_pair, hh] at hpc
      apply hpc.2
      show inner ℝ (p - w0) (a - w0) > dist p w0 * dist a w0 * (h / √2)
      have hc0 : 0 < h / √2 := by positivity
      have hc1 : h / √2 < 1 := (div_lt_one h2pos).2 hlt
      have hge := ball_mid_sub_rconeGe (u := w0) (v := a) (a := (h / √2 + 1) / 2)
        (by linarith) (ball_subset_ball (by rw [hh]; exact hε3) hp)
      have hge' : inner ℝ (p - w0) (a - w0) ≥ dist p w0 * dist a w0 * ((h / √2 + 1) / 2) := hge
      have hda : 0 < dist a w0 := dist_pos.2 hne.symm
      have : dist p w0 * dist a w0 * (h / √2) < dist p w0 * dist a w0 * ((h / √2 + 1) / 2) :=
        mul_lt_mul_of_pos_left (by linarith) (mul_pos d2 hda)
      linarith
    · exact hpc

set_option maxHeartbeats 1600000 in
/-- Near the midpoint of an edge every point is in a cell that contains the two ends. -/
theorem mid_cells {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v : Space}
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (hlt : dist u v / 2 < √2) :
    ∃ ε > 0, ∀ p ∈ ball (u + (1 / 2 : ℝ) • (v - u)) ε, ∃ (i : ℕ) (vl : List Space),
      BarV V 3 vl ∧ p ∈ mcell i V vl ∧ u ∈ mcell i V vl ∧ v ∈ mcell i V vl := by
  classical
  have hmv : v + (1 / 2 : ℝ) • (u - v) = u + (1 / 2 : ℝ) • (v - u) := by module
  obtain ⟨m, hmd⟩ : ∃ m, m = u + (1 / 2 : ℝ) • (v - u) := ⟨_, rfl⟩
  rw [← hmd] at hmv ⊢
  have hfin : (V ∩ ball m 8).Finite := KIUMVTC m 8 hP
  have hL := finite_lists hfin 4
  have hR : {l : List Space | (l.length = 4 ∧ ∀ w ∈ l, w ∈ V ∩ ball m 8) ∧
      m ∉ rogers V l}.Finite := hL.subset fun l hl => hl.1
  obtain ⟨ε1, hε1, hε1', hdis⟩ := exists_common_radius hR.toFinset
    (fun l ε => Disjoint (ball m ε) (rogers V l)) (fun l hl => by
      have hl' := (hR.mem_toFinset.1 hl).2
      have hcl : IsClosed (rogers V l) :=
        (((Set.finite_lt_nat _).image _).isCompact_convexHull ℝ).isClosed
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl m hl'
      exact ⟨δ, hδ, fun ε' _ hle =>
        Set.disjoint_left.2 fun x hx hxr => hsub (ball_subset_ball hle hx) hxr⟩)
  obtain ⟨h, hh⟩ : ∃ h, h = dist u v / 2 := ⟨_, rfl⟩
  rw [← hh] at hlt
  have hpos : 0 < h := by rw [hh]; have := dist_pos.2 huv; linarith
  have h2pos : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have hc0 : 0 < h / √2 := by positivity
  have hc1 : h / √2 < 1 := (div_lt_one h2pos).2 hlt
  obtain ⟨r3, hr3⟩ : ∃ r3, r3 = h * (1 - (h / √2 + 1) / 2) / (1 + (h / √2 + 1) / 2) := ⟨_, rfl⟩
  have hr3pos : 0 < r3 := by
    rw [hr3]
    exact div_pos (mul_pos hpos (by linarith)) (by linarith)
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min (min ε1 ((√2 - h) / 2)) (min (h / 2) r3) := ⟨_, rfl⟩
  have e1 : ε ≤ ε1 := by rw [hεd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ (√2 - h) / 2 := by rw [hεd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ h / 2 := by rw [hεd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ r3 := by rw [hεd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := by
    rw [hεd]
    exact lt_min (lt_min hε1 (by linarith)) (lt_min (by linarith) hr3pos)
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨w0, hw0, hpv⟩ := exists_voronoi hP hS p
  obtain ⟨vl, hb, hpr, ht⟩ := gltvhum_exists hP hS hw0 hpv
  obtain ⟨x0, a, b, c, rfl⟩ := Marchal1.BARV_3_EXPLICIT V vl hb
  have hx0 : x0 = w0 := by
    rw [(Marchal1.TRUNCATE_SIMPLEX_EXPLICIT_0 x0 a b c).2.2.2] at ht
    simpa using ht
  subst hx0
  have hpm : dist p m < ε := mem_ball.1 hp
  have hp2 := dist_lt_of_mem_voronoiClosed hS hpv
  have hmem : ∀ w ∈ [x0, a, b, c], w ∈ V ∩ ball m 8 := fun w hw => ⟨hb.subset hw, by
    rw [mem_ball]
    have := barV_dist_lt hS hb hw (show x0 ∈ [x0, a, b, c] by simp)
    have t1 := dist_triangle w x0 m
    have t2 := dist_triangle x0 p m
    rw [dist_comm x0 p] at t2
    linarith⟩
  have hmr : m ∈ rogers V [x0, a, b, c] := by
    by_contra hnr
    have := hdis ε hε e1 _ (hR.mem_toFinset.2 ⟨⟨rfl, hmem⟩, hnr⟩)
    exact Set.disjoint_left.1 this hp hpr
  have hcase := rogers_mid hP hb hu hv huv (by rw [← hh]; exact hlt) (by rw [← hmd]; exact hmr)
  obtain ⟨i, hi, hpi⟩ := SLTSTLO1 hP hb hpr
  have h2i : 2 ≤ i := by
    rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [c1, c2] at hpi
      exact near_cell (ε := ε) (h := h) huv hh.symm (by linarith) (by linarith) (by rw [← hr3]; exact e4)
        (by rw [← hmd]; exact hp) hpi
    · rw [c1, c2] at hpi
      exact near_cell (ε := ε) (h := h) huv.symm (by rw [dist_comm, hh]) (by linarith) (by linarith)
        (by rw [← hr3]; exact e4) (by rw [hmv]; exact hp) hpi
  have hne : (mcell i V [x0, a, b, c]).Nonempty := ⟨p, hpi⟩
  have hin : ∀ w, w = x0 ∨ w = a → w ∈ mcell i V [x0, a, b, c] := fun w hw =>
    take_mem_mcell hP hb (by omega) hi hne (by
      rcases hw with rfl | rfl <;> interval_cases i <;> simp)
  refine ⟨i, _, hb, hpi, ?_, ?_⟩
  · rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact hin u (Or.inl c1.symm)
    · exact hin u (Or.inr c2.symm)
  · rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact hin v (Or.inr c2.symm)
    · exact hin v (Or.inl c1.symm)

/-- The cells that contain a point of the packing are finite in number. -/
theorem cells_at_finite {V : Set Space} (hP : Packing V) (hS : Saturated V) {u : Space}
    (hu : u ∈ V) : {X | X ∈ mcellSet V ∧ u ∈ X}.Finite := by
  have hfin := KIUMVTC u 4 hP
  have hL := finite_lists hfin 4
  have hT : ((fun p : ℕ × List Space => mcell p.1 V p.2) ''
      ((↑(Finset.range 5) : Set ℕ) ×ˢ
        {l : List Space | l.length = 4 ∧ ∀ w ∈ l, w ∈ V ∩ ball u 4})).Finite :=
    ((Finset.finite_toSet _).prod hL).image _
  refine hT.subset ?_
  rintro X ⟨⟨k, ul, rfl, hb⟩, huX⟩
  have red : ∃ k', k' ≤ 4 ∧ mcell k V ul = mcell k' V ul := by
    rcases le_total k 4 with h | h
    · exact ⟨k, h, rfl⟩
    · exact ⟨4, le_rfl, by rw [mcell_ge_four h, mcell_ge_four le_rfl]⟩
  obtain ⟨k', hk', e⟩ := red
  rw [e] at huX ⊢
  obtain ⟨-, hmem⟩ := mem_V_mcell hP hb hk' hu huX
  have hul : u ∈ ul := List.mem_of_mem_take hmem
  exact ⟨(k', ul), ⟨Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), hb.1, fun w hw =>
    ⟨hb.subset hw, by rw [mem_ball]; exact barV_dist_lt hS hb hw hul⟩⟩, rfl⟩

/-- The cells with the edge `{u, v}` are the cells of positive volume with `u` and `v`. -/
theorem edge_cell_iff {V : Set Space} (hP : Packing V) {u v : Space} (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (X : Set Space) :
    (X ∈ mcellSet V ∧ ({u, v} : Set Space) ∈ edgeX V X) ↔
      (X ∈ mcellSet V ∧ ¬ NullSet X ∧ u ∈ X ∧ v ∈ X) := by
  constructor
  · rintro ⟨hX, he⟩
    obtain ⟨h1, h2, -⟩ := mem_edgeX_iff.1 he
    have hn := not_null_of_VX h1
    rw [VX_eq hP hX hn] at h1 h2
    exact ⟨hX, hn, h1.2, h2.2⟩
  · rintro ⟨hX, hn, h1, h2⟩
    refine ⟨hX, mem_edgeX_iff.2 ⟨?_, ?_, huv⟩⟩
    · rw [VX_eq hP hX hn]; exact ⟨hu, h1⟩
    · rw [VX_eq hP hX hn]; exact ⟨hv, h2⟩

theorem edge_cells_finite {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v : Space}
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    {X | X ∈ mcellSet V ∧ ({u, v} : Set Space) ∈ edgeX V X}.Finite :=
  (cells_at_finite hP hS hu).subset fun X hX =>
    ⟨hX.1, ((edge_cell_iff hP hu hv huv X).1 hX).2.2.1⟩

set_option maxHeartbeats 1600000 in
/-- The angles of the cells at an edge add up to `2 π`. -/
theorem dihX_sum_eq {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v : Space}
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (hlt : hl [u, v] < √2) :
    ∑ᶠ X ∈ {X | X ∈ mcellSet V ∧ ({u, v} : Set Space) ∈ edgeX V X}, dihX V X u v = 2 * π := by
  classical
  rw [hl_pair] at hlt
  have hTfin := cells_at_finite hP hS hu
  have hSfin := edge_cells_finite hP hS hu hv huv
  rw [finsum_mem_eq_finite_toFinset_sum _ hSfin]
  have hFs : ∀ X ∈ hSfin.toFinset, X ∈ mcellSet V ∧ ¬ NullSet X ∧ u ∈ X ∧ v ∈ X := fun X hX =>
    (edge_cell_iff hP hu hv huv X).1 (hSfin.mem_toFinset.1 hX)
  refine le_antisymm (dihX_sum_le hP hu hv huv _ hFs) ?_
  obtain ⟨ε1, hε1, hcov⟩ := mid_cells hP hS hu hv huv hlt
  obtain ⟨ε2, hε2, -, hvol⟩ := exists_common_radius hSfin.toFinset
    (fun X ε' => (volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε')).toReal =
      2 / 3 * dihX V X u v * ε' ^ 3)
    (fun X hX => by
      obtain ⟨hXm, hn, huX, hvX⟩ := hFs X hX
      exact dihX_vol hP hXm hn hu hv huX hvX huv)
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min ε1 ε2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact lt_min hε1 hε2
  have hvol' := hvol ε hε (by rw [hεd]; exact min_le_right _ _)
  obtain ⟨N, hNd⟩ : ∃ N : Set Space,
      N = ⋃ X ∈ {X | (X ∈ mcellSet V ∧ u ∈ X) ∧ NullSet X}, X := ⟨_, rfl⟩
  have hN : volume N = 0 := by
    rw [hNd]
    exact (measure_biUnion_null_iff (hTfin.subset
      (fun X (hX : X ∈ {X | (X ∈ mcellSet V ∧ u ∈ X) ∧ NullSet X}) => hX.1)).countable).2
      fun X hX => hX.2
  have hsub : ball (u + (1 / 2 : ℝ) • (v - u)) ε ⊆
      (⋃ X ∈ hSfin.toFinset, X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ∪ N := by
    intro p hp
    obtain ⟨i, vl, hb, hpi, hui, hvi⟩ :=
      hcov p (ball_subset_ball (by rw [hεd]; exact min_le_left _ _) hp)
    have hXm : mcell i V vl ∈ mcellSet V := ⟨i, vl, rfl, hb⟩
    by_cases hn : NullSet (mcell i V vl)
    · right
      rw [hNd]
      exact Set.mem_iUnion₂.2 ⟨_, ⟨⟨hXm, hui⟩, hn⟩, hpi⟩
    · left
      exact Set.mem_iUnion₂.2 ⟨_, hSfin.mem_toFinset.2
        ((edge_cell_iff hP hu hv huv _).2 ⟨hXm, hn, hui, hvi⟩), hpi, hp⟩
  have hle : volume (ball (u + (1 / 2 : ℝ) • (v - u)) ε) ≤
      ∑ X ∈ hSfin.toFinset, volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) := by
    calc volume (ball (u + (1 / 2 : ℝ) • (v - u)) ε)
        ≤ volume ((⋃ X ∈ hSfin.toFinset, X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ∪ N) :=
          measure_mono hsub
      _ ≤ volume (⋃ X ∈ hSfin.toFinset, X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) + volume N :=
          measure_union_le _ _
      _ = volume (⋃ X ∈ hSfin.toFinset, X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) := by
          rw [hN, add_zero]
      _ ≤ ∑ X ∈ hSfin.toFinset, volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) :=
          measure_biUnion_finset_le _ _
  have htop : ∀ X ∈ hSfin.toFinset, volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ≠ ⊤ :=
    fun X _ => ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 htop) hle
  rw [ENNReal.toReal_sum htop, Finset.sum_congr rfl hvol'] at h1
  have hb : (volume (ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal = ε ^ 3 * (π * 4 / 3) :=
    vol_ball _ hε.le
  rw [hb] at h1
  have e : ∑ X ∈ hSfin.toFinset, 2 / 3 * dihX V X u v * ε ^ 3 =
      2 / 3 * ε ^ 3 * ∑ X ∈ hSfin.toFinset, dihX V X u v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring
  rw [e] at h1
  have h3 : 0 < ε ^ 3 := pow_pos hε 3
  have : ε ^ 3 * (2 * π) ≤ ε ^ 3 * ∑ X ∈ hSfin.toFinset, dihX V X u v := by nlinarith
  exact le_of_mul_le_mul_left this h3

end Kepler.Sample
