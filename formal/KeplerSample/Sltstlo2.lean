/-
The first half of the main statement, stage 13: off a null set, a point of a Rogers simplex is
in exactly one Marchal cell of its list (`packing/SLTSTLO.hl`: `SLTSTLO2`).

The null set is the union of the sphere of radius `√2` about the first point, the surface of the
cone at the first point towards the second, and the plane through the first two points and
`mxi V ul`.

* `rcone_surface_null`: the surface of a cone is a null set (it is in the frontier of a convex
  set);
* `rcone_ball`: a point of the cone at `u0` towards `u1` that is not nearer to `u1` is at distance
  at most `√2` from `u0`;
* `tetra_ball`: the same for a point of a simplex with a vertex at distance `√2` from the others;
* `plane_sep`: the simplex `mcell3` and the wedge of `mcell2` are on opposite sides of a plane;
* `rogers_split`: the plane cuts the Rogers simplex in two parts;
* `SLTSTLO2`.
The proofs are not Flyspeck's.
-/
import KeplerSample.Sltstlo

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-! ### Half spaces -/

theorem inner_le_of_mem_convexHull {s : Set Space} {v : Space} {c : ℝ}
    (h : ∀ y ∈ s, inner ℝ v y ≤ c) {x : Space} (hx : x ∈ convexHull ℝ s) : inner ℝ v x ≤ c := by
  have hc : Convex ℝ {w : Space | (innerₛₗ ℝ v) w ≤ c} :=
    convex_halfSpace_le (innerₛₗ ℝ v).isLinear c
  exact convexHull_min (fun y hy => h y hy) hc hx

theorem le_inner_of_mem_convexHull {s : Set Space} {v : Space} {c : ℝ}
    (h : ∀ y ∈ s, c ≤ inner ℝ v y) {x : Space} (hx : x ∈ convexHull ℝ s) : c ≤ inner ℝ v x := by
  have := inner_le_of_mem_convexHull (v := -v) (c := -c)
    (fun y hy => by rw [inner_neg_left]; linarith [h y hy]) hx
  rw [inner_neg_left] at this
  linarith

theorem inner_le_of_mem_affGe {s t : Set Space} (hfin : (s ∪ t).Finite) {v : Space} {c : ℝ}
    (hs : ∀ y ∈ s, inner ℝ v y = c) (ht : ∀ y ∈ t, inner ℝ v y ≤ c) {x : Space}
    (hx : x ∈ affGe s t) : inner ℝ v x ≤ c := by
  obtain ⟨f, rfl, hf, hf1⟩ := hx
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hf1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, inner_sum]
  calc ∑ w ∈ hfin.toFinset, inner ℝ v (f w • w) ≤ ∑ w ∈ hfin.toFinset, f w * c := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [inner_smul_right]
        rw [Set.Finite.mem_toFinset] at hw
        by_cases hwt : w ∈ t
        · exact mul_le_mul_of_nonneg_left (ht w hwt) (hf w hwt)
        · rw [hs w (hw.resolve_right hwt)]
    _ = c := by rw [← Finset.sum_mul, hf1, one_mul]

theorem plane_null {n : Space} (hn : n ≠ 0) (c : ℝ) :
    volume {x : Space | inner ℝ n x = c} = 0 := by
  have hker : LinearMap.ker (innerₛₗ ℝ n) ≠ ⊤ := by
    intro htop
    have : n ∈ LinearMap.ker (innerₛₗ ℝ n) := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at this
    have h0 : inner ℝ n n = 0 := this
    exact hn (inner_self_eq_zero.1 h0)
  have h0 := Measure.addHaar_submodule volume _ hker
  by_cases hne : ∃ x0 : Space, inner ℝ n x0 = c
  · obtain ⟨x0, hx0⟩ := hne
    have hsub : {x : Space | inner ℝ n x = c} ⊆
        (fun x => x + (-x0)) ⁻¹' (LinearMap.ker (innerₛₗ ℝ n) : Set Space) := by
      intro x hx
      rw [mem_setOf_eq] at hx
      rw [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
      show inner ℝ n (x + -x0) = 0
      rw [inner_add_right, inner_neg_right, hx0, hx]
      ring
    exact measure_mono_null hsub (by rw [measure_preimage_add_right]; exact h0)
  · have : {x : Space | inner ℝ n x = c} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨x, h⟩
    rw [this]; exact measure_empty

theorem cross_inner_left (v w : Space) : inner ℝ (cross v w) v = 0 := by
  simp only [inner_coord, cross_0, cross_1, cross_2]
  ring

theorem cross_inner_right (v w : Space) : inner ℝ (cross v w) w = 0 := by
  simp only [inner_coord, cross_0, cross_1, cross_2]
  ring

theorem cross_ne_zero_of {e k : Space} (h : inner ℝ e e * inner ℝ k k ≠ inner ℝ e k ^ 2) :
    cross e k ≠ 0 := by
  intro h0
  have := inner_cross_cross e k e k
  rw [h0, inner_zero_left, real_inner_comm e k] at this
  exact h (by linarith)

/-! ### Cones -/

theorem convex_rconeGe (v w : Space) {a : ℝ} (ha : 0 ≤ a) : Convex ℝ (rconeGe v w a) := by
  intro x hx y hy α β hα hβ hαβ
  simp only [rconeGe, mem_setOf_eq, ge_iff_le, dist_eq_norm] at hx hy ⊢
  have hv : v = α • v + β • v := by rw [← add_smul, hαβ, one_smul]
  have e : α • x + β • y - v = α • (x - v) + β • (y - v) := by
    calc α • x + β • y - v = α • x + β • y - (α • v + β • v) := by rw [← hv]
      _ = _ := by rw [smul_sub, smul_sub]; abel
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hn : ‖α • (x - v) + β • (y - v)‖ ≤ α * ‖x - v‖ + β * ‖y - v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  calc ‖α • (x - v) + β • (y - v)‖ * ‖w - v‖ * a
      ≤ (α * ‖x - v‖ + β * ‖y - v‖) * ‖w - v‖ * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) ha
    _ = α * (‖x - v‖ * ‖w - v‖ * a) + β * (‖y - v‖ * ‖w - v‖ * a) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)

/-- The surface of a cone is a null set. -/
theorem rcone_surface_null {v w : Space} (hne : v ≠ w) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    volume (rconeGe v w a \ rconeGt v w a) = 0 := by
  refine measure_mono_null ?_ ((convex_rconeGe v w ha0).addHaar_frontier volume)
  rintro x ⟨hx, hx'⟩
  refine ⟨subset_closure hx, fun hint => ?_⟩
  have hK : rconeGe v w a ∈ nhds x := mem_interior_iff_mem_nhds.1 hint
  have hcont : Continuous fun t : ℝ => x - t • (w - v) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => x - t • (w - v)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
    have := hcont.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), x - t • (w - v) ∈ rconeGe v w a := ht hK
  have h2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, htK, ht0⟩ := (h1.and h2).exists
  have ht0' : 0 < t := ht0
  simp only [rconeGe, rconeGt, mem_setOf_eq, ge_iff_le, gt_iff_lt, not_lt, dist_eq_norm]
    at hx hx' htK
  have heq : inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * a := le_antisymm hx' hx
  have e : x - t • (w - v) - v = (x - v) - t • (w - v) := by abel
  rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at htK
  have he : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hn : ‖x - v‖ - t * ‖w - v‖ ≤ ‖x - v - t • (w - v)‖ := by
    have := norm_sub_norm_le (x - v) (t • (w - v))
    rwa [norm_smul, Real.norm_of_nonneg ht0'.le] at this
  have h3 : (‖x - v‖ - t * ‖w - v‖) * ‖w - v‖ * a ≤ ‖x - v - t • (w - v)‖ * ‖w - v‖ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn he.le) ha0
  have h4 : 0 < t * ‖w - v‖ ^ 2 * (1 - a) :=
    mul_pos (mul_pos ht0' (pow_pos he 2)) (by linarith)
  nlinarith [h3, h4, htK, heq]

/-- A point of the cone at `u0` towards `u1` that is not nearer to `u1` is in the ball. -/
theorem rcone_ball {u0 u1 x : Space} (hne : u0 ≠ u1)
    (hx : x ∈ rconeGe u0 u1 (dist u0 u1 / 2 / √2)) (hd : dist x u0 ≤ dist x u1) :
    dist x u0 ≤ √2 := by
  simp only [rconeGe, mem_setOf_eq, ge_iff_le] at hx
  rw [dist_comm u0 u1] at hx
  simp only [dist_eq_norm] at hx hd ⊢
  have e1 : x - u1 = (x - u0) - (u1 - u0) := by abel
  rw [e1] at hd
  have hN := norm_sub_sq_real (x - u0) (u1 - u0)
  have hI2 : 2 * inner ℝ (x - u0) (u1 - u0) ≤ ‖u1 - u0‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    linarith
  have he : 0 < ‖u1 - u0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖x - u0‖ / √2 := (one_lt_div h2).2 hlt
  have hpos : 0 < ‖u1 - u0‖ ^ 2 / 2 := by positivity
  have h3 := mul_lt_mul_of_pos_right h1 hpos
  have e' : ‖x - u0‖ * ‖u1 - u0‖ * (‖u1 - u0‖ / 2 / √2) =
      ‖x - u0‖ / √2 * (‖u1 - u0‖ ^ 2 / 2) := by ring
  rw [e'] at hx
  linarith

/-- An equidistant point in the ball is in the cone. -/
theorem mem_rcone_of_equidist {u0 u1 y : Space} (h : dist y u0 = dist y u1)
    (hd : dist y u0 ≤ √2) : y ∈ rconeGe u0 u1 (dist u0 u1 / 2 / √2) := by
  simp only [rconeGe, mem_setOf_eq, ge_iff_le]
  rw [dist_comm u0 u1]
  simp only [dist_eq_norm] at h hd ⊢
  have e1 : y - u1 = (y - u0) - (u1 - u0) := by abel
  rw [e1] at h
  have hN := norm_sub_sq_real (y - u0) (u1 - u0)
  rw [← h] at hN
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h1 : ‖y - u0‖ / √2 ≤ 1 := (div_le_one h2).2 hd
  have e' : ‖y - u0‖ * ‖u1 - u0‖ * (‖u1 - u0‖ / 2 / √2) =
      ‖y - u0‖ / √2 * (‖u1 - u0‖ ^ 2 / 2) := by ring
  rw [e']
  have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ‖u1 - u0‖ ^ 2 / 2)
  linarith

/-! ### The simplex with a vertex at distance `√2` from the others -/

theorem tetra_ball {u0 u1 u2 m x : Space} (h0 : dist m u0 = √2) (h1 : dist m u1 = √2)
    (h2 : dist m u2 = √2) (hx : x ∈ convexHull ℝ ({u0, u1, u2, m} : Set Space))
    (hd1 : dist x u0 ≤ dist x u1) (hd2 : dist x u0 ≤ dist x u2) : dist x u0 ≤ √2 := by
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have key : ∀ u : Space, dist m u = √2 →
      dist x u ^ 2 = ‖x - m‖ ^ 2 - 2 * (inner ℝ (x - m) u - inner ℝ (x - m) m) + 2 := by
    intro u hu
    rw [dist_comm, dist_eq_norm] at hu
    rw [dist_eq_norm, show x - u = (x - m) - (u - m) by abel, norm_sub_sq_real, hu, hs,
      inner_sub_right]
  have k0 := key u0 h0
  have k1 := key u1 h1
  have k2 := key u2 h2
  have i1 : inner ℝ (x - m) u1 ≤ inner ℝ (x - m) u0 := by
    have := pow_le_pow_left₀ dist_nonneg hd1 2
    linarith
  have i2 : inner ℝ (x - m) u2 ≤ inner ℝ (x - m) u0 := by
    have := pow_le_pow_left₀ dist_nonneg hd2 2
    linarith
  have hle : inner ℝ (x - m) x ≤ max (inner ℝ (x - m) u0) (inner ℝ (x - m) m) := by
    refine inner_le_of_mem_convexHull (fun y hy => ?_) hx
    rcases hy with rfl | rfl | rfl | rfl
    · exact le_max_left _ _
    · exact i1.trans (le_max_left _ _)
    · exact i2.trans (le_max_left _ _)
    · exact le_max_right _ _
  have hvv : ‖x - m‖ ^ 2 = inner ℝ (x - m) x - inner ℝ (x - m) m := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]
  have hfin : dist x u0 ^ 2 ≤ 2 := by
    rcases le_total (inner ℝ (x - m) u0) (inner ℝ (x - m) m) with h | h
    · rw [max_eq_right h] at hle
      have hz : ‖x - m‖ ^ 2 ≤ 0 := by linarith
      have hn0 : ‖x - m‖ = 0 :=
        le_antisymm (by
          by_contra hc
          push Not at hc
          have := pow_pos hc 2
          linarith) (norm_nonneg _)
      have hv0 : x - m = 0 := norm_eq_zero.1 hn0
      rw [k0, hv0]
      simp
    · rw [max_eq_left h] at hle
      rw [k0]
      linarith
  by_contra hc
  push Not at hc
  have := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hc
  nlinarith [hs]

/-! ### The plane through the first two points and `mxi` -/

theorem plane_sep_aux {u0 u1 u2 m ω2 ω3 n x : Space} (hn1 : inner ℝ n u1 = inner ℝ n u0)
    (hnm : inner ℝ n m = inner ℝ n u0) (hs : inner ℝ n u0 ≤ inner ℝ n u2)
    (hω2 : ω2 ∈ convexHull ℝ ({u0, u1, u2} : Set Space)) (hm : m ∈ segment ℝ ω2 ω3)
    (hmne : m ≠ ω2) (hx3 : x ∈ convexHull ℝ ({u0, u1, u2, m} : Set Space))
    (hx2 : x ∈ affGe {u0, u1} {m, ω3}) : inner ℝ n x = inner ℝ n u0 := by
  have h2 : inner ℝ n u0 ≤ inner ℝ n ω2 := by
    refine le_inner_of_mem_convexHull (fun y hy => ?_) hω2
    rcases hy with rfl | rfl | rfl
    · exact le_rfl
    · exact hn1.ge
    · exact hs
  have h3 : inner ℝ n ω3 ≤ inner ℝ n u0 := by
    rw [segment_eq_image'] at hm
    obtain ⟨t, ⟨ht0, ht1⟩, hmt⟩ := hm
    have htpos : 0 < t := lt_of_le_of_ne ht0 (fun h => hmne (by rw [← hmt, ← h]; simp))
    have hnm' := hnm
    rw [← hmt] at hnm'
    simp only [inner_add_right, inner_smul_right, inner_sub_right] at hnm'
    by_contra hc
    push Not at hc
    have h5 := mul_pos htpos (sub_pos.2 hc)
    have h4 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h2)
    nlinarith
  have hup : inner ℝ n x ≤ inner ℝ n u0 := by
    refine inner_le_of_mem_affGe (Set.toFinite _) (fun y hy => ?_) (fun y hy => ?_) hx2
    · rcases hy with rfl | rfl
      · rfl
      · exact hn1
    · rcases hy with rfl | rfl
      · exact hnm.le
      · exact h3
  have hlo : inner ℝ n u0 ≤ inner ℝ n x := by
    refine le_inner_of_mem_convexHull (fun y hy => ?_) hx3
    rcases hy with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact hn1.ge
    · exact hs
    · exact hnm.ge
  exact le_antisymm hup hlo

/-- A common point of the simplex and of the wedge is in the plane. -/
theorem plane_sep {u0 u1 u2 m ω2 ω3 n x : Space} (hn1 : inner ℝ n u1 = inner ℝ n u0)
    (hnm : inner ℝ n m = inner ℝ n u0)
    (hω2 : ω2 ∈ convexHull ℝ ({u0, u1, u2} : Set Space)) (hm : m ∈ segment ℝ ω2 ω3)
    (hmne : m ≠ ω2) (hx3 : x ∈ convexHull ℝ ({u0, u1, u2, m} : Set Space))
    (hx2 : x ∈ affGe {u0, u1} {m, ω3}) : inner ℝ n x = inner ℝ n u0 := by
  rcases le_total (inner ℝ n u0) (inner ℝ n u2) with hs | hs
  · exact plane_sep_aux hn1 hnm hs hω2 hm hmne hx3 hx2
  · have := plane_sep_aux (n := -n) (by simp only [inner_neg_left, hn1])
      (by simp only [inner_neg_left, hnm]) (by simp only [inner_neg_left]; linarith)
      hω2 hm hmne hx3 hx2
    simp only [inner_neg_left] at this
    linarith

/-! ### Facts on a list -/

theorem barV_ne {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  rintro rfl
  obtain ⟨-, -, -, -, -, -, -, h2, -, -⟩ := tower hb
  have h3 := finrank_voronoi_one hP (hb.subset (by simp) : u0 ∈ V)
  have e : voronoiList V [u0, u0] = voronoiList V [u0] := by
    unfold voronoiList
    congr 1
    ext v
    simp
  rw [e] at h2
  unfold dm at h2
  omega

/-- The points `ω1`, `ω2` when the first three points have a small circumradius. -/
theorem om_facts {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h2 : hl [u0, u1, u2] < √2) :
    om1 V u0 u1 ∈ convexHull ℝ ({u0, u1} : Set Space) ∧
      om2 V u0 u1 u2 ∈ convexHull ℝ ({u0, u1, u2} : Set Space) ∧
      dist (om1 V u0 u1) u0 = dist (om1 V u0 u1) u1 ∧ dist (om1 V u0 u1) u0 < √2 ∧
      dist (om2 V u0 u1 u2) u0 = dist (om2 V u0 u1 u2) u1 ∧ dist (om2 V u0 u1 u2) u0 < √2 := by
  have hb2 : BarV V 2 [u0, u1, u2] := hb.of_prefix ⟨[u3], rfl⟩ rfl
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  obtain ⟨-, t1, t2, -, -, -, -, -, -, -⟩ := tower hb
  obtain ⟨x1, x2⟩ := omega_explicit3 V u0 u1 u2
  have a1 := omegaListN_mem_convexHull hP hb2 h2 (j := 1) (by norm_num)
  have a2 := omegaListN_mem_convexHull hP hb2 h2 (j := 2) le_rfl
  rw [x1] at a1
  rw [x2] at a2
  have s1 : {v : Space | v ∈ ([u0, u1, u2] : List Space).take (1 + 1)} = {u0, u1} := by
    ext v; simp
  have s2 : {v : Space | v ∈ ([u0, u1, u2] : List Space).take (2 + 1)} = {u0, u1, u2} := by
    ext v; simp
  have q1 := equidist_of_mem_voronoiList (V := V) (vl := [u0, u1])
    (fun v hv => hV v (by
      have : v ∈ [u0, u1] := hv
      simp at this ⊢
      tauto)) t1 (u0 := u0) (by simp) u1 (by simp)
  have q2 := equidist_of_mem_voronoiList (V := V) (vl := [u0, u1, u2])
    (fun v hv => hV v (by
      have : v ∈ [u0, u1, u2] := hv
      simp at this ⊢
      tauto)) t2 (u0 := u0) (by simp) u1 (by simp)
  refine ⟨by rw [← s1]; exact a1.1, by rw [← s2]; exact a2.1, q1.symm,
    (Real.lt_sqrt dist_nonneg).2 a1.2, q2.symm, (Real.lt_sqrt dist_nonneg).2 a2.2⟩

/-- The point `mxi`. -/
theorem mxi_facts {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h2 : hl [u0, u1, u2] < √2)
    (h3 : √2 ≤ hl [u0, u1, u2, u3]) :
    dist (mxi V [u0, u1, u2, u3]) u0 = √2 ∧ dist (mxi V [u0, u1, u2, u3]) u1 = √2 ∧
      dist (mxi V [u0, u1, u2, u3]) u2 = √2 ∧
      mxi V [u0, u1, u2, u3] ∈ segment ℝ (om2 V u0 u1 u2) (om3 V u0 u1 u2 u3) ∧
      mxi V [u0, u1, u2, u3] ≠ om2 V u0 u1 u2 := by
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  obtain ⟨hseg, hd⟩ := mxi_mem hP hb h2 h3
  obtain ⟨-, -, -, -, t5, -, -, -, -, -⟩ := tower hb
  have hmem : mxi V [u0, u1, u2, u3] ∈ voronoiList V [u0, u1, u2] := by
    apply t5
    show _ ∈ convexHull ℝ (insert (om2 V u0 u1 u2) {om3 V u0 u1 u2 u3})
    rw [convexHull_pair]
    exact hseg
  have q := equidist_of_mem_voronoiList (V := V) (vl := [u0, u1, u2])
    (fun v hv => hV v (by
      have : v ∈ [u0, u1, u2] := hv
      simp at this ⊢
      tauto)) hmem (u0 := u0) (by simp)
  have q1 := q u1 (by simp)
  have q2 := q u2 (by simp)
  refine ⟨hd, by rw [q1, hd], by rw [q2, hd], hseg, fun h => ?_⟩
  have := (om_facts hP hb h2).2.2.2.2.2
  rw [← h, hd] at this
  exact lt_irrefl _ this

/-- The plane through the first two points and `mxi` cuts the Rogers simplex in two parts. -/
theorem rogers_split {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h2 : hl [u0, u1, u2] < √2)
    (h3 : √2 ≤ hl [u0, u1, u2, u3]) {p : Space} (hp : p ∈ rogers V [u0, u1, u2, u3]) :
    p ∈ convexHull ℝ ({u0, om1 V u0 u1, om2 V u0 u1 u2, mxi V [u0, u1, u2, u3]} : Set Space) ∨
      p ∈ affGe {u0, u1} {mxi V [u0, u1, u2, u3], om3 V u0 u1 u2 u3} := by
  obtain ⟨hom1, -, -, -, -, -⟩ := om_facts hP hb h2
  obtain ⟨-, -, -, hmseg, -⟩ := mxi_facts hP hb h2 h3
  set m := mxi V [u0, u1, u2, u3] with hmdef
  rw [rogers_explicit] at hp
  have hsplit : ({u0, om1 V u0 u1, om2 V u0 u1 u2, om3 V u0 u1 u2 u3} : Set Space) =
      {u0, om1 V u0 u1} ∪ {om2 V u0 u1 u2, om3 V u0 u1 u2 u3} := by
    ext v; simp only [mem_insert_iff, mem_singleton_iff, mem_union]; tauto
  rw [hsplit, convexHull_union ⟨u0, by simp⟩ ⟨om2 V u0 u1 u2, by simp⟩, mem_convexJoin] at hp
  obtain ⟨a, haA, q, hq, hpaq⟩ := hp
  rw [convexHull_pair] at hq
  rcases segment_split hmseg hq with hq1 | hq2
  · left
    set T : Set Space := {u0, om1 V u0 u1, om2 V u0 u1 u2, m} with hT
    have hc := convex_convexHull ℝ T
    have ha : a ∈ convexHull ℝ T :=
      convexHull_mono (by
        intro y hy
        rcases hy with rfl | rfl <;> simp [hT]) haA
    have to2 : om2 V u0 u1 u2 ∈ convexHull ℝ T := subset_convexHull ℝ _ (by simp [hT])
    have tm : m ∈ convexHull ℝ T := subset_convexHull ℝ _ (by simp [hT])
    exact hc.segment_subset ha (hc.segment_subset to2 tm hq1) hpaq
  · right
    refine convexHull_subset_affGe (Set.toFinite _) ?_
    set U : Set Space := {u0, u1} ∪ {m, om3 V u0 u1 u2 u3} with hU
    have hc := convex_convexHull ℝ U
    have t0 : u0 ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
    have t1 : u1 ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
    have tm : m ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
    have t3 : om3 V u0 u1 u2 u3 ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
    have ha : a ∈ convexHull ℝ U := by
      refine convexHull_min ?_ hc haA
      intro x hx
      rcases hx with rfl | rfl
      · exact t0
      · exact convexHull_min (by
          intro y hy
          rcases hy with rfl | rfl
          · exact t0
          · exact t1) hc hom1
    exact hc.segment_subset ha (hc.segment_subset tm t3 hq2) hpaq

/-! ### The lemma -/

theorem unique_of {P : ℕ → Prop} {D K A : Prop} (H0 : P 0 → ¬ D) (H1 : P 1 → D ∧ ¬ K)
    (H2 : P 2 → D ∧ K ∧ A) (H3 : P 3 → D ∧ K ∧ ¬ A) (H4 : ¬ P 4) {i j : ℕ} (hi : i ≤ 4)
    (hj : j ≤ 4) (hpi : P i) (hpj : P j) : i = j := by
  interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; tauto)

set_option maxHeartbeats 1600000 in
/-- Lemma [SLTSTLO2]: off a null set, a point of the Rogers simplex of a list is in exactly one
of its cells. -/
theorem SLTSTLO2 {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul) :
    ∃ Z : Set Space, NullSet Z ∧
      ∀ p ∈ rogers V ul \ Z, ∃! i, i ≤ 4 ∧ p ∈ mcell i V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  obtain ⟨e0, e1, e2, e3⟩ := omega_explicit V u0 u1 u2 u3
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  have ht1 : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have ht2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hm0 : mcell 0 V [u0, u1, u2, u3] = mcell0 V [u0, u1, u2, u3] := by simp [mcell]
  have hm1 : mcell 1 V [u0, u1, u2, u3] = mcell1 V [u0, u1, u2, u3] := by simp [mcell]
  have hm2 : mcell 2 V [u0, u1, u2, u3] = mcell2 V [u0, u1, u2, u3] := by simp [mcell]
  have hm3 : mcell 3 V [u0, u1, u2, u3] = mcell3 V [u0, u1, u2, u3] := by simp [mcell]
  have hm4 : mcell 4 V [u0, u1, u2, u3] = mcell4 V [u0, u1, u2, u3] := mcell_ge_four le_rfl V _
  have fin : ∀ Z : Set Space, NullSet Z →
      (∀ p ∈ rogers V [u0, u1, u2, u3] \ Z, ∀ i j, i ≤ 4 → j ≤ 4 →
        p ∈ mcell i V [u0, u1, u2, u3] → p ∈ mcell j V [u0, u1, u2, u3] → i = j) →
      ∃ Z : Set Space, NullSet Z ∧
        ∀ p ∈ rogers V [u0, u1, u2, u3] \ Z, ∃! i, i ≤ 4 ∧ p ∈ mcell i V [u0, u1, u2, u3] := by
    intro Z hZ h
    refine ⟨Z, hZ, fun p hp => ?_⟩
    obtain ⟨i, hi, hpi⟩ := SLTSTLO1 hP hb hp.1
    exact ⟨i, ⟨hi, hpi⟩, fun j hj => h p hp j i hj.1 hi hj.2 hpi⟩
  by_cases c3 : hl [u0, u1, u2, u3] < √2
  · -- only the simplex
    refine fin ∅ (by show volume (∅ : Set Space) = 0; exact measure_empty)
      fun p hp i j hi hj hpi hpj => ?_
    have hball : rogers V [u0, u1, u2, u3] ⊆ ball u0 √2 := by
      rw [rogers_explicit]
      refine convexHull_min ?_ (convex_ball _ _)
      have hd : ∀ j, j ≤ 3 → omegaListN V [u0, u1, u2, u3] j ∈ ball u0 √2 := fun j hj => by
        rw [mem_ball]
        exact (Real.lt_sqrt dist_nonneg).2 (omegaListN_mem_convexHull hP hb c3 hj).2
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_ball_self h2pos
      · rw [← e1]; exact hd 1 (by norm_num)
      · rw [← e2]; exact hd 2 (by norm_num)
      · rw [← e3]; exact hd 3 (by norm_num)
    have H0 : p ∉ mcell 0 V [u0, u1, u2, u3] := by
      rw [hm0]; exact fun h => h.2 (hball hp.1)
    have H1 : p ∉ mcell 1 V [u0, u1, u2, u3] := by
      rw [hm1]; unfold mcell1; rw [if_neg (not_le.2 c3)]; exact fun h => h
    have H2 : p ∉ mcell 2 V [u0, u1, u2, u3] := by
      rw [hm2]; unfold mcell2; rw [if_neg (fun h => absurd h.2 (not_le.2 c3))]; exact fun h => h
    have H3 : p ∉ mcell 3 V [u0, u1, u2, u3] := by
      rw [hm3]; unfold mcell3; rw [if_neg (fun h => absurd h.2 (not_le.2 c3))]; exact fun h => h
    have h4 : ∀ k, k ≤ 4 → p ∈ mcell k V [u0, u1, u2, u3] → k = 4 := by
      intro k hk hpk
      interval_cases k
      · exact absurd hpk H0
      · exact absurd hpk H1
      · exact absurd hpk H2
      · exact absurd hpk H3
      · rfl
    rw [h4 i hi hpi, h4 j hj hpj]
  have c3' : √2 ≤ hl [u0, u1, u2, u3] := not_lt.1 c3
  have c2c1 : hl [u0, u1, u2] < √2 → hl [u0, u1] < √2 := by
    intro c2
    obtain ⟨-, -, -, hd, -, -⟩ := om_facts hP hb c2
    obtain ⟨-, t1, -, -, -, -, -, -, -, -⟩ := tower hb
    have := hl_le_dist (V := V) (l := [u0, u1]) (fun v hv => hV v (by
      have : v ∈ [u0, u1] := hv
      simp at this ⊢
      tauto)) t1 (u0 := u0) (by simp)
    exact this.trans_lt hd
  have H4 : ∀ p, p ∉ mcell 4 V [u0, u1, u2, u3] := by
    intro p
    rw [hm4]; unfold mcell4; rw [if_neg c3]; exact fun h => h
  by_cases c1 : hl (truncateSimplex 1 [u0, u1, u2, u3]) < √2
  swap
  · -- only the first two cells
    refine fin (sphere u0 √2) (Measure.addHaar_sphere volume u0 √2)
      fun p hp i j hi hj hpi hpj => ?_
    have H0 : p ∈ mcell 0 V [u0, u1, u2, u3] → ¬ dist p u0 ≤ √2 := by
      rw [hm0]
      intro h hD
      have h1 : ¬ dist p u0 < √2 := fun hh => h.2 (mem_ball.2 hh)
      have h2 : dist p u0 ≠ √2 := fun hh => hp.2 (mem_sphere.2 hh)
      exact h1 (lt_of_le_of_ne hD h2)
    have H1 : p ∈ mcell 1 V [u0, u1, u2, u3] → dist p u0 ≤ √2 := by
      rw [hm1]; unfold mcell1; rw [if_pos c3']
      intro h
      exact mem_closedBall.1 h.1.2
    have H2 : p ∉ mcell 2 V [u0, u1, u2, u3] := by
      rw [hm2]; unfold mcell2; rw [if_neg (fun h => c1 h.1)]; exact fun h => h
    have H3 : p ∉ mcell 3 V [u0, u1, u2, u3] := by
      rw [hm3]; unfold mcell3
      rw [if_neg (fun h => c1 (by rw [ht1]; exact c2c1 (by rw [← ht2]; exact h.1)))]
      exact fun h => h
    have H4' := H4 p
    exact unique_of (P := fun i => p ∈ mcell i V [u0, u1, u2, u3]) (D := dist p u0 ≤ √2) (K := False) (A := True)
      H0 (fun h => ⟨H1 h, fun h' => h'⟩) (fun h => absurd h H2) (fun h => absurd h H3)
      H4' hi hj hpi hpj
  -- the general case
  have c1' : hl [u0, u1] < √2 := by rw [← ht1]; exact c1
  have ha : hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 = dist u0 u1 / 2 / √2 := by
    rw [ht1, hl_pair]
  have hne := barV_ne hP hb
  have ha0 : 0 ≤ hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 := by rw [ha]; positivity
  have ha1 : hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 < 1 := (div_lt_one h2pos).2 c1
  set a := hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 with hadef
  set m := mxi V [u0, u1, u2, u3] with hmdef
  set n := cross (u1 - u0) (m - u0) with hndef
  have hn1 : inner ℝ n u1 = inner ℝ n u0 := by
    have := cross_inner_left (u1 - u0) (m - u0)
    rw [inner_sub_right] at this
    linarith
  have hnm : inner ℝ n m = inner ℝ n u0 := by
    have := cross_inner_right (u1 - u0) (m - u0)
    rw [inner_sub_right] at this
    linarith
  refine fin (sphere u0 √2 ∪ (rconeGe u0 u1 a \ rconeGt u0 u1 a) ∪
      (if n ≠ 0 then {x : Space | inner ℝ n x = inner ℝ n u0} else ∅)) ?_
      fun p hp i j hi hj hpi hpj => ?_
  · show volume _ = 0
    rw [measure_union_null_iff, measure_union_null_iff]
    refine ⟨⟨Measure.addHaar_sphere volume u0 √2, rcone_surface_null hne ha0 ha1⟩, ?_⟩
    split_ifs with hn
    · exact plane_null hn _
    · exact measure_empty
  have hsph : p ∉ sphere u0 √2 := fun h => hp.2 (Or.inl (Or.inl h))
  have hsurf : p ∉ rconeGe u0 u1 a \ rconeGt u0 u1 a := fun h => hp.2 (Or.inl (Or.inr h))
  have hpl : p ∉ (if n ≠ 0 then {x : Space | inner ℝ n x = inner ℝ n u0} else ∅) :=
    fun h => hp.2 (Or.inr h)
  have hvor := rogers_subset_voronoiClosed hb hp.1
  have hd1 : dist p u0 ≤ dist p u1 := hvor u1 (hV u1 (by simp))
  have hd2 : dist p u0 ≤ dist p u2 := hvor u2 (hV u2 (by simp))
  have H0 : p ∈ mcell 0 V [u0, u1, u2, u3] → ¬ dist p u0 ≤ √2 := by
    rw [hm0]
    intro h hD
    have h1 : ¬ dist p u0 < √2 := fun hh => h.2 (mem_ball.2 hh)
    have h2 : dist p u0 ≠ √2 := fun hh => hsph (mem_sphere.2 hh)
    exact h1 (lt_of_le_of_ne hD h2)
  have H1 : p ∈ mcell 1 V [u0, u1, u2, u3] → dist p u0 ≤ √2 ∧ p ∉ rconeGe u0 u1 a := by
    rw [hm1]; unfold mcell1; rw [if_pos c3']
    intro h
    exact ⟨mem_closedBall.1 h.1.2, fun hK => hsurf ⟨hK, h.2⟩⟩
  have H2 : p ∈ mcell 2 V [u0, u1, u2, u3] → dist p u0 ≤ √2 ∧ p ∈ rconeGe u0 u1 a ∧
      p ∈ affGe {u0, u1} {m, om3 V u0 u1 u2 u3} := by
    rw [hm2]; unfold mcell2; rw [if_pos ⟨c1, c3'⟩]
    intro h
    have hK : p ∈ rconeGe u0 u1 a := h.1.1
    have hA : p ∈ affGe {u0, u1} {m, omegaListN V [u0, u1, u2, u3] 3} := h.2
    rw [e3] at hA
    exact ⟨rcone_ball hne (by rw [← ha]; exact hK) hd1, hK, hA⟩
  have H3 : p ∈ mcell 3 V [u0, u1, u2, u3] → dist p u0 ≤ √2 ∧ p ∈ rconeGe u0 u1 a ∧
      p ∉ affGe {u0, u1} {m, om3 V u0 u1 u2 u3} := by
    rw [hm3]; unfold mcell3
    intro h
    by_cases c2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < √2
    swap
    · rw [if_neg (fun hh => c2 hh.1)] at h
      exact h.elim
    rw [if_pos ⟨c2, c3'⟩, ht2] at h
    have hset : ({v | v ∈ [u0, u1, u2]} ∪ {m} : Set Space) = {u0, u1, u2, m} := by
      ext v; simp; tauto
    rw [hset] at h
    have c2' : hl [u0, u1, u2] < √2 := by rw [← ht2]; exact c2
    obtain ⟨dm0, dm1, dm2, hmseg, hmne⟩ := mxi_facts hP hb c2' c3'
    obtain ⟨-, hω2, q1, l1, q2, l2⟩ := om_facts hP hb c2'
    have hD := tetra_ball dm0 dm1 dm2 h hd1 hd2
    have hn : n ≠ 0 := by
      have hE : 0 < ‖u1 - u0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
      have hE2 : (‖u1 - u0‖ / 2) ^ 2 < 2 := by
        have h1 : ‖u1 - u0‖ / 2 < √2 := by
          rw [hl_pair, dist_comm, dist_eq_norm] at c1'
          exact c1'
        have := pow_lt_pow_left₀ h1 (by positivity) (two_ne_zero)
        rwa [Real.sq_sqrt (by norm_num)] at this
      have hkk : inner ℝ (m - u0) (m - u0) = 2 := by
        rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dm0, Real.sq_sqrt (by norm_num)]
      have hk : inner ℝ (u1 - u0) (m - u0) = ‖u1 - u0‖ ^ 2 / 2 := by
        have h1 : dist m u1 = dist m u0 := by rw [dm1, dm0]
        rw [dist_eq_norm, dist_eq_norm, show m - u1 = (m - u0) - (u1 - u0) by abel] at h1
        have hN := norm_sub_sq_real (m - u0) (u1 - u0)
        rw [h1, real_inner_comm] at hN
        linarith
      have hpos := mul_pos (pow_pos hE 2) (by linarith : 0 < 2 - (‖u1 - u0‖ / 2) ^ 2)
      apply cross_ne_zero_of
      rw [real_inner_self_eq_norm_sq, hkk, hk]
      intro heq
      nlinarith
    have nA : p ∉ affGe {u0, u1} {m, om3 V u0 u1 u2 u3} := by
      intro hA
      have := plane_sep hn1 hnm hω2 hmseg hmne h hA
      exact hpl (by rw [if_pos hn]; exact this)
    refine ⟨hD, ?_, nA⟩
    rcases rogers_split hP hb c2' c3' hp.1 with h4 | h4
    · refine convexHull_min ?_ (convex_rconeGe u0 u1 ha0) h4
      intro y hy
      rw [ha]
      rcases hy with rfl | rfl | rfl | rfl
      · simp [rconeGe]
      · exact mem_rcone_of_equidist q1 l1.le
      · exact mem_rcone_of_equidist q2 l2.le
      · exact mem_rcone_of_equidist (by rw [dm0, dm1]) dm0.le
    · exact absurd h4 nA
  have H4' := H4 p
  exact unique_of (P := fun i => p ∈ mcell i V [u0, u1, u2, u3]) H0 H1 H2 H3 H4' hi hj hpi hpj

end Kepler.Sample
