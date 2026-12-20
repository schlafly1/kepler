/-
The first half of the main statement, stage 12: the Marchal cells of a list cover its Rogers
simplex (`packing/SLTSTLO.hl`: `SLTSTLO1`; `packing/EMNWUUS.hl`: `MXI_EXISTS`;
`packing/Rogers.hl`: `XNHPWAB2`, `WAUFCHE1`).

* `isCC_mem_convexHull`, `omegaListN_mem_convexHull` ([XNHPWAB2]): when `hl ul < √2`, the points
  `omega_list_n V ul j` are in the convex hull of the first `j + 1` points of `ul`;
* `hl_le_dist` ([WAUFCHE1]): `hl ul ≤ dist y u0` for `y` in `voronoi_list V ul`;
* `mxi_mem` ([MXI_EXISTS]): `mxi V ul` is on the segment from `ω2` to `ω3`, at distance `√2`
  from the first point;
* `rcone_swap`: a point of the cone at `u0` towards `u1` that is not nearer to `u1` than to `u0`
  is in the cone at `u1` towards `u0`;
* `convexHull_subset_affGe`;
* `SLTSTLO1`: a point of `rogers V ul` is in `mcell i V ul` for some `i ≤ 4`.
The proofs are not Flyspeck's.
-/
import KeplerSample.Duunhor

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The circumcenter of a finite part of a packing with circumradius less than `√2` is in the
convex hull. -/
theorem isCC_mem_convexHull {V S : Set Space} (hV : Packing V) (hS : S ⊆ V) (hfin : S.Finite)
    {c : Space} {R : ℝ} (h : IsCC S c R) (hR : R ^ 2 < 2) : c ∈ convexHull ℝ S := by
  have := hfin.fintype
  have hc := h.1
  rw [← Subtype.range_coe (s := S)] at hc
  obtain ⟨l, hl, hcl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hl] at hcl
  have hx : ∑ i : S, l i • ((i : Space) - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl, one_smul]
    rw [← hcl]; exact sub_self c
  have hRR : ∀ i : S, ‖(i : Space) - c‖ = R := fun i => by
    rw [← dist_eq_norm, dist_comm]; exact h.2 i i.2
  have hneg : ∀ i j : S, i ≠ j → inner ℝ ((i : Space) - c) ((j : Space) - c) < 0 := by
    intro i j hij
    have hd : 2 ≤ dist (i : Space) j := hV i (hS i.2) j (hS j.2) (fun e => hij (Subtype.ext e))
    have h4 : 4 ≤ dist (i : Space) j ^ 2 := by nlinarith
    have : dist (i : Space) j ^ 2 =
        R ^ 2 - 2 * inner ℝ ((i : Space) - c) ((j : Space) - c) + R ^ 2 := by
      rw [dist_eq_norm, show (i : Space) - j = ((i : Space) - c) - ((j : Space) - c) by abel,
        norm_sub_sq_real, hRR, hRR]
    linarith
  have hpos := weights_nonneg (fun i : S => (i : Space) - c) l hl hx hneg
  have hsum : (∑ i : S, l i • (i : Space)) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun i _ => hpos i) hl
      (fun i _ => subset_convexHull ℝ S i.2)
  have e : c = ∑ i : S, l i • (i : Space) := hcl
  rw [e]; exact hsum

/-- [XNHPWAB2], for every initial part, with the distance to the first point. -/
theorem omegaListN_mem_convexHull {V : Set Space} {k : ℕ} {l : List Space} (hP : Packing V)
    (hb : BarV V k l) (hh : hl l < √2) {j : ℕ} (hj : j ≤ k) :
    omegaListN V l j ∈ convexHull ℝ {v | v ∈ l.take (j + 1)} ∧
      dist (omegaListN V l j) l.headI ^ 2 < 2 := by
  obtain ⟨c, R, hc⟩ := isCC_take hb hj
  have e := omegaListN_eq hP hb hh j hj c R hc
  obtain ⟨h0, h2⟩ := small hb hh hj hc
  rw [e]
  refine ⟨isCC_mem_convexHull hP (fun v hv => hb.subset (List.mem_of_mem_take hv))
    (take_finite j) hc h2, ?_⟩
  have hmem : l.headI ∈ {v | v ∈ l.take (j + 1)} := by
    cases l with
    | nil => have := hb.1; simp at this
    | cons a t => simp
  rw [hc.2 _ hmem]; exact h2

/-- [WAUFCHE1]. -/
theorem hl_le_dist {V : Set Space} {l : List Space} (hsub : {v | v ∈ l} ⊆ V) {y : Space}
    (hy : y ∈ voronoiList V l) {u0 : Space} (hu0 : u0 ∈ l) : hl l ≤ dist y u0 := by
  have heq := equidist_of_mem_voronoiList hsub hy hu0
  obtain ⟨c, R, hc⟩ := exists_isCC (S := {v | v ∈ l}) hu0 heq
  have hR : hl l = R := hc.radV_eq ⟨u0, hu0⟩
  have hR0 := hc.nonneg ⟨u0, hu0⟩
  have h1 := hc.dist_sq heq (subset_affineSpan ℝ _ hu0)
  have h2 : dist c u0 = R := hc.2 u0 hu0
  rw [h2] at h1
  rw [hR]
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg (dist y c), dist_nonneg (x := y) (y := u0)]

theorem omega_explicit3 (V : Set Space) (u0 u1 u2 : Space) :
    omegaListN V [u0, u1, u2] 1 = om1 V u0 u1 ∧ omegaListN V [u0, u1, u2] 2 = om2 V u0 u1 u2 := by
  have e1 : omegaListN V [u0, u1, u2] 1 = om1 V u0 u1 := by
    show closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2])) u0 = _
    rw [truncateSimplex_eq_take (by simp)]
    rfl
  refine ⟨e1, ?_⟩
  show closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2]))
    (omegaListN V [u0, u1, u2] 1) = _
  rw [e1, truncateSimplex_eq_take (by simp)]
  rfl

theorem omega_explicit2 (V : Set Space) (u0 u1 : Space) :
    omegaListN V [u0, u1] 1 = om1 V u0 u1 := by
  show closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) u0 = _
  rw [truncateSimplex_eq_take (by simp)]
  rfl

/-- [MXI_EXISTS]. -/
theorem mxi_mem {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h2 : hl [u0, u1, u2] < √2)
    (h3 : √2 ≤ hl [u0, u1, u2, u3]) :
    mxi V [u0, u1, u2, u3] ∈ segment ℝ (om2 V u0 u1 u2) (om3 V u0 u1 u2 u3) ∧
      dist (mxi V [u0, u1, u2, u3]) u0 = √2 := by
  obtain ⟨e0, e1, e2, e3⟩ := omega_explicit V u0 u1 u2 u3
  have ht : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have hb2 : BarV V 2 [u0, u1, u2] := hb.of_prefix ⟨[u3], rfl⟩ rfl
  have hd2 : dist (om2 V u0 u1 u2) u0 < √2 := by
    have := (omegaListN_mem_convexHull hP hb2 h2 (j := 2) le_rfl).2
    rw [(omega_explicit3 V u0 u1 u2).2] at this
    exact (Real.lt_sqrt dist_nonneg).2 this
  have hd3 : √2 ≤ dist (om3 V u0 u1 u2 u3) u0 :=
    h3.trans (hl_le_dist hb.subset (tower hb).2.2.2.1 (by simp))
  have hex : ∃ p, p ∈ convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2,
      omegaListN V [u0, u1, u2, u3] 3} ∧ dist p ([u0, u1, u2, u3] : List Space).headI = √2 := by
    rw [e2, e3, convexHull_pair]
    have hcont : Continuous fun θ : ℝ =>
        dist (om2 V u0 u1 u2 + θ • (om3 V u0 u1 u2 u3 - om2 V u0 u1 u2)) u0 := by fun_prop
    have hivt := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn
    have hmem : √2 ∈ Icc (dist (om2 V u0 u1 u2 + (0 : ℝ) • (om3 V u0 u1 u2 u3 - om2 V u0 u1 u2)) u0)
        (dist (om2 V u0 u1 u2 + (1 : ℝ) • (om3 V u0 u1 u2 u3 - om2 V u0 u1 u2)) u0) := by
      constructor
      · simpa using hd2.le
      · simpa using hd3
    obtain ⟨θ, hθ, hθe⟩ := hivt hmem
    refine ⟨_, ?_, hθe⟩
    rw [segment_eq_image']
    exact ⟨θ, hθ, rfl⟩
  have hspec := Classical.epsilon_spec hex
  have hm : mxi V [u0, u1, u2, u3] = Classical.epsilon (fun p =>
      p ∈ convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
        dist p ([u0, u1, u2, u3] : List Space).headI = √2) := by
    unfold mxi
    rw [if_neg (by rw [ht]; exact not_le.2 h2)]
  rw [hm]
  have hset : convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} =
      segment ℝ (om2 V u0 u1 u2) (om3 V u0 u1 u2 u3) := by rw [e2, e3, convexHull_pair]
  exact ⟨(Set.ext_iff.1 hset _).1 hspec.1, hspec.2⟩

/-- The cone `rcone_gt v w h` is empty for `h ≥ 1`. -/
theorem not_mem_rconeGt {v w x : Space} {h : ℝ} (hh : 1 ≤ h) : x ∉ rconeGt v w h := by
  intro hx
  simp only [rconeGt, mem_setOf_eq, gt_iff_lt] at hx
  have h1 := real_inner_le_norm (x - v) (w - v)
  rw [dist_eq_norm, dist_eq_norm] at hx
  have h2 : ‖x - v‖ * ‖w - v‖ ≤ ‖x - v‖ * ‖w - v‖ * h :=
    le_mul_of_one_le_right (by positivity) hh
  linarith

/-- A point of the cone at `u0` towards `u1` that is not nearer to `u1` is in the cone at `u1`
towards `u0`. -/
theorem rcone_swap {u0 u1 x : Space} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : x ∈ rconeGt u0 u1 a) (hd : dist x u0 ≤ dist x u1) : x ∈ rconeGe u1 u0 a := by
  simp only [rconeGt, rconeGe, mem_setOf_eq, gt_iff_lt, ge_iff_le] at hx ⊢
  rw [dist_eq_norm, dist_eq_norm] at hx hd ⊢
  set q := x - u0 with hq
  set e := u1 - u0 with he
  have e1 : x - u1 = q - e := by rw [hq, he]; abel
  have e2 : u0 - u1 = -e := by rw [he]; abel
  rw [e1] at hd ⊢
  rw [e2, norm_neg, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
  set I := inner ℝ q e with hI
  have hN : ‖q - e‖ ^ 2 = ‖q‖ ^ 2 - 2 * I + ‖e‖ ^ 2 := norm_sub_sq_real q e
  have hI2 : 2 * I ≤ ‖e‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg q) hd 2
    linarith
  have hlhs : 0 ≤ ‖q‖ * ‖e‖ * a := by positivity
  have hI0 : 0 < I := lt_of_le_of_lt hlhs hx
  have hsq1 : (‖q‖ * ‖e‖ * a) ^ 2 < I ^ 2 := pow_lt_pow_left₀ hx hlhs (by norm_num)
  have hint : 0 ≤ ‖e‖ ^ 2 * (‖e‖ ^ 2 - 2 * I) * (1 - a ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by nlinarith)
  have hsq : (‖q - e‖ * ‖e‖ * a) ^ 2 ≤ (-(I - ‖e‖ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, hN]
    rw [mul_pow, mul_pow] at hsq1
    nlinarith
  exact (sq_le_sq₀ (by positivity) (by linarith)).1 hsq

theorem mem_affGe_of_mem_union {s t : Set Space} {u : Space} (hu : u ∈ s ∪ t) :
    u ∈ affGe s t := by
  classical
  refine ⟨fun w => if w = u then 1 else 0, ?_, ?_, ?_⟩
  · rw [finsum_eq_single _ u]
    · simp [hu]
    · intro x hx; simp [hx]
  · intro w _
    show (0 : ℝ) ≤ if w = u then 1 else 0
    split_ifs <;> norm_num
  · rw [finsum_eq_single _ u]
    · simp [hu]
    · intro x hx; simp [hx]

theorem convex_affGe {s t : Set Space} (hfin : (s ∪ t).Finite) : Convex ℝ (affGe s t) := by
  rintro x ⟨f, rfl, hf, hf1⟩ y ⟨g, rfl, hg, hg1⟩ a b ha hb hab
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hf1 hg1
  refine ⟨fun w => a * f w + b * g w, ?_,
    fun w hw => add_nonneg (mul_nonneg ha (hf w hw)) (mul_nonneg hb (hg w hw)), ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [add_smul, mul_smul, mul_smul]
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hf1, hg1]
    linarith

theorem convexHull_subset_affGe {s t : Set Space} (hfin : (s ∪ t).Finite) :
    convexHull ℝ (s ∪ t) ⊆ affGe s t :=
  convexHull_min (fun _ hu => mem_affGe_of_mem_union hu) (convex_affGe hfin)

theorem segment_split {a b m q : Space} (hm : m ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) :
    q ∈ segment ℝ a m ∨ q ∈ segment ℝ m b := by
  rw [segment_eq_image'] at hm hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hm
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hq
  dsimp only
  rcases le_total θ t with h | h
  · left
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · have : θ = 0 := le_antisymm h h0
      subst this
      simp [left_mem_segment]
    · rw [segment_eq_image']
      refine ⟨θ / t, ⟨by positivity, (div_le_one htp).2 h⟩, ?_⟩
      dsimp only
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ htp.ne']
  · right
    rcases eq_or_lt_of_le ht1 with rfl | htp
    · have : θ = 1 := le_antisymm h1 h
      subst this
      simp [left_mem_segment]
    · rw [segment_eq_image']
      refine ⟨(θ - t) / (1 - t), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      dsimp only
      have e : b - (a + t • (b - a)) = (1 - t) • (b - a) := by
        rw [sub_smul, one_smul]; abel
      rw [e, smul_smul, div_mul_cancel₀ _ (by linarith : (1 - t) ≠ 0), add_assoc, ← add_smul]
      congr 2
      ring

set_option maxHeartbeats 1600000 in
/-- Lemma [SLTSTLO1]: the cells of a list cover its Rogers simplex. -/
theorem SLTSTLO1 {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul)
    {p : Space} (hp : p ∈ rogers V ul) : ∃ i, i ≤ 4 ∧ p ∈ mcell i V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  obtain ⟨e0, e1, e2, e3⟩ := omega_explicit V u0 u1 u2 u3
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  have ht1 : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have ht2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have hb1 : BarV V 1 [u0, u1] := hb.of_prefix ⟨[u2, u3], rfl⟩ rfl
  have hb2 : BarV V 2 [u0, u1, u2] := hb.of_prefix ⟨[u3], rfl⟩ rfl
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hpr := hp
  rw [rogers_explicit] at hpr
  by_cases c3 : hl [u0, u1, u2, u3] < √2
  · -- the simplex
    refine ⟨4, le_rfl, ?_⟩
    rw [mcell_ge_four le_rfl]
    unfold mcell4
    rw [if_pos c3]
    refine convexHull_min ?_ (convex_convexHull ℝ _) hpr
    have hm : ∀ j, j ≤ 3 → omegaListN V [u0, u1, u2, u3] j ∈
        convexHull ℝ {v | v ∈ [u0, u1, u2, u3]} := fun j hj =>
      convexHull_mono (fun v hv => List.mem_of_mem_take hv)
        (omegaListN_mem_convexHull hP hb c3 hj).1
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · rw [← e1]; exact hm 1 (by norm_num)
    · rw [← e2]; exact hm 2 (by norm_num)
    · rw [← e3]; exact hm 3 (by norm_num)
  have c3' : √2 ≤ hl [u0, u1, u2, u3] := not_lt.1 c3
  by_cases c0 : p ∈ ball u0 √2
  swap
  · refine ⟨0, by norm_num, ?_⟩
    have : mcell 0 V [u0, u1, u2, u3] = mcell0 V [u0, u1, u2, u3] := by simp [mcell]
    rw [this]
    exact ⟨hp, c0⟩
  by_cases cc : p ∈ rconeGt u0 u1 (hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2)
  swap
  · refine ⟨1, by norm_num, ?_⟩
    have : mcell 1 V [u0, u1, u2, u3] = mcell1 V [u0, u1, u2, u3] := by simp [mcell]
    rw [this]
    unfold mcell1
    rw [if_pos c3']
    exact ⟨⟨hp, ball_subset_closedBall c0⟩, cc⟩
  -- the point is in the cone
  have c1 : hl (truncateSimplex 1 [u0, u1, u2, u3]) < √2 := by
    by_contra hge
    exact not_mem_rconeGt ((one_le_div h2pos).2 (not_lt.1 hge)) cc
  have ha0 : 0 ≤ hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 := by
    rw [ht1, hl_pair]
    positivity
  have ha1 : hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 < 1 := (div_lt_one h2pos).2 c1
  have hvor := rogers_subset_voronoiClosed hb hp
  have hdle : dist p u0 ≤ dist p u1 := hvor u1 (hV u1 (by simp))
  have hcone1 : p ∈ rconeGe u0 u1 (hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2) := by
    have := cc
    simp only [rconeGt, rconeGe, mem_setOf_eq, gt_iff_lt, ge_iff_le] at this ⊢
    exact this.le
  have hcone2 := rcone_swap ha0 ha1 cc hdle
  have hom1 : om1 V u0 u1 ∈ convexHull ℝ ({u0, u1} : Set Space) := by
    have := (omegaListN_mem_convexHull hP hb1 (by rw [← ht1]; exact c1) (j := 1) le_rfl).1
    rw [omega_explicit2] at this
    have e : {v : Space | v ∈ ([u0, u1] : List Space).take (1 + 1)} = {u0, u1} := by
      ext v; simp
    rwa [e] at this
  have hsplit : ({u0, om1 V u0 u1, om2 V u0 u1 u2, om3 V u0 u1 u2 u3} : Set Space) =
      {u0, om1 V u0 u1} ∪ {om2 V u0 u1 u2, om3 V u0 u1 u2 u3} := by
    ext v; simp only [mem_insert_iff, mem_singleton_iff, mem_union]; tauto
  have hfinU : ∀ a b : Space, (({u0, u1} : Set Space) ∪ {a, b}).Finite := fun a b =>
    (Set.toFinite _)
  have hA : ∀ T : Set Space, u0 ∈ convexHull ℝ T → u1 ∈ convexHull ℝ T →
      convexHull ℝ ({u0, om1 V u0 u1} : Set Space) ⊆ convexHull ℝ T := by
    intro T h0 h1
    refine convexHull_min ?_ (convex_convexHull ℝ T)
    intro x hx
    rcases hx with rfl | rfl
    · exact h0
    · exact convexHull_min (by
        intro y hy
        rcases hy with rfl | rfl
        · exact h0
        · exact h1) (convex_convexHull ℝ T) hom1
  have hmc2 : mcell 2 V [u0, u1, u2, u3] = mcell2 V [u0, u1, u2, u3] := by simp [mcell]
  by_cases c2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < √2
  swap
  · -- `mxi` is `ω2`
    refine ⟨2, by norm_num, ?_⟩
    rw [hmc2]
    unfold mcell2
    rw [if_pos ⟨c1, c3'⟩]
    refine ⟨⟨hcone1, hcone2⟩, ?_⟩
    have hmxi : mxi V [u0, u1, u2, u3] = om2 V u0 u1 u2 := by
      unfold mxi
      rw [if_pos (not_lt.1 c2), e2]
    show p ∈ affGe {u0, u1} {mxi V [u0, u1, u2, u3], omegaListN V [u0, u1, u2, u3] 3}
    rw [hmxi, e3]
    refine convexHull_subset_affGe (hfinU _ _) ?_
    refine convexHull_min ?_ (convex_convexHull ℝ _) hpr
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact convexHull_mono subset_union_left hom1
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
  · -- `mxi` is between `ω2` and `ω3`
    have c2' : hl [u0, u1, u2] < √2 := by rw [← ht2]; exact c2
    obtain ⟨hmseg, -⟩ := mxi_mem hP hb c2' c3'
    set m := mxi V [u0, u1, u2, u3] with hmdef
    rw [hsplit, convexHull_union ⟨u0, by simp⟩ ⟨om2 V u0 u1 u2, by simp⟩, mem_convexJoin] at hpr
    obtain ⟨a, haA, q, hq, hpaq⟩ := hpr
    rw [convexHull_pair] at hq
    rcases segment_split hmseg hq with hq1 | hq2
    · -- in `mcell3`
      refine ⟨3, by norm_num, ?_⟩
      have : mcell 3 V [u0, u1, u2, u3] = mcell3 V [u0, u1, u2, u3] := by simp [mcell]
      rw [this]
      unfold mcell3
      rw [if_pos ⟨c2, c3'⟩, ht2]
      set T : Set Space := {v | v ∈ [u0, u1, u2]} ∪ {m} with hT
      have hc := convex_convexHull ℝ T
      have t0 : u0 ∈ convexHull ℝ T := subset_convexHull ℝ _ (Or.inl (by simp))
      have t1 : u1 ∈ convexHull ℝ T := subset_convexHull ℝ _ (Or.inl (by simp))
      have tm : m ∈ convexHull ℝ T := subset_convexHull ℝ _ (Or.inr rfl)
      have to2 : om2 V u0 u1 u2 ∈ convexHull ℝ T := by
        have := (omegaListN_mem_convexHull hP hb2 c2' (j := 2) le_rfl).1
        rw [(omega_explicit3 V u0 u1 u2).2] at this
        exact convexHull_mono (fun v hv => Or.inl (List.mem_of_mem_take hv)) this
      exact hc.segment_subset (hA T t0 t1 haA) (hc.segment_subset to2 tm hq1) hpaq
    · -- in `mcell2`
      refine ⟨2, by norm_num, ?_⟩
      rw [hmc2]
      unfold mcell2
      rw [if_pos ⟨c1, c3'⟩]
      refine ⟨⟨hcone1, hcone2⟩, ?_⟩
      show p ∈ affGe {u0, u1} {m, omegaListN V [u0, u1, u2, u3] 3}
      rw [e3]
      refine convexHull_subset_affGe (hfinU _ _) ?_
      set U : Set Space := {u0, u1} ∪ {m, om3 V u0 u1 u2 u3} with hU
      have hc := convex_convexHull ℝ U
      have t0 : u0 ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
      have t1 : u1 ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
      have tm : m ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
      have t3 : om3 V u0 u1 u2 u3 ∈ convexHull ℝ U := subset_convexHull ℝ _ (by simp [hU])
      exact hc.segment_subset (hA U t0 t1 haA) (hc.segment_subset tm t3 hq2) hpaq

end Kepler.Sample
