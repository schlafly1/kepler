/-
The first half of the main statement, stage 20: `TSKAJXY` for the null cells, the 0-cells and
the 1-cells (`packing/TSKAJXY3.hl`: `GAMMAX_NULLSET`, `GAMMAX_MCELL1`, `MCELL1_RADIAL`,
`MCELL1_VOL`, `HJKDESR1a_1cell`, `TSKAJXY_1`).

* `gammaX_null`: `gammaX` of a null cell is `0`;
* `gammaX_zero_cell`: `gammaX` of a 0-cell is its volume, so `≥ 0`;
* `radial_cone_conic`, `mcell1_radial`: a 1-cell is radial at its vertex, with the radius `√2`;
* `mcell1_sol`: `sol u X = 3 vol X / √2 ^ 3` for a 1-cell `X` at `u`;
* `mm1_lt`: `mm1 < 7 / 5`;
* `gammaX_one_cell`: `gammaX` of a 1-cell is `≥ 0`;
* `TSKAJXY_of_234`: `TSKAJXY_statement` from the same statement for the cells `mcell k V ul`,
  `2 ≤ k ≤ 4`, that are not null (`TSKAJXY_234`).
-/
import KeplerSample.SumGamma

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem edgeSum_of_edgeX_empty {V X : Set Space} (h : edgeX V X = ∅) :
    edgeSum V X lmfun = 0 := by
  rw [edgeSum_def, h, finsum_mem_empty]

theorem edgeX_empty_of_sub {V X : Set Space} {u : Space} (h : VX V X ⊆ {u}) :
    edgeX V X = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun e he => ?_
  obtain ⟨a, b, ha, hb, hab, -⟩ := he
  exact hab ((mem_singleton_iff.1 (h ha)).trans (mem_singleton_iff.1 (h hb)).symm)

/-- `GAMMAX_NULLSET`. -/
theorem gammaX_null {V X : Set Space} (hn : NullSet X) : gammaX V X lmfun = 0 := by
  have hVX : VX V X = ∅ := by
    unfold VX
    rw [if_pos hn]
  have hE : edgeX V X = ∅ := edgeX_empty_of_sub (u := 0) (by rw [hVX]; exact empty_subset _)
  have hv : vol X = 0 := by
    unfold vol
    rw [show volume X = 0 from hn]
    rfl
  unfold gammaX totalSolid
  rw [hVX, finsum_mem_empty, edgeSum_of_edgeX_empty hE, hv]
  ring

theorem gammaX_zero_cell {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul)
    (hn : ¬ NullSet (mcell 0 V ul)) : 0 ≤ gammaX V (mcell 0 V ul) lmfun := by
  have hX : mcell 0 V ul ∈ mcellSet V := ⟨0, ul, rfl, hb⟩
  have hVX : VX V (mcell 0 V ul) = ∅ := by
    rw [VX_eq hP hX hn]
    refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
    have := (mem_V_mcell hP hb (by norm_num) hw.1 hw.2).1
    omega
  have hE : edgeX V (mcell 0 V ul) = ∅ :=
    edgeX_empty_of_sub (u := 0) (by rw [hVX]; exact empty_subset _)
  have hv : 0 ≤ vol (mcell 0 V ul) := ENNReal.toReal_nonneg
  unfold gammaX totalSolid
  rw [hVX, finsum_mem_empty, edgeSum_of_edgeX_empty hE]
  linarith

/-- A cone from `u`, cut by a set that is conic at `u`, is radial at `u` as far as the points
of its base. -/
theorem radial_cone_conic {u : Space} {T K : Set Space} {ε : ℝ} (hK : ConicAt u K)
    (hT : ∀ p ∈ T, p ∈ K → ε ≤ dist p u) :
    radial ε u (convexJoin ℝ {u} T ∩ K ∩ ball u ε) := by
  refine ⟨inter_subset_right, fun w hw t ht htw => ⟨⟨?_, hK w t ht hw.1.2⟩, ?_⟩⟩
  · obtain ⟨a, ha, p, hp, hseg⟩ := mem_convexJoin.1 hw.1.1
    rw [mem_singleton_iff.1 ha, segment_eq_image'] at hseg
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hseg
    have hw' : w = s • (p - u) := by
      have : u + s • (p - u) = u + w := hs
      exact (add_left_cancel this).symm
    rcases hs0.eq_or_lt with h0 | hpos
    · have hw0 : w = 0 := by rw [hw', ← h0, zero_smul]
      have hmem := hw.1.1
      rw [hw0] at hmem
      rw [hw0, smul_zero]
      exact hmem
    · have hpK : p ∈ K := by
        have := hK w s⁻¹ (inv_pos.2 hpos) hw.1.2
        rwa [hw', smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, add_sub_cancel] at this
      refine mem_convexJoin.2 ⟨u, rfl, p, hp, ?_⟩
      rw [segment_eq_image']
      have hts : t * s ≤ 1 := by
        by_contra hcon
        push Not at hcon
        have h1 := hT p hp hpK
        rw [dist_eq_norm] at h1
        rw [hw', norm_smul, Real.norm_of_nonneg hs0] at htw
        have := mul_le_mul_of_nonneg_right hcon.le (norm_nonneg (p - u))
        linarith
      refine ⟨t * s, ⟨mul_nonneg ht.le hs0, hts⟩, ?_⟩
      show u + (t * s) • (p - u) = u + t • w
      rw [hw', smul_smul]
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact htw

set_option maxHeartbeats 800000 in
/-- `MCELL1_RADIAL`: a 1-cell is radial at its vertex, with the radius `√2`. -/
theorem mcell1_radial {V : Set Space} (hP : Packing V) {u u1 u2 u3 : Space}
    (hb : BarV V 3 [u, u1, u2, u3]) (hne : (mcell 1 V [u, u1, u2, u3]).Nonempty) :
    radial √2 u (mcell 1 V [u, u1, u2, u3] ∩ ball u √2) ∧
      mcell 1 V [u, u1, u2, u3] ⊆ closedBall u √2 := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hV : ∀ v ∈ [u, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  have hm1 : mcell 1 V [u, u1, u2, u3] = mcell1 V [u, u1, u2, u3] := by simp [mcell]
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
  refine ⟨?_, fun x hx => hx.1.2⟩
  obtain ⟨-, -, -, -, -, t1, -, -, -, -⟩ := tower hb
  have hne01 := barV_ne hP hb
  have hT : ∀ p ∈ convexHull ℝ
      ({om1 V u u1, om2 V u u1 u2, om3 V u u1 u2 u3} : Set Space),
      p ∈ (rconeGt u u1 (hl [u, u1] / √2))ᶜ → √2 ≤ dist p u := by
    intro p hp hpc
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
    have hpc' : ¬ (inner ℝ (p - u) (u1 - u) > dist p u * dist u1 u * (hl [u, u1] / √2)) := hpc
    rw [hl_pair, dist_comm u u1] at hpc'
    have hd : 0 < dist u1 u := dist_pos.2 hne01.symm
    have hin : inner ℝ (p - u) (u1 - u) = dist u1 u ^ 2 / 2 := by
      have h1 : dist p u1 ^ 2 = dist p u ^ 2 := by rw [q]
      rw [dist_eq_norm, dist_eq_norm] at h1
      have e : p - u1 = (p - u) - (u1 - u) := by abel
      have hN := norm_sub_sq_real (p - u) (u1 - u)
      rw [← e] at hN
      rw [dist_eq_norm]
      linarith
    rw [hin] at hpc'
    by_contra hlt
    push Not at hlt
    apply hpc'
    have e2 : dist p u * dist u1 u * (dist u1 u / 2 / √2) =
        dist p u / √2 * (dist u1 u ^ 2 / 2) := by
      field_simp
    rw [e2]
    have h1 : dist p u / √2 < 1 := (div_lt_one h2pos).2 hlt
    have h2 : 0 < dist u1 u ^ 2 / 2 := by positivity
    nlinarith
  have hr := radial_cone_conic (conic_rconeGt u u1 (hl [u, u1] / √2)).compl hT
  have e : ((rogers V [u, u1, u2, u3] ∩ closedBall u √2) \
      rconeGt u u1 (hl [u, u1] / √2)) ∩ ball u √2 =
      convexJoin ℝ {u} (convexHull ℝ
        ({om1 V u u1, om2 V u u1 u2, om3 V u u1 u2 u3} : Set Space)) ∩
        (rconeGt u u1 (hl [u, u1] / √2))ᶜ ∩ ball u √2 := by
    rw [rogers_explicit, convexHull_insert ⟨om1 V u u1, by simp⟩]
    ext x
    constructor
    · rintro ⟨⟨⟨k1, -⟩, k3⟩, hx⟩
      exact ⟨⟨k1, k3⟩, hx⟩
    · rintro ⟨⟨k1, k3⟩, hx⟩
      exact ⟨⟨⟨k1, ball_subset_closedBall hx⟩, k3⟩, hx⟩
  rw [e]
  exact hr

/-- `MCELL1_VOL`: the solid angle of a 1-cell. -/
theorem mcell1_sol {V : Set Space} (hP : Packing V) {u u1 u2 u3 : Space}
    (hb : BarV V 3 [u, u1, u2, u3]) (hne : (mcell 1 V [u, u1, u2, u3]).Nonempty) :
    sol u (mcell 1 V [u, u1, u2, u3]) = 3 * vol (mcell 1 V [u, u1, u2, u3]) / √2 ^ 3 := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨hrad, hcb⟩ := mcell1_radial hP hb hne
  have hsol := sol_spec h2pos ⟨(nullMeasurableSet_mcell 1 V [u, u1, u2, u3]).inter
    measurableSet_ball.nullMeasurableSet,
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne⟩ hrad
  have hvol : holVol (mcell 1 V [u, u1, u2, u3] ∩ ball u √2) =
      vol (mcell 1 V [u, u1, u2, u3]) := by
    unfold holVol vol
    congr 1
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : mcell 1 V [u, u1, u2, u3] ⊆
        (mcell 1 V [u, u1, u2, u3] ∩ ball u √2) ∪ sphere u √2 := by
      intro x hx
      have h1 : dist x u ≤ √2 := mem_closedBall.1 (hcb hx)
      rcases h1.lt_or_eq with h | h
      · exact Or.inl ⟨hx, mem_ball.2 h⟩
      · exact Or.inr (mem_sphere.2 h)
    calc volume (mcell 1 V [u, u1, u2, u3])
        ≤ volume ((mcell 1 V [u, u1, u2, u3] ∩ ball u √2) ∪ sphere u √2) := measure_mono hsub
      _ ≤ volume (mcell 1 V [u, u1, u2, u3] ∩ ball u √2) + volume (sphere u √2) :=
          measure_union_le _ _
      _ = volume (mcell 1 V [u, u1, u2, u3] ∩ ball u √2) := by
          rw [Measure.addHaar_sphere_of_ne_zero volume u h2pos.ne', add_zero]
  rw [hsol, hvol]

theorem mm1_lt : Flyspeck.mm1 < 7 / 5 := by
  have hs : Flyspeck.sol0 = sol0 := rfl
  obtain ⟨hlo, hhi⟩ := sol0_bounds
  have hhi' : sol0 < (5512865 / 10000000 : ℝ) := by
    have : ((Tame.sol0Hi : ℚ) : ℝ) = 5512865 / 10000000 := by unfold Tame.sol0Hi; norm_num
    rwa [this] at hhi
  have hlo' : (5512849 / 10000000 : ℝ) < sol0 := by
    have : ((Tame.sol0Lo : ℚ) : ℝ) = 5512849 / 10000000 := by unfold Tame.sol0Lo; norm_num
    rwa [this] at hlo
  have hp1 := pi_gt_d2
  have ht : 0 < 4 * π - 20 * sol0 := by linarith
  have h8 : √8 < 283 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Flyspeck.mm1 Flyspeck.tau0
  rw [hs, hsqrt_of_nonneg (by norm_num), div_lt_iff₀ ht]
  have : sol0 * √8 ≤ 5512865 / 10000000 * (283 / 100) :=
    mul_le_mul hhi'.le h8.le (Real.sqrt_nonneg _) (by norm_num)
  linarith

/-- `TSKAJXY_1`. -/
theorem gammaX_one_cell {V : Set Space} (hP : Packing V) {u u1 u2 u3 : Space}
    (hb : BarV V 3 [u, u1, u2, u3]) (hn : ¬ NullSet (mcell 1 V [u, u1, u2, u3])) :
    0 ≤ gammaX V (mcell 1 V [u, u1, u2, u3]) lmfun := by
  have hne : (mcell 1 V [u, u1, u2, u3]).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  have hX : mcell 1 V [u, u1, u2, u3] ∈ mcellSet V := ⟨1, _, rfl, hb⟩
  have hVX : VX V (mcell 1 V [u, u1, u2, u3]) = {u} := by
    rw [VX_eq hP hX hn]
    ext w
    constructor
    · rintro ⟨hwV, hwX⟩
      obtain ⟨-, ht⟩ := mem_V_mcell hP hb (by norm_num) hwV hwX
      have : w = u := by simpa using ht
      exact this
    · intro hw
      rw [mem_singleton_iff.1 hw]
      exact ⟨hb.subset (by simp), take_mem_mcell hP hb le_rfl (by norm_num) hne (by simp)⟩
  have hE := edgeX_empty_of_sub hVX.subset
  have hsol := mcell1_sol hP hb hne
  have hv : 0 ≤ vol (mcell 1 V [u, u1, u2, u3]) := ENNReal.toReal_nonneg
  unfold gammaX totalSolid
  rw [hVX, finsum_mem_singleton, edgeSum_of_edgeX_empty hE, hsol]
  have hm := mm1_lt
  have hm0 := mm1_nonneg
  have hpi := pi_gt_d2
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h2lo : (141 / 100 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs3 : √2 ^ 3 = 2 * √2 := by
    calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
      _ = 2 * √2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hs3]
  have e : 2 * Flyspeck.mm1 / π * (3 * vol (mcell 1 V [u, u1, u2, u3]) / (2 * √2)) =
      3 * Flyspeck.mm1 / (π * √2) * vol (mcell 1 V [u, u1, u2, u3]) := by
    field_simp
  rw [e]
  have hq : 3 * Flyspeck.mm1 / (π * √2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  nlinarith [mul_nonneg hv (sub_nonneg.2 hq)]

/-- `TSKAJXY` for the cells `mcell k V ul`, `2 ≤ k ≤ 4`, that are not null.  Proved in a later file. -/
def TSKAJXY_234 : Prop :=
  ∀ (V : Set Space) (ul : List Space) (k : ℕ), Saturated V → Packing V → BarV V 3 ul →
    2 ≤ k → k ≤ 4 → ¬ NullSet (mcell k V ul) → criticalEdgeX V (mcell k V ul) = ∅ →
    0 ≤ gammaX V (mcell k V ul) lmfun

/-- `TSKAJXY_statement`, from the cells with `2 ≤ k ≤ 4`. -/
theorem TSKAJXY_of_234 (h : TSKAJXY_234) : TSKAJXY_statement := by
  intro V X hS hP hX hcrit
  show 0 ≤ gammaX V X lmfun
  by_cases hn : NullSet X
  · rw [gammaX_null hn]
  obtain ⟨i, ul, rfl, hb⟩ := hX
  have red : mcell i V ul = mcell (min i 4) V ul := by
    rcases le_total i 4 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mcell_ge_four h V ul, mcell_ge_four le_rfl V ul]
  rw [red] at hn hcrit ⊢
  have hk4 : min i 4 ≤ 4 := min_le_right _ _
  generalize min i 4 = k at hn hcrit hk4 ⊢
  interval_cases k
  · exact gammaX_zero_cell hP hb hn
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
    exact gammaX_one_cell hP hb hn
  · exact h V ul 2 hS hP hb (by norm_num) (by norm_num) hn hcrit
  · exact h V ul 3 hS hP hb (by norm_num) (by norm_num) hn hcrit
  · exact h V ul 4 hS hP hb (by norm_num) (by norm_num) hn hcrit

end Kepler.Sample
