/-
The first half of the main statement, stage 19: `SUM_GAMMAX_LMFUN_ESTIMATE`
(`packing/sum_gamma.hl`).

* `SumGammaX : SumGammaX_concl`: from the cell cluster inequality and `TSKAJXY`, the sum of
  `gammaX V X lmfun` over the cells in the ball of radius `r` is at least `c r ^ 2`.

The cells without critical edges have `gammaX ≥ 0` (`TSKAJXY`).  The `gammaX` of the others is
the sum of its terms in the clusters of its critical edges (`gamma_split`).  A cluster with all
its cells in the ball has a sum `≥ 0` (the cell cluster inequality).  The other clusters have
an edge with an end at a distance more than `r - 8` from the origin; there are at most
`760 r ^ 2` such points, each in a bounded number of cells, and each term is bounded below.
* `kepler_conjecture_of_two`: the Kepler conjecture from the statements that are left.
The proof is not Flyspeck's.
-/
import KeplerSample.SumGammaA

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

set_option maxHeartbeats 3200000 in
/-- `SUM_GAMMAX_LMFUN_ESTIMATE`. -/
theorem SumGammaX : SumGammaX_concl := by
  intro V
  refine ⟨-(16 * (32 * Flyspeck.mm1 + 3) * (5 * ((125 * 125) * (125 * 125))) * 760),
    fun r hS hP hr hcc hts => ?_⟩
  classical
  have hm1 := mm1_nonneg
  have hF : (cellsIn V r).Finite := finiteMcellSet V r hP hS
  obtain ⟨C, hCd⟩ : ∃ C : Finset (Set Space), C = hF.toFinset := ⟨_, rfl⟩
  have hCm : ∀ X, X ∈ C ↔ X ⊆ ball 0 r ∧ X ∈ mcellSet V := fun X => by
    rw [hCd, hF.mem_toFinset]
    rfl
  have hCs : ∀ X ∈ C, X ∈ mcellSet V := fun X hX => ((hCm X).1 hX).2
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, ← hCd]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 32 * Flyspeck.mm1 + 3 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  obtain ⟨T, hT⟩ : ∃ T : Set Space → Set Space → ℝ, ∀ e X,
      T e X = gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X := ⟨_, fun _ _ => rfl⟩
  obtain ⟨good, hgood⟩ : ∃ good : Set Space → Prop,
      ∀ e, good e ↔ cellCluster V e ⊆ cellsIn V r := ⟨_, fun _ => Iff.rfl⟩
  have hTge : ∀ e X, X ∈ C → -M ≤ T e X := fun e X hX => by
    rw [hT, hM]
    exact term_ge hP (hCs X hX) e
  -- the three parts
  have hsplit : ∑ X ∈ C, gammaX V X lmfun =
      ∑ X ∈ C, (if criticalEdgeX V X = ∅ then gammaX V X lmfun else 0) +
      (∑ X ∈ C, ∑ e ∈ (critF V X).filter good, T e X +
       ∑ X ∈ C, ∑ e ∈ (critF V X).filter (fun e => ¬ good e), T e X) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_congr rfl (fun e _ => hT e X)]
    exact gamma_split hP (hCs X hX)
  have hpart1 : 0 ≤ ∑ X ∈ C, (if criticalEdgeX V X = ∅ then gammaX V X lmfun else 0) := by
    refine Finset.sum_nonneg fun X hX => ?_
    split_ifs with h
    · exact hts V X hS hP (hCs X hX) h
    · exact le_rfl
  have hpart2 : 0 ≤ ∑ X ∈ C, ∑ e ∈ (critF V X).filter good, T e X := by
    have hcomm := Finset.sum_comm' (s := C) (t := fun X => (critF V X).filter good)
      (t' := (C.biUnion (critF V)).filter good)
      (s' := fun e => C.filter (fun X => e ∈ critF V X)) (f := fun X e => T e X)
      (fun X e => by
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hX, he, hg⟩
          exact ⟨⟨hX, he⟩, ⟨X, hX, he⟩, hg⟩
        · rintro ⟨⟨hX, he⟩, -, hg⟩
          exact ⟨hX, he, hg⟩)
    rw [hcomm]
    refine Finset.sum_nonneg fun e he => ?_
    have hg : cellCluster V e ⊆ cellsIn V r := (hgood e).1 (Finset.mem_filter.1 he).2
    have hset : (↑(C.filter (fun X => e ∈ critF V X)) : Set (Set Space)) = cellCluster V e := by
      ext X
      rw [Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hX, hec⟩
        exact ⟨(mem_critF hP (hCs X hX)).1 hec, hCs X hX⟩
      · intro h
        obtain ⟨hc, hm⟩ := h
        exact ⟨(hCm X).2 (hg ⟨hc, hm⟩), (mem_critF hP hm).2 hc⟩
    have hsum : ∑ X ∈ C.filter (fun X => e ∈ critF V X), T e X =
        clusterGamma V e (cellCluster V e) := by
      unfold clusterGamma
      rw [← hset, finsum_mem_coe_finset]
      exact Finset.sum_congr rfl fun X _ => hT e X
    show 0 ≤ ∑ X ∈ C.filter (fun X => e ∈ critF V X), T e X
    rw [hsum]
    exact hcc e
  -- the cells with an edge of a cluster that is not in the ball
  obtain ⟨Cb, hCb⟩ : ∃ Cb : Finset (Set Space),
      Cb = C.filter (fun X => ∃ e ∈ critF V X, ¬ good e) := ⟨_, rfl⟩
  have hpart3 : -(16 * M) * (Cb.card : ℝ) ≤
      ∑ X ∈ C, ∑ e ∈ (critF V X).filter (fun e => ¬ good e), T e X := by
    have h1 : ∀ X ∈ C, (if ∃ e ∈ critF V X, ¬ good e then -(16 * M) else 0) ≤
        ∑ e ∈ (critF V X).filter (fun e => ¬ good e), T e X := by
      intro X hX
      split_ifs with hb
      · have h2 := Finset.card_nsmul_le_sum ((critF V X).filter (fun e => ¬ good e))
          (fun e => T e X) (-M) (fun e _ => hTge e X hX)
        rw [nsmul_eq_mul] at h2
        have h3 : (((critF V X).filter (fun e => ¬ good e)).card : ℝ) ≤ 16 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (critF_card_le hP (hCs X hX))
        nlinarith [mul_nonneg hM0 (sub_nonneg.2 h3)]
      · refine le_of_eq (Finset.sum_eq_zero fun e he => ?_).symm
        exact absurd ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩ hb
    have h0 : ∑ X ∈ C, (if ∃ e ∈ critF V X, ¬ good e then -(16 * M) else 0) =
        (Cb.card : ℝ) * -(16 * M) := by
      rw [hCb, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h4 := Finset.sum_le_sum h1
    linarith
  -- the points of the packing near the sphere
  have hT' : (V ∩ ball 0 r).Finite := KIUMVTC 0 r hP
  have hsubs : V ∩ ball 0 (r - 8) ⊆ V ∩ ball 0 r := fun u hu =>
    ⟨hu.1, ball_subset_ball (by linarith) hu.2⟩
  have hG : ((V ∩ ball 0 r) \ (V ∩ ball 0 (r - 8))).Finite := hT'.subset diff_subset
  have hsh : (hG.toFinset.card : ℝ) ≤ 760 * r ^ 2 := by
    have h1 := shell_count hP hr
    have h2 := Set.ncard_diff_add_ncard_of_subset hsubs hT'
    rw [← Set.ncard_eq_toFinset_card _ hG]
    have h3 : (((V ∩ ball 0 r) \ (V ∩ ball 0 (r - 8))).ncard : ℝ) +
        ((V ∩ ball 0 (r - 8)).ncard : ℝ) = ((V ∩ ball 0 r).ncard : ℝ) := by
      exact_mod_cast h2
    linarith
  have hcov : Cb ⊆ hG.toFinset.biUnion (fun u => C.filter (fun X => u ∈ X ∧ ¬ NullSet X)) := by
    intro X hX
    rw [hCb] at hX
    obtain ⟨hXC, e, he, hbad⟩ := Finset.mem_filter.1 hX
    have hXm := hCs X hXC
    have hec := (mem_critF hP hXm).1 he
    rw [hgood] at hbad
    obtain ⟨Y, hY, hYn⟩ := Set.not_subset.1 hbad
    obtain ⟨hecY, hYm⟩ := hY
    have hYn' : ¬ Y ⊆ ball 0 r := fun h => hYn ⟨h, hYm⟩
    obtain ⟨y, hyY, hyn⟩ := Set.not_subset.1 hYn'
    have heY := (crit_radV hecY).1
    obtain ⟨u, v, hev, h1, -⟩ := hec
    rw [hev] at heY
    obtain ⟨huX, -, -⟩ := mem_edgeX_iff.1 h1
    obtain ⟨huY, -, -⟩ := mem_edgeX_iff.1 heY
    obtain ⟨huV, huX'⟩ := VX_sub hP hXm huX
    obtain ⟨-, huY'⟩ := VX_sub hP hYm huY
    have hd := mcell_diam hP hS hYm huY' hyY
    have hub : u ∈ ball (0 : Space) r := ((hCm X).1 hXC).1 huX'
    refine Finset.mem_biUnion.2 ⟨u, hG.mem_toFinset.2 ⟨⟨huV, hub⟩, fun h => ?_⟩,
      Finset.mem_filter.2 ⟨hXC, huX', not_null_of_VX huX⟩⟩
    have h2 := h.2
    rw [mem_ball] at h2 hyn
    have hyn' := not_lt.1 hyn
    linarith [dist_triangle y u 0, dist_comm u y]
  have hcard : (Cb.card : ℝ) ≤ 760 * r ^ 2 * (5 * ((125 * 125) * (125 * 125))) := by
    have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h2 := Finset.sum_le_card_nsmul hG.toFinset
      (fun u => (C.filter (fun X => u ∈ X ∧ ¬ NullSet X)).card)
      (5 * ((125 * 125) * (125 * 125)))
      (fun u hu => cells_at_count hP hS C hCs (hG.mem_toFinset.1 hu).1.1)
    rw [smul_eq_mul] at h2
    have h3 : (Cb.card : ℝ) ≤ (hG.toFinset.card : ℝ) * (5 * ((125 * 125) * (125 * 125))) := by
      exact_mod_cast h1.trans h2
    have h4 : (hG.toFinset.card : ℝ) * (5 * ((125 * 125) * (125 * 125))) ≤
        760 * r ^ 2 * (5 * ((125 * 125) * (125 * 125))) :=
      mul_le_mul_of_nonneg_right hsh (by norm_num)
    linarith
  have h5 : 16 * M * (Cb.card : ℝ) ≤
      16 * M * (760 * r ^ 2 * (5 * ((125 * 125) * (125 * 125)))) :=
    mul_le_mul_of_nonneg_left hcard (by positivity)
  rw [hsplit]
  rw [hM] at h5 hpart3
  linarith

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the two statements of the packing chapter that are proved in later files. -/
theorem kepler_conjecture_of_two (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (ox : OXLZLEZ_concl) (ts : TSKAJXY_concl) :
    KeplerConjecture :=
  kepler_conjecture_of_three h hclass SumGammaX ox ts

end Kepler.Sample
