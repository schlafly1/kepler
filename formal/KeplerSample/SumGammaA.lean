/-
The first half of the main statement, stage 19: bounds for the terms of the cell clusters
(towards `SUM_GAMMAX_LMFUN_ESTIMATE` of `packing/sum_gamma.hl`).

* `cell_verts`: a cell has at most four vertices;
* `sol_le`, `totalSolid_le`: the solid angle of a cell at a vertex is at most `4 π`;
* `gammaX_ge`: `- 32 mm1 ≤ gammaX V X lmfun`;
* `bump_le`, `bump_ge`, `beta_ge`: bounds for `bump` and `beta_bump_v1`;
* `beta_sum`: the terms `beta_bump_v1 V e X` of the critical edges `e` of a cell cancel;
* `critF`: the critical edges of a cell, as a finite set (at most 16 by a crude count);
* `gamma_split`: `gammaX` of a cell, as its terms in the clusters of its critical edges;
* `term_ge`: a term of a cluster is at least `- (32 mm1 + 3)`;
* `cells_at_count`: the number of cells at a point of the packing is bounded.
The proofs are not Flyspeck's.
-/
import KeplerSample.Kizhltl4

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem cell_verts {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    ∃ L : Finset Space, L.card ≤ 4 ∧ VX V X ⊆ ↑L := by
  classical
  by_cases hn : NullSet X
  · refine ⟨∅, by simp, fun w hw => ?_⟩
    exact (not_null_of_VX hw hn).elim
  · have hVX := VX_eq hP hX hn
    obtain ⟨k, ul, rfl, hb⟩ := hX
    have red : mcell k V ul = mcell (min k 4) V ul := by
      rcases le_total k 4 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, mcell_ge_four h V ul, mcell_ge_four le_rfl V ul]
    refine ⟨ul.toFinset, ?_, ?_⟩
    · have h1 := hb.1
      have h2 := List.toFinset_card_le ul
      omega
    · intro w hw
      rw [hVX] at hw
      obtain ⟨hwV, hwX⟩ := hw
      rw [red] at hwX
      obtain ⟨-, ht⟩ := mem_V_mcell hP hb (min_le_right _ _) hwV hwX
      exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_of_mem_take ht))

theorem sol_le {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (hn : ¬ NullSet X) {u : Space} (hu : u ∈ V) (huX : u ∈ X) : sol u X ≤ 4 * π := by
  obtain ⟨ε, hε, h⟩ := sol_cell hP hX hn hu huX
  rw [h ε hε le_rfl]
  have hbt : volume (ball u ε) ≠ ⊤ := measure_ball_lt_top.ne
  have h0 : holVol (X ∩ ball u ε) ≤ vol (ball u ε) :=
    ENNReal.toReal_mono hbt (measure_mono inter_subset_right)
  rw [vol_ball u hε.le] at h0
  have h3 : 0 < ε ^ 3 := pow_pos hε 3
  rw [div_le_iff₀ h3]
  nlinarith

theorem totalSolid_le {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    totalSolid V X ≤ 16 * π := by
  classical
  obtain ⟨L, hL4, hL⟩ := cell_verts hP hX
  have hfin : (VX V X).Finite := L.finite_toSet.subset hL
  unfold totalSolid
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have h1 : ∀ x ∈ hfin.toFinset, sol x X ≤ 4 * π := fun x hx => by
    have hx' := hfin.mem_toFinset.1 hx
    obtain ⟨hxV, hxX⟩ := VX_sub hP hX hx'
    exact sol_le hP hX (not_null_of_VX hx') hxV hxX
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  have hs : hfin.toFinset ⊆ L := fun x hx => Finset.mem_coe.1 (hL (hfin.mem_toFinset.1 hx))
  have h3 : hfin.toFinset.card ≤ 4 := (Finset.card_le_card hs).trans hL4
  rw [nsmul_eq_mul] at h2
  have h4 : (hfin.toFinset.card : ℝ) ≤ 4 := by exact_mod_cast h3
  nlinarith [Real.pi_pos]

theorem tX_nonneg (V X : Set Space) (u v : Space) : 0 ≤ tX V X u v := by
  unfold tX
  split_ifs
  · exact mul_nonneg (dihX_nonneg _ _ _ _) (lmfun_nonneg _)
  · exact le_rfl

theorem gammaX_ge {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    -(32 * Flyspeck.mm1) ≤ gammaX V X lmfun := by
  obtain ⟨L, -, hL⟩ := cell_verts hP hX
  have hts := totalSolid_le hP hX
  have he : 0 ≤ edgeSum V X lmfun := by
    rw [edgeSum_eq hP hX L hL]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => tX_nonneg V X u v)
  obtain ⟨hm2, -⟩ := mm_facts
  have hm1 := mm1_nonneg
  have hpi := Real.pi_pos
  have hv : 0 ≤ vol X := ENNReal.toReal_nonneg
  unfold gammaX
  have h1 : 2 * Flyspeck.mm1 / π * totalSolid V X ≤ 2 * Flyspeck.mm1 / π * (16 * π) :=
    mul_le_mul_of_nonneg_left hts (by positivity)
  have h2 : 2 * Flyspeck.mm1 / π * (16 * π) = 32 * Flyspeck.mm1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hpi.ne']
    ring
  have h3 : 0 ≤ 8 * Flyspeck.mm2 / π * edgeSum V X lmfun := mul_nonneg (by positivity) he
  linarith

theorem hl_pair_set (u v : Space) : hl [u, v] = radV {u, v} := by
  unfold hl
  congr 1
  ext w
  simp

theorem crit_radV {V X e : Set Space} (he : e ∈ criticalEdgeX V X) :
    e ∈ edgeX V X ∧ Flyspeck.hminus ≤ radV e ∧ radV e ≤ Flyspeck.hplus ∧ 0 ≤ radV e := by
  obtain ⟨u, v, rfl, h1, h2, h3⟩ := he
  rw [← hl_pair_set]
  refine ⟨h1, h2, h3, ?_⟩
  rw [hl_pair]
  positivity

theorem subcrit_radV {V X e : Set Space} (he : e ∈ subcriticalEdgeX V X) :
    radV e < Flyspeck.hminus := by
  obtain ⟨u, v, rfl, -, h2⟩ := he
  rw [← hl_pair_set]
  exact h2

theorem bump_le (h : ℝ) : Flyspeck.bump h ≤ 1 / 200 := by
  unfold Flyspeck.bump
  have : 0 ≤ (h - Flyspeck.h0) ^ 2 / (Flyspeck.hplus - Flyspeck.h0) ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

theorem bump_ge {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ Flyspeck.hplus) : -2 ≤ Flyspeck.bump h := by
  unfold Flyspeck.hplus at h1
  unfold Flyspeck.bump Flyspeck.hplus Flyspeck.h0
  have hd : (h - 63 / 50) ^ 2 / ((6627 / 5000 : ℝ) - 63 / 50) ^ 2 ≤ 400 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_nonneg hh (sub_nonneg.2 h1)]
  linarith

theorem beta_ge (V e X : Set Space) : -3 ≤ betaBumpV1 V e X := by
  unfold betaBumpV1
  split_ifs with hc
  · obtain ⟨-, -, he, -, -⟩ := hc
    obtain ⟨-, -, h1, h2⟩ := crit_radV he
    have := bump_ge h2 h1
    have := bump_le (radV (VX V X \ e))
    linarith
  · norm_num

/-- The terms `beta_bump_v1` of the critical edges of a cell cancel. -/
theorem beta_sum {V X : Set Space} (hfin : (criticalEdgeX V X).Finite) :
    ∑ e ∈ hfin.toFinset, betaBumpV1 V e X = 0 := by
  classical
  by_cases h : ∃ e, X ∈ mcellSet V ∧ ¬ NullSet X ∧ e ∈ criticalEdgeX V X ∧
      VX V X \ e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = VX V X \ e ∨ f ∈ subcriticalEdgeX V X
  · obtain ⟨e, hc⟩ := h
    have hc0 := hc
    obtain ⟨hXm, hn, he, he', hall⟩ := hc
    have hsub : e ⊆ VX V X := by
      obtain ⟨u, v, rfl, huv, -⟩ := he
      obtain ⟨hu, hv, -⟩ := mem_edgeX_iff.1 huv
      intro w hw
      rcases hw with rfl | rfl
      · exact hu
      · exact hv
    have hne_e : e.Nonempty := by
      obtain ⟨u, v, rfl, -⟩ := he
      exact ⟨u, by simp⟩
    have hne : e ≠ VX V X \ e := by
      intro heq
      obtain ⟨w, hw⟩ := hne_e
      have hw' : w ∈ VX V X \ e := by
        rw [← heq]
        exact hw
      exact hw'.2 hw
    have hback : VX V X \ (VX V X \ e) = e := by
      ext w
      constructor
      · rintro ⟨hw, hn'⟩
        by_contra hwe
        exact hn' ⟨hw, hwe⟩
      · intro hw
        exact ⟨hsub hw, fun h => h.2 hw⟩
    have hc' : X ∈ mcellSet V ∧ ¬ NullSet X ∧ VX V X \ e ∈ criticalEdgeX V X ∧
        VX V X \ (VX V X \ e) ∈ criticalEdgeX V X ∧
        ∀ f ∈ edgeX V X, f = VX V X \ e ∨ f = VX V X \ (VX V X \ e) ∨
          f ∈ subcriticalEdgeX V X := by
      rw [hback]
      exact ⟨hXm, hn, he', he, fun f hf => by
        rcases hall f hf with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)⟩
    have hK : hfin.toFinset = {e, VX V X \ e} := by
      ext f
      rw [hfin.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hf
        obtain ⟨hfe, hfm, -, -⟩ := crit_radV hf
        rcases hall f hfe with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (subcrit_radV h) (not_lt.2 hfm)
      · intro hf
        rcases hf with hf | hf
        · rw [hf]; exact he
        · rw [hf]; exact he'
    have b1 : betaBumpV1 V e X =
        Flyspeck.bump (radV e) - Flyspeck.bump (radV (VX V X \ e)) := by
      unfold betaBumpV1
      rw [if_pos hc0]
    have b2 : betaBumpV1 V (VX V X \ e) X =
        Flyspeck.bump (radV (VX V X \ e)) - Flyspeck.bump (radV e) := by
      unfold betaBumpV1
      rw [if_pos hc', hback]
    rw [hK, Finset.sum_pair hne, b1, b2]
    ring
  · refine Finset.sum_eq_zero fun e _ => ?_
    unfold betaBumpV1
    rw [if_neg fun hc => h ⟨e, hc⟩]

theorem crit_sub {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    ∃ I : Finset (Set Space), I.card ≤ 16 ∧ criticalEdgeX V X ⊆ ↑I := by
  classical
  obtain ⟨L, hL4, hL⟩ := cell_verts hP hX
  refine ⟨(L ×ˢ L).image (fun p : Space × Space => ({p.1, p.2} : Set Space)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have := Nat.mul_le_mul hL4 hL4
    omega
  · intro e he
    obtain ⟨u, v, rfl, h1, -⟩ := he
    obtain ⟨hu, hv, -⟩ := mem_edgeX_iff.1 h1
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(u, v),
      Finset.mem_product.2 ⟨Finset.mem_coe.1 (hL hu), Finset.mem_coe.1 (hL hv)⟩, rfl⟩)

theorem crit_finite {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    (criticalEdgeX V X).Finite := by
  obtain ⟨I, -, hI⟩ := crit_sub hP hX
  exact I.finite_toSet.subset hI

open Classical in
/-- The critical edges of a cell, as a finite set. -/
noncomputable def critF (V X : Set Space) : Finset (Set Space) :=
  if h : (criticalEdgeX V X).Finite then h.toFinset else ∅

theorem critF_eq {V X : Set Space} (hfin : (criticalEdgeX V X).Finite) :
    critF V X = hfin.toFinset := by
  unfold critF
  rw [dif_pos hfin]

theorem mem_critF {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    {e : Set Space} : e ∈ critF V X ↔ e ∈ criticalEdgeX V X := by
  rw [critF_eq (crit_finite hP hX)]
  exact Set.Finite.mem_toFinset _

theorem critF_card_le {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    (critF V X).card ≤ 16 := by
  classical
  obtain ⟨I, hI16, hI⟩ := crit_sub hP hX
  have hs : critF V X ⊆ I := fun e he => Finset.mem_coe.1 (hI ((mem_critF hP hX).1 he))
  exact (Finset.card_le_card hs).trans hI16

open Classical in
/-- `gammaX` of a cell, as its terms in the clusters of its critical edges. -/
theorem gamma_split {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    gammaX V X lmfun = (if criticalEdgeX V X = ∅ then gammaX V X lmfun else 0) +
      ∑ e ∈ critF V X, (gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X) := by
  have hfin := crit_finite hP hX
  rw [Finset.sum_add_distrib, critF_eq hfin, beta_sum hfin, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  unfold criticalWeight
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_cases h0 : criticalEdgeX V X = ∅
  · rw [if_pos h0]
    have hE : hfin.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      have := hfin.mem_toFinset.1 he
      rw [h0] at this
      exact this
    rw [hE, Finset.card_empty]
    simp
  · rw [if_neg h0, zero_add]
    have hc : (hfin.toFinset.card : ℝ) ≠ 0 := by
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 h0
      have : 0 < hfin.toFinset.card := Finset.card_pos.2 ⟨e, hfin.mem_toFinset.2 he⟩
      exact_mod_cast this.ne'
    field_simp

theorem critWeight_bounds (V X : Set Space) :
    0 ≤ criticalWeight V X ∧ criticalWeight V X ≤ 1 := by
  unfold criticalWeight
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (criticalEdgeX V X).ncard with h | h
  · rw [h]; simp
  · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

/-- A term of a cluster is bounded below. -/
theorem term_ge {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (e : Set Space) :
    -(32 * Flyspeck.mm1 + 3) ≤ gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X := by
  have hg := gammaX_ge hP hX
  obtain ⟨hw0, hw1⟩ := critWeight_bounds V X
  have hb := beta_ge V e X
  have hm1 := mm1_nonneg
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ gammaX V X lmfun + 32 * Flyspeck.mm1) hw0,
    mul_nonneg hm1 (sub_nonneg.2 hw1)]

theorem ball_count {V : Set Space} (hP : Packing V) (u : Space) (S : Finset Space)
    (hS : ∀ w ∈ S, w ∈ V ∧ dist w u < 4) : S.card ≤ 125 := by
  have hv := vol_balls hP S (fun w hw => (hS w (Finset.mem_coe.1 hw)).1)
  have hsub : (⋃ v ∈ S, ball v (1 : ℝ)) ⊆ ball u 5 := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨v, hvS, hxv⟩ := hx
    rw [mem_ball] at hxv ⊢
    linarith [dist_triangle x v u, (hS v hvS).2]
  have hbt : volume (ball u (5 : ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : vol (⋃ v ∈ S, ball v (1 : ℝ)) ≤ vol (ball u 5) :=
    ENNReal.toReal_mono hbt (measure_mono hsub)
  rw [hv, vol_ball u (by norm_num)] at h1
  have hc3 : (0 : ℝ) < π * 4 / 3 := by positivity
  have h2 : (S.card : ℝ) ≤ 5 ^ 3 := le_of_mul_le_mul_right h1 hc3
  have h3 : (S.card : ℝ) ≤ 125 := by linarith
  exact_mod_cast h3

open Classical in
/-- The number of cells at a point of the packing is bounded. -/
theorem cells_at_count {V : Set Space} (hP : Packing V) (hS : Saturated V)
    (C : Finset (Set Space)) (hC : ∀ X ∈ C, X ∈ mcellSet V) {u : Space} (hu : u ∈ V) :
    (C.filter (fun X => u ∈ X ∧ ¬ NullSet X)).card ≤ 5 * ((125 * 125) * (125 * 125)) := by
  classical
  have hfin := KIUMVTC u 4 hP
  obtain ⟨S, hSd⟩ : ∃ S : Finset Space, S = hfin.toFinset := ⟨_, rfl⟩
  have hSm : ∀ w, w ∈ S ↔ w ∈ V ∧ dist w u < 4 := fun w => by
    rw [hSd, hfin.mem_toFinset]
    rfl
  have hS125 : S.card ≤ 125 := ball_count hP u S fun w hw => (hSm w).1 hw
  have hsub : C.filter (fun X => u ∈ X ∧ ¬ NullSet X) ⊆
      (Finset.range 5 ×ˢ ((S ×ˢ S) ×ˢ (S ×ˢ S))).image
        (fun p : ℕ × ((Space × Space) × (Space × Space)) =>
          mcell p.1 V [p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2]) := by
    intro X hX
    obtain ⟨hXC, huX, -⟩ := Finset.mem_filter.1 hX
    obtain ⟨k, ul, hXe, hb⟩ := hC X hXC
    have red : mcell k V ul = mcell (min k 4) V ul := by
      rcases le_total k 4 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, mcell_ge_four h V ul, mcell_ge_four le_rfl V ul]
    rw [hXe, red] at huX
    obtain ⟨-, hut⟩ := mem_V_mcell hP hb (min_le_right _ _) hu huX
    have hu' := List.mem_of_mem_take hut
    have hin : ∀ w ∈ ul, w ∈ S := fun w hw =>
      (hSm w).2 ⟨hb.subset hw, by rw [dist_comm]; exact barV_dist_lt hS hb hu' hw⟩
    obtain ⟨a, b, c, d, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
    refine Finset.mem_image.2 ⟨(min k 4, ((a, b), (c, d))), ?_, by rw [hXe, red]⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, ⟨hin a (by simp), hin b (by simp)⟩, ⟨hin c (by simp), hin d (by simp)⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul le_rfl
    (Nat.mul_le_mul (Nat.mul_le_mul hS125 hS125) (Nat.mul_le_mul hS125 hS125))

end Kepler.Sample
