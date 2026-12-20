/-
The first half of the main statement, stage 25: `TSKAJXY` for the 2-cells
(`packing/TSKAJXY3.hl`: `MCELL2_VOL`, `MCELL2_SOL`, `MCELL2_DIHX`, `GAMMAX_GAMMA2_X`,
`TSKAJXY_2`), and with it `TSKAJXY`.

A 2-cell of `[u0, u1, u2, u3]` is the wedge of two opposite circular cones at `u0` and `u1`
(`dcw`). With `θ` its angle and `h = dist u0 u1 / 2`: its volume is `θ (2 - h²) h / 3`, its
solid angle at `u0` and at `u1` is `θ (1 - h / √2)`, and its angle `dihX` is `θ`.

* `gammaX_two_cell`: `gammaX` of a 2-cell that is not null;
* `gamma2_form`, `gamma2_nonneg`: the function `gamma2_x_div_azim_v2` of the inequalities
  `GRKIBMP`, and its sign;
* `gammaX_two_nonneg`: `TSKAJXY` for the 2-cells;
* `TSKAJXY`: `TSKAJXY_concl`.
-/
import KeplerSample.DCone
import KeplerSample.Tskajxy3b

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

set_option maxHeartbeats 3200000 in
/-- `GAMMAX_GAMMA2_X`: `gammaX` of a 2-cell. -/
theorem gammaX_two_cell {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (hn : ¬ NullSet (mcell 2 V [u0, u1, u2, u3])) :
    ∃ θ : ℝ, 0 ≤ θ ∧
      gammaX V (mcell 2 V [u0, u1, u2, u3]) lmfun =
        θ * ((2 - (dist u0 u1 / 2) ^ 2) * (dist u0 u1 / 2) / 3 -
          2 * Flyspeck.mm1 / π * (2 * (1 - dist u0 u1 / 2 / √2)) +
          8 * Flyspeck.mm2 / π * lmfun (dist u0 u1 / 2)) ∧
      2 ≤ dist u0 u1 ∧ dist u0 u1 / 2 < √2 ∧
      ({u0, u1} : Set Space) ∈ edgeX V (mcell 2 V [u0, u1, u2, u3]) ∧
      θ = dihX V (mcell 2 V [u0, u1, u2, u3]) u0 u1 := by
  have huv : u0 ≠ u1 := barV_ne hP hb
  have hne : (mcell 2 V [u0, u1, u2, u3]).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  have hm2 : mcell 2 V [u0, u1, u2, u3] = mcell2 V [u0, u1, u2, u3] := by simp [mcell]
  have hc : hl [u0, u1] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc
    obtain ⟨x, hx⟩ := hne
    rw [hm2, mcell2_explicit, if_neg hc] at hx
    exact hx
  have h2pos : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hV : ∀ w ∈ [u0, u1, u2, u3], w ∈ V := fun w hw => hb.subset hw
  have hu0V : u0 ∈ V := hV u0 (by simp)
  have hu1V : u1 ∈ V := hV u1 (by simp)
  have hd2 : 2 ≤ dist u0 u1 := hP u0 hu0V u1 hu1V huv
  obtain ⟨h, hh⟩ : ∃ h, h = dist u0 u1 / 2 := ⟨_, rfl⟩
  have hd : dist u0 u1 = 2 * h := by rw [hh]; ring
  have hhl : hl [u0, u1] = h := by rw [hl_pair, hh]
  rw [hhl] at hc
  have h1 : 1 ≤ h := by rw [hh]; linarith
  have hlt : h * h < 2 := by nlinarith [hc.1]
  obtain ⟨c, hcd⟩ : ∃ c, c = h / √2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcd]; positivity
  have hc1 : c < 1 := by rw [hcd, div_lt_one h2pos]; exact hc.1
  obtain ⟨m, hmd⟩ : ∃ m, m = mxi V [u0, u1, u2, u3] := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = om3 V u0 u1 u2 u3 := ⟨_, rfl⟩
  have hu0X : u0 ∈ mcell 2 V [u0, u1, u2, u3] :=
    take_mem_mcell hP hb (by norm_num) (by norm_num) hne (by simp)
  have hu1X : u1 ∈ mcell 2 V [u0, u1, u2, u3] :=
    take_mem_mcell hP hb (by norm_num) (by norm_num) hne (by simp)
  have hXm : mcell 2 V [u0, u1, u2, u3] ∈ mcellSet V := ⟨2, _, rfl, hb⟩
  have hVX : VX V (mcell 2 V [u0, u1, u2, u3]) = ↑([u0, u1].toFinset) := by
    rw [VX_eq hP hXm hn]
    ext z
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hzV, hzX⟩
      have := (mem_V_mcell hP hb (by norm_num : 2 ≤ 4) hzV hzX).2
      simpa using this
    · intro hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨hu0V, hu0X⟩
      · exact ⟨hu1V, hu1X⟩
  have hmemVX : ∀ z ∈ [u0, u1], z ∈ VX V (mcell 2 V [u0, u1, u2, u3]) := fun z hz => by
    rw [hVX]
    exact Finset.mem_coe.2 (List.mem_toFinset.2 hz)
  have hedge : ({u0, u1} : Set Space) ∈ edgeX V (mcell 2 V [u0, u1, u2, u3]) :=
    mem_edgeX_iff.2 ⟨hmemVX u0 (by simp), hmemVX u1 (by simp), huv⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = mcell 2 V [u0, u1, u2, u3] := ⟨_, rfl⟩
  rw [← hXd] at hn hu0X hu1X hXm hVX hmemVX hedge ⊢
  have hXe : X = dcw u0 u1 m w c := by
    rw [hXd, hm2, mcell2_explicit, hhl, if_pos hc, hmd, hwd, hcd]
    rfl
  have hXe' : X = dcw u1 u0 m w c := by
    rw [hXe]
    unfold dcw
    rw [inter_comm (rconeGe u0 u1 c), pair_comm u0 u1]
  have hD : triple (u1 - u0) (m - u0) (w - u0) ≠ 0 := by
    intro h0
    apply hn
    rw [hXe]
    exact measure_mono_null inter_subset_right (affGe_null_of_triple huv h0)
  have hD' : triple (u0 - u1) (m - u1) (w - u1) ≠ 0 := by
    intro h0
    apply hn
    rw [hXe']
    exact measure_mono_null inter_subset_right (affGe_null_of_triple huv.symm h0)
  obtain ⟨A1, A2, A3⟩ := dcw_facts hc0 hc1 hD
  obtain ⟨B1, B2, -⟩ := dcw_facts hc0 hc1 hD'
  rw [← hXe] at A1 A2 A3
  rw [← hXe', dist_comm u1 u0] at B1 B2
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = dihV u0 u1 m w := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = dihV u1 u0 m w := ⟨_, rfl⟩
  rw [← hθ] at A1 A2 A3
  rw [← hθ'] at B1 B2
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact dihV_nonneg _ _ _ _
  have hK : (1 - c ^ 2) / c ^ 2 * (dist u0 u1 / 2) ^ 3 / 3 = (2 - h ^ 2) * h / 3 := by
    have hcc : c ^ 2 = h ^ 2 / 2 := by
      rw [hcd, div_pow, sq (√2), hs2]
    rw [hcc, ← hh]
    field_simp
  rw [hK] at A1 B1
  have hKpos : 0 < (2 - h ^ 2) * h / 3 := by
    have : 0 < 2 - h ^ 2 := by nlinarith
    positivity
  have hθθ : θ' = θ := by
    have : θ' * ((2 - h ^ 2) * h / 3) = θ * ((2 - h ^ 2) * h / 3) := by rw [← A1, ← B1]
    exact mul_right_cancel₀ hKpos.ne' this
  rw [hθθ] at B2
  have hdpos : 0 < dist u0 u1 := by linarith
  have hr1 : 0 < dist u0 u1 * (1 - c) / (1 + c) :=
    div_pos (mul_pos hdpos (by linarith)) (by linarith)
  have hr2 : 0 < dist u0 u1 / 2 * (1 - c) / (1 + c) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  -- the solid angles
  have hsol : ∀ u : Space, u ∈ V → u ∈ X →
      (∀ ε : ℝ, 0 < ε → ε ≤ dist u0 u1 * (1 - c) / (1 + c) →
        (volume (X ∩ ball u ε)).toReal = θ * (ε ^ 3 * (1 - c) / 3)) →
      sol u X = θ * (1 - c) := by
    intro u huV huX hball
    obtain ⟨ε, hε, hs⟩ := sol_cell hP hXm hn huV huX
    obtain ⟨ε', hε'd⟩ : ∃ ε', ε' = min ε (dist u0 u1 * (1 - c) / (1 + c)) := ⟨_, rfl⟩
    have hε'0 : 0 < ε' := by rw [hε'd]; exact lt_min hε hr1
    have e := hs ε' hε'0 (by rw [hε'd]; exact min_le_left _ _)
    have e2 := hball ε' hε'0 (by rw [hε'd]; exact min_le_right _ _)
    unfold holVol at e
    rw [e, e2]
    field_simp
  have S0 : sol u0 X = θ * (1 - c) := hsol u0 hu0V hu0X A2
  have S1 : sol u1 X = θ * (1 - c) := hsol u1 hu1V hu1X B2
  -- the angle
  have hdih : dihX V X u0 u1 = θ := by
    obtain ⟨ε0, hε0, hdx⟩ := dihX_vol hP hXm hn hu0V hu1V hu0X hu1X huv
    obtain ⟨ε', hε'd⟩ : ∃ ε', ε' = min ε0 (dist u0 u1 / 2 * (1 - c) / (1 + c)) := ⟨_, rfl⟩
    have hε'0 : 0 < ε' := by rw [hε'd]; exact lt_min hε0 hr2
    have e := hdx ε' hε'0 (by rw [hε'd]; exact min_le_left _ _)
    have e2 := A3 ε' hε'0 (by rw [hε'd]; exact min_le_right _ _)
    rw [e2] at e
    have hp : 0 < ε' ^ 3 := by positivity
    have : dihX V X u0 u1 * ε' ^ 3 = θ * ε' ^ 3 := by linarith
    exact mul_right_cancel₀ hp.ne' this
  have hnd : [u0, u1].Nodup := by simp [huv]
  have hsolid : totalSolid V X = sol u0 X + sol u1 X := by
    unfold totalSolid
    rw [hVX, finsum_mem_coe_finset, List.sum_toFinset _ hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have tdiag : ∀ z, tX V X z z = 0 := fun z => by
    unfold tX
    rw [if_neg]
    intro h
    exact (mem_edgeX_iff.1 h).2.2 rfl
  have hes : edgeSum V X lmfun = tX V X u0 u1 := by
    rw [edgeSum_eq hP hXm [u0, u1].toFinset hVX.subset]
    simp only [List.sum_toFinset _ hnd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [tdiag u0, tdiag u1, tX_symm hP hXm u1 u0]
    ring
  have ht : tX V X u0 u1 = θ * lmfun h := by
    unfold tX
    rw [if_pos hedge, hdih, hhl]
  have hvol : vol X = θ * ((2 - h ^ 2) * h / 3) := A1
  refine ⟨θ, hθ0, ?_, hd2, by rw [← hh]; exact hc.1, hedge, hdih.symm⟩
  unfold gammaX
  rw [hsolid, hes, ht, hvol, S0, S1, hcd, ← hh]
  ring

/-- The function of the inequalities `GRKIBMP`. -/
theorem gamma2_form {y : ℝ} (hy : 0 ≤ y) :
    Flyspeck.gamma2_x_div_azim_v2 (Flyspeck.h0cut y) (y * y) =
      (2 - (y / 2) ^ 2) * (y / 2) / 3 - 2 * Flyspeck.mm1 / π * (2 * (1 - y / 2 / √2)) +
        8 * Flyspeck.mm2 / π * Flyspeck.lmfun (y / 2) := by
  unfold Flyspeck.gamma2_x_div_azim_v2
  rw [lm_cut hy, Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y), sqrt_mul_self hy,
    Flyspeck.Derive.sqrt8_eq, Flyspeck.Derive.sqrt8_two, Flyspeck.Derive.lfun_eq,
    show y * (1 / 2) = y / 2 by ring]
  ring

/-- `GRKIBMP`. -/
theorem gamma2_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {y : ℝ}
    (hy : 2 ≤ y ∧ y ≤ Flyspeck.sqrt8)
    (hcrit : ¬ (2 * Flyspeck.hminus ≤ y ∧ y ≤ 2 * Flyspeck.hplus)) :
    0 ≤ Flyspeck.gamma2_x_div_azim_v2 (Flyspeck.h0cut y) (y * y) := by
  have hlo := Flyspeck.Derive.hminus_lo
  have hhi := Flyspeck.Derive.hminus_hi
  have hpl : Flyspeck.hplus = 6627 / 5000 := by unfold Flyspeck.hplus; rfl
  have one : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, le_rfl⟩
  have e : ∀ m : ℝ, Flyspeck.gamma2_x1_div_a_v2 m (y * y) (1 * 1) (1 * 1) (1 * 1) (1 * 1)
      (1 * 1) = Flyspeck.gamma2_x_div_azim_v2 m (y * y) := fun _ => rfl
  rcases le_or_gt y (2 * Flyspeck.hplus) with h1 | h1
  · have h := H.GRKIBMP_A_V2 y 1 1 1 1 1
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    have h := h ⟨hy.1, h1⟩ one one one one one
    rw [e] at h
    linarith
  · have h := H.GRKIBMP_B_V2 y 1 1 1 1 1
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    have h := h ⟨h1.le, hy.2⟩ one one one one one
    rw [e] at h
    have hcut : Flyspeck.h0cut y = 0 := by
      unfold Flyspeck.h0cut Flyspeck.h0
      rw [if_neg (by rw [hpl] at h1; intro h'; linarith)]
    rw [hcut]
    exact h

/-- `TSKAJXY` for a 2-cell. -/
theorem gammaX_two_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul) (hn : ¬ NullSet (mcell 2 V ul))
    (hcrit : criticalEdgeX V (mcell 2 V ul) = ∅) : 0 ≤ gammaX V (mcell 2 V ul) lmfun := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  obtain ⟨θ, hθ, hg, hd2, hlt, hedge, -⟩ := gammaX_two_cell hP hb hn
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h8 : Flyspeck.sqrt8 = 2 * √2 := by
    rw [Flyspeck.Derive.sqrt8_eq, Flyspeck.Derive.sqrt8_two]
  have hy : 2 ≤ dist u0 u1 ∧ dist u0 u1 ≤ Flyspeck.sqrt8 := ⟨hd2, by rw [h8]; linarith⟩
  have hnc : ¬ (2 * Flyspeck.hminus ≤ dist u0 u1 ∧ dist u0 u1 ≤ 2 * Flyspeck.hplus) := by
    rintro ⟨k1, k2⟩
    have hmem : ({u0, u1} : Set Space) ∈ criticalEdgeX V (mcell 2 V [u0, u1, u2, u3]) :=
      ⟨u0, u1, rfl, hedge, by rw [hl_pair]; linarith, by rw [hl_pair]; linarith⟩
    rw [hcrit] at hmem
    exact hmem
  have h := gamma2_nonneg H hy hnc
  rw [gamma2_form (by linarith)] at h
  rw [hg, lmfun_fly]
  exact mul_nonneg hθ h

/-- `TSKAJXY_2`. -/
theorem TSKAJXY_2_of (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) : TSKAJXY_2 :=
  fun _ _ _ hP hb hn hcrit => gammaX_two_nonneg H hP hb hn hcrit

/-- `TSKAJXY`. -/
theorem TSKAJXY : TSKAJXY_concl := TSKAJXY_of_2 TSKAJXY_2_of

end Kepler.Sample
