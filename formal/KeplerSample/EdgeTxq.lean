/-
The first half of the main statement, stage 44: the clause `txq` of the real model (for
`OXLZLEZ`; Flyspeck `IXPOTPA_MERGED`, `TXQTPVC_MERGED`, `real_model_txq` in
`packing/OXLZLEZ3.hl`; the bounds of the tangent are proved by bounds of the arctangent).
-/
import KeplerSample.EdgePem
import KeplerSample.QuadRev

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `Δ` of four points. -/
theorem delta_tetra (u v a b : Space) :
    FS.delta_x (dist u v * dist u v) (dist u a * dist u a) (dist u b * dist u b)
        (dist a b * dist a b) (dist v b * dist v b) (dist v a * dist v a) =
      4 * triple (v - u) (a - u) (b - u) ^ 2 := by
  have e := delta_x_triple (v - u) (a - u) (b - u)
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_sub_right, dist_sub_right,
    dist_sub_right] at e
  rw [← e, dist_comm v u, dist_comm a u, dist_comm b u]
  ring_nf

/-- The form of `dih_y` with the arctangent, and what the bounds `1.946`, `2.089` of the
angle give (Flyspeck `lindihpi_lt_y`, `lindihpi_gt_y`, `c2089`, `c1946`). -/
theorem dih_tan_bounds {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hlo : 1.946 ≤ Flyspeck.dih_y y1 y2 y3 y4 y5 y6)
    (hhi : Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ≤ 2.089) :
    FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 ∧
      307 / 100 * FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 ≤
        4 * (y1 * y1 *
          FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) ∧
      4 * (y1 * y1 * FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) ≤
        129 / 20 *
          FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 := by
  rw [Flyspeck.Derive.dih_y_eq h1 hd] at hlo hhi
  unfold FS.dih_x at hlo hhi
  obtain ⟨D, hD⟩ : ∃ D, D =
    FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := ⟨_, rfl⟩
  obtain ⟨D4, hD4⟩ : ∃ D, D =
    FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := ⟨_, rfl⟩
  rw [← hD] at hd hlo hhi ⊢
  rw [← hD4] at hlo hhi ⊢
  have hx : 0 < 4 * (y1 * y1) * D := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = √(4 * (y1 * y1) * D) := ⟨_, rfl⟩
  rw [← hs] at hlo hhi
  have s0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hx
  have ss : s ^ 2 = 4 * (y1 * y1) * D := by rw [hs]; exact Real.sq_sqrt hx.le
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q0 : 0 < -D4 / s := by
    by_contra hc
    have := Real.arctan_strictMono.monotone (not_lt.1 hc)
    rw [Real.arctan_zero] at this
    linarith
  have w0 : 0 < -D4 := by
    by_contra hc
    exact absurd q0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) s0.le))
  have b1 : -D4 / s ≤ 5707 / 10000 := by
    by_contra hc
    have h := Real.arctan_strictMono.monotone (not_le.1 hc).le
    have h' := arctan_lo11 (x := 5707 / 10000) (by norm_num)
    norm_num at h'
    linarith
  have b2 : 39376 / 100000 ≤ -D4 / s := by
    by_contra hc
    have h := Real.arctan_strictMono.monotone (not_le.1 hc).le
    have h' := arctan_hi9 (x := 39376 / 100000) (by norm_num)
    norm_num at h'
    linarith
  rw [div_le_iff₀ s0] at b1
  rw [le_div_iff₀ s0] at b2
  have e1 : (-D4) ^ 2 ≤ (5707 / 10000 * s) ^ 2 := pow_le_pow_left₀ w0.le b1 2
  have e2 : (39376 / 100000 * s) ^ 2 ≤ (-D4) ^ 2 := pow_le_pow_left₀ (by positivity) b2 2
  have sp : 0 < s ^ 2 := by positivity
  refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

set_option maxHeartbeats 3200000 in
/-- `real_model_txq`, for a block. -/
theorem block_txq (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i)
    (hsA : hl [u, v, f i] < 1.34) (hsB : hl [u, v, f (i + 1)] < 1.34)
    (ha1 : 1.946 ≤ E.hi i - az u v (f 0) (f i)) (ha2 : E.hi i - az u v (f 0) (f i) ≤ 2.089) :
    3 * Oxl.ccEps ≤ ∑ᶠ X ∈ E.block i, cterm V u v X := by
  have p1 := Real.pi_gt_d4
  obtain ⟨hT, hdih⟩ := E.block_dih hP hS hi (by linarith)
  obtain ⟨cA, dA, bA1, bA2, -⟩ := E.cellA_explicit H hP hS hi h4
  obtain ⟨cB, dB, bB1, bB2, -⟩ := E.cellB_explicit H hP hS hi h4
  obtain ⟨h23, -, -⟩ := E.block_23_008 H hP hS hlo hhi hi h4
  obtain ⟨sA1, sA2⟩ := leaf_eta_small H hP (E.leaf hP i) hlo hsA
  obtain ⟨sB1, sB2⟩ := leaf_eta_small H hP (E.leaf hP (i + 1)) hlo hsB
  obtain ⟨eA, nA0, -⟩ := leaf_eta hP (E.leaf hP i)
  obtain ⟨eB, nB0, -⟩ := leaf_eta hP (E.leaf hP (i + 1))
  obtain ⟨-, -, hAV, -, -, -⟩ := leaf_basic hP (E.leaf hP i)
  obtain ⟨-, -, hBV, -, -, -⟩ := leaf_basic hP (E.leaf hP (i + 1))
  have hd2 : 2 ≤ dist (f i) (f (i + 1)) := hP _ hAV _ hBV (E.f_succ_ne hP hi).symm
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  have hy1 := hlo
  have hy1' := hhi
  rw [hl_pair] at hy1 hy1'
  have h1 : 0 < dist u v := by linarith
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  have hdel : 0 < FS.delta_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
      (dist u (f (i + 1)) * dist u (f (i + 1)))
      (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
      (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) := by
    rw [delta_tetra]
    positivity
  rw [wt3_one hc sA1 sA2, div_one] at cA
  rw [wt3_one hc sB1 sB2, div_one] at cB
  rw [hdih] at ha1 ha2
  have fin : Flyspeck.gamma23_full8_x (Flyspeck.h0cut (dist u v)) (dist u v * dist u v)
      (dist u (f i) * dist u (f i)) (dist u (f (i + 1)) * dist u (f (i + 1)))
      (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
      (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) >
      3 * (57 / 10000) → 3 * Oxl.ccEps ≤ ∑ᶠ X ∈ E.block i, cterm V u v X := by
    intro r
    rw [full8_unfold, gamma3_x_gamma3f 0 0 0 (by linarith) (by linarith)
      (by unfold Flyspeck.h0; linarith) (by linarith) (by unfold Flyspeck.h0; linarith),
      gamma3_x_gamma3f 0 0 0 (by linarith) (by linarith)
      (by unfold Flyspeck.h0; linarith) (by linarith) (by unfold Flyspeck.h0; linarith),
      ← (dih3_form _ _ _).2, ← (dih3_form _ _ _).1, ← dA, ← dB, ← cA, ← cB] at r
    have r' : Flyspeck.dih_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1)))
        (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) =
        Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i)) := rfl
    rw [r', ← hdih] at r
    unfold Oxl.ccEps
    linarith
  have etaA : ¬ Flyspeck.eta_y (dist u v) (dist u (f i)) (dist v (f i)) ^ 2 >
      (67 / 50 : ℝ) ^ 2 := by
    intro r
    rw [← eA] at r
    have := sq_lt_of nA0 hsA
    norm_num at this r
    linarith
  have etaB : ¬ Flyspeck.eta_y (dist u v) (dist u (f (i + 1))) (dist v (f (i + 1))) ^ 2 >
      (67 / 50 : ℝ) ^ 2 := by
    intro r
    rw [← eB] at r
    have := sq_lt_of nB0 hsB
    norm_num at this r
    linarith
  rcases le_or_gt (dist (f i) (f (i + 1))) Flyspeck.sqrt8 with hd | hd
  · have r := H.TXQTPVC (dist u v) (dist u (f i)) (dist u (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i))
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    rcases r ⟨by linarith, by linarith⟩ ⟨bA1.1, sA1.le⟩ ⟨bB1.1, sB1.le⟩ ⟨hd2, hd⟩
      ⟨bB2.1, sB2.le⟩ ⟨bA2.1, sA2.le⟩ with r | r | r | r | r | r
    · exact fin r
    · have := E.block_rad hP hS hi h4 hT
      linarith
    · norm_num at r ha2
      linarith
    · norm_num at r ha1
      linarith
    · exact absurd r etaA
    · exact absurd r etaB
  · obtain ⟨t1, t2, t3⟩ := dih_tan_bounds h1 hdel ha1 ha2
    have tri : dist (f i) (f (i + 1)) ≤ dist v (f i) + dist v (f (i + 1)) := by
      have := dist_triangle (f i) v (f (i + 1))
      rwa [dist_comm (f i) v] at this
    have r := H.IXPOTPA (dist u v) (dist u (f i)) (dist u (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i))
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.delta_y, Flyspeck.delta4_y,
      Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y, Flyspeck.x1_delta_x,
      Flyspeck.delta4_squared_x, Flyspeck.Derive.delta_x_eq,
      Flyspeck.Derive.delta_x4_eq] at r
    rcases r ⟨by linarith, by linarith⟩ ⟨bA1.1, sA1.le⟩ ⟨bB1.1, sB1.le⟩
      ⟨hd.le, by linarith⟩ ⟨bB2.1, sB2.le⟩ ⟨bA2.1, sA2.le⟩ with r | r | r | r | r | r | r
    · linarith
    · linarith
    · linarith
    · linarith
    · exact absurd r etaA
    · exact absurd r etaB
    · exact fin r

/-- `real_model_txq`: the clause `txq` of `Oxl.RealModel`. -/
theorem cc_txq (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qy E.cc i) (h0 : E.cc.smallEta i)
    (h1 : E.cc.smallEta (i + 1)) (ha1 : 1.946 ≤ E.cc.azim i) (ha2 : E.cc.azim i ≤ 2.089) :
    3 * Oxl.ccEps ≤ E.cc.gg i := by
  have h0' : hl [u, v, f (i % n)] < 1.34 := by rw [E.f_mod]; exact h0
  have h1' : hl [u, v, f (i % n + 1)] < 1.34 := by rw [E.f_mod_succ]; exact h1
  exact E.block_txq H hP hS hlo hhi (Nat.mod_lt i E.pos) hq h0' h1' ha1 ha2

end LeafEnum

end Kepler.Sample
