/-
The first half of the main statement, stage 43: the clauses `pema`, `pemb`, `tew` of the real
model (for `OXLZLEZ`; Flyspeck `gamma3_x_gamma3f` in `nonlinear/merge_ineq.hl` and
`real_model_pema`, `real_model_pemb`, `real_model_tew` in `packing/OXLZLEZ3.hl`).
-/
import KeplerSample.BlockY4

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem dih_x_s1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.dih_x x1 x3 x2 x4 x6 x5 = Flyspeck.dih_x x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.dih_x
  rw [show Flyspeck.delta_x x1 x3 x2 x4 x6 x5 = Flyspeck.delta_x x1 x2 x3 x4 x5 x6 by
        unfold Flyspeck.delta_x; ring,
    show Flyspeck.delta_x4 x1 x3 x2 x4 x6 x5 = Flyspeck.delta_x4 x1 x2 x3 x4 x5 x6 by
        unfold Flyspeck.delta_x4; ring]

theorem dih_x_s2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.dih_x x1 x6 x5 x4 x3 x2 = Flyspeck.dih_x x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.dih_x
  rw [show Flyspeck.delta_x x1 x6 x5 x4 x3 x2 = Flyspeck.delta_x x1 x2 x3 x4 x5 x6 by
        unfold Flyspeck.delta_x; ring,
    show Flyspeck.delta_x4 x1 x6 x5 x4 x3 x2 = Flyspeck.delta_x4 x1 x2 x3 x4 x5 x6 by
        unfold Flyspeck.delta_x4; ring]

theorem rad2_x_s1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.rad2_x x1 x3 x2 x4 x6 x5 = Flyspeck.rad2_x x1 x2 x3 x4 x5 x6 := by
  rw [Flyspeck.Derive.rad2_x_eq, Flyspeck.Derive.rad2_x_eq]
  unfold FS.rad2_x
  rw [show FS.rho_x x1 x3 x2 x4 x6 x5 = FS.rho_x x1 x2 x3 x4 x5 x6 by unfold FS.rho_x; ring,
    show FS.delta_x x1 x3 x2 x4 x6 x5 = FS.delta_x x1 x2 x3 x4 x5 x6 by unfold FS.delta_x; ring]

theorem sqrt2_sq : Flyspeck.sqrt2 * Flyspeck.sqrt2 = 2 := by
  rw [sqrt2_fly]
  exact Real.mul_self_sqrt (by norm_num)

theorem lmfun_lfun {y : ℝ} (h : y ≤ 2 * Flyspeck.h0) :
    Flyspeck.lmfun (y / 2) = Flyspeck.lfun (y * (1 / 2)) := by
  unfold Flyspeck.lmfun Flyspeck.lfun
  rw [if_pos (by linarith)]
  ring_nf

theorem lmfun_h0cut (y : ℝ) :
    Flyspeck.lmfun (y / 2) = Flyspeck.lfun (y * (1 / 2)) * Flyspeck.h0cut y := by
  unfold Flyspeck.lmfun Flyspeck.lfun Flyspeck.h0cut
  by_cases h : y ≤ 2 * Flyspeck.h0
  · rw [if_pos (by linarith), if_pos h]
    ring_nf
  · rw [if_neg (by linarith), if_neg h]
    ring

set_option maxHeartbeats 1600000 in
/-- `gamma3_x_gamma3f`. -/
theorem gamma3_x_gamma3f (a b c : ℝ) {y1 y2 y3 : ℝ} (h1 : 0 ≤ y1) (h2 : 0 ≤ y2)
    (h2' : y2 ≤ 2 * Flyspeck.h0) (h3 : 0 ≤ y3) (h3' : y3 ≤ 2 * Flyspeck.h0) :
    Flyspeck.gamma3_x (Flyspeck.h0cut y1) a b c (y1 * y1) (y2 * y2) (y3 * y3) =
      Flyspeck.gamma3f y1 y2 y3 Flyspeck.sqrt2 Flyspeck.lmfun := by
  have e1 : Flyspeck.hsqrt (y1 * y1) = y1 := by
    rw [Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg _), Real.sqrt_mul_self h1]
  have e2 : Flyspeck.hsqrt (y2 * y2) = y2 := by
    rw [Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg _), Real.sqrt_mul_self h2]
  have e3 : Flyspeck.hsqrt (y3 * y3) = y3 := by
    rw [Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg _), Real.sqrt_mul_self h3]
  have s1 : Flyspeck.dih_x (y1 * y1) 2 (y3 * y3) 2 (y2 * y2) 2 =
      Flyspeck.dih_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) :=
    (dih_x_s1 _ _ _ _ _ _).trans (dih_x_s2 _ _ _ _ _ _)
  have s2 : Flyspeck.dih_x (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 =
      Flyspeck.dih_x (y2 * y2) (y3 * y3) 2 2 2 (y1 * y1) :=
    (dih_x_s1 _ _ _ _ _ _).trans (dih_x_s2 _ _ _ _ _ _)
  have s3 : Flyspeck.dih_x (y3 * y3) 2 (y2 * y2) 2 (y1 * y1) 2 =
      Flyspeck.dih_x (y3 * y3) (y1 * y1) 2 2 2 (y2 * y2) :=
    (dih_x_s1 _ _ _ _ _ _).trans (dih_x_s2 _ _ _ _ _ _)
  simp only [Flyspeck.gamma3_x, Flyspeck.vol3f_456, Flyspeck.mk_456, Flyspeck.compose6,
    Flyspeck.scalar6, Flyspeck.uni, Flyspeck.constant6, Flyspeck.two6, Flyspeck.rotate4,
    Flyspeck.rotate5, Flyspeck.rotate6, Flyspeck.proj_x4, Flyspeck.proj_x5, Flyspeck.proj_x6,
    Flyspeck.proj_y4, Flyspeck.proj_y5, Flyspeck.proj_y6, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Flyspeck.sol_x, Flyspeck.gamma3f, Flyspeck.vol3r, Flyspeck.vol3f,
    Flyspeck.vol_y, Flyspeck.y_of_x, Flyspeck.sol_y, Flyspeck.dih_y]
  rw [e1, e2, e3, sqrt2_sq, lmfun_h0cut y1, lmfun_lfun h2', lmfun_lfun h3', s1, s2, s3]
  ring

theorem keep135_unfold (m x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.gamma23_keep135_x m x1 x2 x3 x4 x5 x6 =
      Flyspeck.gamma3_x m 0 0 0 x1 x3 x5 +
        (Flyspeck.dih_x x1 x2 x3 x4 x5 x6 - Flyspeck.dih_x x1 2 x3 2 x5 2) * (1 / 125) := rfl

theorem full8_unfold (m x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.gamma23_full8_x m x1 x2 x3 x4 x5 x6 =
      Flyspeck.gamma3_x m 0 0 0 x1 x2 x6 + Flyspeck.gamma3_x m 0 0 0 x1 x3 x5 +
        (Flyspeck.dih_x x1 x2 x3 x4 x5 x6 -
            (Flyspeck.dih_x x1 x2 2 2 2 x6 + Flyspeck.dih_x x1 2 x3 2 x5 2)) * (1 / 125) := rfl

/-- The angle of a 3-cell, in the form of the functions of the inequalities. -/
theorem dih3_form (y1 y2 y3 : ℝ) :
    Flyspeck.dih_y y1 y2 Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 y3 =
        Flyspeck.dih_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) ∧
      Flyspeck.dih_y y1 y2 Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 y3 =
        Flyspeck.dih_x (y1 * y1) 2 (y2 * y2) 2 (y3 * y3) 2 := by
  have e : Flyspeck.dih_y y1 y2 Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 y3 =
      Flyspeck.dih_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    unfold Flyspeck.dih_y
    rw [sqrt2_sq]
  exact ⟨e, e.trans (dih_x_s1 _ _ _ _ _ _).symm⟩

theorem spine_fin {a b D ang T gg : ℝ} (hb : b ≤ 0) (h1 : a + b * D < T + 0.008 * D)
    (h2 : D ≤ ang) (h3 : T + 0.008 * ang ≤ gg) : a + b * ang ≤ gg := by
  have : b * (ang - D) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by linarith)
  nlinarith

theorem sq_lt_of {x c : ℝ} (h0 : 0 ≤ x) (h : x < c) : x ^ 2 < c ^ 2 :=
  pow_lt_pow_left₀ h h0 (by norm_num)

theorem sq_le_of {x c : ℝ} (h0 : 0 ≤ c) (h : c ≤ x) : c ^ 2 ≤ x ^ 2 :=
  pow_le_pow_left₀ h0 h 2

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

theorem f_mod_succ (E : LeafEnum V u v n f) (i : ℕ) : f (i % n + 1) = f (i + 1) := by
  rw [← E.f_mod (i % n + 1), Nat.mod_add_mod, E.f_mod]

set_option maxHeartbeats 3200000 in
/-- `real_model_pema`, for a block. -/
theorem block_pema (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i)
    (hs : hl [u, v, f i] < 1.34) (hns : ¬ hl [u, v, f (i + 1)] < 1.34)
    (haz : E.hi i - az u v (f 0) (f i) < 1.074) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * (E.hi i - az u v (f 0) (f i)) ≤
      ∑ᶠ X ∈ E.block i, cterm V u v X := by
  obtain ⟨y4, a4, b4, hdih, hrad, -⟩ := E.block_y4 H hP hS hlo hhi hi h4
  obtain ⟨cA, dA, bA1, bA2, -⟩ := E.cellA_explicit H hP hS hi h4
  obtain ⟨-, -, bB1, bB2, -⟩ := E.cellB_explicit H hP hS hi h4
  obtain ⟨h23, -, nB⟩ := E.block_23_008 H hP hS hlo hhi hi h4
  obtain ⟨sm1, sm2⟩ := leaf_eta_small H hP (E.leaf hP i) hlo hs
  obtain ⟨eA, nA0, -⟩ := leaf_eta hP (E.leaf hP i)
  obtain ⟨eB, nB0, -⟩ := leaf_eta hP (E.leaf hP (i + 1))
  have hB2 : hl [u, v, f (i + 1)] < √2 := (E.leaf hP (i + 1)).2
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  have hy1 := hlo
  have hy1' := hhi
  rw [hl_pair] at hy1 hy1'
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  have r := H.PEMKWKU (dist u v) (dist u (f (i + 1))) (dist u (f i)) y4 (dist v (f i))
    (dist v (f (i + 1)))
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  have hD : Flyspeck.dih_y (dist u v) (dist u (f (i + 1))) (dist u (f i)) y4 (dist v (f i))
      (dist v (f (i + 1))) = Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4
      (dist v (f (i + 1))) (dist v (f i)) := dih_y_sym _ _ _ _ _ _
  rcases r ⟨by linarith, by linarith⟩ bB1 ⟨bA1.1, sm1.le⟩ ⟨a4, b4⟩ ⟨bA2.1, sm2.le⟩ bB2 with
    r | r | r | r | r | r
  · rw [keep135_unfold, gamma3_x_gamma3f 0 0 0 (by linarith) (by linarith)
      (by unfold Flyspeck.h0; linarith) (by linarith) (by unfold Flyspeck.h0; linarith),
      ← (dih3_form _ _ _).2, ← dA, hD] at r
    rw [wt3_one hc sm1 sm2, div_one] at cA
    have r' : Flyspeck.dih_x (dist u v * dist u v) (dist u (f (i + 1)) * dist u (f (i + 1)))
        (dist u (f i) * dist u (f i)) (y4 * y4) (dist v (f i) * dist v (f i))
        (dist v (f (i + 1)) * dist v (f (i + 1))) =
        Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4
          (dist v (f (i + 1))) (dist v (f i)) := hD
    rw [r'] at r
    refine spine_fin (by rw [Oxl.b_val]; norm_num) (T := cterm V u v (E.cellA i) -
      0.008 * dihX V (E.cellA i) u v) ?_ hdih (by linarith)
    rw [cA]
    linarith
  · rw [rad2_x_s1] at r
    linarith
  · rw [hD] at r
    linarith
  · rw [← eB] at r
    have := (Real.lt_sqrt nB0).1 hB2
    linarith
  · rw [← eB] at r
    have := sq_le_of (by norm_num) (not_lt.1 hns)
    norm_num at this r
    linarith
  · rw [← eA] at r
    have := sq_lt_of nA0 hs
    norm_num at this r
    linarith

set_option maxHeartbeats 3200000 in
/-- `real_model_pemb`, for a block. -/
theorem block_pemb (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i)
    (hns : ¬ hl [u, v, f i] < 1.34) (hs : hl [u, v, f (i + 1)] < 1.34)
    (haz : E.hi i - az u v (f 0) (f i) < 1.074) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * (E.hi i - az u v (f 0) (f i)) ≤
      ∑ᶠ X ∈ E.block i, cterm V u v X := by
  obtain ⟨y4, a4, b4, hdih, hrad, -⟩ := E.block_y4 H hP hS hlo hhi hi h4
  obtain ⟨-, -, bA1, bA2, -⟩ := E.cellA_explicit H hP hS hi h4
  obtain ⟨cB, dB, bB1, bB2, -⟩ := E.cellB_explicit H hP hS hi h4
  obtain ⟨h23, nA, -⟩ := E.block_23_008 H hP hS hlo hhi hi h4
  obtain ⟨sm1, sm2⟩ := leaf_eta_small H hP (E.leaf hP (i + 1)) hlo hs
  obtain ⟨eA, nA0, -⟩ := leaf_eta hP (E.leaf hP i)
  obtain ⟨eB, nB0, -⟩ := leaf_eta hP (E.leaf hP (i + 1))
  have hA2 : hl [u, v, f i] < √2 := (E.leaf hP i).2
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  have hy1 := hlo
  have hy1' := hhi
  rw [hl_pair] at hy1 hy1'
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  have r := H.PEMKWKU (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4 (dist v (f (i + 1)))
    (dist v (f i))
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  rcases r ⟨by linarith, by linarith⟩ bA1 ⟨bB1.1, sm1.le⟩ ⟨a4, b4⟩ ⟨bB2.1, sm2.le⟩ bA2 with
    r | r | r | r | r | r
  · rw [keep135_unfold, gamma3_x_gamma3f 0 0 0 (by linarith) (by linarith)
      (by unfold Flyspeck.h0; linarith) (by linarith) (by unfold Flyspeck.h0; linarith),
      ← (dih3_form _ _ _).2, ← dB] at r
    rw [wt3_one hc sm1 sm2, div_one] at cB
    have r' : Flyspeck.dih_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1))) (y4 * y4)
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) =
        Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4
          (dist v (f (i + 1))) (dist v (f i)) := rfl
    rw [r'] at r
    refine spine_fin (by rw [Oxl.b_val]; norm_num) (T := cterm V u v (E.cellB i) -
      0.008 * dihX V (E.cellB i) u v) ?_ hdih (by linarith)
    rw [cB]
    linarith
  · linarith
  · linarith
  · rw [← eA] at r
    have := (Real.lt_sqrt nA0).1 hA2
    linarith
  · rw [← eA] at r
    have := sq_le_of (by norm_num) (not_lt.1 hns)
    norm_num at this r
    linarith
  · rw [← eB] at r
    have := sq_lt_of nB0 hs
    norm_num at this r
    linarith

set_option maxHeartbeats 3200000 in
/-- `real_model_tew`, for a block. -/
theorem block_tew (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i)
    (hsA : hl [u, v, f i] < 1.34) (hsB : hl [u, v, f (i + 1)] < 1.34) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * (E.hi i - az u v (f 0) (f i)) ≤
      ∑ᶠ X ∈ E.block i, cterm V u v X := by
  obtain ⟨y4, a4, b4, hdih, hrad, -⟩ := E.block_y4 H hP hS hlo hhi hi h4
  obtain ⟨cA, dA, bA1, bA2, -⟩ := E.cellA_explicit H hP hS hi h4
  obtain ⟨cB, dB, bB1, bB2, -⟩ := E.cellB_explicit H hP hS hi h4
  obtain ⟨h23, -, -⟩ := E.block_23_008 H hP hS hlo hhi hi h4
  obtain ⟨sA1, sA2⟩ := leaf_eta_small H hP (E.leaf hP i) hlo hsA
  obtain ⟨sB1, sB2⟩ := leaf_eta_small H hP (E.leaf hP (i + 1)) hlo hsB
  obtain ⟨eA, nA0, -⟩ := leaf_eta hP (E.leaf hP i)
  obtain ⟨eB, nB0, -⟩ := leaf_eta hP (E.leaf hP (i + 1))
  have hm := Flyspeck.Derive.hminus_lo
  have hm' := Flyspeck.Derive.hminus_hi
  have hy1 := hlo
  have hy1' := hhi
  rw [hl_pair] at hy1 hy1'
  have hc : critY (dist u v) := ⟨by linarith, by linarith⟩
  have r := H.TEWNSCJ (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4 (dist v (f (i + 1)))
    (dist v (f i))
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
  rcases r ⟨by linarith, by linarith⟩ ⟨bA1.1, sA1.le⟩ ⟨bB1.1, sB1.le⟩ ⟨a4, b4⟩
    ⟨bB2.1, sB2.le⟩ ⟨bA2.1, sA2.le⟩ with r | r | r | r
  · rw [full8_unfold, gamma3_x_gamma3f 0 0 0 (by linarith) (by linarith)
      (by unfold Flyspeck.h0; linarith) (by linarith) (by unfold Flyspeck.h0; linarith),
      gamma3_x_gamma3f 0 0 0 (by linarith) (by linarith)
      (by unfold Flyspeck.h0; linarith) (by linarith) (by unfold Flyspeck.h0; linarith),
      ← (dih3_form _ _ _).2, ← (dih3_form _ _ _).1, ← dA, ← dB] at r
    rw [wt3_one hc sA1 sA2, div_one] at cA
    rw [wt3_one hc sB1 sB2, div_one] at cB
    have r' : Flyspeck.dih_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1))) (y4 * y4)
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) =
        Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4
          (dist v (f (i + 1))) (dist v (f i)) := rfl
    rw [r'] at r
    refine spine_fin (by rw [Oxl.b_val]; norm_num) (T := (cterm V u v (E.cellA i) -
      0.008 * dihX V (E.cellA i) u v) + (cterm V u v (E.cellB i) -
      0.008 * dihX V (E.cellB i) u v)) ?_ hdih (by linarith)
    rw [cA, cB]
    linarith
  · linarith
  · rw [← eA] at r
    have := sq_lt_of nA0 hsA
    norm_num at this r
    linarith
  · rw [← eB] at r
    have := sq_lt_of nB0 hsB
    norm_num at this r
    linarith

/-- `real_model_pema`: the clause `pema` of `Oxl.RealModel`. -/
theorem cc_pema (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qy E.cc i) (h0 : E.cc.smallEta i)
    (h1 : ¬ E.cc.smallEta (i + 1)) (haz : E.cc.azim i < 1.074) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * E.cc.azim i ≤ E.cc.gg i := by
  have h0' : hl [u, v, f (i % n)] < 1.34 := by rw [E.f_mod]; exact h0
  have h1' : ¬ hl [u, v, f (i % n + 1)] < 1.34 := by rw [E.f_mod_succ]; exact h1
  exact E.block_pema H hP hS hlo hhi (Nat.mod_lt i E.pos) hq h0' h1' haz

/-- `real_model_pemb`: the clause `pemb` of `Oxl.RealModel`. -/
theorem cc_pemb (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qy E.cc i) (h0 : ¬ E.cc.smallEta i)
    (h1 : E.cc.smallEta (i + 1)) (haz : E.cc.azim i < 1.074) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * E.cc.azim i ≤ E.cc.gg i := by
  have h0' : ¬ hl [u, v, f (i % n)] < 1.34 := by rw [E.f_mod]; exact h0
  have h1' : hl [u, v, f (i % n + 1)] < 1.34 := by rw [E.f_mod_succ]; exact h1
  exact E.block_pemb H hP hS hlo hhi (Nat.mod_lt i E.pos) hq h0' h1' haz

/-- `real_model_tew`: the clause `tew` of `Oxl.RealModel`. -/
theorem cc_tew (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (i : ℕ) (hq : Oxl.qy E.cc i) (h0 : E.cc.smallEta i)
    (h1 : E.cc.smallEta (i + 1)) :
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * E.cc.azim i ≤ E.cc.gg i := by
  have h0' : hl [u, v, f (i % n)] < 1.34 := by rw [E.f_mod]; exact h0
  have h1' : hl [u, v, f (i % n + 1)] < 1.34 := by rw [E.f_mod_succ]; exact h1
  exact E.block_tew H hP hS hlo hhi (Nat.mod_lt i E.pos) hq h0' h1'

end LeafEnum

end Kepler.Sample
