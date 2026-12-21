/-
The first half of the main statement, stage 52: the inequality for three quarters and a
4-cell around a critical edge (for `OXLZLEZ`; Flyspeck `combinator_lemma`, `mk13ner`,
`ox3q1h_merge` in `nonlinear/merge_ineq.hl`).

The hypothesis `ox3q1h` is 46 cases of 5 records: one for each of the four cells, and a
linear one that makes the four add up.  `ox_case_n` is the inequality on the domain of the
case `n`; `ox3q1h_merge` is the inequality on the whole domain, the 46 domains covering it.

This file is written by a script (`gen_ox.py`), from the domains of the records.
-/
import KeplerSample.FourZtg

namespace Kepler.Sample
open Real

set_option maxHeartbeats 1600000

theorem ox_case_0 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_0 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_0 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_0 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_0 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_0 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_1 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_1 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_1 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_1 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_1 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_1 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_2 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_2 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_2 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_2 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_2 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_2 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_3 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_3 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_3 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_3 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_3 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_3 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_4 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_4 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_4 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_4 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_4 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_4 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_5 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_5 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_5 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_5 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_5 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_5 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_6 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_6 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_6 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_6 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_6 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_6 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_7 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (63/25 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_7 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_7 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_7 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_7 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_7 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_8 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_8 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_8 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_8 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_8 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_8 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_9 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_9 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_9 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_9 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_9 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_9 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_10 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_10 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_10 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_10 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_10 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_10 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_11 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_11 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_11 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_11 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_11 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_11 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_12 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_12 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_12 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_12 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_12 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_12 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_13 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_13 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_13 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_13 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_13 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_13 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_14 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_14 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_14 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_14 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_14 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_14 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_15 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (26181/10000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_15 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_15 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_15 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_15 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_15 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_16 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_16 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_16 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_16 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_16 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_16 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_17 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_17 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_17 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_17 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_17 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_17 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_18 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_18 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_18 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_18 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_18 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_18 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_19 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (10407/4000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_19 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_19 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_19 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_19 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_19 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_20 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (10407/4000 : ℝ))
    (hc1 : (25527/10000 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_20 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_20 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_20 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_20 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_20 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_21 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (10407/4000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (25527/10000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_21 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_21 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_21 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_21 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_21 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_22 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_22 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_22 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_22 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_22 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_22 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_23 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_23 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_23 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_23 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_23 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_23 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_24 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_24 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_24 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_24 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_24 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_24 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_25 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (25527/10000 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_25 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_25 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_25 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_25 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_25 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_26 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_26 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_26 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_26 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_26 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_26 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_27 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_27 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_27 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_27 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_27 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_27 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_28 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_28 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_28 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_28 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_28 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_28 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_29 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (50727/20000 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (26181/10000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_29 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_29 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_29 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_29 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_29 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_30 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (50727/20000 : ℝ))
    (hc1 : (26181/10000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_30 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_30 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_30 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_30 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_30 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_31 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (26181/10000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_31 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_31 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_31 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_31 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_31 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_32 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_32 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_32 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_32 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_32 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_32 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_33 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_33 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_33 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_33 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_33 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_33 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_34 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_34 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_34 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_34 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_34 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_34 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_35 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_35 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_35 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_35 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_35 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_35 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_36 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_36 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_36 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_36 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_36 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_36 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_37 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_37 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_37 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_37 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_37 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_37 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_38 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_38 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_38 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_38 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_38 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_38 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_39 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (26181/10000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_39 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_39 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_39 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_39 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_39 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_40 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_40 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_40 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_40 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_40 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_40 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_41 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_41 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_41 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_41 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_41 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_41 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_42 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c2 ∧ c2 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_42 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_42 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_42 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_42 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_42 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_43 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (10407/4000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_43 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_43 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_43 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_43 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_43 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_44 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (10407/4000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_44 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_44 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_44 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_44 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_44 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_case_45 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_45 y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_45 y a12 a14 c1 b14 b12
  have r2 := Hox.OXLZLEZ_6346351218_2_45 y a23 a12 c2 b12 b23
  have r3 := Hox.OXLZLEZ_6346351218_3_45 y a34 a23 c3 b23 b34
  have r4 := Hox.OXLZLEZ_6346351218_4_45 y a14 a34 c4 b34 b14
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

theorem ox_cell_0 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c2 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total y (10407/4000 : ℝ) with h | h
      ·
        exact ox_case_44 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_43 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_42 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_38 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_35 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_41 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_38 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_37 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_35 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_1 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c4 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_40 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_38 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_37 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_36 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      exact ox_case_35 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_2 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (26181/10000 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_0 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_1 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_3 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (26181/10000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c4 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_39 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_38 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_37 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_36 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      exact ox_case_35 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_4 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total y (26181/10000 : ℝ) with h | h
  ·
    exact ox_cell_2 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_3 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_5 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total y (12927/5000 : ℝ) with h | h
  ·
    rcases le_total y (63/25 : ℝ) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_7 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_6 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_5 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_45 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_35 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_34 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_4 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_6 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (63/25 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_5 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total y (63/25 : ℝ) with h | h
    ·
      exact ox_case_4 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_33 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_7 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c2 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c1 (26181/10000 : ℝ) with h | h
    ·
      rcases le_total c1 (12927/5000 : ℝ) with h | h
      ·
        exact ox_case_32 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_31 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total y (50727/20000 : ℝ) with h | h
      ·
        exact ox_case_30 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_29 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c1 (12927/5000 : ℝ) with h | h
      ·
        exact ox_case_32 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_28 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_24 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_8 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c1 (12927/5000 : ℝ) with h | h
      ·
        exact ox_case_32 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_27 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_24 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_23 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_9 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_7 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_8 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_10 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c1 (12927/5000 : ℝ) with h | h
      ·
        exact ox_case_32 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_26 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_24 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_23 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_11 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_22 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_8 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_12 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (25527/10000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_11 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_13 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (25527/10000 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c1 (12927/5000 : ℝ) with h | h
      ·
        exact ox_case_32 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_25 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_24 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_23 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_14 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (25527/10000 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_13 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_22 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_8 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_15 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (12927/5000 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total y (25527/10000 : ℝ) with h | h
  ·
    exact ox_cell_12 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_14 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_16 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c2 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total y (10407/4000 : ℝ) with h | h
    ·
      rcases le_total c1 (25527/10000 : ℝ) with h | h
      ·
        exact ox_case_21 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_20 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total y (26181/10000 : ℝ) with h | h
      ·
        exact ox_case_19 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_15 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total y (26181/10000 : ℝ) with h | h
      ·
        exact ox_case_18 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_15 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_13 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_17 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total y (26181/10000 : ℝ) with h | h
      ·
        exact ox_case_17 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_15 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_13 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_12 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_18 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_16 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_17 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_19 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus))
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total y (26181/10000 : ℝ) with h | h
      ·
        exact ox_case_16 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_15 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_13 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_12 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_20 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_19 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_11 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_8 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_21 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (12927/5000 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((7/4 : ℝ) + (1/4 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_18 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_20 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_22 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus))
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c4 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
  ·
    rcases le_total c3 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c2 ((3/2 : ℝ) + (1/2 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_14 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_13 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_12 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_11 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_8 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_23 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (12927/5000 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
  ·
    exact ox_cell_22 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        exact ox_case_10 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_9 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_8 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_24 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (12927/5000 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c1 (12927/5000 : ℝ) with h | h
  ·
    exact ox_cell_21 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_23 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_25 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (63/25 : ℝ) ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total y (12927/5000 : ℝ) with h | h
  ·
    exact ox_cell_15 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_24 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_26 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (63/25 : ℝ) ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total y (63/25 : ℝ) with h | h
  ·
    rcases le_total c4 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
    ·
      rcases le_total c3 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
      ·
        rcases le_total c2 ((1/1 : ℝ) + (1/1 : ℝ) * Flyspeck.hminus) with h | h
        ·
          exact ox_case_3 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
        ·
          exact ox_case_2 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
      ·
        exact ox_case_1 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
    ·
      exact ox_case_0 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_25 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

theorem ox_cell_27 (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : (2/1 : ℝ) * Flyspeck.hminus ≤ y ∧ y ≤ (6627/2500 : ℝ))
    (hc1 : (2/1 : ℝ) * Flyspeck.hminus ≤ c1 ∧ c1 ≤ (6627/2500 : ℝ))
    (hc2 : (2/1 : ℝ) ≤ c2 ∧ c2 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc3 : (2/1 : ℝ) ≤ c3 ∧ c3 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (hc4 : (2/1 : ℝ) ≤ c4 ∧ c4 ≤ (2/1 : ℝ) * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  rcases le_total c1 (63/25 : ℝ) with h | h
  ·
    exact ox_cell_6 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs
  ·
    exact ox_cell_26 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

/-- `ox3q1h_merge`. -/
theorem ox3q1h_merge (Hox : Flyspeck.P_ox3q1h)
    {y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}
    (hy : 2 * Flyspeck.hminus ≤ y ∧ y ≤ 2 * Flyspeck.hplus)
    (hc1 : 2 * Flyspeck.hminus ≤ c1 ∧ c1 ≤ 2 * Flyspeck.hplus)
    (hc2 : 2 ≤ c2 ∧ c2 ≤ 2 * Flyspeck.hminus) (hc3 : 2 ≤ c3 ∧ c3 ≤ 2 * Flyspeck.hminus)
    (hc4 : 2 ≤ c4 ∧ c4 ≤ 2 * Flyspeck.hminus)
    (ha12 : 2 ≤ a12 ∧ a12 ≤ 2 * Flyspeck.hminus)
    (ha23 : 2 ≤ a23 ∧ a23 ≤ 2 * Flyspeck.hminus)
    (ha34 : 2 ≤ a34 ∧ a34 ≤ 2 * Flyspeck.hminus)
    (ha14 : 2 ≤ a14 ∧ a14 ≤ 2 * Flyspeck.hminus)
    (hb12 : 2 ≤ b12 ∧ b12 ≤ 2 * Flyspeck.hminus)
    (hb23 : 2 ≤ b23 ∧ b23 ≤ 2 * Flyspeck.hminus)
    (hb34 : 2 ≤ b34 ∧ b34 ≤ 2 * Flyspeck.hminus)
    (hb14 : 2 ≤ b14 ∧ b14 ≤ 2 * Flyspeck.hminus)
    (hs : Flyspeck.dih_y y a12 a14 c1 b14 b12 + Flyspeck.dih_y y a23 a12 c2 b12 b23 + Flyspeck.dih_y y a34 a23 c3 b23 b34 +
      Flyspeck.dih_y y a14 a34 c4 b34 b14 = 2 * π) :
    0 < Flyspeck.gamma4fgcy y a12 a14 c1 b14 b12 Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y y a12 a14 c1 b14 b12 +
      Flyspeck.gamma4fgcy y a23 a12 c2 b12 b23 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a34 a23 c3 b23 b34 Flyspeck.lmfun +
      Flyspeck.gamma4fgcy y a14 a34 c4 b34 b14 Flyspeck.lmfun := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  exact ox_cell_27 Hox ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs

end Kepler.Sample
