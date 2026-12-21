/-
The first half of the main statement, stage 52: the clause `ox3q1h` of the real model (for
`OXLZLEZ`; Flyspeck `real_model_ox3q1h_merge` in `packing/OXLZLEZ3.hl`).
-/
import KeplerSample.Ox3q1h

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `real_model_ox3q1h_merge`: the clause `ox3q1h` of `Oxl.RealModel`. -/
theorem cc_ox3q1h (E : LeafEnum V u v n f) (Hox : Flyspeck.P_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) (hn : E.cc.card = 4)
    (hex : ∃ i, E.cc.four i ∧ E.cc.crit i ∧ Oxl.qu E.cc (i + 1) ∧ Oxl.qu E.cc (i + 2) ∧
      Oxl.qu E.cc (i + 3)) :
    0 ≤ ∑ i ∈ Finset.range E.cc.card, E.cc.gg i := by
  obtain ⟨i, h4, hc, q1, q2, q3⟩ := hex
  have hn' : n = 4 := hn
  subst hn'
  have hsa : ∑ k ∈ Finset.range 4, E.cc.azim (i + k) = 2 * π := by
    exact (Oxl.sum_shift E.cc_per_azim i).trans (E.cc_sum_azim hP hS)
  rw [← Oxl.sum_shift E.cc_per_gg i]
  show 0 ≤ ∑ k ∈ Finset.range 4, E.cc.gg (i + k)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hsa ⊢
  have e4 : f (i + 4) = f i := by
    rw [← E.f_mod (i + 4), ← E.f_mod i]
    congr 1
    omega
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h41, s1⟩ := q1
  obtain ⟨⟨⟨-, -⟩, ⟨m1, m2⟩⟩, h42, s2⟩ := q2
  obtain ⟨⟨⟨k1, k2⟩, ⟨l1, l2⟩⟩, h43, s3⟩ := q3
  have s1' : dist (f (i + 1)) (f (i + 1 + 1)) < 2 * Flyspeck.hminus := s1
  have s2' : dist (f (i + 2)) (f (i + 2 + 1)) < 2 * Flyspeck.hminus := s2
  have s3' : dist (f (i + 3)) (f (i + 3 + 1)) < 2 * Flyspeck.hminus := s3
  obtain ⟨g0, z0, c1, d2, d3, d4, d5, d6, -⟩ := E.four_real hP hS hlo hhi h4
  obtain ⟨g1, z1, -, e2, e3, e4', e5, e6, -⟩ := E.four_real hP hS hlo hhi h41
  obtain ⟨g2, z2, -, p2, p3, p4, p5, p6, -⟩ := E.four_real hP hS hlo hhi h42
  obtain ⟨g3, z3, -, t2, t3, t4, t5, t6, -⟩ := E.four_real hP hS hlo hhi h43
  simp only [Nat.add_assoc, Nat.reduceAdd, e4] at b1 b2 m1 m2 l1 l2 s1' s2' s3'
  simp only [Nat.add_assoc, Nat.reduceAdd, e4] at g1 z1 e2 e3 e4' e5 e6
  simp only [Nat.add_assoc, Nat.reduceAdd, e4] at g2 z2 p2 p3 p4 p5 p6
  simp only [Nat.add_assoc, Nat.reduceAdd, e4] at g3 z3 t2 t3 t4 t5 t6
  have hc' : critY (dist (f i) (f (i + 1))) := hc
  rw [quarter_eval _ c1 a1 b1 s1' b2 a2] at g1
  rw [quarter_eval _ c1 b1 m1 s2' m2 b2] at g2
  rw [quarter_eval _ c1 m1 l1 s3' l2 m2] at g3
  have ew : (wt6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
      (dist v (f (i + 1))) (dist v (f i)) : ℝ) = 2 := by
    unfold wt6
    rw [Nat.cast_add, wt3_one c1 l1 a1, wt3_one hc' a2 l2]
    norm_num
  have eb : beta6 (dist u v) (dist u (f i)) (dist u (f (i + 1))) (dist (f i) (f (i + 1)))
      (dist v (f (i + 1))) (dist v (f i)) =
      Flyspeck.beta_bump_force_y (dist u v) (dist u (f i)) (dist u (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i)) := by
    unfold beta6 Flyspeck.beta_bump_force_y
    rw [if_pos ⟨c1, l1, a1, hc', a2, l2⟩]
  rw [ew, eb] at g0
  have key := ox3q1h_merge Hox c1 hc' ⟨t4.1, s3'.le⟩ ⟨p4.1, s2'.le⟩ ⟨e4'.1, s1'.le⟩
    ⟨d2.1, l1.le⟩ ⟨t2.1, m1.le⟩ ⟨p2.1, b1.le⟩ ⟨d3.1, a1.le⟩
    ⟨d6.1, l2.le⟩ ⟨t6.1, m2.le⟩ ⟨p6.1, b2.le⟩ ⟨d5.1, a2.le⟩ (by linarith)
  linarith

end LeafEnum

end Kepler.Sample
