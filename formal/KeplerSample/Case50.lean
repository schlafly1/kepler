/-
Sample port: `case50_ineq` of Flyspeck's `KCBLRQC` (`tame/ssreflect/KCBLRQC-compiled.hl`).

* `case50_ineq`: at a node of type `(5, 0, 0)`, `0.04 ≤ 5 t3`.

The nonlinear inequalities `4652969746 1` and `4652969746 2` and `lpMainEstimate` are hypotheses.
-/
import KeplerSample.PIneq

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-- `case50_ineq`. -/
theorem case50_ineq (h : contravening V) (hmain : lpMainEstimate)
    (i1 : Flyspeck.r_4652969746_1) (i2 : Flyspeck.r_4652969746_2) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (ht : (hypermapOfFan V (ESTD V)).typeOfNode d = (5, 0, 0)) :
    1 / 25 ≤ 5 * aTau (fun n => n = 3) V d := by
  unfold Hypermap.typeOfNode at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨e3, e4, e5⟩ := ht
  have hfin := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd (fun n => n = 3)
  have hc : ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard = 5 := by
    rw [← (type_card h hd).1]; exact e3
  -- the sums
  have hang := anglesum h hd
  rw [e3, e4, e5] at hang
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at hang
  have hA5 : (5 : ℝ) * aAzim (fun n => n = 3) V d =
      ∑ᶠ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d, azimDart V (ESTD V) y := by
    have := ncard_mul_div hfin (fun y => azimDart V (ESTD V) y)
    rw [hc] at this
    unfold aAzim
    rw [hc]
    exact_mod_cast this
  have hT5 : (5 : ℝ) * aTau (fun n => n = 3) V d =
      ∑ᶠ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d,
        tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) := by
    have := ncard_mul_div hfin
      (fun y => tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y))
    rw [hc] at this
    unfold aTau
    rw [hc]
    exact_mod_cast this
  rw [hA5] at hang
  rw [hT5]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hang ⊢
  -- the darts
  have hdart : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d,
      0 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) ∧
      (1 / 25 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) ∨
        1 / 125 - 39 / 125 * (2 * π / 5) ≤
          tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) -
            39 / 125 * azimDart V (ESTD V) y) := by
    intro y hy
    have hyD := Hypermap.node_subset _ hd hy.1
    have h3 : ((hypermapOfFan V (ESTD V)).face y).ncard = 3 := hy.2
    refine ⟨?_, ?_⟩
    · have := adm1 h hmain y hyD
      rw [h3] at this
      simpa [dTame] using this
    · obtain ⟨y1, y2, y3, y4, y5, y6, ea, et, b1, b2, b3, b4, b5, b6⟩ := tri_dart_taum h hyD h3
      rw [ea, et]
      rcases le_total (21771 / 10000 : ℝ) y4 with h4 | h4
      · left
        have key := i1 y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.r_4652969746_1, Flyspeck.ineq] at key
        have := key b1 b2 b3 ⟨h4, b4.2⟩ b5 b6
        linarith
      · right
        have key := i2 y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.r_4652969746_2, Flyspeck.ineq] at key
        have := key b1 b2 b3 ⟨b4.1, h4⟩ b5 b6
        linarith
  by_cases hex : ∃ y ∈ hfin.toFinset,
      1 / 25 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y)
  · obtain ⟨y, hy, hle⟩ := hex
    have := Finset.single_le_sum
      (f := fun y => tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y))
      (fun i hi => (hdart i ((Finite.mem_toFinset hfin).1 hi)).1) hy
    exact hle.trans this
  · push_neg at hex
    have := Finset.card_nsmul_le_sum hfin.toFinset
      (fun y => tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) -
        39 / 125 * azimDart V (ESTD V) y) (1 / 125 - 39 / 125 * (2 * π / 5))
      (fun y hy => by
        rcases (hdart y ((Finite.mem_toFinset hfin).1 hy)).2 with h1 | h1
        · exact absurd h1 (not_le.2 (hex y hy))
        · exact h1)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, nsmul_eq_mul,
      ← ncard_eq_toFinset_card _ hfin, hc, hang] at this
    push_cast at this
    linarith

end Kepler.Sample
