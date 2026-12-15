/-
Sample port: `q3_ineq` and `q4_ineq` of Flyspeck's `KCBLRQC`
(`tame/ssreflect/KCBLRQC-compiled.hl`, with `ineq119_tauVEF`, `ineq120_tauVEF` of
`formal_lp/hypermap/ineqs/lp_ineqs_quads.vhl` and `dart4_y4'_hi`).

* `quad_4240815464_a_concl`, `quad_3862621143_revised_concl`: the conclusions of the two lemmas
  of `local/lp_details.hl` (there they follow from `quad_nonlinear_v10`); they are hypotheses
  here. The first is proved in `QuadA.lean`, the second in `QuadRev.lean`;
* `quad_diag_hi`: a diagonal of a face with four darts is at most `4.37` (`dart4_y4'_hi`);
* `q3_ineq`: at a node with a quadrilateral, `1.433 ≤ t4 + 0.7573 a4`;
* `q4_ineq`: at a node with a quadrilateral, `-0.777 ≤ t4 - 0.453 a4`.

The nonlinear inequalities `3287695934` and `3862621143 side` and `lpMainEstimate` are
hypotheses.
-/
import KeplerSample.QuadTau

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-- The conclusion of `quad_4240815464_a` (`local/lp_details.hl`), with `dart_std4` written
out. -/
def quad_4240815464_a_concl : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ,
    Flyspeck.ineq [((2 : ℝ), y1, 2 * Flyspeck.h0), (2, y2, 2 * Flyspeck.h0),
      (2, y3, 2 * Flyspeck.h0), (2 * Flyspeck.h0, y4, 437 / 100), (2, y5, 2 * Flyspeck.h0),
      (2, y6, 2 * Flyspeck.h0), (2, y7, 2 * Flyspeck.h0), (2, y8, 2 * Flyspeck.h0),
      (2, y9, 2 * Flyspeck.h0)]
      (tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 < 206 / 1000 ∨ y2 + y3 < y4 ∨
        tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 + 7573 / 10000 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 -
          1433 / 1000 > 0 ∨
        Flyspeck.delta_y y1 y2 y3 y4 y5 y6 < 0)

/-- The conclusion of `quad_3862621143_revised` (`local/lp_details.hl`). -/
def quad_3862621143_revised_concl : Prop :=
  ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
    Flyspeck.ineq [((301 / 100 : ℝ), y0, 4 * Flyspeck.h0), (2, y1, 2 * Flyspeck.h0),
      (2, y2, 2 * Flyspeck.h0), (2, y3, 2 * Flyspeck.h0), (2, y5, 2 * Flyspeck.h0),
      (2, y6, 2 * Flyspeck.h0), (2, y7, 2 * Flyspeck.h0), (2, y8, 2 * Flyspeck.h0),
      (2, y9, 2 * Flyspeck.h0)]
      (Flyspeck.taum y1 y2 y7 y9 y0 y6 + Flyspeck.taum y1 y3 y7 y8 y0 y5 < 206 / 1000 ∨
        Flyspeck.taum y1 y2 y7 y9 y0 y6 + Flyspeck.taum y1 y3 y7 y8 y0 y5 -
          453 / 1000 * (Flyspeck.dih_y y1 y2 y7 y9 y0 y6 + Flyspeck.dih_y y1 y3 y7 y8 y0 y5) +
          777 / 1000 > 0 ∨
        Flyspeck.delta_y y1 y2 y7 y9 y0 y6 < 0 ∨ Flyspeck.delta_y y1 y3 y7 y8 y0 y5 < 0)

/-- `dart4_y4'_hi`, for the lengths: the diagonal `y4` is at most `4.37`. -/
theorem quad_diag_hi (i : Flyspeck.r_3287695934) {y4 y5 y6 y8 y9 c : ℝ}
    (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) (b8 : 2 ≤ y8 ∧ y8 ≤ 63 / 25)
    (b9 : 2 ≤ y9 ∧ y9 ≤ 63 / 25) (h4 : y4 ≤ 126 / 25) (hc : 63 / 25 < c ∧ c ≤ 126 / 25)
    (hδ : 0 ≤ Flyspeck.delta_y y4 y9 y6 c y5 y8) : y4 ≤ 437 / 100 := by
  by_contra hn
  push_neg at hn
  have key := i y4 y9 y6 c y5 y8
  simp only [Flyspeck.ineq, Flyspeck.h0] at key
  have := key ⟨hn.le, by linarith⟩ ⟨b9.1, by linarith [b9.2]⟩ ⟨b6.1, by linarith [b6.2]⟩
    ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨b5.1, by linarith [b5.2]⟩
    ⟨b8.1, by linarith [b8.2]⟩
  linarith

/-- `q3_ineq`. -/
theorem q3_ineq (h : contravening V) (hmain : lpMainEstimate) (i : Flyspeck.r_3287695934)
    (hquad : quad_4240815464_a_concl) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hq : ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard ≠ 0) :
    1433 / 1000 ≤ aTau (fun n => n = 4) V d + 7573 / 10000 * aAzim (fun n => n = 4) V d := by
  rw [(type_card h hd).2.1] at hq
  have := aux_ineq (fun n => n = 4) hd (a := 7573 / 10000) (b := -(1433 / 1000)) hq fun y hy => by
    have hyD := Hypermap.node_subset _ hd hy.1
    have h4 : ((hypermapOfFan V (ESTD V)).face y).ncard = 4 := hy.2
    have hlo := adm1 h hmain y hyD
    rw [h4] at hlo
    norm_num [dTame] at hlo
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, c, ea, et, -, -, ⟨b1, b2, b3, b7⟩,
      ⟨b5, b6, b8, b9⟩, ⟨g4, t4, gc, tc⟩, D1, -, -, -, D5⟩ := quad_dart_tauq h hyD h4
    have hy4 : y4 ≤ 437 / 100 :=
      quad_diag_hi i b5 b6 b8 b9 (by linarith [b2.2, b3.2]) ⟨gc, by linarith [b1.2, b7.2]⟩ D5
    have key := hquad y1 y2 y3 y4 y5 y6 y7 y8 y9
    simp only [Flyspeck.ineq, Flyspeck.h0] at key
    have := key ⟨b1.1, by linarith [b1.2]⟩ ⟨b2.1, by linarith [b2.2]⟩ ⟨b3.1, by linarith [b3.2]⟩
      ⟨by linarith, hy4⟩ ⟨b5.1, by linarith [b5.2]⟩ ⟨b6.1, by linarith [b6.2]⟩
      ⟨b7.1, by linarith [b7.2]⟩ ⟨b8.1, by linarith [b8.2]⟩ ⟨b9.1, by linarith [b9.2]⟩
    rw [ea, et]
    rw [et] at hlo
    rcases this with k | k | k | k <;> linarith
  linarith

/-- `q4_ineq`. -/
theorem q4_ineq (h : contravening V) (hmain : lpMainEstimate)
    (iside : Flyspeck.r_3862621143_side) (hquad : quad_3862621143_revised_concl)
    {d : Space × Space} (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hq : ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard ≠ 0) :
    -(777 / 1000) ≤ aTau (fun n => n = 4) V d - 453 / 1000 * aAzim (fun n => n = 4) V d := by
  rw [(type_card h hd).2.1] at hq
  have := aux_ineq (fun n => n = 4) hd (a := -(453 / 1000)) (b := 777 / 1000) hq fun y hy => by
    have hyD := Hypermap.node_subset _ hd hy.1
    have h4 : ((hypermapOfFan V (ESTD V)).face y).ncard = 4 := hy.2
    have hlo := adm1 h hmain y hyD
    rw [h4] at hlo
    norm_num [dTame] at hlo
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, c, ea, et, es, eA, ⟨b1, b2, b3, b7⟩,
      ⟨b5, b6, b8, b9⟩, ⟨g4, t4, gc, tc⟩, -, -, D3, D4, -⟩ := quad_dart_tauq h hyD h4
    rw [ea, et, es, eA]
    rw [et, es] at hlo
    rcases le_or_gt (301 / 100 : ℝ) c with hc | hc
    · have key := hquad c y1 y2 y3 y5 y6 y7 y8 y9
      simp only [Flyspeck.ineq, Flyspeck.h0] at key
      have := key ⟨hc, by linarith [b1.2, b7.2]⟩ ⟨b1.1, by linarith [b1.2]⟩
        ⟨b2.1, by linarith [b2.2]⟩ ⟨b3.1, by linarith [b3.2]⟩ ⟨b5.1, by linarith [b5.2]⟩
        ⟨b6.1, by linarith [b6.2]⟩ ⟨b7.1, by linarith [b7.2]⟩ ⟨b8.1, by linarith [b8.2]⟩
        ⟨b9.1, by linarith [b9.2]⟩
      rcases this with k | k | k | k <;> linarith
    · have k1 := iside y1 y3 y7 y8 c y5
      have k2 := iside y1 y2 y7 y9 c y6
      simp only [Flyspeck.ineq, Flyspeck.h0] at k1 k2
      have r1 := k1 ⟨b1.1, by linarith [b1.2]⟩ ⟨b3.1, by linarith [b3.2]⟩
        ⟨b7.1, by linarith [b7.2]⟩ ⟨b8.1, by linarith [b8.2]⟩ ⟨by linarith, hc.le⟩
        ⟨b5.1, by linarith [b5.2]⟩
      have r2 := k2 ⟨b1.1, by linarith [b1.2]⟩ ⟨b2.1, by linarith [b2.2]⟩
        ⟨b7.1, by linarith [b7.2]⟩ ⟨b9.1, by linarith [b9.2]⟩ ⟨by linarith, hc.le⟩
        ⟨b6.1, by linarith [b6.2]⟩
      linarith
  linarith

end Kepler.Sample
