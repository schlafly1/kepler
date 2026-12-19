/-
Sample port, stage 26 of `linear_programming_results`: the perimeter of a quadrilateral with
long diagonals (`local/lp_details.hl`: `LEMMA_5691615370`;
`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`, section `PerimZ`: `perimZ`, `perimZ_std`).

* `delta_y_le_three`: `delta_y` does not increase when the first edge grows from `3`
  (the inequality `6170936724`);
* `lemma_5691615370`: a quadrilateral with sides between `2` and `2.52` and diagonals between
  `3` and `5.04` has perimeter more than `8.472`;
* `perimZ`, `perimZ_std`.

Flyspeck deforms the quadrilateral with the intermediate value theorem (about 700 lines of
`lp_details.hl`), and uses the inequality `5584033259`.  Here `delta_x` is a polynomial of
degree two in the square of a diagonal, with the leading coefficient not positive, so the
derivative `6170936724` at the diagonal `3` bounds it for all longer diagonals, and the
inequality `5584033259` is not used.
-/
import KeplerSample.LpFanY
import KeplerSample.QuadTerminal3
import KeplerSample.LpMain

namespace Kepler.Sample
open Set Function Real

/-! ### The inequality on the perimeter -/

theorem delta_x_taylor1 (x1 a x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_x x1 x2 x3 x4 x5 x6 = Flyspeck.delta_x a x2 x3 x4 x5 x6 +
      Flyspeck.delta_x1 a x2 x3 x4 x5 x6 * (x1 - a) - x4 * (x1 - a) ^ 2 := by
  unfold Flyspeck.delta_x Flyspeck.delta_x1
  ring

theorem delta_y_sym14 (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.delta_y y1 y2 y3 y4 y5 y6 = Flyspeck.delta_y y4 y2 y6 y1 y5 y3 := by
  unfold Flyspeck.delta_y Flyspeck.delta_x
  ring

theorem sqrt8_le_three : Flyspeck.sqrt8 ≤ 3 := by
  unfold Flyspeck.sqrt8
  rw [Flyspeck.Derive.hsqrt_of_nonneg (by norm_num), Real.sqrt_le_iff]
  norm_num

/-- `delta_y` does not increase when the first edge grows from `3`. -/
theorem delta_y_le_three (i : Flyspeck.r_6170936724) {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 3 ≤ y1)
    (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : Flyspeck.sqrt8 ≤ y4 ∧ y4 ≤ 4 * Flyspeck.h0)
    (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    Flyspeck.delta_y y1 y2 y3 y4 y5 y6 ≤ Flyspeck.delta_y 3 y2 y3 y4 y5 y6 := by
  have key := i 3 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at key
  have k := key ⟨le_refl _, le_refl _⟩ b2 b3 b4 b5 b6
  unfold Flyspeck.y_of_x at k
  have hx : 0 ≤ y1 * y1 - 3 * 3 := by nlinarith
  have t1 := mul_nonpos_of_nonpos_of_nonneg k.le hx
  have t2 : 0 ≤ y4 * y4 * (y1 * y1 - 3 * 3) ^ 2 :=
    mul_nonneg (mul_self_nonneg y4) (sq_nonneg _)
  unfold Flyspeck.delta_y
  rw [delta_x_taylor1 (y1 * y1) (3 * 3)]
  linarith

/-- `LEMMA_5691615370`. -/
theorem lemma_5691615370 (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370)
    {y1 y2 y3 y4 y5 y6 : ℝ} (b1 : 3 ≤ y1 ∧ y1 ≤ 4 * Flyspeck.h0)
    (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 3 ≤ y4 ∧ y4 ≤ 4 * Flyspeck.h0)
    (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    Flyspeck.delta_y y1 y2 y3 y4 y5 y6 < 0 ∨ y2 + y3 + y5 + y6 > 1059 / 125 := by
  have h3 : (3 : ℝ) ≤ 4 * Flyspeck.h0 := by
    unfold Flyspeck.h0
    norm_num
  have s1 := delta_y_le_three i2 b1.1 b2 b3 ⟨sqrt8_le_three.trans b4.1, b4.2⟩ b5 b6
  have s2 := delta_y_le_three i2 b4.1 b2 b6 ⟨sqrt8_le_three, h3⟩ b5 b3
  rw [← delta_y_sym14 3 y2 y3 y4 y5 y6, ← delta_y_sym14 3 y2 y3 3 y5 y6] at s2
  rcases quad_perimeter_of i3 (a := y2) (b := y6) (c := y5) (d := y3) b2 b6 b5 b3 with hn | hs
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-! ### The fan -/

variable {V : Set Space} {E : Set (Set Space)} {d : Space × Space}

/-- `perimZ`. -/
theorem perimZ (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b1 : 3 ≤ y4'Fan V E d) (b2 : 3 ≤ y4'Fan V E (fFan V E d))
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    1059 / 125 ≤ y5Fan V E (fInvFan V E d) + y6Fan (fInvFan V E d) +
      y5Fan V E (fFan V E d) + y6Fan (fFan V E d) := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  have D := dart4_delta_cross h hd h4
  have e1 : y5Fan V E (fInvFan V E d) = y8Fan V E d := rfl
  have e2 : y6Fan (fInvFan V E d) = y5Fan V E d := rfl
  have e3 : y5Fan V E (fFan V E d) = y6Fan d := by
    unfold y5Fan y6Fan
    rw [fInv_fFan]
  have e4 : y6Fan (fFan V E d) = y9Fan V E d := rfl
  have hh : 4 * Flyspeck.h0 = 504 / 100 := by
    unfold Flyspeck.h0
    norm_num
  have c1 : y4'Fan V E d ≤ 4 * Flyspeck.h0 := by
    rw [hh]
    exact y4'_hi h hd
  have c2 : y4'Fan V E (fFan V E d) ≤ 4 * Flyspeck.h0 := by
    rw [hh]
    exact y4'_hi h hf
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  rw [e1, e2, e3, e4]
  have L : Flyspeck.delta_y (y4'Fan V E d) (y9Fan V E d) (y6Fan d) (y4'Fan V E (fFan V E d))
      (y5Fan V E d) (y8Fan V E d) < 0 ∨
      y9Fan V E d + y6Fan d + y5Fan V E d + y8Fan V E d > 1059 / 125 :=
    lemma_5691615370 i2 i3 ⟨b1, c1⟩ ⟨ye_lo h hf, b9.trans k⟩ ⟨ye_lo h hd, b6.trans k⟩
      ⟨b2, c2⟩ ⟨ye_lo h hi, b5.trans k⟩ ⟨ye_lo h hii, b8.trans k⟩
  rcases L with hn | hs
  · linarith
  · linarith

/-- `perimZ_std`. -/
theorem perimZ_std (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370)
    (h : lpFan V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V)
    (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4)
    (b1 : 3 ≤ y4'Fan V (ESTD V) d) (b2 : 3 ≤ y4'Fan V (ESTD V) (fFan V (ESTD V) d)) :
    1059 / 125 ≤ y5Fan V (ESTD V) (fInvFan V (ESTD V) d) + y6Fan (fInvFan V (ESTD V) d) +
      y5Fan V (ESTD V) (fFan V (ESTD V) d) + y6Fan (fFan V (ESTD V) d) := by
  obtain ⟨b5, b6, b8, b9⟩ := dart4_std_bounds h hd
  exact perimZ i2 i3 h hd h4 b1 b2 b5 b6 b8 b9

end Kepler.Sample
