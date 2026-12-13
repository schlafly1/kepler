/-
The functions `gamma3_x`, `gamma23_full8_x`, `gamma23_keep135_x` and `gamma2_x1_div_a_v2` in terms
of the transcribed functions of `PrepDefs.lean`.

Flyspeck defines them by composition of functions of six variables.  The lemmas need `Δ > 0` for
each simplex whose dihedral angles occur.
-/
import KeplerIneq.Derive.Taud

namespace Flyspeck.Derive

open Flyspeck

/-- Flyspeck's `dih_x` is the transcribed one; `hd` is `Δ > 0` with the arguments in any order. -/
syntax "dxe " term ", " term : tactic
macro_rules
  | `(tactic| dxe $hn, $hd) =>
    `(tactic| exact dih_x_eq $hn (by have h := $hd; unfold FS.delta_x at h ⊢; linarith))

theorem lfun_eq (t : ℝ) : Flyspeck.lfun t = FS.lfun t := by
  unfold Flyspeck.lfun FS.lfun h0; ring

theorem gamma3_x_eq (m u v w : ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < FS.delta_x a b 2 2 2 c) :
    Flyspeck.gamma3_x m u v w a b c = FS.gamma3_x m a b c := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have e1 : Flyspeck.dih_x b 2 a 2 c 2 = FS.dih_x b 2 a 2 c 2 := by dxe hb, hd
  have e2 : Flyspeck.dih_x 2 a b c 2 2 = FS.dih_x 2 a b c 2 2 := by dxe h2, hd
  have e3 : Flyspeck.dih_x a b 2 2 2 c = FS.dih_x a b 2 2 2 c := by dxe ha, hd
  have e4 : Flyspeck.dih_x c 2 b 2 a 2 = FS.dih_x c 2 b 2 a 2 := by dxe hc, hd
  have e5 : Flyspeck.dih_x 2 b c a 2 2 = FS.dih_x 2 b c a 2 2 := by dxe h2, hd
  have e6 : Flyspeck.dih_x b c 2 2 2 a = FS.dih_x b c 2 2 2 a := by dxe hb, hd
  have e7 : Flyspeck.dih_x a 2 c 2 b 2 = FS.dih_x a 2 c 2 b 2 := by dxe ha, hd
  have e8 : Flyspeck.dih_x 2 c a b 2 2 = FS.dih_x 2 c a b 2 2 := by dxe h2, hd
  have e9 : Flyspeck.dih_x c a 2 2 2 b = FS.dih_x c a 2 2 2 b := by dxe hc, hd
  have hv : Flyspeck.vol_x 2 2 2 a b c = FS.vol_x 2 2 2 a b c := by
    unfold Flyspeck.vol_x FS.vol_x
    rw [delta_x_eq, hsqrt_of_nonneg (by have h := hd; unfold FS.delta_x at h ⊢; linarith)]
  simp only [Flyspeck.gamma3_x, vol3f_456, mk_456, compose6, scalar6, uni, constant6, two6, rotate4, rotate5,
    rotate6, proj_x4, proj_x5, proj_x6, proj_y4, proj_y5, proj_y6, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Flyspeck.sol_x]
  rw [hv, mm1_eq, mm2_eq, hsqrt_of_nonneg ha.le, hsqrt_of_nonneg hb.le, hsqrt_of_nonneg hc.le]
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, lfun_eq]
  unfold FS.gamma3_x FS.sol_x
  ring

theorem gamma23_full8_eq (m : ℝ) {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (h5 : 0 < x5) (h6 : 0 < x6) (hd : 0 < FS.delta_x x1 x2 x3 x4 x5 x6)
    (hd126 : 0 < FS.delta_x x1 x2 2 2 2 x6) (hd135 : 0 < FS.delta_x x1 x3 2 2 2 x5) :
    Flyspeck.gamma23_full8_x m x1 x2 x3 x4 x5 x6 = FS.gamma23_full8_x m x1 x2 x3 x4 x5 x6 := by
  have e1 : Flyspeck.dih_x x1 x2 x3 x4 x5 x6 = FS.dih_x x1 x2 x3 x4 x5 x6 := dih_x_eq h1 hd
  have e2 : Flyspeck.dih_x x1 x2 2 2 2 x6 = FS.dih_x x1 x2 2 2 2 x6 := dih_x_eq h1 hd126
  have e3 : Flyspeck.dih_x x1 2 x3 2 x5 2 = FS.dih_x x1 2 x3 2 x5 2 := by dxe h1, hd135
  have e : Flyspeck.gamma23_full8_x m x1 x2 x3 x4 x5 x6 =
      Flyspeck.gamma3_x m 0 0 0 x1 x2 x6 + Flyspeck.gamma3_x m 0 0 0 x1 x3 x5 +
        (Flyspeck.dih_x x1 x2 x3 x4 x5 x6 -
            (Flyspeck.dih_x x1 x2 2 2 2 x6 + Flyspeck.dih_x x1 2 x3 2 x5 2)) * (1/125) := rfl
  rw [e, gamma3_x_eq m 0 0 0 h1 h2 h6 hd126, gamma3_x_eq m 0 0 0 h1 h3 h5 hd135, e1, e2, e3]
  unfold FS.gamma23_full8_x; ring

theorem gamma23_keep135_eq (m : ℝ) {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h3 : 0 < x3)
    (h5 : 0 < x5) (hd : 0 < FS.delta_x x1 x2 x3 x4 x5 x6)
    (hd135 : 0 < FS.delta_x x1 x3 2 2 2 x5) :
    Flyspeck.gamma23_keep135_x m x1 x2 x3 x4 x5 x6 = FS.gamma23_keep135_x m x1 x2 x3 x4 x5 x6 := by
  have e1 : Flyspeck.dih_x x1 x2 x3 x4 x5 x6 = FS.dih_x x1 x2 x3 x4 x5 x6 := dih_x_eq h1 hd
  have e3 : Flyspeck.dih_x x1 2 x3 2 x5 2 = FS.dih_x x1 2 x3 2 x5 2 := by dxe h1, hd135
  have e : Flyspeck.gamma23_keep135_x m x1 x2 x3 x4 x5 x6 =
      Flyspeck.gamma3_x m 0 0 0 x1 x3 x5 +
        (Flyspeck.dih_x x1 x2 x3 x4 x5 x6 - Flyspeck.dih_x x1 2 x3 2 x5 2) * (1/125) := rfl
  rw [e, gamma3_x_eq m 0 0 0 h1 h3 h5 hd135, e1, e3]
  unfold FS.gamma23_keep135_x; ring

/-! ### `h0cut` -/

theorem h0cut_low {y : ℝ} (h : y ≤ 63/25) : h0cut y = 1 := by
  unfold h0cut h0; rw [if_pos (by linarith)]

/-- Where `y₁ ≥ 2 h0`, the factor `h0cut y₁` of `lfun (y₁/2)` can be replaced by `0`: it is `0`,
or `y₁ = 2 h0` and `lfun (y₁/2) = 0`. -/
theorem gamma3_x_h0cut_high {y1 : ℝ} (b c : ℝ) (h1 : 0 < y1) (h : 63/25 ≤ y1) :
    FS.gamma3_x (h0cut y1) (y1 * y1) b c = FS.gamma3_x 0 (y1 * y1) b c := by
  unfold FS.gamma3_x
  have hl : FS.lfun (Real.sqrt (y1 * y1) * (1/2)) * h0cut y1 = FS.lfun (Real.sqrt (y1 * y1) * (1/2)) * 0 := by
    rw [Real.sqrt_mul_self h1.le]
    by_cases h' : y1 ≤ 63/25
    · have : y1 = 63/25 := le_antisymm h' h
      rw [this]; unfold FS.lfun; norm_num
    · unfold h0cut h0; rw [if_neg (by intro hc; apply h'; linarith)]
  rw [hl]

theorem gamma23_full8_h0cut_high {y1 : ℝ} (x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < y1) (h : 63/25 ≤ y1) :
    FS.gamma23_full8_x (h0cut y1) (y1 * y1) x2 x3 x4 x5 x6 = FS.gamma23_full8_x 0 (y1 * y1) x2 x3 x4 x5 x6 := by
  unfold FS.gamma23_full8_x
  rw [gamma3_x_h0cut_high _ _ h1 h, gamma3_x_h0cut_high _ _ h1 h]

theorem gamma23_keep135_h0cut_high {y1 : ℝ} (x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < y1) (h : 63/25 ≤ y1) :
    FS.gamma23_keep135_x (h0cut y1) (y1 * y1) x2 x3 x4 x5 x6 = FS.gamma23_keep135_x 0 (y1 * y1) x2 x3 x4 x5 x6 := by
  unfold FS.gamma23_keep135_x
  rw [gamma3_x_h0cut_high _ _ h1 h]

end Flyspeck.Derive
