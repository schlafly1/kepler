/-
The function `gamma3f y₁ y₂ y₃ √2 lmfun` (Flyspeck: the analogue of `gamma4fgcy` for the simplex with
three edges `y₁, y₂, y₃` at a face and three edges `√2`) in terms of the transcribed functions
`vol3_x_sqrt` and `vol3f_x_lfun` of `PrepDefs.lean`.

It needs `Δ > 0` for that simplex, which is `2 ups − x₁ x₂ x₃ > 0` (`delta_222`): the circumradius
of the face is less than `√2`.
-/
import KeplerIneq.Derive.Escape

namespace Flyspeck.Derive

open Flyspeck

theorem delta_222 (a b c : ℝ) : FS.delta_x a b 2 2 2 c = 2 * FS.ups_x a b c - a * b * c := by
  unfold FS.delta_x FS.ups_x; ring

/-- `dih_y` with some arguments `√2`, as the transcribed dihedral angle with those arguments `2`. -/
syntax "dih3 " term ", " term : tactic
macro_rules
  | `(tactic| dih3 $hn, $hd) =>
    `(tactic| (rw [dih_y_eq $hn (by simp only [s2_sq]; have h := $hd; unfold FS.delta_x at h ⊢; linarith)];
               simp only [s2_sq]))

theorem gamma3f_sqrt2_eq {y1 y2 y3 : ℝ} (u v w : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3))
    (l1 : y1 / 2 ≤ 63/50) (l2 : y2 / 2 ≤ 63/50) (l3 : y3 / 2 ≤ 63/50) :
    Flyspeck.gamma3f y1 y2 y3 Flyspeck.sqrt2 lmfun =
      FS.vol3_x_sqrt (y1 * y1) (y2 * y2) u v w (y3 * y3) -
        FS.vol3f_x_lfun (y1 * y1) (y2 * y2) u v w (y3 * y3) := by
  have hs : 0 < s2 := s2_pos
  have a1 : Flyspeck.dih_y y1 y2 s2 s2 s2 y3 = FS.dih_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by dih3 h1, hd
  have a2 : Flyspeck.dih_y y2 s2 y1 s2 y3 s2 = FS.dih_x (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by dih3 h2, hd
  have a3 : Flyspeck.dih_y s2 y1 y2 y3 s2 s2 = FS.dih_x 2 (y1 * y1) (y2 * y2) (y3 * y3) 2 2 := by dih3 hs, hd
  have b1 : Flyspeck.dih_y y2 y3 s2 s2 s2 y1 = FS.dih_x (y2 * y2) (y3 * y3) 2 2 2 (y1 * y1) := by dih3 h2, hd
  have b2 : Flyspeck.dih_y y3 s2 y2 s2 y1 s2 = FS.dih_x (y3 * y3) 2 (y2 * y2) 2 (y1 * y1) 2 := by dih3 h3, hd
  have b3 : Flyspeck.dih_y s2 y2 y3 y1 s2 s2 = FS.dih_x 2 (y2 * y2) (y3 * y3) (y1 * y1) 2 2 := by dih3 hs, hd
  have c1 : Flyspeck.dih_y y3 y1 s2 s2 s2 y2 = FS.dih_x (y3 * y3) (y1 * y1) 2 2 2 (y2 * y2) := by dih3 h3, hd
  have c2 : Flyspeck.dih_y y1 s2 y3 s2 y2 s2 = FS.dih_x (y1 * y1) 2 (y3 * y3) 2 (y2 * y2) 2 := by dih3 h1, hd
  have c3 : Flyspeck.dih_y s2 y3 y1 y2 s2 s2 = FS.dih_x 2 (y3 * y3) (y1 * y1) (y2 * y2) 2 2 := by dih3 hs, hd
  have hv : Flyspeck.vol_y s2 s2 s2 y1 y2 y3 = FS.vol_x 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3) := by
    unfold Flyspeck.vol_y Flyspeck.y_of_x Flyspeck.vol_x FS.vol_x
    rw [delta_x_eq]
    simp only [s2_sq]
    rw [hsqrt_of_nonneg (by have h := hd; unfold FS.delta_x at h ⊢; linarith)]
  unfold Flyspeck.gamma3f Flyspeck.vol3r Flyspeck.vol3f Flyspeck.sol_y
  rw [sqrt2_eq, hv, mm1_eq, mm2_eq, lmfun_low l1, lmfun_low l2, lmfun_low l3]
  simp only [a1, a2, a3, b1, b2, b3, c1, c2, c3]
  unfold FS.vol3_x_sqrt FS.vol3f_x_lfun FS.sol_x FS.lfun
  rw [Real.sqrt_mul_self h1.le, Real.sqrt_mul_self h2.le, Real.sqrt_mul_self h3.le]
  ring

/-- As `dih3`, with the arguments of the transcribed dihedral angle in another order. -/
syntax "dih3c " term ", " term : tactic
macro_rules
  | `(tactic| dih3c $hn, $hd) =>
    `(tactic| (rw [dih_y_eq $hn (by simp only [s2_sq]; have h := $hd; unfold FS.delta_x at h ⊢; linarith)];
               simp only [s2_sq];
               exact dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)))

/-- The case `y₁ ≥ 2 h0`, where `lmfun (y₁/2) = 0`. -/
theorem gamma3f_sqrt2_eq_high {y1 y2 y3 : ℝ} (u v w : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3))
    (l1 : 63/50 ≤ y1 / 2) (l2 : y2 / 2 ≤ 63/50) (l3 : y3 / 2 ≤ 63/50) :
    Flyspeck.gamma3f y1 y2 y3 Flyspeck.sqrt2 lmfun =
      FS.vol3_x_sqrt (y1 * y1) (y2 * y2) u v w (y3 * y3) -
        FS.vol3f_x_sqrt2_lmplus (y1 * y1) (y2 * y2) u v w (y3 * y3) := by
  have hs : 0 < s2 := s2_pos
  have a1 : Flyspeck.dih_y y1 y2 s2 s2 s2 y3 = FS.dih_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by dih3 h1, hd
  have c2 : Flyspeck.dih_y y1 s2 y3 s2 y2 s2 = FS.dih_x (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by dih3c h1, hd
  have b1 : Flyspeck.dih_y y2 y3 s2 s2 s2 y1 = FS.dih_x (y2 * y2) (y1 * y1) 2 2 2 (y3 * y3) := by dih3c h2, hd
  have a2 : Flyspeck.dih_y y2 s2 y1 s2 y3 s2 = FS.dih_x (y2 * y2) (y1 * y1) 2 2 2 (y3 * y3) := by dih3c h2, hd
  have c1 : Flyspeck.dih_y y3 y1 s2 s2 s2 y2 = FS.dih_x (y3 * y3) (y1 * y1) 2 2 2 (y2 * y2) := by dih3 h3, hd
  have b2 : Flyspeck.dih_y y3 s2 y2 s2 y1 s2 = FS.dih_x (y3 * y3) (y1 * y1) 2 2 2 (y2 * y2) := by dih3c h3, hd
  have a3 : Flyspeck.dih_y s2 y1 y2 y3 s2 s2 = FS.dih_x 2 (y1 * y1) (y2 * y2) (y3 * y3) 2 2 := by dih3 hs, hd
  have b3 : Flyspeck.dih_y s2 y2 y3 y1 s2 s2 = FS.dih_x 2 (y2 * y2) (y3 * y3) (y1 * y1) 2 2 := by dih3 hs, hd
  have c3 : Flyspeck.dih_y s2 y3 y1 y2 s2 s2 = FS.dih_x 2 (y1 * y1) (y3 * y3) (y2 * y2) 2 2 := by dih3c hs, hd
  have hv : Flyspeck.vol_y s2 s2 s2 y1 y2 y3 = FS.vol_x 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3) := by
    unfold Flyspeck.vol_y Flyspeck.y_of_x Flyspeck.vol_x FS.vol_x
    rw [delta_x_eq]
    simp only [s2_sq]
    rw [hsqrt_of_nonneg (by have h := hd; unfold FS.delta_x at h ⊢; linarith)]
  unfold Flyspeck.gamma3f Flyspeck.vol3r Flyspeck.vol3f Flyspeck.sol_y
  rw [sqrt2_eq, hv, mm1_eq, mm2_eq, lmfun_high l1, lmfun_low l2, lmfun_low l3]
  simp only [a1, a2, a3, b1, b2, b3, c1, c2, c3]
  unfold FS.vol3_x_sqrt FS.vol3f_x_sqrt2_lmplus FS.dih2_x FS.dih3_x FS.dih4_x FS.dih5_x FS.dih6_x FS.lfun
  rw [Real.sqrt_mul_self h2.le, Real.sqrt_mul_self h3.le]
  ring

end Flyspeck.Derive
