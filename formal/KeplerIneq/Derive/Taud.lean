/-
The functions `taud_x`, `taud_D1_num_x`, `taud_D2_num_x` and `tau_residual_x` of the main estimate
in terms of the transcribed functions of `PrepDefs.lean`.

Flyspeck defines the first three without variables, by arithmetic on functions of six variables.
`tau_residual_x` uses `matan`, which is given by a logarithm for negative arguments; HOL Light does
not specify that logarithm everywhere, and the lemmas here are for arguments that are not negative.
-/
import KeplerIneq.Derive.Gamma3

namespace Flyspeck.Derive

open Flyspeck

theorem delta_x1_eq (x1 x2 x3 x4 x5 x6 : ℝ) :
    Flyspeck.delta_x1 x1 x2 x3 x4 x5 x6 = FS.delta_x1 x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_x1 FS.delta_x1; ring

theorem taud_D2_eq {x1 x2 x3 : ℝ} (x4 x5 x6 : ℝ) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    Flyspeck.taud_D2_num_x x1 x2 x3 x4 x5 x6 = FS.taud_D2_num_x x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.taud_D2_num_x x1 x2 x3 x4 x5 x6 =
      (-(7/100) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6) *
          ((Flyspeck.delta_x1 x1 x2 x3 x4 x5 x6 * 2) * hsqrt x1) -
        ((1/4) * (3/250 + 7/100 * (63/25 - hsqrt x1) + 1/100 * (63/25 * 2 - hsqrt x2 - hsqrt x3))) *
          (((Flyspeck.delta_x1 x1 x2 x3 x4 x5 x6 * 2) * hsqrt x1) *
            ((Flyspeck.delta_x1 x1 x2 x3 x4 x5 x6 * 2) * hsqrt x1)) +
        (((1/2) * (3/250 + 7/100 * (63/25 - hsqrt x1) + 1/100 * (63/25 * 2 - hsqrt x2 - hsqrt x3))) *
            Flyspeck.delta_x x1 x2 x3 x4 x5 x6) *
          (((-8) * x1) * x4 + Flyspeck.delta_x1 x1 x2 x3 x4 x5 x6 * 2) := rfl
  rw [e, delta_x_eq, delta_x1_eq, hsqrt_of_nonneg h1, hsqrt_of_nonneg h2, hsqrt_of_nonneg h3]
  unfold FS.taud_D2_num_x FS.tdp FS.tdpp FS.mu6_x; ring

theorem taud_D1_eq {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hd : 0 ≤ FS.delta_x x1 x2 x3 x4 x5 x6) :
    Flyspeck.taud_D1_num_x x1 x2 x3 x4 x5 x6 = FS.taud_D1_num_x x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.taud_D1_num_x x1 x2 x3 x4 x5 x6 =
      -(7/100) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 +
        ((1/2) * (3/250 + 7/100 * (63/25 - hsqrt x1) + 1/100 * (63/25 * 2 - hsqrt x2 - hsqrt x3))) *
          ((Flyspeck.delta_x1 x1 x2 x3 x4 x5 x6 * 2) * hsqrt x1) +
        (Flyspeck.sol0 / (13/25)) * hsqrt (Flyspeck.delta_x x1 x2 x3 x4 x5 x6) := rfl
  rw [e, delta_x_eq, delta_x1_eq, hsqrt_of_nonneg h1, hsqrt_of_nonneg h2, hsqrt_of_nonneg h3,
    hsqrt_of_nonneg hd, sol0_eq]
  unfold FS.taud_D1_num_x FS.tdp FS.mu6_x; ring

theorem taud_eq {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hd : 0 ≤ FS.delta_x x1 x2 x3 x4 x5 x6) :
    Flyspeck.taud_x x1 x2 x3 x4 x5 x6 = FS.taud_x x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.taud_x x1 x2 x3 x4 x5 x6 =
      Flyspeck.flat_term (hsqrt x1) +
        hsqrt (Flyspeck.delta_x x1 x2 x3 x4 x5 x6) * Flyspeck.mu_y (hsqrt x1) (hsqrt x2) (hsqrt x3) := rfl
  rw [e, delta_x_eq, hsqrt_of_nonneg h1, hsqrt_of_nonneg h2, hsqrt_of_nonneg h3, hsqrt_of_nonneg hd,
    flat_term_eq]
  unfold FS.taud_x Flyspeck.mu_y FS.mu_y; ring

/-! ### `tau_residual_x` -/

theorem matan_eq {x : ℝ} (hx : 0 ≤ x) : Flyspeck.matan x = RealFP.matan x := by
  unfold Flyspeck.matan RealFP.matan
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · rw [if_neg h.ne', if_pos h, if_pos h, hsqrt_of_nonneg hx]

theorem dih_div_eq {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (hd : 0 ≤ FS.delta_x x1 x2 x3 x4 x5 x6) :
    Flyspeck.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 =
      FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.dih_x_div_sqrtdelta_posbranch FS.dih_x_div_sqrtdelta_posbranch
  rw [delta_x_eq, delta_x4_eq, hsqrt_of_nonneg (by linarith),
    matan_eq (div_nonneg (mul_nonneg (by linarith) hd) (sq_nonneg _))]

theorem rho_eq (y : ℝ) : Flyspeck.rho y = FS.rho y := by
  unfold Flyspeck.rho Flyspeck.ly Flyspeck.interp FS.rho FS.ly
  rw [const1_eq]; ring

theorem tau_residual_eq {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hd : 0 ≤ FS.delta_x x1 x2 x3 x4 x5 x6) :
    Flyspeck.tau_residual_x x1 x2 x3 x4 x5 x6 = FS.tau_residual_x x1 x2 x3 x4 x5 x6 := by
  have e : Flyspeck.tau_residual_x x1 x2 x3 x4 x5 x6 =
      Flyspeck.rho (hsqrt x1) * Flyspeck.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 +
        Flyspeck.rho (hsqrt x2) * Flyspeck.dih_x_div_sqrtdelta_posbranch x2 x3 x1 x5 x6 x4 +
        Flyspeck.rho (hsqrt x3) * Flyspeck.dih_x_div_sqrtdelta_posbranch x3 x1 x2 x6 x4 x5 := rfl
  rw [e, dih_div_eq h1 hd, dih_div_eq h2 (by rw [delta_rot2]; exact hd),
    dih_div_eq h3 (by rw [delta_rot3]; exact hd), rho_eq, rho_eq, rho_eq,
    hsqrt_of_nonneg h1, hsqrt_of_nonneg h2, hsqrt_of_nonneg h3]
  rfl

end Flyspeck.Derive
