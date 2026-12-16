/-
Sample port: the ear of the terminal pentagon (`local/pent_hex.hl`), a triangle with two sides `2`.

* `fs_sol0_lt`: `sol0 < 0.55155` (from `Flyspeck_constants.bounds`), with `cos_upper8`.
* `earD z a b c`, `earT z a b c`: `delta_y` and `taud` of the ear with first edge `z`.
  `taud_ear`, `earT_le_taum` (`OWZLKVY4`), `ear_min` (`taud_minimizer_terminal_pent_cases`).
* `flat_term_two`, `flat_term_top`, `earT_ge_flat`, `earT_top_nonneg`, `earT_top_053`,
  `earT_sqrt20`, `earT_combine` (`flat_term_2`, `flat_term_2h0`, `taud_ge_flat_term`, `taud_2h0`,
  `taud_053`, `taud_sqrt20`, `mu_y_ft_combine2`).
* `ear_x1_neg`, `ear_mono`: `delta` decreases in the first edge (`delta_mono`, the inequality
  `3078028960`).
* `edge2_root`: `edge2_flatD_x1` recovers the first edge (`edge2_flatD_x1_delta_lemma2`).
* `flat2_126`, `flat2_135`, `mud126`, `mud135`, `d126`, `d135`: the functions `flat_term2_126_x`,
  `mud_126_x_v1`, `delta_126_x` and their `135` forms, as they occur in the inequalities
  (`flat_term2_126_x_eval`, `taud_mud_126_x`, `delta_126_x_2h0_le_d`).
-/
import KeplerSample.TaudMin
import KeplerSample.Mqmsmab

namespace Kepler.Sample
open Set Function Real

/-! ### Numerical bounds -/

theorem sin_lower7 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
  refine nonneg_of_deriv (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (g := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (fun x => ?_)
    (fun x hx => sub_nonneg.2 (cos_lower6 hx)) (by simp) hx
  have := (hasDerivAt_sin x).sub ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
  exact this.congr_deriv (by norm_num; ring)

theorem cos_upper8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - cos x := by
    refine nonneg_of_deriv
      (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - cos x)
      (g := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (fun x => ?_)
      (fun x hx => sin_lower7 hx) (by simp) hx
    have := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
      ((hasDerivAt_pow 8 x).div_const 40320)).sub (hasDerivAt_cos x)
    exact this.congr_deriv (by norm_num; ring)
  linarith

theorem arccos_third_lt : arccos (1 / 3) < (1231047 / 1000000 : ℝ) := by
  by_contra hle
  push Not at hle
  have h1 := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1231047 / 1000000)
    (arccos_le_pi _) hle
  rw [cos_arccos (by norm_num) (by norm_num)] at h1
  have h2 := cos_upper8 (x := 1231047 / 1000000) (by norm_num)
  have h3 : (1 - (1231047 / 1000000 : ℝ) ^ 2 / 2 + (1231047 / 1000000) ^ 4 / 24 -
      (1231047 / 1000000) ^ 6 / 720 + (1231047 / 1000000) ^ 8 / 40320) < 1 / 3 := by norm_num
  linarith

theorem fs_sol0_lt : FS.sol0 < 55155 / 100000 := by
  unfold FS.sol0
  linarith [pi_gt_d6, arccos_third_lt]

theorem fs_sol0_pos : 0 < FS.sol0 := sol0_pos

theorem sqrt20_lo : (44721 / 10000 : ℝ) ≤ √20 := by
  rw [Real.le_sqrt' (by norm_num)]; norm_num

theorem four_h0 : (4 : ℝ) * Flyspeck.h0 * Flyspeck.h0 = 63 / 25 * (63 / 25) := by
  unfold Flyspeck.h0; norm_num

/-! ### The ear -/

/-- `delta_y z a b c 2 2`. -/
noncomputable def earD (z a b c : ℝ) : ℝ := FS.delta_x (z * z) (a * a) (b * b) (c * c) (2 * 2) (2 * 2)

/-- `taud z a b c 2 2`. -/
noncomputable def earT (z a b c : ℝ) : ℝ := FS.flat_term z + √(earD z a b c) * FS.mu_y z a b

theorem delta_y_ear (z a b c : ℝ) : Flyspeck.delta_y z a b c 2 2 = earD z a b c := by
  unfold Flyspeck.delta_y earD; rw [Flyspeck.Derive.delta_x_eq]

theorem taud_ear {z a b c : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ earD z a b c) :
    Flyspeck.taud_x (z * z) (a * a) (b * b) (c * c) (2 * 2) (2 * 2) = earT z a b c := by
  rw [Flyspeck.Derive.taud_eq (mul_self_nonneg z) (mul_self_nonneg a) (mul_self_nonneg b) hD]
  unfold FS.taud_x earT earD
  rw [sqrt_mul_self hz, sqrt_mul_self ha, sqrt_mul_self hb]

theorem earT_eq (z a b c : ℝ) :
    earT z a b c = FS.flat_term z + FS.mu_y z a b * √(earD z a b c) := by
  unfold earT; ring

/-- `OWZLKVY4` for the ear. -/
theorem earT_le_taum (tm : Flyspeck.P_main_nonlinear_terminal_v11) {z a b c : ℝ}
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (hD : 0 ≤ earD z a b c) :
    earT z a b c ≤ Flyspeck.taum z a b c 2 2 := by
  rw [← taud_ear (by linarith [bz.1]) (by linarith [ba.1]) (by linarith [bb.1]) hD]
  exact OWZLKVY4 tm bz ba bb bc hD

/-- `taud_minimizer_terminal_pent_cases` for the ear. -/
theorem ear_min (tm : Flyspeck.P_main_nonlinear_terminal_v11) {d z a b c : ℝ} (hd : 0 ≤ d)
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 3237 / 1000) (hD : d ≤ earD z a b c) :
    ∃ w, (2 ≤ w ∧ w ≤ 63 / 25) ∧ d ≤ earD w a b c ∧ earT w a b c ≤ earT z a b c ∧
      (w = 2 ∨ w = 63 / 25 ∨ d = earD w a b c ∨ 3 / 25 ≤ earT w a b c) := by
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := taud_minimizer_pent tm hd bz ba bb bc
    (by rw [delta_y_ear]; exact hD)
  rw [delta_y_ear] at w3 w5
  have ha : 0 ≤ a := by linarith [ba.1]
  have hb : 0 ≤ b := by linarith [bb.1]
  rw [taud_ear (by linarith) ha hb (le_trans hd w3)] at w4 w5
  rw [taud_ear (by linarith [bz.1]) ha hb (le_trans hd hD)] at w4
  exact ⟨w, ⟨w1, w2⟩, w3, w4, w5⟩

/-! ### `flat_term` and `taud` -/

theorem flat_term_form (y : ℝ) : FS.flat_term y = FS.sol0 * (y - 63 / 25) * (25 / 13) := by
  unfold FS.flat_term; ring

theorem flat_term_two : FS.flat_term 2 = -FS.sol0 := by
  rw [flat_term_form]; ring

theorem flat_term_top : FS.flat_term (63 / 25) = 0 := by
  rw [flat_term_form]; ring

theorem mu_y_form (z a b : ℝ) :
    FS.mu_y z a b = 3 / 250 + 1 / 100 * (63 / 25 * 2 - a - b) + 7 / 100 * (63 / 25 - z) := by
  unfold FS.mu_y; ring

theorem mu_y_nonneg {z a b : ℝ} (hz : z ≤ 63 / 25) (ha : a ≤ 63 / 25) (hb : b ≤ 63 / 25) :
    0 ≤ FS.mu_y z a b := by
  rw [mu_y_form]; linarith

/-- `taud_ge_flat_term`. -/
theorem earT_ge_flat {z a b : ℝ} (c : ℝ) (hz : z ≤ 63 / 25) (ha : a ≤ 63 / 25) (hb : b ≤ 63 / 25) :
    FS.flat_term z ≤ earT z a b c := by
  unfold earT
  have := mul_nonneg (sqrt_nonneg (earD z a b c)) (mu_y_nonneg hz ha hb)
  linarith

/-- `taud_2h0`. -/
theorem earT_top_nonneg {a b : ℝ} (c : ℝ) (ha : a ≤ 63 / 25) (hb : b ≤ 63 / 25) :
    0 ≤ earT (63 / 25) a b c := by
  have := earT_ge_flat (z := 63 / 25) c le_rfl ha hb
  rw [flat_term_top] at this; exact this

/-- `taud_053`. -/
theorem earT_top_053 {a b c : ℝ} (ha : a ≤ 63 / 25) (hb : b ≤ 63 / 25)
    (h : 20 ≤ earD (63 / 25) a b c) : 53 / 1000 ≤ earT (63 / 25) a b c := by
  unfold earT
  rw [flat_term_top, mu_y_form]
  have h1 : (44721 / 10000 : ℝ) ≤ √(earD (63 / 25) a b c) :=
    le_trans sqrt20_lo (sqrt_le_sqrt h)
  have h2 : (3 / 250 : ℝ) ≤ 3 / 250 + 1 / 100 * (63 / 25 * 2 - a - b) + 7 / 100 * (63 / 25 - 63 / 25) := by
    linarith
  have := mul_le_mul h1 h2 (by norm_num) (sqrt_nonneg _)
  linarith

/-- `taud_sqrt20`. -/
theorem earT_sqrt20 {z a b c : ℝ} (hz : z ≤ 63 / 25) (ha : a ≤ 63 / 25) (hb : b ≤ 63 / 25)
    (h : earD z a b c = 20) :
    FS.flat_term z + (3 / 250 + 1 / 100 * (63 / 25 * 2 - a - b)) * (447 / 100) ≤ earT z a b c := by
  unfold earT
  rw [h, mu_y_form]
  have h1 : (447 / 100 : ℝ) ≤ √20 := le_trans (by norm_num) sqrt20_lo
  have h2 : (3 / 250 : ℝ) + 1 / 100 * (63 / 25 * 2 - a - b) ≤
      3 / 250 + 1 / 100 * (63 / 25 * 2 - a - b) + 7 / 100 * (63 / 25 - z) := by linarith
  have := mul_le_mul h1 h2 (by linarith) (sqrt_nonneg _)
  linarith

/-- `mu_y_ft_combine2`, with `sol0 < 0.55155`. -/
theorem earT_combine {z a b c : ℝ} (hz : z ≤ 63 / 25) (ha : a ≤ 63 / 25) (hb : b ≤ 63 / 25)
    (h : earD z a b c = 20) :
    141 / 200 * FS.flat_term z + (3 / 250 + 1 / 100 * (63 / 25 * 2 - a - b)) * (447 / 100) ≤
      earT z a b c := by
  unfold earT
  rw [h, mu_y_form, flat_term_form]
  have hs := sqrt20_lo
  have h1 : 0 ≤ (√20 - 447 / 100) * (3 / 250 + 1 / 100 * (63 / 25 * 2 - a - b)) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (63 / 25 - z) * (7 / 100 * √20 - 59 / 200 * FS.sol0 * (25 / 13)) :=
    mul_nonneg (by linarith) (by linarith [fs_sol0_lt])
  nlinarith [h1, h2]

/-! ### Monotonicity of `delta` -/

/-- The inequality `3078028960`. -/
theorem ear_x1_neg (tm : Flyspeck.P_main_nonlinear_terminal_v11) {z a b c : ℝ}
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (h : earD z a b c ≤ 20) :
    FS.delta_x1 (z * z) (a * a) (b * b) (c * c) (2 * 2) (2 * 2) < 0 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have key := tm.i3078028960 z a b c 2 2
  simp only [Flyspeck.ineq, Flyspeck.y_of_x, delta_y_ear, Flyspeck.Derive.delta_x1_eq] at key
  rcases key bz ba bb bc t2 t2 with k | k
  · exact k
  · linarith

/-- `delta_mono`. -/
theorem ear_mono (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y z a b c : ℝ}
    (by' : 2 ≤ y ∧ y ≤ 63 / 25) (hyz : y ≤ z) (ba : 2 ≤ a ∧ a ≤ 63 / 25)
    (bb : 2 ≤ b ∧ b ≤ 63 / 25) (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (h : earD y a b c ≤ 20) :
    earD z a b c ≤ earD y a b c := by
  have h1 := ear_x1_neg tm by' ba bb bc h
  have e : earD y a b c = earD z a b c +
      FS.delta_x1 (y * y) (a * a) (b * b) (c * c) (2 * 2) (2 * 2) * (y * y - z * z) +
      c * c * (y * y - z * z) ^ 2 := by
    unfold earD FS.delta_x FS.delta_x1; ring
  have h2 : y * y - z * z ≤ 0 := by nlinarith [by'.1]
  have h3 : 0 ≤ FS.delta_x1 (y * y) (a * a) (b * b) (c * c) (2 * 2) (2 * 2) * (y * y - z * z) :=
    mul_nonneg_of_nonpos_of_nonpos h1.le h2
  have h4 : 0 ≤ c * c * (y * y - z * z) ^ 2 := mul_nonneg (mul_self_nonneg c) (sq_nonneg _)
  linarith

/-! ### `edge2_flatD_x1` -/

/-- `edge2_flatD_x1_delta_lemma2`. -/
theorem edge2_root {d x1 x2 x3 x4 x5 x6 : ℝ} (h : FS.delta_x x1 x2 x3 x4 x5 x6 = d) (h4 : 0 < x4)
    (h1 : FS.delta_x1 x1 x2 x3 x4 x5 x6 < 0) :
    0 ≤ FS.e2b d x2 x3 x4 x5 x6 ^ 2 - 4 * FS.e2a d x2 x3 x4 x5 x6 * FS.e2c d x2 x3 x4 x5 x6 ∧
      FS.edge2_flatD_x1 d x2 x3 x4 x5 x6 = x1 := by
  have ea : FS.e2a d x2 x3 x4 x5 x6 = x4 := by unfold FS.e2a FS.e2c FS.delta_x; ring
  have es : 2 * x4 * x1 + FS.e2b d x2 x3 x4 x5 x6 = -FS.delta_x1 x1 x2 x3 x4 x5 x6 := by
    unfold FS.e2b FS.delta_x FS.delta_x1; ring
  have hd : FS.e2b d x2 x3 x4 x5 x6 ^ 2 - 4 * FS.e2a d x2 x3 x4 x5 x6 * FS.e2c d x2 x3 x4 x5 x6 =
      (2 * x4 * x1 + FS.e2b d x2 x3 x4 x5 x6) ^ 2 := by
    rw [ea]; subst h
    unfold FS.e2b FS.e2c FS.delta_x; ring
  refine ⟨by rw [hd]; exact sq_nonneg _, ?_⟩
  unfold FS.edge2_flatD_x1
  rw [hd, sqrt_sq (by rw [es]; linarith), ea]
  field_simp
  ring

theorem ear_edge2 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {d z a b c : ℝ}
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (h : earD z a b c = d) (h20 : d ≤ 20) :
    0 ≤ FS.e2b d (a * a) (b * b) (c * c) 4 4 ^ 2 -
        4 * FS.e2a d (a * a) (b * b) (c * c) 4 4 * FS.e2c d (a * a) (b * b) (c * c) 4 4 ∧
      FS.edge2_flatD_x1 d (a * a) (b * b) (c * c) 4 4 = z * z := by
  have h1 := ear_x1_neg tm bz ba bb bc (by linarith)
  unfold earD at h
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at h h1
  exact edge2_root h (by nlinarith [bc.1]) h1

/-- `flat_term2_126_x_eval`. -/
theorem flat2_126 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {d z a b c : ℝ} (x3 x4 x5 : ℝ)
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (h : earD z a b c = d) (h20 : d ≤ 20) :
    Flyspeck.flat_term2_126_x d 4 4 (a * a) (b * b) x3 x4 x5 (c * c) = FS.flat_term z := by
  obtain ⟨e1, e2⟩ := ear_edge2 tm bz ba bb bc h h20
  rw [Flyspeck.Derive.flat_term2_126_eq x3 x4 x5 e1 (by rw [e2]; exact mul_self_nonneg z)]
  unfold FS.flat_term2_126_x
  rw [e2, sqrt_mul_self (by linarith [bz.1])]

/-- `flat_term2_135_x_eval`. -/
theorem flat2_135 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {d z a b c : ℝ} (x2 x4 x6 : ℝ)
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (h : earD z a b c = d) (h20 : d ≤ 20) :
    Flyspeck.flat_term2_135_x d 4 4 (a * a) x2 (b * b) x4 (c * c) x6 = FS.flat_term z := by
  obtain ⟨e1, e2⟩ := ear_edge2 tm bz ba bb bc h h20
  rw [Flyspeck.Derive.flat_term2_135_eq x2 x4 x6 e1 (by rw [e2]; exact mul_self_nonneg z)]
  unfold FS.flat_term2_135_x
  rw [e2, sqrt_mul_self (by linarith [bz.1])]

/-! ### `mud` and `delta_126_x`, `delta_135_x` -/

theorem d126 (a b c x3 x4 x5 : ℝ) :
    Flyspeck.delta_126_x (63 / 25 * (63 / 25)) 4 4 (a * a) (b * b) x3 x4 x5 (c * c) =
      earD (63 / 25) a b c := by
  rw [Flyspeck.Derive.delta_126_eq]
  unfold FS.delta_126_x earD FS.delta_x; ring

theorem d135 (a b c x2 x4 x6 : ℝ) :
    Flyspeck.delta_135_x (63 / 25 * (63 / 25)) 4 4 (a * a) x2 (b * b) x4 (c * c) x6 =
      earD (63 / 25) a b c := by
  rw [Flyspeck.Derive.delta_135_eq]
  unfold FS.delta_135_x earD FS.delta_x; ring

/-- `taud_mud_126_x`. -/
theorem mud126 {z a b c : ℝ} (x3 x4 x5 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ earD z a b c) :
    Flyspeck.mud_126_x_v1 z 2 2 (a * a) (b * b) x3 x4 x5 (c * c) =
      FS.mu_y z a b * √(earD z a b c) := by
  have e : FS.delta_126_x (z * z) (2 * 2) (2 * 2) (a * a) (b * b) x3 x4 x5 (c * c) =
      earD z a b c := by
    unfold FS.delta_126_x earD FS.delta_x; ring
  rw [Flyspeck.Derive.mud_126_eq (mul_self_nonneg a) (mul_self_nonneg b) (by rw [e]; exact hD)]
  unfold FS.mud_126_x_v1
  rw [e, sqrt_mul_self ha, sqrt_mul_self hb]

/-- `taud_mud_135_x`. -/
theorem mud135 {z a b c : ℝ} (x2 x4 x6 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ earD z a b c) :
    Flyspeck.mud_135_x_v1 z 2 2 (a * a) x2 (b * b) x4 (c * c) x6 =
      FS.mu_y z a b * √(earD z a b c) := by
  have e : FS.delta_135_x (z * z) (2 * 2) (2 * 2) (a * a) x2 (b * b) x4 (c * c) x6 =
      earD z a b c := by
    unfold FS.delta_135_x earD FS.delta_x; ring
  rw [Flyspeck.Derive.mud_135_eq (mul_self_nonneg a) (mul_self_nonneg b) (by rw [e]; exact hD)]
  unfold FS.mud_135_x_v1
  rw [e, sqrt_mul_self ha, sqrt_mul_self hb]

end Kepler.Sample
