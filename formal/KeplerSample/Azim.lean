/-
The azimuth angle `azim` of HOL Light (`Multivariate/flyspeck.ml`, `azim_def`), on which the fan
and local fan chapters of Flyspeck rest, with basic facts about it (`LocalFan.lean` uses the
first):

* `azim_spec`: where the points are not collinear with the axis, `azim` has the property that
  defines it (HOL Light's `azim`, from `AZIM_EXISTS`);
* `azim_add`: `azim p q + azim q r` is `azim p r` or `azim p r + 2 π`;
* `azim_eq_zero_imp`: if `azim v w w1 w2 = 0` then `w2` is in the half-plane of `w1`.

HOL Light's `collinear` is Mathlib's `Collinear ℝ`.
-/
import Kepler.Statement

namespace Kepler.Sample
open Real

/-! ### Cross product and frames -/

/-- HOL Light's `cross`. -/
noncomputable def cross (a b : Space) : Space :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem inner_coord (x y : Space) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem cross_0 (a b : Space) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross]
theorem cross_1 (a b : Space) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross]
theorem cross_2 (a b : Space) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross]

/-- HOL Light's `orthonormal e1 e2 e3`. -/
def Orthonormal3 (e1 e2 e3 : Space) : Prop :=
  inner ℝ e1 e1 = 1 ∧ inner ℝ e2 e2 = 1 ∧ inner ℝ e3 e3 = 1 ∧ inner ℝ e1 e2 = 0 ∧
    inner ℝ e1 e3 = 0 ∧ inner ℝ e2 e3 = 0 ∧ 0 < inner ℝ (cross e1 e2) e3

theorem Orthonormal3.expand {e1 e2 e3 : Space} (h : Orthonormal3 e1 e2 e3) (y : Space) :
    y = inner ℝ y e1 • e1 + inner ℝ y e2 • e2 + inner ℝ y e3 • e3 := by
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := h
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ e3 e1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ e3 e2 = 0 := by rw [real_inner_comm]; exact h23
  have hon : Orthonormal ℝ ![e1, e2, e3] := by
    rw [orthonormal_iff_ite]
    intro i j
    have n1 : ‖e1‖ = 1 := by
      have := real_inner_self_eq_norm_sq e1
      rw [h11] at this; nlinarith [norm_nonneg e1]
    have n2 : ‖e2‖ = 1 := by
      have := real_inner_self_eq_norm_sq e2
      rw [h22] at this; nlinarith [norm_nonneg e2]
    have n3 : ‖e3‖ = 1 := by
      have := real_inner_self_eq_norm_sq e3
      rw [h33] at this; nlinarith [norm_nonneg e3]
    fin_cases i <;> fin_cases j <;> simp [n1, n2, n3, h12, h13, h23, h21, h31, h32]
  have hb0 := coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hon' : Orthonormal ℝ (basisOfOrthonormalOfCardEqFinrank hon (by simp)) := by
    rw [hb0]; exact hon
  have := ((basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis hon').sum_repr' y
  simp only [Module.Basis.coe_toOrthonormalBasis, hb0, Fin.sum_univ_three] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
  rw [real_inner_comm y e1, real_inner_comm y e2, real_inner_comm y e3] at this
  exact this.symm

theorem Orthonormal3.inner_eq {e1 e2 e3 : Space} (h : Orthonormal3 e1 e2 e3) (x y : Space) :
    inner ℝ x y = inner ℝ x e1 * inner ℝ y e1 + inner ℝ x e2 * inner ℝ y e2 +
      inner ℝ x e3 * inner ℝ y e3 := by
  conv_lhs => rw [h.expand y]
  simp only [inner_add_right, real_inner_smul_right]
  ring

theorem cross_lin (a b c : Space) (α β γ δ : ℝ) :
    inner ℝ (cross (α • a + β • b) (γ • a + δ • b)) c = (α * δ - β * γ) * inner ℝ (cross a b) c := by
  simp only [inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A frame with a given third vector. -/
theorem exists_frame (a3 : Space) (h3 : inner ℝ a3 a3 = 1) : ∃ a1 a2, Orthonormal3 a1 a2 a3 := by
  obtain ⟨u, hu, hu3⟩ : ∃ u : Space, u ≠ 0 ∧ inner ℝ u a3 = 0 := by
    by_cases h0 : a3 0 = 0 ∧ a3 1 = 0
    · refine ⟨!₂[1, 0, 0], ?_, ?_⟩
      · intro e
        have := congrArg (fun x : Space => x 0) e
        simp at this
      · simp [inner_coord, h0.1]
    · refine ⟨!₂[-a3 1, a3 0, 0], ?_, ?_⟩
      · intro e
        have e0 := congrArg (fun x : Space => x 0) e
        have e1 := congrArg (fun x : Space => x 1) e
        simp at e0 e1
        exact h0 ⟨e1, e0⟩
      · simp [inner_coord]; ring
  set a1 : Space := (‖u‖⁻¹ : ℝ) • u with ha1
  have h11 : inner ℝ a1 a1 = 1 := by
    rw [real_inner_self_eq_norm_sq, ha1, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
    norm_num
  have h13 : inner ℝ a1 a3 = 0 := by rw [ha1, real_inner_smul_left, hu3, mul_zero]
  refine ⟨a1, cross a3 a1, h11, ?_, h3, ?_, h13, ?_, ?_⟩
  · have : inner ℝ (cross a3 a1) (cross a3 a1) =
        inner ℝ a3 a3 * inner ℝ a1 a1 - inner ℝ a1 a3 ^ 2 := by
      simp only [inner_coord, cross_0, cross_1, cross_2]; ring
    rw [this, h3, h11, h13]; norm_num
  · simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  · simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  · have : inner ℝ (cross a1 (cross a3 a1)) a3 =
        inner ℝ a1 a1 * inner ℝ a3 a3 - inner ℝ a1 a3 ^ 2 := by
      simp only [inner_coord, cross_0, cross_1, cross_2]; ring
    rw [this, h3, h11, h13]; norm_num

theorem exists_angle {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : ∃ ω, cos ω = α ∧ sin ω = β := by
  have h1 : -1 ≤ α := by nlinarith [sq_nonneg β]
  have h2 : α ≤ 1 := by nlinarith [sq_nonneg β]
  have h3 : 1 - α ^ 2 = β ^ 2 := by linarith
  rcases le_total 0 β with hb | hb
  · exact ⟨arccos α, cos_arccos h1 h2, by rw [sin_arccos, h3, sqrt_sq hb]⟩
  · refine ⟨-arccos α, by rw [cos_neg, cos_arccos h1 h2], ?_⟩
    rw [sin_neg, sin_arccos, h3, ← neg_sq, sqrt_sq (neg_nonneg.2 hb), neg_neg]

theorem exists_polar {y1 y2 : ℝ} (h : ¬(y1 = 0 ∧ y2 = 0)) :
    ∃ r ψ, 0 < r ∧ y1 = r * cos ψ ∧ y2 = r * sin ψ := by
  have hpos : 0 < y1 ^ 2 + y2 ^ 2 := by
    by_contra hc
    have h1 : y1 ^ 2 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    have h2 : y2 ^ 2 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    exact h ⟨pow_eq_zero_iff (by norm_num) |>.1 h1, pow_eq_zero_iff (by norm_num) |>.1 h2⟩
  set r := sqrt (y1 ^ 2 + y2 ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 hpos
  have hr2 : r ^ 2 = y1 ^ 2 + y2 ^ 2 := sq_sqrt hpos.le
  obtain ⟨ψ, hc, hs⟩ := exists_angle (α := y1 / r) (β := y2 / r) (by
    rw [div_pow, div_pow, ← add_div, ← hr2]; exact div_self (ne_of_gt (by positivity)))
  exact ⟨r, ψ, hr0, by rw [hc]; field_simp, by rw [hs]; field_simp⟩

/-- Two frames with the same third vector differ by a rotation. -/
theorem frame_rotation {a1 a2 a3 e1 e2 : Space} (hA : Orthonormal3 a1 a2 a3)
    (hE : Orthonormal3 e1 e2 a3) :
    ∃ ω, e1 = cos ω • a1 + sin ω • a2 ∧ e2 = (-sin ω) • a1 + cos ω • a2 := by
  obtain ⟨e11, e22, -, e12, e13, e23, epos⟩ := hE
  have x1 := hA.expand e1
  have x2 := hA.expand e2
  rw [e13, zero_smul, add_zero] at x1
  rw [e23, zero_smul, add_zero] at x2
  set α := inner ℝ e1 a1
  set β := inner ℝ e1 a2
  set γ := inner ℝ e2 a1
  set δ := inner ℝ e2 a2
  have n1 : α ^ 2 + β ^ 2 = 1 := by
    have := hA.inner_eq e1 e1
    rw [e11, e13] at this; linarith
  have n2 : γ ^ 2 + δ ^ 2 = 1 := by
    have := hA.inner_eq e2 e2
    rw [e22, e23] at this; linarith
  have n3 : α * γ + β * δ = 0 := by
    have := hA.inner_eq e1 e2
    rw [e12, e13] at this; linarith
  have hdet : 0 < (α * δ - β * γ) * inner ℝ (cross a1 a2) a3 := by
    rw [← cross_lin, ← x1, ← x2]; exact epos
  have hpos : 0 < α * δ - β * γ := by
    by_contra hc
    push Not at hc
    nlinarith [hA.2.2.2.2.2.2]
  have hsq : (α * δ - β * γ) ^ 2 = 1 := by
    have : (α * δ - β * γ) ^ 2 = (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) - (α * γ + β * δ) ^ 2 := by ring
    rw [this, n1, n2, n3]; norm_num
  have hone : α * δ - β * γ = 1 := by nlinarith
  have hz : (γ + β) ^ 2 + (δ - α) ^ 2 = 0 := by nlinarith
  have hγ : γ = -β := by nlinarith [sq_nonneg (γ + β), sq_nonneg (δ - α)]
  have hδ : δ = α := by nlinarith [sq_nonneg (γ + β), sq_nonneg (δ - α)]
  obtain ⟨ω, hc, hs⟩ := exists_angle n1
  refine ⟨ω, ?_, ?_⟩
  · rw [hc, hs]; exact x1
  · rw [hc, hs, ← hγ, ← hδ]; exact x2

/-! ### Collinear points -/

theorem collinear_of_sub_eq_smul {v w w1 : Space} {c : ℝ} (h : w1 - v = c • (w - v)) :
    Collinear ℝ {v, w, w1} := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · exact ⟨0, by rw [hp]; simp⟩
  · exact ⟨1, by rw [hp]; simp⟩
  · exact ⟨c, by rw [hp, vadd_eq_add, ← h]; abel⟩

theorem ne_of_not_collinear {v w w1 : Space} (h : ¬ Collinear ℝ {v, w, w1}) : w ≠ v := by
  rintro rfl
  apply h
  have : ({w, w, w1} : Set Space) = {w, w1} := by simp
  rw [this]; exact collinear_pair ℝ _ _

/-! ### `azim` -/

/-- The property that defines `azim` in HOL Light. -/
def AzimSpec (v w w1 w2 : Space) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ < 2 * π ∧ ∃ h1 h2 : ℝ, ∀ e1 e2 e3 : Space, Orthonormal3 e1 e2 e3 →
    dist w v • e3 = w - v → w ≠ v →
    ∃ ψ r1 r2 : ℝ, w1 - v = (r1 * cos ψ) • e1 + (r1 * sin ψ) • e2 + h1 • (w - v) ∧
      w2 - v = (r2 * cos (ψ + θ)) • e1 + (r2 * sin (ψ + θ)) • e2 + h2 • (w - v) ∧
      0 < r1 ∧ 0 < r2

/-- HOL Light's `azim` (`azim_def`). -/
noncomputable def azim (v w w1 w2 : Space) : ℝ := by
  classical exact
    if Collinear ℝ {v, w, w1} ∨ Collinear ℝ {v, w, w2} then 0
    else Classical.epsilon (AzimSpec v w w1 w2)

/-- The frame of an axis. -/
theorem exists_axis_frame {v w : Space} (hvw : w ≠ v) :
    ∃ a1 a2 a3, Orthonormal3 a1 a2 a3 ∧ dist w v • a3 = w - v := by
  have hd : dist w v ≠ 0 := dist_ne_zero.2 hvw
  have h3 : inner ℝ ((dist w v)⁻¹ • (w - v)) ((dist w v)⁻¹ • (w - v)) = 1 := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hvw))]
    norm_num
  obtain ⟨a1, a2, h⟩ := exists_frame _ h3
  exact ⟨a1, a2, _, h, by rw [smul_smul, mul_inv_cancel₀ hd, one_smul]⟩

/-- A vector with given coordinates in the frame of `a1`, `a2`, in a rotated frame. -/
theorem decomp {a1 a2 a3 e1 e2 : Space} (hE : Orthonormal3 e1 e2 a3) {ω : ℝ}
    (he1 : e1 = cos ω • a1 + sin ω • a2) (he2 : e2 = (-sin ω) • a1 + cos ω • a2)
    (hA : Orthonormal3 a1 a2 a3) {v w : Space} (hd : dist w v • a3 = w - v) (hvw : w ≠ v)
    (y : Space) {r ψ : ℝ} (hy1 : inner ℝ y a1 = r * cos ψ) (hy2 : inner ℝ y a2 = r * sin ψ) :
    y = (r * cos (ψ - ω)) • e1 + (r * sin (ψ - ω)) • e2 + (inner ℝ y a3 / dist w v) • (w - v) := by
  have hd0 : dist w v ≠ 0 := dist_ne_zero.2 hvw
  have x := hE.expand y
  have i1 : inner ℝ y e1 = r * cos (ψ - ω) := by
    rw [he1, inner_add_right, real_inner_smul_right, real_inner_smul_right, hy1, hy2, cos_sub]
    ring
  have i2 : inner ℝ y e2 = r * sin (ψ - ω) := by
    rw [he2, inner_add_right, real_inner_smul_right, real_inner_smul_right, hy1, hy2, sin_sub]
    ring
  rw [i1, i2] at x
  rw [← hd, smul_smul, div_mul_cancel₀ _ hd0]
  exact x

theorem exists_azimSpec {v w w1 w2 : Space} (h1 : ¬ Collinear ℝ {v, w, w1})
    (h2 : ¬ Collinear ℝ {v, w, w2}) : ∃ θ, AzimSpec v w w1 w2 θ := by
  have hvw := ne_of_not_collinear h1
  have hd0 : dist w v ≠ 0 := dist_ne_zero.2 hvw
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame hvw
  -- the coordinates of a point not on the axis
  have hne : ∀ w' : Space, ¬ Collinear ℝ {v, w, w'} →
      ¬(inner ℝ (w' - v) a1 = 0 ∧ inner ℝ (w' - v) a2 = 0) := by
    rintro w' hw' ⟨z1, z2⟩
    apply hw'
    have x := hA.expand (w' - v)
    rw [z1, z2, zero_smul, zero_smul, zero_add, zero_add] at x
    refine collinear_of_sub_eq_smul (c := inner ℝ (w' - v) a3 / dist w v) ?_
    rw [← hd, smul_smul, div_mul_cancel₀ _ hd0]; exact x
  obtain ⟨r1, ψ, hr1, p1, p2⟩ := exists_polar (hne w1 h1)
  obtain ⟨r2, φ, hr2, q1, q2⟩ := exists_polar (hne w2 h2)
  set θ := toIcoMod two_pi_pos 0 (φ - ψ) with hθ
  have hmem := toIcoMod_mem_Ico two_pi_pos 0 (φ - ψ)
  have hk : ψ + θ = φ - (toIcoDiv two_pi_pos 0 (φ - ψ) : ℤ) * (2 * π) := by
    have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 (φ - ψ)
    rw [zsmul_eq_mul] at this
    rw [hθ]; linarith
  refine ⟨θ, hmem.1, by simpa using hmem.2, inner ℝ (w1 - v) a3 / dist w v,
    inner ℝ (w2 - v) a3 / dist w v, ?_⟩
  intro e1 e2 e3 hE hd' _
  have he3 : e3 = a3 := smul_right_injective Space hd0 (hd'.trans hd.symm)
  subst he3
  obtain ⟨ω, he1, he2⟩ := frame_rotation hA hE
  refine ⟨ψ - ω, r1, r2, decomp hE he1 he2 hA hd hvw _ p1 p2, ?_, hr1, hr2⟩
  have c1 : cos (ψ - ω + θ) = cos (φ - ω) := by
    rw [show ψ - ω + θ = (φ - ω) - (toIcoDiv two_pi_pos 0 (φ - ψ) : ℤ) * (2 * π) by linarith,
      cos_sub_int_mul_two_pi]
  have s1 : sin (ψ - ω + θ) = sin (φ - ω) := by
    rw [show ψ - ω + θ = (φ - ω) - (toIcoDiv two_pi_pos 0 (φ - ψ) : ℤ) * (2 * π) by linarith,
      sin_sub_int_mul_two_pi]
  rw [c1, s1]
  exact decomp hE he1 he2 hA hd hvw _ q1 q2

/-- HOL Light's theorem `azim`, where the points are not collinear with the axis. -/
theorem azim_spec {v w w1 w2 : Space} (h1 : ¬ Collinear ℝ {v, w, w1})
    (h2 : ¬ Collinear ℝ {v, w, w2}) : AzimSpec v w w1 w2 (azim v w w1 w2) := by
  unfold azim
  rw [if_neg (not_or.2 ⟨h1, h2⟩)]
  exact Classical.epsilon_spec (exists_azimSpec h1 h2)

theorem azim_nonneg (v w w1 w2 : Space) : 0 ≤ azim v w w1 w2 := by
  by_cases h : Collinear ℝ {v, w, w1} ∨ Collinear ℝ {v, w, w2}
  · unfold azim; rw [if_pos h]
  · rw [not_or] at h; exact (azim_spec h.1 h.2).1

theorem azim_lt (v w w1 w2 : Space) : azim v w w1 w2 < 2 * π := by
  by_cases h : Collinear ℝ {v, w, w1} ∨ Collinear ℝ {v, w, w2}
  · unfold azim; rw [if_pos h]; exact two_pi_pos
  · rw [not_or] at h; exact (azim_spec h.1 h.2).2.1

/-- The coordinates of the two points in a frame of the axis. -/
theorem azim_polar {v w w1 w2 a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3)
    (hd : dist w v • a3 = w - v) (h1 : ¬ Collinear ℝ {v, w, w1})
    (h2 : ¬ Collinear ℝ {v, w, w2}) :
    ∃ ψ r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧ inner ℝ (w1 - v) a1 = r1 * cos ψ ∧
      inner ℝ (w1 - v) a2 = r1 * sin ψ ∧
      inner ℝ (w2 - v) a1 = r2 * cos (ψ + azim v w w1 w2) ∧
      inner ℝ (w2 - v) a2 = r2 * sin (ψ + azim v w w1 w2) := by
  obtain ⟨-, -, c1, c2, hs⟩ := azim_spec h1 h2
  obtain ⟨ψ, r1, r2, e1, e2, hr1, hr2⟩ := hs a1 a2 a3 hA hd (ne_of_not_collinear h1)
  obtain ⟨h11, h22, -, h12, h13, h23, -⟩ := hA
  have h21 : inner ℝ a2 a1 = 0 := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ a3 a1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ a3 a2 = 0 := by rw [real_inner_comm]; exact h23
  refine ⟨ψ, r1, r2, hr1, hr2, ?_, ?_, ?_, ?_⟩
  · rw [e1, ← hd]
    simp only [inner_add_left, real_inner_smul_left, h11, h21, h31]; ring
  · rw [e1, ← hd]
    simp only [inner_add_left, real_inner_smul_left, h12, h22, h32]; ring
  · rw [e2, ← hd]
    simp only [inner_add_left, real_inner_smul_left, h11, h21, h31]; ring
  · rw [e2, ← hd]
    simp only [inner_add_left, real_inner_smul_left, h12, h22, h32]; ring

theorem polar_inj {r r' a b : ℝ} (hr : 0 < r) (hr' : 0 < r') (hc : r * cos a = r' * cos b)
    (hs : r * sin a = r' * sin b) : (a : Real.Angle) = b := by
  have h2 : r ^ 2 = r' ^ 2 := by
    have e1 : r ^ 2 = (r * cos a) ^ 2 + (r * sin a) ^ 2 := by
      have := sin_sq_add_cos_sq a; nlinarith
    have e2 : r' ^ 2 = (r' * cos b) ^ 2 + (r' * sin b) ^ 2 := by
      have := sin_sq_add_cos_sq b; nlinarith
    rw [e1, e2, hc, hs]
  have hrr : r = r' := by nlinarith
  subst hrr
  exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' hc) (mul_left_cancel₀ hr.ne' hs)

/-- The azimuth angles add up, modulo `2 π`. -/
theorem azim_add {v w p q r : Space} (hp : ¬ Collinear ℝ {v, w, p}) (hq : ¬ Collinear ℝ {v, w, q})
    (hr : ¬ Collinear ℝ {v, w, r}) :
    azim v w p q + azim v w q r = azim v w p r ∨
      azim v w p q + azim v w q r = azim v w p r + 2 * π := by
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (ne_of_not_collinear hp)
  obtain ⟨ψ1, s1, s2, hs1, hs2, x1, x2, x3, x4⟩ := azim_polar hA hd hp hq
  obtain ⟨ψ2, t1, t2, ht1, ht2, y1, y2, y3, y4⟩ := azim_polar hA hd hq hr
  obtain ⟨ψ3, u1, u2, hu1, hu2, z1, z2, z3, z4⟩ := azim_polar hA hd hp hr
  have e1 := polar_inj hs1 hu1 (x1.symm.trans z1) (x2.symm.trans z2)
  have e2 := polar_inj hs2 ht1 (x3.symm.trans y1) (x4.symm.trans y2)
  have e3 := polar_inj ht2 hu2 (y3.symm.trans z3) (y4.symm.trans z4)
  have e : ((azim v w p q + azim v w q r : ℝ) : Real.Angle) = (azim v w p r : ℝ) := by
    have h1 : ((ψ2 + azim v w q r : ℝ) : Real.Angle) = (ψ3 + azim v w p r : ℝ) := e3
    have h2 : ((ψ1 + azim v w p q : ℝ) : Real.Angle) = (ψ2 : ℝ) := e2
    simp only [Real.Angle.coe_add] at h1 h2 ⊢
    rw [← e1] at h1
    rw [← h2] at h1
    have : ((ψ1 : ℝ) : Real.Angle) + ((azim v w p q : ℝ) + (azim v w q r : ℝ)) =
        (ψ1 : ℝ) + (azim v w p r : ℝ) := by rw [← h1]; abel
    exact add_left_cancel this
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  have b1 := azim_nonneg v w p q
  have b2 := azim_nonneg v w q r
  have b3 := azim_nonneg v w p r
  have c1 := azim_lt v w p q
  have c2 := azim_lt v w q r
  have c3 := azim_lt v w p r
  have hpi := two_pi_pos
  have hk1 : (-1 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk2 : (k : ℝ) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
  have hk2' : k < 2 := by exact_mod_cast hk2
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · left; simp at hk; linarith
  · right; simp at hk; linarith

/-- If the azimuth angle is zero, the second point is in the half-plane of the first. -/
theorem azim_eq_zero_imp {v w w1 w2 : Space} (h1 : ¬ Collinear ℝ {v, w, w1})
    (h2 : ¬ Collinear ℝ {v, w, w2}) (h0 : azim v w w1 w2 = 0) :
    ∃ ρ h : ℝ, 0 < ρ ∧ w2 - v = ρ • (w1 - v) + h • (w - v) := by
  have hvw := ne_of_not_collinear h1
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame hvw
  obtain ⟨-, -, c1, c2, hs⟩ := azim_spec h1 h2
  obtain ⟨ψ, r1, r2, e1, e2, hr1, hr2⟩ := hs a1 a2 a3 hA hd hvw
  rw [h0, add_zero] at e2
  refine ⟨r2 / r1, c2 - r2 / r1 * c1, div_pos hr2 hr1, ?_⟩
  rw [e1, e2]
  have e : r2 = r2 / r1 * r1 := by field_simp
  conv_lhs => rw [e]
  module

end Kepler.Sample
