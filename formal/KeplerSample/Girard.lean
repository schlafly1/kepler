/-
Sample port, towards Flyspeck's `PIIJBJK`.  Fourth part: the solid angle of the cone over a
triangle.

`mu S` is the volume of the part of `S` in the unit ball.

* `mu_wedge`: the wedge of angle `azim 0 a b c < π` at the axis `a` has `mu = 2 / 3 * azim`.
  The measure of a wedge depends only on its angle, because it is the preimage of a standard
  wedge `stdLune` under an isometry (`frame_iso`); it is additive in the angle (`mu_lune_add`),
  and an additive nonnegative function is linear (`additive_linear`).
* `girard`: `mu (tri a b c) = (α + β + γ - π) / 3` for the three angles of the triangle, by
  cutting the ball with the three planes of the triangle (Flyspeck has this as the formula for
  the solid angle of a simplex, `general/sphere.hl`, `volume/vol1.hl`).
-/
import KeplerSample.FaceConvex

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### The volume in the unit ball -/

/-- The volume of the part of `S` in the unit ball. -/
noncomputable def mu (S : Set Space) : ℝ := (volume (S ∩ ball 0 1)).toReal

theorem mu_ne_top (S : Set Space) : volume (S ∩ ball (0 : Space) 1) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

theorem mu_nonneg (S : Set Space) : 0 ≤ mu S := ENNReal.toReal_nonneg

theorem mu_univ : mu univ = 4 / 3 * π := by
  have := holVol_ball (0 : Space) zero_le_one
  unfold holVol at this
  unfold mu
  rw [univ_inter, this]; ring

theorem mu_iso (L : Space ≃ₗᵢ[ℝ] Space) {S : Set Space} (hS : MeasurableSet S) :
    mu (L ⁻¹' S) = mu S := by
  unfold mu
  have hpre : L ⁻¹' S ∩ ball 0 1 = L ⁻¹' (S ∩ ball 0 1) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map]
  rw [hpre, (L.measurePreserving).measure_preimage (hS.inter measurableSet_ball).nullMeasurableSet]

theorem mu_neg {S : Set Space} (hS : MeasurableSet S) : mu (Neg.neg ⁻¹' S) = mu S := by
  have := mu_iso (LinearIsometryEquiv.neg ℝ) hS
  rwa [LinearIsometryEquiv.coe_neg] at this

theorem volume_plane {N : Space} (hN : N ≠ 0) : volume {y : Space | inner ℝ N y = 0} = 0 := by
  have hset : {y : Space | inner ℝ N y = 0} = ((ℝ ∙ N)ᗮ : Submodule ℝ Space) := by
    ext y; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).symm
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  have : N ∈ ((ℝ ∙ N)ᗮ : Submodule ℝ Space) := by rw [htop]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact hN (inner_self_eq_zero.1 this)

/-- Cutting a set with a plane through the origin. -/
theorem mu_split (S : Set Space) (φ : Space → ℝ) {N : Space} (hN : N ≠ 0)
    (hφ : ∀ y, φ y = inner ℝ N y) :
    mu S = mu (S ∩ {y | 0 < φ y}) + mu (S ∩ {y | φ y < 0}) := by
  have hcont : Continuous φ := by
    have : φ = fun y => inner ℝ N y := funext hφ
    rw [this]; fun_prop
  have hP : MeasurableSet {y | 0 < φ y} := (isOpen_lt continuous_const hcont).measurableSet
  have hZ : volume {y | φ y = 0} = 0 := by
    have : {y | φ y = 0} = {y : Space | inner ℝ N y = 0} := by
      ext y
      show φ y = 0 ↔ inner ℝ N y = 0
      rw [hφ]
    rw [this]; exact volume_plane hN
  unfold mu
  rw [← ENNReal.toReal_add (mu_ne_top _) (mu_ne_top _)]
  congr 1
  have e1 : S ∩ {y | 0 < φ y} ∩ ball 0 1 = (S ∩ ball 0 1) ∩ {y | 0 < φ y} :=
    inter_right_comm _ _ _
  have e2 : S ∩ {y | φ y < 0} ∩ ball 0 1 = (S ∩ ball 0 1) ∩ {y | φ y < 0} :=
    inter_right_comm _ _ _
  rw [e1, e2, ← measure_inter_add_diff (S ∩ ball 0 1) hP]
  congr 1
  apply le_antisymm
  · calc volume ((S ∩ ball 0 1) \ {y | 0 < φ y})
        ≤ volume ((S ∩ ball 0 1) ∩ {y | φ y < 0} ∪ {y | φ y = 0}) := measure_mono (by
          rintro y ⟨hy1, hy2⟩
          rcases lt_trichotomy (φ y) 0 with h | h | h
          · exact Or.inl ⟨hy1, h⟩
          · exact Or.inr h
          · exact absurd h hy2)
      _ ≤ volume ((S ∩ ball 0 1) ∩ {y | φ y < 0}) + volume {y | φ y = 0} := measure_union_le _ _
      _ = _ := by rw [hZ, add_zero]
  · exact measure_mono fun y hy => ⟨hy.1, fun h =>
      lt_asymm (show φ y < 0 from hy.2) (show 0 < φ y from h)⟩

/-! ### Additive functions -/

/-- An additive nonnegative function on an interval is linear. -/
theorem additive_linear {h : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hadd : ∀ a b, 0 < a → 0 < b → a + b ≤ P → h (a + b) = h a + h b)
    (hnn : ∀ a, 0 < a → a ≤ P → 0 ≤ h a) : ∀ a, 0 < a → a ≤ P → h a = a / P * h P := by
  have hmono : ∀ a b, 0 < a → a ≤ b → b ≤ P → h a ≤ h b := by
    intro a b ha hab hb
    rcases hab.lt_or_eq with h1 | h1
    · have := hadd a (b - a) ha (by linarith) (by linarith)
      rw [add_sub_cancel] at this
      rw [this]; linarith [hnn (b - a) (by linarith) (by linarith)]
    · rw [h1]
  have hmul : ∀ n : ℕ, ∀ x, 0 < x → ((n : ℝ) + 1) * x ≤ P →
      h (((n : ℝ) + 1) * x) = ((n : ℝ) + 1) * h x := by
    intro n
    induction n with
    | zero => intro x hx _; simp
    | succ n ih =>
      intro x hx hle
      push_cast at hle ⊢
      have hx' : ((n : ℝ) + 1) * x ≤ P := by nlinarith
      have hpos : 0 < ((n : ℝ) + 1) * x := by positivity
      have := hadd (((n : ℝ) + 1) * x) x hpos hx (by linarith)
      rw [ih x hx hx'] at this
      rw [show ((n : ℝ) + 1 + 1) * x = ((n : ℝ) + 1) * x + x by ring, this]; ring
  intro a ha haP
  have hbound : ∀ m : ℕ, |h a - a / P * h P| ≤ h P / ((m : ℝ) + 1) := by
    intro m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = P / ((m : ℝ) + 1) := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have hmx : ((m : ℝ) + 1) * x = P := by rw [hx]; field_simp
    have hhx := hmul m x hx0 (le_of_eq hmx)
    rw [hmx] at hhx
    have hxnn : 0 ≤ h x := hnn x hx0 (by nlinarith)
    have hxe : h P / ((m : ℝ) + 1) = h x := by rw [hhx]; field_simp
    have e : a / P * h P = a / x * h x := by
      rw [hhx, ← hmx]; field_simp
    rw [hxe, e]
    have hk1 : ((⌊a / x⌋₊ : ℕ) : ℝ) ≤ a / x := Nat.floor_le (by positivity)
    have hk2 : a / x < (⌊a / x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊a / x⌋₊ := ⟨_, rfl⟩
    rw [← hk] at hk1 hk2
    have hkx1 : (k : ℝ) * x ≤ a := by rwa [le_div_iff₀ hx0] at hk1
    have hkx2 : a < ((k : ℝ) + 1) * x := by rwa [div_lt_iff₀ hx0] at hk2
    have hU : h a ≤ ((k : ℝ) + 1) * h x := by
      by_cases hle : ((k : ℝ) + 1) * x ≤ P
      · rw [← hmul k x hx0 hle]
        exact hmono _ _ ha hkx2.le hle
      · push Not at hle
        have h1 : h a ≤ h P := hmono a P ha haP le_rfl
        have h2 : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          by_contra hlt
          push Not at hlt
          nlinarith
        nlinarith
    have hLo : (k : ℝ) * h x ≤ h a := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, zero_mul]; exact hnn a ha haP
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        push_cast at hkx1 ⊢
        rw [← hmul k' x hx0 (by linarith)]
        exact hmono _ _ (by positivity) hkx1 haP
    have m1 := mul_le_mul_of_nonneg_right hk1 hxnn
    have m2 := mul_le_mul_of_nonneg_right hk2.le hxnn
    rw [abs_le]
    constructor <;> linarith
  have hPP : 0 ≤ h P := hnn P hP le_rfl
  by_contra hne
  have hε : 0 < |h a - a / P * h P| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (h P / |h a - a / P * h P|)
  have hb := hbound m
  rw [div_lt_iff₀ hε] at hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hm1] at hb
  nlinarith

/-! ### Frames -/

/-- The coordinates in a frame, as an isometry. -/
theorem frame_iso {a1 a2 a3 : Space} (h : Orthonormal3 a1 a2 a3) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ y, (L y) 0 = inner ℝ y a1 ∧ (L y) 1 = inner ℝ y a2 ∧
      (L y) 2 = inner ℝ y a3 := by
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := h
  have h21 : inner ℝ a2 a1 = 0 := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ a3 a1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ a3 a2 = 0 := by rw [real_inner_comm]; exact h23
  have hon : Orthonormal ℝ ![a1, a2, a3] := by
    rw [orthonormal_iff_ite]
    intro i j
    have n1 : ‖a1‖ = 1 := by
      have := real_inner_self_eq_norm_sq a1
      rw [h11] at this; nlinarith [norm_nonneg a1]
    have n2 : ‖a2‖ = 1 := by
      have := real_inner_self_eq_norm_sq a2
      rw [h22] at this; nlinarith [norm_nonneg a2]
    have n3 : ‖a3‖ = 1 := by
      have := real_inner_self_eq_norm_sq a3
      rw [h33] at this; nlinarith [norm_nonneg a3]
    fin_cases i <;> fin_cases j <;> simp [n1, n2, n3, h12, h13, h23, h21, h31, h32]
  have hb0 := coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
  have hon' : Orthonormal ℝ (basisOfOrthonormalOfCardEqFinrank hon (by simp)) := by
    rw [hb0]; exact hon
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin 3) ℝ Space, (b : Fin 3 → Space) = ![a1, a2, a3] :=
    ⟨(basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis hon', by
      rw [Module.Basis.coe_toOrthonormalBasis, hb0]⟩
  refine ⟨b.repr, fun y => ⟨?_, ?_, ?_⟩⟩
  · rw [OrthonormalBasis.repr_apply_apply, hb, real_inner_comm]; rfl
  · rw [OrthonormalBasis.repr_apply_apply, hb, real_inner_comm]; rfl
  · rw [OrthonormalBasis.repr_apply_apply, hb, real_inner_comm]; rfl

theorem Orthonormal3.rotate {a1 a2 a3 : Space} (h : Orthonormal3 a1 a2 a3) (ψ : ℝ) :
    Orthonormal3 (cos ψ • a1 + sin ψ • a2) ((-sin ψ) • a1 + cos ψ • a2) a3 := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hpos⟩ := h
  have h21 : inner ℝ a2 a1 = 0 := by rw [real_inner_comm]; exact h12
  have hcs := sin_sq_add_cos_sq ψ
  refine ⟨?_, ?_, h33, ?_, ?_, ?_, ?_⟩
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11,
      h22, h12, h21]
    nlinarith
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11,
      h22, h12, h21]
    nlinarith
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11,
      h22, h12, h21]
    ring
  · simp only [inner_add_left, real_inner_smul_left, h13, h23]
    ring
  · simp only [inner_add_left, real_inner_smul_left, h13, h23]
    ring
  · have e : inner ℝ (cross (cos ψ • a1 + sin ψ • a2) ((-sin ψ) • a1 + cos ψ • a2)) a3 =
        (sin ψ ^ 2 + cos ψ ^ 2) * inner ℝ (cross a1 a2) a3 := by tr
    rw [e, hcs, one_mul]; exact hpos

/-! ### The standard wedge -/

/-- The standard basis. -/
noncomputable def e0 : Space := EuclideanSpace.single 0 1
noncomputable def e1 : Space := EuclideanSpace.single 1 1
noncomputable def e2 : Space := EuclideanSpace.single 2 1

theorem inner_e0 (y : Space) : inner ℝ y e0 = y 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

theorem inner_e1 (y : Space) : inner ℝ y e1 = y 1 := by
  simp [e1, EuclideanSpace.inner_single_right]

theorem inner_e2 (y : Space) : inner ℝ y e2 = y 2 := by
  simp [e2, EuclideanSpace.inner_single_right]

theorem std_frame : Orthonormal3 e0 e1 e2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_e0]; simp [e0]
  · rw [inner_e1]; simp [e1]
  · rw [inner_e2]; simp [e2]
  · rw [inner_e1]; simp [e0]
  · rw [inner_e2]; simp [e0]
  · rw [inner_e2]; simp [e1]
  · rw [inner_e2, cross_2]; simp [e0, e1]

/-- The wedge of angle `A` at the third axis, from the half plane of the first axis. -/
def stdLune (A : ℝ) : Set Space := {x | 0 < x 1 ∧ 0 < x 0 * sin A - x 1 * cos A}

theorem measurableSet_stdLune (A : ℝ) : MeasurableSet (stdLune A) := by
  have hset : stdLune A = {x : Space | 0 < inner ℝ x e1} ∩
      {x : Space | 0 < inner ℝ x e0 * sin A - inner ℝ x e1 * cos A} := by
    ext x
    simp only [stdLune, mem_inter_iff, inner_e0, inner_e1]
    rfl
  rw [hset]
  exact ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const (by fun_prop))).measurableSet

theorem mu_lune_half : mu (stdLune π) = 2 / 3 * π := by
  have hset : stdLune π = {x : Space | 0 < x 1} := by
    ext x
    simp [stdLune]
  have hN : e1 ≠ 0 := by
    intro h
    have := inner_e1 e1
    have h1 : e1 1 = 1 := by simp [e1]
    rw [h1, h, inner_zero_left] at this
    exact zero_ne_one this
  have hsplit := mu_split univ (fun x : Space => x 1) hN
    (fun y => by rw [real_inner_comm, inner_e1])
  rw [univ_inter, univ_inter, mu_univ] at hsplit
  have hneg : {x : Space | x 1 < 0} = Neg.neg ⁻¹' {x : Space | 0 < x 1} := by
    ext x
    simp
  have hm : MeasurableSet {x : Space | 0 < x 1} := by
    rw [← hset]; exact measurableSet_stdLune π
  rw [hneg, mu_neg hm] at hsplit
  rw [hset]; linarith

theorem mu_lune_add {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B ≤ π) :
    mu (stdLune (A + B)) = mu (stdLune A) + mu (stdLune B) := by
  have hsA : 0 < sin A := sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < sin B := sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsAB : 0 ≤ sin (A + B) := sin_nonneg_of_nonneg_of_le_pi (by linarith) hAB
  have hrel : ∀ x : Space, sin A * (x 0 * sin (A + B) - x 1 * cos (A + B)) =
      sin (A + B) * (x 0 * sin A - x 1 * cos A) + sin B * x 1 := by
    intro x
    rw [sin_add, cos_add]
    linear_combination (x 1 * sin B) * sin_sq_add_cos_sq A
  have hφ : ∀ y : Space, y 0 * sin A - y 1 * cos A = inner ℝ (sin A • e0 - cos A • e1) y := by
    intro y
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, inner_e0,
      real_inner_comm, inner_e1]
    ring
  have hN : sin A • e0 - cos A • e1 ≠ 0 := by
    intro h
    have := hφ e0
    rw [h, inner_zero_left] at this
    simp [e0] at this
    exact hsA.ne' this
  rw [mu_split (stdLune (A + B)) (fun x => x 0 * sin A - x 1 * cos A) hN hφ]
  obtain ⟨L, hL⟩ := frame_iso (std_frame.rotate A)
  have h1 : stdLune (A + B) ∩ {y | 0 < y 0 * sin A - y 1 * cos A} = stdLune A := by
    ext x
    constructor
    · rintro ⟨⟨u, -⟩, v⟩
      exact ⟨u, v⟩
    · rintro ⟨u, v⟩
      have hv : 0 < x 0 * sin A - x 1 * cos A := v
      have hu : 0 < x 1 := u
      have hpos : 0 < sin A * (x 0 * sin (A + B) - x 1 * cos (A + B)) := by
        rw [hrel]; exact add_pos_of_nonneg_of_pos (mul_nonneg hsAB hv.le) (mul_pos hsB hu)
      exact ⟨⟨u, (pos_iff_pos_of_mul_pos hpos).1 hsA⟩, v⟩
  have h2 : stdLune (A + B) ∩ {y | y 0 * sin A - y 1 * cos A < 0} = L ⁻¹' stdLune B := by
    ext x
    obtain ⟨l0, l1, -⟩ := hL x
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_e0, inner_e1] at l0 l1
    have hw2 : (L x) 0 * sin B - (L x) 1 * cos B = x 0 * sin (A + B) - x 1 * cos (A + B) := by
      rw [l0, l1, sin_add, cos_add]; ring
    constructor
    · rintro ⟨⟨u, w⟩, v⟩
      have hv : x 0 * sin A - x 1 * cos A < 0 := v
      refine ⟨?_, ?_⟩
      · show 0 < (L x) 1
        rw [l1]; linarith
      · show 0 < (L x) 0 * sin B - (L x) 1 * cos B
        rw [hw2]; exact w
    · rintro ⟨v', w'⟩
      have hv' : 0 < (L x) 1 := v'
      have hw' : 0 < (L x) 0 * sin B - (L x) 1 * cos B := w'
      rw [l1] at hv'
      rw [hw2] at hw'
      have hv : x 0 * sin A - x 1 * cos A < 0 := by linarith
      have hu : 0 < sin B * x 1 := by
        have := hrel x
        nlinarith [mul_pos hsA hw', mul_nonpos_of_nonneg_of_nonpos hsAB hv.le]
      exact ⟨⟨(pos_iff_pos_of_mul_pos hu).1 hsB, hw'⟩, hv⟩
  rw [h1, h2, mu_iso L (measurableSet_stdLune B)]

theorem mu_stdLune {A : ℝ} (hA : 0 < A) (hAπ : A ≤ π) : mu (stdLune A) = 2 / 3 * A := by
  have := additive_linear (h := fun A => mu (stdLune A)) pi_pos
    (fun a b ha hb hab => mu_lune_add ha hb hab) (fun a _ _ => mu_nonneg _) A hA hAπ
  rw [show mu (stdLune A) = A / π * mu (stdLune π) from this, mu_lune_half]
  field_simp

/-! ### Wedges and triangles -/

theorem not_collinear_of_triple {a b c : Space} (h : triple a b c ≠ 0) :
    ¬ Collinear ℝ {0, a, b} := by
  intro hcol
  have ha : a ≠ 0 := by
    rintro rfl
    exact h (by tr)
  obtain ⟨k, hk⟩ := collinear_zero hcol ha
  exact h (by rw [hk]; tr)

/-- The wedge of angle `azim 0 a b c` at the axis `a`. -/
theorem mu_wedge {a b c : Space} (hD : 0 < triple a b c) :
    mu {y | 0 < triple a b y ∧ 0 < triple a y c} = 2 / 3 * azim 0 a b c ∧
      0 < azim 0 a b c ∧ azim 0 a b c < π := by
  have hb : ¬ Collinear ℝ {0, a, b} := not_collinear_of_triple hD.ne'
  have hc : ¬ Collinear ℝ {0, a, c} :=
    not_collinear_of_triple (b := c) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 hD.ne')
  obtain ⟨k, -, hk, hsin⟩ := triple_eq_sin hb c
  have hs : 0 < sin (azim 0 a b c) := by
    rw [hsin] at hD; exact (pos_iff_pos_of_mul_pos hD).1 (hk hc)
  obtain ⟨hA0, hAπ⟩ := sin_pos_imp (azim_nonneg _ _ _ _) (azim_lt _ _ _ _) hs
  refine ⟨?_, hA0, hAπ⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hD.ne' (by tr)
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (v := 0) (w := a) ha0
  obtain ⟨ψ, r1, r2, hr1, hr2, b1, b2, c1, c2⟩ := azim_polar hA hd hb hc
  simp only [sub_zero] at b1 b2 c1 c2
  obtain ⟨L, hL⟩ := frame_iso (hA.rotate ψ)
  have hda : 0 < dist a 0 := dist_pos.2 ha0
  have hset : {y | 0 < triple a b y ∧ 0 < triple a y c} = L ⁻¹' stdLune (azim 0 a b c) := by
    ext y
    obtain ⟨l0, l1, -⟩ := hL y
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at l0 l1
    have t1 : triple a b y = dist a 0 * r1 * (L y) 1 := by
      rw [frame_triple hA hd b y, b1, b2, l1]; ring
    have t2 : triple a y c = dist a 0 * r2 *
        ((L y) 0 * sin (azim 0 a b c) - (L y) 1 * cos (azim 0 a b c)) := by
      rw [frame_triple hA hd y c, c1, c2, l0, l1, sin_add, cos_add]; ring
    show (0 < triple a b y ∧ 0 < triple a y c) ↔
      (0 < (L y) 1 ∧ 0 < (L y) 0 * sin (azim 0 a b c) - (L y) 1 * cos (azim 0 a b c))
    rw [t1, t2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(pos_iff_pos_of_mul_pos h1).1 (mul_pos hda hr1),
        (pos_iff_pos_of_mul_pos h2).1 (mul_pos hda hr2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos (mul_pos hda hr1) h1, mul_pos (mul_pos hda hr2) h2⟩
  rw [hset, mu_iso L (measurableSet_stdLune _), mu_stdLune hA0 hAπ.le]

theorem mu_split_tri (S : Set Space) {a b c : Space} (h : triple a b c ≠ 0) :
    mu S = mu (S ∩ {y | 0 < triple a b y}) + mu (S ∩ {y | triple a b y < 0}) := by
  refine mu_split S (fun y => triple a b y) (N := cross a b) ?_ (fun y => by tr)
  intro h0
  apply h
  rw [show triple a b c = inner ℝ (cross a b) c by tr, h0, inner_zero_left]

theorem triple_neg_right (a b y : Space) : triple a b (-y) = -triple a b y := by tr

/-- Girard's formula for the cone over a triangle. -/
theorem girard {a b c : Space} (hD : 0 < triple a b c) :
    mu (tri a b c) = (azim 0 a b c + azim 0 b c a + azim 0 c a b - π) / 3 := by
  have hDa : 0 < triple b c a := by rw [← triple_rot]; exact hD
  have hDb : 0 < triple c a b := by rw [← triple_rot]; exact hDa
  obtain ⟨Wa, -, -⟩ := mu_wedge hD
  obtain ⟨Wb, -, -⟩ := mu_wedge hDa
  obtain ⟨Wc, -, -⟩ := mu_wedge hDb
  -- the half spaces
  obtain ⟨Pa, hPa⟩ : ∃ s, s = {y : Space | 0 < triple b c y} := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ s, s = {y : Space | 0 < triple c a y} := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ s, s = {y : Space | 0 < triple a b y} := ⟨_, rfl⟩
  obtain ⟨Na, hNa⟩ : ∃ s, s = {y : Space | triple b c y < 0} := ⟨_, rfl⟩
  obtain ⟨Nb, hNb⟩ : ∃ s, s = {y : Space | triple c a y < 0} := ⟨_, rfl⟩
  obtain ⟨Nc, hNc⟩ : ∃ s, s = {y : Space | triple a b y < 0} := ⟨_, rfl⟩
  have mPa : MeasurableSet Pa := by
    rw [hPa]; exact (isOpen_lt continuous_const (continuous_triple b c)).measurableSet
  have mPb : MeasurableSet Pb := by
    rw [hPb]; exact (isOpen_lt continuous_const (continuous_triple c a)).measurableSet
  have mPc : MeasurableSet Pc := by
    rw [hPc]; exact (isOpen_lt continuous_const (continuous_triple a b)).measurableSet
  have mNa : MeasurableSet Na := by
    rw [hNa]; exact (isOpen_lt (continuous_triple b c) continuous_const).measurableSet
  have sa : ∀ S, mu S = mu (S ∩ Pa) + mu (S ∩ Na) := fun S => by
    rw [hPa, hNa]; exact mu_split_tri S hDa.ne'
  have sb : ∀ S, mu S = mu (S ∩ Pb) + mu (S ∩ Nb) := fun S => by
    rw [hPb, hNb]; exact mu_split_tri S hDb.ne'
  have sc : ∀ S, mu S = mu (S ∩ Pc) + mu (S ∩ Nc) := fun S => by
    rw [hPc, hNc]; exact mu_split_tri S hD.ne'
  have htri : tri a b c = Pa ∩ Pb ∩ Pc := by
    rw [hPa, hPb, hPc]; ext y; simp only [tri, mem_inter_iff, mem_ofPred_eq, and_assoc]
  -- the wedges
  have Wa' : mu (Pb ∩ Pc) = 2 / 3 * azim 0 a b c := by
    rw [← Wa, hPb, hPc]
    congr 1
    ext y
    show (0 < triple c a y ∧ 0 < triple a b y) ↔ (0 < triple a b y ∧ 0 < triple a y c)
    rw [show triple a y c = triple c a y by tr]; tauto
  have Wb' : mu (Pa ∩ Pc) = 2 / 3 * azim 0 b c a := by
    rw [← Wb, hPa, hPc]
    congr 1
    ext y
    show (0 < triple b c y ∧ 0 < triple a b y) ↔ (0 < triple b c y ∧ 0 < triple b y a)
    rw [show triple b y a = triple a b y by tr]
  have Wc' : mu (Pa ∩ Pb) = 2 / 3 * azim 0 c a b := by
    rw [← Wc, hPa, hPb]
    congr 1
    ext y
    show (0 < triple b c y ∧ 0 < triple c a y) ↔ (0 < triple c a y ∧ 0 < triple c y b)
    rw [show triple c y b = triple b c y by tr]; tauto
  -- antipodes
  have anti : ∀ X Y Z X' Y' Z' : Set Space, MeasurableSet X → MeasurableSet Y → MeasurableSet Z →
      X' = Neg.neg ⁻¹' X → Y' = Neg.neg ⁻¹' Y → Z' = Neg.neg ⁻¹' Z →
      mu (X' ∩ Y' ∩ Z') = mu (X ∩ Y ∩ Z) := by
    intro X Y Z X' Y' Z' mX mY mZ hX hY hZ
    rw [hX, hY, hZ, ← preimage_inter, ← preimage_inter]
    exact mu_neg ((mX.inter mY).inter mZ)
  have mNb : MeasurableSet Nb := by
    rw [hNb]; exact (isOpen_lt (continuous_triple c a) continuous_const).measurableSet
  have mNc : MeasurableSet Nc := by
    rw [hNc]; exact (isOpen_lt (continuous_triple a b) continuous_const).measurableSet
  have nPa : Na = Neg.neg ⁻¹' Pa := by
    rw [hNa, hPa]; ext y; simp [triple_neg_right]
  have nPb : Nb = Neg.neg ⁻¹' Pb := by
    rw [hNb, hPb]; ext y; simp [triple_neg_right]
  have nPc : Nc = Neg.neg ⁻¹' Pc := by
    rw [hNc, hPc]; ext y; simp [triple_neg_right]
  have nNa : Pa = Neg.neg ⁻¹' Na := by
    rw [hNa, hPa]; ext y; simp [triple_neg_right]
  have nNb : Pb = Neg.neg ⁻¹' Nb := by
    rw [hNb, hPb]; ext y; simp [triple_neg_right]
  have nNc : Pc = Neg.neg ⁻¹' Nc := by
    rw [hNc, hPc]; ext y; simp [triple_neg_right]
  have A1 : mu (Na ∩ Nb ∩ Nc) = mu (Pa ∩ Pb ∩ Pc) := anti _ _ _ _ _ _ mPa mPb mPc nPa nPb nPc
  have A2 : mu (Pa ∩ Nb ∩ Nc) = mu (Na ∩ Pb ∩ Pc) := anti _ _ _ _ _ _ mNa mPb mPc nNa nPb nPc
  have A3 : mu (Na ∩ Pb ∩ Nc) = mu (Pa ∩ Nb ∩ Pc) := anti _ _ _ _ _ _ mPa mNb mPc nPa nNb nPc
  have A4 : mu (Na ∩ Nb ∩ Pc) = mu (Pa ∩ Pb ∩ Nc) := anti _ _ _ _ _ _ mPa mPb mNc nPa nPb nNc
  -- the eight parts of the ball
  have T0 := sa univ
  rw [univ_inter, univ_inter, mu_univ] at T0
  have T1 := sb Pa
  have T2 := sb Na
  have T3 := sc (Pa ∩ Pb)
  have T4 := sc (Pa ∩ Nb)
  have T5 := sc (Na ∩ Pb)
  have T6 := sc (Na ∩ Nb)
  -- the wedges, cut by the third plane
  have V1 := sa (Pb ∩ Pc)
  rw [show Pb ∩ Pc ∩ Pa = Pa ∩ Pb ∩ Pc by rw [inter_comm, ← inter_assoc],
    show Pb ∩ Pc ∩ Na = Na ∩ Pb ∩ Pc by rw [inter_comm, ← inter_assoc]] at V1
  have V2 := sb (Pa ∩ Pc)
  rw [inter_right_comm Pa Pc Pb, inter_right_comm Pa Pc Nb] at V2
  rw [htri]
  linarith

end Kepler.Sample
