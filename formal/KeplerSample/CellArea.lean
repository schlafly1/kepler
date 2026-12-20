/-
The first half of the main statement, stage 7: towards `CellBound`, the area of a cell
(Flyspeck's `GOTCJAH`, by another proof).

* `mu_rightTri`: the cone over the spherical triangle with a right angle, the angle `β` at the
  third axis, and the side `θ` between them has `mu = (β - arcsin (cos θ * sin β)) / 3`, from
  Girard's formula (`girard`);
* `concaveOn_gfun`, `sum_gfun_le`, `regArea_anti`: `arcsin (t * sin x)` is concave on
  `[0, π]`, with Jensen's inequality for the angles of a polygon;
* `tangent_poly_bound`: the cone cut out by `k ≥ 2` planes that touch a cap of radius `θ`, in
  directions given by an increasing sequence of angles, contains `2 k` disjoint cones over right
  triangles, and its solid angle is at least `regArea (cos θ) k`;
* `cone_bound`: the same for a finite family of directions that are not in a half plane.
-/
import KeplerSample.CountSum
import KeplerSample.Adm1Tri

namespace Kepler.Sample
open Metric Set Real MeasureTheory

/-! ### Vectors with given coordinates -/

/-- The vector with the coordinates `x, y, z`. -/
noncomputable def vec3 (x y z : ℝ) : Space := x • e0 + y • e1 + z • e2

@[simp] theorem vec3_0 (x y z : ℝ) : vec3 x y z 0 = x := by simp [vec3, e0, e1, e2]
@[simp] theorem vec3_1 (x y z : ℝ) : vec3 x y z 1 = y := by simp [vec3, e0, e1, e2]
@[simp] theorem vec3_2 (x y z : ℝ) : vec3 x y z 2 = z := by simp [vec3, e0, e1, e2]

theorem arccos_ratio {p q : Space} {P Q κ : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hp : inner ℝ p p = P ^ 2) (hq : inner ℝ q q = Q ^ 2) (hpq : inner ℝ p q = P * Q * κ) :
    arccos (inner ℝ p q / (‖p‖ * ‖q‖)) = arccos κ := by
  have np : ‖p‖ = P := by
    have : ‖p‖ ^ 2 = P ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hp
    exact (sq_eq_sq₀ (norm_nonneg p) hP.le).1 this
  have nq : ‖q‖ = Q := by
    have : ‖q‖ ^ 2 = Q ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hq
    exact (sq_eq_sq₀ (norm_nonneg q) hQ.le).1 this
  rw [np, nq, hpq]
  congr 1
  field_simp

local macro "co" : tactic =>
  `(tactic| simp only [projA, inner_coord, triple_coord, vec3_0, vec3_1, vec3_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul])

/-- The cone over a spherical triangle with a right angle. -/
theorem mu_rightTri {θ β : ℝ} (hθ : 0 < θ) (hθ2 : θ < π / 2) (hβ : 0 < β) (hβπ : β < π) :
    mu {y : Space | 0 < y 1 ∧ 0 < sin β * y 0 - cos β * y 1 ∧ cos θ * y 0 < sin θ * y 2} =
      (β - arcsin (cos θ * sin β)) / 3 := by
  have hSC : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hsk : sin β ^ 2 + cos β ^ 2 = 1 := sin_sq_add_cos_sq β
  have hS0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hC0 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ2⟩
  have hs0 : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ hβπ
  have hacos : arccos (cos β) = β := arccos_cos hβ.le hβπ.le
  generalize sin θ = S at *
  generalize cos θ = C at *
  generalize sin β = s at *
  generalize cos β = k at *
  obtain ⟨a, ha⟩ : ∃ a, a = vec3 0 0 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = vec3 S 0 C := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = vec3 (S * k) (S * s) (C * k) := ⟨_, rfl⟩
  have hD : 0 < triple a b c := by
    rw [ha, hb, hc]; co
    have := mul_pos (mul_pos hS0 hS0) hs0
    nlinarith
  have hDa : 0 < triple b c a := by rw [← triple_rot]; exact hD
  have hDb : 0 < triple c a b := by rw [← triple_rot]; exact hDa
  have hset : {y : Space | 0 < y 1 ∧ 0 < s * y 0 - k * y 1 ∧ C * y 0 < S * y 2} = tri a b c := by
    ext y
    simp only [tri, mem_setOf_eq]
    have e1 : triple b c y = S * s * (S * y 2 - C * y 0) := by rw [hb, hc]; co; ring
    have e2 : triple c a y = S * (s * y 0 - k * y 1) := by rw [ha, hc]; co; ring
    have e3 : triple a b y = S * y 1 := by rw [ha, hb]; co; ring
    rw [e1, e2, e3]
    have hSs := mul_pos hS0 hs0
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨mul_pos hSs (by linarith), mul_pos hS0 h2, mul_pos hS0 h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(mul_pos_iff_of_pos_left hS0).1 h3,
        (mul_pos_iff_of_pos_left hS0).1 h2,
        by have := (mul_pos_iff_of_pos_left hSs).1 h1; linarith⟩
  have nab : ¬ Collinear ℝ {0, a, b} := not_collinear_of_triple hD.ne'
  have nbc : ¬ Collinear ℝ {0, b, c} := not_collinear_of_triple hDa.ne'
  have nca : ¬ Collinear ℝ {0, c, a} := not_collinear_of_triple hDb.ne'
  have nac : ¬ Collinear ℝ {0, a, c} :=
    not_collinear_of_triple (b := c) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 hD.ne')
  have nba : ¬ Collinear ℝ {0, b, a} :=
    not_collinear_of_triple (b := a) (c := c) (by rw [triple_swap]; exact neg_ne_zero.2 hDa.ne')
  have ncb : ¬ Collinear ℝ {0, c, b} :=
    not_collinear_of_triple (b := b) (c := a) (by rw [triple_swap]; exact neg_ne_zero.2 hDb.ne')
  -- the angle at `a`
  have A1 : azim 0 a b c = β := by
    rw [azim_eq_dihV nab nac (mu_wedge hD).2.2.le, dihV_proj,
      arccos_ratio (P := S) (Q := S) (κ := k) hS0 hS0 ?_ ?_ ?_, hacos]
    · rw [ha, hb]; co; ring
    · rw [ha, hc]; co; linear_combination S ^ 2 * hsk
    · rw [ha, hb, hc]; co; ring
  -- the right angle at `b`
  have A2 : azim 0 b c a = π / 2 := by
    rw [azim_eq_dihV nbc nba (mu_wedge hDa).2.2.le, dihV_proj,
      arccos_ratio (P := S * s) (Q := S) (κ := 0) (mul_pos hS0 hs0) hS0 ?_ ?_ ?_, arccos_zero]
    · rw [hb, hc]; co; grind
    · rw [ha, hb]; co; grind
    · rw [ha, hb, hc]; co; grind
  -- the angle at `c`
  obtain ⟨N, hN⟩ : ∃ N, N = S ^ 2 + C ^ 2 * k ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsq0 : 0 < √N := Real.sqrt_pos.2 hN0
  have A3 : azim 0 c a b = arccos (C * s) := by
    rw [azim_eq_dihV nca ncb (mu_wedge hDb).2.2.le, dihV_proj,
      arccos_ratio (P := √N * S) (Q := √N * S * s) (κ := C * s) (mul_pos hsq0 hS0)
        (mul_pos (mul_pos hsq0 hS0) hs0) ?_ ?_ ?_]
    · rw [ha, hc]; co; grind
    · rw [hb, hc]; co; grind
    · rw [ha, hb, hc]; co; grind
  rw [hset, girard hD, A1, A2, A3, arccos_eq_pi_div_two_sub_arcsin]
  ring

/-! ### The concavity of `arcsin (t * sin x)` -/

theorem ratio_mono {q t c d : ℝ} (hq : 0 < q) (hcd : c ≤ d) :
    c / √(q + t ^ 2 * c ^ 2) ≤ d / √(q + t ^ 2 * d ^ 2) := by
  have hA : 0 < q + t ^ 2 * c ^ 2 := by positivity
  have hB : 0 < q + t ^ 2 * d ^ 2 := by positivity
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB)]
  rcases le_total 0 c with h0 | h0
  · have hd : 0 ≤ d := h0.trans hcd
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le]
    have h1 : c * c ≤ d * d := mul_le_mul hcd hcd h0 hd
    nlinarith [mul_nonneg hq.le (sub_nonneg.2 h1)]
  · rcases le_total 0 d with hd | hd
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.sqrt_nonneg _)).trans
        (mul_nonneg hd (Real.sqrt_nonneg _))
    · have h2 : (-d) * √(q + t ^ 2 * c ^ 2) ≤ (-c) * √(q + t ^ 2 * d ^ 2) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero
          (mul_nonneg (neg_nonneg.2 h0) (Real.sqrt_nonneg _)) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le]
        have h1 : (-d) * (-d) ≤ (-c) * (-c) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith [mul_nonneg hq.le (sub_nonneg.2 h1)]
      linarith

theorem gfun_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : ℝ) :
    HasDerivAt (fun x => arcsin (t * sin x)) (t * cos x / √(1 - t ^ 2 + t ^ 2 * cos x ^ 2)) x := by
  have hlt : |t * sin x| < 1 := by
    rw [abs_mul, abs_of_pos ht0]
    have := mul_le_mul_of_nonneg_left (abs_sin_le_one x) ht0.le
    linarith
  have h0 : HasDerivAt (fun x => t * sin x) (t * cos x) x := (hasDerivAt_sin x).const_mul t
  have ha : HasDerivAt arcsin (1 / √(1 - (t * sin x) ^ 2)) (t * sin x) :=
    hasDerivAt_arcsin (by linarith [(abs_lt.1 hlt).1]) (by linarith [(abs_lt.1 hlt).2])
  have h1 : HasDerivAt (fun x => arcsin (t * sin x))
      (1 / √(1 - (t * sin x) ^ 2) * (t * cos x)) x :=
    HasDerivAt.comp (h₂ := arcsin) (h := fun x => t * sin x) x ha h0
  have e : 1 - (t * sin x) ^ 2 = 1 - t ^ 2 + t ^ 2 * cos x ^ 2 := by
    linear_combination (-t ^ 2) * sin_sq_add_cos_sq x
  rw [e] at h1
  have e2 : 1 / √(1 - t ^ 2 + t ^ 2 * cos x ^ 2) * (t * cos x) =
      t * cos x / √(1 - t ^ 2 + t ^ 2 * cos x ^ 2) := by ring
  rw [e2] at h1
  exact h1

theorem concaveOn_gfun {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ConcaveOn ℝ (Icc 0 π) (fun x => arcsin (t * sin x)) := by
  have hd := gfun_hasDerivAt ht0 ht1
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 π)
    (continuous_arcsin.comp (by fun_prop)).continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(hd x).deriv, (hd y).deriv]
  have hc : cos y ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx.1.le hy.2.le hxy
  have h := ratio_mono (q := 1 - t ^ 2) (t := t) (by nlinarith) hc
  calc t * cos y / √(1 - t ^ 2 + t ^ 2 * cos y ^ 2)
      = t * (cos y / √(1 - t ^ 2 + t ^ 2 * cos y ^ 2)) := by ring
    _ ≤ t * (cos x / √(1 - t ^ 2 + t ^ 2 * cos x ^ 2)) := mul_le_mul_of_nonneg_left h ht0.le
    _ = t * cos x / √(1 - t ^ 2 + t ^ 2 * cos x ^ 2) := by ring

/-- Jensen's inequality for the angles of a polygon around a circle. -/
theorem sum_gfun_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {ι : Type*} (I : Finset ι) (β : ι → ℝ)
    (hβ : ∀ i ∈ I, β i ∈ Icc 0 π) (hsum : ∑ i ∈ I, β i = π) (hI : I.Nonempty) :
    ∑ i ∈ I, arcsin (t * sin (β i)) ≤ I.card * arcsin (t * sin (π / I.card)) := by
  have hk : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have h := (concaveOn_gfun ht0 ht1).le_map_sum (t := I) (w := fun _ => 1 / (I.card : ℝ))
    (p := β) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) hβ
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum] at h
  rw [show π / (I.card : ℝ) = 1 / I.card * π by ring]
  calc ∑ i ∈ I, arcsin (t * sin (β i))
      = I.card * (1 / I.card * ∑ i ∈ I, arcsin (t * sin (β i))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hk.le

/-- The area of the regular polygon decreases with the number of sides. -/
theorem regArea_anti {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    regArea t k ≤ regArea t m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (hm.trans hmk)
  have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : (0 : ℝ) ≤ m / k := by positivity
  have hb : (0 : ℝ) ≤ 1 - m / k := by rw [sub_nonneg, div_le_one hk0]; exact hmk'
  have h := (concaveOn_gfun ht0 ht1).2 (show π / (m : ℝ) ∈ Icc 0 π from
    ⟨by positivity, div_le_self pi_pos.le hm1⟩) (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, sin_zero, arcsin_zero, add_zero] at h
  rw [show (m : ℝ) / k * (π / m) = π / k by field_simp] at h
  unfold regArea
  have h2 : (m : ℝ) * arcsin (t * sin (π / m)) ≤ k * arcsin (t * sin (π / k)) := by
    calc (m : ℝ) * arcsin (t * sin (π / m)) = k * (m / k * arcsin (t * sin (π / m))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hk0.le
  linarith

/-! ### Triangles in a frame -/

/-- The cone over a right triangle at the third vector of a frame, on the side of the second. -/
def triP (b1 b2 b3 : Space) (θ β : ℝ) : Set Space :=
  {y | 0 < inner ℝ y b2 ∧ 0 < sin β * inner ℝ y b1 - cos β * inner ℝ y b2 ∧
    cos θ * inner ℝ y b1 < sin θ * inner ℝ y b3}

/-- The mirror image of `triP`. -/
def triM (b1 b2 b3 : Space) (θ β : ℝ) : Set Space :=
  {y | inner ℝ y b2 < 0 ∧ 0 < sin β * inner ℝ y b1 + cos β * inner ℝ y b2 ∧
    cos θ * inner ℝ y b1 < sin θ * inner ℝ y b3}

theorem measurableSet_triP (b1 b2 b3 : Space) (θ β : ℝ) : MeasurableSet (triP b1 b2 b3 θ β) := by
  have : triP b1 b2 b3 θ β = {y | 0 < inner ℝ y b2} ∩
      {y | 0 < sin β * inner ℝ y b1 - cos β * inner ℝ y b2} ∩
      {y | cos θ * inner ℝ y b1 < sin θ * inner ℝ y b3} := by
    ext y; simp only [triP, mem_inter_iff, mem_setOf_eq, and_assoc]
  rw [this]
  exact (((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt (by fun_prop) (by fun_prop))).measurableSet

theorem measurableSet_triM (b1 b2 b3 : Space) (θ β : ℝ) : MeasurableSet (triM b1 b2 b3 θ β) := by
  have : triM b1 b2 b3 θ β = {y | inner ℝ y b2 < 0} ∩
      {y | 0 < sin β * inner ℝ y b1 + cos β * inner ℝ y b2} ∩
      {y | cos θ * inner ℝ y b1 < sin θ * inner ℝ y b3} := by
    ext y; simp only [triM, mem_inter_iff, mem_setOf_eq, and_assoc]
  rw [this]
  exact (((isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt (by fun_prop) (by fun_prop))).measurableSet

theorem mu_triP {b1 b2 b3 : Space} (hB : Orthonormal3 b1 b2 b3) {θ β : ℝ} (hθ : 0 < θ)
    (hθ2 : θ < π / 2) (hβ : 0 < β) (hβπ : β < π) :
    mu (triP b1 b2 b3 θ β) = (β - arcsin (cos θ * sin β)) / 3 := by
  obtain ⟨L, hL⟩ := frame_iso hB
  have hstd : {y : Space | 0 < y 1 ∧ 0 < sin β * y 0 - cos β * y 1 ∧ cos θ * y 0 < sin θ * y 2} =
      triP e0 e1 e2 θ β := by
    ext y; simp only [triP, mem_setOf_eq, inner_e0, inner_e1, inner_e2]
  rw [← mu_rightTri hθ hθ2 hβ hβπ, hstd, ← mu_iso L (measurableSet_triP e0 e1 e2 θ β)]
  congr 1
  ext y
  simp only [triP, mem_preimage, mem_setOf_eq, inner_e0, inner_e1, inner_e2, (hL y).1,
    (hL y).2.1, (hL y).2.2]

theorem Orthonormal3.flip {b1 b2 b3 : Space} (hB : Orthonormal3 b1 b2 b3) :
    Orthonormal3 (-b1) b2 (-b3) := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hpos⟩ := hB
  refine ⟨by rw [inner_neg_neg]; exact h11, h22, by rw [inner_neg_neg]; exact h33,
    by rw [inner_neg_left, h12, neg_zero], by rw [inner_neg_neg]; exact h13,
    by rw [inner_neg_right, h23, neg_zero], ?_⟩
  simp only [inner_coord, cross_0, cross_1, cross_2, PiLp.neg_apply] at hpos ⊢
  nlinarith

theorem mu_triM {b1 b2 b3 : Space} (hB : Orthonormal3 b1 b2 b3) {θ β : ℝ} (hθ : 0 < θ)
    (hθ2 : θ < π / 2) (hβ : 0 < β) (hβπ : β < π) :
    mu (triM b1 b2 b3 θ β) = (β - arcsin (cos θ * sin β)) / 3 := by
  rw [← mu_triP hB.flip hθ hθ2 hβ hβπ, ← mu_neg (measurableSet_triP (-b1) b2 (-b3) θ β)]
  congr 1
  ext y
  simp only [triP, triM, mem_preimage, mem_setOf_eq, inner_neg_left, inner_neg_right, neg_neg]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem mu_union {A B : Set Space} (hd : Disjoint A B) (hB : MeasurableSet B) :
    mu (A ∪ B) = mu A + mu B := by
  unfold mu
  rw [union_inter_distrib_right,
    measure_union (hd.mono inter_subset_left inter_subset_left) (hB.inter measurableSet_ball),
    ENNReal.toReal_add (mu_ne_top A) (mu_ne_top B)]

theorem sum_mu_le {ι : Type*} (I : Finset ι) (R : ι → Set Space) (T : Set Space)
    (hmeas : ∀ i ∈ I, MeasurableSet (R i)) (hsub : ∀ i ∈ I, R i ⊆ T)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j)) : ∑ i ∈ I, mu (R i) ≤ mu T := by
  unfold mu
  rw [← ENNReal.toReal_sum (fun i _ => mu_ne_top (R i))]
  refine ENNReal.toReal_mono (mu_ne_top T) ?_
  rw [← measure_biUnion_finset (fun i hi j hj hij => ?_)
    (fun i hi => (hmeas i hi).inter measurableSet_ball)]
  · exact measure_mono (iUnion₂_subset fun i hi => inter_subset_inter_left _ (hsub i hi))
  · exact (hdisj i hi j hj hij).mono inter_subset_left inter_subset_left

/-! ### Sectors -/

/-- The frame turned by the angle `ψ`. -/
noncomputable def rb1 (a1 a2 : Space) (ψ : ℝ) : Space := cos ψ • a1 + sin ψ • a2
noncomputable def rb2 (a1 a2 : Space) (ψ : ℝ) : Space := (-sin ψ) • a1 + cos ψ • a2

theorem inner_rb1 (a1 a2 y : Space) (ψ : ℝ) :
    inner ℝ y (rb1 a1 a2 ψ) = cos ψ * inner ℝ y a1 + sin ψ * inner ℝ y a2 := by
  simp only [rb1, inner_add_right, inner_smul_right]

theorem inner_rb2 (a1 a2 y : Space) (ψ : ℝ) :
    inner ℝ y (rb2 a1 a2 ψ) = -sin ψ * inner ℝ y a1 + cos ψ * inner ℝ y a2 := by
  simp only [rb2, inner_add_right, inner_smul_right]

theorem polar_core {u1 u2 β : ℝ} (h2 : 0 < u2) (hβ0 : 0 ≤ β) (hβπ : β < π)
    (h : 0 < sin β * u1 - cos β * u2) :
    ∃ ρ ω, 0 < ρ ∧ 0 < ω ∧ ω < β ∧ u1 = ρ * cos ω ∧ u2 = ρ * sin ω := by
  obtain ⟨ρ, ω0, hρ, e1, e2⟩ := exists_polar (y1 := u1) (y2 := u2) (fun h => by linarith [h.2])
  have hs0 : 0 < sin ω0 := by rw [e2] at h2; exact (pos_iff_pos_of_mul_pos h2).1 hρ
  obtain ⟨ω, hω⟩ : ∃ ω, ω = arccos (cos ω0) := ⟨_, rfl⟩
  have hc : cos ω = cos ω0 := by rw [hω]; exact cos_arccos (neg_one_le_cos _) (cos_le_one _)
  have hs : sin ω = sin ω0 := by
    rw [hω, sin_arccos, show 1 - cos ω0 ^ 2 = sin ω0 ^ 2 by linarith [sin_sq_add_cos_sq ω0],
      sqrt_sq hs0.le]
  have hω0 : 0 ≤ ω := by rw [hω]; exact arccos_nonneg _
  have hωπ : ω ≤ π := by rw [hω]; exact arccos_le_pi _
  have hωpos : 0 < ω := by
    rcases hω0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, sin_zero] at hs; linarith
  have hlt : ω < β := by
    by_contra hc'
    have h3 : sin (β - ω) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [not_lt.1 hc']) (by linarith)
    have h4 : 0 < ρ * sin (β - ω) := by
      rw [sin_sub, hc, hs]; rw [e1, e2] at h; linarith
    nlinarith
  exact ⟨ρ, ω, hρ, hωpos, hlt, by rw [hc]; exact e1, by rw [hs]; exact e2⟩

theorem triP_polar {a1 a2 a3 : Space} {θ ψ β : ℝ} (hβ0 : 0 ≤ β) (hβπ : β < π) {y : Space}
    (hy : y ∈ triP (rb1 a1 a2 ψ) (rb2 a1 a2 ψ) a3 θ β) :
    ∃ ρ ω, 0 < ρ ∧ 0 < ω ∧ ω < β ∧ inner ℝ y a1 = ρ * cos (ψ + ω) ∧
      inner ℝ y a2 = ρ * sin (ψ + ω) ∧ cos θ * (ρ * cos ω) < sin θ * inner ℝ y a3 := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [inner_rb1, inner_rb2] at h2
  rw [inner_rb2] at h1
  rw [inner_rb1] at h3
  obtain ⟨ρ, ω, hρ, hω, hωβ, e1, e2⟩ := polar_core h1 hβ0 hβπ h2
  refine ⟨ρ, ω, hρ, hω, hωβ, ?_, ?_, by rw [← e1]; exact h3⟩
  · rw [cos_add]
    linear_combination cos ψ * e1 - sin ψ * e2 - inner ℝ y a1 * sin_sq_add_cos_sq ψ
  · rw [sin_add]
    linear_combination sin ψ * e1 + cos ψ * e2 - inner ℝ y a2 * sin_sq_add_cos_sq ψ

theorem triM_polar {a1 a2 a3 : Space} {θ ψ β : ℝ} (hβ0 : 0 ≤ β) (hβπ : β < π) {y : Space}
    (hy : y ∈ triM (rb1 a1 a2 ψ) (rb2 a1 a2 ψ) a3 θ β) :
    ∃ ρ ω, 0 < ρ ∧ 0 < ω ∧ ω < β ∧ inner ℝ y a1 = ρ * cos (ψ - ω) ∧
      inner ℝ y a2 = ρ * sin (ψ - ω) ∧ cos θ * (ρ * cos ω) < sin θ * inner ℝ y a3 := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [inner_rb1, inner_rb2] at h2
  rw [inner_rb2] at h1
  rw [inner_rb1] at h3
  obtain ⟨ρ, ω, hρ, hω, hωβ, e1, e2⟩ := polar_core
    (u1 := cos ψ * inner ℝ y a1 + sin ψ * inner ℝ y a2)
    (u2 := -(-sin ψ * inner ℝ y a1 + cos ψ * inner ℝ y a2)) (by linarith) hβ0 hβπ (by linarith)
  refine ⟨ρ, ω, hρ, hω, hωβ, ?_, ?_, by rw [← e1]; exact h3⟩
  · rw [cos_sub]
    linear_combination cos ψ * e1 + sin ψ * e2 - inner ℝ y a1 * sin_sq_add_cos_sq ψ
  · rw [sin_sub]
    linear_combination sin ψ * e1 - cos ψ * e2 - inner ℝ y a2 * sin_sq_add_cos_sq ψ

theorem cos_le_of_far {w x : ℝ} (hw : 0 ≤ w) (h1 : w ≤ x) (h2 : x ≤ 2 * π - w) :
    cos x ≤ cos w := by
  rcases le_total x π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi hw h h1
  · rw [← cos_two_pi_sub x]
    exact cos_le_cos_of_nonneg_of_le_pi hw (by linarith) (by linarith)

/-- The half space of the tangent plane in the direction of the angle `α`. -/
def tanC (a1 a2 a3 : Space) (θ α : ℝ) : Set Space :=
  {y | cos θ * (cos α * inner ℝ y a1 + sin α * inner ℝ y a2) < sin θ * inner ℝ y a3}

theorem tanC_of_polar {a1 a2 a3 : Space} {θ α ρ φ ω : ℝ} {y : Space} (hC : 0 < cos θ)
    (hρ : 0 < ρ) (e1 : inner ℝ y a1 = ρ * cos φ) (e2 : inner ℝ y a2 = ρ * sin φ)
    (h3 : cos θ * (ρ * cos ω) < sin θ * inner ℝ y a3) (hle : cos (φ - α) ≤ cos ω) :
    y ∈ tanC a1 a2 a3 θ α := by
  show cos θ * (cos α * inner ℝ y a1 + sin α * inner ℝ y a2) < sin θ * inner ℝ y a3
  have e : cos α * inner ℝ y a1 + sin α * inner ℝ y a2 = ρ * cos (φ - α) := by
    rw [e1, e2, cos_sub]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hρ.le) hC.le
  linarith

theorem triP_subset {a1 a2 a3 : Space} {θ ψ β α : ℝ} (hC : 0 < cos θ) (hβ0 : 0 ≤ β) (hβπ : β < π) {y : Space}
    (hy : y ∈ triP (rb1 a1 a2 ψ) (rb2 a1 a2 ψ) a3 θ β)
    (hα : ∃ d, cos α = cos (ψ + d) ∧ sin α = sin (ψ + d) ∧ (d = 0 ∨ (2 * β ≤ d ∧ d ≤ 2 * π))) :
    y ∈ tanC a1 a2 a3 θ α := by
  obtain ⟨ρ, ω, hρ, hω, hωβ, e1, e2, h3⟩ := triP_polar hβ0 hβπ hy
  obtain ⟨d, hc, hs, hd⟩ := hα
  refine tanC_of_polar hC hρ e1 e2 h3 ?_
  have e : cos (ψ + ω - α) = cos (d - ω) := by
    rw [cos_sub, hc, hs, ← cos_sub, show ψ + ω - (ψ + d) = -(d - ω) by ring, cos_neg]
  rw [e]
  rcases hd with rfl | ⟨hd1, hd2⟩
  · rw [zero_sub, cos_neg]
  · exact cos_le_of_far hω.le (by linarith) (by linarith)

theorem triM_subset {a1 a2 a3 : Space} {θ ψ β α : ℝ} (hC : 0 < cos θ) (hβ0 : 0 ≤ β) (hβπ : β < π) {y : Space}
    (hy : y ∈ triM (rb1 a1 a2 ψ) (rb2 a1 a2 ψ) a3 θ β)
    (hα : ∃ d, cos α = cos (ψ - d) ∧ sin α = sin (ψ - d) ∧ (d = 0 ∨ (2 * β ≤ d ∧ d ≤ 2 * π))) :
    y ∈ tanC a1 a2 a3 θ α := by
  obtain ⟨ρ, ω, hρ, hω, hωβ, e1, e2, h3⟩ := triM_polar hβ0 hβπ hy
  obtain ⟨d, hc, hs, hd⟩ := hα
  refine tanC_of_polar hC hρ e1 e2 h3 ?_
  have e : cos (ψ - ω - α) = cos (d - ω) := by
    rw [cos_sub, hc, hs, ← cos_sub, show ψ - ω - (ψ - d) = d - ω by ring]
  rw [e]
  rcases hd with rfl | ⟨hd1, hd2⟩
  · rw [zero_sub, cos_neg]
  · exact cos_le_of_far hω.le (by linarith) (by linarith)

theorem polar_disj {ρ ρ' φ φ' X Y : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (h1 : X = ρ * cos φ)
    (h2 : Y = ρ * sin φ) (h1' : X = ρ' * cos φ') (h2' : Y = ρ' * sin φ') (hlt : φ < φ')
    (hlt2 : φ' < φ + 2 * π) : False := by
  have h := polar_inj hρ hρ' (h1.symm.trans h1') (h2.symm.trans h2')
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have ha : (-1 : ℝ) < n := by nlinarith [pi_pos]
  have hb : (n : ℝ) < 0 := by nlinarith [pi_pos]
  have ha' : -1 < n := by exact_mod_cast ha
  have hb' : n < 0 := by exact_mod_cast hb
  omega

/-! ### The polygon of tangent planes -/

/-- The solid angle of the cone cut out by `k ≥ 2` planes that touch the cap of radius `θ`
around the third vector of a frame is at least the area of the regular polygon. -/
theorem tangent_poly_bound {a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3) {θ : ℝ} (hθ : 0 < θ)
    (hθ2 : θ < π / 2) {k : ℕ} (hk : 2 ≤ k) (s : ℕ → ℝ) (hs : StrictMono s)
    (hper : ∀ i, s (i + k) = s i + 2 * π) :
    regArea (cos θ) k ≤ 3 * mu (⋂ i ∈ Finset.range k, tanC a1 a2 a3 θ (s i)) := by
  have hC : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ2⟩
  have ht1 : cos θ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ2.le hθ
    rwa [cos_zero] at this
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun i => (s (i + 1) - s i) / 2 := ⟨_, rfl⟩
  have hβi : ∀ i, β i = (s (i + 1) - s i) / 2 := fun i => by rw [hβ]
  have hmono : ∀ i j, i ≤ j → s i ≤ s j := fun i j h => hs.monotone h
  have hβ0 : ∀ i, 0 < β i := fun i => by
    have := hs (Nat.lt_succ_self i); rw [hβi]; linarith
  have hβπ : ∀ i, β i < π := fun i => by
    have := hs (show i + 1 < i + k by omega); rw [hper] at this; rw [hβi]; linarith
  have h0k : s k = s 0 + 2 * π := by have := hper 0; rwa [zero_add] at this
  obtain ⟨T, hT⟩ : ∃ T, T = ⋂ i ∈ Finset.range k, tanC a1 a2 a3 θ (s i) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Set Space,
    P = fun i => triP (rb1 a1 a2 (s i)) (rb2 a1 a2 (s i)) a3 θ (β i) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Set Space,
    M = fun i => triM (rb1 a1 a2 (s (i + 1))) (rb2 a1 a2 (s (i + 1))) a3 θ (β i) := ⟨_, rfl⟩
  have hPsub : ∀ i, i < k → P i ⊆ T := by
    intro i hi y hy
    rw [hP] at hy
    rw [hT]
    simp only [mem_iInter, Finset.mem_range]
    intro j hj
    apply triP_subset hC (hβ0 i).le (hβπ i) hy
    rcases lt_trichotomy j i with h | h | h
    · refine ⟨s j + 2 * π - s i,
        by rw [show s i + (s j + 2 * π - s i) = s j + 2 * π by ring, cos_add_two_pi],
        by rw [show s i + (s j + 2 * π - s i) = s j + 2 * π by ring, sin_add_two_pi],
        Or.inr ⟨?_, ?_⟩⟩
      · have := hmono (i + 1) (j + k) (by omega); rw [hper] at this; rw [hβi]; linarith
      · have := hmono j i h.le; linarith
    · subst h; exact ⟨0, by rw [add_zero], by rw [add_zero], Or.inl rfl⟩
    · refine ⟨s j - s i, by rw [add_sub_cancel], by rw [add_sub_cancel], Or.inr ⟨?_, ?_⟩⟩
      · have := hmono (i + 1) j h; rw [hβi]; linarith
      · have := hmono j (i + k) (by omega); rw [hper] at this; linarith
  have hMsub : ∀ i, i < k → M i ⊆ T := by
    intro i hi y hy
    rw [hM] at hy
    rw [hT]
    simp only [mem_iInter, Finset.mem_range]
    intro j hj
    apply triM_subset hC (hβ0 i).le (hβπ i) hy
    rcases lt_trichotomy j (i + 1) with h | h | h
    · refine ⟨s (i + 1) - s j, by rw [sub_sub_cancel], by rw [sub_sub_cancel], Or.inr ⟨?_, ?_⟩⟩
      · have := hmono j i (by omega); rw [hβi]; linarith
      · have h1 := hmono (i + 1) k (by omega)
        have h3 := hmono 0 j (by omega)
        linarith
    · subst h; exact ⟨0, by rw [sub_zero], by rw [sub_zero], Or.inl rfl⟩
    · refine ⟨s (i + 1) + 2 * π - s j,
        by rw [show s (i + 1) - (s (i + 1) + 2 * π - s j) = s j - 2 * π by ring, cos_sub_two_pi],
        by rw [show s (i + 1) - (s (i + 1) + 2 * π - s j) = s j - 2 * π by ring, sin_sub_two_pi],
        Or.inr ⟨?_, ?_⟩⟩
      · have := hmono j (i + k) (by omega); rw [hper] at this; rw [hβi]; linarith
      · have := hmono (i + 1) j h.le; linarith
  have harcP : ∀ i y, y ∈ P i → ∃ ρ φ, 0 < ρ ∧ s i < φ ∧ φ < s i + β i ∧
      inner ℝ y a1 = ρ * cos φ ∧ inner ℝ y a2 = ρ * sin φ := by
    intro i y hy
    rw [hP] at hy
    obtain ⟨ρ, ω, hρ, hω, hωβ, e1, e2, -⟩ := triP_polar (hβ0 i).le (hβπ i) hy
    exact ⟨ρ, s i + ω, hρ, by linarith, by linarith, e1, e2⟩
  have harcM : ∀ i y, y ∈ M i → ∃ ρ φ, 0 < ρ ∧ s i + β i < φ ∧ φ < s (i + 1) ∧
      inner ℝ y a1 = ρ * cos φ ∧ inner ℝ y a2 = ρ * sin φ := by
    intro i y hy
    rw [hM] at hy
    obtain ⟨ρ, ω, hρ, hω, hωβ, e1, e2, -⟩ := triM_polar (hβ0 i).le (hβπ i) hy
    exact ⟨ρ, s (i + 1) - ω, hρ, by rw [hβi] at hωβ ⊢; linarith, by linarith, e1, e2⟩
  have hPM : ∀ i, Disjoint (P i) (M i) := by
    intro i
    rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨ρ, φ, hρ, l1, l2, e1, e2⟩ := harcP i y h1
    obtain ⟨ρ', φ', hρ', l1', l2', e1', e2'⟩ := harcM i y h2
    have := hβπ i
    rw [hβi] at this
    exact polar_disj hρ hρ' e1 e2 e1' e2' (by linarith) (by linarith)
  have hKarc : ∀ i y, y ∈ P i ∪ M i → ∃ ρ φ, 0 < ρ ∧ s i < φ ∧ φ < s (i + 1) ∧
      inner ℝ y a1 = ρ * cos φ ∧ inner ℝ y a2 = ρ * sin φ := by
    intro i y hy
    have hb := hβ0 i
    have hbi := hβi i
    rcases hy with hy | hy
    · obtain ⟨ρ, φ, hρ, l1, l2, e1, e2⟩ := harcP i y hy
      exact ⟨ρ, φ, hρ, l1, by linarith, e1, e2⟩
    · obtain ⟨ρ, φ, hρ, l1, l2, e1, e2⟩ := harcM i y hy
      exact ⟨ρ, φ, hρ, by linarith, l2, e1, e2⟩
  have hKlt : ∀ i j, i < j → j < k → Disjoint (P i ∪ M i) (P j ∪ M j) := by
    intro i j hij hj
    rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨ρ, φ, hρ, l1, l2, e1, e2⟩ := hKarc i y h1
    obtain ⟨ρ', φ', hρ', l1', l2', e1', e2'⟩ := hKarc j y h2
    have m1 := hmono (i + 1) j hij
    have m2 := hmono (j + 1) k hj
    have m3 := hmono 0 i (Nat.zero_le i)
    exact polar_disj hρ hρ' e1 e2 e1' e2' (by linarith) (by linarith)
  have hKdisj : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k, i ≠ j →
      Disjoint (P i ∪ M i) (P j ∪ M j) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hKlt i j h hj
    · exact (hKlt j i h hi).symm
  have hmP : ∀ i, MeasurableSet (P i) := fun i => by rw [hP]; exact measurableSet_triP _ _ _ _ _
  have hmM : ∀ i, MeasurableSet (M i) := fun i => by rw [hM]; exact measurableSet_triM _ _ _ _ _
  have hmuK : ∀ i, mu (P i ∪ M i) = 2 * ((β i - arcsin (cos θ * sin (β i))) / 3) := by
    intro i
    rw [mu_union (hPM i) (hmM i)]
    have e1 : mu (P i) = (β i - arcsin (cos θ * sin (β i))) / 3 := by
      rw [hP]; exact mu_triP (hA.rotate (s i)) hθ hθ2 (hβ0 i) (hβπ i)
    have e2 : mu (M i) = (β i - arcsin (cos θ * sin (β i))) / 3 := by
      rw [hM]; exact mu_triM (hA.rotate (s (i + 1))) hθ hθ2 (hβ0 i) (hβπ i)
    rw [e1, e2]; ring
  have hsum := sum_mu_le (Finset.range k) (fun i => P i ∪ M i) T
    (fun i _ => (hmP i).union (hmM i))
    (fun i hi => union_subset (hPsub i (Finset.mem_range.1 hi)) (hMsub i (Finset.mem_range.1 hi)))
    hKdisj
  have hβsum : ∑ i ∈ Finset.range k, β i = π := by
    have h1 : ∑ i ∈ Finset.range k, (s (i + 1) - s i) = s k - s 0 := Finset.sum_range_sub s k
    rw [hβ, ← Finset.sum_div, h1, h0k]; ring
  have hJ := sum_gfun_le hC ht1 (Finset.range k) β
    (fun i _ => ⟨(hβ0 i).le, (hβπ i).le⟩) hβsum ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [Finset.card_range] at hJ
  have hsum2 : ∑ i ∈ Finset.range k, mu (P i ∪ M i) =
      (2 * π - 2 * ∑ i ∈ Finset.range k, arcsin (cos θ * sin (β i))) / 3 := by
    rw [Finset.sum_congr rfl (fun i _ => hmuK i), ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_sub_distrib, hβsum]
    ring
  rw [hsum2] at hsum
  unfold regArea
  linarith

/-! ### Directions in a plane -/

theorem mu_mono {S T : Set Space} (h : S ⊆ T) : mu S ≤ mu T :=
  ENNReal.toReal_mono (mu_ne_top T) (measure_mono (inter_subset_inter_left _ h))

theorem exists_angle_Ico {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ α, 0 ≤ α ∧ α < 2 * π ∧ cos α = c ∧ sin α = s := by
  obtain ⟨ω, hc, hs⟩ := exists_angle h
  have hm := toIcoMod_mem_Ico two_pi_pos 0 ω
  refine ⟨toIcoMod two_pi_pos 0 ω, hm.1, by linarith [hm.2], ?_, ?_⟩
  · rw [← hc, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, cos_sub_int_mul_two_pi]
  · rw [← hs, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sin_sub_int_mul_two_pi]

/-- The points of a finite set of angles in `[0, 2 π)`, in order, and continued with the
period `2 π`. -/
theorem exists_periodic_seq (A : Finset ℝ) (hA : ∀ α ∈ A, 0 ≤ α ∧ α < 2 * π)
    (hne : A.Nonempty) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ (∀ i, s (i + A.card) = s i + 2 * π) ∧
      ∀ α ∈ A, ∃ i < A.card, s i = α := by
  classical
  have hk0 : 0 < A.card := hne.card_pos
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ,
    f = fun r => if h : r < A.card then A.orderEmbOfFin rfl ⟨r, h⟩ else 0 := ⟨_, rfl⟩
  have hfmem : ∀ r, r < A.card → f r ∈ A := fun r h => by
    rw [hf]; simp only [dif_pos h]; exact Finset.orderEmbOfFin_mem A rfl _
  have hfmono : ∀ r r', r < r' → r' < A.card → f r < f r' := by
    intro r r' h h'
    rw [hf]; simp only [dif_pos h', dif_pos (h.trans h')]
    exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 h)
  refine ⟨fun i => f (i % A.card) + 2 * π * ((i / A.card : ℕ) : ℝ), ?_, ?_, ?_⟩
  · intro i j hij
    show f (i % A.card) + 2 * π * ((i / A.card : ℕ) : ℝ) <
      f (j % A.card) + 2 * π * ((j / A.card : ℕ) : ℝ)
    have hq : i / A.card ≤ j / A.card := Nat.div_le_div_right hij.le
    have hri := Nat.mod_lt i hk0
    have hrj := Nat.mod_lt j hk0
    rcases hq.lt_or_eq with hq | hq
    · have h1 := hA _ (hfmem _ hri)
      have h2 := hA _ (hfmem _ hrj)
      have h3 : ((i / A.card : ℕ) : ℝ) + 1 ≤ ((j / A.card : ℕ) : ℝ) := by exact_mod_cast hq
      nlinarith [pi_pos]
    · have h1 := Nat.div_add_mod i A.card
      have h2 := Nat.div_add_mod j A.card
      rw [hq] at h1
      have h3 : i % A.card < j % A.card := by
        generalize A.card * (j / A.card) = m at h1 h2
        omega
      have := hfmono _ _ h3 hrj
      rw [hq]; linarith
  · intro i
    show f ((i + A.card) % A.card) + 2 * π * (((i + A.card) / A.card : ℕ) : ℝ) =
      f (i % A.card) + 2 * π * ((i / A.card : ℕ) : ℝ) + 2 * π
    rw [Nat.add_mod_right, Nat.add_div_right i hk0]
    push_cast; ring
  · intro α hα
    obtain ⟨⟨i, hi⟩, rfl⟩ : α ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hα
    refine ⟨i, hi, ?_⟩
    show f (i % A.card) + 2 * π * ((i / A.card : ℕ) : ℝ) = _
    rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, hf]
    simp only [dif_pos hi, Nat.cast_zero, mul_zero, add_zero]

/-- The solid angle of a cone cut out by planes that touch the cap of radius `θ` around the
third vector of a frame, in directions that are not all in a half plane. -/
theorem cone_bound {a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3) {θ : ℝ} (hθ : 0 < θ)
    (hθ2 : θ < π / 2) {ι : Type*} (N : Finset ι) (c s : ι → ℝ)
    (hcs : ∀ w ∈ N, c w ^ 2 + s w ^ 2 = 1)
    (hspan : ∀ ψ : ℝ, ∃ w ∈ N, 0 < c w * cos ψ + s w * sin ψ) :
    regArea (cos θ) N.card ≤ 3 * mu {y : Space | 0 < inner ℝ y a3 ∧
      ∀ w ∈ N, cos θ * (c w * inner ℝ y a1 + s w * inner ℝ y a2) < sin θ * inner ℝ y a3} := by
  classical
  have hC : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ2⟩
  have hS : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have ht1 : cos θ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ2.le hθ
    rwa [cos_zero] at this
  have hex : ∀ w, ∃ α, w ∈ N → (0 ≤ α ∧ α < 2 * π ∧ cos α = c w ∧ sin α = s w) := by
    intro w
    by_cases hw : w ∈ N
    · obtain ⟨α, h⟩ := exists_angle_Ico (hcs w hw)
      exact ⟨α, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose α hα using hex
  obtain ⟨A, hAdef⟩ : ∃ A, A = N.image α := ⟨_, rfl⟩
  have hAmem : ∀ w ∈ N, α w ∈ A := fun w hw => by rw [hAdef]; exact Finset.mem_image_of_mem α hw
  have hAr : ∀ x ∈ A, 0 ≤ x ∧ x < 2 * π := by
    intro x hx
    rw [hAdef] at hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(hα w hw).1, (hα w hw).2.1⟩
  have hspanA : ∀ ψ, ∃ x ∈ A, 0 < cos (x - ψ) := by
    intro ψ
    obtain ⟨w, hw, h⟩ := hspan ψ
    exact ⟨α w, hAmem w hw, by rw [cos_sub, (hα w hw).2.2.1, (hα w hw).2.2.2]; exact h⟩
  have hAne : A.Nonempty := by
    obtain ⟨x, hx, -⟩ := hspanA 0
    exact ⟨x, hx⟩
  have hA2 : 2 ≤ A.card := by
    by_contra hc
    have h1 : A.card ≤ 1 := by omega
    obtain ⟨x0, hx0⟩ := hAne
    obtain ⟨x, hx, hpos⟩ := hspanA (x0 + π)
    have e : x = x0 := Finset.card_le_one.1 h1 x hx x0 hx0
    rw [e, show x0 - (x0 + π) = -π by ring, cos_neg, cos_pi] at hpos
    linarith
  obtain ⟨sq, hsm, hper, hsurj⟩ := exists_periodic_seq A hAr hAne
  have hb := tangent_poly_bound hA hθ hθ2 hA2 sq hsm hper
  have hcard : A.card ≤ N.card := by rw [hAdef]; exact Finset.card_image_le
  have h1 := regArea_anti hC ht1 (by omega : 1 ≤ A.card) hcard
  have hsub : (⋂ i ∈ Finset.range A.card, tanC a1 a2 a3 θ (sq i)) ⊆ {y : Space |
      0 < inner ℝ y a3 ∧ ∀ w ∈ N, cos θ * (c w * inner ℝ y a1 + s w * inner ℝ y a2) <
        sin θ * inner ℝ y a3} := by
    intro y hy
    simp only [mem_iInter, Finset.mem_range] at hy
    have hT : ∀ w ∈ N, cos θ * (c w * inner ℝ y a1 + s w * inner ℝ y a2) <
        sin θ * inner ℝ y a3 := by
      intro w hw
      obtain ⟨i, hi, e⟩ := hsurj (α w) (hAmem w hw)
      have h := hy i hi
      rw [e] at h
      rw [← (hα w hw).2.2.1, ← (hα w hw).2.2.2]
      exact h
    refine ⟨?_, hT⟩
    by_contra hZ
    have h3 := mul_nonpos_of_nonneg_of_nonpos hS.le (not_lt.1 hZ)
    by_cases h0 : inner ℝ y a1 = 0 ∧ inner ℝ y a2 = 0
    · obtain ⟨w, hw, -⟩ := hspan 0
      have h := hT w hw
      rw [h0.1, h0.2] at h
      simp only [mul_zero, add_zero] at h
      linarith
    · obtain ⟨ρ, φ, hρ, e1, e2⟩ := exists_polar h0
      obtain ⟨w, hw, hpos⟩ := hspan φ
      have h := hT w hw
      rw [e1, e2] at h
      have e : cos θ * (c w * (ρ * cos φ) + s w * (ρ * sin φ)) =
          cos θ * (ρ * (c w * cos φ + s w * sin φ)) := by ring
      have h2 := mul_pos hC (mul_pos hρ hpos)
      rw [e] at h
      linarith
  have h2 := mu_mono hsub
  linarith
