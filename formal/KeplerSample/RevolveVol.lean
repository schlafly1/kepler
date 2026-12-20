/-
The first half of the main statement, stage 24: the volume of a solid of revolution, by slices
(towards the 2-cells of `TSKAJXY`, `packing/TSKAJXY3.hl`).

* `disc_vol`: the area of a disc of the plane;
* `vol_rev`: the volume of `{z | z 2 ∈ I ∧ z 0 ^ 2 + z 1 ^ 2 ≤ g (z 2)}` is the integral of
  `π * g` on `I`;
* `rcone_iff`: a circular cone in coordinates;
* `vol_dcone_std`: the volume of the intersection of two opposite circular cones with the apices
  at the distance `d` (Flyspeck's `MCELL2_VOL` has this from `VOLUME_FRUSTT`);
* `vol_sector_std`: the volume of the part of a circular cone in a closed ball at its apex.
The proofs are not Flyspeck's.
-/
import KeplerSample.Revolve

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

/-- The area of a disc. -/
theorem disc_vol (r : ℝ) :
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ r} = ENNReal.ofReal (π * r) := by
  rcases lt_or_ge r 0 with hr | hr
  · have he : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ r} = ∅ := by
      ext w
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos (by nlinarith [pi_pos])]
  · have he : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ r} =
        (WithLp.toLp 2) ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√r) := by
      ext w
      simp only [mem_setOf_eq, mem_preimage, mem_closedBall, dist_zero_right,
        EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_le_sqrt_iff hr).symm
    rw [he, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet,
      EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (sqrt_nonneg r),
      Real.sq_sqrt hr, ← ENNReal.ofReal_mul hr, mul_comm]

/-- The volume of a solid of revolution about the third axis. -/
theorem vol_rev {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ} (hg : Measurable g) :
    volume {z : Space | z 2 ∈ I ∧ z 0 ^ 2 + z 1 ^ 2 ≤ g (z 2)} =
      ∫⁻ t in I, ENNReal.ofReal (π * g t) := by
  obtain ⟨T, hTd⟩ : ∃ T : Set (ℝ × (Fin 2 → ℝ)),
      T = {p | p.1 ∈ I ∧ p.2 0 ^ 2 + p.2 1 ^ 2 ≤ g p.1} := ⟨_, rfl⟩
  have hT : MeasurableSet T := by
    rw [hTd]
    exact (hI.preimage measurable_fst).inter
      (measurableSet_le (by fun_prop) (hg.comp measurable_fst))
  have hΦ : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘ (WithLp.ofLp (p := 2))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have hset : {z : Space | z 2 ∈ I ∧ z 0 ^ 2 + z 1 ^ 2 ≤ g (z 2)} =
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘ (WithLp.ofLp (p := 2))) ⁻¹' T := by
    rw [hTd]
    ext z
    rfl
  rw [hset, hΦ.measure_preimage hT.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hT, ← lintegral_indicator hI]
  congr 1
  ext t
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht]
    have : Prod.mk t ⁻¹' T = {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ g t} := by
      rw [hTd]; ext w; simp [ht]
    rw [this, disc_vol]
  · rw [indicator_of_notMem ht]
    have : Prod.mk t ⁻¹' T = ∅ := by
      rw [hTd]; ext w; simp [ht]
    rw [this, measure_empty]

theorem rev_meas {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ} (hg : Measurable g) :
    MeasurableSet {z : Space | z 2 ∈ I ∧ z 0 ^ 2 + z 1 ^ 2 ≤ g (z 2)} := by
  have hT : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | p.1 ∈ I ∧ p.2 0 ^ 2 + p.2 1 ^ 2 ≤ g p.1} :=
    (hI.preimage measurable_fst).inter (measurableSet_le (by fun_prop) (hg.comp measurable_fst))
  have hΦ : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘ (WithLp.ofLp (p := 2))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  exact hΦ.measurable hT

/-- A cubic and its derivative. -/
theorem cubic_deriv (A B C x : ℝ) :
    HasDerivAt (fun y : ℝ => A * y ^ 3 + B * y ^ 2 + C * y) (3 * A * x ^ 2 + 2 * B * x + C) x := by
  have h3 := (hasDerivAt_pow 3 x).const_mul A
  have h2 := (hasDerivAt_pow 2 x).const_mul B
  have h1 := (hasDerivAt_id' x).const_mul C
  have h := (h3.add h2).add h1
  convert h using 1
  norm_num
  ring

/-- The integral of a nonnegative function from a primitive. -/
theorem lint_Ioc {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (f t) = ENNReal.ofReal (F b - F a) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hf.intervalIntegrable a b), intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun x hx => h0 x (Ioc_subset_Icc_self hx)))]

theorem lint_Icc {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (f x) x)
    (hf : Continuous f) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (f t) = ENNReal.ofReal (F b - F a) := by
  rw [← lint_Ioc hab hF hf h0]
  exact setLIntegral_congr Ioc_ae_eq_Icc.symm

theorem norm3 (z : Space) : ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A circular cone, in the coordinate along the axis and the square of the distance to it. -/
theorem rcone_iff {c : ℝ} (hc0 : 0 < c) {s r2 : ℝ} (hr : 0 ≤ r2) :
    s ≥ √(r2 + s ^ 2) * c ↔ 0 ≤ s ∧ r2 * c ^ 2 ≤ (1 - c ^ 2) * s ^ 2 := by
  have hn : √(r2 + s ^ 2) * √(r2 + s ^ 2) = r2 + s ^ 2 := mul_self_sqrt (by positivity)
  have hn0 : 0 ≤ √(r2 + s ^ 2) := sqrt_nonneg _
  have e : √(r2 + s ^ 2) * c * (√(r2 + s ^ 2) * c) = (r2 + s ^ 2) * c ^ 2 := by
    linear_combination c ^ 2 * hn
  constructor
  · intro h
    have h1 : 0 ≤ √(r2 + s ^ 2) * c := mul_nonneg hn0 hc0.le
    have h2 := mul_self_le_mul_self h1 h
    rw [e] at h2
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hs, h⟩
    by_contra hlt
    push Not at hlt
    have h2 := mul_self_lt_mul_self hs hlt
    rw [e] at h2
    nlinarith

set_option maxHeartbeats 1600000 in
/-- The volume of the intersection of two opposite circular cones. -/
theorem vol_dcone_std {d c : ℝ} (hd : 0 < d) (hc0 : 0 < c) (hc1 : c < 1) :
    volume {z : Space | d * z 2 ≥ ‖z‖ * d * c ∧
        d ^ 2 - d * z 2 ≥ √(‖z‖ ^ 2 - 2 * (d * z 2) + d ^ 2) * d * c} =
      ENNReal.ofReal (2 * (π * ((1 - c ^ 2) / c ^ 2) / 3 * (d / 2) ^ 3)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - c ^ 2) / c ^ 2 := ⟨_, rfl⟩
  rw [← hk]
  have hc2 : 0 < c ^ 2 := by positivity
  have hkc : k * c ^ 2 = 1 - c ^ 2 := by rw [hk]; field_simp
  have hk0 : 0 ≤ k := by rw [hk]; exact div_nonneg (by nlinarith) hc2.le
  have hg1 : Measurable fun s : ℝ => k * s ^ 2 := by fun_prop
  have hg2 : Measurable fun s : ℝ => k * (d - s) ^ 2 := by fun_prop
  have hset : {z : Space | d * z 2 ≥ ‖z‖ * d * c ∧
        d ^ 2 - d * z 2 ≥ √(‖z‖ ^ 2 - 2 * (d * z 2) + d ^ 2) * d * c} =
      {z : Space | z 2 ∈ Icc 0 (d / 2) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => k * s ^ 2) (z 2)} ∪
      {z : Space | z 2 ∈ Ioc (d / 2) d ∧
        z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => k * (d - s) ^ 2) (z 2)} := by
    ext z
    obtain ⟨s, hs⟩ : ∃ s, s = z 2 := ⟨_, rfl⟩
    obtain ⟨r2, hr2⟩ : ∃ r2, r2 = z 0 ^ 2 + z 1 ^ 2 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r2 := by rw [hr2]; positivity
    have hnorm : ‖z‖ = √(r2 + s ^ 2) := by rw [norm3, hr2, hs]
    have e2 : ‖z‖ ^ 2 - 2 * (d * s) + d ^ 2 = r2 + (d - s) ^ 2 := by
      rw [hnorm, sq_sqrt (by positivity)]; ring
    have c1 : d * s ≥ ‖z‖ * d * c ↔ s ≥ √(r2 + s ^ 2) * c := by
      rw [hnorm]
      constructor <;> intro h <;> nlinarith
    have c2 : d ^ 2 - d * s ≥ √(‖z‖ ^ 2 - 2 * (d * s) + d ^ 2) * d * c ↔
        d - s ≥ √(r2 + (d - s) ^ 2) * c := by
      rw [e2]
      constructor <;> intro h <;> nlinarith
    have key : ∀ t : ℝ, r2 ≤ k * t ^ 2 ↔ r2 * c ^ 2 ≤ (1 - c ^ 2) * t ^ 2 := by
      intro t
      rw [← hkc]
      constructor
      · intro h
        nlinarith [mul_le_mul_of_nonneg_right h hc2.le]
      · intro h
        exact le_of_mul_le_mul_right (by linarith) hc2
    show (d * z 2 ≥ ‖z‖ * d * c ∧
        d ^ 2 - d * z 2 ≥ √(‖z‖ ^ 2 - 2 * (d * z 2) + d ^ 2) * d * c) ↔
      ((z 2 ∈ Icc 0 (d / 2) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ k * z 2 ^ 2) ∨
        (z 2 ∈ Ioc (d / 2) d ∧ z 0 ^ 2 + z 1 ^ 2 ≤ k * (d - z 2) ^ 2))
    rw [← hs, ← hr2, c1, c2, rcone_iff hc0 hr0, rcone_iff hc0 hr0, ← key, ← key]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_or_gt s (d / 2) with h | h
      · exact Or.inl ⟨⟨h1, h⟩, h2⟩
      · exact Or.inr ⟨⟨h, by linarith⟩, h4⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨h1, h3⟩, by linarith, ?_⟩
        have : s ^ 2 ≤ (d - s) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hk0]
      · refine ⟨⟨by linarith, ?_⟩, by linarith, h3⟩
        have : (d - s) ^ 2 ≤ s ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hk0]
  have hdisj : Disjoint
      {z : Space | z 2 ∈ Icc 0 (d / 2) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => k * s ^ 2) (z 2)}
      {z : Space | z 2 ∈ Ioc (d / 2) d ∧
        z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => k * (d - s) ^ 2) (z 2)} := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨-, h1⟩, -⟩ ⟨⟨h2, -⟩, -⟩
    linarith
  rw [hset, measure_union hdisj (rev_meas measurableSet_Ioc hg2), vol_rev measurableSet_Icc hg1,
    vol_rev measurableSet_Ioc hg2]
  have i1 : ∫⁻ t in Icc 0 (d / 2), ENNReal.ofReal (π * (fun s : ℝ => k * s ^ 2) t) =
      ENNReal.ofReal (π * k / 3 * (d / 2) ^ 3) := by
    have h := lint_Icc (f := fun t : ℝ => π * (k * t ^ 2))
      (F := fun y : ℝ => π * k / 3 * y ^ 3 + 0 * y ^ 2 + 0 * y) (a := 0) (b := d / 2)
      (by linarith) (fun x => (cubic_deriv (π * k / 3) 0 0 x).congr_deriv (by ring))
      (by fun_prop) (fun x _ => mul_nonneg pi_pos.le (mul_nonneg hk0 (sq_nonneg x)))
    rw [show π * k / 3 * (d / 2) ^ 3 = (fun y : ℝ => π * k / 3 * y ^ 3 + 0 * y ^ 2 + 0 * y)
      (d / 2) - (fun y : ℝ => π * k / 3 * y ^ 3 + 0 * y ^ 2 + 0 * y) 0 by simp]
    exact h
  have i2 : ∫⁻ t in Ioc (d / 2) d, ENNReal.ofReal (π * (fun s : ℝ => k * (d - s) ^ 2) t) =
      ENNReal.ofReal (π * k / 3 * (d / 2) ^ 3) := by
    have h := lint_Ioc (f := fun t : ℝ => π * (k * (d - t) ^ 2))
      (F := fun y : ℝ => π * k / 3 * y ^ 3 + -(π * k * d) * y ^ 2 + π * k * d ^ 2 * y)
      (a := d / 2) (b := d)
      (by linarith) (fun x => (cubic_deriv (π * k / 3) (-(π * k * d)) (π * k * d ^ 2) x).congr_deriv
        (by ring))
      (by fun_prop) (fun x _ => mul_nonneg pi_pos.le (mul_nonneg hk0 (sq_nonneg _)))
    rw [show π * k / 3 * (d / 2) ^ 3 =
      (fun y : ℝ => π * k / 3 * y ^ 3 + -(π * k * d) * y ^ 2 + π * k * d ^ 2 * y) d -
      (fun y : ℝ => π * k / 3 * y ^ 3 + -(π * k * d) * y ^ 2 + π * k * d ^ 2 * y) (d / 2) by
        ring]
    exact h
  have hnn : 0 ≤ π * k / 3 * (d / 2) ^ 3 := by positivity
  rw [i1, i2, ← ENNReal.ofReal_add hnn hnn]
  congr 1
  ring

set_option maxHeartbeats 1600000 in
/-- The volume of the part of a circular cone in a closed ball at its apex. -/
theorem vol_sector_std {ε c : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hc1 : c < 1) :
    volume {z : Space | z 2 ≥ ‖z‖ * c ∧ ‖z‖ ≤ ε} =
      ENNReal.ofReal (2 * π / 3 * ε ^ 3 * (1 - c)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - c ^ 2) / c ^ 2 := ⟨_, rfl⟩
  have hc2 : 0 < c ^ 2 := by positivity
  have hkc : k * c ^ 2 = 1 - c ^ 2 := by rw [hk]; field_simp
  have hk0 : 0 ≤ k := by rw [hk]; exact div_nonneg (by nlinarith) hc2.le
  have hg1 : Measurable fun s : ℝ => k * s ^ 2 := by fun_prop
  have hg2 : Measurable fun s : ℝ => ε ^ 2 - s ^ 2 := by fun_prop
  have hset : {z : Space | z 2 ≥ ‖z‖ * c ∧ ‖z‖ ≤ ε} =
      {z : Space | z 2 ∈ Icc 0 (c * ε) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => k * s ^ 2) (z 2)} ∪
      {z : Space | z 2 ∈ Ioc (c * ε) ε ∧
        z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => ε ^ 2 - s ^ 2) (z 2)} := by
    ext z
    obtain ⟨s, hs⟩ : ∃ s, s = z 2 := ⟨_, rfl⟩
    obtain ⟨r2, hr2⟩ : ∃ r2, r2 = z 0 ^ 2 + z 1 ^ 2 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r2 := by rw [hr2]; positivity
    have hnorm : ‖z‖ = √(r2 + s ^ 2) := by rw [norm3, hr2, hs]
    have key : ∀ t : ℝ, r2 ≤ k * t ^ 2 ↔ r2 * c ^ 2 ≤ (1 - c ^ 2) * t ^ 2 := by
      intro t
      rw [← hkc]
      constructor
      · intro h
        nlinarith [mul_le_mul_of_nonneg_right h hc2.le]
      · intro h
        exact le_of_mul_le_mul_right (by linarith) hc2
    have hball : ‖z‖ ≤ ε ↔ r2 + s ^ 2 ≤ ε ^ 2 := by
      rw [hnorm]; exact Real.sqrt_le_left hε.le
    show (z 2 ≥ ‖z‖ * c ∧ ‖z‖ ≤ ε) ↔
      ((z 2 ∈ Icc 0 (c * ε) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ k * z 2 ^ 2) ∨
        (z 2 ∈ Ioc (c * ε) ε ∧ z 0 ^ 2 + z 1 ^ 2 ≤ ε ^ 2 - z 2 ^ 2))
    rw [hball, ← hs, ← hr2]
    rw [hnorm, rcone_iff hc0 hr0, ← key]
    have hcε : 0 < c * ε := mul_pos hc0 hε
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_or_gt s (c * ε) with h | h
      · exact Or.inl ⟨⟨h1, h⟩, h2⟩
      · exact Or.inr ⟨⟨h, by nlinarith⟩, by linarith⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨h1, h3⟩, ?_⟩
        have h4 : s ^ 2 ≤ (c * ε) ^ 2 := by nlinarith
        have h5 := (key s).1 h3
        exact le_of_mul_le_mul_right (by nlinarith : (r2 + s ^ 2) * c ^ 2 ≤ ε ^ 2 * c ^ 2) hc2
      · refine ⟨⟨by linarith, ?_⟩, by linarith⟩
        rw [key]
        have h4 : (c * ε) ^ 2 < s ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h3 hc2.le]
  have hcε : c * ε ≤ ε := by nlinarith
  have hdisj : Disjoint
      {z : Space | z 2 ∈ Icc 0 (c * ε) ∧ z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => k * s ^ 2) (z 2)}
      {z : Space | z 2 ∈ Ioc (c * ε) ε ∧
        z 0 ^ 2 + z 1 ^ 2 ≤ (fun s : ℝ => ε ^ 2 - s ^ 2) (z 2)} := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨-, h1⟩, -⟩ ⟨⟨h2, -⟩, -⟩
    linarith
  rw [hset, measure_union hdisj (rev_meas measurableSet_Ioc hg2), vol_rev measurableSet_Icc hg1,
    vol_rev measurableSet_Ioc hg2]
  have i1 : ∫⁻ t in Icc 0 (c * ε), ENNReal.ofReal (π * (fun s : ℝ => k * s ^ 2) t) =
      ENNReal.ofReal (π * k / 3 * (c * ε) ^ 3) := by
    have h := lint_Icc (f := fun t : ℝ => π * (k * t ^ 2))
      (F := fun y : ℝ => π * k / 3 * y ^ 3 + 0 * y ^ 2 + 0 * y) (a := 0) (b := c * ε)
      (by positivity) (fun x => (cubic_deriv (π * k / 3) 0 0 x).congr_deriv (by ring))
      (by fun_prop) (fun x _ => mul_nonneg pi_pos.le (mul_nonneg hk0 (sq_nonneg x)))
    rw [show π * k / 3 * (c * ε) ^ 3 = (fun y : ℝ => π * k / 3 * y ^ 3 + 0 * y ^ 2 + 0 * y)
      (c * ε) - (fun y : ℝ => π * k / 3 * y ^ 3 + 0 * y ^ 2 + 0 * y) 0 by simp]
    exact h
  have i2 : ∫⁻ t in Ioc (c * ε) ε, ENNReal.ofReal (π * (fun s : ℝ => ε ^ 2 - s ^ 2) t) =
      ENNReal.ofReal (π * (2 / 3 * ε ^ 3 - (ε ^ 2 * (c * ε) - (c * ε) ^ 3 / 3))) := by
    have h := lint_Ioc (f := fun t : ℝ => π * (ε ^ 2 - t ^ 2))
      (F := fun y : ℝ => -(π / 3) * y ^ 3 + 0 * y ^ 2 + π * ε ^ 2 * y)
      (a := c * ε) (b := ε) hcε
      (fun x => (cubic_deriv (-(π / 3)) 0 (π * ε ^ 2) x).congr_deriv (by ring))
      (by fun_prop) (fun x hx => mul_nonneg pi_pos.le (by nlinarith [hx.1, hx.2, mul_pos hc0 hε]))
    rw [show π * (2 / 3 * ε ^ 3 - (ε ^ 2 * (c * ε) - (c * ε) ^ 3 / 3)) =
      (fun y : ℝ => -(π / 3) * y ^ 3 + 0 * y ^ 2 + π * ε ^ 2 * y) ε -
      (fun y : ℝ => -(π / 3) * y ^ 3 + 0 * y ^ 2 + π * ε ^ 2 * y) (c * ε) by ring]
    exact h
  have hn1 : 0 ≤ π * k / 3 * (c * ε) ^ 3 := by positivity
  have hn2 : 0 ≤ π * (2 / 3 * ε ^ 3 - (ε ^ 2 * (c * ε) - (c * ε) ^ 3 / 3)) := by
    apply mul_nonneg pi_pos.le
    have : 2 / 3 * ε ^ 3 - (ε ^ 2 * (c * ε) - (c * ε) ^ 3 / 3) =
        ε ^ 3 * ((1 - c) ^ 2 * (2 + c) / 3) := by ring
    rw [this]; positivity
  rw [i1, i2, ← ENNReal.ofReal_add hn1 hn2]
  congr 1
  have : π * k / 3 * (c * ε) ^ 3 = π / 3 * (k * c ^ 2) * c * ε ^ 3 := by ring
  rw [this, hkc]
  ring

/-- A solid of revolution about the axis `a`, in coordinates. -/
theorem vol_axis {a : Space} (ha : a ≠ 0) {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) :
    volume {y : Space | (inner ℝ y a, ‖y‖) ∈ Q} =
      volume {z : Space | (‖a‖ * z 2, ‖z‖) ∈ Q} := by
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (v := 0) (w := a) ha
  obtain ⟨L, hL⟩ := frame_iso hA
  have haa : a = ‖a‖ • a3 := by rw [← dist_zero_right, hd, sub_zero]
  have hcont : Continuous fun z : Space => (‖a‖ * inner ℝ z e2, ‖z‖) := by fun_prop
  have hB0 : {z : Space | (‖a‖ * z 2, ‖z‖) ∈ Q} =
      (fun z : Space => (‖a‖ * inner ℝ z e2, ‖z‖)) ⁻¹' Q := by
    ext z
    show (‖a‖ * z 2, ‖z‖) ∈ Q ↔ (‖a‖ * inner ℝ z e2, ‖z‖) ∈ Q
    rw [inner_e2]
  have hm : MeasurableSet {z : Space | (‖a‖ * z 2, ‖z‖) ∈ Q} := by
    rw [hB0]; exact hcont.measurable hQ
  have hB : {y : Space | (inner ℝ y a, ‖y‖) ∈ Q} = L ⁻¹' {z : Space | (‖a‖ * z 2, ‖z‖) ∈ Q} := by
    ext y
    show (inner ℝ y a, ‖y‖) ∈ Q ↔ (‖a‖ * (L y) 2, ‖L y‖) ∈ Q
    rw [(hL y).2.2, LinearIsometryEquiv.norm_map]
    conv_lhs => rw [haa]
    rw [real_inner_smul_right]
  rw [hB, L.measurePreserving.measure_preimage hm.nullMeasurableSet]

end Kepler.Sample
