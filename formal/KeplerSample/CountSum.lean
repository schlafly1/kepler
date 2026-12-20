/-
The first half of the main statement, stage 6: counting spheres, first part
(`packing/counting_spheres.hl`: `DLWCHEM`, `XULJEPR`).

`dlwchem_of : CellBound → DLWCHEM_concl` and `xuljepr_of : CellBound → XULJEPR_concl`, where
`CellBound` is the geometric statement proved in `CellProof.lean` (`cellBound`): for points `v` with
disjoint caps of angular radius `θ v` on the unit sphere, such that every direction has a
positive inner product with some point, there are numbers `k v ≥ 3` with sum at most `6 n - 12`
such that the areas `regArea (cos (θ v)) (k v)` of the regular spherical polygons with `k v`
sides around the caps have sum at most `4 π`.  In Flyspeck this is `EXISTS_M_POLYHEDRON`,
`GOTCJAH`, `polyhedron_edge_sum` and `POLYHEDRON_FACET_SUM_4Pi`.

Proved here:

* `biefjhu`, `ukbrpfe` (`BIEFJHU_explicit`, `UKBRPFE_explicit`), from the nonlinear
  inequalities `pack_ineq_def_a`;
* `angle_bound` (`YSSKQOY_VECTOR`, Flyspeck's `YSSKQOY`): for `v, w` in the annulus at
  distance at least `2`, `θ v + θ w ≤ angle v w`, where `θ v = arccos (‖v‖ / 4) - π / 6`.  The
  proof is not the one of Flyspeck: with `α = arccos (‖v‖ / 4)` and `β = arccos (‖w‖ / 4)`, the
  square of the distance at the angle `α + β - π / 3` is
  `4 + 16 sin ψ (sin ψ - cos (α - β))` with `ψ = α + β - π / 6`, and
  `sin ψ = cos (2 π / 3 - α - β) ≤ cos (α - β)` as `α, β ≤ π / 3`;
* `angle_bound797` (`YSSKQOY_VECTOR2`), from the inequality `8055810915`;
* `exists_saturated_annulus` (`weak_saturation`, `SATURATE_BALL_ANNULUS`);
* `dlwchem_fin`, `xuljepr_fin` (`DLWCHEM_VECTOR_sum`, `XULJEPR_VECTOR_sum`).
-/
import KeplerSample.Fnjlbxs
import KeplerSample.LpFanY

namespace Kepler.Sample
open Metric Set Real

/-- `regular_spherical_polygon_area t k`. -/
noncomputable def regArea (t k : ℝ) : ℝ := 2 * π - 2 * k * arcsin (t * sin (π / k))

/-- The estimate on the cells of the points of a saturated packing.  Proved in `CellProof.lean`
(`cellBound`). -/
def CellBound : Prop :=
  ∀ (F : Finset Space) (θ : Space → ℝ), (∀ v ∈ F, v ≠ 0) →
    (∀ v ∈ F, 0 < θ v ∧ θ v < π / 2) →
    (∀ v ∈ F, ∀ w ∈ F, v ≠ w → θ v + θ w ≤ InnerProductGeometry.angle v w) →
    (∀ x : Space, x ≠ 0 → ∃ v ∈ F, 0 < inner ℝ v x) →
    ∃ k : Space → ℕ, (∀ v ∈ F, 3 ≤ k v) ∧ ∑ v ∈ F, (k v : ℝ) ≤ 6 * F.card - 12 ∧
      ∑ v ∈ F, max 0 (regArea (cos (θ v)) (k v)) ≤ 4 * π

/-! ### The nonlinear inequalities -/

theorem hsqrt_of_nonneg {x : ℝ} (h : 0 ≤ x) : Flyspeck.hsqrt x = √x := by
  unfold Flyspeck.hsqrt
  rw [if_pos h]

theorem hsqrt_sq {b : ℝ} (hb : 0 ≤ b) : Flyspeck.hsqrt (b ^ 2) = b := by
  rw [hsqrt_of_nonneg (sq_nonneg b), Real.sqrt_sq hb]

/-- `BIEFJHU_explicit`. -/
theorem biefjhu (K : Flyspeck.P_pack_ineq_def_a) {h : ℝ} {k : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 63 / 50)
    (hk : 3 ≤ k) :
    591 / 1000 - 331 / 10000 * (k : ℝ) + 253 / 500 * Flyspeck.lfun h ≤
      max 0 (regArea (h * Flyspeck.sqrt3 / 4 + Flyspeck.hsqrt (1 - (h / 2) ^ 2) / 2) k) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hk34 : (34 : ℝ) ≤ k
  · have r := K.i1965189142_34
    unfold Flyspeck.r_1965189142_34 at r
    have r' := r h 1 1 1 1 1
    simp only [Flyspeck.ineq, Flyspeck.lfun_y1] at r'
    have := r' ⟨h1, h2⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩
    exact le_max_of_le_left (by linarith)
  · have r := K.i1965189142_a
    unfold Flyspeck.r_1965189142_a at r
    have r' := r h k 1 1 1 1
    simp only [Flyspeck.ineq, Flyspeck.lfun_y1, Flyspeck.asnFnhk] at r'
    have := r' ⟨h1, h2⟩ ⟨hk3, by linarith⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩
    refine le_max_of_le_right ?_
    unfold regArea
    rw [mul_assoc 2 (k : ℝ)]
    exact this.le

/-- `UKBRPFE_explicit`. -/
theorem ukbrpfe (K : Flyspeck.P_pack_ineq_def_a) {k : ℕ} (hk : 3 ≤ k) :
    591 / 1000 - 331 / 10000 * (k : ℝ) + 253 / 500 * Flyspeck.lfun 1 + 1 ≤
      max 0 (regArea (cos (797 / 1000)) k) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hk64 : (64 : ℝ) ≤ k
  · have r := K.i6096597438_a
    unfold Flyspeck.r_6096597438_a at r
    have r' := r 1
    simp only [Flyspeck.ineq] at r'
    have := r' ⟨le_rfl, le_rfl⟩
    exact le_max_of_le_left (by linarith)
  · have r := K.i6096597438_b
    unfold Flyspeck.r_6096597438_b at r
    have r' := r k 1 1 1 1 1
    simp only [Flyspeck.ineq, Flyspeck.asn797k] at r'
    have := r' ⟨hk3, by linarith⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    refine le_max_of_le_right ?_
    unfold regArea
    rw [mul_assoc 2 (k : ℝ)]
    exact this.le

/-! ### `lmfun` -/

theorem lmfun_eq_lfun {h : ℝ} (hh : h ≤ h0) : lmfun h = Flyspeck.lfun h := by
  unfold lmfun Flyspeck.lfun
  rw [if_pos hh]
  unfold h0 Flyspeck.h0
  norm_num

theorem lmfun_nonneg (h : ℝ) : 0 ≤ lmfun h := by
  rw [lmfun_eq_max]
  exact le_max_right _ _

/-- `LMFUN_LE_1`. -/
theorem lmfun_le_one {h : ℝ} (h1 : 1 ≤ h) : lmfun h ≤ 1 := by
  unfold lmfun
  split_ifs with hh
  · unfold h0 at hh ⊢
    rw [div_le_one (by norm_num)]
    linarith
  · exact zero_le_one

theorem scriptL_coe (F : Finset Space) : scriptL (F : Set Space) = ∑ v ∈ F, lmfun (‖v‖ / 2) := by
  unfold scriptL
  exact finsum_mem_coe_finset _ _

/-- `LMFUN_INEQ_CENTER_IMP_13`. -/
theorem scriptL_le_card {F : Finset Space} (hF : (F : Set Space) ⊆ ballAnnulus) :
    scriptL (F : Set Space) ≤ F.card := by
  rw [scriptL_coe]
  have : ∑ v ∈ F, lmfun (‖v‖ / 2) ≤ ∑ _v ∈ F, (1 : ℝ) := by
    refine Finset.sum_le_sum fun v hv => lmfun_le_one ?_
    have := (mem_ballAnnulus.1 (hF hv)).1
    linarith
  simpa using this

theorem scriptL_mono {F G : Finset Space} (h : F ⊆ G) :
    scriptL (F : Set Space) ≤ scriptL (G : Set Space) := by
  rw [scriptL_coe, scriptL_coe]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ => lmfun_nonneg _

/-! ### The angles `θ` -/

/-- The angular radius of the cap of a point. -/
noncomputable def thetaA (v : Space) : ℝ := arccos (‖v‖ / 4) - π / 6

theorem arccos_bounds {a : ℝ} (h1 : 2 ≤ a) (h2 : a ≤ 2.52) :
    π / 4 ≤ arccos (a / 4) ∧ arccos (a / 4) ≤ π / 3 := by
  have e4 : arccos (√2 / 2) = π / 4 := by
    rw [← cos_pi_div_four]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have e3 : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have hs : (1.26 : ℝ) ≤ √2 := by
    have h := Real.sqrt_le_sqrt (show (1.26 : ℝ) ^ 2 ≤ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  constructor
  · rw [← e4]
    exact arccos_le_arccos (by linarith)
  · rw [← e3]
    exact arccos_le_arccos (by linarith)

/-- `THETA_BOUNDS`. -/
theorem thetaA_bounds {v : Space} (hv : v ∈ ballAnnulus) : 0 < thetaA v ∧ thetaA v < π / 2 := by
  obtain ⟨h1, h2⟩ := mem_ballAnnulus.1 hv
  obtain ⟨b1, b2⟩ := arccos_bounds h1 h2
  unfold thetaA
  constructor <;> linarith [pi_pos]

theorem cos_thetaA {v : Space} (hv : v ∈ ballAnnulus) :
    cos (thetaA v) = ‖v‖ / 2 * Flyspeck.sqrt3 / 4 +
      Flyspeck.hsqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
  obtain ⟨h1, h2⟩ := mem_ballAnnulus.1 hv
  have e : (1 : ℝ) - (‖v‖ / 2 / 2) ^ 2 = 1 - (‖v‖ / 4) ^ 2 := by ring
  have hn : (0 : ℝ) ≤ 1 - (‖v‖ / 4) ^ 2 := by nlinarith
  unfold thetaA Flyspeck.sqrt3
  rw [cos_sub, cos_arccos (by linarith) (by linarith), sin_arccos, cos_pi_div_six,
    sin_pi_div_six, e, hsqrt_of_nonneg hn, hsqrt_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem theta_alg (cS sS cD r : ℝ) (hS : sS ^ 2 + cS ^ 2 = 1) (h3 : r ^ 2 = 3) :
    16 * (1 + cS * cD) - 16 * (cS + cD) * (cS * (1 / 2) + sS * (r / 2)) - 4 =
      16 * (sS * (r / 2) - cS * (1 / 2)) * ((sS * (r / 2) - cS * (1 / 2)) - cD) := by
  linear_combination (-12 : ℝ) * hS + (-4 * sS ^ 2) * h3

/-- The inequality of `YSSKQOY` in terms of the angles. -/
theorem theta_trig {α β : ℝ} (hα1 : π / 4 ≤ α) (hα2 : α ≤ π / 3) (hβ1 : π / 4 ≤ β)
    (hβ2 : β ≤ π / 3) :
    16 * cos α ^ 2 + 16 * cos β ^ 2 - 4 ≤ 32 * cos α * cos β * cos (α + β - π / 3) := by
  have hpi := pi_pos
  have i1 : cos α ^ 2 + cos β ^ 2 = 1 + cos (α + β) * cos (α - β) := by
    rw [cos_add, cos_sub]
    linear_combination (sin β) ^ 2 * sin_sq_add_cos_sq α +
      (1 - (cos α) ^ 2) * sin_sq_add_cos_sq β
  have i2 : 2 * cos α * cos β = cos (α + β) + cos (α - β) := by
    rw [cos_add, cos_sub]
    ring
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key := theta_alg (cos (α + β)) (sin (α + β)) (cos (α - β)) √3
    (sin_sq_add_cos_sq (α + β)) h3
  have eC : cos (α + β - π / 3) = cos (α + β) * (1 / 2) + sin (α + β) * (√3 / 2) := by
    rw [cos_sub, cos_pi_div_three, sin_pi_div_three]
  have eP : sin (α + β - π / 6) = sin (α + β) * (√3 / 2) - cos (α + β) * (1 / 2) := by
    rw [sin_sub, cos_pi_div_six, sin_pi_div_six]
  rw [← eP] at key
  have hP0 : 0 ≤ sin (α + β - π / 6) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hP1 : sin (α + β - π / 6) ≤ cos (α - β) := by
    have e1 : sin (α + β - π / 6) = cos (2 * π / 3 - (α + β)) := by
      rw [← cos_pi_div_two_sub]
      congr 1
      ring
    rw [e1, ← cos_abs (α - β)]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> linarith
  have hle : 16 * sin (α + β - π / 6) * (sin (α + β - π / 6) - cos (α - β)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rw [← key] at hle
  rw [eC]
  have e : 32 * cos α * cos β * (cos (α + β) * (1 / 2) + sin (α + β) * (√3 / 2)) =
      16 * (cos (α + β) + cos (α - β)) * (cos (α + β) * (1 / 2) + sin (α + β) * (√3 / 2)) := by
    rw [← i2]
    ring
  linarith

/-- `YSSKQOY_VECTOR`. -/
theorem angle_bound {v w : Space} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd : 2 ≤ dist v w) : thetaA v + thetaA w ≤ InnerProductGeometry.angle v w := by
  obtain ⟨a1, a2⟩ := mem_ballAnnulus.1 hv
  obtain ⟨b1, b2⟩ := mem_ballAnnulus.1 hw
  obtain ⟨hα1, hα2⟩ := arccos_bounds a1 a2
  obtain ⟨hβ1, hβ2⟩ := arccos_bounds b1 b2
  have hpi := pi_pos
  have cα : cos (arccos (‖v‖ / 4)) = ‖v‖ / 4 := cos_arccos (by linarith) (by linarith)
  have cβ : cos (arccos (‖w‖ / 4)) = ‖w‖ / 4 := cos_arccos (by linarith) (by linarith)
  have ht := theta_trig hα1 hα2 hβ1 hβ2
  rw [cα, cβ] at ht
  have e : thetaA v + thetaA w = arccos (‖v‖ / 4) + arccos (‖w‖ / 4) - π / 3 := by
    unfold thetaA
    ring
  rw [e]
  unfold InnerProductGeometry.angle
  rw [← arccos_cos (x := arccos (‖v‖ / 4) + arccos (‖w‖ / 4) - π / 3) (by linarith)
    (by linarith)]
  apply arccos_le_arccos
  have hs := norm_sub_sq_real v w
  rw [← dist_eq_norm] at hs
  have hd2 : (4 : ℝ) ≤ dist v w ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `ACS_ARCLENGTH`, for the function `arclength` of the nonlinear inequalities. -/
theorem arclength_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ Flyspeck.ups_x (a * a) (b * b) (c * c)) :
    Flyspeck.arclength a b c = arccos ((a * a + b * b - c * c) / (2 * a * b)) := by
  have e1 : Flyspeck.ups_x (a * a) (b * b) (c * c) =
      4 * (a * a) * (b * b) - (a * a + b * b - c * c) * (a * a + b * b - c * c) := by
    unfold Flyspeck.ups_x
    ring
  have e2 : c * c - a * a - b * b = -(a * a + b * b - c * c) := by ring
  have hA : (0 : ℝ) < 4 * (a * a) * (b * b) := by positivity
  have hs : √(4 * (a * a) * (b * b)) = 2 * a * b := by
    rw [show 4 * (a * a) * (b * b) = (2 * a * b) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h := atn2_acs (A := 4 * (a * a) * (b * b)) (b := a * a + b * b - c * c) hA
    (by rw [e1] at hu; linarith)
  unfold Flyspeck.arclength
  rw [hsqrt_of_nonneg hu, e1, e2, h, hs]

/-- `YSSKQOY_VECTOR2`. -/
theorem angle_bound797 (K : Flyspeck.P_pack_ineq_def_a) {v0 w : Space} (h0n : ‖v0‖ = 2)
    (hw : w ∈ ballAnnulus) (hd : 2.52 ≤ dist w v0) :
    797 / 1000 + thetaA w ≤ InnerProductGeometry.angle v0 w := by
  obtain ⟨b1, b2⟩ := mem_ballAnnulus.1 hw
  have hc : 2 * Flyspeck.h0 = 63 / 25 := by
    unfold Flyspeck.h0
    norm_num
  have r := K.i8055810915
  unfold Flyspeck.r_8055810915 at r
  have r' := r (‖w‖ ^ 2) 4 ((2 * Flyspeck.h0) ^ 2) 1 1 1
  simp only [Flyspeck.ineq, Flyspeck.acs_sqrt_x1_d4, Flyspeck.arclength_x_123] at r'
  have r2 := r' ⟨by nlinarith, by nlinarith⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  rw [hsqrt_sq (norm_nonneg w), show (4 : ℝ) = 2 ^ 2 by norm_num,
    hsqrt_sq (by norm_num : (0 : ℝ) ≤ 2), hc, hsqrt_sq (by norm_num : (0 : ℝ) ≤ 63 / 25)] at r2
  have hs1 : 4 ≤ ‖w‖ * ‖w‖ := by nlinarith
  have hs2 : ‖w‖ * ‖w‖ ≤ 6.3504 := by nlinarith
  have hu : 0 ≤ Flyspeck.ups_x (‖w‖ * ‖w‖) (2 * 2) (63 / 25 * (63 / 25)) := by
    unfold Flyspeck.ups_x
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]
  rw [arclength_eq (by linarith) (by norm_num) hu] at r2
  have hle : arccos ((‖w‖ * ‖w‖ + 2 * 2 - 63 / 25 * (63 / 25)) / (2 * ‖w‖ * 2)) ≤
      InnerProductGeometry.angle v0 w := by
    unfold InnerProductGeometry.angle
    apply arccos_le_arccos
    have hs := norm_sub_sq_real w v0
    rw [← dist_eq_norm, h0n] at hs
    have hd2 : (2.52 : ℝ) ^ 2 ≤ dist w v0 ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
    have hcm := real_inner_comm v0 w
    rw [h0n, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold thetaA
  linarith

/-! ### Saturation -/

/-- `weak_saturation`, `SATURATE_BALL_ANNULUS`. -/
theorem exists_saturated_annulus {W S : Set Space} {r : ℝ} (hP : Packing W)
    (hW : W ⊆ ballAnnulus) (hS : S ⊆ W) (hr : 2 ≤ r)
    (hSW : ∀ s ∈ S, ∀ w ∈ W, w ≠ s → r ≤ dist w s) :
    ∃ V, W ⊆ V ∧ Packing V ∧ V ⊆ ballAnnulus ∧ (∀ s ∈ S, ∀ w ∈ V, w ≠ s → r ≤ dist w s) ∧
      ∀ p ∈ ballAnnulus, ∃ v ∈ V, dist v p < r := by
  let C : Set (Set Space) := {V | W ⊆ V ∧ Packing V ∧ V ⊆ ballAnnulus ∧
    ∀ s ∈ S, ∀ w ∈ V, w ≠ s → r ≤ dist w s}
  have hWC : W ∈ C := ⟨Subset.rfl, hP, hW, hSW⟩
  have hne : (Set.ncard '' C).Nonempty := ⟨_, mem_image_of_mem _ hWC⟩
  have hbd : BddAbove (Set.ncard '' C) := by
    refine ⟨43, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    exact ncard_packing_annulus hV.2.1 hV.2.2.1
  obtain ⟨V, hVC, hVn⟩ := Nat.sSup_mem hne hbd
  have hmax : ∀ V' ∈ C, V'.ncard ≤ V.ncard := fun V' hV' => by
    rw [hVn]
    exact le_csSup hbd (mem_image_of_mem _ hV')
  obtain ⟨hWV, hPV, hVA, hSV⟩ := hVC
  refine ⟨V, hWV, hPV, hVA, hSV, fun p hp => ?_⟩
  by_contra hcon
  have hfar : ∀ v ∈ V, r ≤ dist v p := fun v hv => by
    by_contra h
    exact hcon ⟨v, hv, not_le.1 h⟩
  have hpV : p ∉ V := fun h => by
    have := hfar p h
    rw [dist_self] at this
    linarith
  have hfin : V.Finite := finite_packing_annulus hPV hVA
  have hins : insert p V ∈ C := by
    refine ⟨hWV.trans (subset_insert _ _), ?_, ?_, ?_⟩
    · rintro x (rfl | hx) y (rfl | hy) hxy
      · exact absurd rfl hxy
      · rw [dist_comm]
        linarith [hfar y hy]
      · linarith [hfar x hx]
      · exact hPV x hx y hy hxy
    · rintro x (rfl | hx)
      · exact hp
      · exact hVA hx
    · rintro s hs x (rfl | hx) hxs
      · rw [dist_comm]
        exact hfar s (hWV (hS hs))
      · exact hSV s hs x hx hxs
  have := hmax _ hins
  rw [Set.ncard_insert_of_notMem hpV hfin] at this
  omega

/-- In a saturated packing every direction has a positive inner product with some point. -/
theorem saturated_dir {V : Set Space} {r : ℝ} (hV : V ⊆ ballAnnulus) (hr : r ≤ 2.52)
    (hsat : ∀ p ∈ ballAnnulus, ∃ v ∈ V, dist v p < r) {x : Space} (hx : x ≠ 0) :
    ∃ v ∈ V, 0 < inner ℝ v x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpn : ‖(2 / ‖x‖) • x‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hxn),
      div_mul_cancel₀ _ hxn.ne']
  obtain ⟨v, hv, hd⟩ := hsat ((2 / ‖x‖) • x) (by
    rw [mem_ballAnnulus, hpn]
    constructor <;> norm_num)
  refine ⟨v, hv, ?_⟩
  have hs := norm_sub_sq_real v ((2 / ‖x‖) • x)
  rw [← dist_eq_norm, hpn, real_inner_smul_right] at hs
  have hv2 := (mem_ballAnnulus.1 (hV hv)).1
  have hd2 : dist v ((2 / ‖x‖) • x) ^ 2 < 2.52 ^ 2 :=
    pow_lt_pow_left₀ (hd.trans_le hr) dist_nonneg (by norm_num)
  have hpos : 0 < 2 / ‖x‖ * inner ℝ v x := by nlinarith
  exact (mul_pos_iff_of_pos_left (div_pos two_pos hxn)).1 hpos

/-! ### The two theorems for a saturated packing -/

/-- `DLWCHEM_VECTOR_sum`. -/
theorem dlwchem_fin (K : Flyspeck.P_pack_ineq_def_a) (hcell : CellBound) (F : Finset Space)
    (hP : Packing (F : Set Space)) (hF : (F : Set Space) ⊆ ballAnnulus)
    (hsat : ∀ x : Space, x ≠ 0 → ∃ v ∈ F, 0 < inner ℝ v x)
    (hL : 12 < scriptL (F : Set Space)) : F.card ≤ 15 := by
  have hne0 : ∀ v ∈ F, v ≠ 0 := by
    rintro v hv rfl
    have := (mem_ballAnnulus.1 (hF hv)).1
    rw [norm_zero] at this
    linarith
  obtain ⟨k, hk3, hks, hA⟩ := hcell F thetaA hne0 (fun v hv => thetaA_bounds (hF hv))
    (fun v hv w hw hvw => angle_bound (hF hv) (hF hw) (hP v hv w hw hvw)) hsat
  have hpt : ∀ v ∈ F, 591 / 1000 - 331 / 10000 * (k v : ℝ) + 253 / 500 * lmfun (‖v‖ / 2) ≤
      max 0 (regArea (cos (thetaA v)) (k v)) := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_ballAnnulus.1 (hF hv)
    rw [cos_thetaA (hF hv), lmfun_eq_lfun (by unfold h0; linarith)]
    exact biefjhu K (by linarith) (by linarith) (hk3 v hv)
  have hsum := (Finset.sum_le_sum hpt).trans hA
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← scriptL_coe] at hsum
  have hpi := pi_lt_d4
  by_contra hcon
  have h16 : (16 : ℝ) ≤ F.card := by exact_mod_cast not_le.1 hcon
  linarith

/-- `XULJEPR_VECTOR_sum`. -/
theorem xuljepr_fin (K : Flyspeck.P_pack_ineq_def_a) (hcell : CellBound) (F : Finset Space)
    (hP : Packing (F : Set Space)) (hF : (F : Set Space) ⊆ ballAnnulus)
    (hsat : ∀ x : Space, x ≠ 0 → ∃ v ∈ F, 0 < inner ℝ v x) {v0 : Space} (hv0 : v0 ∈ F)
    (h0n : ‖v0‖ = 2) (hfar : ∀ u ∈ F, u ≠ v0 → 2.52 ≤ dist u v0) :
    scriptL (F : Set Space) ≤ 12 := by
  classical
  have hne0 : ∀ v ∈ F, v ≠ 0 := by
    rintro v hv rfl
    have := (mem_ballAnnulus.1 (hF hv)).1
    rw [norm_zero] at this
    linarith
  have hpi3 := pi_gt_three
  obtain ⟨k, hk3, hks, hA⟩ := hcell F (fun v => if v = v0 then 797 / 1000 else thetaA v) hne0
    (fun v hv => by
      by_cases h : v = v0
      · simp only [h, ↓reduceIte]
        constructor <;> linarith
      · simp only [h, ↓reduceIte]
        exact thetaA_bounds (hF hv))
    (fun v hv w hw hvw => by
      by_cases h : v = v0 <;> by_cases h' : w = v0
      · exact absurd (h.trans h'.symm) hvw
      · simp only [h, h', ↓reduceIte]
        exact angle_bound797 K h0n (hF hw) (hfar w hw h')
      · simp only [h, h', ↓reduceIte]
        rw [InnerProductGeometry.angle_comm, add_comm]
        exact angle_bound797 K h0n (hF hv) (hfar v hv h)
      · simp only [h, h', ↓reduceIte]
        exact angle_bound (hF hv) (hF hw) (hP v hv w hw hvw)) hsat
  have hpt : ∀ v ∈ F, 591 / 1000 - 331 / 10000 * (k v : ℝ) + 253 / 500 * lmfun (‖v‖ / 2) +
      (if v = v0 then 1 else 0) ≤
      max 0 (regArea (cos (if v = v0 then 797 / 1000 else thetaA v)) (k v)) := by
    intro v hv
    by_cases h : v = v0
    · simp only [h, ↓reduceIte]
      rw [h0n, lmfun_eq_lfun (by unfold h0; norm_num)]
      have := ukbrpfe K (hk3 v0 hv0)
      norm_num at this ⊢
      exact this
    · simp only [h, ↓reduceIte, add_zero]
      obtain ⟨h1, h2⟩ := mem_ballAnnulus.1 (hF hv)
      rw [cos_thetaA (hF hv), lmfun_eq_lfun (by unfold h0; linarith)]
      exact biefjhu K (by linarith) (by linarith) (hk3 v hv)
  have hsum := (Finset.sum_le_sum hpt).trans hA
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← scriptL_coe,
    Finset.sum_ite_eq' F v0, if_pos hv0] at hsum
  have hpi := pi_lt_d4
  by_contra hcon
  have hL : 12 < scriptL (F : Set Space) := not_le.1 hcon
  have hc := scriptL_le_card hF
  have h13 : (13 : ℝ) ≤ F.card := by
    have : (12 : ℝ) < F.card := hL.trans_le hc
    have : 12 < F.card := by exact_mod_cast this
    exact_mod_cast this
  linarith

/-! ### `DLWCHEM` and `XULJEPR` -/

/-- `Counting_spheres.DLWCHEM`, from the estimate on the cells. -/
theorem dlwchem_of (hcell : CellBound) : DLWCHEM_concl := by
  intro W hP K hW hL
  obtain ⟨V, hWV, hPV, hVA, -, hsat⟩ := exists_saturated_annulus (S := ∅) (r := 2) hP hW
    (empty_subset _) le_rfl (fun s hs => absurd hs (notMem_empty s))
  have hfin : V.Finite := finite_packing_annulus hPV hVA
  have hfinW : W.Finite := hfin.subset hWV
  have eV : ((hfin.toFinset : Finset Space) : Set Space) = V := hfin.coe_toFinset
  have eW : ((hfinW.toFinset : Finset Space) : Set Space) = W := hfinW.coe_toFinset
  have hLV : 12 < scriptL ((hfin.toFinset : Finset Space) : Set Space) := by
    refine lt_of_lt_of_le ?_ (scriptL_mono (F := hfinW.toFinset) (G := hfin.toFinset)
      (Finite.toFinset_subset_toFinset.2 hWV))
    rw [eW]
    exact hL
  have h15 := dlwchem_fin K hcell hfin.toFinset (by rw [eV]; exact hPV) (by rw [eV]; exact hVA)
    (fun x hx => by
      obtain ⟨v, hv, h⟩ := saturated_dir hVA (by norm_num) hsat hx
      exact ⟨v, hfin.mem_toFinset.2 hv, h⟩) hLV
  have hcW : scriptL ((hfinW.toFinset : Finset Space) : Set Space) ≤ hfinW.toFinset.card :=
    scriptL_le_card (by rw [eW]; exact hW)
  rw [eW] at hcW
  have h13 : 12 < hfinW.toFinset.card := by exact_mod_cast hL.trans_le hcW
  rw [← Set.ncard_eq_toFinset_card W hfinW] at h13
  have hle : W.ncard ≤ V.ncard := Set.ncard_le_ncard hWV hfin
  rw [Set.ncard_eq_toFinset_card V hfin] at hle
  omega

/-- `Counting_spheres.XULJEPR`, from the estimate on the cells. -/
theorem xuljepr_of (hcell : CellBound) : XULJEPR_concl := by
  rintro W hP hW K ⟨v0, hv0, h0n, hfar0⟩
  rw [h0_eq] at hfar0
  obtain ⟨V, hWV, hPV, hVA, hSV, hsat⟩ := exists_saturated_annulus (S := {v0}) (r := 2.52) hP hW
    (singleton_subset_iff.2 hv0) (by norm_num) (by
      rintro s rfl w hw hws
      exact hfar0 w hw hws)
  have hfin : V.Finite := finite_packing_annulus hPV hVA
  have hfinW : W.Finite := hfin.subset hWV
  have eV : ((hfin.toFinset : Finset Space) : Set Space) = V := hfin.coe_toFinset
  have eW : ((hfinW.toFinset : Finset Space) : Set Space) = W := hfinW.coe_toFinset
  have h12 := xuljepr_fin K hcell hfin.toFinset (by rw [eV]; exact hPV) (by rw [eV]; exact hVA)
    (fun x hx => by
      obtain ⟨v, hv, h⟩ := saturated_dir hVA le_rfl hsat hx
      exact ⟨v, hfin.mem_toFinset.2 hv, h⟩)
    (hfin.mem_toFinset.2 (hWV hv0)) h0n
    (fun u hu hne => hSV v0 rfl u (hfin.mem_toFinset.1 hu) hne)
  have hm := scriptL_mono (F := hfinW.toFinset) (G := hfin.toFinset)
    (Finite.toFinset_subset_toFinset.2 hWV)
  rw [eW] at hm
  exact hm.trans h12

/-- `FCDJDOT`, from the estimate on the cells: with the nonlinear inequalities
`pack_ineq_def_a`, a packing in the annulus with `scriptL` more than `12` gives a contravening
packing. -/
theorem fcdjdot_of_cellBound (hcell : CellBound) : FCDJDOT_concl :=
  FCDJDOT_of_parts scriptLMax fnjlbxs notSurroundedECTC isolatedNodeNormECTC (dlwchem_of hcell)
    (xuljepr_of hcell)

end Kepler.Sample
