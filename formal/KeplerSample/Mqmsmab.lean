/-
Sample port, towards Flyspeck's `MQMSMAB` (`tame/ssreflect/MQMSMAB-compiled.hl`): the hypermap
of the standard fan of a contravening packing is a tame planar hypermap.

* the definitions of `tame/tame_defs.hl` that complete `tame_planar_hypermap`: `type_of_node`,
  the tables `b_tame`, `d_tame`, `a_tame`, `tgt`, `admissible_weight`, `total_weight`, `tame_9a`,
  `tame_11b`, `tame_12o`, `tame_13a`;
* `lpMainEstimate`: the statement `lp_main_estimate` (`JEJTVGB_concl` of `local/appendix.hl`),
  with `rho_fun`, `tau_fun`, `tau3`;
* `MQMSMAB_concl`: the statement of `MQMSMAB`, with its two hypotheses `kcblrqc_ineq_def`
  (from `KeplerIneq/Records.lean`) and `lp_main_estimate`.  It is not proved here;
* `tau0_lt_tgt`: `4 π - 20 sol0 < tgt` (from `Flyspeck_constants.bounds`), proved from a
  polynomial lower bound of the cosine;
* `total_weight_lt`: the total weight of `tauVEF` is less than `tgt`, half of `tame_13a`;
* `tame_of_gaps`: `MQMSMAB` from what is proved in later files: `tame_9a`, `tame_11b`, `tame_12o`, and
  that `tauVEF` is an admissible weight.
-/
import KeplerIneq.Records
import KeplerSample.Hrxefdm
import KeplerSample.Trig

namespace Kepler.Sample
open Set Function Real

/-! ### Definitions (`tame/tame_defs.hl`) -/

/-- `tgt = 1.541`. -/
noncomputable def tgt : ℝ := 1.541

/-- `b_tame p q`. -/
noncomputable def bTame (p q : ℕ) : ℝ :=
  if (p, q) = (0, 3) then 0.618
  else if (p, q) = (0, 4) then 0.97
  else if (p, q) = (1, 2) then 0.656
  else if (p, q) = (1, 3) then 0.618
  else if (p, q) = (2, 1) then 0.797
  else if (p, q) = (2, 2) then 0.412
  else if (p, q) = (2, 3) then 1.2851
  else if (p, q) = (3, 1) then 0.311
  else if (p, q) = (3, 2) then 0.817
  else if (p, q) = (4, 0) then 0.347
  else if (p, q) = (4, 1) then 0.366
  else if (p, q) = (5, 0) then 0.04
  else if (p, q) = (5, 1) then 1.136
  else if (p, q) = (6, 0) then 0.686
  else if (p, q) = (7, 0) then 1.450
  else tgt

/-- `d_tame n`. -/
noncomputable def dTame (n : ℕ) : ℝ :=
  if n = 3 then 0 else if n = 4 then 0.206 else if n = 5 then 0.4819 else if n = 6 then 0.712
  else tgt

/-- `a_tame = 0.63`. -/
noncomputable def aTame : ℝ := 0.63

namespace Hypermap
variable {α : Type*} (H : Hypermap α)

/-- `exceptional_face H x`. -/
def exceptionalFace (x : α) : Prop := (H.face x).ncard ≥ 5

/-- `set_of_triangles_meeting_node H x`. -/
def setOfTrianglesMeetingNode (x : α) : Set (Set α) :=
  {f | ∃ y, (y ∈ H.dart ∧ (H.face y).ncard = 3 ∧ y ∈ H.node x) ∧ f = H.face y}

/-- `set_of_quadrilaterals_meeting_node H x`. -/
def setOfQuadrilateralsMeetingNode (x : α) : Set (Set α) :=
  {f | ∃ y, (y ∈ H.dart ∧ (H.face y).ncard = 4 ∧ y ∈ H.node x) ∧ f = H.face y}

/-- `set_of_exceptional_meeting_node H x`. -/
def setOfExceptionalMeetingNode (x : α) : Set (Set α) :=
  {f | ∃ y, (y ∈ H.dart ∧ (H.face y).ncard ≥ 5 ∧ y ∈ H.node x) ∧ f = H.face y}

/-- `set_of_face_meeting_node H x`. -/
def setOfFaceMeetingNode (x : α) : Set (Set α) :=
  {f | ∃ y, (y ∈ H.dart ∧ y ∈ H.node x) ∧ f = H.face y}

/-- `type_of_node H x`. -/
noncomputable def typeOfNode (x : α) : ℕ × ℕ × ℕ :=
  ((H.setOfTrianglesMeetingNode x).ncard, (H.setOfQuadrilateralsMeetingNode x).ncard,
    (H.setOfExceptionalMeetingNode x).ncard)

/-- `node_type_exceptional_face H x`. -/
def nodeTypeExceptionalFace (x : α) : Prop :=
  H.exceptionalFace x ∧ (H.node x).ncard = 6 → H.typeOfNode x = (5, 0, 1)

/-- `node_exceptional_face H x`. -/
def nodeExceptionalFace (x : α) : Prop := H.exceptionalFace x → (H.node x).ncard ≤ 6

/-- `total_weight H w`. -/
noncomputable def totalWeight (w : Set α → ℝ) : ℝ := ∑ᶠ f ∈ H.faceSet, w f

/-- `adm_1 H w`. -/
def Adm1 (w : Set α → ℝ) : Prop := ∀ x ∈ H.dart, w (H.face x) ≥ dTame (H.face x).ncard

/-- `adm_2 H w`. -/
def Adm2 (w : Set α → ℝ) : Prop :=
  ∀ x, x ∈ H.dart ∧ (H.setOfExceptionalMeetingNode x).ncard = 0 →
    ∑ᶠ f ∈ H.setOfFaceMeetingNode x, w f ≥
      bTame (H.setOfTrianglesMeetingNode x).ncard (H.setOfQuadrilateralsMeetingNode x).ncard

/-- `adm_3 H w`. -/
def Adm3 (w : Set α → ℝ) : Prop :=
  ∀ x, x ∈ H.dart ∧ H.typeOfNode x = (5, 0, 1) →
    ∑ᶠ f ∈ H.setOfTrianglesMeetingNode x, w f ≥ aTame

/-- `admissible_weight H w`. -/
def AdmissibleWeight (w : Set α → ℝ) : Prop := H.Adm1 w ∧ H.Adm2 w ∧ H.Adm3 w

/-- `tame_9a H`. -/
def Tame9a : Prop := ∀ x ∈ H.dart, (H.face x).ncard ≥ 3 ∧ (H.face x).ncard ≤ 6

/-- `tame_11b H`. -/
def Tame11b : Prop := ∀ x ∈ H.dart, (H.node x).ncard ≤ 7

/-- `tame_12o H`. -/
def Tame12o : Prop := ∀ x, H.nodeTypeExceptionalFace x ∧ H.nodeExceptionalFace x

/-- `tame_13a H`. -/
def Tame13a : Prop := ∃ w : Set α → ℝ, H.AdmissibleWeight w ∧ H.totalWeight w < tgt

/-- `tame_planar_hypermap H`. -/
def TamePlanarHypermap : Prop :=
  H.Tame1 ∧ H.Tame2 ∧ H.Tame3 ∧ H.Tame4 ∧ H.Tame5a ∧ H.Tame8 ∧ H.Tame9a ∧ H.Tame10 ∧
    H.Tame11a ∧ H.Tame11b ∧ H.Tame12o ∧ H.Tame13a

end Hypermap

/-! ### The main estimate (`local/appendix.hl`) -/

/-- `rho_fun y`. -/
noncomputable def rhoFun (y : ℝ) : ℝ := 1 + (2 * h0 - 2)⁻¹ * π⁻¹ * sol0 * (y - 2)

/-- `tau_fun V E f`. -/
noncomputable def tauFun (_V : Set Space) (E : Set (Set Space)) (f : Set (Space × Space)) : ℝ :=
  ∑ᶠ e ∈ f, rhoFun ‖e.1‖ * azimInFan e E - (π + sol0) * ((f.ncard - 2 : ℕ) : ℝ)

/-- `tau3 v1 v2 v3`. -/
noncomputable def tau3 (v1 v2 v3 : Space) : ℝ :=
  Flyspeck.rho ‖v1‖ * dihV 0 v1 v2 v3 + Flyspeck.rho ‖v2‖ * dihV 0 v2 v3 v1 +
    Flyspeck.rho ‖v3‖ * dihV 0 v3 v1 v2 - (π + sol0)

/-- `JEJTVGB_std_concl`. -/
def JEJTVGB_std_concl : Prop :=
  ∀ (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)),
    convexLocalFan V E FF ∧ Packing V ∧ V ⊆ ballAnnulus ∧ 4 ≤ V.ncard ∧ V.ncard ≤ 6 ∧
      (∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E → 2 * h0 ≤ dist v w) ∧
      (∀ v w, ({v, w} : Set Space) ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    dTame V.ncard ≤ tauFun V E FF

/-- `JEJTVGB_std3_concl`. -/
def JEJTVGB_std3_concl : Prop :=
  ∀ v1 v2 v3 : Space,
    2 ≤ ‖v1‖ ∧ 2 ≤ ‖v2‖ ∧ 2 ≤ ‖v3‖ ∧ ‖v1‖ ≤ 2 * h0 ∧ ‖v2‖ ≤ 2 * h0 ∧ ‖v3‖ ≤ 2 * h0 ∧
      2 ≤ dist v1 v2 ∧ 2 ≤ dist v1 v3 ∧ 2 ≤ dist v2 v3 ∧ dist v1 v2 ≤ 2 * h0 ∧
      dist v1 v3 ≤ 2 * h0 ∧ dist v2 v3 ≤ 2 * h0 →
    0 ≤ tau3 v1 v2 v3

/-- `JEJTVGB_pent_diag_concl`. -/
def JEJTVGB_pent_diag_concl : Prop :=
  ∀ (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)),
    convexLocalFan V E FF ∧ Packing V ∧ V ⊆ ballAnnulus ∧ V.ncard = 5 ∧
      (∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E →
        Flyspeck.sqrt8 ≤ dist v w) ∧
      (∀ v w, ({v, w} : Set Space) ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    0.616 ≤ tauFun V E FF

/-- `JEJTVGB_pent_pro_concl`. -/
def JEJTVGB_pent_pro_concl : Prop :=
  ∀ (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)),
    convexLocalFan V E FF ∧ Packing V ∧ V ⊆ ballAnnulus ∧ V.ncard = 5 ∧
      (∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E → 2 * h0 ≤ dist v w) ∧
      (∃ v0 w0 : Space,
        (∀ v w, ({v, w} : Set Space) ∈ E ∧ ({v, w} : Set Space) ≠ {v0, w0} →
          2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
        ({v0, w0} : Set Space) ∈ E ∧ 2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Flyspeck.sqrt8) →
    0.616 ≤ tauFun V E FF

/-- `JEJTVGB_quad_pro_concl`. -/
def JEJTVGB_quad_pro_concl : Prop :=
  ∀ (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)),
    convexLocalFan V E FF ∧ Packing V ∧ V ⊆ ballAnnulus ∧ V.ncard = 4 ∧
      (∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E →
        Flyspeck.sqrt8 ≤ dist v w) ∧
      (∃ v0 w0 : Space,
        (∀ v w, ({v, w} : Set Space) ∈ E ∧ ({v, w} : Set Space) ≠ {v0, w0} →
          2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
        ({v0, w0} : Set Space) ∈ E ∧ 2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Flyspeck.sqrt8) →
    0.477 ≤ tauFun V E FF

/-- `JEJTVGB_quad_diag_concl`. -/
def JEJTVGB_quad_diag_concl : Prop :=
  ∀ (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)),
    convexLocalFan V E FF ∧ Packing V ∧ V ⊆ ballAnnulus ∧ V.ncard = 4 ∧
      (∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E → 3 ≤ dist v w) ∧
      (∀ v w, ({v, w} : Set Space) ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    0.467 ≤ tauFun V E FF

/-- `lp_main_estimate`, which is `JEJTVGB_concl`. -/
def lpMainEstimate : Prop :=
  JEJTVGB_std_concl ∧ JEJTVGB_std3_concl ∧ JEJTVGB_pent_diag_concl ∧ JEJTVGB_pent_pro_concl ∧
    JEJTVGB_quad_pro_concl ∧ JEJTVGB_quad_diag_concl

/-- The statement of `MQMSMAB`, with its two hypotheses.  Not proved here. -/
def MQMSMAB_concl : Prop :=
  Flyspeck.P_kcblrqc_ineq_def → lpMainEstimate →
    ∀ V : Set Space, contravening V → (hypermapOfFan V (ESTD V)).TamePlanarHypermap

/-! ### `4 π - 20 sol0 < tgt` -/

/-- A function that vanishes at `0` with a nonnegative derivative is nonnegative. -/
theorem nonneg_of_deriv {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (h0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx'
      rw [(hf x).deriv]
      rw [interior_Ici] at hx'
      exact hg x (le_of_lt hx')
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  rwa [h0] at this

theorem sin_lower3 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x ^ 3 / 6) := by
  refine nonneg_of_deriv (f := fun x => sin x - (x - x ^ 3 / 6))
    (g := fun x => cos x - (1 - x ^ 2 / 2)) (fun x => ?_)
    (fun x _ => sub_nonneg.2 (one_sub_sq_div_two_le_cos)) (by simp) hx
  have := (hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
  exact this.congr_deriv (by norm_num; ring)

theorem cos_upper4 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x := by
  refine nonneg_of_deriv (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x)
    (g := fun x => sin x - (x - x ^ 3 / 6)) (fun x => ?_) (fun x hx => sin_lower3 hx)
    (by simp) hx
  have := ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x))
  exact this.congr_deriv (by norm_num; ring)

theorem sin_upper5 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x := by
  refine nonneg_of_deriv (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x)
    (g := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x) (fun x => ?_)
    (fun x hx => cos_upper4 hx) (by simp) hx
  have := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).sub (hasDerivAt_sin x))
  exact this.congr_deriv (by norm_num; ring)

/-- A polynomial lower bound of the cosine. -/
theorem cos_lower6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h : 0 ≤ cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
    refine nonneg_of_deriv (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (g := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x) (fun x => ?_)
      (fun x hx => sin_upper5 hx) (by simp) hx
    have := (hasDerivAt_cos x).sub
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
    exact this.congr_deriv (by norm_num; ring)
  linarith

theorem arccos_third_gt : (1230955 / 1000000 : ℝ) < arccos (1 / 3) := by
  by_contra hle
  push Not at hle
  have h1 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_gt_three]) hle
  rw [cos_arccos (by norm_num) (by norm_num)] at h1
  have h2 := cos_lower6 (x := 1230955 / 2000000) (by norm_num)
  have hL : (8164973 / 10000000 : ℝ) ≤ cos (1230955 / 2000000) := le_trans (by norm_num) h2
  have hsq : (8164973 / 10000000 : ℝ) * (8164973 / 10000000) ≤
      cos (1230955 / 2000000) * cos (1230955 / 2000000) :=
    mul_le_mul hL hL (by norm_num) (le_trans (by norm_num) hL)
  have h3 : cos (1230955 / 1000000) =
      2 * (cos (1230955 / 2000000) * cos (1230955 / 2000000)) - 1 := by
    have := cos_two_mul (1230955 / 2000000)
    rw [show (2 : ℝ) * (1230955 / 2000000) = 1230955 / 1000000 by norm_num] at this
    rw [this]; ring
  rw [h3] at h1
  linarith

/-- `tau0 < tgt` (from `Flyspeck_constants.bounds`). -/
theorem tau0_lt_tgt : 4 * π - 20 * sol0 < tgt := by
  unfold sol0 tgt
  linarith [pi_lt_d6, arccos_third_gt]

/-! ### Towards `MQMSMAB` -/

variable {V : Set Space}

/-- The total weight of `tauVEF` is less than the target: half of `tame_13a`. -/
theorem total_weight_lt (h : contravening V) :
    (hypermapOfFan V (ESTD V)).totalWeight (tauVEF V (ESTD V)) < tgt := by
  unfold Hypermap.totalWeight
  exact lt_trans (HRXEFDM h) tau0_lt_tgt

/-- `MQMSMAB`, from what is proved in later files: `tame_9a`, `tame_11b`, `tame_12o`, and that
`tauVEF` is an admissible weight. -/
theorem tame_of_gaps (h : contravening V) (h9 : (hypermapOfFan V (ESTD V)).Tame9a)
    (h11b : (hypermapOfFan V (ESTD V)).Tame11b) (h12 : (hypermapOfFan V (ESTD V)).Tame12o)
    (hadm : (hypermapOfFan V (ESTD V)).AdmissibleWeight (tauVEF V (ESTD V))) :
    (hypermapOfFan V (ESTD V)).TamePlanarHypermap :=
  ⟨⟨JGTDEBU2 h, JGTDEBU1 h⟩, ⟨JGTDEBU3 h, JGTDEBU4 h⟩, JGTDEBU5 h, JGTDEBU6 h, JGTDEBU7 h,
    JGTDEBU8 h, h9, JGTDEBU10 h, JGTDEBU11 h, h11b, h12, ⟨_, hadm, total_weight_lt h⟩⟩

end Kepler.Sample
