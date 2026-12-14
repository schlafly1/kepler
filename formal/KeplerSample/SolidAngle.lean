/-
Sample port, third part: towards Flyspeck's `GGRLKHP` (`fan/Conforming.hl`): the solid angles.

* `sol_spec`: the solid angle `sol` has the property that specifies it (`pre_def_4_3b` of
  `volume/vol1.hl`): the ratio `3 vol (C ∩ ball x r) / r ^ 3` does not depend on `r`;
* `volume_xfan`: the set `xfan` of a fan has measure zero (`NEGLIGIBLE_XFAN`, line 754);
* `sum_sol_components`: in a conforming fan, the solid angles of the topological components of
  `yfan` add up to `4 π` (`SOLID_ANGLE_YFAN`, `SOL_UNIONS`,
  `SUM_SOL_TOPOLOGICAL_COMPONENT_YFAN_EQ_SOL_UNIONS`, lines 1024–1456);
* `sum_sol_faces`: so do the solid angles of the faces (`SUM_SOL_IN_FACE_SET_EQ_4PI`), given that
  each face leads into a topological component;
* `planar_of_conforming_of''`: a conforming fan has a planar hypermap, given that the hypermap
  is connected and that each face leads into a topological component.

Where Flyspeck proves that the components are open, measurable and radial, this file takes that
from the hypothesis `conforming_solid_angle`, since each component is the set of a face.
-/
import KeplerSample.ConformingCount

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

theorem finrank_space : Module.finrank ℝ Space = 3 := by simp

/-! ### Radial sets and `sol` -/

theorem radial_mono {x : Space} {C : Set Space} {r r' : ℝ} (hrr : r' ≤ r)
    (h : radial r x (C ∩ ball x r)) : radial r' x (C ∩ ball x r') := by
  refine ⟨inter_subset_right, fun u hu t ht htu => ?_⟩
  have hu' : x + u ∈ C ∩ ball x r := ⟨hu.1, ball_subset_ball hrr hu.2⟩
  refine ⟨(h.2 u hu' t ht (by linarith)).1, ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  exact htu

/-- The part of a radial set in a smaller ball is a homothetic image. -/
theorem radial_image {x : Space} {C : Set Space} {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r)
    (h : radial r x (C ∩ ball x r)) :
    C ∩ ball x r' = AffineMap.homothety x (r' / r) '' (C ∩ ball x r) := by
  have hr : 0 < r := hr'.trans_le hrr
  ext z
  constructor
  · rintro ⟨hzC, hzB⟩
    have hz : x + (z - x) ∈ C ∩ ball x r := by
      rw [add_sub_cancel]; exact ⟨hzC, ball_subset_ball hrr hzB⟩
    have hn : ‖z - x‖ < r' := by rwa [mem_ball, dist_eq_norm] at hzB
    have ht : r / r' * ‖z - x‖ < r := by
      calc r / r' * ‖z - x‖ < r / r' * r' := mul_lt_mul_of_pos_left hn (div_pos hr hr')
        _ = r := div_mul_cancel₀ _ hr'.ne'
    refine ⟨x + (r / r') • (z - x), h.2 _ hz _ (div_pos hr hr') ht, ?_⟩
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul]
    have : r' / r * (r / r') = 1 := by field_simp
    rw [this, one_smul, sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    have hy' : x + (y - x) ∈ C ∩ ball x r := by rw [add_sub_cancel]; exact hy
    have hn : ‖y - x‖ < r := by
      have := hy.2; rwa [mem_ball, dist_eq_norm] at this
    have ht1 : r' / r ≤ 1 := (div_le_one hr).2 hrr
    have hpos : 0 < r' / r := div_pos hr' hr
    have ht : r' / r * ‖y - x‖ < r :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht1) hn
    have := h.2 _ hy' _ hpos ht
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    refine ⟨this.1, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le]
    calc r' / r * ‖y - x‖ < r' / r * r := mul_lt_mul_of_pos_left hn hpos
      _ = r' := div_mul_cancel₀ _ hr.ne'

theorem holVol_scale {x : Space} {C : Set Space} {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r)
    (h : radial r x (C ∩ ball x r)) :
    holVol (C ∩ ball x r') = (r' / r) ^ 3 * holVol (C ∩ ball x r) := by
  have hr : 0 < r := hr'.trans_le hrr
  unfold holVol
  rw [radial_image hr' hrr h, Measure.addHaar_image_homothety, finrank_space, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos (div_pos hr' hr) 3)]

theorem sol_indep_le {x : Space} {C : Set Space} {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r)
    (h : radial r x (C ∩ ball x r)) :
    3 * holVol (C ∩ ball x r') / r' ^ 3 = 3 * holVol (C ∩ ball x r) / r ^ 3 := by
  have hr : 0 < r := hr'.trans_le hrr
  rw [holVol_scale hr' hrr h]
  field_simp

/-- The specification of `sol` (`sol_spec` of `volume/vol1.hl`). -/
theorem sol_spec {x : Space} {C : Set Space} {r : ℝ} (hr : r > 0)
    (hm : HolMeasurable (C ∩ ball x r)) (hrad : radial r x (C ∩ ball x r)) :
    sol x C = 3 * holVol (C ∩ ball x r) / r ^ 3 := by
  classical
  have hex : ∃ s : Space → Set Space → ℝ, ∀ x C r, r > 0 → HolMeasurable (C ∩ ball x r) →
      radial r x (C ∩ ball x r) → s x C = 3 * holVol (C ∩ ball x r) / r ^ 3 := by
    refine ⟨fun x C => if h : ∃ r, r > 0 ∧ radial r x (C ∩ ball x r) then
      3 * holVol (C ∩ ball x h.choose) / h.choose ^ 3 else 0, ?_⟩
    intro x C r hr _ hrad
    have h : ∃ r, r > 0 ∧ radial r x (C ∩ ball x r) := ⟨r, hr, hrad⟩
    beta_reduce
    rw [dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    rcases le_total h.choose r with hle | hle
    · exact sol_indep_le h1 hle hrad
    · exact (sol_indep_le hr hle h2).symm
  exact Classical.epsilon_spec hex x C r hr hm hrad

theorem holVol_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) : holVol (ball x r) = 4 / 3 * π * r ^ 3 := by
  have hs : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hs0 : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) = 3 / 4 * √π := by
    rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  unfold holVol
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, hG, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  have e : √π ^ 3 = π * √π := by rw [pow_succ, hs]
  rw [e]
  field_simp

/-! ### The fan has measure zero -/

section
variable {V : Set Space} {E : Set (Set Space)}

theorem finite_edges {x : Space} (hfan : FAN x V E) : E.Finite :=
  hfan.2.2.1.1.finite_subsets.subset fun e he => fun w hw => hfan.1 ⟨e, he, hw⟩

theorem volume_affGe_pair {v w : Space} (h0v : (0 : Space) ≠ v) (h0w : (0 : Space) ≠ w) :
    volume (affGe {0} {v, w}) = 0 := by
  classical
  apply measure_mono_null (t := (Submodule.span ℝ ({v, w} : Set Space) : Set Space))
  · intro p hp
    obtain ⟨t1, t2, t3, -, -, -, rfl⟩ := mem_affGe_1_2 h0v h0w hp
    rw [smul_zero, zero_add]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Measure.addHaar_submodule
    intro htop
    have h1 := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset Space)
    have h2 : (({v, w} : Finset Space) : Set Space) = {v, w} := by simp
    rw [h2] at h1
    unfold Set.finrank at h1
    rw [htop, finrank_top, finrank_space] at h1
    have := Finset.card_le_two (a := v) (b := w)
    omega

/-- `NEGLIGIBLE_XFAN`. -/
theorem volume_xfan (hfan : FAN 0 V E) : volume (xfan 0 E) = 0 := by
  have hE := finite_edges hfan
  have : xfan 0 E = ⋃ e ∈ E, affGe {0} e := by
    ext p; simp [xfan]
  rw [this, measure_biUnion_null_iff hE.countable]
  intro e he
  obtain ⟨-, hc⟩ := hfan.2.1 e he
  obtain ⟨v, w, -, rfl⟩ := ncard_eq_two.1 hc
  have h0 : (0 : Space) ∉ V := hfan.2.2.2.1
  have hv : v ∈ V := hfan.1 ⟨_, he, by simp⟩
  have hw : w ∈ V := hfan.1 ⟨_, he, by simp⟩
  exact volume_affGe_pair (fun h => h0 (h ▸ hv)) (fun h => h0 (h ▸ hw))

/-! ### The components -/

theorem connComp_eq {F : Set Space} {y : Space} (hy : y ∈ F) :
    connComp F y = connectedComponentIn F y := by
  ext z
  constructor
  · rintro ⟨t, ht, htF, hyt, hzt⟩
    exact ht.subset_connectedComponentIn hyt htF hzt
  · intro hz
    exact ⟨_, isPreconnected_connectedComponentIn, connectedComponentIn_subset F y,
      mem_connectedComponentIn hy, hz⟩

/-- In a conforming fan, the solid angles of the topological components add up to `4 π`. -/
theorem sum_sol_components (hfan : FAN 0 V E) (hconf : conforming V E) :
    ∑ᶠ s ∈ topologicalComponentYfan 0 E, sol 0 s = 4 * π := by
  classical
  obtain ⟨-, hbij, -, hsa, -⟩ := hconf
  have hface : ∀ s ∈ topologicalComponentYfan 0 E,
      ∃ f ∈ (hypermapOfFan V E).faceSet, s = dartsetLeadsInto 0 V E f := fun s hs => by
    obtain ⟨f, ⟨hf, rfl⟩, -⟩ := hbij s hs
    exact ⟨f, hf, rfl⟩
  have hTfin : (topologicalComponentYfan 0 E).Finite :=
    ((finite_setOfOrbits (hypermapOfFan V E).finite_dart _).image
      (dartsetLeadsInto 0 V E)).subset fun s hs => by
      obtain ⟨f, hf, rfl⟩ := hface s hs
      exact ⟨f, hf, rfl⟩
  have hmeas : ∀ s ∈ topologicalComponentYfan 0 E, ∀ r : ℝ, HolMeasurable (s ∩ ball 0 r) :=
    fun s hs r => by
      obtain ⟨f, hf, rfl⟩ := hface s hs
      rw [inter_comm]; exact (hsa f hf).1 r
  have hrad : ∀ s ∈ topologicalComponentYfan 0 E, ∃ r, r > 0 ∧ radial r 0 (s ∩ ball 0 r) :=
    fun s hs => by
      obtain ⟨f, hf, rfl⟩ := hface s hs
      exact (hsa f hf).2.1
  -- a radius for all the components
  obtain ⟨ρ, hρ, hρrad⟩ : ∃ ρ : ℝ, ρ > 0 ∧
      ∀ s ∈ topologicalComponentYfan 0 E, radial ρ 0 (s ∩ ball 0 ρ) := by
    have : ∀ F : Finset (Set Space), (∀ s ∈ F, s ∈ topologicalComponentYfan 0 E) →
        ∃ ρ : ℝ, ρ > 0 ∧ ∀ s ∈ F, radial ρ 0 (s ∩ ball 0 ρ) := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | insert a F _ ih =>
        intro h
        obtain ⟨ρ, hρ, hF⟩ := ih fun s hs => h s (Finset.mem_insert_of_mem hs)
        obtain ⟨r, hr, ha⟩ := hrad a (h a (Finset.mem_insert_self _ _))
        refine ⟨min ρ r, lt_min hρ hr, fun s hs => ?_⟩
        rcases Finset.mem_insert.1 hs with hs | hs
        · rw [hs]; exact radial_mono (min_le_right _ _) ha
        · exact radial_mono (min_le_left _ _) (hF s hs)
    obtain ⟨ρ, hρ, h⟩ := this hTfin.toFinset fun s hs => hTfin.mem_toFinset.1 hs
    exact ⟨ρ, hρ, fun s hs => h s (hTfin.mem_toFinset.2 hs)⟩
  have hsol : ∀ s ∈ topologicalComponentYfan 0 E, sol 0 s = 3 * holVol (s ∩ ball 0 ρ) / ρ ^ 3 :=
    fun s hs => sol_spec hρ (hmeas s hs ρ) (hρrad s hs)
  rw [finsum_mem_congr rfl hsol, finsum_mem_eq_finite_toFinset_sum _ hTfin]
  -- the components make up `yfan`
  have hY : yfan 0 E ∩ ball 0 ρ = ⋃ s ∈ hTfin.toFinset, s ∩ ball 0 ρ := by
    ext z
    simp only [mem_inter_iff, mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨hz, hzb⟩
      exact ⟨connComp (yfan 0 E) z, ⟨z, hz, rfl⟩,
        ⟨{z}, isPreconnected_singleton, singleton_subset_iff.2 hz, rfl, rfl⟩, hzb⟩
    · rintro ⟨s, ⟨y, hy, rfl⟩, ⟨t, -, htF, -, hzt⟩, hzb⟩
      exact ⟨htF hzt, hzb⟩
  have hdisj : Set.Pairwise (↑hTfin.toFinset)
      (AEDisjoint volume on fun s : Set Space => s ∩ ball 0 ρ) := by
    intro s hs s' hs' hne
    rw [Finset.mem_coe, hTfin.mem_toFinset] at hs hs'
    obtain ⟨y, hy, rfl⟩ := hs
    obtain ⟨y', hy', rfl⟩ := hs'
    show AEDisjoint volume (connComp (yfan 0 E) y ∩ ball 0 ρ) (connComp (yfan 0 E) y' ∩ ball 0 ρ)
    apply Disjoint.aedisjoint
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    have e1 := connComp_eq hy
    have e2 := connComp_eq hy'
    have hz1 := hz.1
    have hz2 := hz'.1
    rw [e1] at hz1
    rw [e2] at hz2
    rw [e1, e2, connectedComponentIn_eq hz1, connectedComponentIn_eq hz2]
  have hvol : volume (yfan 0 E ∩ ball 0 ρ) = ∑ s ∈ hTfin.toFinset, volume (s ∩ ball 0 ρ) := by
    rw [hY]
    exact measure_biUnion_finset₀ hdisj fun s hs => (hmeas s (hTfin.mem_toFinset.1 hs) ρ).1
  have hYB : volume (yfan 0 E ∩ ball 0 ρ) = volume (ball (0 : Space) ρ) := by
    have : yfan 0 E ∩ ball 0 ρ = ball 0 ρ \ xfan 0 E := by
      ext z; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨trivial, h.2⟩, h.1⟩⟩
    rw [this, measure_diff_null (volume_xfan hfan)]
  have hsum : ∑ s ∈ hTfin.toFinset, holVol (s ∩ ball 0 ρ) = holVol (ball (0 : Space) ρ) := by
    unfold holVol
    rw [← ENNReal.toReal_sum fun s hs => (hmeas s (hTfin.mem_toFinset.1 hs) ρ).2, ← hvol, hYB]
  have hρ3 : ρ ^ 3 ≠ 0 := by positivity
  calc ∑ s ∈ hTfin.toFinset, 3 * holVol (s ∩ ball 0 ρ) / ρ ^ 3
      = 3 / ρ ^ 3 * ∑ s ∈ hTfin.toFinset, holVol (s ∩ ball 0 ρ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    _ = 4 * π := by rw [hsum, holVol_ball 0 hρ.le]; field_simp

/-- `SUM_SOL_IN_FACE_SET_EQ_4PI`, given that each face leads into a topological component. -/
theorem sum_sol_faces (hfan : FAN 0 V E) (hconf : conforming V E)
    (hsurj : ∀ f ∈ (hypermapOfFan V E).faceSet,
      dartsetLeadsInto 0 V E f ∈ topologicalComponentYfan 0 E) :
    ∑ᶠ f ∈ (hypermapOfFan V E).faceSet, sol 0 (dartsetLeadsInto 0 V E f) = 4 * π := by
  rw [← sum_sol_components hfan hconf]
  refine finsum_mem_eq_of_bijOn (dartsetLeadsInto 0 V E) ⟨hsurj, ?_, ?_⟩ fun _ _ => rfl
  · intro f hf f' hf' he
    obtain ⟨g, -, hg⟩ := hconf.2.1 _ (hsurj f hf)
    exact (hg f ⟨hf, rfl⟩).trans (hg f' ⟨hf', he⟩).symm
  · intro s hs
    obtain ⟨f, ⟨hf, rfl⟩, -⟩ := hconf.2.1 s hs
    exact ⟨f, hf, rfl⟩

/-- A conforming fan has a planar hypermap, given that the hypermap is connected (`WGVWSKE`)
and that each face leads into a topological component of the complement of the fan. -/
theorem planar_of_conforming_of'' (hfan : FAN 0 V E) (hconf : conforming V E)
    (hconn : (hypermapOfFan V E).numberOfComponents = 1)
    (hsurj : ∀ f ∈ (hypermapOfFan V E).faceSet,
      dartsetLeadsInto 0 V E f ∈ topologicalComponentYfan 0 E) :
    (hypermapOfFan V E).Planar :=
  planar_of_conforming_of' hfan hconf hconn (sum_sol_faces hfan hconf hsurj)

end

end Kepler.Sample
