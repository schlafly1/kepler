/-
Sample port of Flyspeck's `tame/HRXEFDM.hl`: for a contravening packing, the sum of `tauVEF`
over the faces of the standard fan is less than `4 π - 20 sol0`.

* definitions `sol0`, `h_dart`, `tauVEF`, `face_set_of_fan` (`general/sphere.hl`,
  `tame/tame_defs.hl`);
* `tauVEF_alt` (`tauVEF_alt3`): `tauVEF` of a face from its solid angle;
* `sum_azim_lmfun` (`HRXEFDM_lemma1`): the double count over faces and nodes;
* `sum_tauVEF`: the sum is `4 π + 4 sol0 - 2 sol0 * scriptL V` for a fully surrounded fan;
* `HRXEFDM`.

In Flyspeck's file the theorem has two assumptions, that the fan is conforming and that the
solid angles of the faces add up to `4 π`.  Here they are `PIIJBJK` and `sum_sol_faces`.
-/
import KeplerSample.TameCount

namespace Kepler.Sample
open Set Function Real

/-! ### Definitions -/

/-- `sol0 = 3 acs (1 / 3) - π`. -/
noncomputable def sol0 : ℝ := 3 * arccos (1 / 3) - π

/-- `h_dart x`. -/
noncomputable def hDart (x : Space × Space) : ℝ := ‖x.1‖ / 2

/-- `tauVEF (V,E,f)`. -/
noncomputable def tauVEF (V : Set Space) (E : Set (Set Space)) (f : Set (Space × Space)) : ℝ :=
  ∑ᶠ x ∈ f, azimDart V E x * (1 + sol0 / π * (1 - lmfun (hDart x))) + (π + sol0) * (2 - f.ncard)

/-- `face_set_of_fan (V,E)`. -/
noncomputable def faceSetOfFan (V : Set Space) (E : Set (Set Space)) : Set (Set (Space × Space)) :=
  (hypermapOfFan V E).faceSet

/-- `sol0_POS`. -/
theorem sol0_pos : 0 < sol0 := by
  have h1 : cos (arccos (1 / 3)) < cos (π / 3) := by
    rw [cos_arccos (by norm_num) (by norm_num), cos_pi_div_three]; norm_num
  have h : π / 3 < arccos (1 / 3) := by
    by_contra hle
    push Not at hle
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) hle
    linarith
  unfold sol0
  linarith

variable {V : Set Space} {E : Set (Set Space)}

/-! ### The nodes as a set of points -/

theorem nodeSet_image (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    setOfOrbits (dartsOfHyp E V) (nnOfHyp 0 V E) =
      (fun v => {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v}) '' V := by
  ext O
  constructor
  · rintro ⟨⟨v, a⟩, hx, rfl⟩
    obtain ⟨ho, hv, -⟩ := dart_edge hfan hfs hx
    exact ⟨v, hv, (node_eq hfan ho).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha⟩ := exists_edge_at hfan hfs hv
    exact ⟨(v, a), Or.inl ha, (node_eq hfan ha).symm⟩

theorem nodeSet_injOn (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    InjOn (fun v => {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v}) V := by
  intro v hv w _ h
  obtain ⟨a, ha⟩ := exists_edge_at hfan hfs hv
  have h' : {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v} =
      {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = w} := h
  have hm : (v, a) ∈ {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v} := ⟨Or.inl ha, rfl⟩
  rw [h'] at hm
  exact hm.2

/-! ### `tauVEF` -/

/-- `tauVEF_alt3`: `tauVEF` of a face from its solid angle. -/
theorem tauVEF_alt (hfan : FAN 0 V E) (hconf : conforming V E) {f : Set (Space × Space)}
    (hf : f ∈ (hypermapOfFan V E).faceSet) :
    tauVEF V E f = sol 0 (dartsetLeadsInto 0 V E f) * (1 + sol0 / π) -
      sol0 / π * ∑ᶠ x ∈ f, azimDart V E x * lmfun (hDart x) := by
  have hfin : f.Finite := by
    have hf' := hf
    rw [faceSet_eq hfan] at hf'
    obtain ⟨d, hd, rfl⟩ := hf'
    exact (HYP_is_hypermap (x := 0) hfan).1.subset
      (orbit_subset (HYP_is_hypermap (x := 0) hfan).2.2.2.1 hd)
  obtain ⟨-, -, hsol⟩ := hconf.2.2.2.1 f hf
  obtain ⟨c, hcdef⟩ : ∃ c, c = sol0 / π := ⟨_, rfl⟩
  have hc : π * c = sol0 := by
    rw [hcdef]; field_simp
  unfold tauVEF
  rw [hsol, ← hcdef, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ncard_eq_toFinset_card f hfin]
  have e1 : ∑ x ∈ hfin.toFinset, azimDart V E x * (1 + c * (1 - lmfun (hDart x))) =
      (1 + c) * ∑ x ∈ hfin.toFinset, azimDart V E x -
        c * ∑ x ∈ hfin.toFinset, azimDart V E x * lmfun (hDart x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x ∈ hfin.toFinset, (azimDart V E x - π) =
      ∑ x ∈ hfin.toFinset, azimDart V E x - hfin.toFinset.card * π := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2]
  linear_combination ((hfin.toFinset.card : ℝ) - 2) * hc

/-- `HRXEFDM_lemma1`. -/
theorem sum_azim_lmfun (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    ∑ᶠ f ∈ (hypermapOfFan V E).faceSet, ∑ᶠ x ∈ f, azimDart V E x * lmfun (hDart x) =
      2 * π * scriptL V := by
  obtain ⟨hDfin, -, hpn, hpf, -⟩ := HYP_is_hypermap (x := 0) hfan
  obtain ⟨hd, -, hn, -⟩ := fan_elms hfan
  have hV : V.Finite := hfan.2.2.1.1
  have key : ∀ v ∈ V, ∑ᶠ d ∈ {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v},
      azimDart V E d * lmfun (hDart d) = 2 * π * lmfun (‖v‖ / 2) := by
    intro v hv
    obtain ⟨a, ha⟩ := exists_edge_at hfan hfs hv
    have hO : {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v} ∈
        (hypermapOfFan V E).nodeSet := by
      unfold Hypermap.nodeSet
      rw [hd, hn, ← node_eq hfan ha]
      exact ⟨(v, a), Or.inl ha, rfl⟩
    have hsum := node_azim_sum hfan hfs hO
    have hfinO : {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v}.Finite :=
      hDfin.subset fun d hd' => hd'.1
    have hcongr : ∑ᶠ d ∈ {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v},
        azimDart V E d * lmfun (hDart d) =
        ∑ᶠ d ∈ {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v},
          azimDart V E d * lmfun (‖v‖ / 2) :=
      finsum_mem_congr rfl fun d hd' => by
        have h1 : d.1 = v := hd'.2
        unfold hDart
        rw [h1]
    rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hfinO, ← Finset.sum_mul,
      ← finsum_mem_eq_finite_toFinset_sum _ hfinO, hsum]
  rw [faceSet_eq hfan, ← finsum_orbits hDfin hpf, finsum_orbits hDfin hpn,
    nodeSet_image hfan hfs, finsum_mem_image (nodeSet_injOn hfan hfs)]
  unfold scriptL
  show ∑ᶠ v ∈ V, ∑ᶠ d ∈ {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v},
    azimDart V E d * lmfun (hDart d) = _
  rw [finsum_mem_congr rfl key, finsum_mem_eq_finite_toFinset_sum _ hV,
    finsum_mem_eq_finite_toFinset_sum _ hV, Finset.mul_sum]

/-- The sum of `tauVEF` over the faces of a fully surrounded fan. -/
theorem sum_tauVEF (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    ∑ᶠ f ∈ faceSetOfFan V E, tauVEF V E f = 4 * π + 4 * sol0 - 2 * sol0 * scriptL V := by
  have hconf := PIIJBJK hfan hfs
  have h4 := sum_sol_faces hfan hconf (face_leads hfan hfs)
  have hL := sum_azim_lmfun hfan hfs
  have hFfin : (hypermapOfFan V E).faceSet.Finite :=
    finite_setOfOrbits (hypermapOfFan V E).finite_dart _
  obtain ⟨c, hcdef⟩ : ∃ c, c = sol0 / π := ⟨_, rfl⟩
  have hc : π * c = sol0 := by
    rw [hcdef]; field_simp
  unfold faceSetOfFan
  rw [finsum_mem_congr rfl fun f hf => tauVEF_alt hfan hconf hf]
  rw [finsum_mem_eq_finite_toFinset_sum _ hFfin] at h4 hL ⊢
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h4, hL, ← hcdef]
  linear_combination (4 - 2 * scriptL V) * hc

/-- `sum_tauVEF_upper_bound` (`tame/ssreflect/tame_lemmas.vhl`). -/
theorem sum_tauVEF_upper_bound (hfan : FAN 0 V E) (hfs : fullySurrounded V E)
    (h : 12 ≤ scriptL V) : ∑ᶠ f ∈ faceSetOfFan V E, tauVEF V E f ≤ 4 * π - 20 * sol0 := by
  rw [sum_tauVEF hfan hfs]
  nlinarith [mul_nonneg sol0_pos.le (sub_nonneg.2 h)]

/-- `HRXEFDM`. -/
theorem HRXEFDM (h : contravening V) :
    ∑ᶠ f ∈ faceSetOfFan V (ESTD V), tauVEF V (ESTD V) f < 4 * π - 20 * sol0 := by
  rw [sum_tauVEF (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)]
  nlinarith [mul_pos sol0_pos (sub_pos.2 h.2.2.1)]

end Kepler.Sample
