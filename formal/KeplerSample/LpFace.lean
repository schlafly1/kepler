/-
Sample port, stage 4 of `linear_programming_results`: the variables of the linear programs at a
face (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, sections `Face` and `FaceTau`, with
`fan_sol_pos`, `sol_fan_eq` and `tau_fan_eq_tauVEF`).

* `lp_face_finite`, `lp_face_darts`;
* `sol_leads_nonneg` (`fan_sol_pos`), `solFan_eq` (`sol_fan_eq`);
* `sol_lo`, `tau_lo`, `sol_hi`, `sol_sum`;
* `tauFan_eq` (`tau_fan_eq_tauVEF`), `tau_sum`, `tauVEF_hi`, `tau_hi`;
* `contravening_lp_tau`: `lp_tau` for a contravening packing, from the main estimate.
-/
import KeplerSample.LpDart
import KeplerSample.TauSum

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)} {f : Set (Space × Space)}

theorem lp_face_darts (hfan : FAN 0 V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    ∀ x ∈ f, x ∈ dartsOfHyp E V := by
  obtain ⟨d, hd, rfl⟩ := hf
  intro x hx
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 hx
  have := iterate_orbit (hypermapOfFan V E).face_permutes n hd
  rwa [(fan_elms hfan).1] at this

theorem lp_face_finite (hfan : FAN 0 V E) (hf : f ∈ (hypermapOfFan V E).faceSet) : f.Finite := by
  refine (hypermapOfFan V E).finite_dart.subset fun x hx => ?_
  rw [(fan_elms hfan).1]
  exact lp_face_darts hfan hf x hx

/-- `fan_sol_pos`. -/
theorem sol_leads_nonneg (h : lpFan V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    0 ≤ sol 0 (dartsetLeadsInto 0 V E f) := by
  obtain ⟨hm, ⟨r, hr, hrad⟩, -⟩ := (PIIJBJK h.1 h.2.1).2.2.2.1 f hf
  have hm' : HolMeasurable (dartsetLeadsInto 0 V E f ∩ Metric.ball 0 r) := by
    rw [inter_comm]
    exact hm r
  rw [sol_spec hr hm' hrad]
  have h1 : 0 ≤ holVol (dartsetLeadsInto 0 V E f ∩ Metric.ball 0 r) := ENNReal.toReal_nonneg
  have h2 : 0 < r ^ 3 := pow_pos hr 3
  exact div_nonneg (by linarith) h2.le

/-- `sol_fan_eq`. -/
theorem solFan_eq (h : lpFan V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    solFan V E f = sol 0 (dartsetLeadsInto 0 V E f) := by
  have h1 := sol_leads_nonneg h hf
  have h2 := ((PIIJBJK h.1 h.2.1).2.2.2.1 f hf).2.2
  unfold solFan
  rw [h2] at h1 ⊢
  rw [add_comm, abs_of_nonneg h1]

/-- `sol_lo`. -/
theorem sol_lo (f : Set (Space × Space)) : 0 ≤ solFan V E f := abs_nonneg _

/-- `tau_lo`. -/
theorem tau_lo (f : Set (Space × Space)) : 0 ≤ tauFan V E f := abs_nonneg _

/-- `sol_hi`. -/
theorem sol_hi (h : lpFan V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    solFan V E f ≤ 4 * π := by
  have hFfin : (hypermapOfFan V E).faceSet.Finite :=
    finite_setOfOrbits (hypermapOfFan V E).finite_dart _
  have h4 := sum_sol_faces h.1 (PIIJBJK h.1 h.2.1) (face_leads h.1 h.2.1)
  rw [finsum_mem_eq_finite_toFinset_sum _ hFfin] at h4
  rw [solFan_eq h hf, ← h4]
  exact Finset.single_le_sum (f := fun g => sol 0 (dartsetLeadsInto 0 V E g))
    (fun g hg => sol_leads_nonneg h (hFfin.mem_toFinset.1 hg)) (hFfin.mem_toFinset.2 hf)

/-- `sol_sum`. -/
theorem sol_sum (h : lpFan V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    ∑ᶠ x ∈ f, azimDart V E x = solFan V E f + ((f.ncard : ℝ) - 2) * π := by
  have hfin := lp_face_finite h.1 hf
  rw [solFan_eq h hf, ((PIIJBJK h.1 h.2.1).2.2.2.1 f hf).2.2,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card f hfin]
  ring

/-- `tau_fan_eq_tauVEF`. -/
theorem tauFan_eq (ht : lpTau V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    tauFan V E f = tauVEF V E f :=
  abs_of_nonneg (ht f hf)

/-- `tau_sum`. -/
theorem tau_sum (h : lpFan V E) (ht : lpTau V E) (hf : f ∈ (hypermapOfFan V E).faceSet) :
    ∑ᶠ x ∈ f, rhazimFan V E x = tauFan V E f + ((f.ncard : ℝ) - 2) * (π + sol0) := by
  have e : ∑ᶠ x ∈ f, rhazimFan V E x =
      ∑ᶠ x ∈ f, azimDart V E x * (1 + sol0 / π * (1 - lmfun (hDart x))) :=
    finsum_mem_congr rfl fun x hx => by
      have hv := (dart_V h (lp_face_darts h.1 hf x hx)).1
      have hp : 0 ≤ 1 + sol0 / π * (1 - lmfun (hDart x)) := rho_pos h.2.2.2.1 hv
      unfold rhazimFan
      rw [abs_of_nonneg hp, mul_comm]
  rw [tauFan_eq ht hf, e]
  unfold tauVEF
  ring

/-- `tauVEF_hi`. -/
theorem tauVEF_hi (h : lpFan V E) (ht : lpTau V E) (cV : contravening V)
    (hf : f ∈ (hypermapOfFan V E).faceSet) : tauVEF V E f ≤ tgt := by
  have hFfin : (hypermapOfFan V E).faceSet.Finite :=
    finite_setOfOrbits (hypermapOfFan V E).finite_dart _
  have h1 := sum_tauVEF_upper_bound h.1 h.2.1 (le_of_lt cV.2.2.1)
  unfold faceSetOfFan at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ hFfin] at h1
  have h2 := Finset.single_le_sum (f := fun g => tauVEF V E g)
    (fun g hg => ht g (hFfin.mem_toFinset.1 hg)) (hFfin.mem_toFinset.2 hf)
  have h3 := tau0_lt_tgt
  linarith

/-- `tau_hi`. -/
theorem tau_hi (h : lpFan V E) (ht : lpTau V E) (cV : contravening V)
    (hf : f ∈ (hypermapOfFan V E).faceSet) : tauFan V E f ≤ tgt := by
  rw [tauFan_eq ht hf]
  exact tauVEF_hi h ht cV hf

/-- `contravening_lp_tau`. -/
theorem contravening_lp_tau (cV : contravening V) (hmain : lpMainEstimate) :
    lpTau V (ESTD V) := fun _ hf => tauVEF_nonneg cV hmain hf

end Kepler.Sample
