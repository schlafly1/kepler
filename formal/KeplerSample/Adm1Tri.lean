/-
Sample port: `adm_1` for triangles, a part of Flyspeck's `MQMSMAB`
(`tame/ssreflect/MQMSMAB-compiled.hl`, with `ineq_tau3_tauVEF_std`): for a contravening packing,
`tauVEF` of a face with three darts is at least `d_tame 3 = 0`, from the conjunct
`JEJTVGB_std3_concl` of the main estimate.

* `azim_eq_dihV`: an azimuth angle that is at most `π` is the dihedral angle `dihV`
  (Flyspeck's `AZIM_DIHV_SAME`, at the origin);
* `rho_lmfun`: `rho` is the weight of `tauVEF`;
* `tauVEF_tri`: `tauVEF` of a face with three darts is `tau3` of its nodes, with the angle of
  its first dart;
* `adm1_tri`.
-/
import KeplerIneq.Derive.Taud
import KeplerSample.Crttxat

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-! ### Azimuth and dihedral angles -/

/-- The projection in the definition of `dihV`. -/
noncomputable def projA (a x : Space) : Space := inner ℝ a a • x - inner ℝ x a • a

theorem dihV_proj (a b c : Space) :
    dihV 0 a b c = arccos (inner ℝ (projA a b) (projA a c) / (‖projA a b‖ * ‖projA a c‖)) := by
  simp only [dihV, arcV, sub_zero, projA]

/-- `AZIM_DIHV_SAME`, at the origin. -/
theorem azim_eq_dihV {a b c : Space} (hb : ¬ Collinear ℝ {0, a, b})
    (hc : ¬ Collinear ℝ {0, a, c}) (hπ : azim 0 a b c ≤ π) : azim 0 a b c = dihV 0 a b c := by
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (ne_of_not_collinear hb)
  obtain ⟨ψ, r1, r2, hr1, hr2, b1, b2, c1, c2⟩ := azim_polar hA hd hb hc
  simp only [sub_zero] at b1 b2 c1 c2 hd
  rw [dist_zero_right] at hd
  have hn : 0 < ‖a‖ := norm_pos_iff.2 (ne_of_not_collinear hb)
  obtain ⟨-, -, h33, -, h13, h23, -⟩ := id hA
  have h31 : inner ℝ a3 a1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ a3 a2 = 0 := by rw [real_inner_comm]; exact h23
  have hI : ∀ z : Space, inner ℝ a z = ‖a‖ * inner ℝ a3 z := fun z => by
    have := congrArg (fun y => inner ℝ y z) hd
    simp only [real_inner_smul_left] at this
    exact this.symm
  have ia1 : inner ℝ a a1 = 0 := by rw [hI, h31, mul_zero]
  have ia2 : inner ℝ a a2 = 0 := by rw [hI, h32, mul_zero]
  have ia3 : inner ℝ a a3 = ‖a‖ := by rw [hI, h33, mul_one]
  have haa : inner ℝ a a = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  have hPa : ∀ x : Space, inner ℝ x a = ‖a‖ * inner ℝ x a3 := fun x => by
    rw [real_inner_comm a x, hI, real_inner_comm x a3]
  have hP1 : ∀ x, inner ℝ (projA a x) a1 = ‖a‖ ^ 2 * inner ℝ x a1 := fun x => by
    unfold projA
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ia1, haa]; ring
  have hP2 : ∀ x, inner ℝ (projA a x) a2 = ‖a‖ ^ 2 * inner ℝ x a2 := fun x => by
    unfold projA
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ia2, haa]; ring
  have hP3 : ∀ x, inner ℝ (projA a x) a3 = 0 := fun x => by
    unfold projA
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ia3, haa, hPa x]; ring
  have hPP : ∀ x y, inner ℝ (projA a x) (projA a y) =
      ‖a‖ ^ 4 * (inner ℝ x a1 * inner ℝ y a1 + inner ℝ x a2 * inner ℝ y a2) := fun x y => by
    rw [hA.inner_eq, hP1, hP1, hP2, hP2, hP3, hP3]; ring
  have hbc : inner ℝ (projA a b) (projA a c) = ‖a‖ ^ 4 * (r1 * r2 * cos (azim 0 a b c)) := by
    rw [hPP, b1, b2, c1, c2, cos_add, sin_add]
    linear_combination (‖a‖ ^ 4 * r1 * r2 * cos (azim 0 a b c)) * sin_sq_add_cos_sq ψ
  have hbb : inner ℝ (projA a b) (projA a b) = (‖a‖ ^ 2 * r1) ^ 2 := by
    rw [hPP, b1, b2]
    linear_combination (‖a‖ ^ 4 * r1 ^ 2) * sin_sq_add_cos_sq ψ
  have hcc : inner ℝ (projA a c) (projA a c) = (‖a‖ ^ 2 * r2) ^ 2 := by
    rw [hPP, c1, c2]
    linear_combination (‖a‖ ^ 4 * r2 ^ 2) * sin_sq_add_cos_sq (ψ + azim 0 a b c)
  have nb : ‖projA a b‖ = ‖a‖ ^ 2 * r1 := by
    rw [real_inner_self_eq_norm_sq] at hbb
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hbb
  have nc : ‖projA a c‖ = ‖a‖ ^ 2 * r2 := by
    rw [real_inner_self_eq_norm_sq] at hcc
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hcc
  rw [dihV_proj, hbc, nb, nc]
  rw [show ‖a‖ ^ 4 * (r1 * r2 * cos (azim 0 a b c)) / (‖a‖ ^ 2 * r1 * (‖a‖ ^ 2 * r2)) =
    cos (azim 0 a b c) by field_simp]
  exact (arccos_cos (azim_nonneg _ _ _ _) hπ).symm

/-! ### The weight -/

theorem rho_lmfun {r : ℝ} (h : r ≤ 252 / 100) :
    Flyspeck.rho r = 1 + sol0 / π * (1 - lmfun (r / 2)) := by
  rw [Flyspeck.Derive.rho_eq, lmfun_annulus h]
  unfold FS.rho FS.ly FS.const1 FS.sol0 sol0
  ring

/-! ### Faces with three darts -/

/-- `tauVEF` of a face with three darts is `tau3` of its nodes. -/
theorem tauVEF_tri (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hV : ∀ v ∈ V, ‖v‖ ≤ 252 / 100)
    (h3 : (orbitMap (ffOfHyp 0 V E) d0).ncard = 3) :
    ∃ v0 v1 v2 : Space, (v0, v1) ∈ dartsOfHyp E V ∧ (v1, v2) ∈ dartsOfHyp E V ∧
      (v2, v0) ∈ dartsOfHyp E V ∧
      tauVEF V E (orbitMap (ffOfHyp 0 V E) d0) = tau3 v0 v1 v2 ∧ d0 = (v0, v1) ∧
      azimDart V E (v0, v1) = dihV 0 v0 v1 v2 ∧ 0 < triple v0 v1 v2 := by
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hne : ∀ i i', i ≤ K → i' ≤ K → (v i, v (i + 1)) = (v i', v (i' + 1)) → i = i' :=
    fun i i' hi hi' h => hinj i i' hi hi' (by rw [hpair i, hpair i']; exact h)
  have himg : orbitMap (ffOfHyp 0 V E) d0 =
      (fun j => (v j, v (j + 1))) '' ↑(Finset.range (K + 1)) := by
    ext q
    constructor
    · rintro ⟨n, -, rfl⟩
      have hmod : (ffOfHyp 0 V E)^[n % (K + 1)] d0 = (ffOfHyp 0 V E)^[n] d0 :=
        (show IsPeriodicPt (ffOfHyp 0 V E) (K + 1) d0 from hper).iterate_mod_apply n
      refine ⟨n % (K + 1), ?_, ?_⟩
      · rw [Finset.coe_range, mem_Iio]; exact Nat.mod_lt _ (by omega)
      · show (v (n % (K + 1)), v (n % (K + 1) + 1)) = _
        rw [← hpair, hmod]
    · rintro ⟨j, -, rfl⟩
      exact ⟨j, Nat.zero_le _, (hpair j).symm⟩
  have hinjOn : InjOn (fun j => (v j, v (j + 1))) ↑(Finset.range (K + 1)) := by
    intro i hi j hj h
    rw [Finset.coe_range, mem_Iio] at hi hj
    exact hne i j (by omega) (by omega) h
  have hK : K = 2 := by
    rw [himg, hinjOn.ncard_image, ncard_coe_finset, Finset.card_range] at h3
    omega
  subst hK
  have hv3 : v 3 = v 0 := by have := hC.per 0; rwa [zero_add] at this
  have hv4 : v 4 = v 1 := hC.per 1
  have hdartD : ∀ j, (v j, v (j + 1)) ∈ dartsOfHyp E V := fun j => Or.inl (hC.dart j)
  have hdart : ∀ j, azimDart V E (v (j + 1), v (j + 2)) = dihV 0 (v (j + 1)) (v (j + 2)) (v j) :=
    fun j => by
      have := hpair (j + 1)
      rw [iterate_succ_apply', hpair j] at this
      rw [dart_azim hfan hfs (hC.dart j) this]
      have hD := hC.conv j
      have hb : ¬ Collinear ℝ {0, v (j + 1), v (j + 2)} := not_collinear_of_triple hD.ne'
      have hc : ¬ Collinear ℝ {0, v (j + 1), v j} :=
        not_collinear_of_triple (b := v j) (c := v (j + 2))
          (by rw [triple_swap]; exact neg_ne_zero.2 hD.ne')
      exact azim_eq_dihV hb hc (mu_wedge hD).2.2.le
  have hw : ∀ j, 1 + sol0 / π * (1 - lmfun (hDart (v j, v (j + 1)))) = Flyspeck.rho ‖v j‖ :=
    fun j => by
      rw [rho_lmfun (hV _ (dart_edge hfan hfs (hdartD j)).2.1)]
      rfl
  refine ⟨v 0, v 1, v 2, hdartD 0, hdartD 1, ?_, ?_, hpair 0, ?_, ?_⟩
  · have := hdartD 2; rwa [hv3] at this
  rotate_left
  · have e0 := hdart 2
    rw [hv3, hv4] at e0
    exact e0
  · have hc : 0 < triple (v 3) (v 4) (v 2) := hC.conv 2
    rwa [hv3, hv4] at hc
  unfold tauVEF
  rw [h3, himg, finsum_mem_image hinjOn, finsum_mem_coe_finset, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hw, hw, hw]
  have e0 := hdart 2
  have e1 := hdart 0
  have e2 := hdart 1
  rw [hv3, hv4] at e0
  rw [hv3] at e2
  simp only [zero_add] at e1
  rw [e0, e1, show (2 + 1 : ℕ) = 3 from rfl, hv3, e2]
  unfold tau3
  push_cast
  ring

/-- The distance of the nodes of a dart of the standard fan. -/
theorem dart_dist (h : contravening V) {a b : Space} (hd : (a, b) ∈ dartsOfHyp (ESTD V) V) :
    2 ≤ dist a b ∧ dist a b ≤ 2 * h0 := by
  obtain ⟨he, ha, hb, -, -, hne⟩ :=
    dart_edge (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h) hd
  refine ⟨h.1 a ha b hb hne, ?_⟩
  obtain ⟨v, w, -, -, -, hvw, e⟩ := he
  have ha' : a ∈ ({v, w} : Set Space) := by rw [← e]; simp
  have hb' : b ∈ ({v, w} : Set Space) := by rw [← e]; simp
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact absurd rfl hne
  · exact hvw
  · rw [dist_comm]; exact hvw
  · exact absurd rfl hne

/-- `adm_1` for the faces with three darts. -/
theorem adm1_tri (h : contravening V) (hmain : lpMainEstimate) {x : Space × Space}
    (hx : x ∈ (hypermapOfFan V (ESTD V)).dart)
    (h3 : ((hypermapOfFan V (ESTD V)).face x).ncard = 3) :
    tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face x) ≥
      dTame ((hypermapOfFan V (ESTD V)).face x).ncard := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hd, -, -, hf⟩ := fan_elms hfan
  unfold Hypermap.face at h3 ⊢
  rw [hd] at hx
  rw [hf] at h3 ⊢
  obtain ⟨v0, v1, v2, d01, d12, d20, e, -⟩ := tauVEF_tri hfan hfs hx
    (fun v hv => (annulus_norm (h.2.1 hv)).2) h3
  rw [h3, e]
  unfold dTame
  rw [if_pos rfl]
  obtain ⟨-, m0, m1, -⟩ := dart_edge hfan hfs d01
  obtain ⟨-, -, m2, -⟩ := dart_edge hfan hfs d12
  obtain ⟨a0, b0⟩ := annulus_norm (h.2.1 m0)
  obtain ⟨a1, b1⟩ := annulus_norm (h.2.1 m1)
  obtain ⟨a2, b2⟩ := annulus_norm (h.2.1 m2)
  obtain ⟨p01, q01⟩ := dart_dist h d01
  obtain ⟨p12, q12⟩ := dart_dist h d12
  obtain ⟨p20, q20⟩ := dart_dist h d20
  rw [dist_comm] at p20 q20
  have hh : (2 : ℝ) * h0 = 252 / 100 := by unfold h0; norm_num
  exact hmain.2.1 v0 v1 v2 ⟨a0, a1, a2, by rw [hh]; exact b0, by rw [hh]; exact b1,
    by rw [hh]; exact b2, p01, p20, p12, q01, q20, q12⟩

end Kepler.Sample
